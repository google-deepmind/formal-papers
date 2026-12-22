module

public import PaperLib.SetTheory.Ordinal.KetonenSolovayStep
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ketonen–Solovay Finite-Set Largeness and Fast-Growing Hierarchy Bounds

This module formalizes Ketonen–Solovay $\alpha$-largeness for finite subsets of $\mathbb{N}$
indexed by ordinals $\alpha < \varepsilon_0$:

1. **Strict block ordering on finite sets of natural numbers**: `Finset.StrictBlockLT` ($A < B$),
   expressing $\forall a \in A, \forall b \in B, a < b$, together with emptiness, disjointness,
   extremum, transitivity, and indexed union lemmas.
2. **Iterated fundamental-sequence evaluation and largeness predicates**: `Finset.ksEval`
   ($\{\alpha\}(X)$), `Finset.IsKSLarge` ($\alpha$-largeness), `Finset.IsKSAtMostLarge`
   (at-most-$\alpha$-largeness), and `Finset.IsKSExactLarge` (exact $\alpha$-largeness).
3. **Structural laws below $\varepsilon_0$**: characterizations of $n$-largeness and
   $\omega$-largeness, upward superset closure (`Finset.IsKSLarge.mono_subset`), downward subset
   closure of at-most-$\alpha$-largeness (`Finset.IsKSAtMostLarge.anti_subset`), and the
   Ketonen–Solovay additive decomposition for $\beta \gg \alpha$
   (`Finset.isKSLarge_add_iff_of_cnfSeparated`).
4. **Inductive structure below $\omega^\omega$, interval bounds, and primitive recursive
   domination**: block decomposition of $\omega^n \cdot k$-largeness
   (`Finset.isKSLarge_omega0_opow_mul_iff`), explicit interval growth bounds at $\omega$ and
   $\omega^2$, fast-growing hierarchy bounds `Ordinal.ksFast`, and Ketonen–Solovay's domination
   theorem for primitive recursive functions (`Finset.exists_omega0_opow_domination_of_primrec`).

## Main declarations

- `Finset.StrictBlockLT`: strict elementwise ordering $A < B$ on `Finset ℕ`.
- `Finset.ksEval`: iterated Ketonen–Solovay fundamental-sequence evaluation $\{\alpha\}(X)$.
- `Finset.IsKSLarge`: Ketonen–Solovay $\alpha$-largeness $\{\alpha\}(X) = 0$.
- `Finset.IsKSAtMostLarge`: at-most-$\alpha$-largeness ($X \setminus \{\max X\}$ is $\alpha$-small).
- `Finset.IsKSExactLarge`: exact $\alpha$-largeness.
- `Finset.IsKSLarge.mono_subset`: upward superset closure of $\alpha$-largeness below
  $\varepsilon_0$.
- `Finset.isKSLarge_add_iff_of_cnfSeparated`: Ketonen–Solovay additive decomposition for
  $\beta \gg \alpha$.
- `Finset.isKSLarge_omega0_opow_mul_iff`: block characterization of $\omega^n \cdot k$-largeness.
- `Finset.exists_omega0_opow_domination_of_primrec`: Ketonen–Solovay domination of primitive
  recursive functions by $\omega^n$-largeness.

## References

* Quentin Le Houérou, Ludovic Patey, *Partition theorems for Ketonen-Solovay largeness:
  Hardy-like version*, arXiv:2602.08778 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section StrictBlockOrder

namespace Finset

/-- Strict elementwise ordering $A < B$ between finite sets of natural numbers: every element of
$A$ is strictly less than every element of $B$. -/
def StrictBlockLT (A B : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a < b

@[simp]
lemma strictBlockLT_empty_left (B : Finset ℕ) : StrictBlockLT ∅ B := by
  intro a ha
  exact (notMem_empty a ha).elim

@[simp]
lemma strictBlockLT_empty_right (A : Finset ℕ) : StrictBlockLT A ∅ := by
  intro _ _ b hb
  exact (notMem_empty b hb).elim

/-- Strictly ordered blocks of natural numbers are disjoint. -/
lemma StrictBlockLT.disjoint {A B : Finset ℕ} (h : StrictBlockLT A B) : Disjoint A B := by
  rw [disjoint_left]
  intro a haA haB
  exact (h a haA a haB).false

/-- Monotonicity of `StrictBlockLT` under subsets. -/
lemma StrictBlockLT.subset {A A' B B' : Finset ℕ}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : StrictBlockLT A B) : StrictBlockLT A' B' :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- For nonempty blocks, $A < B$ is equivalent to $\max A < \min B$. -/
lemma strictBlockLT_iff_max'_lt_min' {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    StrictBlockLT A B ↔ A.max' hA < B.min' hB := by
  constructor
  · intro h
    exact h (A.max' hA) (max'_mem A hA) (B.min' hB) (min'_mem B hB)
  · intro h a ha b hb
    exact (le_max' A a ha).trans_lt (h.trans_le (min'_le B b hb))

/-- Transitivity of `StrictBlockLT` through a nonempty intermediate block. -/
lemma StrictBlockLT.trans {A B C : Finset ℕ} (hB : B.Nonempty)
    (hAB : StrictBlockLT A B) (hBC : StrictBlockLT B C) : StrictBlockLT A C := by
  obtain ⟨b, hb⟩ := hB
  intro a ha c hc
  exact (hAB a ha b hb).trans (hBC b hb c hc)

/-- Indexed union on the right preserves `StrictBlockLT`. -/
lemma StrictBlockLT.biUnion_right {ι : Type*} {s : Finset ι}
    {f : ι → Finset ℕ} {A : Finset ℕ} (h : ∀ i ∈ s, StrictBlockLT A (f i)) :
    StrictBlockLT A (s.biUnion f) := by
  intro a ha b hb
  rcases mem_biUnion.mp hb with ⟨i, hi, hbi⟩
  exact h i hi a ha b hbi

/-- Indexed union on the left preserves `StrictBlockLT`. -/
lemma StrictBlockLT.biUnion_left {ι : Type*} {s : Finset ι}
    {f : ι → Finset ℕ} {B : Finset ℕ} (h : ∀ i ∈ s, StrictBlockLT (f i) B) :
    StrictBlockLT (s.biUnion f) B := by
  intro a ha b hb
  rcases mem_biUnion.mp ha with ⟨i, hi, hai⟩
  exact h i hi a hai b hb

end Finset

end StrictBlockOrder

section KetonenSolovayLargeness

universe u

namespace Finset

/-- Iterated Ketonen–Solovay fundamental-sequence evaluation $\{\alpha\}(X)$ for
$\alpha < \varepsilon_0$ and $X \subseteq_{\mathrm{fin}} \mathbb{N}$, folding `Ordinal.ksFundSeq`
along the increasing enumeration of $X$. -/
noncomputable def ksEval (α : Ordinal.{u}) (X : Finset ℕ) : Ordinal.{u} :=
  (X.sort (· ≤ ·)).foldl Ordinal.ksFundSeq α

/-- Ketonen–Solovay $\alpha$-largeness: $X$ is $\alpha$-large if $\{\alpha\}(X) = 0$. -/
def IsKSLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ksEval α X = 0

/-- Ketonen–Solovay at-most-$\alpha$-largeness: $X$ is at most $\alpha$-large if
$X \setminus \{\max X\}$ is $\alpha$-small (with $\emptyset$ vacuously at most $\alpha$-large). -/
def IsKSAtMostLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ hX : X.Nonempty, ¬ IsKSLarge α (X.erase (X.max' hX))

/-- Ketonen–Solovay exact $\alpha$-largeness: $X$ is both $\alpha$-large and at most
$\alpha$-large. -/
def IsKSExactLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  IsKSLarge α X ∧ IsKSAtMostLarge α X

lemma isKSLarge_iff (α : Ordinal.{u}) (X : Finset ℕ) :
    IsKSLarge α X ↔ ksEval α X = 0 := Iff.rfl

lemma isKSAtMostLarge_iff (α : Ordinal.{u}) (X : Finset ℕ) :
    IsKSAtMostLarge α X ↔ ∀ hX : X.Nonempty, ¬ IsKSLarge α (X.erase (X.max' hX)) := Iff.rfl

lemma isKSExactLarge_iff (α : Ordinal.{u}) (X : Finset ℕ) :
    IsKSExactLarge α X ↔ IsKSLarge α X ∧ IsKSAtMostLarge α X := Iff.rfl

@[simp, grind =]
lemma ksEval_empty (α : Ordinal.{u}) : ksEval α ∅ = α := by
  simp [ksEval]

@[simp, grind =]
lemma ksEval_zero (X : Finset ℕ) : ksEval (0 : Ordinal.{u}) X = 0 := by
  rw [ksEval]
  induction (X.sort (· ≤ ·)) with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma ksEval_singleton (α : Ordinal.{u}) (x : ℕ) :
    ksEval α {x} = Ordinal.ksFundSeq α x := by
  simp [ksEval]

/-- Prepending a strictly smaller minimum element unfolds one step of `ksEval`. -/
lemma ksEval_insert_of_lt {α : Ordinal.{u}} {x : ℕ} {Y : Finset ℕ}
    (hx : ∀ y ∈ Y, x < y) :
    ksEval α (insert x Y) = ksEval (Ordinal.ksFundSeq α x) Y := by
  have hx_not : x ∉ Y := fun hm ↦ (hx x hm).false
  have hperm : List.Perm ((insert x Y).sort (· ≤ ·)) (x :: Y.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, sort_eq, insert_val_of_notMem hx_not, ← Multiset.cons_coe, sort_eq]
  have hpair : (x :: Y.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, pairwise_sort Y (· ≤ ·)⟩
    rw [mem_sort] at hy
    exact (hx y hy).le
  have hsort : (insert x Y).sort (· ≤ ·) = x :: Y.sort (· ≤ ·) :=
    hperm.eq_of_pairwise' (pairwise_sort _ _) hpair
  simp [ksEval, hsort]

/-- Unfolding `ksEval` at the minimum element of a nonempty finite set. -/
lemma ksEval_cons_min' {α : Ordinal.{u}} {X : Finset ℕ} (hX : X.Nonempty) :
    ksEval α X = ksEval (Ordinal.ksFundSeq α (X.min' hX)) (X.erase (X.min' hX)) := by
  have hins : insert (X.min' hX) (X.erase (X.min' hX)) = X :=
    insert_erase (min'_mem X hX)
  conv_lhs => rw [← hins]
  refine ksEval_insert_of_lt fun y hy ↦ ?_
  rcases mem_erase.mp hy with ⟨hne, hyX⟩
  exact lt_of_le_of_ne (min'_le X y hyX) (Ne.symm hne)

/-- Evaluating `ksEval` over a union of strictly ordered blocks $A < B$ composes sequentially. -/
lemma ksEval_union_of_strictBlockLT {α : Ordinal.{u}} {A B : Finset ℕ}
    (hAB : StrictBlockLT A B) :
    ksEval α (A ∪ B) = ksEval (ksEval α A) B := by
  have hperm : List.Perm ((A ∪ B).sort (· ≤ ·)) (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, sort_eq, ← Multiset.coe_add, sort_eq, sort_eq,
      ← disjUnion_eq_union (h := hAB.disjoint)]
    rfl
  have hpair : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨pairwise_sort _ _, pairwise_sort _ _, fun a ha b hb ↦ ?_⟩
    rw [mem_sort] at ha hb
    exact (hAB a ha b hb).le
  have hsort : (A ∪ B).sort (· ≤ ·) = A.sort (· ≤ ·) ++ B.sort (· ≤ ·) :=
    hperm.eq_of_pairwise' (pairwise_sort _ _) hpair
  simp [ksEval, hsort, List.foldl_append]

/-- Appending a strictly larger maximum element unfolds the final step of `ksEval`. -/
lemma ksEval_insert_max_of_lt {α : Ordinal.{u}} {X : Finset ℕ} {m : ℕ}
    (hm : ∀ x ∈ X, x < m) :
    ksEval α (insert m X) = Ordinal.ksFundSeq (ksEval α X) m := by
  have hunion : insert m X = X ∪ {m} := by
    ext z; simp
  have hblk : StrictBlockLT X {m} := fun x hx y hy ↦ by
    rw [mem_singleton] at hy; subst hy; exact hm x hx
  rw [hunion, ksEval_union_of_strictBlockLT hblk, ksEval_singleton]

/-- Closure of $[0, \varepsilon_0)$ under `ksEval`. -/
lemma ksEval_lt_epsilon0 {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0) (X : Finset ℕ) :
    ksEval α X < Ordinal.epsilon.{u} 0 := by
  induction X using Finset.strongInduction generalizing α with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simpa using hα
    · rw [ksEval_cons_min' hX]
      exact ih (X.erase (X.min' hX)) (erase_ssubset (min'_mem X hX))
        (Ordinal.ksFundSeq_lt_epsilon0 hα _)

/-- Monotonicity bound $\{\alpha\}(X) \le \alpha$ for $\alpha < \varepsilon_0$. -/
lemma ksEval_le_self {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0) (X : Finset ℕ) :
    ksEval α X ≤ α := by
  induction X using Finset.strongInduction generalizing α with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp
    · rw [ksEval_cons_min' hX]
      rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
      · simp
      · exact (ih _ (erase_ssubset (min'_mem X hX)) (Ordinal.ksFundSeq_lt_epsilon0 hα _)).trans
          (Ordinal.ksFundSeq_lt hα0 hα _).le

/-- Every finite set is $0$-large. -/
@[simp]
lemma isKSLarge_zero (X : Finset ℕ) : IsKSLarge (0 : Ordinal.{u}) X := by
  simp [IsKSLarge]

/-- The empty set is never $\alpha$-large for $\alpha > 0$. -/
lemma not_isKSLarge_empty {α : Ordinal.{u}} (hα0 : 0 < α) : ¬ IsKSLarge α ∅ := by
  simp [IsKSLarge, hα0.ne']

/-- Characterization of finite $n$-largeness: $X$ is $n$-large iff $|X| \ge n$. -/
theorem isKSLarge_natCast_iff {n : ℕ} {X : Finset ℕ} :
    IsKSLarge (Nat.cast n : Ordinal.{u}) X ↔ n ≤ X.card := by
  induction n generalizing X with
  | zero => simp
  | succ m ih =>
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [IsKSLarge]
    · have hm_eps : (Nat.cast m : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
        (Ordinal.natCast_lt_omega0 m).trans (Ordinal.omega0_lt_epsilon 0)
      rw [IsKSLarge, ksEval_cons_min' hX, Nat.cast_succ, Ordinal.ksFundSeq_add_one hm_eps,
        ← IsKSLarge, ih, card_erase_of_mem (min'_mem X hX)]
      have hcard : 1 ≤ X.card := Finset.card_pos.mpr hX
      omega

/-- Successor characterization of $(\alpha + 1)$-largeness below $\varepsilon_0$. -/
theorem isKSLarge_add_one_iff {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0)
    {X : Finset ℕ} :
    IsKSLarge (α + 1) X ↔
      ∃ hX : X.Nonempty, IsKSLarge α (X.erase (X.min' hX)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [IsKSLarge]
  · simp [IsKSLarge, ksEval_cons_min' hX, Ordinal.ksFundSeq_add_one hα, hX]

/-- Characterization of $\omega$-largeness (Paris–Harrington): $X$ is $\omega$-large iff $X$ is
nonempty and $\min X < |X|$. -/
theorem isKSLarge_omega0_iff {X : Finset ℕ} :
    IsKSLarge (Ordinal.omega0.{u}) X ↔ ∃ hX : X.Nonempty, X.min' hX < X.card := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [IsKSLarge]
  · have h0_eps : (0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.epsilon_pos 0
    have hω_eq : (Ordinal.omega0.{u}) = Ordinal.omega0.{u} ^ ((0 : Ordinal.{u}) + 1) := by simp
    rw [IsKSLarge, ksEval_cons_min' hX, hω_eq, Ordinal.ksFundSeq_opow_succ h0_eps,
      Ordinal.opow_zero, one_mul, ← IsKSLarge, isKSLarge_natCast_iff,
      card_erase_of_mem (min'_mem X hX)]
    have hcard : 1 ≤ X.card := Finset.card_pos.mpr hX
    refine ⟨fun h ↦ ⟨hX, by omega⟩, fun ⟨_, hlt⟩ ↦ by omega⟩

private lemma ksEval_le_of_forall_ksStep {β α : Ordinal.{u}}
    (hβ : β < Ordinal.epsilon.{u} 0) (hαβ : α ≤ β) {Z : Finset ℕ}
    (hZ1 : ∀ z ∈ Z, 1 ≤ z) (hstep : ∀ z ∈ Z, Ordinal.KSStep β z α) :
    ksEval α Z ≤ ksEval β Z := by
  induction Z using Finset.strongInduction generalizing α β with
  | H Z ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt_αβ
    · exact le_rfl
    · rcases Z.eq_empty_or_nonempty with rfl | hZ
      · simpa using hlt_αβ.le
      · set z₀ := Z.min' hZ
        set Z' := Z.erase z₀
        have hZ'_sub : Z' ⊂ Z := erase_ssubset (min'_mem Z hZ)
        have hZ'1 : ∀ z ∈ Z', 1 ≤ z := fun z hz ↦ hZ1 z (mem_of_mem_erase hz)
        have hz₀_lt : ∀ z ∈ Z', z₀ < z := fun z hz ↦
          lt_of_le_of_ne (min'_le Z z (mem_of_mem_erase hz)) (Ne.symm (ne_of_mem_erase hz))
        rw [ksEval_cons_min' hZ, ksEval_cons_min' hZ]
        change ksEval (Ordinal.ksFundSeq α z₀) Z' ≤ ksEval (Ordinal.ksFundSeq β z₀) Z'
        have hstep0 := hstep z₀ (min'_mem Z hZ)
        cases hstep0 with
        | refl => exact (hlt_αβ.ne rfl).elim
        | @step _ _ _ hstep0' =>
          have hβ'_eps : Ordinal.ksFundSeq β z₀ < Ordinal.epsilon.{u} 0 :=
            Ordinal.ksFundSeq_lt_epsilon0 hβ z₀
          have hstep0'' : Ordinal.KSStep (Ordinal.ksFundSeq β z₀) z₀ (Ordinal.ksFundSeq α z₀) :=
            hstep0'.trans (Ordinal.KSStep.step (Ordinal.KSStep.refl _ z₀))
          refine ih Z' hZ'_sub hβ'_eps (hstep0''.le hβ'_eps) hZ'1 fun z hz ↦ ?_
          exact Ordinal.KSStep.mono_index hβ'_eps
            (hZ1 z₀ (min'_mem Z hZ)) (hz₀_lt z hz).le hstep0''

/-- Upward superset closure of $\alpha$-largeness below $\varepsilon_0$: if $X \subseteq Y$ and
$X$ is $\alpha$-large ($\alpha < \varepsilon_0$), then $Y$ is $\alpha$-large. -/
theorem IsKSLarge.mono_subset {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0)
    {X Y : Finset ℕ} (hXY : X ⊆ Y) (hX : IsKSLarge α X) : IsKSLarge α Y := by
  induction Y using Finset.strongInduction generalizing α X with
  | H Y ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · exact isKSLarge_zero Y
    · have hXne : X.Nonempty := by
        rcases X.eq_empty_or_nonempty with rfl | hne
        · exact (not_isKSLarge_empty hα0 hX).elim
        · exact hne
      have hYne : Y.Nonempty := hXne.mono hXY
      set x₀ := X.min' hXne
      set y₀ := Y.min' hYne
      have hy₀_le_x₀ : y₀ ≤ x₀ := min'_le Y x₀ (hXY (min'_mem X hXne))
      rcases eq_or_lt_of_le hy₀_le_x₀ with heq | hlt
      · have herase_sub : X.erase x₀ ⊆ Y.erase y₀ := by
          rw [heq]; exact erase_subset_erase x₀ hXY
        rw [IsKSLarge, ksEval_cons_min' hYne]
        have h1 : ksEval (Ordinal.ksFundSeq α y₀) (Y.erase y₀) =
            ksEval (Ordinal.ksFundSeq α x₀) (Y.erase y₀) := by rw [heq]
        rw [h1]
        rw [IsKSLarge, ksEval_cons_min' hXne] at hX
        change ksEval (Ordinal.ksFundSeq α x₀) (X.erase x₀) = 0 at hX
        exact ih (Y.erase y₀) (erase_ssubset (min'_mem Y hYne))
          (Ordinal.ksFundSeq_lt_epsilon0 hα x₀) herase_sub hX
      · have hx₀_not : y₀ ∉ X := fun hm ↦ not_lt_of_ge (min'_le X y₀ hm) hlt
        have hX_sub_erase : X ⊆ Y.erase y₀ := by
          intro z hz
          exact mem_erase.mpr ⟨fun hzy ↦ hx₀_not (hzy ▸ hz), hXY hz⟩
        have hY'_large : IsKSLarge α (Y.erase y₀) :=
          ih (Y.erase y₀) (erase_ssubset (min'_mem Y hYne)) hα hX_sub_erase hX
        have hY'1 : ∀ z ∈ Y.erase y₀, 1 ≤ z := by
          intro z hz
          have hz_gt : y₀ < z :=
            lt_of_le_of_ne (min'_le Y z (mem_of_mem_erase hz)) (Ne.symm (ne_of_mem_erase hz))
          omega
        have hstep_all : ∀ z ∈ Y.erase y₀, Ordinal.KSStep α z (Ordinal.ksFundSeq α y₀) := by
          intro z hz
          have hz1 : 1 ≤ z := hY'1 z hz
          rcases eq_or_ne y₀ 0 with hy0 | hyne
          · rw [hy0]
            have h01 : Ordinal.KSStep α 1 (Ordinal.ksFundSeq α 0) :=
              Ordinal.KSStep.step (Ordinal.KSStep.ksFundSeq_of_lt hα le_rfl (Nat.zero_le 1))
            exact Ordinal.KSStep.mono_index hα le_rfl hz1 h01
          · have hy1 : 1 ≤ y₀ := Nat.pos_of_ne_zero hyne
            have hyz : y₀ ≤ z := min'_le Y z (mem_of_mem_erase hz)
            exact Ordinal.KSStep.mono_index hα hy1 hyz
              (Ordinal.KSStep.step (Ordinal.KSStep.refl _ y₀))
        rw [IsKSLarge, ksEval_cons_min' hYne]
        have hle := ksEval_le_of_forall_ksStep hα (Ordinal.ksFundSeq_lt hα0 hα _).le hY'1 hstep_all
        rw [IsKSLarge] at hY'_large
        rw [hY'_large] at hle
        exact nonpos_iff_eq_zero.mp hle

/-- Downward subset closure of at-most-$\alpha$-largeness below $\varepsilon_0$: if $X \subseteq Y$
and $Y$ is at most $\alpha$-large ($\alpha < \varepsilon_0$), then $X$ is at most $\alpha$-large. -/
theorem IsKSAtMostLarge.anti_subset {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0)
    {X Y : Finset ℕ} (hXY : X ⊆ Y) (hY : IsKSAtMostLarge α Y) : IsKSAtMostLarge α X := by
  intro hX hX_large
  have hYne : Y.Nonempty := hX.mono hXY
  have hmax_le : X.max' hX ≤ Y.max' hYne := max'_le X _ _ fun z hz ↦ le_max' Y z (hXY hz)
  have herase_sub : X.erase (X.max' hX) ⊆ Y.erase (Y.max' hYne) := by
    intro z hz
    rcases mem_erase.mp hz with ⟨hne, hzX⟩
    have hz_lt : z < X.max' hX := lt_of_le_of_ne (le_max' X z hzX) hne
    exact mem_erase.mpr ⟨(hz_lt.trans_le hmax_le).ne, hXY hzX⟩
  exact hY hYne (hX_large.mono_subset hα herase_sub)

/-- Ketonen–Solovay additive decomposition (1981, Lemma 4.6): for $\beta, \alpha < \varepsilon_0$
with $\beta \gg \alpha$, a finite set $X \subseteq \mathbb{N}$ is $(\beta + \alpha)$-large if and
only if it decomposes into two strictly ordered blocks $A < B \subseteq X$ with $A$ $\alpha$-large
and $B$ $\beta$-large. -/
theorem isKSLarge_add_iff_of_cnfSeparated {β α : Ordinal.{u}}
    (hβ : β < Ordinal.epsilon.{u} 0) (hα : α < Ordinal.epsilon.{u} 0)
    (hsep : Ordinal.CNFSeparated β α) {X : Finset ℕ} :
    IsKSLarge (β + α) X ↔
      ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ StrictBlockLT A B ∧ IsKSLarge α A ∧ IsKSLarge β B := by
  constructor
  · induction X using Finset.strongInduction generalizing α with
    | H X ih =>
      intro hX
      rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
      · rw [add_zero] at hX
        exact ⟨∅, X, empty_subset X, Subset.rfl, strictBlockLT_empty_left X, isKSLarge_zero ∅, hX⟩
      · have hβα0 : 0 < β + α := lt_of_lt_of_le hα0 le_add_self
        have hXne : X.Nonempty := by
          rcases X.eq_empty_or_nonempty with rfl | hne
          · exact (not_isKSLarge_empty hβα0 hX).elim
          · exact hne
        set x₀ := X.min' hXne
        set X' := X.erase x₀
        rw [IsKSLarge, ksEval_cons_min' hXne,
          Ordinal.ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x₀] at hX
        have hsep' : Ordinal.CNFSeparated β (Ordinal.ksFundSeq α x₀) := by
          rcases eq_or_ne (Ordinal.ksFundSeq α x₀) 0 with h0 | hne
          · rw [h0]; exact Ordinal.cnfSeparated_zero_right β
          · rcases hsep with rfl | rfl | hsep0
            · exact (hα0.ne' rfl).elim
            · exact Ordinal.cnfSeparated_zero_left _
            · right; right
              intro e₁ he₁ e₂ he₂
              -- Every exponent of `{α}(x₀)` is in `(cnfCoeff α).support` or `< shortCNFExp α`
              by_cases hexp0 : Ordinal.shortCNFExp α = 0
              · rw [Ordinal.ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hexp0,
                  Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
                  Ordinal.cnfDecAt_apply] at he₂
                have he₂' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                  rw [Finsupp.mem_support_iff]; split_ifs at he₂ <;> omega
                exact hsep0 e₁ he₁ e₂ he₂'
              · have hγ_lt : Ordinal.shortCNFExp α < α :=
                  Ordinal.shortCNFExp_lt_of_lt_epsilon0 hα0 hα
                have hγ_eps : Ordinal.shortCNFExp α < Ordinal.epsilon.{u} 0 := hγ_lt.trans hα
                by_cases hlim : Order.IsSuccLimit (Ordinal.shortCNFExp α)
                · rw [Ordinal.ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim] at he₂
                  have hsep_b : Ordinal.CNFSeparated (Ordinal.shortCNFBase α)
                      (Ordinal.omega0.{u} ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x₀) := by
                    rw [Ordinal.cnfSeparated_opow_right_iff]
                    rcases Ordinal.cnfSeparated_opow_right_iff.mp
                        (Ordinal.cnfSeparated_shortCNF α) with hb0 | hb
                    · exact Or.inl hb0
                    · exact Or.inr fun e he ↦
                        (Ordinal.ksFundSeq_lt hlim.pos hγ_eps x₀).le.trans (hb e he)
                  rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_b, Ordinal.cnfCoeff_nadd] at he₂
                  rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
                  · rw [Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
                      Ordinal.cnfDecAt_apply] at h1
                    have h1' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                      rw [Finsupp.mem_support_iff]; split_ifs at h1 <;> omega
                    exact hsep0 e₁ he₁ e₂ h1'
                  · have h1 : (Ordinal.omega0.{u} ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x₀ :
                        Ordinal.{u}) = Ordinal.omega0.{u} ^
                        Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x₀ * (Nat.cast 1 : Ordinal.{u}) :=
                      by simp
                    rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                      Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at h2
                    subst h2
                    exact (Ordinal.ksFundSeq_lt hlim.pos hγ_eps x₀).le.trans
                      (hsep0 e₁ he₁ _ (Ordinal.shortCNFExp_mem_support hα0))
                · rw [Ordinal.ksFundSeq_of_succ_shortCNFExp hα0 hα hexp0 hlim] at he₂
                  rcases eq_or_ne x₀ 0 with hx0 | hx0
                  · rw [hx0, Nat.cast_zero, mul_zero, add_zero, Ordinal.cnfCoeff_shortCNFBase,
                      Finsupp.mem_support_iff, Ordinal.cnfDecAt_apply] at he₂
                    have he₂' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                      rw [Finsupp.mem_support_iff]; split_ifs at he₂ <;> omega
                    exact hsep0 e₁ he₁ e₂ he₂'
                  · have hsep_b : Ordinal.CNFSeparated (Ordinal.shortCNFBase α)
                        (Ordinal.omega0.{u} ^ Ordinal.ordPred (Ordinal.shortCNFExp α) *
                          (Nat.cast x₀ : Ordinal.{u})) := by
                      right
                      rcases eq_or_ne (Ordinal.shortCNFBase α) 0 with hb0 | hbne
                      · exact Or.inl hb0
                      · right
                        intro a ha b hb
                        rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                          Finsupp.support_single _ hx0, Finset.mem_singleton] at hb
                        subst hb
                        rcases Ordinal.cnfSeparated_opow_right_iff.mp
                            (Ordinal.cnfSeparated_shortCNF α) with hb0 | hb'
                        · exact (hbne hb0).elim
                        · have hpred_lt : Ordinal.ordPred (Ordinal.shortCNFExp α) <
                              Ordinal.shortCNFExp α := by
                            induction hγ : Ordinal.shortCNFExp α using Ordinal.limitRecOn with
                            | zero => exact (hexp0 hγ).elim
                            | add_one δ _ => rw [Ordinal.ordPred_add_one]; exact lt_add_one δ
                            | limit δ hl _ => exact (hlim (hγ ▸ hl)).elim
                          exact hpred_lt.le.trans (hb' a ha)
                    rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_b,
                      Ordinal.cnfCoeff_nadd] at he₂
                    rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
                    · rw [Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
                        Ordinal.cnfDecAt_apply] at h1
                      have h1' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                        rw [Finsupp.mem_support_iff]; split_ifs at h1 <;> omega
                      exact hsep0 e₁ he₁ e₂ h1'
                    · rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                        Finsupp.support_single _ hx0, Finset.mem_singleton] at h2
                      subst h2
                      have hpred_lt : Ordinal.ordPred (Ordinal.shortCNFExp α) <
                          Ordinal.shortCNFExp α := by
                        induction hγ : Ordinal.shortCNFExp α using Ordinal.limitRecOn with
                        | zero => exact (hexp0 hγ).elim
                        | add_one δ _ => rw [Ordinal.ordPred_add_one]; exact lt_add_one δ
                        | limit δ hl _ => exact (hlim (hγ ▸ hl)).elim
                      exact hpred_lt.le.trans
                        (hsep0 e₁ he₁ _ (Ordinal.shortCNFExp_mem_support hα0))
        obtain ⟨A', B, hA'X', hBX', hA'B, hA', hB⟩ :=
          ih X' (erase_ssubset (min'_mem X hXne)) (Ordinal.ksFundSeq_lt_epsilon0 hα x₀) hsep' hX
        refine ⟨insert x₀ A', B, insert_subset (min'_mem X hXne) (hA'X'.trans (erase_subset _ _)),
          hBX'.trans (erase_subset _ _), ?_, ?_, hB⟩
        · intro a ha b hb
          rcases mem_insert.mp ha with rfl | ha'
          · have hbX' := hBX' hb
            exact lt_of_le_of_ne (min'_le X b (mem_of_mem_erase hbX'))
              (Ne.symm (ne_of_mem_erase hbX'))
          · exact hA'B a ha' b hb
        · rw [IsKSLarge, ksEval_insert_of_lt]
          · exact hA'
          · intro y hy
            have hyX' := hA'X' hy
            exact lt_of_le_of_ne (min'_le X y (mem_of_mem_erase hyX'))
              (Ne.symm (ne_of_mem_erase hyX'))
  · rintro ⟨A, B, hAX, hBX, hAB, hA, hB⟩
    have hunion_sub : A ∪ B ⊆ X := union_subset hAX hBX
    suffices hAB_large : IsKSLarge (β + α) (A ∪ B) from
      hAB_large.mono_subset (Ordinal.add_lt_epsilon0 hβ hα) hunion_sub
    clear hAX hBX hunion_sub X
    induction A using Finset.strongInduction generalizing α with
    | H A ih =>
      rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
      · rw [add_zero]
        exact hB.mono_subset hβ subset_union_right
      · have hAne : A.Nonempty := by
          rcases A.eq_empty_or_nonempty with rfl | hne
          · exact (not_isKSLarge_empty hα0 hA).elim
          · exact hne
        set a₀ := A.min' hAne
        set A' := A.erase a₀
        have ha₀_lt_A' : ∀ a ∈ A', a₀ < a := fun a ha ↦
          lt_of_le_of_ne (min'_le A a (mem_of_mem_erase ha)) (Ne.symm (ne_of_mem_erase ha))
        have ha₀_lt_B : ∀ b ∈ B, a₀ < b := fun b hb ↦ hAB a₀ (min'_mem A hAne) b hb
        have hunion_eq : A ∪ B = insert a₀ (A' ∪ B) := by
          ext z
          simp only [mem_union, mem_insert, A', mem_erase]
          constructor
          · rintro (hzA | hzB)
            · by_cases hza : z = a₀
              · exact Or.inl hza
              · exact Or.inr (Or.inl ⟨hza, hzA⟩)
            · exact Or.inr (Or.inr hzB)
          · rintro (rfl | ⟨_, hzA⟩ | hzB)
            · exact Or.inl (min'_mem A hAne)
            · exact Or.inl hzA
            · exact Or.inr hzB
        rw [IsKSLarge, hunion_eq, ksEval_insert_of_lt (fun z hz ↦ by
          rcases mem_union.mp hz with hzA' | hzB
          · exact ha₀_lt_A' z hzA'
          · exact ha₀_lt_B z hzB),
          Ordinal.ksFundSeq_of_cnfSeparated hβ hα hsep hα0 a₀]
        have hsep' : Ordinal.CNFSeparated β (Ordinal.ksFundSeq α a₀) := by
          rcases eq_or_ne (Ordinal.ksFundSeq α a₀) 0 with h0 | hne
          · rw [h0]; exact Ordinal.cnfSeparated_zero_right β
          · rcases hsep with rfl | rfl | hsep0
            · exact (hα0.ne' rfl).elim
            · exact Ordinal.cnfSeparated_zero_left _
            · right; right
              intro e₁ he₁ e₂ he₂
              by_cases hexp0 : Ordinal.shortCNFExp α = 0
              · rw [Ordinal.ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hexp0,
                  Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
                  Ordinal.cnfDecAt_apply] at he₂
                have he₂' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                  rw [Finsupp.mem_support_iff]; split_ifs at he₂ <;> omega
                exact hsep0 e₁ he₁ e₂ he₂'
              · have hγ_lt : Ordinal.shortCNFExp α < α :=
                  Ordinal.shortCNFExp_lt_of_lt_epsilon0 hα0 hα
                have hγ_eps : Ordinal.shortCNFExp α < Ordinal.epsilon.{u} 0 := hγ_lt.trans hα
                by_cases hlim : Order.IsSuccLimit (Ordinal.shortCNFExp α)
                · rw [Ordinal.ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim] at he₂
                  have hsep_b : Ordinal.CNFSeparated (Ordinal.shortCNFBase α)
                      (Ordinal.omega0.{u} ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) a₀) := by
                    rw [Ordinal.cnfSeparated_opow_right_iff]
                    rcases Ordinal.cnfSeparated_opow_right_iff.mp
                        (Ordinal.cnfSeparated_shortCNF α) with hb0 | hb
                    · exact Or.inl hb0
                    · exact Or.inr fun e he ↦
                        (Ordinal.ksFundSeq_lt hlim.pos hγ_eps a₀).le.trans (hb e he)
                  rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_b, Ordinal.cnfCoeff_nadd] at he₂
                  rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
                  · rw [Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
                      Ordinal.cnfDecAt_apply] at h1
                    have h1' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                      rw [Finsupp.mem_support_iff]; split_ifs at h1 <;> omega
                    exact hsep0 e₁ he₁ e₂ h1'
                  · have h1 : (Ordinal.omega0.{u} ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) a₀ :
                        Ordinal.{u}) = Ordinal.omega0.{u} ^
                        Ordinal.ksFundSeq (Ordinal.shortCNFExp α) a₀ * (Nat.cast 1 : Ordinal.{u}) :=
                      by simp
                    rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                      Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at h2
                    subst h2
                    exact (Ordinal.ksFundSeq_lt hlim.pos hγ_eps a₀).le.trans
                      (hsep0 e₁ he₁ _ (Ordinal.shortCNFExp_mem_support hα0))
                · rw [Ordinal.ksFundSeq_of_succ_shortCNFExp hα0 hα hexp0 hlim] at he₂
                  rcases eq_or_ne a₀ 0 with ha0_ne | ha0_ne
                  · rw [ha0_ne, Nat.cast_zero, mul_zero, add_zero, Ordinal.cnfCoeff_shortCNFBase,
                      Finsupp.mem_support_iff, Ordinal.cnfDecAt_apply] at he₂
                    have he₂' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                      rw [Finsupp.mem_support_iff]; split_ifs at he₂ <;> omega
                    exact hsep0 e₁ he₁ e₂ he₂'
                  · have hsep_b : Ordinal.CNFSeparated (Ordinal.shortCNFBase α)
                        (Ordinal.omega0.{u} ^ Ordinal.ordPred (Ordinal.shortCNFExp α) *
                          (Nat.cast a₀ : Ordinal.{u})) := by
                      right
                      rcases eq_or_ne (Ordinal.shortCNFBase α) 0 with hb0 | hbne
                      · exact Or.inl hb0
                      · right
                        intro a ha b hb
                        rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                          Finsupp.support_single _ ha0_ne, Finset.mem_singleton] at hb
                        subst hb
                        rcases Ordinal.cnfSeparated_opow_right_iff.mp
                            (Ordinal.cnfSeparated_shortCNF α) with hb0 | hb'
                        · exact (hbne hb0).elim
                        · have hpred_lt : Ordinal.ordPred (Ordinal.shortCNFExp α) <
                              Ordinal.shortCNFExp α := by
                            induction hγ : Ordinal.shortCNFExp α using Ordinal.limitRecOn with
                            | zero => exact (hexp0 hγ).elim
                            | add_one δ _ => rw [Ordinal.ordPred_add_one]; exact lt_add_one δ
                            | limit δ hl _ => exact (hlim (hγ ▸ hl)).elim
                          exact hpred_lt.le.trans (hb' a ha)
                    rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_b,
                      Ordinal.cnfCoeff_nadd] at he₂
                    rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
                    · rw [Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
                        Ordinal.cnfDecAt_apply] at h1
                      have h1' : e₂ ∈ (Ordinal.cnfCoeff α).support := by
                        rw [Finsupp.mem_support_iff]; split_ifs at h1 <;> omega
                      exact hsep0 e₁ he₁ e₂ h1'
                    · rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                        Finsupp.support_single _ ha0_ne, Finset.mem_singleton] at h2
                      subst h2
                      have hpred_lt : Ordinal.ordPred (Ordinal.shortCNFExp α) <
                          Ordinal.shortCNFExp α := by
                        induction hγ : Ordinal.shortCNFExp α using Ordinal.limitRecOn with
                        | zero => exact (hexp0 hγ).elim
                        | add_one δ _ => rw [Ordinal.ordPred_add_one]; exact lt_add_one δ
                        | limit δ hl _ => exact (hlim (hγ ▸ hl)).elim
                      exact hpred_lt.le.trans
                        (hsep0 e₁ he₁ _ (Ordinal.shortCNFExp_mem_support hα0))
        rw [IsKSLarge, ksEval_cons_min' hAne] at hA
        exact ih A' (erase_ssubset (min'_mem A hAne)) (Ordinal.ksFundSeq_lt_epsilon0 hα a₀)
          hsep' (hAB.subset (erase_subset _ _) Subset.rfl) hA

end Finset

end KetonenSolovayLargeness

section OmegaPowerAndPrimrec

universe u

namespace Ordinal

/-- Fast-growing iteration hierarchy $F_n(x)$ matching $\omega^n$-largeness:
$F_0(x) = x + 1$ and $F_{n+1}(x) = F_n^{[x]}(x)$. -/
def ksFast : ℕ → ℕ → ℕ
  | 0, x => x + 1
  | n + 1, x => (ksFast n)^[x] x

@[simp, grind =]
lemma ksFast_zero (x : ℕ) : ksFast 0 x = x + 1 := rfl

lemma ksFast_succ (n x : ℕ) : ksFast (n + 1) x = (ksFast n)^[x] x := rfl

lemma ksFast_one (x : ℕ) : ksFast 1 x = 2 * x := by
  rw [ksFast_succ]
  have hiter : ∀ k y : ℕ, (ksFast 0)^[k] y = y + k := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ m ih => intro y; rw [Function.iterate_succ_apply', ih]; simp [ksFast_zero]; omega
  rw [hiter]
  omega

lemma ksFast_two (x : ℕ) : ksFast 2 x = x * 2 ^ x := by
  rw [ksFast_succ]
  have hiter : ∀ k y : ℕ, (ksFast 1)^[k] y = y * 2 ^ k := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, ksFast_one, pow_succ]
      ring
  exact hiter x x

/-- At level `0`, $x < F_0(x)$ holds for every $x \in \mathbb{N}$. -/
lemma ksFast_zero_gt_self (x : ℕ) : x < ksFast 0 x :=
  Nat.lt_succ_self x

private lemma ksFast_strictMono_and_gt (n : ℕ) :
    StrictMono (ksFast n) ∧ ∀ {x : ℕ}, 1 ≤ x → x < ksFast n x := by
  induction n with
  | zero =>
    exact ⟨fun x y hxy ↦ Nat.add_lt_add_right hxy 1, fun _ ↦ Nat.lt_succ_self _⟩
  | succ m ih =>
    rcases ih with ⟨hmono, hgt⟩
    have hiter_le : ∀ (k y : ℕ), 1 ≤ y → y ≤ (ksFast m)^[k] y := by
      intro k
      induction k with
      | zero => intro y _; simp
      | succ r ihk =>
        intro y hy
        have hyr : 1 ≤ (ksFast m)^[r] y := hy.trans (ihk y hy)
        rw [Function.iterate_succ_apply']
        exact (ihk y hy).trans (hgt hyr).le
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hy1 : 1 ≤ y := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le x) hxy)
      calc ksFast (m + 1) x = (ksFast m)^[x] x := rfl
        _ < (ksFast m)^[x] y := (hmono.iterate x) hxy
        _ ≤ (ksFast m)^[x] ((ksFast m)^[y - x] y) :=
            (hmono.iterate x).monotone (hiter_le (y - x) y hy1)
        _ = (ksFast m)^[x + (y - x)] y :=
            (Function.iterate_add_apply (ksFast m) x (y - x) y).symm
        _ = ksFast (m + 1) y := by rw [ksFast_succ, Nat.add_sub_of_le hxy.le]
    · intro x hx
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hx) with ⟨k, rfl⟩
      rw [ksFast_succ, Function.iterate_succ_apply']
      have hk1 : 1 ≤ (ksFast m)^[k] (k + 1) :=
        (Nat.succ_pos k).trans_le (hiter_le k (k + 1) (Nat.succ_pos k))
      exact (hiter_le k (k + 1) (Nat.succ_pos k)).trans_lt (hgt hk1)

/-- Each level $x \mapsto F_n(x)$ of the fast-growing hierarchy is strictly increasing. -/
lemma ksFast_strictMono (n : ℕ) : StrictMono (ksFast n) :=
  (ksFast_strictMono_and_gt n).1

/-- Strict inflation $x < F_n(x)$ for every $n \in \mathbb{N}$ and $x \ge 1$. -/
lemma ksFast_gt_self (n : ℕ) {x : ℕ} (hx : 1 ≤ x) : x < ksFast n x :=
  (ksFast_strictMono_and_gt n).2 hx

private lemma ksFast_iterate_le_self (n k : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    y ≤ (ksFast n)^[k] y := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (ksFast_gt_self n (hy.trans ih)).le

private lemma ksFast_iterate_mono_steps (n : ℕ) {a b : ℕ} (hab : a ≤ b)
    {y : ℕ} (hy : 1 ≤ y) :
    (ksFast n)^[a] y ≤ (ksFast n)^[b] y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Function.iterate_add_apply]
  exact ((ksFast_strictMono n).iterate a).monotone (ksFast_iterate_le_self n d hy)

/-- Monotonicity of $F_n(x)$ in the hierarchy index $n$ for $x \ge 1$. -/
lemma ksFast_mono_level {m n : ℕ} (hmn : m ≤ n) {x : ℕ} (hx : 1 ≤ x) :
    ksFast m x ≤ ksFast n x := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    have h1 : ksFast k x = (ksFast k)^[1] x := rfl
    rw [h1, ksFast_succ]
    exact ksFast_iterate_mono_steps k hx hx

private lemma le_ksFast_two_apply (n : ℕ) : n ≤ ksFast n 2 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hstep : ksFast m 2 < ksFast (m + 1) 2 := by
      rw [ksFast_succ, Function.iterate_succ_apply', Function.iterate_one]
      exact ksFast_gt_self m ((by decide : 1 ≤ 2).trans (ksFast_gt_self m (by decide)).le)
    exact Nat.succ_le_of_lt (ih.trans_lt hstep)

private lemma nat_pair_le_sq_succ (a b : ℕ) : Nat.pair a b ≤ (max a b + 1) ^ 2 := by
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  rw [Nat.pair]
  split_ifs
  · nlinarith
  · nlinarith

private lemma sq_succ_le_ksFast_three {y : ℕ} (hy : 2 ≤ y) :
    (y + 1) ^ 2 ≤ ksFast 3 y := by
  have hpow : y + 1 ≤ y * 2 ^ y := by
    have h2 : 4 ≤ 2 ^ y :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.zero_lt_two hy)
    nlinarith
  have hpow2 : y + 1 ≤ 2 ^ (y * 2 ^ y) :=
    hpow.trans Nat.lt_two_pow_self.le
  calc (y + 1) ^ 2 = (y + 1) * (y + 1) := sq (y + 1)
    _ ≤ (y * 2 ^ y) * 2 ^ (y * 2 ^ y) := Nat.mul_le_mul hpow hpow2
    _ = (ksFast 2)^[2] y := by
        rw [Function.iterate_succ_apply', Function.iterate_one, ksFast_two, ksFast_two]
    _ ≤ (ksFast 2)^[y] y := ksFast_iterate_mono_steps 2 hy (by omega)
    _ = ksFast 3 y := rfl

private theorem exists_ksFast_domination_of_primrec {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ n : ℕ, ∀ x : ℕ, 2 ≤ x → g x ≤ ksFast n x := by
  induction hg with
  | zero =>
    exact ⟨0, fun x _ ↦ Nat.zero_le _⟩
  | succ =>
    exact ⟨0, fun x _ ↦ le_rfl⟩
  | left =>
    exact ⟨0, fun x _ ↦ (Nat.unpair_left_le x).trans (Nat.le_succ x)⟩
  | right =>
    exact ⟨0, fun x _ ↦ (Nat.unpair_right_le x).trans (Nat.le_succ x)⟩
  | @pair f h _ _ ihf ihh =>
    obtain ⟨n₁, hn₁⟩ := ihf
    obtain ⟨n₂, hn₂⟩ := ihh
    let m := max n₁ n₂
    let k := max m 3
    refine ⟨k + 1, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by omega
    set y := ksFast m x
    have hy2 : 2 ≤ y := hx.trans (ksFast_gt_self m hx1).le
    have hfy : f x ≤ y := (hn₁ x hx).trans (ksFast_mono_level (le_max_left n₁ n₂) hx1)
    have hhy : h x ≤ y := (hn₂ x hx).trans (ksFast_mono_level (le_max_right n₁ n₂) hx1)
    calc Nat.pair (f x) (h x) ≤ (max (f x) (h x) + 1) ^ 2 := nat_pair_le_sq_succ _ _
      _ ≤ (y + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hfy hhy)) 2
      _ ≤ ksFast 3 y := sq_succ_le_ksFast_three hy2
      _ ≤ ksFast k (ksFast k x) :=
          (ksFast_mono_level (le_max_right m 3) (by omega)).trans
            ((ksFast_strictMono k).monotone (ksFast_mono_level (le_max_left m 3) hx1))
      _ = (ksFast k)^[2] x := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
      _ ≤ (ksFast k)^[x] x := ksFast_iterate_mono_steps k hx hx1
      _ = ksFast (k + 1) x := rfl
  | @comp f h _ _ ihf ihh =>
    obtain ⟨n₁, hn₁⟩ := ihf
    obtain ⟨n₂, hn₂⟩ := ihh
    let c := max (f 0) (f 1)
    let k := max (max n₁ n₂) c
    refine ⟨k + 1, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by omega
    by_cases hh2 : 2 ≤ h x
    · have hh_le : h x ≤ ksFast k x :=
        (hn₂ x hx).trans (ksFast_mono_level (le_max_right n₁ n₂ |>.trans (le_max_left _ _)) hx1)
      calc f (h x) ≤ ksFast n₁ (h x) := hn₁ (h x) hh2
        _ ≤ ksFast k (h x) :=
            ksFast_mono_level (le_max_left n₁ n₂ |>.trans (le_max_left _ _)) (by omega)
        _ ≤ ksFast k (ksFast k x) := (ksFast_strictMono k).monotone hh_le
        _ = (ksFast k)^[2] x := by
            rw [Function.iterate_succ_apply', Function.iterate_one]
        _ ≤ (ksFast k)^[x] x := ksFast_iterate_mono_steps k hx hx1
        _ = ksFast (k + 1) x := rfl
    · have hfc : f (h x) ≤ c := by
        have h01 : h x = 0 ∨ h x = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0]; exact le_max_left _ _
        · rw [h1]; exact le_max_right _ _
      calc f (h x) ≤ c := hfc
        _ ≤ k := le_max_right _ _
        _ ≤ ksFast k 2 := le_ksFast_two_apply k
        _ ≤ ksFast k x := (ksFast_strictMono k).monotone hx
        _ ≤ ksFast (k + 1) x := ksFast_mono_level (Nat.le_succ k) hx1
  | @prec f h _ _ ihf ihh =>
    obtain ⟨n₁, hn₁⟩ := ihf
    obtain ⟨n₂, hn₂⟩ := ihh
    let c₀ := max (f 0) (f 1)
    let c₁ := max (h 0) (h 1)
    let k := max (max n₁ n₂) (max 3 (max c₀ c₁))
    refine ⟨k + 3, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by omega
    have hf_all : ∀ u : ℕ, f u ≤ ksFast k (max u 2) := by
      intro u
      by_cases hu2 : 2 ≤ u
      · rw [max_eq_left hu2]
        exact (hn₁ u hu2).trans
          (ksFast_mono_level ((le_max_left n₁ n₂).trans (le_max_left _ _)) (by omega))
      · rw [max_eq_right (by omega)]
        have hfu : f u ≤ c₀ := by
          have : u = 0 ∨ u = 1 := by omega
          rcases this with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        exact hfu.trans (((le_max_left c₀ c₁).trans (le_max_right 3 _)).trans
          ((le_max_right _ _).trans (le_ksFast_two_apply k)))
    have hh_all : ∀ u : ℕ, h u ≤ ksFast k (max u 2) := by
      intro u
      by_cases hu2 : 2 ≤ u
      · rw [max_eq_left hu2]
        exact (hn₂ u hu2).trans
          (ksFast_mono_level ((le_max_right n₁ n₂).trans (le_max_left _ _)) (by omega))
      · rw [max_eq_right (by omega)]
        have hhu : h u ≤ c₁ := by
          have : u = 0 ∨ u = 1 := by omega
          rcases this with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        exact hhu.trans (((le_max_right c₀ c₁).trans (le_max_right 3 _)).trans
          ((le_max_right _ _).trans (le_ksFast_two_apply k)))
    set z := x.unpair.1
    set m := x.unpair.2
    have hz_le : z ≤ x := Nat.unpair_left_le x
    have hm_le : m ≤ x := Nat.unpair_right_le x
    let a : ℕ → ℕ := fun y ↦ y.rec (f z) fun r IH ↦ h (Nat.pair z (Nat.pair r IH))
    have ha_bound : ∀ y : ℕ, y ≤ x → a y ≤ (ksFast (k + 1))^[y] (ksFast k x) := by
      intro y
      induction y with
      | zero =>
        intro _
        simp only [a, Nat.rec_zero, Function.iterate_zero_apply]
        exact (hf_all z).trans ((ksFast_strictMono k).monotone (max_le hz_le hx))
      | succ r ihy =>
        intro hr
        set B := (ksFast (k + 1))^[r] (ksFast k x)
        have hx_lt_kx : x < ksFast k x := ksFast_gt_self k hx1
        have hkx_le_B : ksFast k x ≤ B :=
          ksFast_iterate_le_self (k + 1) r (hx1.trans hx_lt_kx.le)
        have hB2 : 2 ≤ B := by omega
        have hB3 : 3 ≤ B := by omega
        have hB1 : 1 ≤ B := by omega
        have har : a r ≤ B := ihy (by omega)
        have hzB : z ≤ B := by omega
        have hrB : r ≤ B := by omega
        have hpair1 : Nat.pair r (a r) ≤ ksFast k B := by
          calc Nat.pair r (a r) ≤ (max r (a r) + 1) ^ 2 := nat_pair_le_sq_succ _ _
            _ ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ (max_le hrB har)) 2
            _ ≤ ksFast 3 B := sq_succ_le_ksFast_three hB2
            _ ≤ ksFast k B :=
                ksFast_mono_level ((le_max_left 3 _).trans (le_max_right _ _)) hB1
        have hBkB : B ≤ ksFast k B := (ksFast_gt_self k hB1).le
        have hpair2 : Nat.pair z (Nat.pair r (a r)) ≤ ksFast k (ksFast k B) := by
          calc Nat.pair z (Nat.pair r (a r))
              ≤ (max z (Nat.pair r (a r)) + 1) ^ 2 := nat_pair_le_sq_succ _ _
            _ ≤ (ksFast k B + 1) ^ 2 :=
                Nat.pow_le_pow_left (Nat.succ_le_succ (max_le (hzB.trans hBkB) hpair1)) 2
            _ ≤ ksFast 3 (ksFast k B) := sq_succ_le_ksFast_three (hB2.trans hBkB)
            _ ≤ ksFast k (ksFast k B) :=
                ksFast_mono_level ((le_max_left 3 _).trans (le_max_right _ _)) (hB1.trans hBkB)
        have hu2 : 2 ≤ ksFast k (ksFast k B) :=
          (hB2.trans hBkB).trans (ksFast_gt_self k (hB1.trans hBkB)).le
        have h3_le : (ksFast k)^[3] B ≤ ksFast (k + 1) B :=
          ksFast_iterate_mono_steps k hB3 hB1
        calc a (r + 1) = h (Nat.pair z (Nat.pair r (a r))) := rfl
          _ ≤ ksFast k (max (Nat.pair z (Nat.pair r (a r))) 2) := hh_all _
          _ ≤ ksFast k (ksFast k (ksFast k B)) :=
              (ksFast_strictMono k).monotone (max_le hpair2 hu2)
          _ = (ksFast k)^[3] B := by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
          _ ≤ ksFast (k + 1) B := h3_le
          _ = (ksFast (k + 1))^[r + 1] (ksFast k x) :=
              (Function.iterate_succ_apply' (ksFast (k + 1)) r (ksFast k x)).symm
    have hkx_le : ksFast k x ≤ ksFast (k + 1) x := ksFast_mono_level (Nat.le_succ k) hx1
    have hx_succ_le : x + 1 ≤ ksFast (k + 2) x :=
      ksFast_mono_level (Nat.zero_le (k + 2)) hx1
    have hg_eq : Nat.unpaired
        (fun z n ↦ n.rec (f z) fun r IH ↦ h (Nat.pair z (Nat.pair r IH))) x = a m := rfl
    calc Nat.unpaired (fun z n ↦ n.rec (f z) fun r IH ↦ h (Nat.pair z (Nat.pair r IH))) x
        = a m := hg_eq
      _ ≤ (ksFast (k + 1))^[m] (ksFast k x) := ha_bound m hm_le
      _ ≤ (ksFast (k + 1))^[m] (ksFast (k + 1) x) :=
          ((ksFast_strictMono (k + 1)).iterate m).monotone hkx_le
      _ = (ksFast (k + 1))^[m + 1] x :=
          (Function.iterate_succ_apply (ksFast (k + 1)) m x).symm
      _ ≤ (ksFast (k + 1))^[x + 1] x :=
          ksFast_iterate_mono_steps (k + 1) (Nat.succ_le_succ hm_le) hx1
      _ ≤ (ksFast (k + 1))^[x + 1] (x + 1) :=
          ((ksFast_strictMono (k + 1)).iterate (x + 1)).monotone (Nat.le_succ x)
      _ = ksFast (k + 2) (x + 1) := rfl
      _ ≤ ksFast (k + 2) (ksFast (k + 2) x) :=
          (ksFast_strictMono (k + 2)).monotone hx_succ_le
      _ = (ksFast (k + 2))^[2] x := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
      _ ≤ (ksFast (k + 2))^[x] x := ksFast_iterate_mono_steps (k + 2) hx hx1
      _ = ksFast (k + 3) x := rfl

end Ordinal

namespace Finset

/-- Characterization of $\omega^0$-largeness: $X$ is $1$-large if and only if $X$ is nonempty. -/
theorem isKSLarge_omega0_opow_zero_iff {X : Finset ℕ} :
    IsKSLarge ((Ordinal.omega0.{u}) ^ (0 : Ordinal.{u})) X ↔ X.Nonempty := by
  rw [Ordinal.opow_zero, ← Nat.cast_one, isKSLarge_natCast_iff, one_le_card]

/-- Step characterization of $\omega^{n+1}$-largeness: $X$ is $\omega^{n+1}$-large if and only if
$X$ is nonempty and $X \setminus \{\min X\}$ is $\omega^n \cdot \min X$-large. -/
theorem isKSLarge_omega0_opow_succ_iff {n : ℕ} {X : Finset ℕ} :
    IsKSLarge ((Ordinal.omega0.{u}) ^ ((n : Ordinal.{u}) + 1)) X ↔
      ∃ hX : X.Nonempty,
        IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (X.min' hX) : Ordinal.{u}))
          (X.erase (X.min' hX)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [IsKSLarge]
  · have hn_eps : (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
      (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)
    refine ⟨fun h ↦ ⟨hX, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · rw [IsKSLarge, ksEval_cons_min' hX, Ordinal.ksFundSeq_opow_succ hn_eps] at h
      exact h
    · rw [IsKSLarge, ksEval_cons_min' hX, Ordinal.ksFundSeq_opow_succ hn_eps]
      exact h

private lemma omega0_opow_mul_natCast_lt_epsilon0 (n k : ℕ) :
    (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u}) <
      Ordinal.epsilon.{u} 0 := by
  have hn_eps : (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)
  have h1 : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0 hn_eps
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [Nat.cast_succ, mul_add_one]
    exact Ordinal.add_lt_epsilon0 ihm h1

/-- Block characterization of $\omega^n \cdot k$-largeness: $X$ is $\omega^n \cdot k$-large if and
only if $X$ contains $k$ strictly ordered $\omega^n$-large blocks $B_0 < B_1 < \dots < B_{k-1}$. -/
theorem isKSLarge_omega0_opow_mul_iff {n k : ℕ} {X : Finset ℕ} :
    IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u})) X ↔
      ∃ B : Fin k → Finset ℕ,
        (∀ i, B i ⊆ X) ∧
        (∀ i j, i < j → StrictBlockLT (B i) (B j)) ∧
        (∀ i, IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (B i)) := by
  have hn_eps : (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)
  have hα : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0 hn_eps
  induction k generalizing X with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, isKSLarge_zero, true_iff]
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have hβ : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast m : Ordinal.{u}) <
        Ordinal.epsilon.{u} 0 := omega0_opow_mul_natCast_lt_epsilon0 n m
    have hsep : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast m : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) := by
      rw [Ordinal.cnfSeparated_opow_right_iff]
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Or.inl (by simp)
      · right
        intro e he
        rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
          Finsupp.support_single _ hm0, mem_singleton] at he
        exact he.ge
    rw [Nat.cast_succ, mul_add_one, isKSLarge_add_iff_of_cnfSeparated hβ hα hsep]
    constructor
    · rintro ⟨A, C, hAX, hCX, hAC, hA, hC⟩
      obtain ⟨B', hB'_sub, hB'_lt, hB'_large⟩ := ih.mp hC
      refine ⟨Fin.cons A B', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hAX (fun j ↦ (hB'_sub j).trans hCX) i
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · intro hij; exact (lt_irrefl _ hij).elim
          · intro _; exact hAC.subset Subset.rfl (hB'_sub j')
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · intro hij; exact (Nat.not_lt_zero _ hij).elim
          · intro hij; exact hB'_lt i' j' (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        exact Fin.cases hA hB'_large i
    · rintro ⟨B, hB_sub, hB_lt, hB_large⟩
      let B' : Fin m → Finset ℕ := fun i ↦ B i.succ
      refine ⟨B 0, univ.biUnion B', hB_sub 0, biUnion_subset.mpr fun i _ ↦ hB_sub i.succ,
        StrictBlockLT.biUnion_right fun i _ ↦ hB_lt 0 i.succ (Fin.succ_pos i), hB_large 0, ?_⟩
      exact ih.mpr ⟨B', fun i ↦ subset_biUnion_of_mem B' (mem_univ i),
        fun i j hij ↦ hB_lt i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
        fun i ↦ hB_large i.succ⟩

private lemma isKSLarge_omega0_opow_of_succ {n : ℕ} {X : Finset ℕ}
    (hX : IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) X) :
    IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X := by
  have hn_eps : (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)
  have hα : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0 hn_eps
  rw [Nat.cast_succ, isKSLarge_omega0_opow_succ_iff] at hX
  obtain ⟨hne, hX'⟩ := hX
  rcases eq_or_ne (X.min' hne) 0 with hmin0 | hmin_ne
  · have h0_sub : ({0} : Finset ℕ) ⊆ X := singleton_subset_iff.mpr (hmin0 ▸ min'_mem X hne)
    have h0_large : IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) {0} := by
      cases n with
      | zero =>
        rw [Nat.cast_zero, Ordinal.opow_zero, ← Nat.cast_one, isKSLarge_natCast_iff]
        simp
      | succ m =>
        have hm_eps : (m : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
          (Ordinal.natCast_lt_omega0 m).trans (Ordinal.omega0_lt_epsilon 0)
        rw [IsKSLarge, ksEval_singleton, Nat.cast_succ, Ordinal.ksFundSeq_opow_succ hm_eps,
          Nat.cast_zero, mul_zero]
    exact h0_large.mono_subset hα h0_sub
  · obtain ⟨B, hB_sub, _, hB_large⟩ := isKSLarge_omega0_opow_mul_iff.mp hX'
    let i0 : Fin (X.min' hne) := ⟨0, Nat.pos_of_ne_zero hmin_ne⟩
    exact (hB_large i0).mono_subset hα ((hB_sub i0).trans (erase_subset _ _))

/-- Monotonicity of $\omega^n$-largeness in the exponent $n$: if $m \le n$ and $X$ is
$\omega^n$-large, then $X$ is $\omega^m$-large. -/
theorem isKSLarge_omega0_opow_mono {m n : ℕ} (hmn : m ≤ n) {X : Finset ℕ}
    (hX : IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X) :
    IsKSLarge ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u})) X := by
  induction hmn with
  | refl => exact hX
  | @step k _ ih => exact ih (isKSLarge_omega0_opow_of_succ hX)

/-- Explicit linear lower bound on the upper endpoint of an $\omega$-large interval $(x, y]$:
if $(x, y]$ is $\omega$-large, then $2 x + 1 \le y$. -/
theorem le_max'_of_isKSLarge_Ioc_omega0 {x y : ℕ}
    (h : IsKSLarge (Ordinal.omega0.{u}) (Ioc x y)) :
    2 * x + 1 ≤ y := by
  obtain ⟨hne, hlt⟩ := isKSLarge_omega0_iff.mp h
  have hxy : x < y := nonempty_Ioc.mp hne
  have hmin : (Ioc x y).min' hne = x + 1 := by
    apply le_antisymm
    · exact min'_le _ (x + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self x, hxy⟩)
    · exact (le_min'_iff _ _).mpr fun z hz ↦ (mem_Ioc.mp hz).1
  rw [hmin, Nat.card_Ioc] at hlt
  omega

/-- Explicit exponential lower bound on the upper endpoint of an $\omega^2$-large interval
$(x, y]$: if $(x, y]$ is $\omega^2$-large, then $x \cdot 2^x < y$. -/
theorem le_max'_of_isKSLarge_Ioc_omega0_sq {x y : ℕ}
    (h : IsKSLarge ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u})) (Ioc x y)) :
    x * 2 ^ x < y := by
  have hω_eps : (Ordinal.omega0.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.omega0_lt_epsilon 0
  have h2 : (2 : Ordinal.{u}) = ((1 : ℕ) : Ordinal.{u}) + 1 := by norm_num
  rw [h2] at h
  obtain ⟨hne, herase⟩ := isKSLarge_omega0_opow_succ_iff.mp h
  have hxy : x < y := nonempty_Ioc.mp hne
  have hmin : (Ioc x y).min' hne = x + 1 := by
    apply le_antisymm
    · exact min'_le _ (x + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self x, hxy⟩)
    · exact (le_min'_iff _ _).mpr fun z hz ↦ (mem_Ioc.mp hz).1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hxy]
  · have herase_eq : (Ioc x y).erase (x + 1) = Ioc (x + 1) y := by
      ext z
      simp only [mem_erase, mem_Ioc]
      omega
    rw [hmin, herase_eq] at herase
    obtain ⟨B, hB_sub, hB_lt, hB_large⟩ := isKSLarge_omega0_opow_mul_iff.mp herase
    have hB_large' : ∀ i : Fin (x + 1), IsKSLarge (Ordinal.omega0.{u}) (B i) := fun i ↦ by
      simpa [Nat.cast_one, Ordinal.opow_one] using hB_large i
    have hB_ne : ∀ i : Fin (x + 1), (B i).Nonempty := by
      intro i
      rcases (B i).eq_empty_or_nonempty with hemp | hne_i
      · have hBi := hB_large' i
        rw [hemp] at hBi
        exact (not_isKSLarge_empty Ordinal.omega0_pos hBi).elim
      · exact hne_i
    have hblock_step : ∀ i : Fin (x + 1),
        2 * (B i).min' (hB_ne i) ≤ (B i).max' (hB_ne i) := by
      intro i
      set z := (B i).min' (hB_ne i)
      set w := (B i).max' (hB_ne i)
      have hz_mem : z ∈ Ioc (x + 1) y := hB_sub i (min'_mem _ (hB_ne i))
      have hz_pos : 1 ≤ z := by have := (mem_Ioc.mp hz_mem).1; omega
      have hsub_Ioc : B i ⊆ Ioc (z - 1) w := by
        intro u hu
        rw [mem_Ioc]
        have hzu : z ≤ u := min'_le _ u hu
        have huw : u ≤ w := le_max' _ u hu
        exact ⟨by omega, huw⟩
      have hIoc_large : IsKSLarge (Ordinal.omega0.{u}) (Ioc (z - 1) w) :=
        (hB_large' i).mono_subset hω_eps hsub_Ioc
      obtain ⟨hne_zw, hlt_zw⟩ := isKSLarge_omega0_iff.mp hIoc_large
      have hzw_lt : z - 1 < w := nonempty_Ioc.mp hne_zw
      have hmin_zw : (Ioc (z - 1) w).min' hne_zw = z - 1 + 1 := by
        apply le_antisymm
        · exact min'_le _ (z - 1 + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self (z - 1), hzw_lt⟩)
        · exact (le_min'_iff _ _).mpr fun u hu ↦ (mem_Ioc.mp hu).1
      rw [hmin_zw, Nat.card_Ioc] at hlt_zw
      omega
    have hmax_growth : ∀ k (hk : k < x + 1),
        2 ^ (k + 1) * (x + 2) ≤ (B ⟨k, hk⟩).max' (hB_ne ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hz0_mem : (B ⟨0, hk⟩).min' (hB_ne ⟨0, hk⟩) ∈ Ioc (x + 1) y :=
          hB_sub ⟨0, hk⟩ (min'_mem _ (hB_ne ⟨0, hk⟩))
        have hz0_ge : x + 2 ≤ (B ⟨0, hk⟩).min' (hB_ne ⟨0, hk⟩) := by
          have := (mem_Ioc.mp hz0_mem).1; omega
        have h0 := hblock_step ⟨0, hk⟩
        calc 2 ^ (0 + 1) * (x + 2) = 2 * (x + 2) := by ring
          _ ≤ 2 * (B ⟨0, hk⟩).min' (hB_ne ⟨0, hk⟩) := Nat.mul_le_mul_left 2 hz0_ge
          _ ≤ (B ⟨0, hk⟩).max' (hB_ne ⟨0, hk⟩) := h0
      | succ r ihr =>
        intro hk
        have hr : r < x + 1 := Nat.lt_of_succ_lt hk
        have hlt_blk : (B ⟨r, hr⟩).max' (hB_ne ⟨r, hr⟩) <
            (B ⟨r + 1, hk⟩).min' (hB_ne ⟨r + 1, hk⟩) :=
          (strictBlockLT_iff_max'_lt_min' (hB_ne ⟨r, hr⟩) (hB_ne ⟨r + 1, hk⟩)).mp
            (hB_lt ⟨r, hr⟩ ⟨r + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
        have hstep_r := hblock_step ⟨r + 1, hk⟩
        calc 2 ^ (r + 1 + 1) * (x + 2) = 2 * (2 ^ (r + 1) * (x + 2)) := by
              rw [pow_succ']; ring
          _ ≤ 2 * (B ⟨r, hr⟩).max' (hB_ne ⟨r, hr⟩) :=
              Nat.mul_le_mul_left 2 (ihr hr)
          _ ≤ 2 * (B ⟨r + 1, hk⟩).min' (hB_ne ⟨r + 1, hk⟩) := by omega
          _ ≤ (B ⟨r + 1, hk⟩).max' (hB_ne ⟨r + 1, hk⟩) := hstep_r
    have hlast_mem : (B ⟨x, Nat.lt_succ_self x⟩).max' (hB_ne ⟨x, Nat.lt_succ_self x⟩) ∈
        Ioc (x + 1) y :=
      hB_sub ⟨x, Nat.lt_succ_self x⟩ (max'_mem _ (hB_ne ⟨x, Nat.lt_succ_self x⟩))
    have hlast_le_y : (B ⟨x, Nat.lt_succ_self x⟩).max' (hB_ne ⟨x, Nat.lt_succ_self x⟩) ≤ y :=
      (mem_Ioc.mp hlast_mem).2
    have hfinal := hmax_growth x (Nat.lt_succ_self x)
    calc x * 2 ^ x < (x + 2) * (2 * 2 ^ x) := by
          have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
          nlinarith
      _ = 2 ^ (x + 1) * (x + 2) := by rw [pow_succ']; ring
      _ ≤ (B ⟨x, Nat.lt_succ_self x⟩).max' (hB_ne ⟨x, Nat.lt_succ_self x⟩) := hfinal
      _ ≤ y := hlast_le_y

private lemma ksFast_succ_lt_max'_step {m : ℕ}
    (ih : ∀ {Y : Finset ℕ} (hY : Y.Nonempty), 1 ≤ Y.min' hY →
      IsKSLarge ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u})) Y →
      Ordinal.ksFast m (Y.min' hY) ≤ Y.max' hY)
    {X : Finset ℕ} (hX : X.Nonempty) (hmin : 1 ≤ X.min' hX)
    (hlarge : IsKSLarge ((Ordinal.omega0.{u}) ^ (((m + 1) + 1 : ℕ) : Ordinal.{u})) X) :
    Ordinal.ksFast (m + 1) (X.min' hX) < X.max' hX := by
  rw [Nat.cast_succ, isKSLarge_omega0_opow_succ_iff] at hlarge
  obtain ⟨_, hX'⟩ := hlarge
  set x₀ := X.min' hX
  obtain ⟨B, hB_sub, hB_lt, hB_large⟩ := isKSLarge_omega0_opow_mul_iff.mp hX'
  have hm1_pos : (0 : Ordinal.{u}) < (Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) :=
    Ordinal.opow_pos _ Ordinal.omega0_pos
  have hB_ne : ∀ i : Fin x₀, (B i).Nonempty := by
    intro i
    rcases (B i).eq_empty_or_nonempty with hemp | hne_i
    · have hBi := hB_large i
      rw [hemp] at hBi
      exact (not_isKSLarge_empty hm1_pos hBi).elim
    · exact hne_i
  have hiter_min : ∀ k (hk : k < x₀),
      (Ordinal.ksFast m)^[k] (x₀ + 1) ≤ (B ⟨k, hk⟩).min' (hB_ne ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Function.iterate_zero_apply]
      have hmem := hB_sub ⟨0, hk⟩ (min'_mem _ (hB_ne ⟨0, hk⟩))
      rcases mem_erase.mp hmem with ⟨hne, hmemX⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (min'_le X _ hmemX) (Ne.symm hne))
    | succ r ihr =>
      intro hk
      have hr : r < x₀ := Nat.lt_of_succ_lt hk
      have hmem_r := hB_sub ⟨r, hr⟩ (min'_mem _ (hB_ne ⟨r, hr⟩))
      have hr_min1 : 1 ≤ (B ⟨r, hr⟩).min' (hB_ne ⟨r, hr⟩) := by
        rcases mem_erase.mp hmem_r with ⟨hne, hmemX⟩
        have hgt : x₀ < (B ⟨r, hr⟩).min' (hB_ne ⟨r, hr⟩) :=
          lt_of_le_of_ne (min'_le X _ hmemX) (Ne.symm hne)
        omega
      have hih_r : Ordinal.ksFast m ((B ⟨r, hr⟩).min' (hB_ne ⟨r, hr⟩)) ≤
          (B ⟨r, hr⟩).max' (hB_ne ⟨r, hr⟩) :=
        ih (hB_ne ⟨r, hr⟩) hr_min1 (hB_large ⟨r, hr⟩)
      have hlt_blk : (B ⟨r, hr⟩).max' (hB_ne ⟨r, hr⟩) <
          (B ⟨r + 1, hk⟩).min' (hB_ne ⟨r + 1, hk⟩) :=
        (strictBlockLT_iff_max'_lt_min' (hB_ne ⟨r, hr⟩) (hB_ne ⟨r + 1, hk⟩)).mp
          (hB_lt ⟨r, hr⟩ ⟨r + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
      rw [Function.iterate_succ_apply']
      calc Ordinal.ksFast m ((Ordinal.ksFast m)^[r] (x₀ + 1))
          ≤ Ordinal.ksFast m ((B ⟨r, hr⟩).min' (hB_ne ⟨r, hr⟩)) :=
            (Ordinal.ksFast_strictMono m).monotone (ihr hr)
        _ ≤ (B ⟨r, hr⟩).max' (hB_ne ⟨r, hr⟩) := hih_r
        _ ≤ (B ⟨r + 1, hk⟩).min' (hB_ne ⟨r + 1, hk⟩) := hlt_blk.le
  set last : Fin x₀ := ⟨x₀ - 1, Nat.sub_lt hmin Nat.one_pos⟩
  have hlast_mem := hB_sub last (min'_mem _ (hB_ne last))
  have hlast_min1 : 1 ≤ (B last).min' (hB_ne last) := by
    rcases mem_erase.mp hlast_mem with ⟨hne, hmemX⟩
    have hgt : x₀ < (B last).min' (hB_ne last) :=
      lt_of_le_of_ne (min'_le X _ hmemX) (Ne.symm hne)
    omega
  have hlast_max_le : (B last).max' (hB_ne last) ≤ X.max' hX :=
    le_max' X _ (mem_of_mem_erase (hB_sub last (max'_mem _ (hB_ne last))))
  have hstep_eq : (Ordinal.ksFast m)^[x₀] (x₀ + 1) =
      Ordinal.ksFast m ((Ordinal.ksFast m)^[x₀ - 1] (x₀ + 1)) := by
    have hx0_sub : (x₀ - 1) + 1 = x₀ := Nat.sub_add_cancel hmin
    calc (Ordinal.ksFast m)^[x₀] (x₀ + 1)
        = (Ordinal.ksFast m)^[(x₀ - 1) + 1] (x₀ + 1) := by rw [hx0_sub]
      _ = Ordinal.ksFast m ((Ordinal.ksFast m)^[x₀ - 1] (x₀ + 1)) :=
          Function.iterate_succ_apply' (Ordinal.ksFast m) (x₀ - 1) (x₀ + 1)
  calc Ordinal.ksFast (m + 1) x₀ = (Ordinal.ksFast m)^[x₀] x₀ := rfl
    _ < (Ordinal.ksFast m)^[x₀] (x₀ + 1) :=
        ((Ordinal.ksFast_strictMono m).iterate x₀) (Nat.lt_succ_self x₀)
    _ = Ordinal.ksFast m ((Ordinal.ksFast m)^[x₀ - 1] (x₀ + 1)) := hstep_eq
    _ ≤ Ordinal.ksFast m ((B last).min' (hB_ne last)) :=
        (Ordinal.ksFast_strictMono m).monotone
          (hiter_min (x₀ - 1) (Nat.sub_lt hmin Nat.one_pos))
    _ ≤ (B last).max' (hB_ne last) :=
        ih (hB_ne last) hlast_min1 (hB_large last)
    _ ≤ X.max' hX := hlast_max_le

/-- Fast-growing hierarchy lower bound on $\max X$ for $\omega^{n+1}$-large finite sets $X$
with $\min X \ge 1$: $F_n(\min X) \le \max X$. -/
theorem ksFast_le_max'_of_isKSLarge_omega0_opow {n : ℕ} {X : Finset ℕ}
    (hX : X.Nonempty) (hmin : 1 ≤ X.min' hX)
    (hlarge : IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) X) :
    Ordinal.ksFast n (X.min' hX) ≤ X.max' hX := by
  induction n generalizing X with
  | zero =>
    rw [Nat.cast_one, Ordinal.opow_one] at hlarge
    obtain ⟨_, hcard⟩ := isKSLarge_omega0_iff.mp hlarge
    have hsub : X ⊆ Icc (X.min' hX) (X.max' hX) := fun z hz ↦
      mem_Icc.mpr ⟨min'_le X z hz, le_max' X z hz⟩
    have hcard_le : X.card ≤ (Icc (X.min' hX) (X.max' hX)).card := card_le_card hsub
    rw [Nat.card_Icc] at hcard_le
    rw [Ordinal.ksFast_zero]
    omega
  | succ m ih =>
    exact (ksFast_succ_lt_max'_step (fun hY hm hl ↦ ih hY hm hl) hX hmin hlarge).le

/-- Strict fast-growing hierarchy lower bound on $\max X$ for $\omega^{n+2}$-large finite sets $X$
with $\min X \ge 1$: $F_n(\min X) < \max X$. -/
theorem ksFast_lt_max'_of_isKSLarge_omega0_opow {n : ℕ} {X : Finset ℕ}
    (hX : X.Nonempty) (hmin : 1 ≤ X.min' hX)
    (hlarge : IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 2 : ℕ) : Ordinal.{u})) X) :
    Ordinal.ksFast n (X.min' hX) < X.max' hX :=
  (Ordinal.ksFast_mono_level (Nat.le_succ n) hmin).trans_lt
    (ksFast_succ_lt_max'_step (fun hY hm hl ↦ ksFast_le_max'_of_isKSLarge_omega0_opow hY hm hl)
      hX hmin hlarge)

/-- Ketonen–Solovay primitive recursive domination theorem: for every primitive recursive
function $g : \mathbb{N} \to \mathbb{N}$, there exists $n \in \mathbb{N}$ such that every
$\omega^n$-large finite set $X \subseteq \mathbb{N}$ with $\min X \ge 1$ satisfies
$g(\min X) < \max X$. -/
theorem exists_omega0_opow_domination_of_primrec {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ n : ℕ, ∀ {X : Finset ℕ} (hX : X.Nonempty),
      1 ≤ X.min' hX →
      IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X →
      g (X.min' hX) < X.max' hX := by
  obtain ⟨n, hn⟩ := Ordinal.exists_ksFast_domination_of_primrec hg
  let N := max (n + 2) (g 1 + 3)
  refine ⟨N, fun {X} hX hmin hlarge ↦ ?_⟩
  rcases eq_or_lt_of_le hmin with hmin1 | hmin2
  · have hlarge1 : IsKSLarge ((Ordinal.omega0.{u}) ^ ((g 1 + 3 : ℕ) : Ordinal.{u})) X :=
      isKSLarge_omega0_opow_mono (le_max_right _ _) hlarge
    have h3 : ((g 1 + 3 : ℕ) : Ordinal.{u}) = (((g 1 + 2 : ℕ) : Ordinal.{u}) + 1) := by
      rw [Nat.cast_succ]
    rw [h3, isKSLarge_omega0_opow_succ_iff] at hlarge1
    obtain ⟨_, hX'⟩ := hlarge1
    have hX'2 : IsKSLarge ((Ordinal.omega0.{u}) ^ ((g 1 + 2 : ℕ) : Ordinal.{u}))
        (X.erase (X.min' hX)) := by
      simpa [← hmin1] using hX'
    have hX'_ne : (X.erase (X.min' hX)).Nonempty := by
      rcases (X.erase (X.min' hX)).eq_empty_or_nonempty with hemp | hne'
      · have hX'e := hX'2
        rw [hemp] at hX'e
        exact (not_isKSLarge_empty (Ordinal.opow_pos _ Ordinal.omega0_pos) hX'e).elim
      · exact hne'
    have hmin'2 : 2 ≤ (X.erase (X.min' hX)).min' hX'_ne := by
      have hmem := min'_mem _ hX'_ne
      rcases mem_erase.mp hmem with ⟨hne, hmemX⟩
      have hgt : X.min' hX < (X.erase (X.min' hX)).min' hX'_ne :=
        lt_of_le_of_ne (min'_le X _ hmemX) (Ne.symm hne)
      omega
    have hlt := ksFast_lt_max'_of_isKSLarge_omega0_opow hX'_ne (by omega) hX'2
    have hmax_le : (X.erase (X.min' hX)).max' hX'_ne ≤ X.max' hX :=
      le_max' X _ (mem_of_mem_erase (max'_mem _ hX'_ne))
    rw [← hmin1]
    calc g 1 ≤ Ordinal.ksFast (g 1) 2 := Ordinal.le_ksFast_two_apply (g 1)
      _ ≤ Ordinal.ksFast (g 1) ((X.erase (X.min' hX)).min' hX'_ne) :=
          (Ordinal.ksFast_strictMono (g 1)).monotone hmin'2
      _ < (X.erase (X.min' hX)).max' hX'_ne := hlt
      _ ≤ X.max' hX := hmax_le
  · have hlarge2 : IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 2 : ℕ) : Ordinal.{u})) X :=
      isKSLarge_omega0_opow_mono (le_max_left _ _) hlarge
    exact (hn (X.min' hX) hmin2).trans_lt
      (ksFast_lt_max'_of_isKSLarge_omega0_opow hX hmin hlarge2)

end Finset

end OmegaPowerAndPrimrec
