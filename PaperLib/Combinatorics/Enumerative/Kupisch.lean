/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Kupisch Sequences, Nakayama Interval Cartan Matrices, Dyck Area Vectors, and Catalan Bijections

For basic linear Nakayama algebras on the directed path quiver $0 \to 1 \to \cdots \to n - 1$,
the composition lengths $c_i = \ell(P(i))$ of the indecomposable projective modules form a
*Kupisch sequence* (`PaperLib.IsKupischSeq`, `PaperLib.KupischSeq n`) satisfying
$1 \le c_i \le n - i$ and $c_i \le c_{i+1} + 1$, with $\{0, 1\}$ interval Cartan matrix
`PaperLib.Matrix.nakayamaCartan R c` ($C(c)_{i, j} = \mathbf{1}_{i \le j < i + c_i}$). Reversing
indices and shifting by $1$ identifies `PaperLib.KupischSeq n` order-isomorphically with
*Dyck area vectors* (`PaperLib.IsDyckAreaVec`, `PaperLib.DyckAreaVec n`) satisfying $a_i \le i$
and $a_{i+1} \le a_i + 1$. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.IsKupischSeq`, `PaperLib.KupischSeq`, `PaperLib.IsDyckAreaVec`,
  `PaperLib.DyckAreaVec`: bounded distributive lattices of Kupisch sequences and Dyck area vectors
  of length `n`.
* `PaperLib.Matrix.nakayamaCartan`, `PaperLib.KupischSeq.cartanMatrix`: $\{0, 1\}$ interval
  Cartan matrices of Kupisch sequences.
* `PaperLib.DyckAreaVec.orderIsoKupischSeq`, `PaperLib.DyckAreaVec.cast`,
  `PaperLib.DyckAreaVec.graft`, `PaperLib.DyckAreaVec.splitEquiv`: index-reversing order
  isomorphism, length transport, preorder root-grafting, and first-zero splitting bijection.
* `PaperLib.BinaryTree.toDyckAreaVec`, `PaperLib.BinaryTree.treesEquivDyckAreaVec`,
  `PaperLib.BinaryTree.treesEquivKupischSeq`, `PaperLib.DyckWord.equivDyckAreaVec`,
  `PaperLib.DyckWord.equivKupischSeq`: explicit Catalan bijections among rooted binary trees, Dyck
  words, Dyck area vectors, and Kupisch sequences.

## Main results

* `PaperLib.isKupischSeq_succ_iff`, `PaperLib.isDyckAreaVec_succ_iff`: boundary characterizations
  of Kupisch sequences and Dyck area vectors on `Fin (n + 1)`.
* `PaperLib.KupischSeq.isUpperUnitriangular_cartanMatrix`, `PaperLib.KupischSeq.det_cartanMatrix`,
  `PaperLib.KupischSeq.sum_cartanMatrix_nat`, `PaperLib.KupischSeq.cartanMatrix_nat_injective`,
  `PaperLib.KupischSeq.le_iff_cartanMatrix_nat_le`: upper unitriangularity, determinant `1`, row
  sums, injectivity, and entrywise dominance equivalences for Nakayama Cartan matrices.
* `PaperLib.DyckAreaVec.card_eq_catalan`, `PaperLib.KupischSeq.card_eq_catalan`: Catalan
  cardinality formulas `Fintype.card (DyckAreaVec n) = catalan n` and
  `Fintype.card (KupischSeq n) = catalan n`.

## References

* K. R. Fuller, *Generalized uniserial rings and their Kupisch series*, Math. Z. **106** (1968),
  no. 4, 248–260, `doi:10.1007/bf01110273`.
* K. R. Fuller and B. Zimmermann-Huisgen, *On the generalized Nakayama conjecture and the Cartan
  determinant problem*, Trans. Amer. Math. Soc. **294** (1986), no. 2, 679–691,
  `doi:10.1090/s0002-9947-1986-0825739-2`.
* V. Dlab and C. M. Ringel, *Quasi-hereditary algebras*, Illinois J. Math. **33** (1989), no. 2,
  280–291, `doi:10.1215/ijm/1255988725`.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Cambridge University Press, 2006, `doi:10.1017/cbo9780511614309`.
* R. P. Stanley (with S. Fomin), *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511609589`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, `doi:10.1007/978-3-642-59101-3`.
* Wenjie Fang, *Bijective proof of a conjecture on unit interval posets*, arXiv:2212.13040
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BinaryTree Matrix

namespace PaperLib

/-! ### Kupisch sequences, Dyck area vectors, and Nakayama interval Cartan matrices -/

/-- A function `c : Fin n → ℕ` is a *Kupisch sequence of length `n`* if `1 ≤ c i ≤ n - i` for all
`i : Fin n` and `c i ≤ c (i + 1) + 1` whenever `i + 1 < n`. -/
@[expose] def IsKupischSeq {n : ℕ} (c : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ c i ∧ c i ≤ n - i.val) ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n), c i ≤ c ⟨i.val + 1, hi⟩ + 1

/-- Definitional expansion of `IsKupischSeq`. -/
theorem isKupischSeq_def {n : ℕ} (c : Fin n → ℕ) :
    IsKupischSeq c = ((∀ i : Fin n, 1 ≤ c i ∧ c i ≤ n - i.val) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), c i ≤ c ⟨i.val + 1, hi⟩ + 1) := rfl

/-- Equivalence characterization of `IsKupischSeq`. -/
@[grind =] theorem isKupischSeq_iff {n : ℕ} {c : Fin n → ℕ} :
    IsKupischSeq c ↔ (∀ i : Fin n, 1 ≤ c i ∧ c i ≤ n - i.val) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), c i ≤ c ⟨i.val + 1, hi⟩ + 1 := Iff.rfl

/-- Computable decidability of `IsKupischSeq`. -/
instance instDecidablePredIsKupischSeq {n : ℕ} :
    DecidablePred (IsKupischSeq (n := n)) := fun c ↦
  instDecidableAnd (dp := Fintype.decidableForallFintype (p := fun i ↦ 1 ≤ c i ∧ c i ≤ n - i.val))
    (dq := Fintype.decidableForallFintype (p := fun i ↦ ∀ hi, c i ≤ c ⟨i.val + 1, hi⟩ + 1))

namespace IsKupischSeq

/-- Every entry of a Kupisch sequence is at least `1`. -/
theorem one_le {n : ℕ} {c : Fin n → ℕ} (hc : IsKupischSeq c) (i : Fin n) : 1 ≤ c i := (hc.1 i).1

/-- Every entry `c i` of a Kupisch sequence is bounded above by `n - i`. -/
theorem le_sub {n : ℕ} {c : Fin n → ℕ} (hc : IsKupischSeq c) (i : Fin n) : c i ≤ n - i.val :=
  (hc.1 i).2

/-- Adjacent step bound `c i ≤ c (i + 1) + 1` of a Kupisch sequence. -/
theorem step_le {n : ℕ} {c : Fin n → ℕ} (hc : IsKupischSeq c) (i : Fin n) (hi : i.val + 1 < n) :
    c i ≤ c ⟨i.val + 1, hi⟩ + 1 := hc.2 i hi

/-- Coordinatewise `max` preserves `IsKupischSeq`. -/
theorem sup {n : ℕ} {c d : Fin n → ℕ} (hc : IsKupischSeq c) (hd : IsKupischSeq d) :
    IsKupischSeq (fun i ↦ max (c i) (d i)) :=
  ⟨fun i ↦ ⟨(hc.one_le i).trans (le_max_left _ _), max_le (hc.le_sub i) (hd.le_sub i)⟩,
    fun i hi ↦ max_le ((hc.step_le i hi).trans (Nat.add_le_add_right (le_max_left _ _) 1))
      ((hd.step_le i hi).trans (Nat.add_le_add_right (le_max_right _ _) 1))⟩

/-- Coordinatewise `min` preserves `IsKupischSeq`. -/
theorem inf {n : ℕ} {c d : Fin n → ℕ} (hc : IsKupischSeq c) (hd : IsKupischSeq d) :
    IsKupischSeq (fun i ↦ min (c i) (d i)) :=
  ⟨fun i ↦ ⟨le_min (hc.one_le i) (hd.one_le i), (min_le_left _ _).trans (hc.le_sub i)⟩,
    fun i hi ↦ by
      rcases le_total (c ⟨i.val + 1, hi⟩) (d ⟨i.val + 1, hi⟩) with hle | hle
      · exact (min_le_left _ _).trans ((hc.step_le i hi).trans (by simp [hle]))
      · exact (min_le_right _ _).trans ((hd.step_le i hi).trans (by simp [hle]))⟩

/-- The constant sequence `(1, …, 1)` is a Kupisch sequence of length `n`. -/
theorem const_one (n : ℕ) : IsKupischSeq (fun _ : Fin n ↦ 1) :=
  ⟨fun i ↦ ⟨le_rfl, Nat.sub_pos_of_lt i.isLt⟩, fun _ _ ↦ Nat.le_succ 1⟩

/-- The descending sequence `i ↦ n - i` is a Kupisch sequence of length `n`. -/
theorem sub_val (n : ℕ) : IsKupischSeq (fun i : Fin n ↦ n - i.val) :=
  ⟨fun i ↦ ⟨Nat.sub_pos_of_lt i.isLt, le_rfl⟩, fun i hi ↦ by dsimp only; omega⟩

end IsKupischSeq

/-- A function `a : Fin n → ℕ` is a *Dyck area vector of length `n`* if `a i ≤ i` for all
`i : Fin n` and `a (i + 1) ≤ a i + 1` whenever `i + 1 < n`. -/
@[expose] def IsDyckAreaVec {n : ℕ} (a : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, a i ≤ i.val) ∧ ∀ (i : Fin n) (hi : i.val + 1 < n), a ⟨i.val + 1, hi⟩ ≤ a i + 1

/-- Definitional expansion of `IsDyckAreaVec`. -/
theorem isDyckAreaVec_def {n : ℕ} (a : Fin n → ℕ) :
    IsDyckAreaVec a = ((∀ i : Fin n, a i ≤ i.val) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), a ⟨i.val + 1, hi⟩ ≤ a i + 1) := rfl

/-- Equivalence characterization of `IsDyckAreaVec`. -/
@[grind =] theorem isDyckAreaVec_iff {n : ℕ} {a : Fin n → ℕ} :
    IsDyckAreaVec a ↔ (∀ i : Fin n, a i ≤ i.val) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), a ⟨i.val + 1, hi⟩ ≤ a i + 1 := Iff.rfl

/-- Computable decidability of `IsDyckAreaVec`. -/
instance instDecidablePredIsDyckAreaVec {n : ℕ} :
    DecidablePred (IsDyckAreaVec (n := n)) := fun a ↦
  instDecidableAnd (dp := Fintype.decidableForallFintype (p := fun i ↦ a i ≤ i.val))
    (dq := Fintype.decidableForallFintype (p := fun i ↦ ∀ hi, a ⟨i.val + 1, hi⟩ ≤ a i + 1))

namespace IsDyckAreaVec

/-- Every entry `a i` of a Dyck area vector is bounded above by `i`. -/
theorem le_index {n : ℕ} {a : Fin n → ℕ} (ha : IsDyckAreaVec a) (i : Fin n) : a i ≤ i.val := ha.1 i

/-- Adjacent step bound `a (i + 1) ≤ a i + 1` of a Dyck area vector. -/
theorem step_le {n : ℕ} {a : Fin n → ℕ} (ha : IsDyckAreaVec a) (i : Fin n) (hi : i.val + 1 < n) :
    a ⟨i.val + 1, hi⟩ ≤ a i + 1 := ha.2 i hi

/-- Coordinatewise `max` preserves `IsDyckAreaVec`. -/
theorem sup {n : ℕ} {a b : Fin n → ℕ} (ha : IsDyckAreaVec a) (hb : IsDyckAreaVec b) :
    IsDyckAreaVec (fun i ↦ max (a i) (b i)) :=
  ⟨fun i ↦ max_le (ha.le_index i) (hb.le_index i),
    fun i hi ↦ max_le ((ha.step_le i hi).trans (Nat.add_le_add_right (le_max_left _ _) 1))
      ((hb.step_le i hi).trans (Nat.add_le_add_right (le_max_right _ _) 1))⟩

/-- Coordinatewise `min` preserves `IsDyckAreaVec`. -/
theorem inf {n : ℕ} {a b : Fin n → ℕ} (ha : IsDyckAreaVec a) (hb : IsDyckAreaVec b) :
    IsDyckAreaVec (fun i ↦ min (a i) (b i)) :=
  ⟨fun i ↦ (min_le_left _ _).trans (ha.le_index i),
    fun i hi ↦ by
      rcases le_total (a i) (b i) with hle | hle
      · exact ((min_le_left _ _).trans (ha.step_le i hi)).trans (by simp [hle])
      · exact ((min_le_right _ _).trans (hb.step_le i hi)).trans (by simp [hle])⟩

end IsDyckAreaVec

/-- Boundary characterization of `IsKupischSeq` on `Fin (n + 1)`: the upper bound `c i ≤ n + 1 - i`
follows automatically from `c (Fin.last n) = 1` and the one-step growth inequalities. -/
theorem isKupischSeq_succ_iff {n : ℕ} {c : Fin (n + 1) → ℕ} :
    IsKupischSeq c ↔ c (Fin.last n) = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ c i) ∧
      ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1), c i ≤ c ⟨i.val + 1, hi⟩ + 1 := by
  refine ⟨fun hc ↦ ⟨?_, hc.one_le, hc.step_le⟩,
    fun ⟨hlast, hpos, hstep⟩ ↦ ⟨fun i ↦ ⟨hpos i, ?_⟩, hstep⟩⟩
  · have h1 := hc.one_le (Fin.last n)
    have h2 := hc.le_sub (Fin.last n)
    simp only [Fin.val_last] at h2; omega
  · have haux : ∀ d (j : Fin (n + 1)), n - j.val = d → c j ≤ n + 1 - j.val := fun d ↦ by
      induction d with
      | zero =>
        intro j hd
        rw [show j = Fin.last n from Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega),
          hlast, Fin.val_last]
        omega
      | succ d ih =>
        intro j hd; have hjlt : j.val + 1 < n + 1 := by omega
        have hnext := ih ⟨j.val + 1, hjlt⟩ (by dsimp only; omega)
        dsimp only at hnext; have := hstep j hjlt; omega
    exact haux (n - i.val) i rfl

/-- Boundary characterization of `IsDyckAreaVec` on `Fin (n + 1)`: the bound `a i ≤ i` follows
automatically from `a 0 = 0` and the one-step growth inequalities. -/
theorem isDyckAreaVec_succ_iff {n : ℕ} {a : Fin (n + 1) → ℕ} :
    IsDyckAreaVec a ↔
      a 0 = 0 ∧ ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1), a ⟨i.val + 1, hi⟩ ≤ a i + 1 := by
  refine ⟨fun ha ↦ ⟨by simpa using ha.le_index 0, ha.step_le⟩,
    fun ⟨h0, hstep⟩ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, hstep⟩⟩
  induction k with
  | zero => change a 0 ≤ 0; rw [h0]
  | succ k ih =>
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    have hs := hstep ⟨k, hk'⟩ hk; have hprev := ih hk'
    dsimp only at hs hprev ⊢; omega

/-- Positive witness: `(0, 1)` is a Dyck area vector of length `2`. -/
theorem exists_isDyckAreaVec_fin_two : ∃ a : Fin 2 → ℕ, IsDyckAreaVec a := ⟨![0, 1], by decide⟩

/-- Negative witness: `(1, 0)` is not a Dyck area vector of length `2`. -/
theorem exists_not_isDyckAreaVec_fin_two : ∃ a : Fin 2 → ℕ, ¬ IsDyckAreaVec a :=
  ⟨![1, 0], by decide⟩

/-- Positive witness: `(2, 1)` is a Kupisch sequence of length `2`. -/
theorem exists_isKupischSeq_fin_two : ∃ c : Fin 2 → ℕ, IsKupischSeq c := ⟨![2, 1], by decide⟩

/-- Negative witness: `(2, 2)` is not a Kupisch sequence of length `2`. -/
theorem exists_not_isKupischSeq_fin_two : ∃ c : Fin 2 → ℕ, ¬ IsKupischSeq c := ⟨![2, 2], by decide⟩

namespace Matrix

/-- The *Nakayama interval Cartan matrix* $\mathrm{Cartan}_{\mathrm{Nak}}(c) \in
\mathrm{Mat}_{n \times n}(R)$ of a sequence `c : Fin n → ℕ`, with `(i, j)`-entry `1` when
`i ≤ j < i + c i` and `0` otherwise. -/
def nakayamaCartan (R : Type*) [Zero R] [One R] {n : ℕ} (c : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val ≤ j.val ∧ j.val < i.val + c i then 1 else 0

/-- Definitional expansion of `Matrix.nakayamaCartan`. -/
theorem nakayamaCartan_def (R : Type*) [Zero R] [One R] {n : ℕ} (c : Fin n → ℕ) :
    Matrix.nakayamaCartan R c =
      Matrix.of fun i j ↦ if i.val ≤ j.val ∧ j.val < i.val + c i then 1 else 0 := by rfl

/-- Entrywise formula for `Matrix.nakayamaCartan R c`. -/
@[simp, grind =]
theorem nakayamaCartan_apply (R : Type*) [Zero R] [One R] {n : ℕ} (c : Fin n → ℕ) (i j : Fin n) :
    Matrix.nakayamaCartan R c i j = if i.val ≤ j.val ∧ j.val < i.val + c i then 1 else 0 := by rfl

end Matrix

/-! ### Bundled Dyck area vectors and bounded distributive lattice structure -/

/-- The bundled type $\mathrm{Area}_n$ of Dyck area vectors of length `n`. -/
@[expose] def DyckAreaVec (n : ℕ) : Type := {a : Fin n → ℕ // IsDyckAreaVec a}

namespace DyckAreaVec

/-- Construct an element of `DyckAreaVec n` from a function and a proof of `IsDyckAreaVec`. -/
@[expose] def mk {n : ℕ} (a : Fin n → ℕ) (ha : IsDyckAreaVec a) : DyckAreaVec n := ⟨a, ha⟩

@[simp, grind =]
theorem val_mk {n : ℕ} (a : Fin n → ℕ) (ha : IsDyckAreaVec a) : (mk a ha).val = a := rfl

@[simp] theorem mk_val {n : ℕ} (a : DyckAreaVec n) : mk a.val a.property = a := rfl

/-- Two Dyck area vectors are equal if and only if all of their coordinates agree. -/
@[ext] theorem ext {n : ℕ} {a b : DyckAreaVec n} (h : ∀ i : Fin n, a.val i = b.val i) : a = b :=
  Subtype.ext (funext h)

/-- Underlying `IsDyckAreaVec` predicate of `a : DyckAreaVec n`. -/
theorem isDyckAreaVec {n : ℕ} (a : DyckAreaVec n) : IsDyckAreaVec a.val := a.property

/-- Coordinate upper bound `a i ≤ i` for `a : DyckAreaVec n`. -/
theorem le_index {n : ℕ} (a : DyckAreaVec n) (i : Fin n) : a.val i ≤ i.val := a.property.le_index i

/-- One-step growth bound `a (i + 1) ≤ a i + 1` for `a : DyckAreaVec n`. -/
theorem step_le {n : ℕ} (a : DyckAreaVec n) (i : Fin n) (hi : i.val + 1 < n) :
    a.val ⟨i.val + 1, hi⟩ ≤ a.val i + 1 := a.property.step_le i hi

/-- Every nonempty Dyck area vector starts with `a 0 = 0`. -/
@[simp, grind =] theorem val_zero {n : ℕ} (a : DyckAreaVec (n + 1)) : a.val 0 = 0 :=
  (isDyckAreaVec_succ_iff.mp a.property).1

/-- Computable decidable equality on `DyckAreaVec n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (DyckAreaVec n) :=
  inferInstanceAs (DecidableEq {a : Fin n → ℕ // IsDyckAreaVec a})

/-- Computable `Fintype` instance on `DyckAreaVec n` via embedding into `Fin n → Fin (n + 1)`. -/
instance instFintype (n : ℕ) : Fintype (DyckAreaVec n) :=
  Fintype.ofEquiv {f : Fin n → Fin (n + 1) // IsDyckAreaVec (fun i ↦ (f i).val)}
    ⟨fun f ↦ mk (fun i ↦ (f.val i).val) f.property,
      fun a ↦ ⟨fun i ↦ ⟨a.val i, (a.le_index i).trans_lt (Nat.lt_succ_of_lt i.isLt)⟩, a.property⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl), fun _ ↦ ext fun _ ↦ rfl⟩

/-- Componentwise distributive lattice structure on `DyckAreaVec n`. -/
instance instDistribLattice (n : ℕ) : DistribLattice (DyckAreaVec n) where
  le a b := ∀ i : Fin n, a.val i ≤ b.val i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hab hbc i := (hab i).trans (hbc i)
  le_antisymm _ _ hab hba := ext fun i ↦ (hab i).antisymm (hba i)
  sup a b := mk (fun i ↦ max (a.val i) (b.val i)) (a.property.sup b.property)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ hac hbc i := max_le (hac i) (hbc i)
  inf a b := mk (fun i ↦ min (a.val i) (b.val i)) (a.property.inf b.property)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ hca hcb i := le_min (hca i) (hcb i)
  le_sup_inf _ _ _ _ := le_sup_inf (α := ℕ)

/-- Componentwise inequality characterization on `DyckAreaVec n`. -/
theorem le_def {n : ℕ} {a b : DyckAreaVec n} : a ≤ b ↔ ∀ i : Fin n, a.val i ≤ b.val i := Iff.rfl

/-- Strict componentwise inequality characterization on `DyckAreaVec n`. -/
theorem lt_iff {n : ℕ} {a b : DyckAreaVec n} :
    a < b ↔ (∀ i : Fin n, a.val i ≤ b.val i) ∧ ∃ i : Fin n, a.val i < b.val i := by
  rw [lt_iff_le_not_ge, le_def, le_def, not_forall]
  exact ⟨fun ⟨hle, i, hi⟩ ↦ ⟨hle, i, Nat.lt_of_not_le hi⟩,
    fun ⟨hle, i, hi⟩ ↦ ⟨hle, i, Nat.not_le_of_lt hi⟩⟩

/-- Computable decidability of componentwise inequality on `DyckAreaVec n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (DyckAreaVec n) :=
  fun a b ↦ Fintype.decidableForallFintype (p := fun i : Fin n ↦ a.val i ≤ b.val i)

/-- Bounded order structure on `DyckAreaVec n` with `⊥ = 0` and `⊤ = (0, 1, …, n - 1)`. -/
instance instBoundedOrder (n : ℕ) : BoundedOrder (DyckAreaVec n) where
  bot := mk (fun _ ↦ 0) ⟨fun _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
  bot_le _ _ := Nat.zero_le _
  top := mk (fun i ↦ i.val) ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  le_top a i := a.le_index i

@[simp, grind =] theorem val_sup {n : ℕ} (a b : DyckAreaVec n) (i : Fin n) :
    (a ⊔ b).val i = max (a.val i) (b.val i) := rfl

@[simp, grind =] theorem val_inf {n : ℕ} (a b : DyckAreaVec n) (i : Fin n) :
    (a ⊓ b).val i = min (a.val i) (b.val i) := rfl

@[simp, grind =] theorem val_bot {n : ℕ} (i : Fin n) : (⊥ : DyckAreaVec n).val i = 0 := rfl

@[simp, grind =] theorem val_top {n : ℕ} (i : Fin n) : (⊤ : DyckAreaVec n).val i = i.val := rfl

/-- `DyckAreaVec 0` has a unique element (the empty vector). -/
instance instUniqueZero : Unique (DyckAreaVec 0) := ⟨⟨⊥⟩, fun _ ↦ ext fun i ↦ Fin.elim0 i⟩

/-- `DyckAreaVec 1` has a unique element `(0)`. -/
instance instUniqueOne : Unique (DyckAreaVec 1) :=
  ⟨⟨⊥⟩, fun a ↦ ext fun i ↦ by fin_cases i; simp⟩

/-- `DyckAreaVec (n + 2)` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialSuccSucc (n : ℕ) : Nontrivial (DyckAreaVec (n + 2)) :=
  ⟨⟨⊥, ⊤, fun h ↦ by simpa using congrFun (congrArg Subtype.val h) ⟨1, by omega⟩⟩⟩

/-- `DyckAreaVec n` is nontrivial whenever `2 ≤ n`. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (DyckAreaVec n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; infer_instance

end DyckAreaVec

/-! ### Bundled Kupisch sequences, order isomorphism, and Nakayama Cartan characterization -/

/-- The bundled type $\mathrm{Kup}_n$ of Kupisch sequences of length `n`. -/
@[expose] def KupischSeq (n : ℕ) : Type := {c : Fin n → ℕ // IsKupischSeq c}

namespace KupischSeq

/-- Construct an element of `KupischSeq n` from a function and a proof of `IsKupischSeq`. -/
@[expose] def mk {n : ℕ} (c : Fin n → ℕ) (hc : IsKupischSeq c) : KupischSeq n := ⟨c, hc⟩

@[simp, grind =]
theorem val_mk {n : ℕ} (c : Fin n → ℕ) (hc : IsKupischSeq c) : (mk c hc).val = c := rfl

@[simp] theorem mk_val {n : ℕ} (c : KupischSeq n) : mk c.val c.property = c := rfl

/-- Two Kupisch sequences are equal if and only if all of their coordinates agree. -/
@[ext] theorem ext {n : ℕ} {c d : KupischSeq n} (h : ∀ i : Fin n, c.val i = d.val i) : c = d :=
  Subtype.ext (funext h)

/-- Underlying `IsKupischSeq` predicate of `c : KupischSeq n`. -/
theorem isKupischSeq {n : ℕ} (c : KupischSeq n) : IsKupischSeq c.val := c.property

/-- Lower bound `1 ≤ c i` for `c : KupischSeq n`. -/
theorem one_le {n : ℕ} (c : KupischSeq n) (i : Fin n) : 1 ≤ c.val i := c.property.one_le i

/-- Upper bound `c i ≤ n - i` for `c : KupischSeq n`. -/
theorem le_sub {n : ℕ} (c : KupischSeq n) (i : Fin n) : c.val i ≤ n - i.val := c.property.le_sub i

/-- One-step bound `c i ≤ c (i + 1) + 1` for `c : KupischSeq n`. -/
theorem step_le {n : ℕ} (c : KupischSeq n) (i : Fin n) (hi : i.val + 1 < n) :
    c.val i ≤ c.val ⟨i.val + 1, hi⟩ + 1 := c.property.step_le i hi

@[simp, grind =] theorem val_last {n : ℕ} (c : KupischSeq (n + 1)) : c.val (Fin.last n) = 1 :=
  (isKupischSeq_succ_iff.mp c.property).1

/-- Computable decidable equality on `KupischSeq n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (KupischSeq n) :=
  inferInstanceAs (DecidableEq {c : Fin n → ℕ // IsKupischSeq c})

/-- Computable `Fintype` instance on `KupischSeq n` via embedding into `Fin n → Fin (n + 1)`. -/
instance instFintype (n : ℕ) : Fintype (KupischSeq n) :=
  Fintype.ofEquiv {f : Fin n → Fin (n + 1) // IsKupischSeq (fun i ↦ (f i).val)}
    ⟨fun f ↦ mk (fun i ↦ (f.val i).val) f.property,
      fun c ↦ ⟨fun i ↦ ⟨c.val i, (c.le_sub i).trans_lt (by omega)⟩, c.property⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl), fun _ ↦ ext fun _ ↦ rfl⟩

/-- Componentwise distributive lattice structure on `KupischSeq n`. -/
instance instDistribLattice (n : ℕ) : DistribLattice (KupischSeq n) where
  le c d := ∀ i : Fin n, c.val i ≤ d.val i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hcd hde i := (hcd i).trans (hde i)
  le_antisymm _ _ hcd hdc := ext fun i ↦ (hcd i).antisymm (hdc i)
  sup c d := mk (fun i ↦ max (c.val i) (d.val i)) (c.property.sup d.property)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ hce hde i := max_le (hce i) (hde i)
  inf c d := mk (fun i ↦ min (c.val i) (d.val i)) (c.property.inf d.property)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ hec hed i := le_min (hec i) (hed i)
  le_sup_inf _ _ _ _ := le_sup_inf (α := ℕ)

/-- Componentwise inequality characterization on `KupischSeq n`. -/
theorem le_def {n : ℕ} {c d : KupischSeq n} : c ≤ d ↔ ∀ i : Fin n, c.val i ≤ d.val i := Iff.rfl

/-- Strict componentwise inequality characterization on `KupischSeq n`. -/
theorem lt_iff {n : ℕ} {c d : KupischSeq n} :
    c < d ↔ (∀ i : Fin n, c.val i ≤ d.val i) ∧ ∃ i : Fin n, c.val i < d.val i := by
  rw [lt_iff_le_not_ge, le_def, le_def, not_forall]
  exact ⟨fun ⟨hle, i, hi⟩ ↦ ⟨hle, i, Nat.lt_of_not_le hi⟩,
    fun ⟨hle, i, hi⟩ ↦ ⟨hle, i, Nat.not_le_of_lt hi⟩⟩

/-- Computable decidability of componentwise inequality on `KupischSeq n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (KupischSeq n) :=
  fun c d ↦ Fintype.decidableForallFintype (p := fun i : Fin n ↦ c.val i ≤ d.val i)

/-- Bounded order structure on `KupischSeq n` with `⊥ = (1, …, 1)` and `⊤ = (n, …, 1)`. -/
instance instBoundedOrder (n : ℕ) : BoundedOrder (KupischSeq n) where
  bot := mk (fun _ ↦ 1) (IsKupischSeq.const_one n)
  bot_le c i := c.one_le i
  top := mk (fun i ↦ n - i.val) (IsKupischSeq.sub_val n)
  le_top c i := c.le_sub i

@[simp, grind =] theorem val_sup {n : ℕ} (c d : KupischSeq n) (i : Fin n) :
    (c ⊔ d).val i = max (c.val i) (d.val i) := rfl

@[simp, grind =] theorem val_inf {n : ℕ} (c d : KupischSeq n) (i : Fin n) :
    (c ⊓ d).val i = min (c.val i) (d.val i) := rfl

@[simp, grind =] theorem val_bot {n : ℕ} (i : Fin n) : (⊥ : KupischSeq n).val i = 1 := rfl

@[simp, grind =] theorem val_top {n : ℕ} (i : Fin n) : (⊤ : KupischSeq n).val i = n - i.val := rfl

/-- `KupischSeq 0` has a unique element (the empty sequence). -/
instance instUniqueZero : Unique (KupischSeq 0) := ⟨⟨⊥⟩, fun _ ↦ ext fun i ↦ Fin.elim0 i⟩

/-- `KupischSeq 1` has a unique element `(1)`. -/
instance instUniqueOne : Unique (KupischSeq 1) where
  default := ⊥
  uniq c := ext fun i ↦ by rw [Subsingleton.elim i (Fin.last 0), val_last, val_bot]

/-- `KupischSeq (n + 2)` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialSuccSucc (n : ℕ) : Nontrivial (KupischSeq (n + 2)) :=
  ⟨⟨⊥, ⊤, fun h ↦ by simpa using congrFun (congrArg Subtype.val h) 0⟩⟩

/-- `KupischSeq n` is nontrivial whenever `2 ≤ n`. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (KupischSeq n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; infer_instance

/-- The Nakayama interval Cartan matrix $\mathrm{Cartan}_{\mathrm{Nak}}(c)$ of a bundled Kupisch
sequence `c : KupischSeq n` with entries in `R`. -/
def cartanMatrix (R : Type*) [Zero R] [One R] {n : ℕ} (c : KupischSeq n) :
    Matrix (Fin n) (Fin n) R := Matrix.nakayamaCartan R c.val

/-- Definitional expansion of `KupischSeq.cartanMatrix`. -/
theorem cartanMatrix_def (R : Type*) [Zero R] [One R] {n : ℕ} (c : KupischSeq n) :
    c.cartanMatrix R = Matrix.nakayamaCartan R c.val := by rfl

/-- Entrywise formula for `KupischSeq.cartanMatrix R c`. -/
@[simp, grind =]
theorem cartanMatrix_apply (R : Type*) [Zero R] [One R] {n : ℕ} (c : KupischSeq n) (i j : Fin n) :
    c.cartanMatrix R i j = if i.val ≤ j.val ∧ j.val < i.val + c.val i then 1 else 0 := by rfl

/-- Every Nakayama Cartan matrix of a Kupisch sequence is upper unitriangular. -/
theorem isUpperUnitriangular_cartanMatrix (R : Type*) [Zero R] [One R] {n : ℕ}
    (c : KupischSeq n) : (c.cartanMatrix R).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [cartanMatrix_apply, ite_eq_right_iff]; have hlt : j.val < i.val := hji; omega
  · rw [cartanMatrix_apply, ite_eq_left_iff]; have h1 := c.one_le i; omega

/-- Over any commutative ring `R`, the Nakayama Cartan matrix of a Kupisch sequence has
determinant `1`. -/
@[simp] theorem det_cartanMatrix (R : Type*) [CommRing R] {n : ℕ} (c : KupischSeq n) :
    (c.cartanMatrix R).det = 1 :=
  (c.isUpperUnitriangular_cartanMatrix R).det_eq_one

/-- Every Nakayama Cartan matrix factors as `(c.cartanMatrix R) * 1ᵀ`, exhibiting the upper
quasi-hereditary factor pair `(c.cartanMatrix R, 1)` on the linear order `Fin n`. -/
theorem cartanMatrix_mul_one_transpose (R : Type*) [NonAssocSemiring R] {n : ℕ}
    (c : KupischSeq n) :
    c.cartanMatrix R * (1 : Matrix (Fin n) (Fin n) R)ᵀ = c.cartanMatrix R := by
  rw [Matrix.transpose_one, Matrix.mul_one]

private lemma card_row_interval {n : ℕ} (c : KupischSeq n) (i : Fin n) :
    #{j : Fin n | i.val ≤ j.val ∧ j.val < i.val + c.val i} = c.val i := by
  set len := c.val i
  have hbound : i.val + len ≤ n := by have := c.le_sub i; have := i.isLt; omega
  let S : Finset (Fin n) := {j : Fin n | i.val ≤ j.val ∧ j.val < i.val + len}
  let f : Fin len ↪ Fin n := ⟨fun k ↦ ⟨i.val + k.val, by omega⟩,
    fun k₁ k₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have hS : S = Finset.univ.map f := by
    ext ⟨j, hj⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f, Fin.ext_iff]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨⟨j - i.val, by omega⟩, Nat.add_sub_of_le h1⟩,
      fun ⟨⟨k, hk⟩, hjk⟩ ↦ by change i.val + k = j at hjk; omega⟩
  change S.card = len; rw [hS, Finset.card_map, Finset.card_fin]

/-- Over `ℕ`, summing the `i`-th row of `c.cartanMatrix ℕ` recovers `c.1 i`. -/
theorem sum_cartanMatrix_nat {n : ℕ} (c : KupischSeq n) (i : Fin n) :
    ∑ j : Fin n, c.cartanMatrix ℕ i j = c.val i := by
  simp only [cartanMatrix_apply, Finset.sum_boole, Nat.cast_id]; exact card_row_interval c i

/-- Over `ℤ`, summing the `i`-th row of `c.cartanMatrix ℤ` recovers `(c.1 i : ℤ)`. -/
theorem sum_cartanMatrix_int {n : ℕ} (c : KupischSeq n) (i : Fin n) :
    ∑ j : Fin n, c.cartanMatrix ℤ i j = (c.val i : ℤ) := by
  simp only [cartanMatrix_apply, Finset.sum_boole]; exact congrArg Nat.cast (card_row_interval c i)

/-- The assignment `c ↦ c.cartanMatrix ℕ` is injective on `KupischSeq n`. -/
theorem cartanMatrix_nat_injective (n : ℕ) : Function.Injective (cartanMatrix ℕ (n := n)) :=
  fun c c' h ↦ ext fun i ↦ by rw [← sum_cartanMatrix_nat c i, ← sum_cartanMatrix_nat c' i, h]

/-- The assignment `c ↦ c.cartanMatrix ℤ` is injective on `KupischSeq n`. -/
theorem cartanMatrix_int_injective (n : ℕ) : Function.Injective (cartanMatrix ℤ (n := n)) :=
  fun c c' h ↦ ext fun i ↦ Nat.cast_injective (R := ℤ) <| by
    rw [← sum_cartanMatrix_int c i, ← sum_cartanMatrix_int c' i, h]

/-- Componentwise dominance of Kupisch sequences is equivalent to entrywise dominance of their
Nakayama Cartan matrices over `ℕ`. -/
theorem le_iff_cartanMatrix_nat_le {n : ℕ} {c c' : KupischSeq n} :
    c ≤ c' ↔ ∀ i j : Fin n, c.cartanMatrix ℕ i j ≤ c'.cartanMatrix ℕ i j := by
  refine ⟨fun h i j ↦ ?_, fun h i ↦ ?_⟩
  · simp only [cartanMatrix_apply]; split_ifs <;> [exact le_rfl; (have := h i; omega); omega; rfl]
  · rw [← sum_cartanMatrix_nat c i, ← sum_cartanMatrix_nat c' i]
    exact Finset.sum_le_sum fun j _ ↦ h i j

/-- Componentwise dominance of Kupisch sequences is equivalent to entrywise dominance of their
Nakayama Cartan matrices over `ℤ`. -/
theorem le_iff_cartanMatrix_int_le {n : ℕ} {c c' : KupischSeq n} :
    c ≤ c' ↔ ∀ i j : Fin n, c.cartanMatrix ℤ i j ≤ c'.cartanMatrix ℤ i j := by
  refine ⟨fun h i j ↦ ?_, fun h i ↦ Int.ofNat_le.mp ?_⟩
  · simp only [cartanMatrix_apply]
    split_ifs <;> [exact le_rfl; (have := h i; omega); exact zero_le_one; exact le_rfl]
  · rw [← sum_cartanMatrix_int c i, ← sum_cartanMatrix_int c' i]
    exact Finset.sum_le_sum fun j _ ↦ h i j

end KupischSeq

private lemma rev_step_pair {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    ∃ (j : Fin n) (hj : j.val + 1 < n), Fin.rev ⟨i.val + 1, hi⟩ = j ∧
      Fin.rev i = ⟨j.val + 1, hj⟩ := by
  have hj : (n - (i.val + 2)) + 1 < n := by omega
  exact ⟨⟨n - (i.val + 2), by omega⟩, hj, Fin.ext (Fin.val_rev _),
    Fin.ext (by rw [Fin.val_rev]; change n - (i.val + 1) = n - (i.val + 2) + 1; omega)⟩

/-- Reversing indices and subtracting `1` maps any Kupisch sequence to a Dyck area vector. -/
theorem KupischSeq.isDyckAreaVec_rev_sub_one {n : ℕ} (c : KupischSeq n) :
    IsDyckAreaVec (fun i : Fin n ↦ c.val (Fin.rev i) - 1) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only; have hsub := c.le_sub (Fin.rev i); rw [Fin.val_rev] at hsub; have := i.isLt; omega
  · dsimp only; obtain ⟨j, hj, hrev1, hrev0⟩ := rev_step_pair i hi
    rw [hrev1, hrev0]; have := c.step_le j hj; have := c.one_le ⟨j.val + 1, hj⟩; omega

namespace DyckAreaVec

/-- Reversing indices and adding `1` maps any Dyck area vector to a Kupisch sequence. -/
theorem isKupischSeq_rev_add_one {n : ℕ} (a : DyckAreaVec n) :
    IsKupischSeq (fun i : Fin n ↦ a.val (Fin.rev i) + 1) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only; have hle := a.le_index (Fin.rev i); rw [Fin.val_rev] at hle; have := i.isLt
    exact ⟨Nat.le_add_left 1 _, by omega⟩
  · dsimp only; obtain ⟨j, hj, hrev1, hrev0⟩ := rev_step_pair i hi
    rw [hrev0, hrev1]; exact Nat.add_le_add_right (a.step_le j hj) 1

/-- The index-reversing order isomorphism $\Phi_n : \mathrm{Area}_n \simeq_{\mathrm{o}}
\mathrm{Kup}_n$ sending `a` to `i ↦ a (Fin.rev i) + 1` with inverse
`c ↦ (i ↦ c (Fin.rev i) - 1)`. -/
def orderIsoKupischSeq (n : ℕ) : DyckAreaVec n ≃o KupischSeq n where
  toFun a := KupischSeq.mk (fun i ↦ a.val (Fin.rev i) + 1) (isKupischSeq_rev_add_one a)
  invFun c := mk (fun i ↦ c.val (Fin.rev i) - 1) (KupischSeq.isDyckAreaVec_rev_sub_one c)
  left_inv a := ext fun i ↦ by change a.val i.rev.rev + 1 - 1 = a.val i; simp [Fin.rev_rev]
  right_inv c := KupischSeq.ext fun i ↦ by
    have := c.one_le i; change c.val i.rev.rev - 1 + 1 = c.val i; rw [Fin.rev_rev]; omega
  map_rel_iff' {a b} :=
    ⟨fun h i ↦ by have hi : a.val i.rev.rev + 1 ≤ b.val i.rev.rev + 1 := h i.rev; simpa using hi,
      fun h i ↦ Nat.add_le_add_right (h (Fin.rev i)) 1⟩

@[simp, grind =] theorem val_orderIsoKupischSeq_apply {n : ℕ} (a : DyckAreaVec n) (i : Fin n) :
    (orderIsoKupischSeq n a).val i = a.val (Fin.rev i) + 1 := by rfl

@[simp, grind =] theorem val_orderIsoKupischSeq_symm_apply {n : ℕ} (c : KupischSeq n) (i : Fin n) :
    ((orderIsoKupischSeq n).symm c).val i = c.val (Fin.rev i) - 1 := by rfl


/-! ### Preorder root-grafting, first-zero splitting, and Catalan bijections -/

/-- Reindexing a Dyck area vector along `h : m = n` preserves `IsDyckAreaVec`. -/
theorem isDyckAreaVec_cast {m n : ℕ} (h : m = n) (a : DyckAreaVec m) :
    IsDyckAreaVec (fun i : Fin n ↦ a.val (i.cast h.symm)) := by subst h; exact a.property

/-- Transport a Dyck area vector along an equality of lengths `h : m = n` as an order
isomorphism `DyckAreaVec m ≃o DyckAreaVec n`. -/
def cast {m n : ℕ} (h : m = n) : DyckAreaVec m ≃o DyckAreaVec n where
  toFun a := mk (fun i ↦ a.val (i.cast h.symm)) (isDyckAreaVec_cast h a)
  invFun b := mk (fun i ↦ b.val (i.cast h)) (isDyckAreaVec_cast h.symm b)
  left_inv a := ext fun i ↦ by change a.val ((i.cast h).cast h.symm) = a.val i; simp
  right_inv b := ext fun i ↦ by change b.val ((i.cast h.symm).cast h) = b.val i; simp
  map_rel_iff' {a b} :=
    ⟨fun hle i ↦ by have hi := hle (i.cast h); simpa using (hi : a.val _ ≤ b.val _),
      fun hle i ↦ hle (i.cast h.symm)⟩

@[simp, grind =] theorem val_cast_apply {m n : ℕ} (h : m = n) (a : DyckAreaVec m) (i : Fin n) :
    (cast h a).val i = a.val (i.cast h.symm) := by rfl

@[simp, grind =] theorem cast_symm {m n : ℕ} (h : m = n) :
    (DyckAreaVec.cast h).symm = DyckAreaVec.cast h.symm := by rfl

@[simp] theorem cast_refl (n : ℕ) (a : DyckAreaVec n) : cast rfl a = a := ext fun _ ↦ rfl

@[simp] theorem cast_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (a : DyckAreaVec k) :
    cast h₂ (cast h₁ a) = cast (h₁.trans h₂) a := ext fun _ ↦ rfl

/-- Raw underlying function of `graft u v` on `Fin (k + 1 + m)`. -/
def graftFn {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m) (idx : Fin (k + 1 + m)) : ℕ :=
  if h0 : idx.val = 0 then 0
  else if hk : idx.val ≤ k then u.val ⟨idx.val - 1, by omega⟩ + 1
  else v.val ⟨idx.val - (k + 1), by omega⟩

private lemma graftFn_of_le {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    {idx : Fin (k + 1 + m)} (h1 : 1 ≤ idx.val) (hk : idx.val ≤ k) :
    graftFn u v idx = u.val ⟨idx.val - 1, by omega⟩ + 1 := by
  have hne : idx.val ≠ 0 := by omega
  simp [graftFn, hne, hk]

private lemma graftFn_of_gt {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    {idx : Fin (k + 1 + m)} (hk : k + 1 ≤ idx.val) :
    graftFn u v idx = v.val ⟨idx.val - (k + 1), by omega⟩ := by
  have hne : idx.val ≠ 0 := by omega
  have hnot : ¬ idx.val ≤ k := by omega
  simp [graftFn, hne, hnot]

/-- Preorder root-grafting preserves `IsDyckAreaVec`. -/
theorem isDyckAreaVec_graftFn {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m) :
    IsDyckAreaVec (graftFn u v) := by
  refine ⟨fun idx ↦ ?_, fun idx hidx ↦ ?_⟩
  · by_cases h0 : idx.val = 0; · simp [graftFn, h0]
    by_cases hk : idx.val ≤ k
    · rw [graftFn_of_le u v (by omega) hk]
      have hu := u.le_index ⟨idx.val - 1, by omega⟩; change u.val _ ≤ idx.val - 1 at hu; omega
    · rw [graftFn_of_gt u v (by omega)]
      have hv := v.le_index ⟨idx.val - (k + 1), by omega⟩; change v.val _ ≤
        idx.val - (k + 1) at hv; omega
  · let idx1 : Fin (k + 1 + m) := ⟨idx.val + 1, hidx⟩
    have hidx1_val : idx1.val = idx.val + 1 := rfl
    change graftFn u v idx1 ≤ graftFn u v idx + 1
    by_cases h0 : idx.val = 0
    · rw [show graftFn u v idx = 0 by simp [graftFn, h0]]
      by_cases hk1 : 1 ≤ k
      · rw [graftFn_of_le u v (idx := idx1) (by omega) (by omega)]
        have hu0 := u.le_index ⟨idx1.val - 1, by omega⟩; change u.val _ ≤
          idx.val + 1 - 1 at hu0; omega
      · rw [graftFn_of_gt u v (idx := idx1) (by omega)]
        have hv0 := v.le_index ⟨idx1.val - (k + 1), by omega⟩
        change v.val _ ≤ idx.val + 1 - (k + 1) at hv0; omega
    · by_cases hlt : idx.val < k
      · rw [graftFn_of_le u v (idx := idx1) (by omega) (by omega),
          graftFn_of_le u v (idx := idx) (by omega) (by omega)]
        let r : Fin k := ⟨idx.val - 1, by omega⟩
        have hr : r.val + 1 < k := by dsimp only [r]; omega
        rw [show (⟨idx1.val - 1, by omega⟩ : Fin k) = ⟨r.val + 1, hr⟩ from
          Fin.ext (by change idx.val + 1 - 1 = idx.val - 1 + 1; omega)]
        exact Nat.add_le_add_right (u.step_le r hr) 1
      · by_cases heq : idx.val = k
        · rw [graftFn_of_gt u v (idx := idx1) (by omega)]
          have hv0 := v.le_index ⟨idx1.val - (k + 1), by omega⟩
          change v.val _ ≤ idx.val + 1 - (k + 1) at hv0; omega
        · rw [graftFn_of_gt u v (idx := idx1) (by omega),
            graftFn_of_gt u v (idx := idx) (by omega)]
          let s : Fin m := ⟨idx.val - (k + 1), by omega⟩
          have hs : s.val + 1 < m := by dsimp only [s]; omega
          rw [show (⟨idx1.val - (k + 1), by omega⟩ : Fin m) = ⟨s.val + 1, hs⟩ from
            Fin.ext (by change idx.val + 1 - (k + 1) = idx.val - (k + 1) + 1; omega)]
          exact v.step_le s hs

/-- Preorder root-grafting $\mathrm{graft}(u, v) \in \mathrm{Area}_{k + 1 + m}$ of `u` and `v`. -/
def graft {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m) : DyckAreaVec (k + 1 + m) :=
  mk (graftFn u v) (isDyckAreaVec_graftFn u v)

/-- Piecewise characterization of `(graft u v).1 idx`. -/
theorem val_graft_def {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m) (idx : Fin (k + 1 + m)) :
    (graft u v).val idx = if h0 : idx.val = 0 then 0
      else if hk : idx.val ≤ k then u.val ⟨idx.val - 1, by omega⟩ + 1
      else v.val ⟨idx.val - (k + 1), by omega⟩ := by rfl

@[simp, grind =] theorem val_graft_zero {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m) :
    (graft u v).val 0 = 0 := by rfl

@[grind =] theorem val_graft_zero_fin {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    (h0 : 0 < k + 1 + m) : (graft u v).val ⟨0, h0⟩ = 0 := by rfl

@[simp, grind =] theorem val_graft_left {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    (i : Fin k) : (graft u v).val ⟨i.val + 1, by omega⟩ = u.val i + 1 := by
  change graftFn u v ⟨i.val + 1, by omega⟩ = u.val i + 1
  rw [graftFn_of_le u v (by dsimp only; omega) (by dsimp only; omega)]; congr 2

@[simp, grind =] theorem val_graft_right {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    (j : Fin m) : (graft u v).val ⟨k + 1 + j.val, by omega⟩ = v.val j := by
  change graftFn u v ⟨k + 1 + j.val, by omega⟩ = v.val j
  rw [graftFn_of_gt u v (by dsimp only; omega)]
  exact congrArg v.val (Fin.ext (by change k + 1 + j.val - (k + 1) = j.val; omega))

/-- Evaluation of `graft u v` on the left-subtree range `1 ≤ idx ≤ k`. -/
theorem val_graft_of_le {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    {idx : Fin (k + 1 + m)} (h1 : 1 ≤ idx.val) (hk : idx.val ≤ k) :
    (graft u v).val idx = u.val ⟨idx.val - 1, by omega⟩ + 1 := graftFn_of_le u v h1 hk

/-- Evaluation of `graft u v` on the right-subtree range `k + 1 ≤ idx`. -/
theorem val_graft_of_gt {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    {idx : Fin (k + 1 + m)} (hk : k + 1 ≤ idx.val) :
    (graft u v).val idx = v.val ⟨idx.val - (k + 1), by omega⟩ := graftFn_of_gt u v hk

/-- On the left-subtree block `1 ≤ j ≤ k`, every entry of `graft u v` is at least `1`. -/
theorem one_le_graft_of_le {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    {j : Fin (k + 1 + m)} (h1 : 1 ≤ j.val) (hk : j.val ≤ k) : 1 ≤ (graft u v).val j := by
  rw [val_graft_of_le u v h1 hk]; exact Nat.le_add_left 1 _

/-- Whenever `0 < m`, the first positive zero of `graft u v` occurs at index `k + 1`. -/
@[simp, grind =] theorem graft_succ_eq_zero {k m : ℕ} (u : DyckAreaVec k) (v : DyckAreaVec m)
    (hm : 0 < m) : (graft u v).val ⟨k + 1, by omega⟩ = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simpa using val_graft_right u v (0 : Fin (m' + 1))

/-- Exact order-embedding characterization of `graft` for fixed subtree sizes `k, m`. -/
@[simp] theorem graft_le_graft_iff {k m : ℕ} {u u' : DyckAreaVec k} {v v' : DyckAreaVec m} :
    graft u v ≤ graft u' v' ↔ u ≤ u' ∧ v ≤ v' := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ idx ↦ ?_⟩
  · have hi := h ⟨i.val + 1, by omega⟩; rw [val_graft_left, val_graft_left] at hi; omega
  · have hj := h ⟨k + 1 + j.val, by omega⟩; rwa [val_graft_right, val_graft_right] at hj
  · by_cases h0 : idx.val = 0; · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; simp [hidx]
    by_cases hk : idx.val ≤ k
    · rw [val_graft_of_le u v (by omega) hk, val_graft_of_le u' v' (by omega) hk]
      exact Nat.add_le_add_right (hu ⟨idx.val - 1, by omega⟩) 1
    · rw [val_graft_of_gt u v (by omega), val_graft_of_gt u' v' (by omega)]
      exact hv ⟨idx.val - (k + 1), by omega⟩

/-- Injectivity of `DyckAreaVec.graft` at fixed subtree sizes `k, m`. -/
theorem graft_inj {k m : ℕ} {u u' : DyckAreaVec k} {v v' : DyckAreaVec m} :
    graft u v = graft u' v' ↔ u = u' ∧ v = v' := by
  rw [le_antisymm_iff, graft_le_graft_iff, graft_le_graft_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩,
    fun ⟨rfl, rfl⟩ ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩

/-- Preorder root-grafting is strictly monotone in its left argument. -/
theorem graft_lt_graft_left {k m : ℕ} {u u' : DyckAreaVec k} (hu : u < u') (v : DyckAreaVec m) :
    graft u v < graft u' v := by
  rw [lt_iff_le_and_ne] at hu ⊢
  exact ⟨graft_le_graft_iff.mpr ⟨hu.1, le_rfl⟩, fun heq ↦ hu.2 (graft_inj.mp heq).1⟩

/-- Preorder root-grafting is strictly monotone in its right argument. -/
theorem graft_lt_graft_right {k m : ℕ} (u : DyckAreaVec k) {v v' : DyckAreaVec m} (hv : v < v') :
    graft u v < graft u v' := by
  rw [lt_iff_le_and_ne] at hv ⊢
  exact ⟨graft_le_graft_iff.mpr ⟨le_rfl, hv.1⟩, fun heq ↦ hv.2 (graft_inj.mp heq).2⟩

/-- Finset of positive indices `j ≥ 1` at which `a : DyckAreaVec (n + 1)` vanishes. -/
def posZeros {n : ℕ} (a : DyckAreaVec (n + 1)) : Finset (Fin (n + 1)) :=
  {j : Fin (n + 1) | 1 ≤ j.val ∧ a.val j = 0}

/-- Left-subtree size extracted from `a : DyckAreaVec (n + 1)` via its first positive zero. -/
def splitSize {n : ℕ} (a : DyckAreaVec (n + 1)) : Fin (n + 1) :=
  if hS : (posZeros a).Nonempty then
    ⟨((posZeros a).min' hS).val - 1, by have := ((posZeros a).min' hS).isLt; omega⟩
  else ⟨n, Nat.lt_succ_self n⟩

/-- Every positive index up to `splitSize a` has entry at least `1`. -/
theorem one_le_of_le_splitSize {n : ℕ} (a : DyckAreaVec (n + 1)) {j : Fin (n + 1)}
    (h1 : 1 ≤ j.val) (hj : j.val ≤ (splitSize a).val) : 1 ≤ a.val j := by
  by_contra hlt
  have hjS : j ∈ posZeros a := by simp [posZeros, h1, show a.val j = 0 by omega]
  have hS : (posZeros a).Nonempty := ⟨j, hjS⟩
  have hmin_val : ((posZeros a).min' hS).val ≤ j.val := Finset.min'_le _ j hjS
  have hmin1 : 1 ≤ ((posZeros a).min' hS).val :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.1
  have hsp : (splitSize a).val = ((posZeros a).min' hS).val - 1 := by simp [splitSize, hS]
  omega

/-- When `splitSize a < n`, the entry at `splitSize a + 1` vanishes. -/
theorem val_splitSize_succ_eq_zero {n : ℕ} (a : DyckAreaVec (n + 1))
    (hlt : (splitSize a).val < n) : a.val ⟨(splitSize a).val + 1, by omega⟩ = 0 := by
  by_cases hS : (posZeros a).Nonempty
  · have hsp : (splitSize a).val = ((posZeros a).min' hS).val - 1 := by simp [splitSize, hS]
    obtain ⟨hmin1, hmin0⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
    rwa [show (⟨(splitSize a).val + 1, by omega⟩ : Fin (n + 1)) = (posZeros a).min' hS from
      Fin.ext (by change (splitSize a).val + 1 = ((posZeros a).min' hS).val; omega)]
  · have hsp : (splitSize a).val = n := by simp [splitSize, hS]
    omega

/-- Shifting `1 ≤ j ≤ splitSize a` by `-1` produces a Dyck area vector. -/
theorem isDyckAreaVec_splitLeft {n : ℕ} (a : DyckAreaVec (n + 1)) :
    IsDyckAreaVec (fun r : Fin (splitSize a).val ↦
      a.val ⟨r.val + 1, by have := r.isLt; have := (splitSize a).isLt; omega⟩ - 1) := by
  refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only
    have hr_le : a.val ⟨r.val + 1, by
        have := r.isLt; have := (splitSize a).isLt; omega⟩ ≤ r.val + 1 :=
      a.le_index _; omega
  · dsimp only
    have hpos1 : 1 ≤ a.val ⟨r.val + 1, by have := r.isLt; have := (splitSize a).isLt; omega⟩ :=
      one_le_of_le_splitSize a (by dsimp only; omega) (by dsimp only; have := r.isLt; omega)
    have hpos2 : 1 ≤ a.val ⟨r.val + 1 + 1, by have := (splitSize a).isLt; omega⟩ :=
      one_le_of_le_splitSize a (by dsimp only; omega) (by dsimp only; omega)
    have hstep := a.step_le ⟨r.val + 1, by have := r.isLt; have := (splitSize a).isLt; omega⟩
      (by dsimp only; have := (splitSize a).isLt; omega)
    change a.val ⟨r.val + 1 + 1, _⟩ ≤ a.val ⟨r.val + 1, _⟩ + 1 at hstep; omega

/-- Left factor `u : DyckAreaVec (splitSize a)` in the first-zero decomposition of `a`. -/
def splitLeft {n : ℕ} (a : DyckAreaVec (n + 1)) : DyckAreaVec (splitSize a).val :=
  mk (fun r ↦ a.val ⟨r.val + 1, by have := r.isLt; have := (splitSize a).isLt; omega⟩ - 1)
    (isDyckAreaVec_splitLeft a)

/-- Suffix after `splitSize a + 1` forms a Dyck area vector. -/
theorem isDyckAreaVec_splitRight {n : ℕ} (a : DyckAreaVec (n + 1)) :
    IsDyckAreaVec (fun s : Fin (n - (splitSize a).val) ↦
      a.val ⟨(splitSize a).val + 1 + s.val, by
        have := s.isLt; have := (splitSize a).isLt; omega⟩) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun s hs ↦ ?_⟩
  · induction s with
    | zero => simpa using (val_splitSize_succ_eq_zero a (by omega)).le
    | succ s ih =>
      have hprev := ih (Nat.lt_of_succ_lt hs)
      have hstep := a.step_le ⟨(splitSize a).val + 1 + s, by have := (splitSize a).isLt; omega⟩
        (by dsimp only; have := (splitSize a).isLt; omega)
      change a.val ⟨(splitSize a).val + 1 + s, _⟩ ≤ s at hprev
      change a.val ⟨(splitSize a).val + 1 + s + 1, _⟩ ≤
        a.val ⟨(splitSize a).val + 1 + s, _⟩ + 1 at hstep
      change a.val ⟨(splitSize a).val + 1 + (s + 1), _⟩ ≤ s + 1
      rw [show (⟨(splitSize a).val + 1 + (s + 1), by
          have := (splitSize a).isLt; omega⟩ : Fin (n + 1)) =
        ⟨(splitSize a).val + 1 + s + 1, by have := (splitSize a).isLt; omega⟩ from
        Fin.ext (by dsimp only; omega)]; omega
  · dsimp only; have hs' : ((splitSize a).val + 1 + s.val) + 1 < n + 1 := by
      have := (splitSize a).isLt; omega
    simpa [Nat.add_assoc] using a.step_le ⟨(splitSize a).val + 1 + s.val, by omega⟩ hs'

/-- Right factor `v : DyckAreaVec (n - splitSize a)` in the first-zero decomposition of `a`. -/
def splitRight {n : ℕ} (a : DyckAreaVec (n + 1)) : DyckAreaVec (n - (splitSize a).val) :=
  mk (fun s ↦ a.val ⟨(splitSize a).val + 1 + s.val, by
      have := s.isLt; have := (splitSize a).isLt; omega⟩)
    (isDyckAreaVec_splitRight a)

@[simp, grind =] theorem val_splitLeft {n : ℕ} (a : DyckAreaVec (n + 1))
    (r : Fin (splitSize a).val) :
    (splitLeft a).val r = a.val ⟨r.val + 1, by
      have := r.isLt; have := (splitSize a).isLt; omega⟩ - 1 := by rfl

@[simp, grind =] theorem val_splitRight {n : ℕ} (a : DyckAreaVec (n + 1))
    (s : Fin (n - (splitSize a).val)) : (splitRight a).val s =
      a.val ⟨(splitSize a).val + 1 + s.val, by
        have := s.isLt; have := (splitSize a).isLt; omega⟩ := by rfl

/-- Arithmetic identity `k + 1 + (n - k) = n + 1` for `k : Fin (n + 1)`. -/
theorem graft_length_eq (n : ℕ) (k : Fin (n + 1)) : k.val + 1 + (n - k.val) = n + 1 := by
  have := k.isLt; omega

/-- Grafting `splitLeft a` and `splitRight a` reconstructs `a`. -/
theorem splitRight_inv {n : ℕ} (a : DyckAreaVec (n + 1)) :
    cast (graft_length_eq n (splitSize a)) (graft (splitLeft a) (splitRight a)) = a :=
  ext fun idx ↦ by
    rw [val_cast_apply]
    let idx' : Fin ((splitSize a).val + 1 + (n - (splitSize a).val)) :=
      idx.cast (graft_length_eq n (splitSize a)).symm
    change (graft (splitLeft a) (splitRight a)).val idx' = a.val idx
    have hidx'_val : idx'.val = idx.val := rfl
    by_cases h0 : idx.val = 0
    · have hidx : idx = 0 := Fin.ext h0; subst hidx
      rw [show idx' = ⟨0, by omega⟩ from Fin.ext rfl, val_graft_zero_fin, val_zero]
    · by_cases hk : idx.val ≤ (splitSize a).val
      · rw [val_graft_of_le (splitLeft a) (splitRight a) (idx := idx') (by omega) (by omega),
          val_splitLeft]
        have := one_le_of_le_splitSize a (by omega) hk
        rw [show (⟨idx'.val - 1 + 1, by have := idx.isLt; omega⟩ : Fin (n + 1)) = idx from
          Fin.ext (by change idx.val - 1 + 1 = idx.val; omega)]; omega
      · rw [val_graft_of_gt (splitLeft a) (splitRight a) (idx := idx') (by omega), val_splitRight]
        exact congrArg a.val (Fin.ext (by
          change (splitSize a).val + 1 + (idx.val - ((splitSize a).val + 1)) = idx.val; omega))

private lemma cast_graft_inj_fst {n : ℕ} {k₁ k₂ : Fin (n + 1)}
    {u₁ : DyckAreaVec k₁.val} {v₁ : DyckAreaVec (n - k₁.val)}
    {u₂ : DyckAreaVec k₂.val} {v₂ : DyckAreaVec (n - k₂.val)}
    (h : cast (graft_length_eq n k₁) (graft u₁ v₁) =
      cast (graft_length_eq n k₂) (graft u₂ v₂)) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂ u₁ v₁ u₂ v₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have : k₁.val < k₂.val := hlt
  let j : Fin (n + 1) := ⟨k₁.val + 1, by have := k₂.isLt; omega⟩
  have hj := congrArg (fun x ↦ x.val j) h; simp only [val_cast_apply] at hj
  have hj1 := graft_succ_eq_zero u₁ v₁ (by have := k₂.isLt; omega)
  have hj2 : 1 ≤ (graft u₂ v₂).val (j.cast (graft_length_eq n k₂).symm) :=
    one_le_graft_of_le u₂ v₂ (by change 1 ≤ k₁.val + 1; omega)
      (by change k₁.val + 1 ≤ k₂.val; omega)
  change (graft u₁ v₁).val (j.cast (graft_length_eq n k₁).symm) = 0 at hj1; omega

/-- Injectivity of casted `graft` on dependent `(k, u, v)` triples. -/
theorem cast_graft_eq_sigma {n : ℕ} {p q : Σ k : Fin (n + 1),
    DyckAreaVec k.val × DyckAreaVec (n - k.val)}
    (h : cast (graft_length_eq n p.1) (graft p.2.1 p.2.2) =
      cast (graft_length_eq n q.1) (graft q.2.1 q.2.2)) : p = q := by
  rcases p with ⟨k₁, u₁, v₁⟩; rcases q with ⟨k₂, u₂, v₂⟩
  have hk : k₁ = k₂ := cast_graft_inj_fst h; subst hk
  obtain ⟨rfl, rfl⟩ := graft_inj.mp ((cast (graft_length_eq n k₁)).injective h); rfl

/-- First-zero splitting bijection induced by preorder root-grafting. -/
def splitEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), DyckAreaVec k.val × DyckAreaVec (n - k.val)) ≃ DyckAreaVec (n + 1) where
  toFun p := cast (graft_length_eq n p.1) (graft p.2.1 p.2.2)
  invFun a := ⟨splitSize a, splitLeft a, splitRight a⟩
  left_inv _ := cast_graft_eq_sigma (splitRight_inv _)
  right_inv := splitRight_inv

@[simp, grind =] theorem splitEquiv_apply {n : ℕ} (k : Fin (n + 1))
    (u : DyckAreaVec k.val) (v : DyckAreaVec (n - k.val)) :
    splitEquiv n ⟨k, u, v⟩ = cast (graft_length_eq n k) (graft u v) := by rfl

@[simp, grind =] theorem splitEquiv_symm_apply {n : ℕ} (a : DyckAreaVec (n + 1)) :
    (splitEquiv n).symm a = ⟨splitSize a, splitLeft a, splitRight a⟩ := by rfl

@[simp] theorem splitSize_cast_graft {n : ℕ} (k : Fin (n + 1))
    (u : DyckAreaVec k.val) (v : DyckAreaVec (n - k.val)) :
    splitSize (cast (graft_length_eq n k) (graft u v)) = k :=
  congrArg Sigma.fst ((splitEquiv n).symm_apply_apply ⟨k, u, v⟩)

/-- Congruence of `DyckAreaVec.cast` applied to `DyckAreaVec.graft` along equal summand lengths. -/
theorem cast_graft_congr {k₁ m₁ k₂ m₂ n : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    (h₁ : k₁ + 1 + m₁ = n) (h₂ : k₂ + 1 + m₂ = n)
    (u : DyckAreaVec k₁) (v : DyckAreaVec m₁) :
    cast h₁ (graft u v) = cast h₂ (graft (cast hk u) (cast hm v)) := by
  subst hk; subst hm; cases Subsingleton.elim h₁ h₂; simp

end DyckAreaVec

namespace BinaryTree

/-- Preorder area vector $\alpha(t) \in \mathrm{Area}_{|t|}$ of a rooted binary tree `t`. -/
def toDyckAreaVec : (t : BinaryTree Unit) → DyckAreaVec t.numNodes
  | .nil => ⊥
  | .node _ l r => DyckAreaVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
      (DyckAreaVec.graft (toDyckAreaVec l) (toDyckAreaVec r))

@[simp, grind =] theorem toDyckAreaVec_nil : toDyckAreaVec .nil = ⊥ := by rfl

@[simp, grind =] theorem toDyckAreaVec_node (l r : BinaryTree Unit) :
    toDyckAreaVec (l △ r) = DyckAreaVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
      (DyckAreaVec.graft (toDyckAreaVec l) (toDyckAreaVec r)) := by rfl

/-- Decomposition of `(n + 1)`-node binary trees into left and right subtrees. -/
def treesSuccEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), BinaryTree.treesOfNumNodesEq k.val ×
      BinaryTree.treesOfNumNodesEq (n - k.val)) ≃ BinaryTree.treesOfNumNodesEq (n + 1) where
  toFun p := ⟨p.2.1.val △ p.2.2.val, by
    rw [BinaryTree.mem_treesOfNumNodesEq, BinaryTree.numNodes,
      BinaryTree.mem_treesOfNumNodesEq.mp p.2.1.property,
      BinaryTree.mem_treesOfNumNodesEq.mp p.2.2.property]; have := p.1.isLt; omega⟩
  invFun := fun ⟨t, ht⟩ ↦ match t, BinaryTree.mem_treesOfNumNodesEq.mp ht with
    | .nil, hnodes => False.elim (by simp at hnodes)
    | .node () l r, hnodes =>
      ⟨⟨l.numNodes, by simp [BinaryTree.numNodes] at hnodes; omega⟩,
        ⟨l, BinaryTree.mem_treesOfNumNodesEq.mpr rfl⟩,
        ⟨r, BinaryTree.mem_treesOfNumNodesEq.mpr
          (by simp [BinaryTree.numNodes] at hnodes; change _ = n - l.numNodes; omega)⟩⟩
  left_inv := by
    rintro ⟨⟨k, _⟩, ⟨l, hl⟩, ⟨r, _⟩⟩
    have hl' : l.numNodes = k := BinaryTree.mem_treesOfNumNodesEq.mp hl; subst hl'; rfl
  right_inv := by
    rintro ⟨_ | ⟨⟨⟩, l, r⟩, ht⟩
    · simp at ht
    · rfl

@[simp] theorem treesSuccEquiv_symm_node {n : ℕ} (l r : BinaryTree Unit)
    (ht : l △ r ∈ BinaryTree.treesOfNumNodesEq (n + 1)) :
    (treesSuccEquiv n).symm ⟨l △ r, ht⟩ =
      ⟨⟨l.numNodes, by have h := BinaryTree.mem_treesOfNumNodesEq.mp ht; simp at h; omega⟩,
        ⟨l, BinaryTree.mem_treesOfNumNodesEq.mpr rfl⟩,
        ⟨r, BinaryTree.mem_treesOfNumNodesEq.mpr (by
          have h := BinaryTree.mem_treesOfNumNodesEq.mp ht
          simp [BinaryTree.numNodes] at h; change _ = n - l.numNodes; omega)⟩⟩ := by rfl

/-- Explicit bijection between `n`-node rooted binary trees and `DyckAreaVec n`. -/
def treesEquivDyckAreaVec : (n : ℕ) → BinaryTree.treesOfNumNodesEq n ≃ DyckAreaVec n
  | 0 => ⟨fun t ↦ DyckAreaVec.cast (BinaryTree.mem_treesOfNumNodesEq.mp t.property)
    (toDyckAreaVec t.val),
      fun _ ↦ ⟨.nil, by simp⟩,
      fun ⟨t, ht⟩ ↦ by
        rcases t with _ | ⟨_, _, _⟩
        · rfl
        · simp at ht,
      fun _ ↦ Subsingleton.elim _ _⟩
  | n + 1 => (treesSuccEquiv n).symm.trans <|
      (Equiv.sigmaCongrRight fun (k : Fin (n + 1)) ↦
        have : k.val < n + 1 := k.isLt; have : n - k.val < n + 1 := by omega
        Equiv.prodCongr (treesEquivDyckAreaVec k.val)
          (treesEquivDyckAreaVec (n - k.val))).trans (DyckAreaVec.splitEquiv n)
termination_by n => n

@[simp, grind =] theorem treesEquivDyckAreaVec_apply {n : ℕ} (t : BinaryTree.treesOfNumNodesEq n) :
    treesEquivDyckAreaVec n t =
      DyckAreaVec.cast (BinaryTree.mem_treesOfNumNodesEq.mp t.property) (toDyckAreaVec t.val) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n; · rw [treesEquivDyckAreaVec]; rfl
    rcases t with ⟨_ | ⟨⟨⟩, l, r⟩, ht⟩; · simp at ht
    have ht' : (l △ r).numNodes = n + 1 := BinaryTree.mem_treesOfNumNodesEq.mp ht
    have hl_lt : l.numNodes < n + 1 := by simp [BinaryTree.numNodes] at ht'; omega
    have hr_lt : n - l.numNodes < n + 1 := by omega
    have hr_eq : r.numNodes = n - l.numNodes := by simp [BinaryTree.numNodes] at ht'; omega
    rw [treesEquivDyckAreaVec]
    simp only [Equiv.trans_apply, treesSuccEquiv_symm_node,
      Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply, Prod.map_apply]
    change DyckAreaVec.splitEquiv n ⟨⟨l.numNodes, hl_lt⟩,
      treesEquivDyckAreaVec l.numNodes ⟨l, _⟩,
      treesEquivDyckAreaVec (n - l.numNodes) ⟨r, _⟩⟩ = _
    rw [DyckAreaVec.splitEquiv_apply, ih l.numNodes hl_lt, ih (n - l.numNodes) hr_lt,
      toDyckAreaVec_node, DyckAreaVec.cast_trans]
    exact (DyckAreaVec.cast_graft_congr (rfl : l.numNodes = l.numNodes) hr_eq _ _
      (toDyckAreaVec l) (toDyckAreaVec r)).symm

/-- Explicit bijection between `n`-node rooted binary trees and `KupischSeq n`. -/
def treesEquivKupischSeq (n : ℕ) : BinaryTree.treesOfNumNodesEq n ≃ KupischSeq n :=
  (treesEquivDyckAreaVec n).trans (DyckAreaVec.orderIsoKupischSeq n).toEquiv

@[simp, grind =] theorem treesEquivKupischSeq_apply {n : ℕ} (t : BinaryTree.treesOfNumNodesEq n) :
    treesEquivKupischSeq n t =
      DyckAreaVec.orderIsoKupischSeq n (treesEquivDyckAreaVec n t) := by rfl

@[simp, grind =] theorem treesEquivKupischSeq_symm_apply {n : ℕ} (c : KupischSeq n) :
    (treesEquivKupischSeq n).symm c =
      (treesEquivDyckAreaVec n).symm ((DyckAreaVec.orderIsoKupischSeq n).symm c) := by rfl

end BinaryTree

namespace DyckWord

/-- Explicit bijection between Dyck words of semilength `n` and `DyckAreaVec n`. -/
def equivDyckAreaVec (n : ℕ) : {p : DyckWord // p.semilength = n} ≃ DyckAreaVec n :=
  (DyckWord.equivTreesOfNumNodesEq n).trans (BinaryTree.treesEquivDyckAreaVec n)

@[simp, grind =] theorem equivDyckAreaVec_apply {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    equivDyckAreaVec n p =
      BinaryTree.treesEquivDyckAreaVec n (DyckWord.equivTreesOfNumNodesEq n p) := by rfl

@[simp, grind =] theorem equivDyckAreaVec_symm_apply {n : ℕ} (a : DyckAreaVec n) :
    (equivDyckAreaVec n).symm a =
      (DyckWord.equivTreesOfNumNodesEq n).symm ((BinaryTree.treesEquivDyckAreaVec n).symm a) := by
  rfl

/-- Explicit bijection between Dyck words of semilength `n` and `KupischSeq n`. -/
def equivKupischSeq (n : ℕ) : {p : DyckWord // p.semilength = n} ≃ KupischSeq n :=
  (equivDyckAreaVec n).trans (DyckAreaVec.orderIsoKupischSeq n).toEquiv

@[simp, grind =] theorem equivKupischSeq_apply {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    equivKupischSeq n p = DyckAreaVec.orderIsoKupischSeq n (equivDyckAreaVec n p) := by rfl

@[simp, grind =] theorem equivKupischSeq_symm_apply {n : ℕ} (c : KupischSeq n) :
    (equivKupischSeq n).symm c =
      (equivDyckAreaVec n).symm ((DyckAreaVec.orderIsoKupischSeq n).symm c) := by rfl

end DyckWord

/-- The number of Dyck area vectors of length `n` equals the `n`-th Catalan number `catalan n`. -/
theorem DyckAreaVec.card_eq_catalan (n : ℕ) : Fintype.card (DyckAreaVec n) = catalan n := by
  rw [← Fintype.card_congr (BinaryTree.treesEquivDyckAreaVec n), Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- The number of Kupisch sequences of length `n` equals the `n`-th Catalan number `catalan n`. -/
theorem KupischSeq.card_eq_catalan (n : ℕ) : Fintype.card (KupischSeq n) = catalan n := by
  rw [← Fintype.card_congr (DyckAreaVec.orderIsoKupischSeq n).toEquiv, DyckAreaVec.card_eq_catalan]

end PaperLib

