/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.Kupisch

/-!
# Pallo Bracket Vectors, Bounded Lattice Structure, and Inorder Root-Grafting

For rooted binary trees listed in inorder $0, \dots, n - 1$, recording the left-subtree size $w_i$
of node $i$ produces Pallo's bracket vectors (`PaperLib.IsPalloVec`, `PaperLib.PalloVec n`). Under
componentwise inequality, `PaperLib.PalloVec n` is closed under coordinatewise meets
(`PaperLib.IsPalloVec.inf`) and forms a finite bounded lattice (`PaperLib.PalloVec.instLattice`,
`PaperLib.PalloVec.instBoundedOrder`) with Catalan cardinality `catalan n`. All results are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.palloLeftBracket`, `PaperLib.IsPalloVec`, `PaperLib.PalloVec`,
  `PaperLib.PalloVec.cast`, `PaperLib.PalloVec.igraft`: Pallo bracket vectors of length `n`,
  transport along length equalities, and inorder root-grafting.
* `PaperLib.PalloVec.instSemilatticeInf`, `PaperLib.PalloVec.instBoundedOrder`,
  `PaperLib.PalloVec.instLattice`, `PaperLib.PalloVec.upperBoundsFinset`: coordinatewise meet and
  finite bounded lattice structure on `PaperLib.PalloVec n`.
* `PaperLib.PalloVec.splitRoot`, `PaperLib.PalloVec.splitLeft`, `PaperLib.PalloVec.splitRight`,
  `PaperLib.PalloVec.splitEquiv`: maximal fixed-point root recovery and inorder splitting bijection.
* `PaperLib.BinaryTree.toPalloVec`, `PaperLib.BinaryTree.treesEquivPalloVec`,
  `PaperLib.DyckWord.equivPalloVec`: explicit tree and Dyck-word bijections.

## Main results

* `PaperLib.IsPalloVec.inf`, `PaperLib.PalloVec.sup_eq_inf'_upperBounds`: closure under
  coordinatewise meets and characterization of the Tamari join as the meet of upper bounds.
* `PaperLib.PalloVec.isPalloVec_igraftFn`, `PaperLib.PalloVec.igraft_le_igraft_iff`,
  `PaperLib.PalloVec.splitRight_inv`, `PaperLib.PalloVec.cast_igraft_eq_sigma`: order-embedding
  and splitting-inverse properties of inorder root-grafting.
* `PaperLib.BinaryTree.treesEquivPalloVec_apply`,
  `PaperLib.BinaryTree.toPalloVec_injective_of_numNodes_eq`, `PaperLib.PalloVec.card_eq_catalan`:
  recursive characterization and injectivity of `PaperLib.BinaryTree.toPalloVec` and Catalan
  cardinality formula `Fintype.card (PaperLib.PalloVec n) = catalan n`.

## References

* J. M. Pallo, *Enumerating, ranking and unranking binary trees*, The Computer Journal **29**
  (1986), no. 2, 171–175, `doi:10.1093/comjnl/29.2.171`.
* E. Mäkinen, *On the rotation distance of binary trees*, Information Processing Letters **26**
  (1988), no. 5, 271–272, `doi:10.1016/0020-0190(88)90153-6`.
* W. Geyer, *On Tamari lattices*, Discrete Mathematics **133** (1994), no. 1–3, 99–122,
  `doi:10.1016/0012-365x(94)90019-1`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, `doi:10.1007/978-3-642-59101-3`.
* R. P. Stanley (with S. Fomin), *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511609589`.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Cambridge University Press, 2006, `doi:10.1017/cbo9780511614309`.
-/

public section

open Finset
open scoped BinaryTree

namespace PaperLib

/-! ### Pallo bracket vectors, bounded Tamari lattice, and inorder root-grafting -/

/-- Left-bracket endpoint $\ell_i(w) := i - w_i$ of a tuple `w : Fin n → ℕ` at index `i`. -/
@[expose] def palloLeftBracket {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ := i.val - w i

/-- Definitional expansion of `palloLeftBracket`. -/
theorem palloLeftBracket_def {n : ℕ} (w : Fin n → ℕ) :
    palloLeftBracket w = fun i ↦ i.val - w i := rfl

/-- Evaluation of `palloLeftBracket w i` as `i.1 - w i`. -/
@[simp, grind =] theorem palloLeftBracket_apply {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    palloLeftBracket w i = i.val - w i := rfl

/-- A function `w : Fin n → ℕ` is a *Pallo bracket vector of length `n`* if `w i ≤ i` for all `i`
and `j ≤ i` with `i - w i ≤ j` implies `i - w i ≤ j - w j`. -/
@[expose] def IsPalloVec {n : ℕ} (w : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, w i ≤ i.val) ∧
    ∀ i j : Fin n, j ≤ i → i.val - w i ≤ j.val → i.val - w i ≤ j.val - w j

/-- Definitional expansion of `IsPalloVec`. -/
theorem isPalloVec_def {n : ℕ} (w : Fin n → ℕ) :
    IsPalloVec w = ((∀ i : Fin n, w i ≤ i.val) ∧
      ∀ i j : Fin n, j ≤ i → i.val - w i ≤ j.val → i.val - w i ≤ j.val - w j) := rfl

/-- Equivalence characterization of `IsPalloVec`. -/
@[grind =] theorem isPalloVec_iff {n : ℕ} {w : Fin n → ℕ} :
    IsPalloVec w ↔ (∀ i : Fin n, w i ≤ i.val) ∧
      ∀ i j : Fin n, j ≤ i → i.val - w i ≤ j.val → i.val - w i ≤ j.val - w j := Iff.rfl

/-- Equivalent characterization of `IsPalloVec` in terms of `palloLeftBracket`. -/
theorem isPalloVec_iff_leftBracket {n : ℕ} {w : Fin n → ℕ} :
    IsPalloVec w ↔ (∀ i : Fin n, w i ≤ i.val) ∧
      ∀ i j : Fin n, palloLeftBracket w i ≤ j.val → j ≤ i →
        palloLeftBracket w i ≤ palloLeftBracket w j :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hlj hji ↦ h2 i j hji hlj⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hji hlj ↦ h2 i j hlj hji⟩⟩

/-- Computable decidability of `IsPalloVec`. -/
instance instDecidablePredIsPalloVec {n : ℕ} : DecidablePred (IsPalloVec (n := n)) := fun w ↦
  instDecidableAnd (dp := Fintype.decidableForallFintype (p := fun i ↦ w i ≤ i.val))
    (dq := Fintype.decidableForallFintype (p := fun i ↦
      ∀ j : Fin n, j ≤ i → i.val - w i ≤ j.val → i.val - w i ≤ j.val - w j))

namespace IsPalloVec

/-- Coordinate upper bound `w i ≤ i` for `IsPalloVec w`. -/
theorem le_index {n : ℕ} {w : Fin n → ℕ} (hw : IsPalloVec w) (i : Fin n) : w i ≤ i.val := hw.1 i

/-- Left-bracket nesting inequality `i - w i ≤ j - w j` for `IsPalloVec w`. -/
theorem bracket_le {n : ℕ} {w : Fin n → ℕ} (hw : IsPalloVec w) {i j : Fin n}
    (hji : j ≤ i) (hlj : i.val - w i ≤ j.val) : i.val - w i ≤ j.val - w j := hw.2 i j hji hlj

/-- Coordinatewise `min` preserves `IsPalloVec`. -/
theorem inf {n : ℕ} {u v : Fin n → ℕ} (hu : IsPalloVec u) (hv : IsPalloVec v) :
    IsPalloVec (fun i ↦ min (u i) (v i)) :=
  ⟨fun i ↦ (min_le_left _ _).trans (hu.le_index i), fun i j hji hlj ↦ by
    dsimp only at hlj ⊢
    have hlu : i.val - u i ≤ j.val - u j := hu.bracket_le hji (by omega)
    have hlv : i.val - v i ≤ j.val - v j := hv.bracket_le hji (by omega)
    omega⟩

end IsPalloVec

/-- Positive witness: `(0, 0, 2)` is a Pallo bracket vector of length `3`. -/
theorem exists_isPalloVec_fin_three : ∃ w : Fin 3 → ℕ, IsPalloVec w := ⟨![0, 0, 2], by decide⟩

/-- Negative witness: `(0, 1, 1)` is not a Pallo bracket vector of length `3` (violating nesting
at `i = 2, j = 1`), even though it is a Dyck area vector. -/
theorem exists_not_isPalloVec_fin_three : ∃ w : Fin 3 → ℕ, ¬ IsPalloVec w :=
  ⟨![0, 1, 1], by decide⟩

/-- The bundled type $\mathrm{Pallo}_n$ of Pallo bracket vectors of length `n`. -/
@[expose] def PalloVec (n : ℕ) : Type := {w : Fin n → ℕ // IsPalloVec w}

namespace PalloVec

/-- Construct an element of `PalloVec n` from a function and a proof of `IsPalloVec`. -/
@[expose] def mk {n : ℕ} (w : Fin n → ℕ) (hw : IsPalloVec w) : PalloVec n := ⟨w, hw⟩

@[simp, grind =] theorem val_mk {n : ℕ} (w : Fin n → ℕ) (hw : IsPalloVec w) :
    (mk w hw).val = w := rfl

@[simp] theorem mk_val {n : ℕ} (w : PalloVec n) : mk w.val w.property = w := rfl

/-- Two Pallo bracket vectors are equal if and only if all of their coordinates agree. -/
@[ext] theorem ext {n : ℕ} {u v : PalloVec n} (h : ∀ i : Fin n, u.val i = v.val i) : u = v :=
  Subtype.ext (funext h)

/-- Underlying `IsPalloVec` predicate of `w : PalloVec n`. -/
theorem isPalloVec {n : ℕ} (w : PalloVec n) : IsPalloVec w.val := w.property

/-- Coordinate upper bound `w i ≤ i` for `w : PalloVec n`. -/
theorem le_index {n : ℕ} (w : PalloVec n) (i : Fin n) : w.val i ≤ i.val := w.property.le_index i

/-- Left-bracket nesting inequality `i - w i ≤ j - w j` for `w : PalloVec n`. -/
theorem bracket_le {n : ℕ} (w : PalloVec n) {i j : Fin n} (hji : j ≤ i)
    (hlj : i.val - w.val i ≤ j.val) : i.val - w.val i ≤ j.val - w.val j :=
  w.property.bracket_le hji hlj

@[simp, grind =] theorem val_zero {n : ℕ} (w : PalloVec (n + 1)) : w.val 0 = 0 :=
  Nat.eq_zero_of_le_zero (w.le_index 0)

/-- Computable decidable equality on `PalloVec n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (PalloVec n) :=
  inferInstanceAs (DecidableEq {w : Fin n → ℕ // IsPalloVec w})

/-- Computable `Fintype` instance on `PalloVec n` via embedding into `Fin n → Fin (n + 1)`. -/
instance instFintype (n : ℕ) : Fintype (PalloVec n) :=
  Fintype.ofEquiv {f : Fin n → Fin (n + 1) // IsPalloVec (fun i ↦ (f i).val)}
    ⟨fun f ↦ mk (fun i ↦ (f.val i).val) f.property,
      fun w ↦ ⟨fun i ↦ ⟨w.val i, (w.le_index i).trans_lt (Nat.lt_succ_of_lt i.isLt)⟩, w.property⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl), fun _ ↦ ext fun _ ↦ rfl⟩

/-- Componentwise meet-semilattice structure on `PalloVec n`. -/
instance instSemilatticeInf (n : ℕ) : SemilatticeInf (PalloVec n) where
  le u v := ∀ i : Fin n, u.val i ≤ v.val i
  le_refl _ _ := le_rfl
  le_trans _ _ _ huv hvw i := (huv i).trans (hvw i)
  le_antisymm _ _ huv hvu := ext fun i ↦ (huv i).antisymm (hvu i)
  inf u v := mk (fun i ↦ min (u.val i) (v.val i)) (u.property.inf v.property)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ hwu hwv i := le_min (hwu i) (hwv i)

/-- Componentwise inequality characterization on `PalloVec n`. -/
theorem le_def {n : ℕ} {u v : PalloVec n} : u ≤ v ↔ ∀ i : Fin n, u.val i ≤ v.val i := Iff.rfl

/-- Strict componentwise inequality characterization on `PalloVec n`. -/
theorem lt_iff {n : ℕ} {u v : PalloVec n} :
    u < v ↔ (∀ i : Fin n, u.val i ≤ v.val i) ∧ ∃ i : Fin n, u.val i < v.val i := by
  rw [lt_iff_le_not_ge, le_def, le_def, not_forall]
  exact ⟨fun ⟨hle, i, hi⟩ ↦ ⟨hle, i, Nat.lt_of_not_le hi⟩,
    fun ⟨hle, i, hi⟩ ↦ ⟨hle, i, Nat.not_le_of_lt hi⟩⟩

/-- Computable decidability of componentwise inequality on `PalloVec n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (PalloVec n) :=
  fun u v ↦ Fintype.decidableForallFintype (p := fun i : Fin n ↦ u.val i ≤ v.val i)

/-- Bounded order structure on `PalloVec n` with `⊥ = 0` and `⊤ = (0, 1, …, n - 1)`. -/
instance instBoundedOrder (n : ℕ) : BoundedOrder (PalloVec n) where
  bot := mk (fun _ ↦ 0) ⟨fun _ ↦ Nat.zero_le _, fun i j hji hlj ↦ by
    have : j.val ≤ i.val := hji; dsimp only at hlj ⊢; omega⟩
  bot_le _ _ := Nat.zero_le _
  top := mk (fun i ↦ i.val) ⟨fun _ ↦ le_rfl, fun i j _ _ ↦ by dsimp only; omega⟩
  le_top w i := w.le_index i

@[simp, grind =] theorem val_inf {n : ℕ} (u v : PalloVec n) (i : Fin n) :
    (u ⊓ v).val i = min (u.val i) (v.val i) := rfl

@[simp, grind =] theorem val_bot {n : ℕ} (i : Fin n) : (⊥ : PalloVec n).val i = 0 := rfl

@[simp, grind =] theorem val_top {n : ℕ} (i : Fin n) : (⊤ : PalloVec n).val i = i.val := rfl

/-- `PalloVec 0` has a unique element (the empty bracket vector). -/
instance instUniqueZero : Unique (PalloVec 0) := ⟨⟨⊥⟩, fun _ ↦ ext fun i ↦ Fin.elim0 i⟩

/-- `PalloVec 1` has a unique element `(0)`. -/
instance instUniqueOne : Unique (PalloVec 1) :=
  ⟨⟨⊥⟩, fun w ↦ ext fun i ↦ by fin_cases i; simp⟩

/-- `PalloVec (n + 2)` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialSuccSucc (n : ℕ) : Nontrivial (PalloVec (n + 2)) :=
  ⟨⟨⊥, ⊤, fun h ↦ by simpa using congrFun (congrArg Subtype.val h) ⟨1, by omega⟩⟩⟩

/-- `PalloVec n` is nontrivial whenever `2 ≤ n`. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (PalloVec n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; infer_instance

/-- Reindexing a Pallo bracket vector along `h : m = n` preserves `IsPalloVec`. -/
theorem isPalloVec_cast {m n : ℕ} (h : m = n) (w : PalloVec m) :
    IsPalloVec (fun i : Fin n ↦ w.val (i.cast h.symm)) := by subst h; exact w.property

/-- Transport a Pallo bracket vector along `h : m = n` as an order isomorphism. -/
def cast {m n : ℕ} (h : m = n) : PalloVec m ≃o PalloVec n where
  toFun u := mk (fun i ↦ u.val (i.cast h.symm)) (isPalloVec_cast h u)
  invFun v := mk (fun i ↦ v.val (i.cast h)) (isPalloVec_cast h.symm v)
  left_inv u := ext fun i ↦ by change u.val ((i.cast h).cast h.symm) = u.val i; simp
  right_inv v := ext fun i ↦ by change v.val ((i.cast h.symm).cast h) = v.val i; simp
  map_rel_iff' {u v} :=
    ⟨fun hle i ↦ by have hi := hle (i.cast h); simpa using (hi : u.val _ ≤ v.val _),
      fun hle i ↦ hle (i.cast h.symm)⟩

@[simp, grind =] theorem val_cast_apply {m n : ℕ} (h : m = n) (w : PalloVec m) (i : Fin n) :
    (cast h w).val i = w.val (i.cast h.symm) := by rfl

@[simp, grind =] theorem cast_symm {m n : ℕ} (h : m = n) :
    (PalloVec.cast h).symm = PalloVec.cast h.symm := by rfl

@[simp] theorem cast_refl (n : ℕ) (w : PalloVec n) : cast rfl w = w := ext fun _ ↦ rfl

@[simp] theorem cast_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (w : PalloVec k) :
    cast h₂ (cast h₁ w) = cast (h₁.trans h₂) w := ext fun _ ↦ rfl

/-- Raw underlying function of the inorder root-grafted vector `igraft u v` on `Fin (k + 1 + m)`. -/
def igraftFn {k m : ℕ} (u : PalloVec k) (v : PalloVec m) (idx : Fin (k + 1 + m)) : ℕ :=
  if hlt : idx.val < k then u.val ⟨idx.val, hlt⟩
  else if heq : idx.val = k then k
  else v.val ⟨idx.val - (k + 1), by omega⟩

private lemma igraftFn_of_lt {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} (hlt : idx.val < k) :
    igraftFn u v idx = u.val ⟨idx.val, hlt⟩ := by simp [igraftFn, hlt]

private lemma igraftFn_eq_root {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} (heq : idx.val = k) :
    igraftFn u v idx = k := by simp [igraftFn, heq]

private lemma igraftFn_of_gt {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} (hgt : k + 1 ≤ idx.val) :
    igraftFn u v idx = v.val ⟨idx.val - (k + 1), by omega⟩ := by
  have hnot : ¬ idx.val < k := by omega
  have hne : idx.val ≠ k := by omega
  simp [igraftFn, hnot, hne]

/-- Inorder root-grafting preserves `IsPalloVec`. -/
theorem isPalloVec_igraftFn {k m : ℕ} (u : PalloVec k) (v : PalloVec m) :
    IsPalloVec (igraftFn u v) := by
  refine ⟨fun idx ↦ ?_, fun i j hji hlj ↦ ?_⟩
  · by_cases hlt : idx.val < k
    · rw [igraftFn_of_lt u v hlt]; exact u.le_index ⟨idx.val, hlt⟩
    · by_cases heq : idx.val = k
      · rw [igraftFn_eq_root u v heq]; omega
      · rw [igraftFn_of_gt u v (by omega)]
        have hv := v.le_index ⟨idx.val - (k + 1), by omega⟩
        change v.val _ ≤ idx.val - (k + 1) at hv; omega
  · have hji_val : j.val ≤ i.val := hji
    by_cases hi_lt : i.val < k
    · have hj_lt : j.val < k := by omega
      rw [igraftFn_of_lt u v hi_lt] at hlj ⊢
      rw [igraftFn_of_lt u v hj_lt]
      exact u.bracket_le (show (⟨j.val, hj_lt⟩ : Fin k) ≤ ⟨i.val, hi_lt⟩ from hji_val) hlj
    · by_cases hi_eq : i.val = k
      · rw [igraftFn_eq_root u v hi_eq]; omega
      · have hi_gt : k + 1 ≤ i.val := by omega
        let si : Fin m := ⟨i.val - (k + 1), by omega⟩
        have hgi : igraftFn u v i = v.val si := igraftFn_of_gt u v hi_gt
        rw [hgi] at hlj ⊢
        have hv_le : v.val si ≤ i.val - (k + 1) := v.le_index si
        have hj_gt : k + 1 ≤ j.val := by omega
        let sj : Fin m := ⟨j.val - (k + 1), by omega⟩
        have hgj : igraftFn u v j = v.val sj := igraftFn_of_gt u v hj_gt
        rw [hgj]
        have hsji : sj ≤ si := by change j.val - (k + 1) ≤ i.val - (k + 1); omega
        have hvb := v.bracket_le hsji
          (by change (i.val - (k + 1)) - v.val si ≤ j.val - (k + 1); omega)
        change (i.val - (k + 1)) - v.val si ≤ (j.val - (k + 1)) - v.val sj at hvb
        have hvv : v.val sj ≤ j.val - (k + 1) := v.le_index sj
        omega

/-- Inorder root-grafting $\mathrm{igraft}(u, v) \in \mathrm{Pallo}_{k + 1 + m}$ of `u` and `v`. -/
def igraft {k m : ℕ} (u : PalloVec k) (v : PalloVec m) : PalloVec (k + 1 + m) :=
  mk (igraftFn u v) (isPalloVec_igraftFn u v)

/-- Piecewise characterization of `(igraft u v).1 idx`. -/
theorem val_igraft_def {k m : ℕ} (u : PalloVec k) (v : PalloVec m) (idx : Fin (k + 1 + m)) :
    (igraft u v).val idx = if hlt : idx.val < k then u.val ⟨idx.val, hlt⟩
      else if heq : idx.val = k then k
      else v.val ⟨idx.val - (k + 1), by omega⟩ := by rfl

@[simp, grind =] theorem val_igraft_left {k m : ℕ} (u : PalloVec k) (v : PalloVec m) (i : Fin k) :
    (igraft u v).val ⟨i.val, by omega⟩ = u.val i := by
  change igraftFn u v ⟨i.val, by omega⟩ = u.val i; rw [igraftFn_of_lt u v i.isLt]

@[simp, grind =] theorem val_igraft_root {k m : ℕ} (u : PalloVec k) (v : PalloVec m) :
    (igraft u v).val ⟨k, by omega⟩ = k := igraftFn_eq_root u v rfl

@[simp, grind =] theorem val_igraft_right {k m : ℕ} (u : PalloVec k) (v : PalloVec m) (j : Fin m) :
    (igraft u v).val ⟨k + 1 + j.val, by omega⟩ = v.val j := by
  change igraftFn u v ⟨k + 1 + j.val, by omega⟩ = v.val j
  rw [igraftFn_of_gt u v (by dsimp only; omega)]
  exact congrArg v.val (Fin.ext (by change k + 1 + j.val - (k + 1) = j.val; omega))

/-- Evaluation of `igraft u v` on the left-subtree range `idx < k`. -/
theorem val_igraft_of_lt {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} (hlt : idx.val < k) :
    (igraft u v).val idx = u.val ⟨idx.val, hlt⟩ := igraftFn_of_lt u v hlt

/-- Evaluation of `igraft u v` on the right-subtree range `k + 1 ≤ idx`. -/
theorem val_igraft_of_gt {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} (hgt : k + 1 ≤ idx.val) :
    (igraft u v).val idx = v.val ⟨idx.val - (k + 1), by omega⟩ := igraftFn_of_gt u v hgt

/-- For every `idx > k`, `(igraft u v).1 idx < idx.1` (so `k` is the largest fixed point). -/
theorem val_igraft_lt_of_gt {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} (hgt : k < idx.val) : (igraft u v).val idx < idx.val := by
  rw [val_igraft_of_gt u v hgt]
  have hv := v.le_index ⟨idx.val - (k + 1), by omega⟩
  change v.val _ ≤ idx.val - (k + 1) at hv; omega

/-- Exact order-embedding characterization of `igraft` for fixed subtree sizes `k, m`. -/
@[simp] theorem igraft_le_igraft_iff {k m : ℕ} {u u' : PalloVec k} {v v' : PalloVec m} :
    igraft u v ≤ igraft u' v' ↔ u ≤ u' ∧ v ≤ v' := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ idx ↦ ?_⟩
  · have hi := h ⟨i.val, by omega⟩; rwa [val_igraft_left, val_igraft_left] at hi
  · have hj := h ⟨k + 1 + j.val, by omega⟩; rwa [val_igraft_right, val_igraft_right] at hj
  · by_cases hlt : idx.val < k
    · rw [val_igraft_of_lt u v hlt, val_igraft_of_lt u' v' hlt]; exact hu ⟨idx.val, hlt⟩
    · by_cases heq : idx.val = k
      · have hidx : idx = ⟨k, by omega⟩ := Fin.ext heq; simp [hidx]
      · rw [val_igraft_of_gt u v (by omega), val_igraft_of_gt u' v' (by omega)]
        exact hv ⟨idx.val - (k + 1), by omega⟩

/-- Injectivity of `PalloVec.igraft` at fixed subtree sizes `k, m`. -/
theorem igraft_inj {k m : ℕ} {u u' : PalloVec k} {v v' : PalloVec m} :
    igraft u v = igraft u' v' ↔ u = u' ∧ v = v' := by
  rw [le_antisymm_iff, igraft_le_igraft_iff, igraft_le_igraft_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩,
    fun ⟨rfl, rfl⟩ ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩

/-- Inorder root-grafting is strictly monotone in its left argument. -/
theorem igraft_lt_igraft_left {k m : ℕ} {u u' : PalloVec k} (hu : u < u') (v : PalloVec m) :
    igraft u v < igraft u' v := by
  rw [lt_iff_le_and_ne] at hu ⊢
  exact ⟨igraft_le_igraft_iff.mpr ⟨hu.1, le_rfl⟩, fun heq ↦ hu.2 (igraft_inj.mp heq).1⟩

/-- Inorder root-grafting is strictly monotone in its right argument. -/
theorem igraft_lt_igraft_right {k m : ℕ} (u : PalloVec k) {v v' : PalloVec m} (hv : v < v') :
    igraft u v < igraft u v' := by
  rw [lt_iff_le_and_ne] at hv ⊢
  exact ⟨igraft_le_igraft_iff.mpr ⟨le_rfl, hv.1⟩, fun heq ↦ hv.2 (igraft_inj.mp heq).2⟩

/-! ### Maximal-fixed-point splitting, binary-tree encoding, and Catalan count -/

/-- Finset of fixed-point indices `{idx | w idx = idx}` of `w : PalloVec (n + 1)` (always
containing `0`). -/
def fixedPoints {n : ℕ} (w : PalloVec (n + 1)) : Finset (Fin (n + 1)) :=
  {idx : Fin (n + 1) | w.val idx = idx.val}

/-- Every `w : PalloVec (n + 1)` has at least one fixed point `w idx = idx` (namely `0`). -/
theorem fixedPoints_nonempty {n : ℕ} (w : PalloVec (n + 1)) : (fixedPoints w).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, val_zero w⟩⟩

/-- Root inorder index $k = \max \{idx \mid w_{idx} = idx\}$ of `w : PalloVec (n + 1)`. -/
def splitRoot {n : ℕ} (w : PalloVec (n + 1)) : Fin (n + 1) :=
  (fixedPoints w).max' (fixedPoints_nonempty w)

@[simp, grind =] theorem val_splitRoot_self {n : ℕ} (w : PalloVec (n + 1)) :
    w.val (splitRoot w) = (splitRoot w).val :=
  (Finset.mem_filter.mp (Finset.max'_mem (fixedPoints w) (fixedPoints_nonempty w))).2

/-- Every fixed point `w idx = idx` of `w : PalloVec (n + 1)` is bounded above by `splitRoot w`. -/
theorem le_splitRoot_of_fixed {n : ℕ} (w : PalloVec (n + 1)) {idx : Fin (n + 1)}
    (h : w.val idx = idx.val) : idx ≤ splitRoot w :=
  Finset.le_max' (fixedPoints w) idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h⟩)

/-- For every `i > splitRoot w`, the bracket condition forces `w i + (splitRoot w + 1) ≤ i`. -/
theorem val_add_splitRoot_succ_le_of_gt {n : ℕ} (w : PalloVec (n + 1)) {i : Fin (n + 1)}
    (hgt : (splitRoot w).val < i.val) : w.val i + ((splitRoot w).val + 1) ≤ i.val := by
  have hne : w.val i ≠ i.val := fun hfix ↦
    Nat.not_le_of_lt hgt (le_splitRoot_of_fixed w hfix)
  have hlt_i : w.val i < i.val := lt_of_le_of_ne (w.le_index i) hne
  by_contra hbad
  have hbr : i.val - w.val i ≤ (splitRoot w).val := by omega
  have hle := w.bracket_le (j := splitRoot w) (i := i) (Nat.le_of_lt hgt) hbr
  have hroot := val_splitRoot_self w
  omega

/-- Root recovery for `igraft`: `k` is the maximum fixed point of `igraft u v`. -/
@[simp] theorem igraft_max_fixed {k m : ℕ} (u : PalloVec k) (v : PalloVec m)
    {idx : Fin (k + 1 + m)} :
    (igraft u v).val idx = idx.val ↔
      idx.val ≤ k ∧ (∀ hlt : idx.val < k, u.val ⟨idx.val, hlt⟩ = idx.val) := by
  by_cases hlt : idx.val < k
  · rw [val_igraft_of_lt u v hlt]; exact ⟨fun h ↦ ⟨Nat.le_of_lt hlt, fun _ ↦ h⟩, fun h ↦ h.2 hlt⟩
  · by_cases heq : idx.val = k
    · have hidx : idx = ⟨k, by omega⟩ := Fin.ext heq
      rw [hidx, val_igraft_root]
      simp
    · have hlt' := val_igraft_lt_of_gt u v (idx := idx) (by omega)
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Prefix before `splitRoot w` forms a Pallo bracket vector. -/
theorem isPalloVec_splitLeft {n : ℕ} (w : PalloVec (n + 1)) :
    IsPalloVec (fun r : Fin (splitRoot w).val ↦
      w.val ⟨r.val, by have := r.isLt; have := (splitRoot w).isLt; omega⟩) :=
  ⟨fun r ↦ w.le_index ⟨r.val, by have := r.isLt; have := (splitRoot w).isLt; omega⟩,
    fun r₁ r₂ hr hlj ↦ w.bracket_le
      (i := ⟨r₁.val, by have := r₁.isLt; have := (splitRoot w).isLt; omega⟩)
      (j := ⟨r₂.val, by have := r₂.isLt; have := (splitRoot w).isLt; omega⟩) hr hlj⟩

/-- Left factor `u : PalloVec (splitRoot w)` in the maximal-root decomposition of `w`. -/
def splitLeft {n : ℕ} (w : PalloVec (n + 1)) : PalloVec (splitRoot w).val :=
  mk (fun r ↦ w.val ⟨r.val, by have := r.isLt; have := (splitRoot w).isLt; omega⟩)
    (isPalloVec_splitLeft w)

/-- Suffix after `splitRoot w` forms a Pallo bracket vector. -/
theorem isPalloVec_splitRight {n : ℕ} (w : PalloVec (n + 1)) :
    IsPalloVec (fun s : Fin (n - (splitRoot w).val) ↦
      w.val ⟨(splitRoot w).val + 1 + s.val, by
        have := s.isLt; have := (splitRoot w).isLt; omega⟩) := by
  refine ⟨fun s ↦ ?_, fun s₁ s₂ hs hlj ↦ ?_⟩
  · dsimp only
    have h := val_add_splitRoot_succ_le_of_gt w
      (i := ⟨(splitRoot w).val + 1 + s.val, by have := s.isLt; have := (splitRoot w).isLt; omega⟩)
      (by dsimp only; omega)
    dsimp only at h; omega
  · dsimp only at hlj ⊢
    let i : Fin (n + 1) := ⟨(splitRoot w).val + 1 + s₁.val,
      by have := s₁.isLt; have := (splitRoot w).isLt; omega⟩
    let j : Fin (n + 1) := ⟨(splitRoot w).val + 1 + s₂.val,
      by have := s₂.isLt; have := (splitRoot w).isLt; omega⟩
    have : s₂.val ≤ s₁.val := hs
    have hji : j ≤ i := by
      change (splitRoot w).val + 1 + s₂.val ≤ (splitRoot w).val + 1 + s₁.val; omega
    have hi_le := val_add_splitRoot_succ_le_of_gt w (i := i) (by dsimp only [i]; omega)
    have hj_le := val_add_splitRoot_succ_le_of_gt w (i := j) (by dsimp only [j]; omega)
    dsimp only [i, j] at hi_le hj_le
    have hbr := w.bracket_le hji (by dsimp only [i, j]; omega)
    dsimp only [i, j] at hbr; omega

/-- Right factor `v : PalloVec (n - splitRoot w)` in the maximal-root decomposition of `w`. -/
def splitRight {n : ℕ} (w : PalloVec (n + 1)) : PalloVec (n - (splitRoot w).val) :=
  mk (fun s ↦ w.val ⟨(splitRoot w).val + 1 + s.val, by
      have := s.isLt; have := (splitRoot w).isLt; omega⟩)
    (isPalloVec_splitRight w)

@[simp, grind =] theorem val_splitLeft {n : ℕ} (w : PalloVec (n + 1)) (r : Fin (splitRoot w).val) :
    (splitLeft w).val r = w.val ⟨r.val, by
      have := r.isLt; have := (splitRoot w).isLt; omega⟩ := by rfl

@[simp, grind =] theorem val_splitRight {n : ℕ} (w : PalloVec (n + 1))
    (s : Fin (n - (splitRoot w).val)) : (splitRight w).val s =
      w.val ⟨(splitRoot w).val + 1 + s.val, by
        have := s.isLt; have := (splitRoot w).isLt; omega⟩ := by rfl

/-- Inorder grafting `splitLeft w` and `splitRight w` reconstructs `w`. -/
theorem splitRight_inv {n : ℕ} (w : PalloVec (n + 1)) :
    cast (DyckAreaVec.graft_length_eq n (splitRoot w))
      (igraft (splitLeft w) (splitRight w)) = w :=
  ext fun idx ↦ by
    rw [val_cast_apply]
    let idx' : Fin ((splitRoot w).val + 1 + (n - (splitRoot w).val)) :=
      idx.cast (DyckAreaVec.graft_length_eq n (splitRoot w)).symm
    change (igraft (splitLeft w) (splitRight w)).val idx' = w.val idx
    have hidx'_val : idx'.val = idx.val := rfl
    by_cases hlt : idx.val < (splitRoot w).val
    · rw [val_igraft_of_lt (splitLeft w) (splitRight w) (idx := idx') hlt, val_splitLeft]
      rfl
    · by_cases heq : idx.val = (splitRoot w).val
      · have hidx : idx = splitRoot w := Fin.ext heq; subst hidx
        rw [show idx' = ⟨(splitRoot w).val, by omega⟩ from Fin.ext rfl, val_igraft_root,
          val_splitRoot_self]
      · rw [val_igraft_of_gt (splitLeft w) (splitRight w) (idx := idx') (by omega), val_splitRight]
        exact congrArg w.val (Fin.ext (by
          change (splitRoot w).val + 1 + (idx.val - ((splitRoot w).val + 1)) = idx.val; omega))

private lemma cast_igraft_inj_fst {n : ℕ} {k₁ k₂ : Fin (n + 1)}
    {u₁ : PalloVec k₁.val} {v₁ : PalloVec (n - k₁.val)}
    {u₂ : PalloVec k₂.val} {v₂ : PalloVec (n - k₂.val)}
    (h : cast (DyckAreaVec.graft_length_eq n k₁) (igraft u₁ v₁) =
      cast (DyckAreaVec.graft_length_eq n k₂) (igraft u₂ v₂)) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂ u₁ v₁ u₂ v₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hlt_val : k₁.val < k₂.val := hlt
  have hj := congrArg (fun x ↦ x.val k₂) h
  simp only [val_cast_apply] at hj
  have hj2 : (igraft u₂ v₂).val (k₂.cast (DyckAreaVec.graft_length_eq n k₂).symm) = k₂.val :=
    val_igraft_root u₂ v₂
  have hj1 : (igraft u₁ v₁).val (k₂.cast (DyckAreaVec.graft_length_eq n k₁).symm) < k₂.val :=
    val_igraft_lt_of_gt u₁ v₁ hlt_val
  omega

/-- Injectivity of casted `igraft` on dependent `(k, u, v)` triples. -/
theorem cast_igraft_eq_sigma {n : ℕ} {p q : Σ k : Fin (n + 1),
    PalloVec k.val × PalloVec (n - k.val)}
    (h : cast (DyckAreaVec.graft_length_eq n p.1) (igraft p.2.1 p.2.2) =
      cast (DyckAreaVec.graft_length_eq n q.1) (igraft q.2.1 q.2.2)) : p = q := by
  rcases p with ⟨k₁, u₁, v₁⟩; rcases q with ⟨k₂, u₂, v₂⟩
  have hk : k₁ = k₂ := cast_igraft_inj_fst h; subst hk
  obtain ⟨rfl, rfl⟩ := igraft_inj.mp ((cast (DyckAreaVec.graft_length_eq n k₁)).injective h); rfl

/-- Maximal-root splitting bijection induced by inorder root-grafting. -/
def splitEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), PalloVec k.val × PalloVec (n - k.val)) ≃ PalloVec (n + 1) where
  toFun p := cast (DyckAreaVec.graft_length_eq n p.1) (igraft p.2.1 p.2.2)
  invFun w := ⟨splitRoot w, splitLeft w, splitRight w⟩
  left_inv _ := cast_igraft_eq_sigma (splitRight_inv _)
  right_inv := splitRight_inv

@[simp, grind =] theorem splitEquiv_apply {n : ℕ} (k : Fin (n + 1))
    (u : PalloVec k.val) (v : PalloVec (n - k.val)) :
    splitEquiv n ⟨k, u, v⟩ = cast (DyckAreaVec.graft_length_eq n k) (igraft u v) := by rfl

@[simp, grind =] theorem splitEquiv_symm_apply {n : ℕ} (w : PalloVec (n + 1)) :
    (splitEquiv n).symm w = ⟨splitRoot w, splitLeft w, splitRight w⟩ := by rfl

@[simp] theorem splitRoot_cast_igraft {n : ℕ} (k : Fin (n + 1))
    (u : PalloVec k.val) (v : PalloVec (n - k.val)) :
    splitRoot (cast (DyckAreaVec.graft_length_eq n k) (igraft u v)) = k :=
  congrArg Sigma.fst ((splitEquiv n).symm_apply_apply ⟨k, u, v⟩)

/-- Congruence of `PalloVec.cast` applied to `PalloVec.igraft` along equal summand lengths. -/
theorem cast_igraft_congr {k₁ m₁ k₂ m₂ n : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    (h₁ : k₁ + 1 + m₁ = n) (h₂ : k₂ + 1 + m₂ = n)
    (u : PalloVec k₁) (v : PalloVec m₁) :
    cast h₁ (igraft u v) = cast h₂ (igraft (cast hk u) (cast hm v)) := by
  subst hk; subst hm; cases Subsingleton.elim h₁ h₂; simp

end PalloVec

namespace BinaryTree

/-- Inorder bracket vector $\omega(t) \in \mathrm{Pallo}_{|t|}$ of a rooted binary tree `t`,
defined by structural recursion using `PalloVec.igraft`. -/
def toPalloVec : (t : BinaryTree Unit) → PalloVec t.numNodes
  | .nil => ⊥
  | .node _ l r => PalloVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
      (PalloVec.igraft (toPalloVec l) (toPalloVec r))

@[simp, grind =] theorem toPalloVec_nil : toPalloVec .nil = ⊥ := by rfl

@[simp, grind =] theorem toPalloVec_node (l r : BinaryTree Unit) :
    toPalloVec (l △ r) = PalloVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
      (PalloVec.igraft (toPalloVec l) (toPalloVec r)) := by rfl

/-- Explicit bijection between `n`-node rooted binary trees and `PalloVec n`. -/
def treesEquivPalloVec : (n : ℕ) → BinaryTree.treesOfNumNodesEq n ≃ PalloVec n
  | 0 => ⟨fun t ↦ PalloVec.cast (BinaryTree.mem_treesOfNumNodesEq.mp t.property) (toPalloVec t.val),
      fun _ ↦ ⟨.nil, by simp⟩,
      fun ⟨t, ht⟩ ↦ by
        rcases t with _ | ⟨_, _, _⟩
        · rfl
        · simp at ht,
      fun _ ↦ Subsingleton.elim _ _⟩
  | n + 1 => (treesSuccEquiv n).symm.trans <|
      (Equiv.sigmaCongrRight fun (k : Fin (n + 1)) ↦
        have : k.val < n + 1 := k.isLt; have : n - k.val < n + 1 := by omega
        Equiv.prodCongr (treesEquivPalloVec k.val)
          (treesEquivPalloVec (n - k.val))).trans (PalloVec.splitEquiv n)
termination_by n => n

@[simp, grind =] theorem treesEquivPalloVec_apply {n : ℕ} (t : BinaryTree.treesOfNumNodesEq n) :
    treesEquivPalloVec n t =
      PalloVec.cast (BinaryTree.mem_treesOfNumNodesEq.mp t.property) (toPalloVec t.val) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n; · rw [treesEquivPalloVec]; rfl
    rcases t with ⟨_ | ⟨⟨⟩, l, r⟩, ht⟩; · simp at ht
    have ht' : (l △ r).numNodes = n + 1 := BinaryTree.mem_treesOfNumNodesEq.mp ht
    have hl_lt : l.numNodes < n + 1 := by simp [BinaryTree.numNodes] at ht'; omega
    have hr_lt : n - l.numNodes < n + 1 := by omega
    have hr_eq : r.numNodes = n - l.numNodes := by simp [BinaryTree.numNodes] at ht'; omega
    rw [treesEquivPalloVec]
    simp only [Equiv.trans_apply, treesSuccEquiv_symm_node,
      Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply, Prod.map_apply]
    change PalloVec.splitEquiv n ⟨⟨l.numNodes, hl_lt⟩,
      treesEquivPalloVec l.numNodes ⟨l, _⟩,
      treesEquivPalloVec (n - l.numNodes) ⟨r, _⟩⟩ = _
    rw [PalloVec.splitEquiv_apply, ih l.numNodes hl_lt, ih (n - l.numNodes) hr_lt,
      toPalloVec_node, PalloVec.cast_trans]
    exact (PalloVec.cast_igraft_congr (rfl : l.numNodes = l.numNodes) hr_eq _ _
      (toPalloVec l) (toPalloVec r)).symm

/-- Two rooted binary trees of the same size with equal Pallo bracket vectors are equal. -/
theorem toPalloVec_injective_of_numNodes_eq {t₁ t₂ : BinaryTree Unit}
    (hn : t₁.numNodes = t₂.numNodes)
    (h : PalloVec.cast hn (toPalloVec t₁) = toPalloVec t₂) : t₁ = t₂ := by
  let x₁ : BinaryTree.treesOfNumNodesEq t₂.numNodes :=
    ⟨t₁, BinaryTree.mem_treesOfNumNodesEq.mpr hn⟩
  let x₂ : BinaryTree.treesOfNumNodesEq t₂.numNodes :=
    ⟨t₂, BinaryTree.mem_treesOfNumNodesEq.mpr rfl⟩
  have hx : treesEquivPalloVec t₂.numNodes x₁ = treesEquivPalloVec t₂.numNodes x₂ := by
    simp [x₁, x₂, h]
  exact congrArg Subtype.val ((treesEquivPalloVec t₂.numNodes).injective hx)

end BinaryTree

namespace PalloVec

/-- Finite upper-bound finset `{z ∈ PalloVec n | u ≤ z ∧ v ≤ z}` used to form the Tamari join.
Enumerate candidates via the existing bijection with binary trees of size `n`. -/
def upperBoundsFinset {n : ℕ} (u v : PalloVec n) : Finset (PalloVec n) :=
  letI : Fintype (PalloVec n) := Fintype.ofEquiv _ (BinaryTree.treesEquivPalloVec n)
  {z : PalloVec n | u ≤ z ∧ v ≤ z}

private lemma mem_upperBoundsFinset {n : ℕ} {u v z : PalloVec n} :
    z ∈ upperBoundsFinset u v ↔ u ≤ z ∧ v ≤ z := by
  simp [upperBoundsFinset]

/-- The top element `⊤` belongs to `upperBoundsFinset u v`, witnessing nonemptiness. -/
theorem top_mem_upperBoundsFinset {n : ℕ} (u v : PalloVec n) : ⊤ ∈ upperBoundsFinset u v :=
  mem_upperBoundsFinset.mpr ⟨le_top, le_top⟩

/-- Finite bounded Tamari lattice structure on `PalloVec n`, with coordinatewise meet and join
given by the finite meet of common upper bounds in `PalloVec n`. -/
instance instLattice (n : ℕ) : Lattice (PalloVec n) where
  __ := instSemilatticeInf n
  sup u v := (upperBoundsFinset u v).inf' ⟨⊤, top_mem_upperBoundsFinset u v⟩ id
  le_sup_left _ _ := by exact Finset.le_inf' _ _ fun _ hz ↦ (mem_upperBoundsFinset.mp hz).1
  le_sup_right _ _ := by exact Finset.le_inf' _ _ fun _ hz ↦ (mem_upperBoundsFinset.mp hz).2
  sup_le _ _ _ huw hvw := by exact Finset.inf'_le id (mem_upperBoundsFinset.mpr ⟨huw, hvw⟩)

/-- Characterization of the join `u ⊔ v` in `PalloVec n` as the meet of all upper bounds. -/
theorem sup_eq_inf'_upperBounds {n : ℕ} (u v : PalloVec n) :
    u ⊔ v = (upperBoundsFinset u v).inf' ⟨⊤, top_mem_upperBoundsFinset u v⟩ id := by rfl

end PalloVec

namespace DyckWord

/-- Explicit bijection between Dyck words of semilength `n` and `PalloVec n`. -/
def equivPalloVec (n : ℕ) : {p : DyckWord // p.semilength = n} ≃ PalloVec n :=
  (DyckWord.equivTreesOfNumNodesEq n).trans (BinaryTree.treesEquivPalloVec n)

@[simp, grind =] theorem equivPalloVec_apply {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    equivPalloVec n p =
      BinaryTree.treesEquivPalloVec n (DyckWord.equivTreesOfNumNodesEq n p) := by rfl

@[simp, grind =] theorem equivPalloVec_symm_apply {n : ℕ} (w : PalloVec n) :
    (equivPalloVec n).symm w =
      (DyckWord.equivTreesOfNumNodesEq n).symm ((BinaryTree.treesEquivPalloVec n).symm w) := by
  rfl

end DyckWord

/-- The number of Pallo bracket vectors of length `n` equals the `n`-th Catalan number. -/
theorem PalloVec.card_eq_catalan (n : ℕ) : Fintype.card (PalloVec n) = catalan n := by
  rw [← Fintype.card_congr (BinaryTree.treesEquivPalloVec n), Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

end PaperLib
