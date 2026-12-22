module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Reduced-Word Graphs and Contracted Braid-Move Minors

This module defines left-alternating braid words, elementary braid moves of fixed length,
the reduced-expression graph $\mathcal{G}(w)$, and its contracted braid-move minors
$\mathcal{G}_E(w)$ for an arbitrary Coxeter system `cs : CoxeterSystem M W` (with no finiteness
assumptions on `B` or `W`), proves connectivity of $\mathcal{G}(w)$ and $\mathcal{G}_E(w)$ from
Matsumoto's theorem, and establishes canonical minor isomorphisms for simply laced Coxeter systems.

## Main declarations

* `CoxeterMatrix.IsSimplyLaced`, `CoxeterMatrix.isSimplyLaced_iff`,
  `CoxeterMatrix.isSimplyLaced_A`.
* `CoxeterSystem.leftAlternatingWord`, `CoxeterSystem.leftBraidWord`,
  `CoxeterSystem.leftAlternatingWord_eq_alternatingWord`,
  `CoxeterSystem.leftBraidWord_eq_braidWord`, `CoxeterSystem.isReduced_leftBraidWord`,
  `CoxeterSystem.wordProd_leftBraidWord_eq`, `CoxeterSystem.isBraidMove_iff_leftBraidWord`.
* `CoxeterSystem.ReducedWord`, `CoxeterSystem.IsBraidMoveAt`, `CoxeterSystem.IsBraidMoveOfLen`,
  `CoxeterSystem.IsBraidMove.eq_or_exists_isBraidMoveOfLen`.
* `CoxeterSystem.reducedWordGraph`, `CoxeterSystem.connected_reducedWordGraph`,
  `CoxeterSystem.pairMinorSetoid`, `CoxeterSystem.reducedWordPairMinorGraph`,
  `CoxeterSystem.connected_reducedWordPairMinorGraph`,
  `CoxeterSystem.minorSetoid`, `CoxeterSystem.reducedWordMinorGraph`,
  `CoxeterSystem.connected_reducedWordMinorGraph`,
  `CoxeterSystem.reducedWordMinorGraphIsoPairMinorGraph`, `CoxeterSystem.commGraph`,
  `CoxeterSystem.braidGraph`, `CoxeterSystem.oddBraidGraph`, `CoxeterSystem.evenBraidGraph`,
  `CoxeterSystem.twoBraidGraph`, `CoxeterSystem.reducedWordMinorGraphIsoOfIff`,
  `CoxeterSystem.reducedWordMinorGraphUnivIso`,
  `CoxeterSystem.commGraphIsoOddBraidGraphOfIsSimplyLaced`,
  `CoxeterSystem.braidGraphIsoEvenBraidGraphOfIsSimplyLaced`,
  `CoxeterSystem.evenBraidGraphIsoTwoBraidGraphOfIsSimplyLaced`.
-/

public section

namespace CoxeterMatrix

variable {B : Type*}

/-- A Coxeter matrix `M` is *simply laced* if every off-diagonal entry is `2` or `3`
(equivalently, every entry lies in `{1, 2, 3}`). -/
def IsSimplyLaced (M : CoxeterMatrix B) : Prop :=
  ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3

theorem isSimplyLaced_iff (M : CoxeterMatrix B) :
    M.IsSimplyLaced ↔ ∀ i j : B, 1 ≤ M i j ∧ M i j ≤ 3 := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij; simp
    · rcases h i j hij with h2 | h3 <;> omega
  · intro h i j hij
    have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
    have ⟨hlo, hhi⟩ := h i j
    omega

/-- Every type-$A_n$ Coxeter matrix is simply laced. -/
theorem isSimplyLaced_A (n : ℕ) : (CoxeterMatrix.A n).IsSimplyLaced := by
  intro i j hij
  simp only [CoxeterMatrix.A, Matrix.of_apply, hij, ↓reduceIte]
  split_ifs <;> simp

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### Left-alternating braid words and elementary braid moves -/

/-- The alternating word of length `k` starting with `i` and alternating `i, j, i, j, …`. -/
def leftAlternatingWord (i j : B) : ℕ → List B
  | 0 => []
  | k + 1 => i :: leftAlternatingWord j i k

@[simp]
theorem leftAlternatingWord_zero (i j : B) : leftAlternatingWord i j 0 = [] := by rfl

@[simp]
theorem leftAlternatingWord_succ (i j : B) (k : ℕ) :
    leftAlternatingWord i j (k + 1) = i :: leftAlternatingWord j i k := by rfl

@[simp]
theorem length_leftAlternatingWord (i j : B) (k : ℕ) :
    (leftAlternatingWord i j k).length = k := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Right-recursive characterization of `leftAlternatingWord`. -/
theorem leftAlternatingWord_succ_right (i j : B) (k : ℕ) :
    leftAlternatingWord i j (k + 1) =
      leftAlternatingWord i j k ++ [if Even k then i else j] := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [leftAlternatingWord_succ, ih j i, leftAlternatingWord_succ, List.cons_append]
    congr 2
    by_cases hk : Even k
    · simp [hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk]
    · simp [hk, show Even (k + 1) by simpa [Nat.even_add_one] using hk]

/-- Bridge between `leftAlternatingWord` (starting with `i`) and Mathlib's `alternatingWord`
(ending with `j`). -/
theorem leftAlternatingWord_eq_alternatingWord (i j : B) (k : ℕ) :
    leftAlternatingWord i j k =
      if Even k then alternatingWord i j k else alternatingWord j i k := by
  induction k generalizing i j with
  | zero => simp [alternatingWord]
  | succ k ih =>
    rw [leftAlternatingWord_succ, ih j i]
    by_cases hk : Even k
    · simp [hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk, alternatingWord_succ']
    · simp [hk, show Even (k + 1) by simpa [Nat.even_add_one] using hk, alternatingWord_succ']

/-- The left-starting braid word for `(i, j)` in `M`: the alternating word `i, j, i, …` of length
`M i j`. -/
def leftBraidWord (M : CoxeterMatrix B) (i j : B) : List B :=
  leftAlternatingWord i j (M i j)

theorem leftBraidWord_def (M : CoxeterMatrix B) (i j : B) :
    leftBraidWord M i j = leftAlternatingWord i j (M i j) := by rfl

@[simp]
theorem length_leftBraidWord (M : CoxeterMatrix B) (i j : B) :
    (leftBraidWord M i j).length = M i j :=
  length_leftAlternatingWord i j (M i j)

/-- Bridge between `leftBraidWord` and Mathlib's `braidWord`. -/
theorem leftBraidWord_eq_braidWord (M : CoxeterMatrix B) (i j : B) :
    leftBraidWord M i j =
      if Even (M i j) then braidWord M i j else braidWord M j i := by
  rw [leftBraidWord, leftAlternatingWord_eq_alternatingWord]
  split_ifs <;> simp [braidWord, M.symmetric j i]

/-- The two left-starting braid words for `(i, j)` spell the same group element. -/
theorem wordProd_leftBraidWord_eq (cs : CoxeterSystem M W) (i j : B) :
    cs.wordProd (leftBraidWord M i j) = cs.wordProd (leftBraidWord M j i) := by
  rw [leftBraidWord_eq_braidWord, leftBraidWord_eq_braidWord, M.symmetric j i]
  split_ifs
  · exact cs.wordProd_braidWord_eq i j
  · exact cs.wordProd_braidWord_eq j i

/-- Every left-starting braid word is reduced. -/
theorem isReduced_leftBraidWord (cs : CoxeterSystem M W) (i j : B) :
    cs.IsReduced (leftBraidWord M i j) := by
  rw [leftBraidWord_eq_braidWord]
  split_ifs
  · exact cs.isReduced_braidWord i j
  · exact cs.isReduced_braidWord j i

/-- Characterization of `IsBraidMove` in terms of `leftBraidWord`. -/
theorem isBraidMove_iff_leftBraidWord {u v : List B} :
    IsBraidMove M u v ↔
      ∃ pre suf : List B, ∃ i j : B,
        u = pre ++ leftBraidWord M i j ++ suf ∧
        v = pre ++ leftBraidWord M j i ++ suf := by
  constructor
  · rintro ⟨pre, suf, i, j⟩
    by_cases hpar : Even (M i j)
    · refine ⟨pre, suf, i, j, ?_, ?_⟩ <;>
        simp [leftBraidWord_eq_braidWord, hpar, M.symmetric j i]
    · refine ⟨pre, suf, j, i, ?_, ?_⟩ <;>
        simp [leftBraidWord_eq_braidWord, hpar, M.symmetric j i]
  · rintro ⟨pre, suf, i, j, rfl, rfl⟩
    by_cases hpar : Even (M i j)
    · simpa [leftBraidWord_eq_braidWord, hpar, M.symmetric j i] using
        IsBraidMove.mk (M := M) pre suf i j
    · simpa [leftBraidWord_eq_braidWord, hpar, M.symmetric j i] using
        IsBraidMove.mk (M := M) pre suf j i

/-- The subtype of reduced words spelling a group element `w : W`. -/
abbrev ReducedWord (cs : CoxeterSystem M W) (w : W) : Type _ :=
  {u : List B // cs.IsReduced u ∧ cs.wordProd u = w}

/-- Two words differ by a genuine braid move of length `m` (necessarily `m ≥ 2`) if they agree
outside a contiguous `leftBraidWord M i j` / `leftBraidWord M j i` factor with `i ≠ j` and
`M i j = m > 0`. -/
def IsBraidMoveOfLen (M : CoxeterMatrix B) (m : ℕ) (u v : List B) : Prop :=
  ∃ pre suf : List B, ∃ i j : B,
    i ≠ j ∧ M i j = m ∧ m ≠ 0 ∧
    u = pre ++ leftBraidWord M i j ++ suf ∧
    v = pre ++ leftBraidWord M j i ++ suf

theorem isBraidMoveOfLen_iff {m : ℕ} {u v : List B} :
    IsBraidMoveOfLen M m u v ↔
      ∃ pre suf : List B, ∃ i j : B,
        i ≠ j ∧ M i j = m ∧ m ≠ 0 ∧
        u = pre ++ leftBraidWord M i j ++ suf ∧
        v = pre ++ leftBraidWord M j i ++ suf :=
  Iff.rfl

namespace IsBraidMoveOfLen

theorem two_le {m : ℕ} {u v : List B} (h : IsBraidMoveOfLen M m u v) : 2 ≤ m := by
  obtain ⟨_, _, i, j, hij, hM, hm0, _, _⟩ := h
  have hne1 : m ≠ 1 := fun h1 ↦ M.off_diagonal i j hij (hM.trans h1)
  omega

theorem symm {m : ℕ} {u v : List B} (h : IsBraidMoveOfLen M m u v) :
    IsBraidMoveOfLen M m v u := by
  obtain ⟨pre, suf, i, j, hij, hM, hm0, rfl, rfl⟩ := h
  exact ⟨pre, suf, j, i, hij.symm, (M.symmetric j i).trans hM, hm0, rfl, rfl⟩

theorem ne {m : ℕ} {u v : List B} (h : IsBraidMoveOfLen M m u v) : u ≠ v := by
  have hm2 := h.two_le
  obtain ⟨pre, suf, i, j, hij, hM, _, rfl, rfl⟩ := h
  intro heq
  have hmid := List.append_cancel_left (List.append_cancel_right heq)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hM' : M j i = k + 1 := (M.symmetric j i).trans (hM.trans hk)
  rw [leftBraidWord, leftBraidWord, hM, hk, hM', leftAlternatingWord_succ,
    leftAlternatingWord_succ] at hmid
  exact hij (List.cons.inj hmid).1

theorem isBraidMove {m : ℕ} {u v : List B} (h : IsBraidMoveOfLen M m u v) :
    IsBraidMove M u v := by
  obtain ⟨pre, suf, i, j, _, _, _, rfl, rfl⟩ := h
  exact isBraidMove_iff_leftBraidWord.mpr ⟨pre, suf, i, j, rfl, rfl⟩

theorem append_left (pre₀ : List B) {m : ℕ} {u v : List B} (h : IsBraidMoveOfLen M m u v) :
    IsBraidMoveOfLen M m (pre₀ ++ u) (pre₀ ++ v) := by
  obtain ⟨pre, suf, i, j, hij, hM, hm0, rfl, rfl⟩ := h
  exact ⟨pre₀ ++ pre, suf, i, j, hij, hM, hm0, by simp [List.append_assoc],
    by simp [List.append_assoc]⟩

theorem append_right {m : ℕ} {u v : List B} (h : IsBraidMoveOfLen M m u v) (suf₀ : List B) :
    IsBraidMoveOfLen M m (u ++ suf₀) (v ++ suf₀) := by
  obtain ⟨pre, suf, i, j, hij, hM, hm0, rfl, rfl⟩ := h
  exact ⟨pre, suf ++ suf₀, i, j, hij, hM, hm0, by simp [List.append_assoc],
    by simp [List.append_assoc]⟩

end IsBraidMoveOfLen

/-- Every `IsBraidMove` is either trivial (`u = v`) or a genuine `IsBraidMoveOfLen`. -/
theorem IsBraidMove.eq_or_exists_isBraidMoveOfLen {u v : List B} (h : IsBraidMove M u v) :
    u = v ∨ ∃ m, IsBraidMoveOfLen M m u v := by
  obtain ⟨pre, suf, i, j, rfl, rfl⟩ := isBraidMove_iff_leftBraidWord.mp h
  by_cases hij : i = j
  · subst hij; exact Or.inl rfl
  · by_cases h0 : M i j = 0
    · left; have h0' : M j i = 0 := (M.symmetric j i).trans h0; simp [leftBraidWord, h0, h0']
    · exact Or.inr ⟨M i j, pre, suf, i, j, hij, rfl, h0, rfl, rfl⟩

/-- Two words `u, v : List B` differ by a single genuine braid move on the generator pair `(i, j)`
(`i ≠ j`, `M i j ≠ 0`) when `u = pre ++ leftBraidWord M i j ++ suf` and
`v = pre ++ leftBraidWord M j i ++ suf`. -/
def IsBraidMoveAt (M : CoxeterMatrix B) (i j : B) (u v : List B) : Prop :=
  ∃ pre suf : List B, i ≠ j ∧ M i j ≠ 0 ∧
    u = pre ++ leftBraidWord M i j ++ suf ∧ v = pre ++ leftBraidWord M j i ++ suf

theorem isBraidMoveAt_iff (M : CoxeterMatrix B) (i j : B) (u v : List B) :
    IsBraidMoveAt M i j u v ↔
      ∃ pre suf : List B, i ≠ j ∧ M i j ≠ 0 ∧
        u = pre ++ leftBraidWord M i j ++ suf ∧ v = pre ++ leftBraidWord M j i ++ suf :=
  Iff.rfl

namespace IsBraidMoveAt

theorem symm {i j : B} {u v : List B} (h : IsBraidMoveAt M i j u v) :
    IsBraidMoveAt M j i v u := by
  obtain ⟨pre, suf, hij, h0, rfl, rfl⟩ := h
  exact ⟨pre, suf, hij.symm, by rwa [M.symmetric], rfl, rfl⟩

theorem isBraidMoveOfLen {i j : B} {u v : List B} (h : IsBraidMoveAt M i j u v) :
    IsBraidMoveOfLen M (M i j) u v := by
  obtain ⟨pre, suf, hij, h0, rfl, rfl⟩ := h
  exact ⟨pre, suf, i, j, hij, rfl, h0, rfl, rfl⟩

theorem ne {i j : B} {u v : List B} (h : IsBraidMoveAt M i j u v) : u ≠ v :=
  h.isBraidMoveOfLen.ne

end IsBraidMoveAt

theorem isBraidMoveOfLen_iff_exists_isBraidMoveAt (M : CoxeterMatrix B) (m : ℕ) (u v : List B) :
    IsBraidMoveOfLen M m u v ↔ ∃ i j : B, M i j = m ∧ IsBraidMoveAt M i j u v := by
  constructor
  · rintro ⟨pre, suf, i, j, hij, hM, hm0, rfl, rfl⟩
    exact ⟨i, j, hM, pre, suf, hij, hM ▸ hm0, rfl, rfl⟩
  · rintro ⟨i, j, rfl, h⟩
    exact h.isBraidMoveOfLen

/-! ### Reduced-expression graphs and contracted braid-move minors -/

/-- The reduced-expression graph $\mathcal{G}(w)$ of an element `w : W`: vertices are reduced words
for `w`, and edges connect pairs differing by a single genuine braid move. -/
def reducedWordGraph (cs : CoxeterSystem M W) (w : W) : SimpleGraph (cs.ReducedWord w) where
  Adj u v := ∃ m, IsBraidMoveOfLen M m u.val v.val
  symm := ⟨fun _ _ ⟨m, h⟩ ↦ ⟨m, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h.ne rfl⟩

@[simp]
theorem reducedWordGraph_adj_iff (cs : CoxeterSystem M W) {w : W} (u v : cs.ReducedWord w) :
    (cs.reducedWordGraph w).Adj u v ↔ ∃ m, IsBraidMoveOfLen M m u.val v.val :=
  Iff.rfl

/-- Matsumoto's theorem in graph form: the reduced-expression graph $\mathcal{G}(w)$ is connected
for every `w : W`. -/
theorem connected_reducedWordGraph (cs : CoxeterSystem M W) (w : W) :
    (cs.reducedWordGraph w).Connected := by
  have : Nonempty (cs.ReducedWord w) := by
    obtain ⟨u, hu, hw⟩ := cs.exists_isReduced w; exact ⟨⟨u, hu, hw.symm⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have heqv := TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs u.property.1 v.property.1
    (u.property.2.trans v.property.2.symm)
  have H : ∀ {x y : List B}, BraidEquivalent M x y →
      BraidEquivalent M x y ∧
      ∀ (hx : cs.IsReduced x ∧ cs.wordProd x = w) (hy : cs.IsReduced y ∧ cs.wordProd y = w),
        (cs.reducedWordGraph w).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    exact BraidEquivalent.induction_on (P := fun x y ↦ BraidEquivalent M x y ∧
      ∀ (hx : cs.IsReduced x ∧ cs.wordProd x = w) (hy : cs.IsReduced y ∧ cs.wordProd y = w),
        (cs.reducedWordGraph w).Reachable ⟨x, hx⟩ ⟨y, hy⟩) h
      (fun hab ↦ ⟨.of_isBraidMove hab, fun _ _ ↦ by
        rcases hab.eq_or_exists_isBraidMoveOfLen with rfl | ⟨m, hm⟩
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨m, hm⟩⟩)
      (fun a ↦ ⟨.refl a, fun _ _ ↦ SimpleGraph.Reachable.refl _⟩)
      (fun ih ↦ ⟨ih.1.symm, fun ha hb ↦ (ih.2 hb ha).symm⟩)
      (fun iha ihb ↦ ⟨iha.1.trans ihb.1, fun ha hc ↦ by
        have hb : cs.IsReduced _ ∧ cs.wordProd _ = w :=
          ⟨(iha.1.isReduced_iff cs).mp ha.1, (iha.1.wordProd_eq cs).symm.trans ha.2⟩
        exact (iha.2 ha hb).trans (ihb.2 hb hc)⟩)
  exact (H heqv).2 u.property v.property

/-- Equivalence relation on reduced words of `w` generated by contracting all braid moves whose
length does not lie in `E`. -/
def minorSetoid (cs : CoxeterSystem M W) (E : Set ℕ) (w : W) : Setoid (cs.ReducedWord w) where
  r u v := Relation.EqvGen
    (fun x y : cs.ReducedWord w ↦ ∃ m, m ∉ E ∧ IsBraidMoveOfLen M m x.val y.val) u v
  iseqv := Relation.EqvGen.equivalence _

theorem minorSetoid_iff (cs : CoxeterSystem M W) (E : Set ℕ) {w : W} (u v : cs.ReducedWord w) :
    (cs.minorSetoid E w).r u v ↔
      Relation.EqvGen
        (fun x y : cs.ReducedWord w ↦ ∃ m, m ∉ E ∧ IsBraidMoveOfLen M m x.val y.val) u v :=
  Iff.rfl

/-- The contracted braid-move minor $\mathcal{G}_E(w)$ obtained from $\mathcal{G}(w)$ by
contracting all edges of length `m ∉ E` and merging parallel edges into simple edges. -/
def reducedWordMinorGraph (cs : CoxeterSystem M W) (E : Set ℕ) (w : W) :
    SimpleGraph (Quotient (cs.minorSetoid E w)) where
  Adj a b := a ≠ b ∧ ∃ u v : cs.ReducedWord w,
    Quotient.mk (cs.minorSetoid E w) u = a ∧ Quotient.mk (cs.minorSetoid E w) v = b ∧
    ∃ m ∈ E, IsBraidMoveOfLen M m u.val v.val
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, m, hm, huv⟩ ↦ ⟨hne.symm, v, u, hv, hu, m, hm, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem reducedWordMinorGraph_adj_iff (cs : CoxeterSystem M W) (E : Set ℕ) {w : W}
    (a b : Quotient (cs.minorSetoid E w)) :
    (cs.reducedWordMinorGraph E w).Adj a b ↔
      a ≠ b ∧ ∃ u v : cs.ReducedWord w,
        Quotient.mk (cs.minorSetoid E w) u = a ∧ Quotient.mk (cs.minorSetoid E w) v = b ∧
        ∃ m ∈ E, IsBraidMoveOfLen M m u.val v.val :=
  Iff.rfl

/-- Every contracted braid-move minor $\mathcal{G}_E(w)$ is connected. -/
theorem connected_reducedWordMinorGraph (cs : CoxeterSystem M W) (E : Set ℕ) (w : W) :
    (cs.reducedWordMinorGraph E w).Connected := by
  have hconn := cs.connected_reducedWordGraph w
  have : Nonempty (cs.ReducedWord w) := hconn.nonempty
  have : Nonempty (Quotient (cs.minorSetoid E w)) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn with | _ u =>
  induction b using Quotient.inductionOn with | _ v =>
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨m, hm⟩ := hxy
    by_cases hmE : m ∈ E
    · by_cases heq : Quotient.mk (cs.minorSetoid E w) x = Quotient.mk (cs.minorSetoid E w) y
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, x, y, rfl, rfl, m, hmE, hm⟩
    · rw [Quotient.sound (Relation.EqvGen.rel x y ⟨m, hmE, hm⟩)]

/-- Equivalence relation on reduced words of `w` generated by contracting all braid moves on
generator pairs `(i, j)` not belonging to the (symmetrized) braid-move set `P`. -/
def pairMinorSetoid (cs : CoxeterSystem M W) (P : B → B → Prop) (w : W) :
    Setoid (cs.ReducedWord w) where
  r u v := Relation.EqvGen
    (fun x y : cs.ReducedWord w ↦
      ∃ i j : B, ¬ (P i j ∨ P j i) ∧ IsBraidMoveAt M i j x.val y.val) u v
  iseqv := Relation.EqvGen.equivalence _

theorem pairMinorSetoid_iff (cs : CoxeterSystem M W) (P : B → B → Prop) {w : W}
    (u v : cs.ReducedWord w) :
    (cs.pairMinorSetoid P w).r u v ↔
      Relation.EqvGen
        (fun x y : cs.ReducedWord w ↦
          ∃ i j : B, ¬ (P i j ∨ P j i) ∧ IsBraidMoveAt M i j x.val y.val) u v :=
  Iff.rfl

/-- The contracted braid-move minor $\mathcal{G}_P(w)$ obtained from $\mathcal{G}(w)$ by
contracting all braid moves outside the (symmetrized) set `P` of generator pairs. -/
def reducedWordPairMinorGraph (cs : CoxeterSystem M W) (P : B → B → Prop) (w : W) :
    SimpleGraph (Quotient (cs.pairMinorSetoid P w)) where
  Adj a b := a ≠ b ∧ ∃ u v : cs.ReducedWord w,
    Quotient.mk (cs.pairMinorSetoid P w) u = a ∧ Quotient.mk (cs.pairMinorSetoid P w) v = b ∧
    ∃ i j : B, (P i j ∨ P j i) ∧ IsBraidMoveAt M i j u.val v.val
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, i, j, hP, huv⟩ ↦
    ⟨hne.symm, v, u, hv, hu, j, i, hP.symm, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem reducedWordPairMinorGraph_adj_iff (cs : CoxeterSystem M W) (P : B → B → Prop) {w : W}
    (a b : Quotient (cs.pairMinorSetoid P w)) :
    (cs.reducedWordPairMinorGraph P w).Adj a b ↔
      a ≠ b ∧ ∃ u v : cs.ReducedWord w,
        Quotient.mk (cs.pairMinorSetoid P w) u = a ∧ Quotient.mk (cs.pairMinorSetoid P w) v = b ∧
        ∃ i j : B, (P i j ∨ P j i) ∧ IsBraidMoveAt M i j u.val v.val :=
  Iff.rfl

/-- Every pair-predicate contracted braid-move minor $\mathcal{G}_P(w)$ is connected. -/
theorem connected_reducedWordPairMinorGraph (cs : CoxeterSystem M W) (P : B → B → Prop) (w : W) :
    (cs.reducedWordPairMinorGraph P w).Connected := by
  have hconn := cs.connected_reducedWordGraph w
  have : Nonempty (cs.ReducedWord w) := hconn.nonempty
  have : Nonempty (Quotient (cs.pairMinorSetoid P w)) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn with | _ u =>
  induction b using Quotient.inductionOn with | _ v =>
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨m, hm⟩ := hxy
    obtain ⟨i, j, rfl, hij⟩ := (isBraidMoveOfLen_iff_exists_isBraidMoveAt M m x.val y.val).mp hm
    by_cases hP : P i j ∨ P j i
    · by_cases heq :
          Quotient.mk (cs.pairMinorSetoid P w) x = Quotient.mk (cs.pairMinorSetoid P w) y
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, x, y, rfl, rfl, i, j, hP, hij⟩
    · rw [Quotient.sound (Relation.EqvGen.rel x y ⟨i, j, hP, hij⟩)]

/-- The length-indexed minor graph `reducedWordMinorGraph E w` is canonically isomorphic to
`reducedWordPairMinorGraph (fun i j ↦ M i j ∈ E) w`. -/
def reducedWordMinorGraphIsoPairMinorGraph (cs : CoxeterSystem M W) (E : Set ℕ) (w : W) :
    cs.reducedWordMinorGraph E w ≃g cs.reducedWordPairMinorGraph (fun i j ↦ M i j ∈ E) w := by
  have hrel : ∀ u v : cs.ReducedWord w,
      (cs.minorSetoid E w).r u v ↔ (cs.pairMinorSetoid (fun i j ↦ M i j ∈ E) w).r u v := by
    intro u v
    constructor <;> intro h
    · induction h with
      | rel x y hxy =>
        obtain ⟨m, hmE, hm⟩ := hxy
        obtain ⟨i, j, rfl, hij⟩ := (isBraidMoveOfLen_iff_exists_isBraidMoveAt M m x.val y.val).mp hm
        exact Relation.EqvGen.rel x y ⟨i, j, by simpa [M.symmetric j i] using hmE, hij⟩
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    · induction h with
      | rel x y hxy =>
        obtain ⟨i, j, hnot, hij⟩ := hxy
        exact Relation.EqvGen.rel x y ⟨M i j, fun hmem ↦ hnot (Or.inl hmem), hij.isBraidMoveOfLen⟩
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  refine
    { toFun := Quotient.lift (fun u ↦ Quotient.mk (cs.pairMinorSetoid _ w) u)
        (fun _ _ h ↦ Quotient.sound ((hrel _ _).mp h))
      invFun := Quotient.lift (fun u ↦ Quotient.mk (cs.minorSetoid E w) u)
        (fun _ _ h ↦ Quotient.sound ((hrel _ _).mpr h))
      left_inv := fun a ↦ Quotient.inductionOn a (fun _ ↦ rfl)
      right_inv := fun a ↦ Quotient.inductionOn a (fun _ ↦ rfl)
      map_rel_iff' := ?_ }
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  have hne_iff :
      (Quotient.mk (cs.pairMinorSetoid (fun i j ↦ M i j ∈ E) w) x ≠
        Quotient.mk (cs.pairMinorSetoid (fun i j ↦ M i j ∈ E) w) y) ↔
      (Quotient.mk (cs.minorSetoid E w) x ≠ Quotient.mk (cs.minorSetoid E w) y) :=
    not_congr ⟨fun h ↦ Quotient.sound ((hrel _ _).mpr (Quotient.exact h)),
      fun h ↦ Quotient.sound ((hrel _ _).mp (Quotient.exact h))⟩
  constructor
  · rintro ⟨hne, u, v, hu, hv, i, j, hP, huv⟩
    have hmE : M i j ∈ E := by simpa [M.symmetric j i] using hP
    exact ⟨hne_iff.mp hne, u, v, Quotient.sound ((hrel _ _).mpr (Quotient.exact hu)),
      Quotient.sound ((hrel _ _).mpr (Quotient.exact hv)), M i j, hmE, huv.isBraidMoveOfLen⟩
  · rintro ⟨hne, u, v, hu, hv, m, hmE, huv⟩
    obtain ⟨i, j, rfl, hij⟩ := (isBraidMoveOfLen_iff_exists_isBraidMoveAt M m u.val v.val).mp huv
    exact ⟨hne_iff.mpr hne, u, v, Quotient.sound ((hrel _ _).mp (Quotient.exact hu)),
      Quotient.sound ((hrel _ _).mp (Quotient.exact hv)), i, j, Or.inl hmE, hij⟩

/-- The commutation-class graph $\mathcal{G}^{\mathrm{comm}}(w)$, contracting length-$2$ moves. -/
abbrev commGraph (cs : CoxeterSystem M W) (w : W) := cs.reducedWordMinorGraph {m | m ≠ 2} w

/-- The $3$-braid-class graph $\mathcal{G}^{\mathrm{braid}}(w)$, contracting length-$3$ moves. -/
abbrev braidGraph (cs : CoxeterSystem M W) (w : W) := cs.reducedWordMinorGraph {m | m ≠ 3} w

/-- The odd-braid minor $\mathcal{G}^{\mathrm{odd}}(w)$, keeping odd-length moves. -/
abbrev oddBraidGraph (cs : CoxeterSystem M W) (w : W) := cs.reducedWordMinorGraph {m | Odd m} w

/-- The even-braid minor $\mathcal{G}^{\mathrm{even}}(w)$, keeping even-length moves. -/
abbrev evenBraidGraph (cs : CoxeterSystem M W) (w : W) := cs.reducedWordMinorGraph {m | Even m} w

/-- The $2$-braid minor $\mathcal{G}^{2}(w)$, keeping only length-$2$ commutation moves. -/
abbrev twoBraidGraph (cs : CoxeterSystem M W) (w : W) := cs.reducedWordMinorGraph {2} w

/-- If two kept-length sets `E₁` and `E₂` agree on every finite off-diagonal entry of `M`, then
the contracted minors $\mathcal{G}_{E_1}(w)$ and $\mathcal{G}_{E_2}(w)$ are canonically
isomorphic. -/
def reducedWordMinorGraphIsoOfIff (cs : CoxeterSystem M W) {E₁ E₂ : Set ℕ} (w : W)
    (hiff : ∀ i j : B, i ≠ j → M i j ≠ 0 → (M i j ∈ E₁ ↔ M i j ∈ E₂)) :
    cs.reducedWordMinorGraph E₁ w ≃g cs.reducedWordMinorGraph E₂ w := by
  have hstep : ∀ {A B' : Set ℕ},
      (∀ i j : B, i ≠ j → M i j ≠ 0 → (M i j ∈ A ↔ M i j ∈ B')) →
      ∀ {x y : cs.ReducedWord w}, (cs.minorSetoid A w).r x y → (cs.minorSetoid B' w).r x y := by
    intro A B' hAB x y h
    induction h with
    | rel a b hab =>
      obtain ⟨m, hmA, pre, suf, i, j, hij, hM, hm0, hu, hv⟩ := hab
      refine Relation.EqvGen.rel a b ⟨m, ?_, pre, suf, i, j, hij, hM, hm0, hu, hv⟩
      subst hM; exact fun h' ↦ hmA ((hAB i j hij hm0).mpr h')
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ iha ihb => exact .trans _ _ _ iha ihb
  let e : Quotient (cs.minorSetoid E₁ w) ≃ Quotient (cs.minorSetoid E₂ w) :=
    { toFun := Quotient.lift (Quotient.mk _) (fun _ _ h ↦ Quotient.sound (hstep hiff h))
      invFun := Quotient.lift (Quotient.mk _)
        (fun _ _ h ↦ Quotient.sound (hstep (fun i j hij h0 ↦ (hiff i j hij h0).symm) h))
      left_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl)
      right_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl) }
  refine ⟨e, fun {a b} ↦ ?_⟩
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  constructor
  · rintro ⟨hne, u, v, hu, hv, m, hm₂, pre, suf, i, j, hij, hM, hm0, h1, h2⟩
    refine ⟨fun heq ↦ hne (congrArg e heq), u, v, e.injective hu, e.injective hv,
      m, by subst hM; exact (hiff i j hij hm0).mpr hm₂, pre, suf, i, j, hij, hM, hm0, h1, h2⟩
  · rintro ⟨hne, u, v, hu, hv, m, hm₁, pre, suf, i, j, hij, hM, hm0, h1, h2⟩
    refine ⟨fun heq ↦ hne (e.injective heq), u, v, congrArg e hu, congrArg e hv,
      m, by subst hM; exact (hiff i j hij hm0).mp hm₁, pre, suf, i, j, hij, hM, hm0, h1, h2⟩

/-- Keeping all braid-move lengths (`E = Set.univ`) recovers $\mathcal{G}(w)$ up to canonical graph
isomorphism. -/
def reducedWordMinorGraphUnivIso (cs : CoxeterSystem M W) (w : W) :
    cs.reducedWordMinorGraph Set.univ w ≃g cs.reducedWordGraph w := by
  have hrel : ∀ x y : cs.ReducedWord w, (cs.minorSetoid Set.univ w).r x y → x = y := by
    intro x y h
    induction h with
    | rel _ _ hab => obtain ⟨_, hnot, _⟩ := hab; exact (hnot trivial).elim
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let e : Quotient (cs.minorSetoid Set.univ w) ≃ cs.ReducedWord w :=
    { toFun := Quotient.lift id hrel
      invFun := Quotient.mk (cs.minorSetoid Set.univ w)
      left_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  refine ⟨e, fun {a b} ↦ ?_⟩
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨fun heq ↦ hm.ne (congrArg Subtype.val (hrel x y (Quotient.exact heq))),
      x, y, rfl, rfl, m, trivial, hm⟩
  · rintro ⟨_, u, v, hu, hv, m, _, hm⟩
    rw [hrel u x (Quotient.exact hu), hrel v y (Quotient.exact hv)] at hm
    exact ⟨m, hm⟩

/-- In a simply laced Coxeter system, $\mathcal{G}^{\mathrm{comm}}(w) \simeq_g
\mathcal{G}^{\mathrm{odd}}(w)$. -/
def commGraphIsoOddBraidGraphOfIsSimplyLaced (cs : CoxeterSystem M W) (hM : M.IsSimplyLaced)
    (w : W) : cs.commGraph w ≃g cs.oddBraidGraph w :=
  cs.reducedWordMinorGraphIsoOfIff w fun i j hij _ ↦ by
    rcases hM i j hij with h | h <;> rw [h] <;> decide

/-- In a simply laced Coxeter system, $\mathcal{G}^{\mathrm{braid}}(w) \simeq_g
\mathcal{G}^{\mathrm{even}}(w)$. -/
def braidGraphIsoEvenBraidGraphOfIsSimplyLaced (cs : CoxeterSystem M W) (hM : M.IsSimplyLaced)
    (w : W) : cs.braidGraph w ≃g cs.evenBraidGraph w :=
  cs.reducedWordMinorGraphIsoOfIff w fun i j hij _ ↦ by
    rcases hM i j hij with h | h <;> rw [h] <;> decide

/-- In a simply laced Coxeter system, $\mathcal{G}^{\mathrm{even}}(w) \simeq_g
\mathcal{G}^{2}(w)$. -/
def evenBraidGraphIsoTwoBraidGraphOfIsSimplyLaced (cs : CoxeterSystem M W) (hM : M.IsSimplyLaced)
    (w : W) : cs.evenBraidGraph w ≃g cs.twoBraidGraph w :=
  cs.reducedWordMinorGraphIsoOfIff w fun i j hij _ ↦ by
    rcases hM i j hij with h | h <;> rw [h] <;> decide

end CoxeterSystem
