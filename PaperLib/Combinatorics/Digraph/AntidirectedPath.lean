module

public import PaperLib.Combinatorics.Digraph.GrunbaumExceptions

import Mathlib.Tactic.Ring

/-!
# Grünbaum's Antidirected Hamiltonian Path Theorem in Tournaments
This module proves Grünbaum's theorem (1971) characterizing finite tournaments that admit a
spanning antidirected path: a finite tournament `D` contains a spanning antidirected path if and
only if `D` is not a Grünbaum exception (`¬ D.IsGrunbaumException`, i.e., `D` is isomorphic to
none of `cycTournamentFinThree`, `regTournamentFive`, and `paleyTournamentSeven`).
The proof argues by strong induction on `|V|` (`containsCopy_altDirs_of_not_isGrunbaumException`),
splitting on `|V| ≤ 4`, normalizing `D.maxInDegree ≤ D.maxOutDegree` via El Sahili–Ghazo Hanna
path-reversal symmetry (`IsTournament.containsCopy_orientedPath_reverse_iff`), and decomposing
around a vertex `v` of minimum indegree into its in-neighborhood tournament `T₁` and
out-neighborhood tournament `T₂`.

## Main declarations
- `Digraph.IsTournament.containsCopy_altDirs_of_not_isGrunbaumException`
- `Digraph.IsTournament.containsCopy_altDirs_iff`
- `Digraph.IsTournament.containsCopy_orientedPath_isAntiDirected_iff`
- `Digraph.IsTournament.containsCopy_isOrientedPath_isAntiDirected_iff`

## References

* Charbel Bou Hanna, *Paths in tournaments a simple proof of Rosenfeld's Conjecture*,
  arXiv:2011.14394 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### Section 1: Alternating-Path Copy Combinators -/

section Combinators
private abbrev altDirAt (b : Bool) (m : ℕ) : Bool := if m % 2 = 0 then b else !b
private lemma altDirAt_of_even (b : Bool) {m : ℕ} (hm : m % 2 = 0) :
    altDirAt b m = b := by simp [altDirAt, hm]
private lemma altDirAt_of_odd (b : Bool) {m : ℕ} (hm : m % 2 ≠ 0) :
    altDirAt b m = !b := by simp [altDirAt, hm]
private lemma altDirAt_add (b : Bool) (d m : ℕ) :
    altDirAt b (d + m) = altDirAt (altDirAt b d) m := by
  dsimp only [altDirAt]
  by_cases hd : d % 2 = 0 <;> by_cases hm : m % 2 = 0
  · simp [hd, hm, show (d + m) % 2 = 0 by omega]
  · simp [hd, hm, show (d + m) % 2 ≠ 0 by omega]
  · simp [hd, hm, show (d + m) % 2 ≠ 0 by omega]
  · simp [hd, hm, show (d + m) % 2 = 0 by omega]
private lemma altDirs_eq_altDirAt (b : Bool) (k : ℕ) (i : Fin k) :
    altDirs b k i = altDirAt b i.val := by simp [altDirs_apply, altDirAt]
private abbrev dirAdj {V : Type*} (D : Digraph V) (b : Bool) (x y : V) : Prop :=
  if b then D.Adj x y else D.Adj y x
private def altCopyOfFun {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (f : Fin (k + 1) → V)
    (hinj : Injective f)
    (hadj : ∀ i : Fin k, dirAdj D (altDirAt b i.val) (f i.castSucc) (f i.succ)) :
    (orientedPath k (altDirs b k)).Copy D where
  toHom := ⟨f, fun {u v} huv ↦ by
    rw [orientedPath_adj] at huv
    rcases huv with ⟨hu, hv1, hd⟩ | ⟨hv, hu1, hd⟩
    · have hstep := hadj ⟨u.val, hu⟩; rw [← altDirs_eq_altDirAt] at hstep
      simp only [dirAdj, hd, ↓reduceIte] at hstep
      simpa [show (⟨u.val, hu⟩ : Fin k).castSucc = u from Fin.ext rfl,
        show (⟨u.val, hu⟩ : Fin k).succ = v from Fin.ext hv1.symm] using hstep
    · have hstep := hadj ⟨v.val, hv⟩; rw [← altDirs_eq_altDirAt] at hstep
      simp only [dirAdj, hd, Bool.false_eq_true, ↓reduceIte] at hstep
      simpa [show (⟨v.val, hv⟩ : Fin k).castSucc = v from Fin.ext rfl,
        show (⟨v.val, hv⟩ : Fin k).succ = u from Fin.ext hu1.symm] using hstep⟩
  injective' := hinj
@[simp] private lemma altCopyOfFun_apply {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : Fin (k + 1) → V) (hinj : Injective f)
    (hadj : ∀ i : Fin k, dirAdj D (altDirAt b i.val) (f i.castSucc) (f i.succ))
    (i : Fin (k + 1)) : altCopyOfFun f hinj hadj i = f i := rfl
private lemma altCopy_step {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) (i : Fin k) :
    dirAdj D (altDirAt b i.val) (f i.castSucc) (f i.succ) := by
  rw [← altDirs_eq_altDirAt]; cases hd : altDirs b k i
  · simp only [dirAdj, Bool.false_eq_true, ↓reduceIte]
    exact f.map_adj ((orientedPath_adj k _ i.succ i.castSucc).mpr (.inr ⟨i.isLt, by simp, hd⟩))
  · simp only [dirAdj, ↓reduceIte]
    exact f.map_adj ((orientedPath_adj k _ i.castSucc i.succ).mpr (.inl ⟨i.isLt, by simp, hd⟩))
private def singletonAlt {V : Type*} (D : Digraph V) (b : Bool) (x : V) :
    (orientedPath 0 (altDirs b 0)).Copy D :=
  altCopyOfFun (fun _ ↦ x) (fun i j _ ↦ Fin.ext (by omega)) (fun i ↦ i.elim0)
@[simp] private lemma singletonAlt_apply {V : Type*} (D : Digraph V) (b : Bool) (x : V)
    (i : Fin 1) : singletonAlt D b x i = x := rfl
@[simp] private lemma range_singletonAlt {V : Type*} (D : Digraph V) (b : Bool) (x : V) :
    Set.range (singletonAlt D b x) = {x} := by
  ext y; simp only [Set.mem_range, singletonAlt_apply, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
private def consAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (x : V)
    (f : (orientedPath k (altDirs (!b) k)).Copy D) (hx : x ∉ Set.range f)
    (hedg : dirAdj D b x (f 0)) : (orientedPath (k + 1) (altDirs b (k + 1))).Copy D :=
  altCopyOfFun (fun i ↦ if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩)
    (fun i j hij ↦ by
      dsimp only at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (hi.trans hj.symm)
      · exact (hx ⟨_, hij.symm⟩).elim
      · exact (hx ⟨_, hij⟩).elim
      · exact Fin.ext (by have := Fin.mk.inj (f.injective hij); omega))
    (fun i ↦ by
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.val = 0
      · simp only [hi, Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte]; exact hedg
      · have h1 : ¬ (i.val + 1 = 0) := by omega
        simp only [hi, h1, ↓reduceDIte]
        let j : Fin k := ⟨i.val - 1, by omega⟩
        have hdir : altDirAt b i.val = altDirAt (!b) j.val := by
          rw [show i.val = 1 + j.val by dsimp [j]; omega, altDirAt_add]; rfl
        rw [hdir, show (⟨i.val - 1, by omega⟩ : Fin (k + 1)) = j.castSucc from rfl,
          show (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = j.succ from
            Fin.ext (by dsimp [j]; omega)]
        exact altCopy_step f j)
@[simp] private lemma consAlt_zero {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (x : V)
    (f : (orientedPath k (altDirs (!b) k)).Copy D) (hx : x ∉ Set.range f)
    (hedg : dirAdj D b x (f 0)) : consAlt x f hx hedg 0 = x := by rfl
@[simp] private lemma consAlt_succ {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (x : V)
    (f : (orientedPath k (altDirs (!b) k)).Copy D) (hx : x ∉ Set.range f)
    (hedg : dirAdj D b x (f 0)) (i : Fin (k + 1)) : consAlt x f hx hedg i.succ = f i := by
  change (if h : i.succ.val = 0 then x else f ⟨i.succ.val - 1, by omega⟩) = f i
  split_ifs with h <;> [simp at h; exact congrArg f (Fin.ext (by simp))]
@[simp] private lemma range_consAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (x : V)
    (f : (orientedPath k (altDirs (!b) k)).Copy D) (hx : x ∉ Set.range f)
    (hedg : dirAdj D b x (f 0)) : Set.range (consAlt x f hx hedg) = insert x (Set.range f) := by
  ext y; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
  · rintro ⟨i, hi⟩; revert hi; refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro hi; exact .inl ((consAlt_zero x f hx hedg).symm.trans hi).symm
    · intro hi; exact .inr ⟨j, (consAlt_succ x f hx hedg j).symm.trans hi⟩
  · rintro (hy | ⟨j, rfl⟩)
    · exact ⟨0, (consAlt_zero x f hx hedg).trans hy.symm⟩
    · exact ⟨j.succ, consAlt_succ x f hx hedg j⟩
private def snocAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) (x : V) (hx : x ∉ Set.range f)
    (hedg : dirAdj D (altDirAt b k) (f (Fin.last k)) x) :
    (orientedPath (k + 1) (altDirs b (k + 1))).Copy D :=
  altCopyOfFun (fun i ↦ if h : i.val < k + 1 then f ⟨i.val, h⟩ else x)
    (fun i j hij ↦ by
      dsimp only at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (f.injective hij))
      · exact (hx ⟨_, hij⟩).elim
      · exact (hx ⟨_, hij.symm⟩).elim
      · exact Fin.ext (by omega))
    (fun i ↦ by
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.val < k
      · simp only [show i.val < k + 1 by omega, show i.val + 1 < k + 1 by omega, ↓reduceDIte]
        exact altCopy_step f ⟨i.val, hi⟩
      · have heq : i.val = k := by omega
        have h1 : i.val < k + 1 := by omega
        simp only [h1, show ¬ (i.val + 1 < k + 1) by omega, ↓reduceDIte]
        rw [show (⟨i.val, h1⟩ : Fin (k + 1)) = Fin.last k from Fin.ext heq, heq]; exact hedg)
@[simp] private lemma snocAlt_zero {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) (x : V) (hx : x ∉ Set.range f)
    (hedg : dirAdj D (altDirAt b k) (f (Fin.last k)) x) : snocAlt f x hx hedg 0 = f 0 := by rfl
@[simp] private lemma snocAlt_castSucc {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) (x : V) (hx : x ∉ Set.range f)
    (hedg : dirAdj D (altDirAt b k) (f (Fin.last k)) x) (i : Fin (k + 1)) :
    snocAlt f x hx hedg i.castSucc = f i := by
  change (if h : i.castSucc.val < k + 1 then f ⟨i.castSucc.val, h⟩ else x) = f i
  split_ifs with h <;> [rfl; exact (h i.isLt).elim]
@[simp] private lemma snocAlt_last {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) (x : V) (hx : x ∉ Set.range f)
    (hedg : dirAdj D (altDirAt b k) (f (Fin.last k)) x) :
    snocAlt f x hx hedg (Fin.last (k + 1)) = x := by
  change (if h : (Fin.last (k + 1)).val < k + 1 then f ⟨_, h⟩ else x) = x
  split_ifs with h <;> [exact (Nat.lt_irrefl _ h).elim; rfl]
@[simp] private lemma range_snocAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) (x : V) (hx : x ∉ Set.range f)
    (hedg : dirAdj D (altDirAt b k) (f (Fin.last k)) x) :
    Set.range (snocAlt f x hx hedg) = insert x (Set.range f) := by
  ext y; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
  · rintro ⟨i, hi⟩; revert hi; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro hi; exact .inl ((snocAlt_last f x hx hedg).symm.trans hi).symm
    · intro hi; exact .inr ⟨j, (snocAlt_castSucc f x hx hedg j).symm.trans hi⟩
  · rintro (hy | ⟨j, rfl⟩)
    · exact ⟨Fin.last (k + 1), (snocAlt_last f x hx hedg).trans hy.symm⟩
    · exact ⟨j.castSucc, snocAlt_castSucc f x hx hedg j⟩
private def appendAlt {V : Type*} {D : Digraph V} {b : Bool} {k₁ k₂ : ℕ}
    (f : (orientedPath k₁ (altDirs b k₁)).Copy D)
    (g : (orientedPath k₂ (altDirs (altDirAt b (k₁ + 1)) k₂)).Copy D)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hedg : dirAdj D (altDirAt b k₁) (f (Fin.last k₁)) (g 0)) :
    (orientedPath (k₁ + 1 + k₂) (altDirs b (k₁ + 1 + k₂))).Copy D :=
  altCopyOfFun
    (fun i ↦ if h : i.val ≤ k₁ then f ⟨i.val, by omega⟩ else g ⟨i.val - (k₁ + 1), by omega⟩)
    (fun i j hij ↦ by
      dsimp only at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (f.injective hij))
      · exact (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hij.symm⟩).elim
      · exact (Set.disjoint_left.mp hdisj ⟨_, hij.symm⟩ ⟨_, rfl⟩).elim
      · have hsub := Fin.mk.inj (g.injective hij)
        exact Fin.ext (by omega))
    (fun i ↦ by
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy i.val k₁ with hlt | heq | hgt
      · have h1 : i.val ≤ k₁ := hlt.le
        have h2 : i.val + 1 ≤ k₁ := hlt
        simp only [h1, h2, ↓reduceDIte]
        exact altCopy_step f ⟨i.val, hlt⟩
      · have h1 : i.val ≤ k₁ := heq.le
        have h2 : ¬ (i.val + 1 ≤ k₁) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hf : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := Fin.ext heq
        have hg : (⟨i.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := Fin.ext (by simp [heq])
        rw [hf, hg, heq]
        exact hedg
      · have h1 : ¬ (i.val ≤ k₁) := by omega
        have h2 : ¬ (i.val + 1 ≤ k₁) := by omega
        simp only [h1, h2, ↓reduceDIte]
        let j : Fin k₂ := ⟨i.val - (k₁ + 1), by omega⟩
        have hstep := altCopy_step g j
        have hdir : altDirAt b i.val = altDirAt (altDirAt b (k₁ + 1)) j.val := by
          rw [← altDirAt_add, show k₁ + 1 + j.val = i.val by dsimp [j]; omega]
        rw [hdir]
        have hj1 : (⟨i.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := rfl
        have hj2 : (⟨i.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hj1, hj2]
        exact hstep)
private def takeAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (m : ℕ) (hm : m ≤ k)
    (f : (orientedPath k (altDirs b k)).Copy D) : (orientedPath m (altDirs b m)).Copy D :=
  altCopyOfFun (fun i ↦ f ⟨i.val, by omega⟩)
    (fun _ _ hij ↦ Fin.ext (Fin.mk.inj (f.injective hij)))
    (fun i ↦ altCopy_step f ⟨i.val, by omega⟩)
@[simp] private lemma takeAlt_apply {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (m : ℕ)
    (hm : m ≤ k) (f : (orientedPath k (altDirs b k)).Copy D) (i : Fin (m + 1)) :
    takeAlt m hm f i = f ⟨i.val, by omega⟩ := rfl
private lemma range_takeAlt_subset {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (m : ℕ)
    (hm : m ≤ k) (f : (orientedPath k (altDirs b k)).Copy D) :
    Set.range (takeAlt m hm f) ⊆ Set.range f := by
  rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
private lemma notMem_range_takeAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (m : ℕ)
    (hm : m ≤ k) (f : (orientedPath k (altDirs b k)).Copy D) {j : Fin (k + 1)} (hj : m < j.val) :
    f j ∉ Set.range (takeAlt m hm f) := by
  rintro ⟨i, hi⟩; have := Fin.mk.inj (f.injective hi); omega
private def dropAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (d : ℕ) (hd : d ≤ k)
    (f : (orientedPath k (altDirs b k)).Copy D) :
    (orientedPath (k - d) (altDirs (altDirAt b d) (k - d))).Copy D :=
  altCopyOfFun (fun i ↦ f ⟨d + i.val, by omega⟩)
    (fun _ _ hij ↦ Fin.ext (by have := Fin.mk.inj (f.injective hij); omega))
    (fun i ↦ by have h := altCopy_step f ⟨d + i.val, by omega⟩; rw [altDirAt_add] at h
                simpa [Nat.add_assoc] using h)
@[simp] private lemma dropAlt_apply {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (d : ℕ)
    (hd : d ≤ k) (f : (orientedPath k (altDirs b k)).Copy D) (i : Fin (k - d + 1)) :
    dropAlt d hd f i = f ⟨d + i.val, by omega⟩ := by rfl
private lemma range_dropAlt_subset {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (d : ℕ)
    (hd : d ≤ k) (f : (orientedPath k (altDirs b k)).Copy D) :
    Set.range (dropAlt d hd f) ⊆ Set.range f := by
  rintro _ ⟨i, rfl⟩; exact ⟨⟨d + i.val, by omega⟩, rfl⟩
private lemma notMem_range_dropAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (d : ℕ)
    (hd : d ≤ k) (f : (orientedPath k (altDirs b k)).Copy D) {j : Fin (k + 1)} (hj : j.val < d) :
    f j ∉ Set.range (dropAlt d hd f) := by
  rintro ⟨i, hi⟩; have := Fin.mk.inj (f.injective hi); omega
private def revAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) :
    (orientedPath k (altDirs (altDirAt b k) k)).Copy D :=
  altCopyOfFun (fun i ↦ f i.rev) (f.injective.comp Fin.rev_injective) (fun i ↦ by
    have hstep := altCopy_step f i.rev
    have hdir : altDirAt (altDirAt b k) i.val = !(altDirAt b i.rev.val) := by
      simpa [altDirs_eq_altDirAt, altDirAt] using (congrFun (not_altDirs_rev b k) i).symm
    rw [hdir, Fin.rev_castSucc i, Fin.rev_succ i]
    cases hd : altDirAt b i.rev.val
    · simp only [dirAdj, hd, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hstep ⊢; exact hstep
    · simp only [dirAdj, hd, ↓reduceIte, Bool.not_true] at hstep ⊢; exact hstep)
@[simp] private lemma revAlt_last {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) : revAlt f (Fin.last k) = f 0 := by
  change f (Fin.last k).rev = f 0; exact congrArg f (Fin.rev_last k)
@[simp] private lemma range_revAlt {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) : Set.range (revAlt f) = Set.range f := by
  ext y; simp only [Set.mem_range, revAlt, altCopyOfFun_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
private def castAlt {V : Type*} {D : Digraph V} {b₁ b₂ : Bool} {k₁ k₂ : ℕ}
    (hb : b₁ = b₂) (hk : k₁ = k₂) (f : (orientedPath k₁ (altDirs b₁ k₁)).Copy D) :
    (orientedPath k₂ (altDirs b₂ k₂)).Copy D := hb ▸ hk ▸ f
private def liftInduce {U V : Type*} {G : Digraph U} {D : Digraph V} (S : Set V)
    (f : G.Copy (D.induce S)) : G.Copy D := (Copy.induce D S).comp f
private lemma adj_of_inDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v x : V} (hv : D.inDegree v = 0) (hne : x ≠ v) : D.Adj v x :=
  hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv x hne
private lemma induce_inDegree_eq_zero {V : Type*} {D : Digraph V} {S : Set V} [Fintype S]
    (hloop : D.IsLoopless) {v : S} (hall : ∀ x : S, x ≠ v → ¬ D.Adj x.val v.val) :
    (D.induce S).inDegree v = 0 := by
  classical
  rw [inDegree_eq_ncard, Set.ncard_eq_zero]
  ext x; simp only [mem_inNeighborSet_iff, induce_adj, Set.mem_empty_iff_false, iff_false]
  intro hxv
  exact if hne : x = v then hloop.not_adj_self x.val (hne ▸ hxv) else hall x hne hxv
private lemma induce_outDegree_eq_zero {V : Type*} {D : Digraph V} {S : Set V} [Fintype S]
    (hloop : D.IsLoopless) {v : S} (hall : ∀ x : S, x ≠ v → ¬ D.Adj v.val x.val) :
    (D.induce S).outDegree v = 0 := by
  classical
  rw [outDegree_eq_ncard, Set.ncard_eq_zero]
  ext x; simp only [mem_outNeighborSet_iff, induce_adj, Set.mem_empty_iff_false, iff_false]
  intro hvx
  exact if hne : x = v then hloop.not_adj_self x.val (hne ▸ hvx) else hall x hne hvx
private lemma neighborhood_in_out_disjoint {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    (v : V) :
    v ∉ D.inNeighborSet v ∧ v ∉ D.outNeighborSet v ∧
      Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  ⟨hD.isLoopless.not_adj_self v, hD.isLoopless.not_adj_self v,
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hD.isOriented hx₁ hx₂⟩
end Combinators

/-! ### Section 2: Grünbaum's Antidirected Hamiltonian Path Theorem -/

section GrunbaumTheorem

universe u
private def GrunbaumIH (n : ℕ) : Prop :=
  ∀ ⦃W : Type u⦄ [Fintype W] (E : Digraph W),
    Fintype.card W < n → E.IsTournament → ¬ E.IsGrunbaumException →
    ∀ (k : ℕ), k + 1 = Fintype.card W → ∀ b : Bool,
      (orientedPath k (altDirs b k)).ContainsCopy E
private def stepCons {V : Type*} {D : Digraph V} (b : Bool) {b' : Bool} {k : ℕ} (x : V)
    (hb' : b' = !b) (f : (orientedPath k (altDirs b' k)).Copy D) (hx : x ∉ Set.range f)
    {y : V} (hy : f 0 = y) (hedg : dirAdj D b x y) :
    (orientedPath (k + 1) (altDirs b (k + 1))).Copy D :=
  consAlt x (hb' ▸ f) (by subst hb'; exact hx) (by subst hb'; simpa [hy] using hedg)

@[simp] private lemma stepCons_zero {V : Type*} {D : Digraph V} (b : Bool) {b' : Bool} {k : ℕ}
    (x : V) (hb' : b' = !b) (f : (orientedPath k (altDirs b' k)).Copy D) (hx : x ∉ Set.range f)
    {y : V} (hy : f 0 = y) (hedg : dirAdj D b x y) :
    stepCons b x hb' f hx hy hedg 0 = x := by subst hb'; rfl
@[simp] private lemma range_stepCons {V : Type*} {D : Digraph V} (b : Bool) {b' : Bool} {k : ℕ}
    (x : V) (hb' : b' = !b) (f : (orientedPath k (altDirs b' k)).Copy D) (hx : x ∉ Set.range f)
    {y : V} (hy : f 0 = y) (hedg : dirAdj D b x y) :
    Set.range (stepCons b x hb' f hx hy hedg) = insert x (Set.range f) := by
  subst hb'; exact range_consAlt x f hx _
@[simp] private lemma castAlt_zero {V : Type*} {D : Digraph V} {b₁ b₂ : Bool} {k₁ k₂ : ℕ}
    (hb : b₁ = b₂) (hk : k₁ = k₂) (f : (orientedPath k₁ (altDirs b₁ k₁)).Copy D) :
    castAlt hb hk f 0 = f 0 := by subst hb; subst hk; rfl
@[simp] private lemma castAlt_last {V : Type*} {D : Digraph V} {b₁ b₂ : Bool} {k₁ k₂ : ℕ}
    (hb : b₁ = b₂) (hk : k₁ = k₂) (f : (orientedPath k₁ (altDirs b₁ k₁)).Copy D) :
    castAlt hb hk f (Fin.last k₂) = f (Fin.last k₁) := by subst hb; subst hk; rfl
@[simp] private lemma range_castAlt {V : Type*} {D : Digraph V} {b₁ b₂ : Bool} {k₁ k₂ : ℕ}
    (hb : b₁ = b₂) (hk : k₁ = k₂) (f : (orientedPath k₁ (altDirs b₁ k₁)).Copy D) :
    Set.range (castAlt hb hk f) = Set.range f := by subst hb; subst hk; rfl
private def glueAlt {V : Type*} {D : Digraph V} {b b₂ : Bool} {k₁ k₂ k : ℕ}
    (hb₂ : b₂ = altDirAt b (k₁ + 1)) (hk : k₁ + 1 + k₂ = k)
    (f : (orientedPath k₁ (altDirs b k₁)).Copy D)
    (g : (orientedPath k₂ (altDirs b₂ k₂)).Copy D)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    {y₁ y₂ : V} (hy₁ : f (Fin.last k₁) = y₁) (hy₂ : g 0 = y₂)
    (hedg : dirAdj D (altDirAt b k₁) y₁ y₂) :
    (orientedPath k (altDirs b k)).Copy D :=
  hk ▸ appendAlt f (hb₂ ▸ g) (by subst hb₂; exact hdisj)
    (by subst hb₂; simpa [hy₁, hy₂] using hedg)
private lemma card_subtype_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard := by
  rw [← Nat.card_eq_fintype_card, ← @Set.ncard_univ S,
    ← Set.ncard_image_of_injective (Set.univ : Set S) Subtype.val_injective]; simp
private lemma exists_ordered_pair_of_ncard_two {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} (hc : S.ncard = 2) :
    ∃ x y : V, x ≠ y ∧ D.Adj x y ∧ S = {x, y} := by
  obtain ⟨x, y, hne, hs⟩ := Set.ncard_eq_two.mp hc
  rcases hD.adj_or_adj hne with hadj | hadj
  · exact ⟨x, y, hne, hadj, hs⟩
  · exact ⟨y, x, hne.symm, hadj, hs.trans (Set.pair_comm x y)⟩
private lemma range_liftInduce_eq {V : Type*} {D : Digraph V} (S : Set V) [Fintype S]
    {k : ℕ} (hk : k + 1 = Fintype.card S) {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy (D.induce S)) :
    Set.range (liftInduce S f) = S := by
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [Fintype.card_fin, hk]⟩
  ext x
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (f u).property, fun hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hbij.surjective ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩
private lemma induceCopyOfIH {V : Type u} {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hD : D.IsTournament) (S : Set V) [Fintype S]
    {k' : ℕ} (hk' : k' + 1 = Fintype.card S) (hlt : Fintype.card S < n)
    (hnot : ¬ (D.induce S).IsGrunbaumException) (b' : Bool) :
    ∃ f : (orientedPath k' (altDirs b' k')).Copy D, Set.range f = S := by
  obtain ⟨g⟩ := ih (D.induce S) hlt (hD.induce S) hnot k' hk' b'
  exact ⟨liftInduce S g, range_liftInduce_eq S hk' g⟩
private lemma not_induce_exception_of_source {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} [Fintype S] {v : V} (hv : v ∈ S) (hall : ∀ x ∈ S, x ≠ v → D.Adj v x) :
    ¬ (D.induce S).IsGrunbaumException :=
  not_isGrunbaumException_of_inDegree_eq_zero
    (induce_inDegree_eq_zero hD.isLoopless (v := ⟨v, hv⟩) fun x hne ↦
      hD.isOriented (hall x.val x.property (Subtype.coe_ne_coe.mpr hne)))
private lemma not_induce_exception_of_sink {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} [Fintype S] {v : V} (hv : v ∈ S) (hall : ∀ x ∈ S, x ≠ v → D.Adj x v) :
    ¬ (D.induce S).IsGrunbaumException :=
  not_isGrunbaumException_of_outDegree_eq_zero
    (induce_outDegree_eq_zero hD.isLoopless (v := ⟨v, hv⟩) fun x hne ↦
      hD.isOriented (hall x.val x.property (Subtype.coe_ne_coe.mpr hne)))
private lemma card_compl_singleton_add_one {V : Type*} [Fintype V] (v : V)
    [Fintype ↑({v}ᶜ : Set V)] : Fintype.card ↑({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  let e : Option ↑({v}ᶜ : Set V) ≃ V :=
    { toFun := fun o ↦ o.elim v (·.val), invFun := fun y ↦ if hy : y = v then none else some ⟨y, hy⟩
      left_inv := fun o ↦ by cases o with | none => simp | some x => simp [show x.val ≠ v from
          x.property]
      right_inv := fun y ↦ by dsimp; split_ifs with hy <;> [exact hy.symm; rfl] }
  simpa [Fintype.card_option] using Fintype.card_congr e
private lemma sourceCopyNe {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0)
    {k : ℕ} (hk : k + 1 = Fintype.card V) (hle : Fintype.card V ≤ n) (hk2 : 2 ≤ k)
    (b : Bool) : ∃ f : (orientedPath k (altDirs b k)).Copy D, f 0 ≠ v := by
  classical
  have hcard_compl := card_compl_singleton_add_one v
  have hk_compl : Fintype.card ↑({v}ᶜ : Set V) = k := by omega
  by_cases hex : (D.induce ({v}ᶜ : Set V)).IsGrunbaumException
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hxv⟩ := exists_ne v
    obtain ⟨f, hf0⟩ := hex.exists_copy_altDirs_insert_source hD hv hk b hxv
    exact ⟨f, hf0.symm ▸ hxv⟩
  · by_cases hk_eq2 : k = 2
    · subst hk_eq2
      have hnc : ({v}ᶜ : Set V).ncard = 2 := by rw [← card_subtype_eq_ncard, hk_compl]
      obtain ⟨a, b_v, hab_ne, hab, hset⟩ := exists_ordered_pair_of_ncard_two hD hnc
      have hav : a ≠ v := by
        have hm : a ∈ ({v}ᶜ : Set V) := by rw [hset]; simp
        exact hm
      have hbv : b_v ≠ v := by
        have hm : b_v ∈ ({v}ᶜ : Set V) := by rw [hset]; simp
        exact hm
      cases b
      · let c1 := singletonAlt D false a
        let c2 := stepCons true v rfl c1 (by dsimp only [c1]; simp [hav.symm])
          (singletonAlt_apply D false a 0) (adj_of_inDegree_eq_zero hD hv hav)
        let c3 := stepCons false b_v rfl c2 (by dsimp only [c2, c1]; simp [hbv, hab_ne.symm])
          (stepCons_zero _ _ _ _ _ _ _) (adj_of_inDegree_eq_zero hD hv hbv)
        exact ⟨c3, by dsimp only [c3]; rw [stepCons_zero]; exact hbv⟩
      · let c1 := singletonAlt D true v
        let c2 := stepCons false b_v rfl c1 (by dsimp only [c1]; simp [hbv])
          (singletonAlt_apply D true v 0) (adj_of_inDegree_eq_zero hD hv hbv)
        let c3 := stepCons true a rfl c2 (by dsimp only [c2, c1]; simp [hab_ne, hav])
          (stepCons_zero _ _ _ _ _ _ _) hab
        exact ⟨c3, by dsimp only [c3]; rw [stepCons_zero]; exact hav⟩
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨g, hgr⟩ := induceCopyOfIH ih hD ({v}ᶜ : Set V)
        (k' := k - 1) (by omega) (by omega) hex true
      have hg_ne : ∀ i : Fin (k - 1 + 1), g i ≠ v := fun i ↦ by
        have hm : g i ∈ ({v}ᶜ : Set V) := hgr ▸ ⟨i, rfl⟩
        exact hm
      have hv_not_g : v ∉ Set.range g := by rw [hgr]; simp
      cases b
      · let d1 := dropAlt 1 (by omega) g
        let tail := castAlt (b₂ := false) rfl rfl d1
        have hv_not_tail : v ∉ Set.range tail := by
          rw [show tail = _ from rfl, range_castAlt]
          exact fun hm ↦ hv_not_g (range_dropAlt_subset _ _ g hm)
        have hg0_not_tail : g 0 ∉ Set.range tail := by
          rw [show tail = _ from rfl, range_castAlt]
          exact notMem_range_dropAlt 1 (by omega) g (by simp)
        have htail0 : tail 0 = g ⟨1, by omega⟩ := by dsimp only [tail]; rw [castAlt_zero]; rfl
        let c1 := stepCons true v rfl tail hv_not_tail htail0
          (adj_of_inDegree_eq_zero hD hv (hg_ne ⟨1, by omega⟩))
        let c2 := stepCons false (g 0) rfl c1 (by dsimp only [c1]; simp [hg_ne 0, hg0_not_tail])
          (stepCons_zero _ _ _ _ _ _ _) (adj_of_inDegree_eq_zero hD hv (hg_ne 0))
        exact ⟨castAlt rfl (by omega) c2,
          by rw [castAlt_zero]; dsimp only [c2]; rw [stepCons_zero]; exact hg_ne 0⟩
      · by_cases hpar : (k - 1) % 2 = 0
        · let pref := takeAlt (k - 2) (by omega) g
          have hv_not_pref : v ∉ Set.range pref :=
            fun hm ↦ hv_not_g (range_takeAlt_subset _ _ g hm)
          have hlast_not_pref : g (Fin.last (k - 1)) ∉ Set.range pref :=
            notMem_range_takeAlt (k - 2) (by omega) g (by simp; omega)
          have hdir1 : altDirAt true (k - 2) = false := altDirAt_of_odd true (by omega)
          let c1 := snocAlt pref v hv_not_pref
            (by rw [hdir1]; exact adj_of_inDegree_eq_zero hD hv (hg_ne ⟨k - 2, by omega⟩))
          have hdir2 : altDirAt true (k - 2 + 1) = true := altDirAt_of_even true (by omega)
          let c2 := snocAlt c1 (g (Fin.last (k - 1)))
            (by simp [c1, hg_ne _, hlast_not_pref])
            (by rw [hdir2, snocAlt_last]; exact adj_of_inDegree_eq_zero hD hv (hg_ne _))
          exact ⟨castAlt rfl (by omega) c2, by simp [c2, c1, pref, hg_ne 0]⟩
        · have hdir : altDirAt true (k - 1) = false := altDirAt_of_odd true hpar
          let c1 := snocAlt g v hv_not_g
            (by rw [hdir]; exact adj_of_inDegree_eq_zero hD hv (hg_ne _))
          exact ⟨castAlt rfl (by omega) c1, by simp [c1, hg_ne 0]⟩
private lemma containsCopy_of_card_le_four {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hcard_eq : Fintype.card V = n) (hD : D.IsTournament)
    (hnot : ¬ D.IsGrunbaumException) (hle4 : n ≤ 4) {k : ℕ} (hk : k + 1 = n) (b : Bool) :
    (orientedPath k (altDirs b k)).ContainsCopy D := by
  classical
  suffices htrue : (orientedPath k (altDirs true k)).ContainsCopy D from
    (hD.containsCopy_altDirs_iff_altDirs true b k).mp htrue
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
  · have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨singletonAlt D true (Classical.arbitrary V)⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    rcases hD.adj_or_adj hxy with hadj | hadj
    · exact ⟨stepCons true x rfl (singletonAlt D false y) (by simp [hxy]) rfl hadj⟩
    · exact ⟨stepCons true y rfl (singletonAlt D false x) (by simp [hxy.symm]) rfl hadj⟩
  · have htr : IsTrans V D.Adj := by
      by_contra hnt
      exact hnot (isGrunbaumException_iff.mpr
        (.inl ⟨hcard_eq, hD.iso_cycTournamentFinThree_of_not_isTrans hcard_eq hnt⟩))
    exact orientedPath_containsCopy_of_isTournament_isTrans k (altDirs true k) hD htr (by omega)
  · have hk3 : k = 3 := by omega
    subst hk3
    obtain ⟨v, hv_min⟩ := exists_inDegree_eq_minInDegree D
    by_cases hmin0 : D.minInDegree = 0
    · obtain ⟨f, -⟩ := sourceCopyNe ih hD (hv_min.trans hmin0) (k := 3)
        (by omega) (by omega) (by omega) true
      exact ⟨f⟩
    · have hle_deg := hD.minInDegree_le_maxOutDegree
      have hsum_deg := hD.minInDegree_add_maxOutDegree
      have hmin1 : D.minInDegree = 1 := by omega
      have hin_v : D.inDegree v = 1 := hv_min.trans hmin1
      have hout_v : D.outDegree v = 2 := by have hs := hD.outDegree_add_inDegree v; omega
      obtain ⟨u, hu_set⟩ := Set.ncard_eq_one.mp ((inDegree_eq_ncard D v).symm.trans hin_v)
      have huv : D.Adj u v := by
        have hm : u ∈ D.inNeighborSet v := by rw [hu_set]; rfl
        exact hm
      have hnc_out : (D.outNeighborSet v).ncard = 2 := (outDegree_eq_ncard D v).symm.trans hout_v
      obtain ⟨a, b_v, hab_ne, hab, hout_set⟩ := exists_ordered_pair_of_ncard_two hD hnc_out
      have hva : D.Adj v a := by
        have hm : a ∈ D.outNeighborSet v := by rw [hout_set]; simp
        exact hm
      have hvb : D.Adj v b_v := by
        have hm : b_v ∈ D.outNeighborSet v := by rw [hout_set]; simp
        exact hm
      have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huv
      have hva_ne : v ≠ a := hD.isLoopless.ne_of_adj hva
      have hvb_ne : v ≠ b_v := hD.isLoopless.ne_of_adj hvb
      have hua_ne : u ≠ a := fun hEq ↦ hD.isOriented huv (hEq ▸ hva)
      have hub_ne : u ≠ b_v := fun hEq ↦ hD.isOriented huv (hEq ▸ hvb)
      rcases hD.adj_or_adj hua_ne with hua | hau
      · let c1 := singletonAlt D false b_v
        let c2 := stepCons true v rfl c1 (by simp [c1, hvb_ne]) rfl hvb
        let c3 := stepCons false a rfl c2 (by simp [c2, c1, hva_ne.symm, hab_ne]) rfl hva
        let c4 := stepCons true u rfl c3 (by simp [c3, c2, c1, hua_ne, huv_ne, hub_ne]) rfl hua
        exact ⟨c4⟩
      · let c1 := singletonAlt D false u
        let c2 := stepCons true a rfl c1 (by simp [c1, hua_ne.symm]) rfl hau
        let c3 := stepCons false b_v rfl c2 (by simp [c2, c1, hab_ne.symm, hub_ne.symm]) rfl hab
        let c4 := stepCons true v rfl c3 (by simp [c3, c2, c1, hvb_ne, hva_ne, huv_ne.symm]) rfl hvb
        exact ⟨c4⟩
private def consSub {V : Type*} {D : Digraph V} (b : Bool) {b' : Bool} {k : ℕ}
    (x : V) {y : V} {S : Set V}
    (g : (orientedPath k (altDirs b' k)).Copy D) (hS : Set.range g ⊆ S) (hy : g 0 = y)
    (hb' : b' = !b) (hx : x ∉ S) (hedg : dirAdj D b x y) :
    { f : (orientedPath (k + 1) (altDirs b (k + 1))).Copy D //
      Set.range f ⊆ insert x S ∧ f 0 = x } :=
  ⟨stepCons b x hb' g (fun hm ↦ hx (hS hm)) hy hedg,
    by rw [range_stepCons]; exact Set.insert_subset_insert hS,
    stepCons_zero b x hb' g _ hy hedg⟩
private def snocSub {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    {y : V} {S : Set V}
    (g : (orientedPath k (altDirs b k)).Copy D) (hS : Set.range g ⊆ S)
    (hy : g (Fin.last k) = y) (x : V) (hx : x ∉ S) (hedg : dirAdj D (altDirAt b k) y x) :
    { f : (orientedPath (k + 1) (altDirs b (k + 1))).Copy D //
      Set.range f ⊆ insert x S ∧ f 0 = g 0 ∧ f (Fin.last (k + 1)) = x } :=
  ⟨snocAlt g x (fun hm ↦ hx (hS hm)) (hy ▸ hedg),
    by rw [range_snocAlt]; exact Set.insert_subset_insert hS,
    snocAlt_zero g x _ _, snocAlt_last g x _ _⟩
private def glueSub {V : Type*} {D : Digraph V} {b b₂ : Bool} {k₁ k₂ k : ℕ}
    {S₁ S₂ : Set V}
    (f : (orientedPath k₁ (altDirs b k₁)).Copy D) (hf : Set.range f ⊆ S₁)
    (g : (orientedPath k₂ (altDirs b₂ k₂)).Copy D) (hg : Set.range g ⊆ S₂)
    (hb₂ : b₂ = altDirAt b (k₁ + 1)) (hk : k₁ + 1 + k₂ = k)
    (hdisj : Disjoint S₁ S₂) {y₁ y₂ : V} (hy₁ : f (Fin.last k₁) = y₁) (hy₂ : g 0 = y₂)
    (hedg : dirAdj D (altDirAt b k₁) y₁ y₂) :
    (orientedPath k (altDirs b k)).Copy D :=
  glueAlt hb₂ hk f g (hdisj.mono hf hg) hy₁ hy₂ hedg
private lemma exists_arc_in_set {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} (hc : 2 ≤ S.ncard) :
    ∃ a b_v : V, a ∈ S ∧ b_v ∈ S ∧ a ≠ b_v ∧ D.Adj a b_v := by
  let _ : Fintype S := Fintype.ofFinite S
  have hnt : Nontrivial S :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_subtype_eq_ncard]; omega)
  obtain ⟨a, b_v, hne⟩ := exists_pair_ne S
  have hne' : a.val ≠ b_v.val := Subtype.coe_ne_coe.mpr hne
  rcases hD.adj_or_adj hne' with hadj | hadj
  exacts [⟨a.val, b_v.val, a.property, b_v.property, hne', hadj⟩, ⟨b_v.val, a.val, b_v.property,
      a.property, hne'.symm, hadj⟩]
private lemma grunbaum_case1a {V : Type u} [Finite V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hD : D.IsTournament)
    {v : V} [Fintype ↑(D.inNeighborSet v)] {i m : ℕ}
    (hi_odd_exc : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (hi_nc : (D.inNeighborSet v).ncard = i) (him_n : i + 1 + m = n) (him_le : i ≤ m)
    {k : ℕ} (hk : k + 1 = n)
    (w : (orientedPath (m - 1) (altDirs true (m - 1))).Copy D)
    (hwr : Set.range w = D.outNeighborSet v) :
    (orientedPath k (altDirs true k)).ContainsCopy D := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let S₁ : Set V := D.inNeighborSet v; let S₂ : Set V := D.outNeighborSet v
  have hv_not₁ : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not₂ : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hdisj₁₂ : Disjoint S₁ S₂ := (neighborhood_in_out_disjoint hD v).2.2
  have hi_cases : i = 3 ∨ i = 5 ∨ i = 7 := by
    have hc := (card_subtype_eq_ncard (D.inNeighborSet v)).trans hi_nc
    rcases hi_odd_exc.card_eq with h | h | h <;> omega
  have hi3 : 3 ≤ i := by rcases hi_cases with rfl | rfl | rfl <;> omega
  have hm3 : 3 ≤ m := le_trans hi3 him_le
  have hi_odd : i % 2 ≠ 0 := by rcases hi_cases with rfl | rfl | rfl <;> omega
  have hb_i : false = altDirAt true (i - 1 + 1) := by
    rw [show i - 1 + 1 = i by omega, altDirAt_of_odd true hi_odd]; rfl
  have hw_S₂ : ∀ j : Fin (m - 1 + 1), w j ∈ S₂ := fun j ↦ by
    change w j ∈ D.outNeighborSet v; rw [← hwr]; exact ⟨j, rfl⟩
  by_cases h1 : ∃ x ∈ S₁, D.Adj (w 0) x
  · obtain ⟨x, hx₁, hwx⟩ := h1
    obtain ⟨u, hur, hu_last⟩ := hi_odd_exc.exists_copy_altDirs_insert_sink_end_induce
      hD hv_not₁ (fun _ hy ↦ hy) hi_nc hx₁
    have hdisj : Disjoint (insert v S₁) S₂ := Set.disjoint_insert_left.mpr ⟨hv_not₂, hdisj₁₂⟩
    have hedg : dirAdj D (altDirAt true i) x (w 0) := by rw [altDirAt_of_odd true hi_odd]; exact hwx
    exact ⟨glueSub u hur.le w hwr.le (altDirAt_of_even true (by omega)).symm
      (by omega) hdisj hu_last rfl hedg⟩
  · have hall_w0 : ∀ x ∈ S₁, D.Adj x (w 0) := fun x hx₁ ↦ by
      push Not at h1
      have hne : x ≠ w 0 := fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hx₁ (hEq ▸ hw_S₂ 0)
      exact (hD.adj_or_adj hne).resolve_right (h1 x hx₁)
    let j1 : Fin (m - 1 + 1) := ⟨1, by omega⟩
    by_cases h2 : ∃ y ∈ S₁, D.Adj y (w j1)
    · obtain ⟨y, hy₁, hyw1⟩ := h2
      let Su : Set V := insert v (S₁ \ {y})
      have hSu_nc : Su.ncard = i := by
        rw [Set.ncard_insert_of_notMem (fun (hm : v ∈ S₁ \ {y}) ↦ hv_not₁ hm.1),
          Set.ncard_sdiff_singleton_of_mem hy₁, hi_nc]; omega
      have hSu_not_exc : ¬ (D.induce Su).IsGrunbaumException :=
        not_induce_exception_of_sink hD (Set.mem_insert v _) fun _ hz hne ↦ (hz.resolve_left hne).1
      obtain ⟨u, hur⟩ := induceCopyOfIH ih hD Su (k' := i - 1)
        (by rw [card_subtype_eq_ncard, hSu_nc]; omega)
        (by rw [card_subtype_eq_ncard, hSu_nc]; omega) hSu_not_exc true
      have hu_w0 : D.Adj (u (Fin.last (i - 1))) (w 0) := by
        have hm : u (Fin.last (i - 1)) ∈ Su := hur ▸ ⟨_, rfl⟩
        exact hm.elim (fun hEq ↦ hEq ▸ hw_S₂ 0) (fun hz ↦ hall_w0 _ hz.1)
      let wt := castAlt (b₂ := false) (altDirAt_of_odd true (by decide)) rfl
        (dropAlt 1 (by omega) w)
      have hwt_sub : Set.range wt ⊆ S₂ \ {w 0} := fun z hz ↦ by
        rw [show wt = _ from rfl, range_castAlt] at hz
        exact ⟨by change z ∈ D.outNeighborSet v; rw [← hwr]; exact range_dropAlt_subset 1 _ w hz,
          fun hEq ↦ notMem_range_dropAlt 1 (by omega) w (by simp) (hEq ▸ hz)⟩
      have hwt0 : wt 0 = w j1 := by dsimp only [wt]; rw [castAlt_zero]; rfl
      obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true y wt hwt_sub hwt0 rfl
        (fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hy₁ hm.1) hyw1
      obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false (w 0) s1 hs1_sub hs1_0 rfl
        (by simp [show w 0 ≠ y from fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hy₁ (hEq ▸ hw_S₂ 0)])
        (hall_w0 y hy₁)
      have hdisj : Disjoint Su (insert (w 0) (insert y (S₂ \ {w 0}))) := by
        simp only [Set.disjoint_insert_right]
        refine ⟨fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ hw_S₂ 0))
            (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz.1 (hw_S₂ 0)),
          fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq.symm ▸ hy₁)) (fun hz ↦ hz.2 rfl),
          Set.disjoint_insert_left.mpr ⟨fun hm ↦ hv_not₂ hm.1,
            hdisj₁₂.mono Set.sdiff_subset Set.sdiff_subset⟩⟩
      exact ⟨glueSub u hur.le s2 hs2_sub hb_i (by omega) hdisj rfl hs2_0
        (by rw [altDirAt_of_even true (by omega)]; exact hu_w0)⟩
    · have hall_w1 : ∀ x ∈ S₁, D.Adj (w j1) x := fun x hx₁ ↦ by
        push Not at h2
        have hne : w j1 ≠ x := fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hx₁ (hEq ▸ hw_S₂ j1)
        exact (hD.adj_or_adj hne).resolve_right (h2 x hx₁)
      let j2 : Fin (m - 1 + 1) := ⟨2, by omega⟩
      have hw01_ne : w 0 ≠ w j1 := w.injective.ne (by simp [j1])
      have hw02_ne : w 0 ≠ w j2 := w.injective.ne (by simp [j2])
      have hw12_ne : w j1 ≠ w j2 := w.injective.ne (by simp [j1, j2])
      by_cases h3 : ∃ y ∈ S₁, D.Adj (w j2) y
      · obtain ⟨y, hy₁, hw2y⟩ := h3
        have hdiff_nc : (S₁ \ {y}).ncard = i - 1 := by
          rw [Set.ncard_sdiff_singleton_of_mem hy₁, hi_nc]
        obtain ⟨a, b_v, ha_mem, hb_mem, hab_ne, hab⟩ :=
          exists_arc_in_set hD (by omega : 2 ≤ (S₁ \ {y}).ncard)
        let rem : Set V := ((S₁ \ {y}) \ {a}) \ {b_v}
        have hrem_nc : rem.ncard = i - 3 := by
          dsimp only [rem]
          rw [Set.ncard_sdiff_singleton_of_mem (⟨hb_mem, hab_ne.symm⟩ : b_v ∈ (S₁ \ {y}) \ {a}),
            Set.ncard_sdiff_singleton_of_mem ha_mem, hdiff_nc]; omega
        let Su : Set V := insert v rem
        have hSu_nc : Su.ncard = i - 2 := by
          rw [Set.ncard_insert_of_notMem (fun (hm : v ∈ rem) ↦ hv_not₁ hm.1.1.1), hrem_nc]; omega
        have hSu_not_exc : ¬ (D.induce Su).IsGrunbaumException :=
          not_induce_exception_of_sink hD (Set.mem_insert v _) fun _ hz hne ↦
            (hz.resolve_left hne).1.1.1
        obtain ⟨u, hur⟩ := induceCopyOfIH ih hD Su (k' := i - 3)
          (by rw [card_subtype_eq_ncard, hSu_nc]; omega)
          (by rw [card_subtype_eq_ncard, hSu_nc]; omega) hSu_not_exc true
        have hu_w0 : D.Adj (u (Fin.last (i - 3))) (w 0) := by
          have hm : u (Fin.last (i - 3)) ∈ Su := hur ▸ ⟨_, rfl⟩
          exact hm.elim (fun hEq ↦ hEq ▸ hw_S₂ 0) (fun hz ↦ hall_w0 _ hz.1.1.1)
        let wt := castAlt (b₂ := true) (altDirAt_of_even true (by decide)) rfl
          (dropAlt 2 (by omega) w)
        have hwt_sub : Set.range wt ⊆ S₂ \ {w 0, w j1} := fun z hz ↦ by
          rw [show wt = _ from rfl, range_castAlt] at hz
          refine ⟨by change z ∈ D.outNeighborSet v; rw [← hwr]; exact range_dropAlt_subset 2 _ w hz,
            ?_⟩
          rintro (hEq | hEq)
          · exact notMem_range_dropAlt 2 (by omega) w (by simp) (hEq ▸ hz)
          · exact notMem_range_dropAlt 2 (by omega) w (by simp [j1]) (hEq ▸ hz)
        have hwt0 : wt 0 = w j2 := by dsimp only [wt]; rw [castAlt_zero]; rfl
        obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub false y wt hwt_sub hwt0 rfl
          (fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hy₁ hm.1) hw2y
        obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub true (w j1) s1 hs1_sub hs1_0 rfl
          (fun hm ↦ hm.elim (fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hy₁ (hEq ▸ hw_S₂ j1))
            (fun hz ↦ hz.2 (.inr rfl))) (hall_w1 y hy₁)
        obtain ⟨s3, hs3_sub, hs3_0⟩ := consSub false b_v s2 hs2_sub hs2_0 rfl
          (by simp only [Set.mem_insert_iff, not_or]; refine ⟨?_, hb_mem.2, ?_⟩
              · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hb_mem.1 (hEq ▸ hw_S₂ j1)
              · exact fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hb_mem.1 hz.1)
          (hall_w1 b_v hb_mem.1)
        obtain ⟨s4, hs4_sub, hs4_0⟩ := consSub true a s3 hs3_sub hs3_0 rfl
          (by simp only [Set.mem_insert_iff, not_or]; refine ⟨hab_ne, ?_, ha_mem.2, ?_⟩
              · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ ha_mem.1 (hEq ▸ hw_S₂ j1)
              · exact fun hz ↦ Set.disjoint_left.mp hdisj₁₂ ha_mem.1 hz.1) hab
        obtain ⟨s5, hs5_sub, hs5_0⟩ := consSub false (w 0) s4 hs4_sub hs4_0 rfl
          (by simp only [Set.mem_insert_iff, not_or]; refine ⟨?_, ?_, hw01_ne, ?_, ?_⟩
              · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ ha_mem.1 (hEq ▸ hw_S₂ 0)
              · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hb_mem.1 (hEq ▸ hw_S₂ 0)
              · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hy₁ (hEq ▸ hw_S₂ 0)
              · exact fun hz ↦ hz.2 (.inl rfl))
          (hall_w0 a ha_mem.1)
        have hdisj : Disjoint Su
            (insert (w 0) (insert a (insert b_v
              (insert (w j1) (insert y (S₂ \ {w 0, w j1})))))) := by
          simp only [Set.disjoint_insert_right]
          refine ⟨fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ hw_S₂ 0))
              (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz.1.1.1 (hw_S₂ 0)),
            fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq.symm ▸ ha_mem.1)) (fun hz ↦ hz.1.2 rfl),
            fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq.symm ▸ hb_mem.1)) (fun hz ↦ hz.2 rfl),
            fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ hw_S₂ j1))
              (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz.1.1.1 (hw_S₂ j1)),
            fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq.symm ▸ hy₁)) (fun hz ↦ hz.1.1.2 rfl),
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hv_not₂ hm.1,
              hdisj₁₂.mono (Set.sdiff_subset.trans
                (Set.sdiff_subset.trans Set.sdiff_subset)) Set.sdiff_subset⟩⟩
        have hb_i3 : false = altDirAt true (i - 3 + 1) := by
          rw [altDirAt_of_odd true (by omega)]; rfl
        exact ⟨glueSub u hur.le s5 hs5_sub hb_i3 (by omega) hdisj rfl hs5_0
          (by rw [altDirAt_of_even true (by omega)]; exact hu_w0)⟩
      · have hall_w2 : ∀ x ∈ S₁, D.Adj x (w j2) := fun x hx₁ ↦ by
          push Not at h3
          have hne : x ≠ w j2 := fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hx₁ (hEq ▸ hw_S₂ j2)
          exact (hD.adj_or_adj hne).resolve_right (h3 x hx₁)
        obtain ⟨z, hz₁⟩ := Set.nonempty_of_ncard_ne_zero (by dsimp [S₁]; omega : S₁.ncard ≠ 0)
        let SH : Set V := insert (w j1) (S₁ \ {z})
        have hw1_not_diff : w j1 ∉ S₁ \ {z} :=
          fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm.1 (hw_S₂ j1)
        have hSH_card : Fintype.card SH = i := by
          rw [card_subtype_eq_ncard, Set.ncard_insert_of_notMem hw1_not_diff,
            Set.ncard_sdiff_singleton_of_mem hz₁, hi_nc]; omega
        let w1_SH : SH := ⟨w j1, Set.mem_insert _ _⟩
        have hw1_in0 : (D.induce SH).inDegree w1_SH = 0 :=
          induce_inDegree_eq_zero hD.isLoopless fun x hne ↦
            hD.isOriented (hall_w1 x.val (x.property.resolve_left (Subtype.coe_ne_coe.mpr hne)).1)
        obtain ⟨g₀, hg₀_ne⟩ := sourceCopyNe ih (hD.induce SH) hw1_in0
          (k := i - 1) (by omega) (by omega) (by omega) true
        let gL := liftInduce SH g₀
        let u := castAlt (altDirAt_of_even true (by omega)) rfl (revAlt gL)
        have hur : Set.range u = SH := by
          dsimp only [u]; rw [range_castAlt, range_revAlt]
          exact range_liftInduce_eq SH (by omega) g₀
        have hu_last_S₁ : u (Fin.last (i - 1)) ∈ S₁ \ {z} := by
          have heq : u (Fin.last (i - 1)) = (g₀ 0).val := by
            dsimp only [u]; rw [castAlt_last, revAlt_last]; rfl
          rw [heq]; exact (g₀ 0).property.resolve_left (Subtype.coe_ne_coe.mpr hg₀_ne)
        have hu_w0 : D.Adj (u (Fin.last (i - 1))) (w 0) := hall_w0 _ hu_last_S₁.1
        by_cases hm_eq3 : m = 3
        · subst hm_eq3
          let sv := singletonAlt D true v
          obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub false (w j2) sv (range_singletonAlt D true v).le
            rfl rfl (by simp [show w j2 ≠ v from fun hEq ↦ hv_not₂ (hEq ▸ hw_S₂ j2)]) (hw_S₂ j2)
          obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub true z s1 hs1_sub hs1_0 rfl
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ (hEq ▸ hw_S₂ j2),
                  fun hEq ↦ hv_not₁ (hEq ▸ hz₁)⟩) (hall_w2 z hz₁)
          obtain ⟨s3, hs3_sub, hs3_0⟩ := consSub false (w 0) s2 hs2_sub hs2_0 rfl
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ (hEq ▸ hw_S₂ 0), hw02_ne,
                  fun hEq ↦ hv_not₂ (hEq ▸ hw_S₂ 0)⟩) (hall_w0 z hz₁)
          have hdisj : Disjoint SH (insert (w 0) (insert z (insert (w j2) {v}))) := by
            simp only [Set.disjoint_insert_right, Set.disjoint_singleton_right]
            exact ⟨fun hm ↦ hm.elim (fun hEq ↦ hw01_ne hEq)
                (fun hx ↦ Set.disjoint_left.mp hdisj₁₂ hx.1 (hw_S₂ 0)),
              fun hm ↦ hm.elim (fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ (hEq ▸ hw_S₂ j1))
                (fun hx ↦ hx.2 rfl),
              fun hm ↦ hm.elim (fun hEq ↦ hw12_ne hEq.symm)
                (fun hx ↦ Set.disjoint_left.mp hdisj₁₂ hx.1 (hw_S₂ j2)),
              fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ hw_S₂ j1)) (fun hx ↦ hv_not₁ hx.1)⟩
          exact ⟨glueSub u hur.le s3 hs3_sub hb_i (by omega) hdisj rfl hs3_0
            (by rw [altDirAt_of_even true (by omega)]; exact hu_w0)⟩
        · let j3 : Fin (m - 1 + 1) := ⟨3, by omega⟩
          let wt := castAlt (b₂ := false) (altDirAt_of_odd true (by decide)) rfl
            (dropAlt 3 (by omega) w)
          have hwt_sub : Set.range wt ⊆ S₂ \ {w 0, w j1, w j2} := fun x hx ↦ by
            rw [show wt = _ from rfl, range_castAlt] at hx
            refine ⟨by
              change x ∈ D.outNeighborSet v
              rw [← hwr]; exact range_dropAlt_subset 3 _ w hx, ?_⟩
            rintro (hEq | hEq | hEq)
            · exact notMem_range_dropAlt 3 (by omega) w (by simp) (hEq ▸ hx)
            · exact notMem_range_dropAlt 3 (by omega) w (by simp [j1]) (hEq ▸ hx)
            · exact notMem_range_dropAlt 3 (by omega) w (by simp [j2]) (hEq ▸ hx)
          have hwt0 : wt 0 = w j3 := by dsimp only [wt]; rw [castAlt_zero]; rfl
          obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true v wt hwt_sub hwt0 rfl
            (fun hm ↦ hv_not₂ hm.1) (hw_S₂ j3)
          obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false (w j2) s1 hs1_sub hs1_0 rfl
            (fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq ▸ hw_S₂ j2))
              (fun hx ↦ hx.2 (.inr (.inr rfl)))) (hw_S₂ j2)
          obtain ⟨s3, hs3_sub, hs3_0⟩ := consSub true z s2 hs2_sub hs2_0 rfl
            (by simp only [Set.mem_insert_iff, not_or]; refine ⟨?_, ?_, ?_⟩
                · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ (hEq ▸ hw_S₂ j2)
                · exact fun hEq ↦ hv_not₁ (hEq ▸ hz₁)
                · exact fun hx ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ hx.1) (hall_w2 z hz₁)
          obtain ⟨s4, hs4_sub, hs4_0⟩ := consSub false (w 0) s3 hs3_sub hs3_0 rfl
            (by simp only [Set.mem_insert_iff, not_or]; refine ⟨?_, hw02_ne, ?_, ?_⟩
                · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ (hEq ▸ hw_S₂ 0)
                · exact fun hEq ↦ hv_not₂ (hEq ▸ hw_S₂ 0)
                · exact fun hx ↦ hx.2 (.inl rfl)) (hall_w0 z hz₁)
          have hdisj : Disjoint SH
              (insert (w 0) (insert z (insert (w j2) (insert v (S₂ \ {w 0, w j1, w j2}))))) := by
            simp only [Set.disjoint_insert_right]
            exact ⟨fun hm ↦ hm.elim (fun hEq ↦ hw01_ne hEq)
                (fun hx ↦ Set.disjoint_left.mp hdisj₁₂ hx.1 (hw_S₂ 0)),
              fun hm ↦ hm.elim (fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hz₁ (hEq ▸ hw_S₂ j1))
                (fun hx ↦ hx.2 rfl),
              fun hm ↦ hm.elim (fun hEq ↦ hw12_ne hEq.symm)
                (fun hx ↦ Set.disjoint_left.mp hdisj₁₂ hx.1 (hw_S₂ j2)),
              fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ hw_S₂ j1)) (fun hx ↦ hv_not₁ hx.1),
              Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.2 (.inr (.inl rfl)),
                hdisj₁₂.mono Set.sdiff_subset Set.sdiff_subset⟩⟩
          exact ⟨glueSub u hur.le s4 hs4_sub hb_i (by omega) hdisj rfl hs4_0
            (by rw [altDirAt_of_even true (by omega)]; exact hu_w0)⟩
private lemma induce_inDegree_eq_ncard_inter {V : Type*} (D : Digraph V) {S : Set V} [Fintype S]
    (x : S) : (D.induce S).inDegree x = (S ∩ D.inNeighborSet x.val).ncard := by
  rw [inDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext z
  simp only [Set.mem_image, Subtype.exists, mem_inNeighborSet_iff, induce_adj,
    Set.mem_inter_iff]
  exact ⟨fun ⟨w, hwS, hw, heq⟩ ↦ heq ▸ ⟨hwS, hw⟩, fun ⟨hzS, hz⟩ ↦ ⟨z, hzS, hz, rfl⟩⟩
private lemma induce_outDegree_eq_ncard_inter {V : Type*} (D : Digraph V) {S : Set V} [Fintype S]
    (x : S) : (D.induce S).outDegree x = (S ∩ D.outNeighborSet x.val).ncard := by
  rw [outDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext z
  simp only [Set.mem_image, Subtype.exists, mem_outNeighborSet_iff, induce_adj,
    Set.mem_inter_iff]
  exact ⟨fun ⟨w, hwS, hw, heq⟩ ↦ heq ▸ ⟨hwS, hw⟩, fun ⟨hzS, hz⟩ ↦ ⟨z, hzS, hz, rfl⟩⟩
private lemma grunbaum_case1b {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hcard_V : Fintype.card V = n) (hD : D.IsTournament)
    (hnot_D : ¬ D.IsGrunbaumException)
    {v : V} [Fintype ↑(D.inNeighborSet v)] [Fintype ↑(D.outNeighborSet v)] {i m : ℕ}
    (hex₁ : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (hex₂ : (D.induce (D.outNeighborSet v)).IsGrunbaumException)
    (hi_nc : (D.inNeighborSet v).ncard = i) (hm_nc : (D.outNeighborSet v).ncard = m)
    (him_n : i + 1 + m = n) (him_le : i ≤ m) (hmin_in : ∀ x : V, i ≤ D.inDegree x)
    {k : ℕ} (hk : k + 1 = n) :
    (orientedPath k (altDirs true k)).ContainsCopy D := by
  classical
  let S₁ : Set V := D.inNeighborSet v; let S₂ : Set V := D.outNeighborSet v
  have hv_not₁ : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not₂ : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hdisj₁₂ : Disjoint S₁ S₂ := (neighborhood_in_out_disjoint hD v).2.2
  have hi_cases : i = 3 ∨ i = 5 ∨ i = 7 := by
    have hc := (card_subtype_eq_ncard (D.inNeighborSet v)).trans hi_nc
    rcases hex₁.card_eq with h | h | h <;> omega
  have hm_cases : m = 3 ∨ m = 5 ∨ m = 7 := by
    have hc := (card_subtype_eq_ncard (D.outNeighborSet v)).trans hm_nc
    rcases hex₂.card_eq with h | h | h <;> omega
  by_cases hm5 : 5 ≤ m
  · have hm_odd_57 : m = 5 ∨ m = 7 := by rcases hm_cases with rfl | rfl | rfl <;> omega
    have hi_odd : i % 2 ≠ 0 := by rcases hi_cases with rfl | rfl | rfl <;> omega
    obtain ⟨a, ha₂⟩ := Set.nonempty_of_ncard_ne_zero (by dsimp [S₂]; omega : S₂.ncard ≠ 0)
    let Sa : Set V := insert a S₁
    have ha_not₁ : a ∉ S₁ := fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm ha₂
    have hSa_card : Fintype.card Sa = i + 1 := by
      rw [card_subtype_eq_ncard, Set.ncard_insert_of_notMem ha_not₁, hi_nc]
    have hSa_not_exc : ¬ (D.induce Sa).IsGrunbaumException :=
      not_isGrunbaumException_of_even_card ⟨(i + 1) / 2, by omega⟩
    obtain ⟨u, hur⟩ := induceCopyOfIH ih hD Sa (k' := i) (by omega) (by omega) hSa_not_exc true
    let x_end := u (Fin.last i)
    have hx_ne_a : x_end ≠ a := fun hEq ↦ by
      let u' := takeAlt (i - 1) (by omega) u
      have hu'_S₁ : ∀ j : Fin (i - 1 + 1), u' j ∈ S₁ := fun j ↦ by
        have hm : u' j ∈ Sa := hur ▸ ⟨⟨j.val, by omega⟩, rfl⟩
        refine hm.resolve_left fun hja ↦ ?_
        exact absurd (congrArg Fin.val (u.injective (hja.trans hEq.symm))) (by simp; omega)
      let f_S₁ : (orientedPath (i - 1) (altDirs true (i - 1))).Copy (D.induce S₁) :=
        altCopyOfFun (fun j ↦ ⟨u' j, hu'_S₁ j⟩)
          (fun _ _ hj ↦ u'.injective (congrArg Subtype.val hj))
          (fun j ↦ by simpa [dirAdj] using altCopy_step u' j)
      exact hex₁.not_containsCopy_altDirs
        (by rw [card_subtype_eq_ncard, hi_nc]; omega) true ⟨f_S₁⟩
    have hx_end₁ : x_end ∈ S₁ := (show x_end ∈ Sa from hur ▸ ⟨_, rfl⟩).resolve_left hx_ne_a
    have hdeg_x_S₁ : 2 * (S₁ ∩ D.inNeighborSet x_end).ncard + 1 = i := by
      have hdeg := hex₁.two_mul_inDegree_add_one ⟨x_end, hx_end₁⟩
      rwa [card_subtype_eq_ncard, hi_nc, induce_inDegree_eq_ncard_inter] at hdeg
    have hsub_in : D.inNeighborSet x_end ⊆
        (S₁ ∩ D.inNeighborSet x_end) ∪ (S₂ ∩ D.inNeighborSet x_end) := fun z hz ↦ by
      have hzv : z ≠ v := fun hEq ↦ hD.isOriented hx_end₁ (hEq ▸ hz)
      exact (hD.adj_or_adj hzv).elim (fun h ↦ .inl ⟨h, hz⟩) (fun h ↦ .inr ⟨h, hz⟩)
    have hin_le : i ≤ (S₁ ∩ D.inNeighborSet x_end).ncard + (S₂ ∩ D.inNeighborSet x_end).ncard :=
      (hmin_in x_end).trans <| (inDegree_eq_ncard D x_end).le.trans <|
        (Set.ncard_le_ncard hsub_in).trans (Set.ncard_union_le _ _)
    have hin_S₂_diff : ((S₂ ∩ D.inNeighborSet x_end) \ {a}).ncard ≠ 0 := by
      have hle := (Set.ncard_le_ncard (show S₂ ∩ D.inNeighborSet x_end ⊆
          insert a ((S₂ ∩ D.inNeighborSet x_end) \ {a}) from fun z hz ↦
            by_cases (fun h : z = a ↦ .inl h) (fun h ↦ .inr ⟨hz, h⟩))).trans
        (Set.ncard_insert_le a _)
      rcases hi_cases with rfl | rfl | rfl <;> omega
    obtain ⟨b_v, ⟨hb₂, hbx⟩, hba_ne⟩ := Set.nonempty_of_ncard_ne_zero hin_S₂_diff
    have hdeg_b_S₂ : 2 * (S₂ ∩ D.outNeighborSet b_v).ncard + 1 = m := by
      have hdeg := hex₂.two_mul_outDegree_add_one ⟨b_v, hb₂⟩
      rwa [card_subtype_eq_ncard, hm_nc, induce_outDegree_eq_ncard_inter] at hdeg
    have hout_b_diff : ((S₂ ∩ D.outNeighborSet b_v) \ {a}).ncard ≠ 0 := by
      have hle := (Set.ncard_le_ncard (show S₂ ∩ D.outNeighborSet b_v ⊆
          insert a ((S₂ ∩ D.outNeighborSet b_v) \ {a}) from fun z hz ↦
            by_cases (fun h : z = a ↦ .inl h) (fun h ↦ .inr ⟨hz, h⟩))).trans
        (Set.ncard_insert_le a _)
      rcases hm_odd_57 with rfl | rfl <;> omega
    obtain ⟨c_v, ⟨hc₂, hbc⟩, hca_ne⟩ := Set.nonempty_of_ncard_ne_zero hout_b_diff
    have hbc_ne : b_v ≠ c_v := hD.isLoopless.ne_of_adj hbc
    let R : Set V := ((S₂ \ {a}) \ {b_v}) \ {c_v}
    have hR_nc : R.ncard = m - 3 := by
      dsimp only [R]
      rw [Set.ncard_sdiff_singleton_of_mem
        (⟨⟨hc₂, hca_ne⟩, hbc_ne.symm⟩ : c_v ∈ (S₂ \ {a}) \ {b_v}),
        Set.ncard_sdiff_singleton_of_mem (⟨hb₂, hba_ne⟩ : b_v ∈ S₂ \ {a}),
        Set.ncard_sdiff_singleton_of_mem ha₂, hm_nc]; omega
    have hR_card : Fintype.card R = m - 3 := (card_subtype_eq_ncard R).trans hR_nc
    have hR_not_exc : ¬ (D.induce R).IsGrunbaumException :=
      not_isGrunbaumException_of_even_card
        ⟨(m - 3) / 2, by rcases hm_odd_57 with rfl | rfl <;> omega⟩
    obtain ⟨q, hqr⟩ := induceCopyOfIH ih hD R (k' := m - 4)
      (by rcases hm_odd_57 with rfl | rfl <;> omega) (by omega) hR_not_exc false
    have hq0_R : q 0 ∈ R := hqr ▸ ⟨0, rfl⟩
    obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true v q hqr.le rfl rfl
      (fun hm ↦ hv_not₂ hm.1.1.1) hq0_R.1.1.1
    obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false c_v s1 hs1_sub hs1_0 rfl
      (fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq ▸ hc₂)) (fun hz ↦ hz.2 rfl)) hc₂
    obtain ⟨s3, hs3_sub, hs3_0⟩ := consSub true b_v s2 hs2_sub hs2_0 rfl
      (by simp only [Set.mem_insert_iff, not_or]; refine ⟨hbc_ne, ?_, ?_⟩
          · exact fun hEq ↦ hv_not₂ (hEq ▸ hb₂)
          · exact fun hz ↦ hz.1.2 rfl) hbc
    have hdisj : Disjoint Sa (insert b_v (insert c_v (insert v R))) := by
      simp only [Set.disjoint_insert_right]
      exact ⟨fun hm ↦ hm.elim hba_ne (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz hb₂),
        fun hm ↦ hm.elim hca_ne (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz hc₂),
        fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq ▸ ha₂)) hv_not₁,
        Set.disjoint_insert_left.mpr ⟨fun hm ↦ hm.1.1.2 rfl,
          hdisj₁₂.mono le_rfl (Set.sdiff_subset.trans
            (Set.sdiff_subset.trans Set.sdiff_subset))⟩⟩
    exact ⟨glueSub u hur.le s3 hs3_sub (altDirAt_of_even true (by omega)).symm
      (by rcases hm_odd_57 with rfl | rfl <;> omega) hdisj rfl hs3_0
      (by rw [altDirAt_of_odd true hi_odd]; exact hbx)⟩
  · have hm3 : m = 3 := by rcases hm_cases with rfl | rfl | rfl <;> omega
    have hi3 : i = 3 := by rcases hi_cases with rfl | rfl | rfl <;> omega
    subst hm3 hi3
    have hn7 : n = 7 := by omega
    have hk6 : k = 6 := by omega
    subst hn7 hk6
    have hc1 : Fintype.card ↑(D.inNeighborSet v) = 3 := (card_subtype_eq_ncard _).trans hi_nc
    have hc2 : Fintype.card ↑(D.outNeighborSet v) = 3 := (card_subtype_eq_ncard _).trans hm_nc
    rw [isGrunbaumException_iff] at hex₁ hex₂
    obtain ⟨_, ⟨φ₁⟩⟩ := hex₁.resolve_right (by omega)
    obtain ⟨_, ⟨φ₂⟩⟩ := hex₂.resolve_right (by omega)
    rcases hD.containsCopy_altDirs_or_iso_paleyTournamentSeven hcard_V (fun x ↦ hmin_in x) φ₁ φ₂
      with hc | hφ
    · exact hc
    · exact (hnot_D (isGrunbaumException_iff.mpr (.inr (.inr ⟨hcard_V, hφ⟩)))).elim
private lemma grunbaum_case2a {V : Type u} [Finite V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hD : D.IsTournament)
    {v : V} {i m : ℕ} (hi1 : 1 ≤ i) (hm2 : 2 ≤ m) (him_n : i + 1 + m = n)
    (hi_nc : (D.inNeighborSet v).ncard = i) (hm_nc : (D.outNeighborSet v).ncard = m)
    {b : Bool} (hb : b = decide ((i - 1) % 2 = 0))
    (u : (orientedPath (i - 1) (altDirs b (i - 1))).Copy D)
    (hur : Set.range u = D.inNeighborSet v)
    (hout_u : ∃ w ∈ D.outNeighborSet v, D.Adj (u (Fin.last (i - 1))) w)
    {k : ℕ} (hk : k + 1 = n) :
    (orientedPath k (altDirs b k)).ContainsCopy D := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let S₁ : Set V := D.inNeighborSet v; let S₂ : Set V := D.outNeighborSet v
  have hv_not₁ : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not₂ : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hdisj₁₂ : Disjoint S₁ S₂ := (neighborhood_in_out_disjoint hD v).2.2
  have hb_i1 : altDirAt b (i - 1) = true := by
    subst hb; rcases Nat.mod_two_eq_zero_or_one (i - 1) with h | h <;> simp [altDirAt, h]
  have hb_shift : ∀ d : ℕ, altDirAt b (i - 1 + d) = altDirAt true d := fun d ↦ by
    rw [altDirAt_add, hb_i1]
  let u_last := u (Fin.last (i - 1))
  have hu_S₁ : ∀ j : Fin (i - 1 + 1), u j ∈ S₁ := fun j ↦ by
    change u j ∈ D.inNeighborSet v; rw [← hur]; exact ⟨j, rfl⟩
  let T₂ := D.induce S₂
  have hT₂ : T₂.IsTournament := hD.induce S₂
  let N_out : Finset S₂ := Finset.univ.filter fun w : S₂ ↦ D.Adj u_last w.val
  have hN_ne : N_out.Nonempty := by
    obtain ⟨w, hw₂, huw⟩ := hout_u
    exact ⟨⟨w, hw₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
  let scCount : S₂ → ℕ := fun w ↦ {x : S₂ | T₂.toSCC x ≤ T₂.toSCC w}.ncard
  obtain ⟨w_end, hw_end_N, hw_max⟩ := Finset.exists_max_image N_out scCount hN_ne
  have hu_wend : D.Adj u_last w_end.val := (Finset.mem_filter.mp hw_end_N).2
  have hgt_prop : ∀ x : S₂, ¬ T₂.toSCC x ≤ T₂.toSCC w_end →
      D.Adj w_end.val x.val ∧ D.Adj x.val u_last := fun x hnot_le ↦ by
    have hlt : T₂.toSCC w_end < T₂.toSCC x :=
      lt_of_le_not_ge ((hT₂.scc_le_total _ _).resolve_right hnot_le) hnot_le
    have hadj1 : D.Adj w_end.val x.val := induce_adj.mp
      (hT₂.adj_of_toSCC_lt hlt (SCC.mem_carrier_self T₂ w_end) (SCC.mem_carrier_self T₂ x))
    have hnot_uw : ¬ D.Adj u_last x.val := fun hux ↦ by
      have hx_N : x ∈ N_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩
      have hss : {y : S₂ | T₂.toSCC y ≤ T₂.toSCC w_end} ⊂
          {y : S₂ | T₂.toSCC y ≤ T₂.toSCC x} :=
        ⟨fun y hy ↦ show T₂.toSCC y ≤ T₂.toSCC x from le_trans hy hlt.le,
          fun hsub ↦ hnot_le (hsub (show T₂.toSCC x ≤ T₂.toSCC x from le_rfl))⟩
      exact absurd (Set.ncard_lt_ncard hss) (not_lt.mpr (hw_max x hx_N))
    exact ⟨hadj1, (hD.adj_or_adj fun hEq ↦
      Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq.symm ▸ x.property)).resolve_right hnot_uw⟩
  obtain ⟨k_L, L, hk_L, hL_last, hL_mem⟩ :=
    hT₂.exists_copy_directedPath_initial_sccs (T₂.toSCC w_end) (SCC.mem_carrier_self T₂ w_end)
  let R : Set V := S₂ \ {w_end.val}
  have hR_nc : R.ncard = m - 1 := by rw [Set.ncard_sdiff_singleton_of_mem w_end.property, hm_nc]
  by_cases hex_R : (D.induce R).IsGrunbaumException
  · have hm_cases : m = 4 ∨ m = 6 ∨ m = 8 := by
      have hc : Fintype.card R = m - 1 := (card_subtype_eq_ncard R).trans hR_nc
      rcases hex_R.card_eq with h | h | h <;> omega
    by_cases hkL_pos : 1 ≤ k_L
    · let idx_prev : Fin k_L := ⟨k_L - 1, by omega⟩
      have hsucc_last : idx_prev.succ = Fin.last k_L := Fin.ext (by simp [idx_prev]; omega)
      have hadj_L : T₂.Adj (L idx_prev.castSucc) w_end := by
        rw [← hL_last, ← hsucc_last]
        exact L.map_adj ((orientedPath_adj k_L _ _ _).mpr (.inl ⟨idx_prev.isLt, by simp, rfl⟩))
      let z₁ := (L idx_prev.castSucc).val
      have hz₁_ne : z₁ ≠ w_end.val := fun hEq ↦ by
        have hinj := L.injective ((Subtype.ext hEq).trans hL_last.symm)
        exact absurd (congrArg Fin.val hinj) (by simp [idx_prev]; omega)
      have hz₁_R : z₁ ∈ R := ⟨(L idx_prev.castSucc).property, hz₁_ne⟩
      obtain ⟨q, hqr, hq0⟩ := hex_R.exists_copy_altDirs_insert_source_induce (R := R)
        hD (fun hm ↦ hv_not₂ hm.1) (fun _ hy ↦ hy.1) hR_nc true hz₁_R
      obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub false w_end.val q hqr.le hq0 rfl
        (fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq ▸ w_end.property)) (fun hz ↦ hz.2 rfl))
        (induce_adj.mp hadj_L)
      have hdisj : Disjoint S₁ (insert w_end.val (insert v R)) := by
        simp only [Set.disjoint_insert_right]
        exact ⟨fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm w_end.property, hv_not₁,
          hdisj₁₂.mono le_rfl Set.sdiff_subset⟩
      exact ⟨glueSub u hur.le s1 hs1_sub
        (by rw [show i - 1 + 1 = i - 1 + 1 from rfl, hb_shift 1]; rfl)
        (by rcases hm_cases with rfl | rfl | rfl <;> omega) hdisj rfl hs1_0
        (by rw [hb_i1]; exact hu_wend)⟩
    · have hkL0 : k_L = 0 := by omega
      subst hkL0
      let u₀ := w_end.val
      have hR_props : ∀ x ∈ R, D.Adj u₀ x ∧ D.Adj x u_last := fun x hx ↦ by
        refine hgt_prop ⟨x, hx.1⟩ fun hle ↦ hx.2 ?_
        obtain ⟨j, hj⟩ := (hL_mem ⟨x, hx.1⟩).mpr hle
        have hj0 : j = Fin.last 0 := Fin.ext (by omega)
        exact congrArg Subtype.val (hj.symm.trans (hj0 ▸ hL_last))
      have mk_tail : ∀ a ∈ R,
          ∃ q : (orientedPath (m - 2) (altDirs false (m - 2))).Copy D,
            Set.range q ⊆ insert u_last (R \ {a}) ∧ q 0 ∈ R \ {a} := fun a ha ↦ by
        let Ra : Set V := R \ {a}
        have hRa_nc : Ra.ncard = m - 2 := by rw [Set.ncard_sdiff_singleton_of_mem ha, hR_nc]; omega
        have hRa_not_exc : ¬ (D.induce Ra).IsGrunbaumException :=
          not_isGrunbaumException_of_even_card ⟨(m - 2) / 2, by
            rw [card_subtype_eq_ncard, hRa_nc]; rcases hm_cases with rfl | rfl | rfl <;> omega⟩
        obtain ⟨g, hgr⟩ := induceCopyOfIH ih hD Ra (k' := m - 3)
          (by rw [card_subtype_eq_ncard, hRa_nc]; rcases hm_cases with rfl | rfl | rfl <;> omega)
          (by rw [card_subtype_eq_ncard, hRa_nc]; omega) hRa_not_exc false
        have hg0_Ra : g 0 ∈ Ra := hgr ▸ ⟨0, rfl⟩
        have hgl_R : g (Fin.last (m - 3)) ∈ R := (show _ ∈ Ra from hgr ▸ ⟨_, rfl⟩).1
        obtain ⟨q, hq_sub, hq0, -⟩ := snocSub g hgr.le rfl u_last
          (fun hm ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) hm.1.1)
          (by rw [altDirAt_of_odd false (by rcases hm_cases with rfl | rfl | rfl <;> omega)]
              exact (hR_props _ hgl_R).2)
        exact ⟨castAlt rfl (by rcases hm_cases with rfl | rfl | rfl <;> omega) q,
          by rw [range_castAlt]; exact hq_sub, by rw [castAlt_zero, hq0]; exact hg0_Ra⟩
      by_cases hi_eq1 : i = 1
      · subst hi_eq1
        have hb_true : b = true := by subst hb; rfl
        subst hb_true
        obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero
          (by rcases hm_cases with rfl | rfl | rfl <;> omega : R.ncard ≠ 0)
        obtain ⟨q, hq_sub, hq0_Ra⟩ := mk_tail a ha
        obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true u₀ q hq_sub rfl rfl
          (fun hm ↦ hm.elim (fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _)
              (hEq ▸ (show u₀ ∈ S₂ from w_end.property)))
            (fun hz ↦ hz.1.2 rfl)) (hR_props _ hq0_Ra.1).1
        obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false a s1 hs1_sub hs1_0 rfl
          (by simp only [Set.mem_insert_iff, not_or]; refine ⟨ha.2, ?_, fun hz ↦ hz.2 rfl⟩
              exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq ▸ ha.1))
          (hR_props a ha).1
        obtain ⟨s3, _, _⟩ := consSub true v s2 hs2_sub hs2_0 rfl
          (by simp only [Set.mem_insert_iff, not_or]
              exact ⟨fun hEq ↦ hv_not₂ (hEq ▸ ha.1),
                fun hEq ↦ hv_not₂ (hEq.symm ▸ (w_end.property : u₀ ∈ S₂)),
                fun hEq ↦ hv_not₁ (hEq ▸ hu_S₁ _), fun hz ↦ hv_not₂ hz.1.1⟩) ha.1
        exact ⟨castAlt rfl (by rcases hm_cases with rfl | rfl | rfl <;> omega) s3⟩
      · have hi2 : 2 ≤ i := by omega
        let j_prev : Fin (i - 1 + 1) := ⟨i - 2, by omega⟩
        let u_prev := u j_prev
        have hprev_ne_last : u_prev ≠ u_last := u.injective.ne fun h ↦ by
          have hv := congrArg Fin.val h; simp [j_prev] at hv; omega
        by_cases hex_a : ∃ a ∈ R, D.Adj u_prev a
        · obtain ⟨a, ha, hprev_a⟩ := hex_a
          obtain ⟨q, hq_sub, hq0_Ra⟩ := mk_tail a ha
          obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true u₀ q hq_sub rfl rfl
            (fun hm ↦ hm.elim
              (fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq ▸
                  (show u₀ ∈ S₂ from w_end.property)))
              (fun hz ↦ hz.1.2 rfl)) (hR_props _ hq0_Ra.1).1
          obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false a s1 hs1_sub hs1_0 rfl
            (by simp only [Set.mem_insert_iff, not_or]; refine ⟨ha.2, ?_, fun hz ↦ hz.2 rfl⟩
                exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq ▸ ha.1))
            (hR_props a ha).1
          have hex_pref : ∃ p : (orientedPath (i - 1) (altDirs b (i - 1))).Copy D,
              Set.range p ⊆ insert v (S₁ \ {u_last}) ∧ p (Fin.last (i - 1)) = u_prev := by
            by_cases hi_eq2 : i = 2
            · subst hi_eq2
              have hb_f : b = false := by subst hb; rfl
              subst hb_f
              let sv := singletonAlt D false v
              obtain ⟨p, hp_sub, -, hp_last⟩ := snocSub sv (range_singletonAlt D false v).le rfl
                u_prev (by simp [show u_prev ≠ v from fun hEq ↦
                  hv_not₁ (by simpa [← hEq] using hu_S₁ j_prev)])
                (hu_S₁ j_prev)
              refine ⟨p, hp_sub.trans fun z hz ↦ ?_, hp_last⟩
              rcases hz with rfl | hzv
              · exact .inr ⟨hu_S₁ j_prev, hprev_ne_last⟩
              · exact .inl (Set.mem_singleton_iff.mp hzv)
            · let tp := takeAlt (i - 3) (by omega) u
              have htp_sub : Set.range tp ⊆ S₁ \ {u_prev, u_last} := fun z hz ↦ by
                refine ⟨?_, ?_⟩
                · change z ∈ D.inNeighborSet v; rw [← hur]; exact range_takeAlt_subset _ _ u hz
                rintro (hEq | hEq)
                · exact notMem_range_takeAlt (i - 3) (by omega) u (by simp [j_prev]; omega)
                    (hEq ▸ hz)
                · exact notMem_range_takeAlt (i - 3) (by omega) u (by simp; omega) (hEq ▸ hz)
              have hb_i3 : altDirAt b (i - 3) = true := by
                have h := hb_i1
                rw [show i - 1 = (i - 3) + 2 by omega, altDirAt_add] at h
                simpa [altDirAt] using h
              obtain ⟨p1, hp1_sub, -, hp1_last⟩ := snocSub tp htp_sub rfl v
                (fun hm ↦ hv_not₁ hm.1)
                (by rw [hb_i3]; exact hu_S₁ ⟨i - 3, by omega⟩)
              have hb_i2 : altDirAt b (i - 3 + 1) = false := by rw [altDirAt_add, hb_i3]; rfl
              obtain ⟨p2, hp2_sub, -, hp2_last⟩ := snocSub p1 hp1_sub hp1_last u_prev
                (fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq ▸ hu_S₁ j_prev))
                  (fun hz ↦ hz.2 (.inl rfl)))
                (by rw [hb_i2]; exact hu_S₁ j_prev)
              refine ⟨castAlt rfl (by omega) p2, fun z hz ↦ ?_,
                by rw [castAlt_last]; exact hp2_last⟩
              rw [range_castAlt] at hz
              rcases hp2_sub hz with rfl | hzv | hz_tp
              · exact .inr ⟨hu_S₁ j_prev, hprev_ne_last⟩
              · exact .inl hzv
              · exact .inr ⟨hz_tp.1, fun hEq ↦ hz_tp.2 (.inr hEq)⟩
          obtain ⟨p, hp_sub, hp_last⟩ := hex_pref
          have hdisj : Disjoint (insert v (S₁ \ {u_last}))
              (insert a (insert u₀ (insert u_last (R \ {a})))) := by
            simp only [Set.disjoint_insert_right]
            exact ⟨fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ ha.1))
                (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz.1 ha.1),
              fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq.symm ▸ w_end.property))
                (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hz.1 w_end.property),
              fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq.symm ▸ hu_S₁ _)) (fun hz ↦ hz.2 rfl),
              Set.disjoint_insert_left.mpr ⟨fun hm ↦ hv_not₂ hm.1.1,
                hdisj₁₂.mono Set.sdiff_subset (Set.sdiff_subset.trans Set.sdiff_subset)⟩⟩
          exact ⟨glueSub p hp_sub s2 hs2_sub (by rw [hb_shift 1]; rfl)
            (by rcases hm_cases with rfl | rfl | rfl <;> omega) hdisj hp_last hs2_0
            (by rw [hb_i1]; exact hprev_a)⟩
        · have hall_prev : ∀ a ∈ R, D.Adj a u_prev := fun a ha ↦ by
            push Not at hex_a
            exact (hD.adj_or_adj fun hEq ↦
              Set.disjoint_left.mp hdisj₁₂ (hu_S₁ j_prev) (by simpa [hEq] using ha.1)).resolve_right
              (hex_a a ha)
          obtain ⟨a, b_v, c_v, hab, hbc, hca⟩ := hex_R.exists_cyclic_triangle
          have hab_ne : a.val ≠ b_v.val := hD.isLoopless.ne_of_adj (induce_adj.mp hab)
          have hbc_ne : b_v.val ≠ c_v.val := hD.isLoopless.ne_of_adj (induce_adj.mp hbc)
          have hca_ne : c_v.val ≠ a.val := hD.isLoopless.ne_of_adj (induce_adj.mp hca)
          let Q : Set V := ((S₂ \ {a.val}) \ {b_v.val}) \ {c_v.val}
          have hQ_nc : Q.ncard = m - 3 := by
            dsimp only [Q]
            rw [Set.ncard_sdiff_singleton_of_mem
                (⟨⟨c_v.property.1, hca_ne⟩, hbc_ne.symm⟩ : c_v.val ∈ (S₂ \ {a.val}) \ {b_v.val}),
              Set.ncard_sdiff_singleton_of_mem
                  (⟨b_v.property.1, hab_ne.symm⟩ : b_v.val ∈ S₂ \ {a.val}),
              Set.ncard_sdiff_singleton_of_mem a.property.1, hm_nc]; omega
          have hu₀_Q : u₀ ∈ Q :=
              ⟨⟨⟨w_end.property, Ne.symm a.property.2⟩, Ne.symm b_v.property.2⟩, Ne.symm
                  c_v.property.2⟩
          have hQ_not_exc : ¬ (D.induce Q).IsGrunbaumException :=
            not_induce_exception_of_source hD hu₀_Q fun z hz hne ↦
              (hR_props z ⟨hz.1.1.1, hne⟩).1
          obtain ⟨q, hqr⟩ := induceCopyOfIH ih hD Q (k' := m - 4)
            (by rw [card_subtype_eq_ncard, hQ_nc]; rcases hm_cases with rfl | rfl | rfl <;> omega)
            (by rw [card_subtype_eq_ncard, hQ_nc]; omega) hQ_not_exc false
          have hq0_Q : q 0 ∈ Q := hqr ▸ ⟨0, rfl⟩
          obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true v q hqr.le rfl rfl
            (fun hm ↦ hv_not₂ hm.1.1.1) hq0_Q.1.1.1
          obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false c_v.val s1 hs1_sub hs1_0 rfl
            (fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq ▸ c_v.property.1))
                (fun hz ↦ hz.2 rfl)) c_v.property.1
          obtain ⟨s3, hs3_sub, hs3_0⟩ := consSub true b_v.val s2 hs2_sub hs2_0 rfl
            (by simp only [Set.mem_insert_iff, not_or]; refine ⟨hbc_ne, ?_, fun hz ↦ hz.1.2 rfl⟩
                exact fun hEq ↦ hv_not₂ (hEq ▸ b_v.property.1)) (induce_adj.mp hbc)
          obtain ⟨s4, hs4_sub, hs4_0⟩ := consSub false u_last s3 hs3_sub hs3_0 rfl
            (by simp only [Set.mem_insert_iff, not_or]; refine ⟨?_, ?_, ?_, ?_⟩
                · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq ▸ b_v.property.1)
                · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq ▸ c_v.property.1)
                · exact fun hEq ↦ hv_not₁ (hEq ▸ hu_S₁ _)
                · exact fun hz ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) hz.1.1.1)
            (hR_props b_v.val b_v.property).2
          obtain ⟨s5, hs5_sub, hs5_0⟩ := consSub true a.val s4 hs4_sub hs4_0 rfl
            (by simp only [Set.mem_insert_iff, not_or]
                refine ⟨?_, hab_ne, hca_ne.symm, ?_, fun hz ↦ hz.1.1.2 rfl⟩
                · exact fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (hu_S₁ _) (hEq.symm ▸ a.property.1)
                · exact fun hEq ↦ hv_not₂ (hEq ▸ a.property.1))
            (hR_props a.val a.property).2
          let pref := takeAlt (i - 2) (by omega) u
          have hpref_sub : Set.range pref ⊆ S₁ \ {u_last} := fun z hz ↦
            ⟨by change z ∈ D.inNeighborSet v; rw [← hur]; exact range_takeAlt_subset _ _ u hz,
              fun hEq ↦ notMem_range_takeAlt (i - 2) (by omega) u (by simp; omega) (hEq ▸ hz)⟩
          have hdisj : Disjoint (S₁ \ {u_last})
              (insert a.val (insert u_last (insert b_v.val (insert c_v.val (insert v Q))))) := by
            simp only [Set.disjoint_insert_right]
            exact ⟨fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm.1 a.property.1, fun hm ↦ hm.2 rfl,
              fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm.1 b_v.property.1,
              fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm.1 c_v.property.1,
              fun hm ↦ hv_not₁ hm.1,
              hdisj₁₂.mono Set.sdiff_subset
                (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset))⟩
          have hb_i2 : altDirAt b (i - 2) = false := by
            have h := hb_i1
            rw [show i - 1 = (i - 2) + 1 by omega, altDirAt_add] at h
            cases hd : altDirAt b (i - 2)
            · rfl
            · rw [hd] at h; simp [altDirAt] at h
          exact ⟨glueSub pref hpref_sub s5 hs5_sub
            (by rw [show i - 2 + 1 = i - 1 by omega, hb_i1])
            (by rcases hm_cases with rfl | rfl | rfl <;> omega) hdisj rfl hs5_0
            (by rw [hb_i2]; exact hall_prev a.val a.property)⟩
  · obtain ⟨q, hqr⟩ := induceCopyOfIH ih hD R (k' := m - 2)
      (by rw [card_subtype_eq_ncard, hR_nc]; omega)
      (by rw [card_subtype_eq_ncard, hR_nc]; omega) hex_R false
    have hq0_R : q 0 ∈ R := hqr ▸ ⟨0, rfl⟩
    obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub true v q hqr.le rfl rfl
      (fun hm ↦ hv_not₂ hm.1) hq0_R.1
    obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub false w_end.val s1 hs1_sub hs1_0 rfl
      (fun hm ↦ hm.elim (fun hEq ↦ hv_not₂ (hEq ▸ w_end.property))
          (fun hz ↦ hz.2 rfl)) w_end.property
    have hdisj : Disjoint S₁ (insert w_end.val (insert v R)) := by
      simp only [Set.disjoint_insert_right]
      exact ⟨fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hm w_end.property, hv_not₁,
        hdisj₁₂.mono le_rfl Set.sdiff_subset⟩
    exact ⟨glueSub u hur.le s2 hs2_sub (by rw [hb_shift 1]; rfl) (by omega) hdisj rfl hs2_0
      (by rw [hb_i1]; exact hu_wend)⟩
private lemma sinkCopyNe {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hD : D.IsTournament) {v : V} (hv : D.outDegree v = 0)
    {k : ℕ} (hk : k + 1 = Fintype.card V) (hle : Fintype.card V ≤ n) (hk2 : 2 ≤ k)
    (b : Bool) : ∃ f : (orientedPath k (altDirs b k)).Copy D, f 0 ≠ v := by
  have hv_rev : D.reverse.inDegree v = 0 := by simpa [inDegree_reverse] using hv
  obtain ⟨g, hg0⟩ := sourceCopyNe ih (isTournament_reverse_iff.mpr hD) hv_rev hk hle hk2 (!b)
  refine ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, g.injective⟩, hg0⟩
  have hrev : (orientedPath k (altDirs (!b) k)).Adj j i := by
    rw [← reverse_adj, orientedPath_altDirs_reverse, Bool.not_not]; exact hij
  exact g.map_adj hrev
private lemma grunbaum_case2b {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hcard_V : Fintype.card V = n) (hD : D.IsTournament)
    (hnot_D : ¬ D.IsGrunbaumException) {v : V} {i m : ℕ}
    (hi_nc : (D.inNeighborSet v).ncard = i) (hm_nc : (D.outNeighborSet v).ncard = m)
    (hi1 : 1 ≤ i) (hm2 : 2 ≤ m) (him_n : i + 1 + m = n) (him_le : i ≤ m)
    (hn5 : 5 ≤ n) (hmin_in : ∀ x : V, i ≤ D.inDegree x) (hmax_in : ∀ x : V, D.inDegree x ≤ m)
    {u_last : V} (hu_S₁ : u_last ∈ D.inNeighborSet v)
    (hall_u : ∀ w ∈ D.outNeighborSet v, D.Adj w u_last)
    {k : ℕ} (hk : k + 1 = n) (b : Bool) :
    (orientedPath k (altDirs b k)).ContainsCopy D := by
  classical
  let S₁ : Set V := D.inNeighborSet v; let S₂ : Set V := D.outNeighborSet v
  have hv_not₁ : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not₂ : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hdisj₁₂ : Disjoint S₁ S₂ := (neighborhood_in_out_disjoint hD v).2.2
  rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | hi3
  · have hm3 : 3 ≤ m := by omega
    let R : Set V := insert u_last S₂
    have hu_not₂ : u_last ∉ S₂ := fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hu_S₁ hm
    have hR_card : Fintype.card R = m + 1 := by
      rw [card_subtype_eq_ncard, Set.ncard_insert_of_notMem hu_not₂, hm_nc]
    have hu_out0 : (D.induce R).outDegree ⟨u_last, Set.mem_insert u_last S₂⟩ = 0 :=
      induce_outDegree_eq_zero hD.isLoopless fun y hne ↦
        hD.isOriented (hall_u y.val (y.property.resolve_left (Subtype.coe_ne_coe.mpr hne)))
    obtain ⟨p₀, hp₀_ne⟩ := sinkCopyNe ih (hD.induce R) hu_out0
      (k := m) (by omega) (by omega) (by omega) false
    let p := liftInduce R p₀
    have hpr : Set.range p = R := range_liftInduce_eq R (by omega) p₀
    have hp0_S₂ : p 0 ∈ S₂ := (p₀ 0).property.resolve_left (Subtype.coe_ne_coe.mpr hp₀_ne)
    have hv_notR : v ∉ R := fun hm ↦ hm.elim (fun hEq ↦ hv_not₁ (hEq ▸ hu_S₁)) hv_not₂
    obtain ⟨s, -, -⟩ := consSub true v p hpr.le rfl rfl hv_notR hp0_S₂
    exact (hD.containsCopy_altDirs_iff_altDirs true b k).mp ⟨castAlt rfl (by omega) s⟩
  · have hm_ne2 : m ≠ 2 := by
      intro hm2_eq; subst hm2_eq
      have hn5 : Fintype.card V = 5 := by omega
      have hbal : D.IsBalanced := fun y ↦ by
        have h1 := hmin_in y; have h2 := hmax_in y; have h3 := hD.outDegree_add_inDegree y; omega
      exact hnot_D (isGrunbaumException_iff.mpr (.inr (.inl ⟨hn5, hD, hbal⟩)))
    have hm3 : 3 ≤ m := by omega
    have hdiff_ne : (S₁ \ {u_last}).ncard ≠ 0 := by
      rw [Set.ncard_sdiff_singleton_of_mem hu_S₁, hi_nc]; omega
    obtain ⟨x, hx₁, hx_ne_u⟩ := Set.nonempty_of_ncard_ne_zero hdiff_ne
    have hx_not₂ : x ∉ S₂ := fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hx₁ hm
    have hx_sub : D.inNeighborSet x ⊆ (S₁ \ {x}) ∪ (S₂ ∩ D.inNeighborSet x) := fun z hz ↦ by
      have hzx : z ≠ x := hD.isLoopless.ne_of_adj hz
      have hzv : z ≠ v := fun hEq ↦ hD.isOriented hx₁ (hEq ▸ hz)
      exact (hD.adj_or_adj hzv).elim (fun h ↦ .inl ⟨h, hzx⟩) (fun h ↦ .inr ⟨h, hz⟩)
    have hS1x_nc : (S₁ \ {x}).ncard = 1 := by rw [Set.ncard_sdiff_singleton_of_mem hx₁, hi_nc]
    have hin_S2x : (S₂ ∩ D.inNeighborSet x).ncard ≠ 0 := by
      have hle := (hmin_in x).trans <| (inDegree_eq_ncard D x).le.trans <|
        (Set.ncard_le_ncard hx_sub).trans (Set.ncard_union_le _ _)
      omega
    obtain ⟨w₂, hw₂, hw₂x⟩ := Set.nonempty_of_ncard_ne_zero hin_S2x
    let B₂ : Set V := insert v (S₂ \ {w₂})
    have hB₂_card : Fintype.card B₂ = m := by
      rw [card_subtype_eq_ncard,
        Set.ncard_insert_of_notMem (fun (hm : v ∈ S₂ \ {w₂}) ↦ hv_not₂ hm.1),
        Set.ncard_sdiff_singleton_of_mem hw₂, hm_nc]; omega
    have hv_in0 : (D.induce B₂).inDegree ⟨v, Set.mem_insert v _⟩ = 0 :=
      induce_inDegree_eq_zero hD.isLoopless fun y hne ↦
        hD.isOriented (y.property.resolve_left (Subtype.coe_ne_coe.mpr hne)).1
    obtain ⟨p₀, hp₀_ne⟩ := sourceCopyNe ih (hD.induce B₂) hv_in0
      (k := m - 1) (by omega) (by omega) (by omega) true
    let p := liftInduce B₂ p₀
    have hpr : Set.range p = B₂ := range_liftInduce_eq B₂ (by omega) p₀
    have hp0_S₂ : p 0 ∈ S₂ \ {w₂} := (p₀ 0).property.resolve_left (Subtype.coe_ne_coe.mpr hp₀_ne)
    have hu_notB₂ : u_last ∉ B₂ := fun hm ↦
      hm.elim (fun hEq ↦ hv_not₁ (hEq ▸ hu_S₁)) (fun hz ↦ Set.disjoint_left.mp hdisj₁₂ hu_S₁ hz.1)
    obtain ⟨s1, hs1_sub, hs1_0⟩ := consSub false u_last p hpr.le rfl rfl hu_notB₂
      (hall_u _ hp0_S₂.1)
    have hw₂_not : w₂ ∉ insert u_last B₂ := fun hm ↦ hm.elim
      (fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ hu_S₁ (hEq ▸ hw₂))
      (fun hz ↦ hz.elim (fun hEq ↦ hv_not₂ (hEq ▸ hw₂)) (fun hz ↦ hz.2 rfl))
    obtain ⟨s2, hs2_sub, hs2_0⟩ := consSub true w₂ s1 hs1_sub hs1_0 rfl hw₂_not (hall_u w₂ hw₂)
    have hx_not : x ∉ insert w₂ (insert u_last B₂) := fun hm ↦ hm.elim
      (fun hEq ↦ hx_not₂ (hEq ▸ hw₂))
      (fun hm ↦ hm.elim hx_ne_u (fun hz ↦ hz.elim (fun hEq ↦ hv_not₁ (hEq ▸ hx₁))
        (fun hz ↦ hx_not₂ hz.1)))
    obtain ⟨s3, -, -⟩ := consSub false x s2 hs2_sub hs2_0 rfl hx_not hw₂x
    exact (hD.containsCopy_altDirs_iff_altDirs false b k).mp ⟨castAlt rfl (by omega) s3⟩
  · have hu_src : ∀ y ∈ S₁, y ≠ u_last → D.Adj u_last y := fun y hy hy_ne ↦ by
      refine (hD.adj_or_adj hy_ne.symm).resolve_right fun hyu ↦ ?_
      have hy_not₂ : y ∉ S₂ := fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hy hm
      have hsub : insert y S₂ ⊆ D.inNeighborSet u_last := fun z hz ↦
        hz.elim (fun hEq ↦ hEq ▸ hyu) (fun hz₂ ↦ hall_u z hz₂)
      have hle := (Set.ncard_le_ncard hsub).trans_eq (inDegree_eq_ncard D u_last).symm
      rw [Set.ncard_insert_of_notMem hy_not₂, hm_nc] at hle
      exact absurd (hle.trans (hmax_in u_last)) (by omega)
    have hS₁_card : Fintype.card S₁ = i := (card_subtype_eq_ncard S₁).trans hi_nc
    have hu_in0 : (D.induce S₁).inDegree ⟨u_last, hu_S₁⟩ = 0 :=
      induce_inDegree_eq_zero hD.isLoopless fun y hne ↦
        hD.isOriented (hu_src y.val y.property (Subtype.coe_ne_coe.mpr hne))
    obtain ⟨g₀, hg₀_ne⟩ := sourceCopyNe ih (hD.induce S₁) hu_in0
      (k := i - 1) (by omega) (by omega) (by omega) true
    let b' : Bool := decide ((i - 1) % 2 = 0)
    have hb'_eq : altDirAt true (i - 1) = b' := by
      rcases Nat.mod_two_eq_zero_or_one (i - 1) with h | h <;> simp [b', altDirAt, h]
    let u' := castAlt hb'_eq rfl (revAlt (liftInduce S₁ g₀))
    have hu'_r : Set.range u' = S₁ := by
      dsimp only [u']; rw [range_castAlt, range_revAlt]; exact range_liftInduce_eq S₁ (by omega) g₀
    have hu'_last_eq : u' (Fin.last (i - 1)) = (g₀ 0).val := by
      dsimp only [u']; rw [castAlt_last, revAlt_last]; rfl
    have hu'_last_S₁ : u' (Fin.last (i - 1)) ∈ S₁ := by rw [hu'_last_eq]; exact (g₀ 0).property
    have hu'_last_ne : u' (Fin.last (i - 1)) ≠ u_last := by
      rw [hu'_last_eq]; exact Subtype.coe_ne_coe.mpr hg₀_ne
    have hout_u' : ∃ w ∈ S₂, D.Adj (u' (Fin.last (i - 1))) w := by
      by_contra hnone; push Not at hnone
      have hall_w : ∀ w ∈ S₂, D.Adj w (u' (Fin.last (i - 1))) := fun w hw ↦
        (hD.adj_or_adj fun hEq ↦
          Set.disjoint_left.mp hdisj₁₂ hu'_last_S₁ (by simpa [hEq] using hw)).resolve_right
          (hnone w hw)
      have hsub : insert u_last S₂ ⊆ D.inNeighborSet (u' (Fin.last (i - 1))) := fun z hz ↦
        hz.elim (fun hEq ↦ hEq ▸ hu_src _ hu'_last_S₁ hu'_last_ne) (fun hz₂ ↦ hall_w z hz₂)
      have hle := (Set.ncard_le_ncard hsub).trans_eq (inDegree_eq_ncard D _).symm
      rw [Set.ncard_insert_of_notMem (fun hm ↦ Set.disjoint_left.mp hdisj₁₂ hu_S₁ hm), hm_nc] at hle
      exact absurd (hle.trans (hmax_in _)) (by omega)
    exact (hD.containsCopy_altDirs_iff_altDirs b' b k).mp
      (grunbaum_case2a ih hD hi1 hm2 him_n hi_nc hm_nc rfl u' hu'_r hout_u' hk)
private lemma grunbaum_step_norm {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : GrunbaumIH.{u} n) (hcard_V : Fintype.card V = n) (hn5 : 5 ≤ n) (hD : D.IsTournament)
    (hnot_D : ¬ D.IsGrunbaumException) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {k : ℕ} (hk : k + 1 = n) (b : Bool) :
    (orientedPath k (altDirs b k)).ContainsCopy D := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv_min⟩ := exists_inDegree_eq_minInDegree D
  let i : ℕ := D.inDegree v; let m : ℕ := D.outDegree v
  have hsum_v : m + i = n - 1 := by simpa [i, m, hcard_V] using hD.outDegree_add_inDegree v
  have him_n : i + 1 + m = n := by omega
  have hi_nc : (D.inNeighborSet v).ncard = i := (inDegree_eq_ncard D v).symm
  have hm_nc : (D.outNeighborSet v).ncard = m := (outDegree_eq_ncard D v).symm
  have hmin_in : ∀ x : V, i ≤ D.inDegree x := fun x ↦ hv_min.le.trans (D.minInDegree_le x)
  have hm_max : D.maxOutDegree = m := by
    have hs := hD.minInDegree_add_maxOutDegree
    rw [hcard_V, ← hv_min] at hs; change i + D.maxOutDegree = n - 1 at hs; omega
  have hmax_in : ∀ x : V, D.inDegree x ≤ m := fun x ↦
    (D.inDegree_le_maxInDegree x).trans (hmax.trans hm_max.le)
  have him_le : i ≤ m := by have := hD.minInDegree_le_maxOutDegree; omega
  have hm2 : 2 ≤ m := by omega
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · obtain ⟨f, -⟩ := sourceCopyNe ih hD hi0 (hk.trans hcard_V.symm) hcard_V.le (by omega) b
    exact ⟨f⟩
  · by_cases hex₁ : (D.induce (D.inNeighborSet v)).IsGrunbaumException
    · refine (hD.containsCopy_altDirs_iff_altDirs true b k).mp ?_
      by_cases hex₂ : (D.induce (D.outNeighborSet v)).IsGrunbaumException
      · exact grunbaum_case1b ih hcard_V hD hnot_D hex₁ hex₂ hi_nc hm_nc him_n him_le hmin_in hk
      · obtain ⟨w, hwr⟩ := induceCopyOfIH ih hD (D.outNeighborSet v) (k' := m - 1)
          (by rw [card_subtype_eq_ncard, hm_nc]; omega)
          (by rw [card_subtype_eq_ncard, hm_nc]; omega) hex₂ true
        exact grunbaum_case1a ih hD hex₁ hi_nc him_n him_le hk w hwr
    · let b₀ : Bool := decide ((i - 1) % 2 = 0)
      refine (hD.containsCopy_altDirs_iff_altDirs b₀ b k).mp ?_
      obtain ⟨u, hur⟩ := induceCopyOfIH ih hD (D.inNeighborSet v) (k' := i - 1)
        (by rw [card_subtype_eq_ncard, hi_nc]; omega)
        (by rw [card_subtype_eq_ncard, hi_nc]; omega) hex₁ b₀
      by_cases hout : ∃ w ∈ D.outNeighborSet v, D.Adj (u (Fin.last (i - 1))) w
      · exact grunbaum_case2a ih hD hi1 hm2 him_n hi_nc hm_nc rfl u hur hout hk
      · push Not at hout
        have hu_S₁ : u (Fin.last (i - 1)) ∈ D.inNeighborSet v := by rw [← hur]; exact ⟨_, rfl⟩
        have hall_u : ∀ w ∈ D.outNeighborSet v, D.Adj w (u (Fin.last (i - 1))) := fun w hw ↦
          (hD.adj_or_adj fun hEq ↦ hD.isOriented hu_S₁ (by simpa [hEq] using hw)).resolve_right
            (hout w hw)
        exact grunbaum_case2b ih hcard_V hD hnot_D hi_nc hm_nc hi1 hm2 him_n him_le
          hn5 hmin_in hmax_in hu_S₁ hall_u hk b₀
private lemma grunbaum_strong_induction : ∀ n : ℕ, GrunbaumIH.{u} n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ E hlt hE hnot k hk b
    have ihW : GrunbaumIH.{u} (Fintype.card W) := ih (Fintype.card W) hlt
    by_cases hle4 : Fintype.card W ≤ 4
    · exact containsCopy_of_card_le_four ihW rfl hE hnot hle4 hk b
    · have hm5 : 5 ≤ Fintype.card W := by omega
      by_cases hmax : E.maxInDegree ≤ E.maxOutDegree
      · exact grunbaum_step_norm ihW rfl hm5 hE hnot hmax hk b
      · have hmax_rev : E.reverse.maxInDegree ≤ E.reverse.maxOutDegree := by
          rw [maxInDegree_reverse, maxOutDegree_reverse]; omega
        exact (hE.containsCopy_orientedPath_reverse_iff (altDirs b k)).mp
          (grunbaum_step_norm ihW rfl hm5 (isTournament_reverse_iff.mpr hE)
            (isGrunbaumException_reverse_iff.not.mpr hnot) hmax_rev hk b)

/-- **Grünbaum's antidirected Hamiltonian path theorem (`altDirs` form)**: every finite
tournament `D` that is not a Grünbaum exception contains a spanning copy of
`orientedPath k (altDirs b k)` for both alternating parities `b : Bool`. -/
theorem IsTournament.containsCopy_altDirs_of_not_isGrunbaumException {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hnot : ¬ D.IsGrunbaumException) {k : ℕ}
    (hk : k + 1 = Fintype.card V) (b : Bool) :
    (orientedPath k (altDirs b k)).ContainsCopy D :=
  grunbaum_strong_induction (Fintype.card V + 1) D (Nat.lt_succ_self _) hD hnot k hk b

/-- **Grünbaum's characterization (`altDirs` equivalence)**: a finite tournament `D` contains a
spanning copy of `orientedPath k (altDirs b k)` (`k + 1 = Fintype.card V`) if and only if
`¬ D.IsGrunbaumException`. -/
theorem IsTournament.containsCopy_altDirs_iff {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (hk : k + 1 = Fintype.card V) (b : Bool) :
    (orientedPath k (altDirs b k)).ContainsCopy D ↔ ¬ D.IsGrunbaumException :=
  ⟨fun hc hex ↦ hex.not_containsCopy_altDirs hk b hc,
   fun hnot ↦ hD.containsCopy_altDirs_of_not_isGrunbaumException hnot hk b⟩

/-- **Grünbaum's characterization (`orientedPath` form)**: a finite tournament `D` contains a
spanning copy of an antidirected canonical path `orientedPath k dirs` if and only if
`¬ D.IsGrunbaumException`. -/
theorem IsTournament.containsCopy_orientedPath_isAntiDirected_iff {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {k : ℕ} {dirs : Fin k → Bool}
    (had : (orientedPath k dirs).IsAntiDirected) (hk : k + 1 = Fintype.card V) :
    (orientedPath k dirs).ContainsCopy D ↔ ¬ D.IsGrunbaumException := by
  rcases isAntiDirected_orientedPath_iff_eq_altDirs.mp had with rfl | rfl
  exacts [hD.containsCopy_altDirs_iff hk true, hD.containsCopy_altDirs_iff hk false]

/-- **Grünbaum's antidirected Hamiltonian path theorem**: a finite tournament `D` contains a
spanning copy of a finite antidirected oriented path `P` (`Fintype.card U = Fintype.card V`) if
and only if `¬ D.IsGrunbaumException` (`D` is isomorphic to none of `T₃`, `T₅`, `T₇`). -/
theorem IsTournament.containsCopy_isOrientedPath_isAntiDirected_iff {U V : Type*} [Fintype U]
    [Fintype V] {P : Digraph U} (hP : P.IsOrientedPath) (had : P.IsAntiDirected) {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card U = Fintype.card V) :
    P.ContainsCopy D ↔ ¬ D.IsGrunbaumException := by
  by_cases h0 : Fintype.card U = 0
  · have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    have hcopy : P.ContainsCopy D :=
      ⟨⟨⟨isEmptyElim, fun {u} _ ↦ isEmptyElim u⟩, fun u ↦ isEmptyElim u⟩⟩
    have hnot : ¬ D.IsGrunbaumException := fun hex ↦ by
      rcases hex.card_eq with h | h | h <;> omega
    exact iff_of_true hcopy hnot
  · obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (Nat.pos_of_ne_zero h0)
    have had' : (orientedPath (Fintype.card U - 1) dirs).IsAntiDirected := by
      rw [isAntiDirected_iff]
      intro a b c ⟨hab, hbc⟩
      exact had (φ.symm a) (φ.symm b) (φ.symm c)
        ⟨φ.symm.map_rel_iff.mpr hab, φ.symm.map_rel_iff.mpr hbc⟩
    rw [φ.containsCopy_iff_left]
    exact hD.containsCopy_orientedPath_isAntiDirected_iff had' (by omega)

end GrunbaumTheorem

end Digraph
