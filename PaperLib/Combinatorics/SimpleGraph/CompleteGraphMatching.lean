module

public import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Starter

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Explicit Matching Edge-Coloring of the Complete Graph $K_n$

This module constructs an explicit optimal proper edge-coloring (partition into vertex-disjoint
matchings) of the complete graph $K_n$ on `Fin n` (`1 ≤ n`) using
`SimpleGraph.completeGraphChromaticIndex n` colors (`n - 1` when `n` is even, `n` when `n` is
odd), built from the patterned-starter $1$-factorization `PaperLib.ZMod.isStarter_patternedStarter`
in `PaperLib.Combinatorics.SimpleGraph.OneFactorization.Starter`:

1. **Edge-chromatic index (`SimpleGraph.completeGraphChromaticIndex`)**:
   `n - 1` for even `n` and `n` for odd `n`, strictly positive whenever `1 ≤ n`.
2. **Patterned-starter matching decomposition (`SimpleGraph.completeGraphMatching`)**:
   pulling back the $1$-factors of `PaperLib.ZMod.isStarter_patternedStarter` along canonical
   embeddings `Fin n ↪ Option (ZMod (n - 1))` (for even `n`) and `Fin n ↪ Option (ZMod n)` (for
   odd `n`) partitions `(⊤ : SimpleGraph (Fin n)).edgeFinset` into `completeGraphChromaticIndex n`
   pairwise edge-disjoint matchings (`SimpleGraph.disjoint_of_mem_completeGraphMatching`,
   `SimpleGraph.existsUnique_color_completeGraphMatching`,
   `SimpleGraph.disjoint_completeGraphMatching_of_ne`,
   `SimpleGraph.biUnion_completeGraphMatching_eq_edgeFinset`,
   `SimpleGraph.sum_card_completeGraphMatching`).

## Main declarations

- `SimpleGraph.completeGraphChromaticIndex`, `SimpleGraph.completeGraphChromaticIndex_even`,
  `SimpleGraph.completeGraphChromaticIndex_odd`, `SimpleGraph.completeGraphChromaticIndex_pos`.
- `SimpleGraph.completeGraphMatching`, `SimpleGraph.completeGraphMatching_def`,
  `SimpleGraph.not_isDiag_of_mem_completeGraphMatching`,
  `SimpleGraph.ne_of_mem_completeGraphMatching`,
  `SimpleGraph.disjoint_of_mem_completeGraphMatching`,
  `SimpleGraph.notMem_of_mem_completeGraphMatching`,
  `SimpleGraph.existsUnique_color_completeGraphMatching`,
  `SimpleGraph.disjoint_completeGraphMatching_of_ne`,
  `SimpleGraph.biUnion_completeGraphMatching_eq_edgeFinset`,
  `SimpleGraph.sum_card_completeGraphMatching`,
  `SimpleGraph.witness_completeGraphMatching_four_three`.

## References

* Chinonso Onah, Stuart Hadfield, Kristel Michielsen, *Separating Geometry From Interference in
  Constrained Quantum Optimization*, arXiv:2607.13630 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset

namespace SimpleGraph

section CompleteGraphMatching

/-- Edge-chromatic index $\chi'(K_n)$ of the complete graph on `n` vertices: `n - 1` when `n` is
even and `n` when `n` is odd. -/
def completeGraphChromaticIndex (n : ℕ) : ℕ :=
  if Even n then n - 1 else n

/-- Definitional expansion of `SimpleGraph.completeGraphChromaticIndex`. -/
lemma completeGraphChromaticIndex_def (n : ℕ) :
    completeGraphChromaticIndex n = if Even n then n - 1 else n := by
  rfl

/-- For even `n`, `completeGraphChromaticIndex n = n - 1`. -/
@[simp]
lemma completeGraphChromaticIndex_even {n : ℕ} (hn : Even n) :
    completeGraphChromaticIndex n = n - 1 := by
  rw [completeGraphChromaticIndex_def]
  split_ifs
  rfl

/-- For odd `n`, `completeGraphChromaticIndex n = n`. -/
@[simp]
lemma completeGraphChromaticIndex_odd {n : ℕ} (hn : Odd n) :
    completeGraphChromaticIndex n = n := by
  rw [completeGraphChromaticIndex_def]
  split_ifs with h
  · exact absurd hn (Nat.not_odd_iff_even.mpr h)
  · rfl

/-- For `1 ≤ n`, `completeGraphChromaticIndex n` is strictly positive. -/
lemma completeGraphChromaticIndex_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < completeGraphChromaticIndex n := by
  by_cases heven : Even n
  · rw [completeGraphChromaticIndex_even heven]
    obtain ⟨k, hk⟩ := heven
    omega
  · rw [completeGraphChromaticIndex_odd (Nat.not_even_iff_odd.mp heven)]
    omega

private lemma mem_filter_comap_edgeSet {n m : ℕ} [NeZero m] (hodd : Odd m)
    (f : Fin n ↪ Option (ZMod m)) (i : ZMod m) (e : Sym2 (Fin n)) :
    e ∈ (@Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ) ↔
      e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet := by
  simp

private lemma not_isDiag_of_mem_filter_comap {n m : ℕ} [NeZero m] (hodd : Odd m)
    (f : Fin n ↪ Option (ZMod m)) (i : ZMod m) {e : Sym2 (Fin n)}
    (he : e ∈ (@Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ)) : ¬ e.IsDiag :=
  (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).not_isDiag_of_mem_edgeSet
    ((mem_filter_comap_edgeSet hodd f i e).mp he)

private lemma disjoint_of_mem_filter_comap {n m : ℕ} [NeZero m] (hodd : Odd m)
    (f : Fin n ↪ Option (ZMod m)) (i : ZMod m) {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : e₁ ∈ (@Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ))
    (he₂ : e₂ ∈ (@Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ))
    (hne : e₁ ≠ e₂) : Disjoint e₁.toFinset e₂.toFinset := by
  by_contra hnot
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnot
  rw [Sym2.mem_toFinset] at hx₁ hx₂
  let y₁ := Sym2.Mem.other hx₁
  let y₂ := Sym2.Mem.other hx₂
  have hy₁ : e₁ = s(x, y₁) := (Sym2.other_spec hx₁).symm
  have hy₂ : e₂ = s(x, y₂) := (Sym2.other_spec hx₂).symm
  have hadj₁ : ((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).Adj (f x) (f y₁) := by
    have h1 := (mem_filter_comap_edgeSet hodd f i e₁).mp he₁
    rwa [hy₁, mem_edgeSet, comap_adj] at h1
  have hadj₂ : ((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).Adj (f x) (f y₂) := by
    have h2 := (mem_filter_comap_edgeSet hodd f i e₂).mp he₂
    rwa [hy₂, mem_edgeSet, comap_adj] at h2
  have henc :=
    ((PaperLib.ZMod.isStarter_patternedStarter hodd).isKFactorization.isKFactor
      i).encard_neighborSet (f x)
  have hy_eq : f y₁ = f y₂ := Set.encard_le_one_iff.mp henc.le (f y₁) (f y₂) hadj₁ hadj₂
  exact hne (hy₁.trans ((congrArg (fun y ↦ s(x, y)) (f.injective hy_eq)).trans hy₂.symm))

private lemma existsUnique_of_filter_comap {n m : ℕ} [NeZero m] (hodd : Odd m)
    (f : Fin n ↪ Option (ZMod m)) {u v : Fin n} (huv : u ≠ v) :
    ∃! i : ZMod m, s(u, v) ∈ (@Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ) := by
  let hK := (PaperLib.ZMod.isStarter_patternedStarter hodd).isKFactorization
  have hfuv : (⊤ : SimpleGraph (Option (ZMod m))).Adj (f u) (f v) := f.injective.ne huv
  rw [← hK.iSup_eq, iSup_adj] at hfuv
  obtain ⟨i, hi⟩ := hfuv
  refine ⟨i, (mem_filter_comap_edgeSet hodd f i s(u, v)).mpr hi, fun j hj ↦ ?_⟩
  dsimp only at hj
  rw [mem_filter_comap_edgeSet hodd, mem_edgeSet, comap_adj] at hj
  by_contra hij
  exact disjoint_left.mp (hK.pairwise_disjoint (Ne.symm hij)) (f u) (f v) hi hj

/-- Explicit matching edge-coloring of the complete graph $K_n$ (`1 ≤ n`) using
`completeGraphChromaticIndex n` colors, constructed via
`PaperLib.ZMod.isStarter_patternedStarter`. -/
noncomputable def completeGraphMatching (n : ℕ) (hn : 1 ≤ n)
    (c : Fin (completeGraphChromaticIndex n)) : Finset (Sym2 (Fin n)) :=
  if heven : Even n then
    have hne : NeZero (n - 1) := ⟨by obtain ⟨k, hk⟩ := heven; omega⟩
    have hm : n = (n - 1) + 1 := by omega
    have hodd : Odd (n - 1) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    let f : Fin n ↪ Option (ZMod (n - 1)) :=
      ((finCongr hm).trans
        { toFun := Fin.cases none (fun k ↦ some (@ZMod.finEquiv (n - 1) hne k))
          invFun := fun
            | none => 0
            | some x => ((@ZMod.finEquiv (n - 1) hne).symm x).succ
          left_inv := fun j ↦ by
            induction j using Fin.cases with
            | zero => rfl
            | succ k => simp
          right_inv := fun
            | none => rfl
            | some x => by simp }).toEmbedding
    let i : ZMod (n - 1) :=
      @ZMod.finEquiv (n - 1) hne (Fin.cast (completeGraphChromaticIndex_even heven) c)
    @Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ
  else
    have hne : NeZero n := ⟨by omega⟩
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    let f : Fin n ↪ Option (ZMod n) :=
      { toFun := fun u ↦ some (@ZMod.finEquiv n hne u)
        inj' := fun _ _ h ↦ (@ZMod.finEquiv n hne).injective (Option.some.inj h) }
    let i : ZMod n :=
      @ZMod.finEquiv n hne (Fin.cast (completeGraphChromaticIndex_odd hodd) c)
    @Finset.filter (Sym2 (Fin n))
      (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor i).comap f).edgeSet)
      (Classical.decPred _) Finset.univ

/-- Definitional expansion of `SimpleGraph.completeGraphMatching`. -/
lemma completeGraphMatching_def (n : ℕ) (hn : 1 ≤ n)
    (c : Fin (completeGraphChromaticIndex n)) :
    completeGraphMatching n hn c =
      if heven : Even n then
        have hne : NeZero (n - 1) := ⟨by obtain ⟨k, hk⟩ := heven; omega⟩
        have hm : n = (n - 1) + 1 := by omega
        have hodd : Odd (n - 1) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
        let f : Fin n ↪ Option (ZMod (n - 1)) :=
          ((finCongr hm).trans
            { toFun := Fin.cases none (fun k ↦ some (@ZMod.finEquiv (n - 1) hne k))
              invFun := fun
                | none => 0
                | some x => ((@ZMod.finEquiv (n - 1) hne).symm x).succ
              left_inv := fun j ↦ by
                induction j using Fin.cases with
                | zero => rfl
                | succ k => simp
              right_inv := fun
                | none => rfl
                | some x => by simp }).toEmbedding
        let i : ZMod (n - 1) :=
          @ZMod.finEquiv (n - 1) hne (Fin.cast (completeGraphChromaticIndex_even heven) c)
        @Finset.filter (Sym2 (Fin n))
          (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor
            i).comap f).edgeSet)
          (Classical.decPred _) Finset.univ
      else
        have hne : NeZero n := ⟨by omega⟩
        have hodd : Odd n := Nat.not_even_iff_odd.mp heven
        let f : Fin n ↪ Option (ZMod n) :=
          { toFun := fun u ↦ some (@ZMod.finEquiv n hne u)
            inj' := fun _ _ h ↦ (@ZMod.finEquiv n hne).injective (Option.some.inj h) }
        let i : ZMod n :=
          @ZMod.finEquiv n hne (Fin.cast (completeGraphChromaticIndex_odd hodd) c)
        @Finset.filter (Sym2 (Fin n))
          (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor
            i).comap f).edgeSet)
          (Classical.decPred _) Finset.univ := by
  rfl

/-- Every edge in `completeGraphMatching n hn c` is non-diagonal. -/
theorem not_isDiag_of_mem_completeGraphMatching {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (completeGraphChromaticIndex n)) {e : Sym2 (Fin n)}
    (he : e ∈ completeGraphMatching n hn c) : ¬ e.IsDiag := by
  by_cases heven : Even n
  · have hne : NeZero (n - 1) := ⟨by obtain ⟨k, hk⟩ := heven; omega⟩
    have hodd : Odd (n - 1) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    rw [completeGraphMatching] at he
    split_ifs at he
    exact not_isDiag_of_mem_filter_comap hodd _ _ he
  · have hne : NeZero n := ⟨by omega⟩
    rw [completeGraphMatching] at he
    split_ifs at he
    exact not_isDiag_of_mem_filter_comap (Nat.not_even_iff_odd.mp heven) _ _ he

/-- Distinct endpoints: if `s(u, v) ∈ completeGraphMatching n hn c`, then `u ≠ v`. -/
theorem ne_of_mem_completeGraphMatching {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (completeGraphChromaticIndex n)) {u v : Fin n}
    (huv : s(u, v) ∈ completeGraphMatching n hn c) : u ≠ v :=
  Sym2.mk_isDiag_iff.not.mp (not_isDiag_of_mem_completeGraphMatching hn c huv)

/-- Distinct edges in `completeGraphMatching n hn c` share no vertex (each color class is a
valid matching). -/
theorem disjoint_of_mem_completeGraphMatching {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (completeGraphChromaticIndex n)) {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : e₁ ∈ completeGraphMatching n hn c) (he₂ : e₂ ∈ completeGraphMatching n hn c)
    (hne : e₁ ≠ e₂) : Disjoint e₁.toFinset e₂.toFinset := by
  by_cases heven : Even n
  · have hne' : NeZero (n - 1) := ⟨by obtain ⟨k, hk⟩ := heven; omega⟩
    have hodd : Odd (n - 1) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    rw [completeGraphMatching] at he₁ he₂
    split_ifs at he₁ he₂
    exact disjoint_of_mem_filter_comap hodd _ _ he₁ he₂ hne
  · have hne' : NeZero n := ⟨by omega⟩
    rw [completeGraphMatching] at he₁ he₂
    split_ifs at he₁ he₂
    exact disjoint_of_mem_filter_comap (Nat.not_even_iff_odd.mp heven) _ _ he₁ he₂ hne

/-- Vertex-level disjointness: if `e₁ ≠ e₂` belong to `completeGraphMatching n hn c` and
`x ∈ e₁`, then `x ∉ e₂`. -/
theorem notMem_of_mem_completeGraphMatching {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (completeGraphChromaticIndex n)) {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : e₁ ∈ completeGraphMatching n hn c) (he₂ : e₂ ∈ completeGraphMatching n hn c)
    (hne : e₁ ≠ e₂) {x : Fin n} (hx : x ∈ e₁) : x ∉ e₂ := by
  simpa using Finset.disjoint_left.mp
    (disjoint_of_mem_completeGraphMatching hn c he₁ he₂ hne) (Sym2.mem_toFinset.mpr hx)

/-- Every edge `s(u, v)` (`u ≠ v`) of $K_n$ belongs to `completeGraphMatching n hn c` for a
unique color `c : Fin (completeGraphChromaticIndex n)`. -/
theorem existsUnique_color_completeGraphMatching {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    ∃! c : Fin (completeGraphChromaticIndex n), s(u, v) ∈ completeGraphMatching n hn c := by
  by_cases heven : Even n
  · have hne : NeZero (n - 1) := ⟨by obtain ⟨k, hk⟩ := heven; omega⟩
    have hm : n = (n - 1) + 1 := by omega
    have hodd : Odd (n - 1) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    let f : Fin n ↪ Option (ZMod (n - 1)) :=
      ((finCongr hm).trans
        { toFun := Fin.cases none (fun k ↦ some (@ZMod.finEquiv (n - 1) hne k))
          invFun := fun
            | none => 0
            | some x => ((@ZMod.finEquiv (n - 1) hne).symm x).succ
          left_inv := fun j ↦ by
            induction j using Fin.cases with
            | zero => rfl
            | succ k => simp
          right_inv := fun
            | none => rfl
            | some x => by simp }).toEmbedding
    obtain ⟨i, hi, huniq⟩ := existsUnique_of_filter_comap hodd f huv
    let hcast : completeGraphChromaticIndex n = n - 1 := completeGraphChromaticIndex_even heven
    let c₀ : Fin (completeGraphChromaticIndex n) :=
      Fin.cast hcast.symm ((@ZMod.finEquiv (n - 1) hne).symm i)
    have hmem_iff : ∀ c : Fin (completeGraphChromaticIndex n),
        s(u, v) ∈ completeGraphMatching n hn c ↔
          s(u, v) ∈ (@Finset.filter (Sym2 (Fin n))
            (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor
              (@ZMod.finEquiv (n - 1) hne (Fin.cast hcast c))).comap f).edgeSet)
            (Classical.decPred _) Finset.univ) := fun c ↦ by
      rw [completeGraphMatching]
      split_ifs
      rfl
    refine ⟨c₀, (hmem_iff c₀).mpr (by simpa [c₀] using hi), fun c hc ↦ ?_⟩
    have hid := huniq _ ((hmem_iff c).mp hc)
    rw [← (@ZMod.finEquiv (n - 1) hne).apply_symm_apply i] at hid
    apply Fin.ext
    have hval := congrArg Fin.val ((@ZMod.finEquiv (n - 1) hne).injective hid)
    simpa [c₀] using hval
  · have hne : NeZero n := ⟨by omega⟩
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    let f : Fin n ↪ Option (ZMod n) :=
      { toFun := fun u ↦ some (@ZMod.finEquiv n hne u)
        inj' := fun _ _ h ↦ (@ZMod.finEquiv n hne).injective (Option.some.inj h) }
    obtain ⟨i, hi, huniq⟩ := existsUnique_of_filter_comap hodd f huv
    let hcast : completeGraphChromaticIndex n = n := completeGraphChromaticIndex_odd hodd
    let c₀ : Fin (completeGraphChromaticIndex n) :=
      Fin.cast hcast.symm ((@ZMod.finEquiv n hne).symm i)
    have hmem_iff : ∀ c : Fin (completeGraphChromaticIndex n),
        s(u, v) ∈ completeGraphMatching n hn c ↔
          s(u, v) ∈ (@Finset.filter (Sym2 (Fin n))
            (fun e ↦ e ∈ (((PaperLib.ZMod.isStarter_patternedStarter hodd).factor
              (@ZMod.finEquiv n hne (Fin.cast hcast c))).comap f).edgeSet)
            (Classical.decPred _) Finset.univ) := fun c ↦ by
      rw [completeGraphMatching]
      split_ifs
      rfl
    refine ⟨c₀, (hmem_iff c₀).mpr (by simpa [c₀] using hi), fun c hc ↦ ?_⟩
    have hid := huniq _ ((hmem_iff c).mp hc)
    rw [← (@ZMod.finEquiv n hne).apply_symm_apply i] at hid
    apply Fin.ext
    have hval := congrArg Fin.val ((@ZMod.finEquiv n hne).injective hid)
    simpa [c₀] using hval

/-- Distinct color classes in `completeGraphMatching` are edge-disjoint. -/
theorem disjoint_completeGraphMatching_of_ne {n : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : Fin (completeGraphChromaticIndex n)} (hne : c₁ ≠ c₂) :
    Disjoint (completeGraphMatching n hn c₁) (completeGraphMatching n hn c₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ u v =>
    have huv := ne_of_mem_completeGraphMatching hn c₁ he₁
    exact hne ((existsUnique_color_completeGraphMatching hn huv).unique he₁ he₂)

/-- The union of `completeGraphMatching n hn c` over all `c` equals the edge finset of $K_n$. -/
theorem biUnion_completeGraphMatching_eq_edgeFinset (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ : Finset (Fin (completeGraphChromaticIndex n))).biUnion
      (completeGraphMatching n hn) = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset]
    exact ⟨fun ⟨c, hc⟩ ↦ ne_of_mem_completeGraphMatching hn c hc,
      fun huv ↦ (existsUnique_color_completeGraphMatching hn huv).exists⟩

/-- The sum of the cardinalities of `completeGraphMatching n hn c` over all colors `c` equals
`Nat.choose n 2`, the number of edges of $K_n$. -/
theorem sum_card_completeGraphMatching (n : ℕ) (hn : 1 ≤ n) :
    ∑ c : Fin (completeGraphChromaticIndex n), (completeGraphMatching n hn c).card =
      Nat.choose n 2 := by
  rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ disjoint_completeGraphMatching_of_ne hn hne),
    biUnion_completeGraphMatching_eq_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

end CompleteGraphMatching

section Witness

/-- Nontrivial witness for `completeGraphMatching` on `K_4` (even order) and `K_3` (odd order). -/
theorem witness_completeGraphMatching_four_three :
    completeGraphChromaticIndex 4 = 3 ∧
      completeGraphChromaticIndex 3 = 3 ∧
      (∀ c : Fin (completeGraphChromaticIndex 4),
        ∀ e ∈ completeGraphMatching 4 (by decide) c, ¬ e.IsDiag) ∧
      (∀ u v : Fin 3, u ≠ v →
        ∃! c : Fin (completeGraphChromaticIndex 3),
          s(u, v) ∈ completeGraphMatching 3 (by decide) c) :=
  ⟨by decide, by decide,
    fun c _ he ↦ not_isDiag_of_mem_completeGraphMatching (by decide) c he,
    fun _ _ huv ↦ existsUnique_color_completeGraphMatching (by decide) huv⟩

end Witness

end SimpleGraph
