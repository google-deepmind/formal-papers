module

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.PathTreeConjectures
public import PaperLib.Combinatorics.Digraph.RobustExpander

import PaperLib.Combinatorics.Digraph.Subgraph

/-!
# Minimum Pseudo-Semidegree, Antipaths, Anticycles, and Stein's Conjecture

Canonical API for minimum pseudo-semidegree (`pseudoOutDegree`, `pseudoInDegree`, and `sInf`/min/
reversal/isomorphism theorems for `minPseudoSemidegree` from
`PaperLib.Combinatorics.Digraph.PathTreeConjectures`), canonical antipaths (`antipath`),
alternating vertex lists (`IsAlternatingList`), canonical even anticycles (`anticycle`), Stein's
oriented path conjecture equivalences
(`steinOrientedPathConjecture_iff_two_mul_minSemidegree_sub_one`,
`steinPseudoSemidegreeAntipathConjecture_iff_two_mul_sub_one`), and finite sharpness witnesses on
`Digraph V`.

## Main declarations

- `Digraph.pseudoOutDegree`, `Digraph.pseudoInDegree`, `Digraph.minPseudoSemidegree_eq_sInf`,
  `Digraph.minPseudoSemidegree_pos_iff`, `Digraph.minPseudoSemidegree_eq_min`,
  `Digraph.minPseudoSemidegree_reverse`, `Digraph.le_minPseudoSemidegree_iff_of_one_le`,
  `Digraph.le_outDegree_of_le_minPseudoSemidegree_of_adj`,
  `Digraph.le_inDegree_of_le_minPseudoSemidegree_of_adj`, `Digraph.Iso.minPseudoSemidegree_eq`
- `Digraph.antipath_adj`, `Digraph.antipath_reverse`, `Digraph.antipathOddIso`,
  `Digraph.ContainsAntipath`, `Digraph.containsAntipath_odd_iff`,
  `Digraph.ContainsAntipath.of_le`,
  `Digraph.containsAntipath_iff_exists_isOrientedPath_isAntiDirected`
- `Digraph.IsAlternatingChain`, `Digraph.IsAlternatingList`, `Digraph.IsAlternatingList.copy`,
  `Digraph.IsAlternatingList.containsAntipath`, `Digraph.IsAlternatingList.append_tail`
- `Digraph.anticycleDirs`, `Digraph.anticycle`, `Digraph.anticycleReverseIso`,
  `Digraph.ContainsAnticycle`, `Digraph.ContainsAnticycle.containsAntipath`,
  `Digraph.containsAnticycle_iff_exists_isOrientedCycle_isAntiDirected`
- `Digraph.steinOrientedPathConjecture_iff_two_mul_minSemidegree_sub_one`,
  `Digraph.steinOrientedPathConjecture_iff_two_mul_minSemidegree`,
  `Digraph.steinPseudoSemidegreeAntipathConjecture_iff_two_mul_sub_one`,
  `Digraph.containsAntipath_one_of_one_le_minPseudoSemidegree`

## References

* Yuping Gao, Allan Lo, *Long antipaths in oriented graphs*, arXiv:2607.24738 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Minimum Pseudo-Semidegree -/

section PseudoSemidegree
variable {V : Type*} [Fintype V]

/-- Minimum positive outdegree of a finite digraph `D` (`0` when `D` has no arcs). -/
noncomputable def pseudoOutDegree (D : Digraph V) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d}

lemma pseudoOutDegree_def (D : Digraph V) :
    D.pseudoOutDegree = sInf {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d} := rfl

/-- Minimum positive indegree of a finite digraph `D` (`0` when `D` has no arcs). -/
noncomputable def pseudoInDegree (D : Digraph V) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ v : V, D.inDegree v = d}

lemma pseudoInDegree_def (D : Digraph V) :
    D.pseudoInDegree = sInf {d : ℕ | 0 < d ∧ ∃ v : V, D.inDegree v = d} := rfl

private lemma sInf_pos_iff_nonempty {S : Set ℕ} (h : ∀ d ∈ S, 0 < d) : 0 < sInf S ↔ S.Nonempty :=
  ⟨fun hpos ↦ by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at hpos
    exact Nat.lt_irrefl 0 hpos, fun hne ↦ h (sInf S) (Nat.sInf_mem hne)⟩

private lemma pseudoOutSet_nonempty_iff (D : Digraph V) :
    {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d}.Nonempty ↔ ∃ u v, D.Adj u v :=
  ⟨fun ⟨_, hd, v, hv⟩ ↦ let ⟨w, hw⟩ := outDegree_pos_iff.mp (hv ▸ hd); ⟨v, w, hw⟩,
   fun ⟨u, v, huv⟩ ↦ ⟨D.outDegree u, outDegree_pos_iff.mpr ⟨v, huv⟩, u, rfl⟩⟩

private lemma pseudoInSet_nonempty_iff (D : Digraph V) :
    {d : ℕ | 0 < d ∧ ∃ v : V, D.inDegree v = d}.Nonempty ↔ ∃ u v, D.Adj u v :=
  ⟨fun ⟨_, hd, v, hv⟩ ↦ let ⟨u, hu⟩ := inDegree_pos_iff.mp (hv ▸ hd); ⟨u, v, hu⟩,
   fun ⟨u, v, huv⟩ ↦ ⟨D.inDegree v, inDegree_pos_iff.mpr ⟨u, huv⟩, v, rfl⟩⟩

private lemma pseudoSemiSet_nonempty_iff (D : Digraph V) :
    {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d ∨ D.inDegree v = d}.Nonempty ↔
      ∃ u v, D.Adj u v := by
  refine ⟨?_, fun ⟨u, v, huv⟩ ↦ ⟨D.outDegree u, outDegree_pos_iff.mpr ⟨v, huv⟩, u, .inl rfl⟩⟩
  rintro ⟨_, hd, v, hv | hv⟩
  · obtain ⟨w, hw⟩ := outDegree_pos_iff.mp (hv ▸ hd); exact ⟨v, w, hw⟩
  · obtain ⟨u, hu⟩ := inDegree_pos_iff.mp (hv ▸ hd); exact ⟨u, v, hu⟩

/-- `D.pseudoOutDegree` is positive if and only if `D` has at least one arc. -/
theorem pseudoOutDegree_pos_iff {D : Digraph V} : 0 < D.pseudoOutDegree ↔ ∃ u v, D.Adj u v :=
  (sInf_pos_iff_nonempty fun _ ↦ And.left).trans (pseudoOutSet_nonempty_iff D)

/-- `D.pseudoInDegree` is positive if and only if `D` has at least one arc. -/
theorem pseudoInDegree_pos_iff {D : Digraph V} : 0 < D.pseudoInDegree ↔ ∃ u v, D.Adj u v :=
  (sInf_pos_iff_nonempty fun _ ↦ And.left).trans (pseudoInSet_nonempty_iff D)

/-- `D.minPseudoSemidegree` equals the infimum of all positive outdegrees and indegrees of `D`
(with `sInf ∅ = 0` when `D` has no arcs). -/
theorem minPseudoSemidegree_eq_sInf (D : Digraph V) :
    D.minPseudoSemidegree =
      sInf {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d ∨ D.inDegree v = d} := by
  set S : Set ℕ := {d : ℕ | 0 < d ∧ ∃ v : V, D.outDegree v = d ∨ D.inDegree v = d}
  by_cases hadj : ∃ u v, D.Adj u v
  · have hD : D ≠ ⊥ := by rintro rfl; rcases hadj with ⟨_, _, h⟩; exact h
    have hne : S.Nonempty := (pseudoSemiSet_nonempty_iff D).mpr hadj
    apply le_antisymm
    · obtain ⟨hpos, v, hv | hv⟩ := Nat.sInf_mem hne
      · rcases ((le_minPseudoSemidegree_iff hD).mp le_rfl v).1 with h0 | hle
        · omega
        · exact hle.trans_eq hv
      · rcases ((le_minPseudoSemidegree_iff hD).mp le_rfl v).2 with h0 | hle
        · omega
        · exact hle.trans_eq hv
    · rw [le_minPseudoSemidegree_iff hD]
      intro v
      refine ⟨?_, ?_⟩
      · by_cases h0 : D.outDegree v = 0
        exacts [.inl h0, .inr (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, v, .inl rfl⟩)]
      · by_cases h0 : D.inDegree v = 0
        exacts [.inl h0, .inr (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, v, .inr rfl⟩)]
  · have hD : D = ⊥ := by
      ext u v; exact ⟨fun h ↦ absurd ⟨u, v, h⟩ hadj, False.elim⟩
    have hS : S = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp ((pseudoSemiSet_nonempty_iff D).not.mpr hadj)
    rw [hD, minPseudoSemidegree_bot, hS, Nat.sInf_empty]

/-- `D.minPseudoSemidegree` is positive if and only if `D` has at least one arc. -/
theorem minPseudoSemidegree_pos_iff {D : Digraph V} :
    0 < D.minPseudoSemidegree ↔ ∃ u v, D.Adj u v := by
  rw [minPseudoSemidegree_eq_sInf]
  exact (sInf_pos_iff_nonempty fun _ ↦ And.left).trans (pseudoSemiSet_nonempty_iff D)

/-- `D.minPseudoSemidegree` equals `min D.pseudoOutDegree D.pseudoInDegree`. -/
theorem minPseudoSemidegree_eq_min (D : Digraph V) :
    D.minPseudoSemidegree = min D.pseudoOutDegree D.pseudoInDegree := by
  rw [minPseudoSemidegree_eq_sInf, pseudoOutDegree_def, pseudoInDegree_def]
  by_cases hadj : ∃ u v, D.Adj u v
  · have h1 := (pseudoOutSet_nonempty_iff D).mpr hadj
    have h2 := (pseudoInSet_nonempty_iff D).mpr hadj
    have h0 := (pseudoSemiSet_nonempty_iff D).mpr hadj
    apply le_antisymm
    · refine le_min (Nat.sInf_le ?_) (Nat.sInf_le ?_)
      · obtain ⟨hpos, v, hv⟩ := Nat.sInf_mem h1; exact ⟨hpos, v, .inl hv⟩
      · obtain ⟨hpos, v, hv⟩ := Nat.sInf_mem h2; exact ⟨hpos, v, .inr hv⟩
    · obtain ⟨hpos, v, hv | hv⟩ := Nat.sInf_mem h0
      · exact min_le_of_left_le (Nat.sInf_le ⟨hpos, v, hv⟩)
      · exact min_le_of_right_le (Nat.sInf_le ⟨hpos, v, hv⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp ((pseudoOutSet_nonempty_iff D).not.mpr hadj),
      Set.not_nonempty_iff_eq_empty.mp ((pseudoInSet_nonempty_iff D).not.mpr hadj),
      Set.not_nonempty_iff_eq_empty.mp ((pseudoSemiSet_nonempty_iff D).not.mpr hadj),
      Nat.sInf_empty, min_self]

@[simp] theorem pseudoOutDegree_reverse (D : Digraph V) :
    D.reverse.pseudoOutDegree = D.pseudoInDegree := by
  rw [pseudoOutDegree_def, pseudoInDegree_def]; simp_rw [outDegree_reverse]

@[simp] theorem pseudoInDegree_reverse (D : Digraph V) :
    D.reverse.pseudoInDegree = D.pseudoOutDegree := by
  rw [pseudoInDegree_def, pseudoOutDegree_def]; simp_rw [inDegree_reverse]

@[simp] theorem minPseudoSemidegree_reverse (D : Digraph V) :
    D.reverse.minPseudoSemidegree = D.minPseudoSemidegree := by
  rw [minPseudoSemidegree_eq_min, minPseudoSemidegree_eq_min, pseudoOutDegree_reverse,
    pseudoInDegree_reverse, min_comm]

@[simp] theorem pseudoOutDegree_bot : (⊥ : Digraph V).pseudoOutDegree = 0 := by
  rw [pseudoOutDegree_def, Set.not_nonempty_iff_eq_empty.mp
    ((pseudoOutSet_nonempty_iff (⊥ : Digraph V)).not.mpr fun ⟨_, _, h⟩ ↦ h), Nat.sInf_empty]

@[simp] theorem pseudoInDegree_bot : (⊥ : Digraph V).pseudoInDegree = 0 := by
  rw [← pseudoOutDegree_reverse, reverse_bot, pseudoOutDegree_bot]

/-- The minimum outdegree never exceeds the minimum pseudo-outdegree. -/
theorem minOutDegree_le_pseudoOutDegree (D : Digraph V) :
    D.minOutDegree ≤ D.pseudoOutDegree := by
  by_cases hadj : ∃ u v, D.Adj u v
  · obtain ⟨_, v, hv⟩ := Nat.sInf_mem ((pseudoOutSet_nonempty_iff D).mpr hadj)
    rw [← pseudoOutDegree_def] at hv; exact hv ▸ D.minOutDegree_le v
  · have hps : D.pseudoOutDegree = 0 :=
      Nat.eq_zero_of_not_pos fun h ↦ hadj (pseudoOutDegree_pos_iff.mp h)
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · rw [minOutDegree_def, Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty, hps]
    · have h0 : D.outDegree v₀ = 0 := outDegree_eq_zero_iff.mpr fun w hw ↦ hadj ⟨v₀, w, hw⟩
      exact (D.minOutDegree_le v₀).trans_eq (h0.trans hps.symm)

/-- The minimum indegree never exceeds the minimum pseudo-indegree. -/
theorem minInDegree_le_pseudoInDegree (D : Digraph V) : D.minInDegree ≤ D.pseudoInDegree := by
  simpa [minOutDegree_reverse, pseudoOutDegree_reverse] using
    D.reverse.minOutDegree_le_pseudoOutDegree

/-- Threshold characterization of `k ≤ D.minPseudoSemidegree` for `1 ≤ k`: `D` contains at least
one arc, and every vertex has outdegree `0` or at least `k`, and indegree `0` or at least `k`. -/
theorem le_minPseudoSemidegree_iff_of_one_le {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ D.minPseudoSemidegree ↔
      (∃ u v, D.Adj u v) ∧
        ∀ v, (D.outDegree v = 0 ∨ k ≤ D.outDegree v) ∧ (D.inDegree v = 0 ∨ k ≤ D.inDegree v) := by
  constructor
  · intro hkD
    have hadj := minPseudoSemidegree_pos_iff.mp (hk.trans hkD)
    have hD : D ≠ ⊥ := by rintro rfl; rcases hadj with ⟨_, _, h⟩; exact h
    exact ⟨hadj, (le_minPseudoSemidegree_iff hD).mp hkD⟩
  · rintro ⟨hadj, hall⟩
    have hD : D ≠ ⊥ := by rintro rfl; rcases hadj with ⟨_, _, h⟩; exact h
    exact (le_minPseudoSemidegree_iff hD).mpr hall

/-- If `k ≤ D.minPseudoSemidegree` and `D.Adj u v`, then `k ≤ D.outDegree u`. -/
theorem le_outDegree_of_le_minPseudoSemidegree_of_adj {D : Digraph V} {k : ℕ} {u v : V}
    (hk : k ≤ D.minPseudoSemidegree) (huv : D.Adj u v) : k ≤ D.outDegree u := by
  rw [minPseudoSemidegree_eq_sInf] at hk
  exact hk.trans (Nat.sInf_le ⟨outDegree_pos_iff.mpr ⟨v, huv⟩, u, .inl rfl⟩)

/-- If `k ≤ D.minPseudoSemidegree` and `D.Adj u v`, then `k ≤ D.inDegree v`. -/
theorem le_inDegree_of_le_minPseudoSemidegree_of_adj {D : Digraph V} {k : ℕ} {u v : V}
    (hk : k ≤ D.minPseudoSemidegree) (huv : D.Adj u v) : k ≤ D.inDegree v := by
  rw [minPseudoSemidegree_eq_sInf] at hk
  exact hk.trans (Nat.sInf_le ⟨inDegree_pos_iff.mpr ⟨u, huv⟩, v, .inr rfl⟩)

end PseudoSemidegree

section DegreeIso

/-- Digraph isomorphisms preserve minimum pseudo-outdegrees on finite vertex types. -/
theorem Iso.pseudoOutDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : E.pseudoOutDegree = D.pseudoOutDegree := by
  rw [pseudoOutDegree_def, pseudoOutDegree_def]; congr 1; ext d
  refine and_congr_right fun _ ↦
    ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨φ v, (φ.outDegree_eq v).trans hv⟩⟩
  obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, (φ.outDegree_eq v).symm.trans hw⟩

/-- Digraph isomorphisms preserve minimum pseudo-indegrees on finite vertex types. -/
theorem Iso.pseudoInDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : E.pseudoInDegree = D.pseudoInDegree := by
  rw [← pseudoOutDegree_reverse, ← D.pseudoOutDegree_reverse]
  exact Iso.pseudoOutDegree_eq (D := D.reverse) (E := E.reverse)
    ⟨φ.toEquiv, fun {_ _} ↦ φ.map_rel_iff⟩

/-- Digraph isomorphisms preserve minimum pseudo-semidegrees on finite vertex types. -/
theorem Iso.minPseudoSemidegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.minPseudoSemidegree = D.minPseudoSemidegree := by
  rw [minPseudoSemidegree_eq_min, minPseudoSemidegree_eq_min, φ.pseudoOutDegree_eq,
    φ.pseudoInDegree_eq]

end DegreeIso

/-! ### Section 2: Canonical Antipaths, Alternating Vertex Lists, and Anticycles -/

private lemma bool_if_succ (b : Bool) (j : ℕ) :
    (if (j + 1) % 2 = 0 then b else !b) = if j % 2 = 0 then !b else !(!b) := by
  by_cases hpar : j % 2 = 0
  · have hs : (j + 1) % 2 ≠ 0 := by omega
    simp [hpar, hs]
  · have hs : (j + 1) % 2 = 0 := by omega
    simp [hpar, hs]
section Antipath

private lemma antipathDirs_not (b : Bool) (k : ℕ) :
    (fun i : Fin k ↦ !antipathDirs b k i) = antipathDirs (!b) k := by
  funext i; simp only [antipathDirs_apply]; split_ifs <;> rfl

@[simp, grind =] theorem antipath_adj (b : Bool) (k : ℕ) (i j : Fin (k + 1)) :
    (antipath b k).Adj i j ↔
      (j.val = i.val + 1 ∧ i.val < k ∧
          if i.val % 2 = 0 then b = true else b = false) ∨
        (i.val = j.val + 1 ∧ j.val < k ∧
          if j.val % 2 = 0 then b = false else b = true) := by
  rw [antipath_def, orientedPath_adj]; simp only [antipathDirs_apply]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · exact .inl ⟨h2, h1, by split_ifs at h3 ⊢ <;> simpa using h3⟩
  · exact .inr ⟨h2, h1, by split_ifs at h3 ⊢ <;> simpa using h3⟩
  · exact .inl ⟨h2, h1, by split_ifs at h3 ⊢ <;> simpa using h3⟩
  · exact .inr ⟨h2, h1, by split_ifs at h3 ⊢ <;> simpa using h3⟩

/-- Decidable adjacency instance for `Digraph.antipath`. -/
instance instDecidableRelAntipathAdj (b : Bool) (k : ℕ) :
    DecidableRel (antipath b k).Adj :=
  fun i j ↦ instDecidableRelOrientedPathAdj k (antipathDirs b k) i j

@[simp] theorem antipath_reverse (b : Bool) (k : ℕ) :
    (antipath b k).reverse = antipath (!b) k := by
  rw [antipath_def, orientedPath_reverse, antipathDirs_not, ← antipath_def]

/-- Every canonical antipath is an oriented (asymmetric) digraph. -/
theorem antipath_isOriented (b : Bool) (k : ℕ) :
    (antipath b k).IsOriented := (isAntiDirected_antipath b k).isOriented

/-- Every canonical antipath is acyclic. -/
theorem antipath_isAcyclic (b : Bool) (k : ℕ) :
    (antipath b k).IsAcyclic := orientedPath_isAcyclic k (antipathDirs b k)

/-- For odd length `2 * ℓ + 1`, `Fin.rev` gives an isomorphism `antipath true (2 * ℓ + 1) ≃
antipath false (2 * ℓ + 1)`. -/
def antipathOddIso (ℓ : ℕ) :
    (antipath true (2 * ℓ + 1)).Iso (antipath false (2 * ℓ + 1)) where
  toEquiv := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  map_rel_iff' := fun {i j} ↦ by
    change (antipath false (2 * ℓ + 1)).Adj i.rev j.rev ↔ (antipath true (2 * ℓ + 1)).Adj i j
    simp only [antipath_adj, Fin.val_rev]
    have hi := i.isLt; have hj := j.isLt
    constructor
    · rintro (⟨hij, hjb, hd⟩ | ⟨hij, hib, hd⟩)
      · have hp : (2 * ℓ + 1 + 1 - (i.val + 1)) % 2 = 0 ↔ j.val % 2 = 0 := by omega
        refine .inr ⟨by omega, by omega, ?_⟩; simp only [hp] at hd; simpa using hd
      · have hp : (2 * ℓ + 1 + 1 - (j.val + 1)) % 2 = 0 ↔ i.val % 2 = 0 := by omega
        refine .inl ⟨by omega, by omega, ?_⟩; simp only [hp] at hd; simpa using hd
    · rintro (⟨hij, hib, hd⟩ | ⟨hij, hjb, hd⟩)
      · have hp : (2 * ℓ + 1 + 1 - (j.val + 1)) % 2 = 0 ↔ i.val % 2 = 0 := by omega
        refine .inr ⟨by omega, by omega, ?_⟩; simp only [hp]; simpa using hd
      · have hp : (2 * ℓ + 1 + 1 - (i.val + 1)) % 2 = 0 ↔ j.val % 2 = 0 := by omega
        refine .inl ⟨by omega, by omega, ?_⟩; simp only [hp]; simpa using hd

@[simp] theorem antipathOddIso_apply (ℓ : ℕ) (i : Fin (2 * ℓ + 1 + 1)) :
    antipathOddIso ℓ i = i.rev := rfl

@[simp] theorem antipathOddIso_symm_apply (ℓ : ℕ) (i : Fin (2 * ℓ + 1 + 1)) :
    (antipathOddIso ℓ).symm i = i.rev := rfl

/-- `D.ContainsAntipath k` holds when `D` contains a copy of `antipath b k` for some `b : Bool`. -/
def ContainsAntipath {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ b : Bool, (antipath b k).ContainsCopy D

lemma containsAntipath_def {V : Type*} (D : Digraph V) (k : ℕ) :
    D.ContainsAntipath k = ∃ b : Bool, (antipath b k).ContainsCopy D := rfl

@[grind =] theorem containsAntipath_iff {V : Type*} {D : Digraph V} {k : ℕ} :
    D.ContainsAntipath k ↔ ∃ b : Bool, (antipath b k).ContainsCopy D := .rfl

/-- For odd `2 * ℓ + 1`, `D.ContainsAntipath (2 * ℓ + 1)` holds iff `D` contains
`antipath true (2 * ℓ + 1)`. -/
theorem containsAntipath_odd_iff {V : Type*} (D : Digraph V) (ℓ : ℕ) :
    D.ContainsAntipath (2 * ℓ + 1) ↔ (antipath true (2 * ℓ + 1)).ContainsCopy D := by
  rw [containsAntipath_iff]; refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨true, h⟩⟩
  cases b; exacts [(antipathOddIso ℓ).containsCopy_iff_left.mpr hb, hb]

@[simp] theorem containsAntipath_reverse_iff {V : Type*} (D : Digraph V) (k : ℕ) :
    D.reverse.ContainsAntipath k ↔ D.ContainsAntipath k := by
  simp only [containsAntipath_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨!b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨!b, ?_⟩⟩
  · rwa [← antipath_reverse, ← containsCopy_reverse_iff, reverse_reverse]
  · rw [← antipath_reverse, containsCopy_reverse_iff]; exact hb

/-- Digraph isomorphisms preserve and reflect `ContainsAntipath`. -/
theorem Iso.containsAntipath_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) : D.ContainsAntipath k ↔ E.ContainsAntipath k :=
  exists_congr fun _ ↦ φ.containsCopy_iff_right

/-- Monotonicity of `ContainsAntipath` under spanning subdigraph inclusion. -/
theorem ContainsAntipath.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {k : ℕ}
    (h : D₁.ContainsAntipath k) : D₂.ContainsAntipath k :=
  let ⟨b, hb⟩ := h; ⟨b, hb.trans (.of_le hle)⟩

/-- Canonical prefix embedding of `antipath b m'` into `antipath b m` whenever `m' ≤ m`. -/
def Copy.antipathCastLE {m' m : ℕ} (hle : m' ≤ m) (b : Bool) :
    (antipath b m').Copy (antipath b m) where
  toHom :=
    ⟨Fin.castLE (Nat.succ_le_succ hle), fun {i j} hij ↦ by
      rw [antipath_adj] at hij ⊢
      rcases hij with ⟨hij, hi, hd⟩ | ⟨hij, hj, hd⟩
      · exact .inl ⟨by simpa using hij, lt_of_lt_of_le hi hle, by simpa using hd⟩
      · exact .inr ⟨by simpa using hij, lt_of_lt_of_le hj hle, by simpa using hd⟩⟩
  injective' := Fin.castLE_injective (Nat.succ_le_succ hle)

@[simp] theorem Copy.antipathCastLE_apply {m' m : ℕ} (hle : m' ≤ m) (b : Bool)
    (i : Fin (m' + 1)) : Copy.antipathCastLE hle b i = Fin.castLE (Nat.succ_le_succ hle) i := rfl

/-- Antipath containment is downward closed in length (`m' ≤ m`). -/
theorem ContainsAntipath.of_le {V : Type*} {D : Digraph V} {m' m : ℕ} (hle : m' ≤ m)
    (h : D.ContainsAntipath m) : D.ContainsAntipath m' :=
  let ⟨b, hb⟩ := h; ⟨b, ContainsCopy.trans ⟨Copy.antipathCastLE hle b⟩ hb⟩

/-- Digraph isomorphisms preserve and reflect anti-directedness. -/
theorem Iso.isAntiDirected_iff {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsAntiDirected ↔ E.IsAntiDirected := by
  refine ⟨fun h x y z ⟨hxy, hyz⟩ ↦ ?_,
    fun h u v w ⟨huv, hvw⟩ ↦ h (φ u) (φ v) (φ w) ⟨φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw⟩⟩
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  obtain ⟨w, rfl⟩ := φ.surjective z; exact h u v w ⟨φ.map_rel_iff.mp hxy, φ.map_rel_iff.mp hyz⟩

private lemma eq_antipathDirs_of_alternating {k : ℕ} {dirs : Fin k → Bool}
    (halt : ∀ (i : ℕ) (hi : i + 1 < k), dirs ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ dirs ⟨i + 1, hi⟩) :
    ∃ b : Bool, dirs = antipathDirs b k := by
  cases k with
  | zero => exact ⟨true, funext fun i ↦ i.elim0⟩
  | succ m =>
    refine ⟨dirs 0, funext fun i ↦ ?_⟩
    have hstep : ∀ (t : ℕ) (ht : t < m + 1),
        dirs ⟨t, ht⟩ = if t % 2 = 0 then dirs 0 else !dirs 0 := fun t ht ↦ by
      induction t with
      | zero => rfl
      | succ j ih =>
        have hne := halt j ht; rw [ih (Nat.lt_of_succ_lt ht)] at hne; rw [bool_if_succ]
        cases h0 : dirs 0 <;> by_cases hp : j % 2 = 0 <;>
          cases h1 : dirs ⟨j + 1, ht⟩ <;> simp_all
    exact hstep i.val i.isLt

/-- Any anti-directed oriented path `P` on a nonempty finite type `U` whose copy embeds into `D`
witnesses `D.ContainsAntipath (Fintype.card U - 1)`. -/
theorem IsOrientedPath.containsAntipath_of_isAntiDirected {U V : Type*} [Fintype U]
    {P : Digraph U} {D : Digraph V} (hP : P.IsOrientedPath) (hanti : P.IsAntiDirected)
    (hcopy : P.ContainsCopy D) (hne : 1 ≤ Fintype.card U) :
    D.ContainsAntipath (Fintype.card U - 1) := by
  obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath hne
  obtain ⟨b, hb⟩ := eq_antipathDirs_of_alternating
    (isAntiDirected_orientedPath_iff.mp (φ.isAntiDirected_iff.mp hanti))
  rw [hb, ← antipath_def] at φ
  exact ⟨b, φ.containsCopy_iff_left.mp hcopy⟩

/-- `D` contains a `k`-antipath iff it contains a copy of some anti-directed oriented path on
`k + 1` vertices. -/
theorem containsAntipath_iff_exists_isOrientedPath_isAntiDirected.{u, v} {V : Type u}
    (D : Digraph V) (k : ℕ) :
    D.ContainsAntipath k ↔
      ∃ (U : Type v) (_ : Fintype U) (P : Digraph U),
        P.IsOrientedPath ∧ P.IsAntiDirected ∧ Fintype.card U = k + 1 ∧ P.ContainsCopy D := by
  constructor
  · rintro ⟨b, hcopy⟩
    let e : Fin (k + 1) ≃ ULift.{v} (Fin (k + 1)) := Equiv.ulift.symm
    let P := (antipath b k).mapEquiv e
    have φ := (antipath b k).isoMapEquiv e
    exact ⟨ULift.{v} (Fin (k + 1)), inferInstance, P,
      φ.isOrientedPath_iff.mp (isOrientedPath_antipath b k),
      φ.isAntiDirected_iff.mp (isAntiDirected_antipath b k),
      by simp, φ.containsCopy_iff_left.mp hcopy⟩
  · rintro ⟨_, _, _, hP, hanti, hcard, hcopy⟩
    simpa [hcard] using hP.containsAntipath_of_isAntiDirected hanti hcopy (by omega)
end Antipath

section AlternatingList
variable {V : Type*}
/-- Recursive alternating-arc chain predicate on `List V` starting with direction `b : Bool`. -/
def IsAlternatingChain (D : Digraph V) : Bool → List V → Prop
  | _, [] => True
  | _, [_] => True
  | b, u :: v :: xs => (if b then D.Adj u v else D.Adj v u) ∧ D.IsAlternatingChain (!b) (v :: xs)

@[simp] theorem isAlternatingChain_nil (D : Digraph V) (b : Bool) :
    D.IsAlternatingChain b [] := trivial

@[simp] theorem isAlternatingChain_singleton (D : Digraph V) (b : Bool) (v : V) :
    D.IsAlternatingChain b [v] := trivial

@[simp] theorem isAlternatingChain_cons_cons (D : Digraph V) (b : Bool) (u v : V)
    (xs : List V) :
    D.IsAlternatingChain b (u :: v :: xs) ↔
      (if b then D.Adj u v else D.Adj v u) ∧ D.IsAlternatingChain (!b) (v :: xs) := .rfl

/-- Index-wise characterization of `Digraph.IsAlternatingChain`. -/
theorem isAlternatingChain_iff_forall_getElem {D : Digraph V} {b : Bool} {L : List V} :
    D.IsAlternatingChain b L ↔
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        if (if i % 2 = 0 then b else !b) then D.Adj L[i] L[i + 1] else D.Adj L[i + 1] L[i] := by
  induction L generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [isAlternatingChain_cons_cons, ih]
      refine ⟨fun ⟨hxy, htail⟩ i hi ↦ ?_, fun h ↦ ⟨by simpa using h 0 (by simp), fun j hj ↦ ?_⟩⟩
      · cases i with
        | zero => simpa using hxy
        | succ j =>
          have hs := htail j (by simpa using hi)
          simp only [List.getElem_cons_succ, bool_if_succ] at hs ⊢; exact hs
      · have hs := h (j + 1) (by simpa using hj)
        simp only [List.getElem_cons_succ, bool_if_succ] at hs ⊢; exact hs

@[simp] theorem isAlternatingChain_reverse_iff {D : Digraph V} {b : Bool} {L : List V} :
    D.reverse.IsAlternatingChain b L ↔ D.IsAlternatingChain (!b) L := by
  induction L generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [isAlternatingChain_cons_cons, isAlternatingChain_cons_cons, ih, Bool.not_not]
      cases b <;> simp [reverse_adj]

/-- Taking a prefix of length `m` preserves `Digraph.IsAlternatingChain`. -/
theorem IsAlternatingChain.take {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingChain b L) (m : ℕ) : D.IsAlternatingChain b (L.take m) := by
  rw [isAlternatingChain_iff_forall_getElem] at h ⊢; intro i hi
  have hiL : i + 1 < L.length := lt_of_lt_of_le hi (List.length_take_le' m L)
  simpa [List.getElem_take] using h i hiL

/-- Dropping the first `m` elements of an alternating chain shifts parity by `m % 2`. -/
theorem IsAlternatingChain.drop {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingChain b L) (m : ℕ) :
    D.IsAlternatingChain (if m % 2 = 0 then b else !b) (L.drop m) := by
  rw [isAlternatingChain_iff_forall_getElem] at h ⊢; intro i hi; rw [List.length_drop] at hi
  have hpar : (m + i) % 2 = 0 ↔ (m % 2 = 0 ↔ i % 2 = 0) := by omega
  have hdir : (if i % 2 = 0 then (if m % 2 = 0 then b else !b) else
      !(if m % 2 = 0 then b else !b)) = if (m + i) % 2 = 0 then b else !b := by
    by_cases hm : m % 2 = 0 <;> by_cases hi2 : i % 2 = 0 <;> simp [hm, hi2, hpar]
  rw [hdir]; simpa [List.getElem_drop, Nat.add_assoc] using h (m + i) (by omega)

private lemma isAlternatingChain_append_tail {D : Digraph V} :
    ∀ (b₁ : Bool) (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      D.IsAlternatingChain b₁ L₁ →
      D.IsAlternatingChain (if (L₁.length - 1) % 2 = 0 then b₁ else !b₁) L₂ →
      L₁.getLast h₁ = L₂.head h₂ → D.IsAlternatingChain b₁ (L₁ ++ L₂.tail)
  | _, [], _, h₁, _, _, _, _ => absurd rfl h₁
  | _, [x], L₂, _, h₂, _, hc₂, hjoin => by
    cases L₂ with
    | nil => exact absurd rfl h₂
    | cons _ _ =>
      simp only [List.head_cons, List.getLast_singleton] at hjoin; simpa [hjoin] using hc₂
  | b₁, _ :: y :: xs, L₂, _, h₂, hc₁, hc₂, hjoin => by
    rw [List.cons_append, List.cons_append, isAlternatingChain_cons_cons]
    rw [isAlternatingChain_cons_cons] at hc₁
    refine ⟨hc₁.1, isAlternatingChain_append_tail (!b₁) (y :: xs) L₂ (List.cons_ne_nil _ _) h₂
      hc₁.2 ?_ (by simpa [List.getLast_cons (List.cons_ne_nil y xs)] using hjoin)⟩
    simp only [List.length_cons, Nat.add_sub_cancel] at hc₂ ⊢
    by_cases hpar : xs.length % 2 = 0
    · have hs : (xs.length + 1) % 2 ≠ 0 := by omega
      simpa [hpar, hs] using hc₂
    · have hs : (xs.length + 1) % 2 = 0 := by omega
      simpa [hpar, hs] using hc₂

/-- A nonempty duplicate-free vertex list satisfying `D.IsAlternatingChain b L`. -/
def IsAlternatingList (D : Digraph V) (b : Bool) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ D.IsAlternatingChain b L

lemma isAlternatingList_def (D : Digraph V) (b : Bool) (L : List V) :
    D.IsAlternatingList b L = (L ≠ [] ∧ L.Nodup ∧ D.IsAlternatingChain b L) := rfl

@[simp, grind =] theorem isAlternatingList_iff {D : Digraph V} {b : Bool} {L : List V} :
    D.IsAlternatingList b L ↔ L ≠ [] ∧ L.Nodup ∧ D.IsAlternatingChain b L := .rfl

theorem IsAlternatingList.ne_nil {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : L ≠ [] := h.1

theorem IsAlternatingList.nodup {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : L.Nodup := h.2.1

theorem IsAlternatingList.isAlternatingChain {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : D.IsAlternatingChain b L := h.2.2

theorem IsAlternatingList.length_pos {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : 0 < L.length := List.length_pos_iff.mpr h.ne_nil

/-- Every singleton vertex list `[v]` is an alternating list. -/
theorem isAlternatingList_singleton (D : Digraph V) (b : Bool) (v : V) :
    D.IsAlternatingList b [v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton v, isAlternatingChain_singleton D b v⟩

/-- A two-vertex pair `[u, v]` of distinct adjacent vertices forms an alternating list. -/
theorem isAlternatingList_pair {D : Digraph V} {b : Bool} {u v : V} (hne : u ≠ v)
    (hadj : if b then D.Adj u v else D.Adj v u) : D.IsAlternatingList b [u, v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton v⟩,
    hadj, isAlternatingChain_singleton D _ v⟩

/-- Index-wise characterization of `Digraph.IsAlternatingList`. -/
theorem isAlternatingList_iff_forall_getElem {D : Digraph V} {b : Bool} {L : List V} :
    D.IsAlternatingList b L ↔
      L ≠ [] ∧ L.Nodup ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length),
          if (if i % 2 = 0 then b else !b) then D.Adj L[i] L[i + 1] else D.Adj L[i + 1] L[i] := by
  rw [isAlternatingList_iff, isAlternatingChain_iff_forall_getElem]

/-- Alternating lists are preserved under spanning subdigraph inclusion. -/
theorem IsAlternatingList.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {b : Bool} {L : List V}
    (h : D₁.IsAlternatingList b L) : D₂.IsAlternatingList b L := by
  rw [isAlternatingList_iff_forall_getElem] at h ⊢; refine ⟨h.1, h.2.1, fun i hi ↦ ?_⟩
  have hstep := h.2.2 i hi; split_ifs at hstep ⊢ <;> exact hle hstep

theorem isAlternatingList_reverse_iff {D : Digraph V} {b : Bool} {L : List V} :
    D.reverse.IsAlternatingList b L ↔ D.IsAlternatingList (!b) L := by
  simp only [isAlternatingList_iff, isAlternatingChain_reverse_iff]

/-- Lifting an alternating list from `D.induce S` along `Subtype.val`. -/
theorem IsAlternatingList.map_subtypeVal {D : Digraph V} {S : Set V} {b : Bool} {L : List S}
    (h : (D.induce S).IsAlternatingList b L) : D.IsAlternatingList b (L.map Subtype.val) := by
  rw [isAlternatingList_iff_forall_getElem] at h ⊢
  refine ⟨fun hnil ↦ h.1 (List.map_eq_nil_iff.mp hnil), h.2.1.map Subtype.val_injective,
    fun i hi ↦ ?_⟩
  rw [List.length_map] at hi; have hstep := h.2.2 i hi
  simp only [List.getElem_map]; split_ifs at hstep ⊢ <;> exact induce_adj.mp hstep

/-- Taking a nonempty prefix `L.take m` (`1 ≤ m`) preserves `IsAlternatingList`. -/
theorem IsAlternatingList.take {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) {m : ℕ} (hm : 1 ≤ m) :
    D.IsAlternatingList b (L.take m) :=
  ⟨fun hnil ↦ by
    have := h.length_pos
    have h0 : (L.take m).length = 0 := by simp [hnil]
    rw [List.length_take] at h0; omega,
   h.nodup.sublist (List.take_sublist m L), h.isAlternatingChain.take m⟩

/-- Dropping a proper prefix `L.drop m` (`m < L.length`) yields an alternating list with shifted
parity. -/
theorem IsAlternatingList.drop {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) {m : ℕ} (hm : m < L.length) :
    D.IsAlternatingList (if m % 2 = 0 then b else !b) (L.drop m) :=
  ⟨fun hnil ↦ by
    have h0 : (L.drop m).length = 0 := by simp [hnil]
    rw [List.length_drop] at h0; omega,
   h.nodup.sublist (List.drop_sublist m L), h.isAlternatingChain.drop m⟩

/-- Prepending a fresh vertex `u ∉ L` extends an alternating list on the left. -/
theorem IsAlternatingList.cons {D : Digraph V} {b : Bool} {u : V} {L : List V}
    (hL : D.IsAlternatingList (!b) L) (hu : u ∉ L)
    (hadj : if b then D.Adj u (L.head hL.ne_nil) else D.Adj (L.head hL.ne_nil) u) :
    D.IsAlternatingList b (u :: L) := by
  cases L with
  | nil => exact absurd rfl hL.ne_nil
  | cons v vs =>
    exact ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hL.nodup⟩, hadj, hL.isAlternatingChain⟩

/-- Splicing two alternating lists `L₁` and `L₂` sharing only `L₁.getLast = L₂.head` with
compatible parity yields an alternating list `L₁ ++ L₂.tail`. -/
theorem IsAlternatingList.append_tail {D : Digraph V} {b₁ b₂ : Bool} {L₁ L₂ : List V}
    (h₁ : D.IsAlternatingList b₁ L₁) (h₂ : D.IsAlternatingList b₂ L₂)
    (hjoin : L₁.getLast h₁.ne_nil = L₂.head h₂.ne_nil) (hdisj : List.Disjoint L₁ L₂.tail)
    (hdir : b₂ = if (L₁.length - 1) % 2 = 0 then b₁ else !b₁) :
    D.IsAlternatingList b₁ (L₁ ++ L₂.tail) :=
  ⟨List.append_ne_nil_of_left_ne_nil h₁.ne_nil _,
   List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup.tail, List.disjoint_iff_ne.mp hdisj⟩,
   isAlternatingChain_append_tail b₁ L₁ L₂ h₁.ne_nil h₂.ne_nil h₁.isAlternatingChain
     (hdir ▸ h₂.isAlternatingChain) hjoin⟩

/-- Canonical antipath copy `(antipath b (L.length - 1)).Copy D` from an alternating list `L`. -/
def IsAlternatingList.copy {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : (antipath b (L.length - 1)).Copy D where
  toHom :=
    ⟨fun i ↦ L[i.val]'(by have := h.length_pos; have := i.isLt; omega),
    fun {i j} hij ↦ by
      rw [antipath_adj] at hij
      have hall := (isAlternatingList_iff_forall_getElem.mp h).2.2
      rcases hij with ⟨hij, hi, hd⟩ | ⟨hij, hj, hd⟩
      · have hstep := hall i.val (by have := h.length_pos; omega)
        by_cases hp : i.val % 2 = 0 <;> simp_all
      · have hstep := hall j.val (by have := h.length_pos; omega)
        by_cases hp : j.val % 2 = 0 <;> simp_all⟩
  injective' := fun {i j} hij ↦ Fin.ext (h.nodup.getElem_inj_iff.1 hij)

@[simp] theorem IsAlternatingList.copy_apply {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) (i : Fin (L.length - 1 + 1)) :
    h.copy i = L[i.val]'(by have := h.length_pos; have := i.isLt; omega) := rfl

theorem IsAlternatingList.copy_zero {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : h.copy 0 = L.head h.ne_nil := by simp [List.head_eq_getElem]

theorem IsAlternatingList.copy_last {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) :
    h.copy (Fin.last (L.length - 1)) = L.getLast h.ne_nil := by simp [List.getLast_eq_getElem]

/-- Every alternating list `L` in `D` witnesses `D.ContainsAntipath (L.length - 1)`. -/
theorem IsAlternatingList.containsAntipath {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) : D.ContainsAntipath (L.length - 1) := ⟨b, ⟨h.copy⟩⟩

/-- An alternating list `L` of length at least `k + 1` witnesses `D.ContainsAntipath k`. -/
theorem IsAlternatingList.containsAntipath_of_le {D : Digraph V} {b : Bool} {L : List V}
    (h : D.IsAlternatingList b L) {k : ℕ} (hk : k + 1 ≤ L.length) : D.ContainsAntipath k :=
  h.containsAntipath.of_le (by omega)

/-- Extract the vertex list `List.ofFn f` from an antipath copy `f : (antipath b k).Copy D`. -/
def Copy.toAlternatingList {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (antipath b k).Copy D) : List V := List.ofFn f

lemma Copy.toAlternatingList_def {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (antipath b k).Copy D) : f.toAlternatingList = List.ofFn f := rfl

/-- The vertex list `List.ofFn f` of an antipath copy is an alternating list of length `k + 1`. -/
theorem Copy.isAlternatingList_toAlternatingList {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (antipath b k).Copy D) : D.IsAlternatingList b f.toAlternatingList := by
  rw [Copy.toAlternatingList_def, isAlternatingList_iff_forall_getElem]
  refine ⟨?_, List.nodup_ofFn.mpr f.injective, fun i hi ↦ ?_⟩
  · intro hnil; have hlen := congrArg List.length hnil; simp at hlen
  · rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; have hik : i < k := by omega
    by_cases hd : (if i % 2 = 0 then b else !b) = true
    · simp only [hd, ↓reduceIte]
      refine f.map_adj ((antipath_adj b k ⟨i, Nat.lt_succ_of_lt hik⟩ ⟨i + 1, hi⟩).mpr (.inl
        ⟨rfl, hik, ?_⟩))
      by_cases hp : i % 2 = 0 <;> simp_all
    · simp only [hd]
      refine f.map_adj ((antipath_adj b k ⟨i + 1, hi⟩ ⟨i, Nat.lt_succ_of_lt hik⟩).mpr (.inr
        ⟨rfl, hik, ?_⟩))
      by_cases hp : i % 2 = 0 <;> simp_all

/-- `D` contains a `k`-antipath iff it admits an alternating vertex list of length `k + 1`. -/
theorem containsAntipath_iff_exists_isAlternatingList (D : Digraph V) (k : ℕ) :
    D.ContainsAntipath k ↔ ∃ b L, D.IsAlternatingList b L ∧ L.length = k + 1 :=
  ⟨fun ⟨b, ⟨f⟩⟩ ↦ ⟨b, f.toAlternatingList, f.isAlternatingList_toAlternatingList,
      by simp [Copy.toAlternatingList_def]⟩,
   fun ⟨_, L, hL, hlen⟩ ↦ by simpa [hlen] using hL.containsAntipath⟩

end AlternatingList

section Anticycle
/-- The alternating orientation tuple on `ZMod (2 * m)` sending `i` to `decide (i.val % 2 = 0)`. -/
def anticycleDirs (m : ℕ) : ZMod (2 * m) → Bool := fun i ↦ decide (i.val % 2 = 0)

lemma anticycleDirs_def (m : ℕ) :
    anticycleDirs m = fun i : ZMod (2 * m) ↦ decide (i.val % 2 = 0) := rfl

@[simp, grind =] theorem anticycleDirs_apply (m : ℕ) (i : ZMod (2 * m)) :
    anticycleDirs m i = decide (i.val % 2 = 0) := rfl

private lemma anticycleDirs_add_one (m : ℕ) (i : ZMod (2 * m)) :
    anticycleDirs m (i + 1) = !anticycleDirs m i := by
  have hmod : (i + 1).val % 2 = (i.val + 1) % 2 := by
    cases m with
    | zero => change ((i : ℤ) + 1).natAbs % 2 = ((i : ℤ).natAbs + 1) % 2; omega
    | succ k =>
      have h2 : 1 < 2 * (k + 1) := by omega
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h2,
        Nat.mod_mod_of_dvd _ ⟨k + 1, rfl⟩]
  simp only [anticycleDirs_apply, hmod]
  by_cases hpar : i.val % 2 = 0
  · have hs : (i.val + 1) % 2 ≠ 0 := by omega
    simp [hpar, hs]
  · have hs : (i.val + 1) % 2 = 0 := by omega
    simp [hpar, hs]

/-- Canonical even anticycle on `ZMod (2 * m)` with alternating arc orientations. -/
def anticycle (m : ℕ) : Digraph (ZMod (2 * m)) := orientedCycle (2 * m) (anticycleDirs m)

lemma anticycle_def (m : ℕ) : anticycle m = orientedCycle (2 * m) (anticycleDirs m) := rfl

@[simp, grind =] theorem anticycle_adj (m : ℕ) (i j : ZMod (2 * m)) :
    (anticycle m).Adj i j ↔
      (j = i + 1 ∧ i.val % 2 = 0) ∨ (i = j + 1 ∧ j.val % 2 = 1) := by
  rw [anticycle_def, orientedCycle_adj]; simp [anticycleDirs_apply]

/-- Decidable adjacency instance for `Digraph.anticycle`. -/
instance instDecidableRelAnticycleAdj (m : ℕ) : DecidableRel (anticycle m).Adj :=
  fun i j ↦ instDecidableRelOrientedCycleAdj (2 * m) (anticycleDirs m) i j

/-- For `2 ≤ m`, `anticycle m` is an oriented cycle on `2 * m` vertices. -/
theorem anticycle_isOrientedCycle {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (anticycle m).IsOrientedCycle := isOrientedCycle_orientedCycle (by omega) (anticycleDirs m)

/-- Every canonical anticycle is anti-directed. -/
theorem anticycle_isAntiDirected (m : ℕ) : (anticycle m).IsAntiDirected := by
  intro u v w ⟨huv, hvw⟩; rw [anticycle_def, orientedCycle_adj] at huv hvw
  rcases huv with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hvw with ⟨_, h2⟩ | ⟨h2, h2'⟩
  · rw [anticycleDirs_add_one, h1] at h2; cases h2
  · have hu : u = w := add_right_cancel h2; subst hu; rw [h1] at h2'; cases h2'
  · rw [h1] at h2; cases h2
  · rw [h2, anticycleDirs_add_one, h2'] at h1; cases h1

/-- Every canonical anticycle is an oriented (asymmetric) digraph. -/
theorem anticycle_isOriented (m : ℕ) : (anticycle m).IsOriented :=
  (anticycle_isAntiDirected m).isOriented

/-- Shifting by `1` in `ZMod (2 * m)` gives an isomorphism `(anticycle m).reverse ≃ anticycle m`.
-/
def anticycleReverseIso (m : ℕ) : (anticycle m).reverse.Iso (anticycle m) where
  toEquiv := Equiv.addRight (1 : ZMod (2 * m))
  map_rel_iff' := fun {i j} ↦ by
    change (anticycle m).Adj (i + 1) (j + 1) ↔ (anticycle m).Adj j i
    rw [anticycle_def, orientedCycle_adj, orientedCycle_adj]
    simp only [anticycleDirs_add_one, add_left_inj, Bool.not_eq_true',
      Bool.not_eq_false', or_comm]

@[simp] theorem anticycleReverseIso_apply (m : ℕ) (i : ZMod (2 * m)) :
    anticycleReverseIso m i = i + 1 := rfl

@[simp] theorem anticycleReverseIso_symm_apply (m : ℕ) (i : ZMod (2 * m)) :
    (anticycleReverseIso m).symm i = i - 1 := by
  change i + (-1) = i - 1; rw [sub_eq_add_neg]

/-- `D.ContainsAnticycle n` holds when `n` is even, `4 ≤ n`, and `D` contains
`anticycle (n / 2)`. -/
def ContainsAnticycle {V : Type*} (D : Digraph V) (n : ℕ) : Prop :=
  Even n ∧ 4 ≤ n ∧ (anticycle (n / 2)).ContainsCopy D

lemma containsAnticycle_def {V : Type*} (D : Digraph V) (n : ℕ) :
    D.ContainsAnticycle n = (Even n ∧ 4 ≤ n ∧ (anticycle (n / 2)).ContainsCopy D) := rfl

@[grind =] theorem containsAnticycle_iff {V : Type*} {D : Digraph V} {n : ℕ} :
    D.ContainsAnticycle n ↔ Even n ∧ 4 ≤ n ∧ (anticycle (n / 2)).ContainsCopy D := .rfl

@[simp] theorem containsAnticycle_reverse_iff {V : Type*} (D : Digraph V) (n : ℕ) :
    D.reverse.ContainsAnticycle n ↔ D.ContainsAnticycle n := by
  simp only [containsAnticycle_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← (anticycleReverseIso (n / 2)).containsCopy_iff_left, containsCopy_reverse_iff]

/-- Digraph isomorphisms preserve and reflect `ContainsAnticycle`. -/
theorem Iso.containsAnticycle_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (n : ℕ) : D.ContainsAnticycle n ↔ E.ContainsAnticycle n :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ φ.containsCopy_iff_right

/-- Monotonicity of `ContainsAnticycle` under spanning subdigraph inclusion. -/
theorem ContainsAnticycle.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {n : ℕ}
    (h : D₁.ContainsAnticycle n) : D₂.ContainsAnticycle n := ⟨h.1, h.2.1, h.2.2.trans (.of_le hle)⟩

private lemma antipath_containsCopy_congr {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (b : Bool) (h : (antipath b k₁).ContainsCopy D) : (antipath b k₂).ContainsCopy D :=
  hk ▸ h

/-- Every `n`-anticycle contains an `(n - 1)`-antipath. -/
theorem ContainsAnticycle.containsAntipath {V : Type*} {D : Digraph V} {n : ℕ}
    (h : D.ContainsAnticycle n) : D.ContainsAntipath (n - 1) := by
  rcases h with ⟨heven, hn4, hcopy⟩
  let m := n / 2; have hm2 : 2 * m = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hseg := containsCopy_orientedPath_orientedCycleSegment (anticycleDirs m) 0
    (len := 2 * m) (by omega) le_rfl
  have hdir : orientedCycleSegment (2 * m) (anticycleDirs m) 0 (2 * m) =
      antipathDirs true (2 * m - 1) := by
    funext i; have hi : i.val < 2 * m := by have := i.isLt; omega
    simp only [orientedCycleSegment_apply, zero_add, anticycleDirs_apply, antipathDirs_apply,
      ZMod.val_natCast_of_lt hi]
    split_ifs with hpar <;> simp [hpar]
  rw [hdir, ← antipath_def, ← anticycle_def] at hseg
  exact ⟨true, (antipath_containsCopy_congr (by omega) true hseg).trans hcopy⟩

private lemma isAntiDirected_orientedCycle_iso_anticycle {m : ℕ} (hm : 2 ≤ m)
    {dirs : ZMod (2 * m) → Bool} (hanti : (orientedCycle (2 * m) dirs).IsAntiDirected) :
    Nonempty ((orientedCycle (2 * m) dirs).Iso (anticycle m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have halt : ∀ i : ZMod (2 * m), dirs (i + 1) = !dirs i := fun i ↦ by
    cases h0 : dirs i <;> cases h1 : dirs (i + 1)
    · exfalso; refine hanti (i + 1 + 1) (i + 1) i ⟨?_, ?_⟩ <;>
        [exact (orientedCycle_adj _ _ _ _).mpr (.inr ⟨rfl, h1⟩);
         exact (orientedCycle_adj _ _ _ _).mpr (.inr ⟨rfl, h0⟩)]
    · rfl
    · rfl
    · exfalso; refine hanti i (i + 1) (i + 1 + 1) ⟨?_, ?_⟩ <;>
        [exact (orientedCycle_adj _ _ _ _).mpr (.inl ⟨rfl, h0⟩);
         exact (orientedCycle_adj _ _ _ _).mpr (.inl ⟨rfl, h1⟩)]
  have hval : ∀ (t : ℕ), dirs (t : ZMod (2 * m)) = if t % 2 = 0 then dirs 0 else !dirs 0 := by
    intro t; induction t with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, halt, ih, bool_if_succ]; cases h0 : dirs 0 <;> split_ifs <;> rfl
  have hdirs_all : ∀ i : ZMod (2 * m),
      dirs i = if dirs 0 then anticycleDirs m i else !anticycleDirs m i := fun i ↦ by
    have hi := hval i.val; rw [ZMod.natCast_zmod_val] at hi; rw [hi, anticycleDirs_apply]
    cases hd0 : dirs 0 <;> by_cases hpar : i.val % 2 = 0 <;> simp [hpar]
  cases hd0 : dirs 0
  · have hEq : orientedCycle (2 * m) dirs = (anticycle m).reverse := by
      rw [anticycle_def, orientedCycle_reverse]; congr 1; funext i; simpa [hd0] using hdirs_all i
    exact hEq ▸ ⟨anticycleReverseIso m⟩
  · have hEq : orientedCycle (2 * m) dirs = anticycle m := by
      rw [anticycle_def]; congr 1; funext i; simpa [hd0] using hdirs_all i
    exact hEq ▸ ⟨RelIso.refl _⟩

private lemma orientedCycle_iso_anticycle_of_eq {n m : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m)
    {dirs : ZMod n → Bool} (hanti : (orientedCycle n dirs).IsAntiDirected) :
    Nonempty ((orientedCycle n dirs).Iso (anticycle m)) := by
  subst hn; exact isAntiDirected_orientedCycle_iso_anticycle hm hanti

/-- Any anti-directed oriented cycle `C` on `U` whose copy embeds into `D` witnesses
`D.ContainsAnticycle (Fintype.card U)`. -/
theorem IsOrientedCycle.containsAnticycle_of_isAntiDirected {U V : Type*} [Fintype U]
    {C : Digraph U} {D : Digraph V} (hC : C.IsOrientedCycle) (hanti : C.IsAntiDirected)
    (hcopy : C.ContainsCopy D) : D.ContainsAnticycle (Fintype.card U) := by
  have h3 : 3 ≤ Fintype.card U := hC.three_le_card
  have heven : Even (Fintype.card U) := by
    by_contra hodd
    obtain ⟨u, hout, hin⟩ := exists_nonSwitch_of_odd hC (Nat.not_even_iff_odd.mp hodd)
    obtain ⟨w, huw⟩ := outDegree_pos_iff.mp (hout ▸ Nat.one_pos)
    obtain ⟨v, hvu⟩ := inDegree_pos_iff.mp (hin ▸ Nat.one_pos)
    exact hanti v u w ⟨hvu, huw⟩
  have h4 : 4 ≤ Fintype.card U := by obtain ⟨k, hk⟩ := heven; omega
  let m := Fintype.card U / 2; have hm2 : 2 ≤ m := by omega
  have hcard : Fintype.card U = 2 * m := by obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨dirs, ⟨φ⟩⟩ := hC.exists_iso_orientedCycle
  obtain ⟨ψ⟩ := orientedCycle_iso_anticycle_of_eq hm2 hcard (φ.isAntiDirected_iff.mp hanti)
  have hiso : C.Iso (anticycle m) := φ.trans ψ
  exact ⟨heven, h4, hiso.containsCopy_iff_left.mp hcopy⟩

/-- `D` contains an `n`-anticycle iff it contains a copy of some anti-directed oriented cycle on `n`
vertices. -/
theorem containsAnticycle_iff_exists_isOrientedCycle_isAntiDirected.{u, v} {V : Type u}
    (D : Digraph V) (n : ℕ) :
    D.ContainsAnticycle n ↔
      ∃ (U : Type v) (_ : Fintype U) (C : Digraph U),
        C.IsOrientedCycle ∧ C.IsAntiDirected ∧ Fintype.card U = n ∧ C.ContainsCopy D := by
  constructor
  · rintro ⟨heven, hn4, hcopy⟩
    let m := n / 2; have hm2 : 2 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    have hcard : 2 * m = n := by obtain ⟨k, rfl⟩ := heven; omega
    let e : ZMod (2 * m) ≃ ULift.{v} (ZMod (2 * m)) := Equiv.ulift.symm
    let C := (anticycle m).mapEquiv e
    have φ := (anticycle m).isoMapEquiv e
    exact ⟨ULift.{v} (ZMod (2 * m)), inferInstance, C,
      φ.isOrientedCycle_iff.mp (anticycle_isOrientedCycle hm2),
      φ.isAntiDirected_iff.mp (anticycle_isAntiDirected m),
      by simpa using (ZMod.card (2 * m)).trans hcard, φ.containsCopy_iff_left.mp hcopy⟩
  · rintro ⟨U, _, C, hC, hanti, hcard, hcopy⟩
    exact hcard ▸ hC.containsAnticycle_of_isAntiDirected hanti hcopy
end Anticycle

/-! ### Section 3: Stein's Conjecture and Pseudo-Semidegree Base Case -/

section SteinConjecture

private lemma orientedPath_iso_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {d₁ : Fin k₁ → Bool} {d₂ : Fin k₂ → Bool} (hd : ∀ i, d₁ i = d₂ (i.cast hk)) :
    Nonempty ((orientedPath k₁ d₁).Iso (orientedPath k₂ d₂)) := by
  subst hk; have : d₁ = d₂ := funext hd; subst this; exact ⟨RelIso.refl _⟩

private def Copy.orientedPathCastLE {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {d₁ : Fin m₁ → Bool} {d₂ : Fin m₂ → Bool}
    (hd : ∀ (i : ℕ) (hi : i < m₁), d₁ ⟨i, hi⟩ = d₂ ⟨i, lt_of_lt_of_le hi hle⟩) :
    (orientedPath m₁ d₁).Copy (orientedPath m₂ d₂) where
  toHom :=
    ⟨Fin.castLE (Nat.succ_le_succ hle), fun {i j} hij ↦ by
      rw [orientedPath_adj] at hij ⊢
      rcases hij with ⟨hi, hij, hdir⟩ | ⟨hj, hij, hdir⟩
      · refine .inl ⟨lt_of_lt_of_le hi hle, by simpa using hij, ?_⟩
        simpa [hd i.val hi] using hdir
      · refine .inr ⟨lt_of_lt_of_le hj hle, by simpa using hij, ?_⟩
        simpa [hd j.val hj] using hdir⟩
  injective' := Fin.castLE_injective (Nat.succ_le_succ hle)

/-- `Digraph.SteinOrientedPathConjecture` is equivalent to the `2 * D.minSemidegree` vertex
formulation: every finite oriented digraph `D` with `1 ≤ D.minSemidegree` contains a copy of every
oriented path of length `2 * D.minSemidegree - 1`. -/
theorem steinOrientedPathConjecture_iff_two_mul_minSemidegree_sub_one.{u} :
    SteinOrientedPathConjecture ↔
      ∀ (V : Type u) [Fintype V] (D : Digraph V),
        D.IsOriented → 1 ≤ D.minSemidegree →
        ∀ dirs : Fin (2 * D.minSemidegree - 1) → Bool,
          (orientedPath (2 * D.minSemidegree - 1) dirs).ContainsCopy D := by
  rw [steinOrientedPathConjecture_iff_fintype.{u, 0}]
  constructor
  · intro h V _ D hD hdeg dirs
    have hk : 1 ≤ 2 * D.minSemidegree - 1 := by omega
    have hlt : ((2 * D.minSemidegree - 1 : ℕ) : ℝ) / 2 < (D.minSemidegree : ℝ) := by
      have hcast : ((2 * D.minSemidegree - 1 : ℕ) : ℝ) = 2 * (D.minSemidegree : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    exact h (2 * D.minSemidegree - 1) hk V D hD hlt (Fin (2 * D.minSemidegree - 1 + 1))
      (orientedPath (2 * D.minSemidegree - 1) dirs) (Fintype.card_fin _)
      (isOrientedPath_orientedPath _ _)
  · intro h k hk V _ D hD hlt U _ P hcard hP
    have hlt_nat : k < 2 * D.minSemidegree := by
      have : (k : ℝ) < 2 * (D.minSemidegree : ℝ) := by linarith
      exact_mod_cast this
    have hle : k ≤ 2 * D.minSemidegree - 1 := by omega
    have hdeg1 : 1 ≤ D.minSemidegree := by omega
    obtain ⟨dirs₀, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (by omega : 1 ≤ Fintype.card U)
    have hcard_sub : Fintype.card U - 1 = k := by omega
    obtain ⟨ψ⟩ := orientedPath_iso_congr hcard_sub (d₁ := dirs₀)
      (d₂ := fun i : Fin k ↦ dirs₀ (i.cast hcard_sub.symm)) fun _ ↦ rfl
    let dirs₁ : Fin k → Bool := fun i ↦ dirs₀ (i.cast hcard_sub.symm)
    let dirs₂ : Fin (2 * D.minSemidegree - 1) → Bool :=
      fun i ↦ if hi : i.val < k then dirs₁ ⟨i.val, hi⟩ else true
    have hcopy₂ := h V D hD hdeg1 dirs₂
    have hemb : (orientedPath k dirs₁).Copy (orientedPath (2 * D.minSemidegree - 1) dirs₂) :=
      Copy.orientedPathCastLE hle fun i hi ↦ by simp [dirs₂, hi]
    exact Iso.containsCopy_iff_left (φ.trans ψ) |>.mpr (ContainsCopy.trans ⟨hemb⟩ hcopy₂)

/-- `Digraph.SteinOrientedPathConjecture` is equivalent to the `2 * D.minSemidegree` vertex
formulation over arbitrary finite path types `U : Type v`. -/
theorem steinOrientedPathConjecture_iff_two_mul_minSemidegree.{u, v} :
    SteinOrientedPathConjecture ↔
      ∀ (V : Type u) [Fintype V] (D : Digraph V),
        D.IsOriented → 1 ≤ D.minSemidegree →
        ∀ (U : Type v) [Fintype U] (P : Digraph U),
          Fintype.card U = 2 * D.minSemidegree → P.IsOrientedPath → P.ContainsCopy D := by
  rw [steinOrientedPathConjecture_iff_two_mul_minSemidegree_sub_one.{u}]
  constructor
  · intro h V _ D hD hdeg U _ P hcard hP
    obtain ⟨dirs₀, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (by omega : 1 ≤ Fintype.card U)
    have hcard_sub : Fintype.card U - 1 = 2 * D.minSemidegree - 1 := by omega
    obtain ⟨ψ⟩ := orientedPath_iso_congr hcard_sub (d₁ := dirs₀)
      (d₂ := fun i : Fin (2 * D.minSemidegree - 1) ↦ dirs₀ (i.cast hcard_sub.symm)) fun _ ↦ rfl
    exact Iso.containsCopy_iff_left (φ.trans ψ) |>.mpr (h V D hD hdeg _)
  · intro h V _ D hD hdeg dirs
    let e : Fin (2 * D.minSemidegree - 1 + 1) ≃
        ULift.{v} (Fin (2 * D.minSemidegree - 1 + 1)) := Equiv.ulift.symm
    let P := (orientedPath (2 * D.minSemidegree - 1) dirs).mapEquiv e
    have φ := (orientedPath (2 * D.minSemidegree - 1) dirs).isoMapEquiv e
    have hcard :
        Fintype.card (ULift.{v} (Fin (2 * D.minSemidegree - 1 + 1))) = 2 * D.minSemidegree := by
      simp; omega
    exact φ.containsCopy_iff_left.mpr
      (h V D hD hdeg _ P hcard (φ.isOrientedPath_iff.mp (isOrientedPath_orientedPath _ _)))

/-- `Digraph.SteinPseudoSemidegreeAntipathConjecture` is equivalent to the
`2 * D.minPseudoSemidegree - 1` formulation: every finite oriented digraph `D` with
`1 ≤ D.minPseudoSemidegree` contains a `(2 * D.minPseudoSemidegree - 1)`-antipath. -/
theorem steinPseudoSemidegreeAntipathConjecture_iff_two_mul_sub_one.{u} :
    SteinPseudoSemidegreeAntipathConjecture ↔
      ∀ (V : Type u) [Fintype V] (D : Digraph V),
        D.IsOriented → 1 ≤ D.minPseudoSemidegree →
        D.ContainsAntipath (2 * D.minPseudoSemidegree - 1) := by
  rw [steinPseudoSemidegreeAntipathConjecture_iff_fintype.{u}]
  constructor
  · intro h V _ D hD hpseudo
    have hk : 1 ≤ 2 * D.minPseudoSemidegree - 1 := by omega
    have hlt : ((2 * D.minPseudoSemidegree - 1 : ℕ) : ℝ) / 2 < (D.minPseudoSemidegree : ℝ) := by
      have hcast :
          ((2 * D.minPseudoSemidegree - 1 : ℕ) : ℝ) = 2 * (D.minPseudoSemidegree : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    exact ⟨true, h (2 * D.minPseudoSemidegree - 1) hk V D hD hlt true⟩
  · intro h k hk V _ D hD hlt b
    have hlt_nat : k < 2 * D.minPseudoSemidegree := by
      have : (k : ℝ) < 2 * (D.minPseudoSemidegree : ℝ) := by linarith
      exact_mod_cast this
    have hle : k ≤ 2 * D.minPseudoSemidegree - 1 := by omega
    have hpseudo1 : 1 ≤ D.minPseudoSemidegree := by omega
    have hodd : 2 * D.minPseudoSemidegree - 1 = 2 * (D.minPseudoSemidegree - 1) + 1 := by omega
    have h3 := h V D hD hpseudo1
    rw [hodd] at h3
    have htrue := (containsAntipath_odd_iff D (D.minPseudoSemidegree - 1)).mp h3
    have hb_odd : (antipath b (2 * (D.minPseudoSemidegree - 1) + 1)).ContainsCopy D := by
      cases b
      · exact (antipathOddIso (D.minPseudoSemidegree - 1)).containsCopy_iff_left.mp htrue
      · exact htrue
    rw [← hodd] at hb_odd
    exact ContainsCopy.trans ⟨Copy.antipathCastLE hle b⟩ hb_odd

/-- Base case: every finite oriented digraph with `1 ≤ D.minPseudoSemidegree` contains a
`1`-antipath. -/
theorem containsAntipath_one_of_one_le_minPseudoSemidegree {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hpseudo : 1 ≤ D.minPseudoSemidegree) : D.ContainsAntipath 1 := by
  obtain ⟨u, v, huv⟩ := minPseudoSemidegree_pos_iff.mp hpseudo
  exact (isAlternatingList_pair (b := true) (hD.isLoopless.ne_of_adj huv) huv).containsAntipath

/-- Every finite oriented digraph with `1 ≤ D.minPseudoSemidegree` contains every
`orientedPath 1 dirs`. -/
theorem containsCopy_orientedPath_one_of_one_le_minPseudoSemidegree {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (hpseudo : 1 ≤ D.minPseudoSemidegree)
    (dirs : Fin 1 → Bool) : (orientedPath 1 dirs).ContainsCopy D := by
  obtain ⟨hcopy⟩ := (containsAntipath_odd_iff D 0).mp
    (containsAntipath_one_of_one_le_minPseudoSemidegree hD hpseudo)
  cases hd : dirs 0
  · have hEq : orientedPath 1 dirs = antipath false 1 := by
      rw [antipath_def]; congr 1; funext i; fin_cases i; simpa [antipathDirs_apply] using hd
    rw [hEq]; exact (antipathOddIso 0).containsCopy_iff_left.mp ⟨hcopy⟩
  · have hEq : orientedPath 1 dirs = antipath true 1 := by
      rw [antipath_def]; congr 1; funext i; fin_cases i; simpa [antipathDirs_apply] using hd
    exact hEq ▸ ⟨hcopy⟩

/-- Unconditional `minSemidegree = 1` base case of Stein's oriented path conjecture. -/
theorem containsCopy_orientedPath_one_of_one_le_minSemidegree {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (hdeg : 1 ≤ D.minSemidegree)
    (dirs : Fin 1 → Bool) : (orientedPath 1 dirs).ContainsCopy D :=
  containsCopy_orientedPath_one_of_one_le_minPseudoSemidegree hD
    (hdeg.trans D.minSemidegree_le_minPseudoSemidegree) dirs
end SteinConjecture

/-! ### Section 4: Concrete Finite Witnesses -/

section Witnesses

/-- Every vertex of `cycTournamentFinThree` has outdegree `1`. -/
theorem outDegree_cycTournamentFinThree (v : Fin 3) : cycTournamentFinThree.outDegree v = 1 := by
  rw [outDegree_eq_card_filter]; fin_cases v <;> decide

/-- Every vertex of `cycTournamentFinThree` has indegree `1`. -/
theorem inDegree_cycTournamentFinThree (v : Fin 3) : cycTournamentFinThree.inDegree v = 1 := by
  rw [inDegree_eq_card_filter]; fin_cases v <;> decide

/-- `cycTournamentFinThree` has minimum semidegree `1`. -/
theorem minSemidegree_cycTournamentFinThree : cycTournamentFinThree.minSemidegree = 1 := by
  apply le_antisymm
  · exact (cycTournamentFinThree.minSemidegree_le_outDegree 0).trans_eq
      (outDegree_cycTournamentFinThree 0)
  · rw [le_minSemidegree_iff]
    intro v; exact ⟨(outDegree_cycTournamentFinThree v).ge, (inDegree_cycTournamentFinThree v).ge⟩

/-- `cycTournamentFinThree` has minimum pseudo-semidegree `1`. -/
theorem minPseudoSemidegree_cycTournamentFinThree :
    cycTournamentFinThree.minPseudoSemidegree = 1 := by
  apply le_antisymm
  · exact le_outDegree_of_le_minPseudoSemidegree_of_adj le_rfl
      (by decide : cycTournamentFinThree.Adj 0 1) |>.trans_eq (outDegree_cycTournamentFinThree 0)
  · exact minSemidegree_cycTournamentFinThree ▸
      cycTournamentFinThree.minSemidegree_le_minPseudoSemidegree

/-- `cycTournamentFinThree` contains a `1`-antipath. -/
theorem containsAntipath_one_cycTournamentFinThree : cycTournamentFinThree.ContainsAntipath 1 :=
  containsAntipath_one_of_one_le_minPseudoSemidegree isTournament_cycTournamentFinThree.isOriented
    minPseudoSemidegree_cycTournamentFinThree.ge

private lemma two_le_ncard_pair_subset {U : Type*} {x y : U} (hne : x ≠ y) {S : Set U}
    (hS : S.Finite) (hx : x ∈ S) (hy : y ∈ S) : 2 ≤ S.ncard := by
  calc 2 = ({x, y} : Set U).ncard := (Set.ncard_pair hne).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption) hS

/-- `cycTournamentFinThree` contains no `2`-antipath. -/
theorem not_containsAntipath_two_cycTournamentFinThree :
    ¬ cycTournamentFinThree.ContainsAntipath 2 := by
  rintro ⟨b, ⟨f⟩⟩; have hne : f 0 ≠ f 2 := f.injective.ne (by decide)
  cases b
  · have hout := two_le_ncard_pair_subset hne (S := cycTournamentFinThree.outNeighborSet (f 1))
      (Set.toFinite _) (f.map_adj (u := 1) (v := 0) (by decide))
      (f.map_adj (u := 1) (v := 2) (by decide))
    rw [← outDegree_def, outDegree_cycTournamentFinThree] at hout; omega
  · have hin := two_le_ncard_pair_subset hne (S := cycTournamentFinThree.inNeighborSet (f 1))
      (Set.toFinite _) (f.map_adj (u := 0) (v := 1) (by decide))
      (f.map_adj (u := 2) (v := 1) (by decide))
    rw [← inDegree_def, inDegree_cycTournamentFinThree] at hin; omega

/-- Separating witness: `singleArc.addIsoVertex` on `Option (Fin 2)` has minimum semidegree `0`. -/
theorem minSemidegree_singleArc_addIsoVertex : singleArc.addIsoVertex.minSemidegree = 0 :=
  Nat.eq_zero_of_le_zero ((singleArc.addIsoVertex.minSemidegree_le_outDegree none).trans_eq
    (outDegree_eq_zero_iff.mpr fun _ ↦ addIsoVertex_adj_none_left singleArc _))

/-- `singleArc.addIsoVertex` on `Option (Fin 2)` has minimum pseudo-semidegree `1`. -/
theorem minPseudoSemidegree_singleArc_addIsoVertex :
    singleArc.addIsoVertex.minPseudoSemidegree = 1 := by
  have h01 : singleArc.addIsoVertex.Adj (some 0) (some 1) := ⟨rfl, rfl⟩
  have hout0 : singleArc.addIsoVertex.outDegree (some 0) = 1 := by
    rw [outDegree_def, show singleArc.addIsoVertex.outNeighborSet (some 0) = {some 1} from by
      ext x; cases x <;> simp [addIsoVertex_adj_some_some], Set.ncard_singleton]
  have hin1 : singleArc.addIsoVertex.inDegree (some 1) = 1 := by
    rw [inDegree_def, show singleArc.addIsoVertex.inNeighborSet (some 1) = {some 0} from by
      ext y; cases y <;> simp [addIsoVertex_adj_some_some], Set.ncard_singleton]
  refine le_antisymm ((le_outDegree_of_le_minPseudoSemidegree_of_adj le_rfl h01).trans_eq hout0) ?_
  rw [le_minPseudoSemidegree_iff_of_one_le le_rfl]; refine ⟨⟨some 0, some 1, h01⟩, fun x ↦ ?_⟩
  cases x with
  | none =>
    exact ⟨.inl (outDegree_eq_zero_iff.mpr fun _ ↦ addIsoVertex_adj_none_left singleArc _),
      .inl (inDegree_eq_zero_iff.mpr fun _ ↦ addIsoVertex_adj_none_right singleArc _)⟩
  | some v =>
    fin_cases v
    · exact ⟨.inr hout0.ge, .inl (inDegree_eq_zero_iff.mpr fun y hy ↦ by
        cases y with | none => exact hy | some u => exact Fin.zero_ne_one hy.2)⟩
    · exact ⟨.inl (outDegree_eq_zero_iff.mpr fun y hy ↦ by
        cases y with | none => exact hy | some u => exact Fin.zero_ne_one hy.1.symm),
        .inr hin1.ge⟩

/-- Positive witness on `ZMod 4`: `anticycle 2` contains a `4`-anticycle. -/
theorem containsAnticycle_four_anticycle_two : (anticycle 2).ContainsAnticycle 4 :=
  ⟨⟨2, rfl⟩, le_rfl, ContainsCopy.refl (anticycle 2)⟩

/-- `anticycle 2` on `ZMod 4` contains a `3`-antipath. -/
theorem containsAntipath_three_anticycle_two : (anticycle 2).ContainsAntipath 3 :=
  containsAnticycle_four_anticycle_two.containsAntipath

/-- Negative witness on `ZMod 4`: `anticycle 2` does not contain a `3`-anticycle. -/
theorem not_containsAnticycle_three_anticycle_two : ¬ (anticycle 2).ContainsAnticycle 3 := by
  rintro ⟨_, h4, _⟩; omega
end Witnesses

end Digraph
