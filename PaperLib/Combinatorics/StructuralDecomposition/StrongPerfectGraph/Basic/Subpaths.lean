/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Paths and connected sets inside a path

A connected set of vertices of a path `p` holds all vertices of `p` between any two of its members.
So a path `I` with all vertices on `p` is a block of consecutive vertices of `p`, read forwards or
backwards. In particular, two paths with the same vertices have the same pair of ends.

## Main results

* `IsPathFrom.subset_of_connectedSet`: a connected set that contains both ends of a path contains
  the path
* `IsPathList.exists_index_of_subpath`: the block of positions of a path inside a path
* `IsPathFrom.exists_subpath`: any two vertices of a path are joined by a path inside it, which is
  shorter unless they are its two ends
* `IsPathFrom.ends_eq_of_vertex_set_eq`: the ends are fixed by the vertex set
* `IsPathFrom.adj_ends_of_interior_subset`: a path with interior inside another path and through
  both of its ends goes along the whole path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V}

/-! ### Connected sets inside a path -/

/-- If a connected set of vertices of a path contains `p[i]` and `p[j]`, then it contains every
vertex of the path between them. -/
private theorem getElem_mem_of_connectedSet (hp : IsPathList G p) {C : Set V}
    (hCsub : C ⊆ {v : V | v ∈ p}) (hC : ConnectedSet G C) {i j k : ℕ} (hik : i ≤ k) (hkj : k ≤ j)
    (hj : j < p.length) (hiC : p[i] ∈ C) (hjC : p[j] ∈ C) : p[k] ∈ C := by
  by_contra hkC
  have hne : ∀ (t : ℕ) (ht : t < p.length), p[t] ∈ C → t ≠ k := by
    rintro t ht htC rfl
    exact hkC htC
  -- since `p[k] ∉ C`, no edge inside `C` leaves the part of `C` before `p[k]`
  obtain ⟨t, ht, htk, he⟩ : p[j] ∈ {v | ∃ (t : ℕ) (ht : t < p.length), t < k ∧ p[t] = v} := by
    refine (hC.reachableIn subset_rfl hiC hjC).mem_of_closed ?_
      ⟨i, by omega, lt_of_le_of_ne hik (hne i _ hiC), rfl⟩
    rintro _ ⟨t, ht, htk, rfl⟩ d hd hadj
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem (hCsub hd)
    have hts := (hp.adj_iff ht hs).mp hadj
    have hsk := hne s hs hd
    exact ⟨s, hs, by omega, rfl⟩
  have := hp.nodup.getElem_inj_iff.mp he
  omega

/-- A connected subset of a path containing both endpoints contains the entire path. -/
theorem IsPathFrom.subset_of_connectedSet {a₁ a₂ : V} (hp : IsPathFrom G p a₁ a₂) {C : Set V}
    (hCsub : C ⊆ {v : V | v ∈ p}) (hC : ConnectedSet G C) (h₁ : a₁ ∈ C) (h₂ : a₂ ∈ C) :
    {v : V | v ∈ p} ⊆ C := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact getElem_mem_of_connectedSet hp.isPathList hCsub hC (Nat.zero_le k)
    (Nat.le_sub_one_of_lt hk) (by omega)
    (hp.getElem_zero ▸ h₁)
    (hp.getElem_last ▸ h₂)

/-! ### Paths inside a path -/

/-- Two paths with the same vertices and the same first vertex are equal. -/
theorem IsPathList.eq_of_mem_iff_of_head?_eq {p q : List V} (hp : IsPathList G p)
    (hq : IsPathList G q) (hhead : p.head? = q.head?) (hmem : ∀ x, x ∈ p ↔ x ∈ q) : p = q := by
  induction p generalizing q with
  | nil => exact absurd rfl hp.ne_nil
  | cons a p ih =>
    obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hhead.symm
    have hmem' : ∀ x, x ∈ p ↔ x ∈ q := fun x =>
      (mem_tail_iff_of_nodup (l := a :: p) hp.nodup rfl).trans (((hmem x).and Iff.rfl).trans
        (mem_tail_iff_of_nodup (l := a :: q) hq.nodup rfl).symm)
    rcases p with _ | ⟨b, p⟩
    · rw [List.eq_nil_iff_forall_not_mem.mpr fun x hx => List.not_mem_nil ((hmem' x).mpr hx)]
    rcases q with _ | ⟨c, q⟩
    · exact absurd ((hmem' b).mp List.mem_cons_self) List.not_mem_nil
    -- the second vertex is the only neighbour of the first one
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem ((hmem' c).mpr List.mem_cons_self)
    have hj0 := (hp.adj_getElem_iff_of_cons hj).mp (hjc ▸ hq.adj_succ (i := 0) (by simp))
    subst hj0
    exact congrArg (a :: ·) (ih (hp.tail (by simp)) (hq.tail (by simp)) (congrArg some hjc) hmem')

/-- Let `I` be a path whose vertices lie on the path `p`, and let the ends of `I` be `p[i]` and
`p[j]` with `i ≤ j`. Then `I` is the piece of `p` from position `i` to position `j`. -/
private theorem eq_slice_of_subpath {p I : List V} (hp : IsPathList G p) (hsub : ∀ z ∈ I, z ∈ p)
    {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) (hI : IsPathFrom G I p[i] p[j]) :
    I = (p.drop i).take (j - i + 1) := by
  have hS := hp.isPathFrom_slice hij hj
  have hends := hI.ends_mem
  have hSI : {v | v ∈ (p.drop i).take (j - i + 1)} ⊆ {v | v ∈ I} := by
    intro v hv
    obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_slice_iff p hij hj).mp hv
    exact getElem_mem_of_connectedSet hp (C := {v | v ∈ I}) hsub
      hI.isPathList.connectedSet_setOf_mem hik hkj hj hends.1 hends.2
  have hIS := hI.subset_of_connectedSet hSI hS.isPathList.connectedSet_setOf_mem
    hS.ends_mem.1 hS.ends_mem.2
  exact hI.isPathList.eq_of_mem_iff_of_head?_eq hS.isPathList
    (hI.head?_eq.trans hS.head?_eq.symm) fun v => ⟨@hIS v, @hSI v⟩

/-- If `I` and `p` are paths and every vertex of `I` lies on `p`, then there is `r` with `r + |I| ≤
|p|` such that `p[k]` lies on `I` exactly when `r ≤ k < r + |I|`. Moreover `I` is that block of `p`
or its reverse. -/
theorem IsPathList.exists_index_of_subpath {p I : List V} (hp : IsPathList G p)
    (hI : IsPathList G I) (hsub : ∀ z ∈ I, z ∈ p) :
    ∃ r : ℕ, r + I.length ≤ p.length ∧ (∀ (k : ℕ) (hk : k < p.length), p[k]'hk ∈ I ↔ r ≤ k ∧
      k < r + I.length) ∧
      (I = (p.drop r).take I.length ∨ I.reverse = (p.drop r).take I.length) := by
  obtain ⟨r, hle, hor⟩ : ∃ r : ℕ, r + I.length ≤ p.length ∧
      (I = (p.drop r).take I.length ∨ I.reverse = (p.drop r).take I.length) := by
    have hpos := hI.length_pos
    obtain ⟨i, hi, hiI⟩ := List.getElem_of_mem (hsub _ (List.getElem_mem hpos))
    obtain ⟨j, hj, hjI⟩ := List.getElem_of_mem
      (hsub _ (List.getElem_mem (show I.length - 1 < I.length by omega)))
    have hI' : IsPathFrom G I p[i] p[j] := by
      rw [hiI, hjI]
      exact hI.isPathFrom
    rcases le_total i j with hij | hij
    · have h := eq_slice_of_subpath hp hsub hij hj hI'
      have hlen := (congrArg List.length h).trans (length_slice p hij hj)
      exact ⟨i, by omega, Or.inl (by rwa [hlen])⟩
    · have h := eq_slice_of_subpath hp (fun z hz => hsub z (List.mem_reverse.mp hz)) hij hi
        hI'.reverse
      have hlen := (congrArg List.length h).trans (length_slice p hij hi)
      rw [List.length_reverse] at hlen
      exact ⟨j, by omega, Or.inr (by rwa [hlen])⟩
  refine ⟨r, hle, fun k hk => ?_, hor⟩
  have hpos := hI.length_pos
  have hmem : p[k]'hk ∈ I ↔ p[k]'hk ∈ (p.drop r).take (r + I.length - 1 - r + 1) := by
    rw [show r + I.length - 1 - r + 1 = I.length by omega]
    rcases hor with he | he
    · rw [← he]
    · rw [← he, List.mem_reverse]
  rw [hmem, mem_slice_iff p (by omega) (by omega)]
  constructor
  · rintro ⟨t, ht, h1, h2, h⟩
    have := hp.nodup.getElem_inj_iff.mp h
    omega
  · exact fun h => ⟨k, hk, h.1, by omega, rfl⟩

/-- Any two vertices `x` and `y` of a path `p` are joined by a path that uses only vertices of `p`.
It is shorter than `p`, unless `x` and `y` are the two ends of `p`. -/
theorem IsPathFrom.exists_subpath {u v x y : V} (hp : IsPathFrom G p u v) (hx : x ∈ p)
    (hy : y ∈ p) : ∃ q, IsPathFrom G q x y ∧ (∀ z ∈ q, z ∈ p) ∧
      (pathLength p ≤ pathLength q → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hslice : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < p.length), ∃ q, IsPathFrom G q p[i] p[j] ∧
      (∀ z ∈ q, z ∈ p) ∧ (pathLength p ≤ pathLength q → p[i] = u ∧ p[j] = v) := by
    intro i j hij hj
    refine ⟨_, hp.isPathList.isPathFrom_slice hij hj,
      fun z hz => List.mem_of_mem_drop (List.mem_of_mem_take hz), fun h => ?_⟩
    rw [pathLength, pathLength, length_slice p hij hj] at h
    exact ⟨(getElem_congr_idx (by omega)).trans hp.getElem_zero,
      (getElem_congr_idx (by omega)).trans hp.getElem_last⟩
  rcases le_total i j with hij | hij
  · obtain ⟨q, hq, hqp, h⟩ := hslice hij hj
    exact ⟨q, hq, hqp, fun hle => Or.inl (h hle)⟩
  · obtain ⟨q, hq, hqp, h⟩ := hslice hij hi
    exact ⟨q.reverse, hq.reverse, fun z hz => hqp z (List.mem_reverse.mp hz),
      fun hle => Or.inr (h (by rwa [pathLength_reverse] at hle)).symm⟩

/-! ### Paths with the same vertices -/

/-- If two paths of `G` have the same vertices, then they have the same two ends. -/
theorem IsPathFrom.ends_eq_of_vertex_set_eq {A B : List V} {x y z w : V}
    (hA : IsPathFrom G A x y) (hB : IsPathFrom G B z w)
    (hset : ∀ v : V, v ∈ A ↔ v ∈ B) :
    (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  obtain ⟨r, hr, -, hor⟩ := hA.isPathList.exists_index_of_subpath hB.isPathList
    fun z hz => (hset z).mpr hz
  have hlen := ((List.perm_ext_iff_of_nodup hA.nodup hB.nodup).mpr hset).length_eq
  obtain rfl : r = 0 := by omega
  rw [← hlen, List.drop_zero, List.take_length] at hor
  rcases hor with rfl | h
  · exact Or.inl (hB.ends_unique hA)
  · exact Or.inr ((h ▸ hB.reverse).ends_unique hA).symm

/-- Let `T` be a path from `r` to `s`, and let `Q` be a path from `x` to `y` whose interior lies in
`T` and contains `r` and `s`. Then the interior of `Q` is all of `T`. So one end of `Q` sees only
`r` on `T`, and the other end sees only `s`. -/
theorem IsPathFrom.adj_ends_of_interior_subset {T Q : List V} {r s x y : V}
    (hT : IsPathFrom G T r s) (hQ : IsPathFrom G Q x y) (h : ∀ z ∈ interior Q, z ∈ T)
    (hr : r ∈ interior Q) (hs : s ∈ interior Q) :
    (∀ z ∈ T, (G.Adj x z ↔ z = r) ∧ (G.Adj y z ↔ z = s)) ∨
      ∀ z ∈ T, (G.Adj x z ↔ z = s) ∧ (G.Adj y z ↔ z = r) := by
  have h3 : 3 ≤ Q.length := by
    have := List.length_pos_of_mem hr
    rw [length_interior] at this
    omega
  have hI := hQ.isPathList.isPathFrom_interior h3
  have hTI : ∀ z ∈ T, z ∈ interior Q := hT.subset_of_connectedSet (fun z hz => h z hz)
    hI.isPathList.connectedSet_setOf_mem hr hs
  have hx := fun z hz => hQ.adj_head_interior_iff h3 (hTI z hz)
  have hy := fun z hz => hQ.adj_last_interior_iff h3 (hTI z hz)
  rcases hT.ends_eq_of_vertex_set_eq hI fun v => ⟨hTI v, h v⟩ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl fun z hz => ⟨h₁ ▸ hx z hz, h₂ ▸ hy z hz⟩
  · exact Or.inr fun z hz => ⟨h₁ ▸ hx z hz, h₂ ▸ hy z hz⟩

end PaperLib.PerfectGraph
