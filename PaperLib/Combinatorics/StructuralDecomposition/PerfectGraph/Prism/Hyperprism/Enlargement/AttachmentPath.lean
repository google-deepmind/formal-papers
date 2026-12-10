/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# A minimal nonlocal set is a path

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set outside the hyperprism with nonlocal attachments, and let `x_A ∈
Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j` be attachments of `F`. This file shows that `F` is the vertex set of
a path `f` such that `x_A`, `f`, `x_B` form a path. Both parity cases start from this path.

## Main results

* `exists_attachment_path_of_minimal`: the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem getElem_idx_eq {W : Type*} (l : List W) {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij
  rfl

/-- An induced path from `xA` to `xB` of length at least three splits as `xA`, its interior, and
`xB`. -/
private theorem path_eq_cons_interior_concat {V : Type*} {G : SimpleGraph V} {p : List V}
    {xA xB : V} (hp : IsPathFrom G p xA xB) (hplen : 3 ≤ p.length) :
    p = xA :: (interior p ++ [xB]) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
  have ha : a = xA := Option.some.inj hp.2.1
  have htne : t ≠ [] := by
    intro ht
    rw [ht] at hplen
    simp only [List.length_cons, List.length_nil] at hplen
    omega
  have hlast : t.getLast htne = xB := by
    have hh := hp.2.2
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hh
    have hc : (a :: t).getLast (List.cons_ne_nil a t) = xB := Option.some.inj hh
    rwa [List.getLast_cons htne] at hc
  simp only [interior, List.tail_cons]
  rw [ha, ← hlast, List.dropLast_append_getLast htne]

/-- In an induced path `xA :: (f ++ [xB])`, `xA` is adjacent to a vertex of `f` exactly when it is
the head of `f`. -/
private theorem adj_head_iff_of_cons_concat {V : Type*} {G : SimpleGraph V} {f : List V}
    {xA xB : V} (hfpath : IsPathFrom G (xA :: (f ++ [xB])) xA xB) (hndf : f.Nodup)
    (hflen : 0 < f.length) : ∀ v ∈ f, G.Adj xA v ↔ f.head? = some v := by
  have hfullLen : (xA :: (f ++ [xB])).length = f.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  constructor
  · intro hadj
    have hadj' : G.Adj
        ((xA :: (f ++ [xB]))[0]'(by omega))
        ((xA :: (f ++ [xB]))[k + 1]'(by omega)) := by
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ,
        List.getElem_append_left hk] using hadj
    rcases (path_adj_iff hfpath.1 (by omega) (by omega)).mp hadj' with h | h
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hflen]
    · omega
  · intro hhead
    have h0k : f[0]'hflen = f[k]'hk := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hflen] at hhead
      exact Option.some.inj hhead
    have hk0 : k = 0 := (hndf.getElem_inj_iff.mp h0k).symm
    subst hk0
    have hadj' := path_adj_succ hfpath.1 (i := 0) (by omega)
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ,
      List.getElem_append_left hflen] using hadj'

/-- In an induced path `xA :: (f ++ [xB])`, `xB` is adjacent to a vertex of `f` exactly when it is
the last vertex of `f`. -/
private theorem adj_last_iff_of_cons_concat {V : Type*} {G : SimpleGraph V} {f : List V}
    {xA xB : V} (hfpath : IsPathFrom G (xA :: (f ++ [xB])) xA xB) (hndf : f.Nodup) :
    ∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v := by
  have hfullLen : (xA :: (f ++ [xB])).length = f.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  constructor
  · intro hadj
    have hadj' : G.Adj
        ((xA :: (f ++ [xB]))[f.length + 1]'(by omega))
        ((xA :: (f ++ [xB]))[k + 1]'(by omega)) := by
      rw [List.getElem_cons_succ, List.getElem_concat_length rfl,
        List.getElem_cons_succ, List.getElem_append_left hk]
      exact hadj
    rcases (path_adj_iff hfpath.1 (by omega) (by omega)).mp hadj' with h | h
    · omega
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      exact congrArg some (getElem_idx_eq f (by omega) (by omega) hk)
  · intro hlast
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    have heq : f[f.length - 1]'(by omega) = f[k]'hk := Option.some.inj hlast
    have hklast : k + 1 = f.length := by
      have := hndf.getElem_inj_iff.mp heq
      omega
    have hadj' : G.Adj
        ((xA :: (f ++ [xB]))[f.length + 1]'(by omega))
        ((xA :: (f ++ [xB]))[k + 1]'(by omega)) :=
      (path_adj_iff hfpath.1 (by omega) (by omega)).mpr (Or.inr (by omega))
    rw [List.getElem_cons_succ, List.getElem_concat_length rfl,
      List.getElem_cons_succ, List.getElem_append_left hk] at hadj'
    exact hadj'

/-- Let `F` be a minimal connected set with nonlocal attachments, and let `x_A ∈ Aᵢ` and `x_B ∈ Bⱼ`
with `i ≠ j` be attachments of `F`. Then there is a nonempty path `f` with vertex set `F` such that
`x_A`, `f`, `x_B` form a path, `x_A` sees only the first vertex of `f`, and `x_B` sees only the
last. -/
theorem exists_attachment_path_of_minimal
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (A B C : Fin 3 → Set V)
    (F : Set V)
    (hH : IsHyperprism G A B C)
    (hF : MinimalNonlocalConnectedSet G A B C F)
    (i j : Fin 3)
    (hij : i ≠ j)
    (xA xB : V)
    (hxAatt : xA ∈ attachments G F (hyperVerts A B C))
    (hxAA : xA ∈ A i)
    (hxBatt : xB ∈ attachments G F (hyperVerts A B C))
    (hxBB : xB ∈ B j) :
    ∃ f : List V,
      f ≠ [] ∧
      (∀ v ∈ f, v ∈ F) ∧
      IsPathFrom G (xA :: (f ++ [xB])) xA xB ∧
      (∀ v ∈ f, G.Adj xA v ↔ f.head? = some v) ∧
      (∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) ∧
      F = {v : V | v ∈ f} := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, hABdisj, -, -, -, -, -, -, -, -⟩ := id hH
  obtain ⟨⟨hFconn, hFdisj, -⟩, -⟩ := id hF
  have hxne : xA ≠ xB := fun h => Set.disjoint_left.mp (hABdisj i j) hxAA (h ▸ hxBB)
  have hnadj : ¬ G.Adj xA xB := by
    intro hadj
    rcases adj_cross_of_isHyperprism hH hij (Or.inl (Or.inl hxAA)) (Or.inl (Or.inr hxBB)) hadj with
      ⟨-, hxBA⟩ | ⟨hxAB, -⟩
    · exact Set.disjoint_left.mp (hABdisj j j) hxBA hxBB
    · exact Set.disjoint_left.mp (hABdisj i i) hxAA hxAB
  have hxAnF : xA ∉ F := fun hx => hFdisj hx hxAatt.1
  have hxBnF : xB ∉ F := fun hx => hFdisj hx hxBatt.1
  obtain ⟨p, hp, hplen, hpF, hpconn, ⟨dA, hdAI, hxAdA⟩, ⟨dB, hdBI, hxBdB⟩⟩ :=
    exists_path_interior_attached hFconn hxne hnadj hxAatt.2 hxBatt.2
  have hlocal_mono : ∀ {X Y : Set V}, X ⊆ Y → LocalForHyperprism A B C Y →
      LocalForHyperprism A B C X := by
    rintro X Y hXY (h | h | h | h | h)
    · exact Or.inl (hXY.trans h)
    · exact Or.inr (Or.inl (hXY.trans h))
    · exact Or.inr (Or.inr (Or.inl (hXY.trans h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hXY.trans h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY.trans h))))
  have hIF : {v : V | v ∈ interior p} = F := by
    by_contra hne
    have hlocal := hF.local_of_ssubset (fun v hv => hpF v hv) hne hpconn
    apply not_local_pair hH hij hxAA hxBB
    refine hlocal_mono ?_ hlocal
    rintro v (rfl | hv)
    · exact ⟨hxAatt.1, dA, hdAI, hxAdA⟩
    · have hvx : v = xB := hv
      subst hvx
      exact ⟨hxBatt.1, dB, hdBI, hxBdB⟩
  have hneI : interior p ≠ [] := interior_ne_nil hp.1 hplen
  have hdecomp : p = xA :: (interior p ++ [xB]) := path_eq_cons_interior_concat hp hplen
  let f : List V := interior p
  have hfpath : IsPathFrom G (xA :: (f ++ [xB])) xA xB := by
    dsimp only [f]
    rwa [← hdecomp]
  have hndf : f.Nodup := path_nodup (isPathFrom_interior hp.1 hplen).1
  refine ⟨f, hneI, fun v hv => hIF ▸ hv, hfpath,
    adj_head_iff_of_cons_concat hfpath hndf (List.length_pos_of_ne_nil hneI),
    adj_last_iff_of_cons_concat hfpath hndf, hIF.symm⟩

end PaperLib.PerfectGraph
