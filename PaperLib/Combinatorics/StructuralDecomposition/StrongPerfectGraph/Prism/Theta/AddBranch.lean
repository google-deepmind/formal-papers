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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# Adding a branch to a theta graph

Let a prism be the line graph of a theta graph `Θ`, and let `f` be a path off the prism whose ends
see exactly the two edges at an internal vertex `z` and the two edges at an internal vertex `z'`.
Then the prism together with `f` is the line graph of `Θ` with one new track from `z` to `z'`. The
new track has one edge for each vertex of `f`. The result is an `IsBranchExtension` of `Θ`.

## Main results

* `exists_thetaBranchExtension`: gluing a path onto the prism adds a branch to its host graph
* `exists_thetaBranchExtension_labelled_iso`: the same with an explicit labelling of the new edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Finite track and line-graph bookkeeping

The construction below first builds the enlarged host on the disjoint sum of the old vertices and
the new internal vertices. These lemmas provide the elementary dictionary for that construction. -/

/-- The new branch path on `Fin m ⊕ Fin (ℓ - 1)` joining `z` to `z'` through `ℓ - 1` new
vertices. -/
private def thetaBranchPath (m ℓ : ℕ) (z z' : Fin m) : List (Fin m ⊕ Fin (ℓ - 1)) :=
  Sum.inl z :: (List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) ++ [Sum.inl z'])

/-- The branch path has length `ℓ + 1` when `0 < ℓ`. -/
private theorem thetaBranchPath_length (m ℓ : ℕ) (z z' : Fin m) (hℓ : 0 < ℓ) :
    (thetaBranchPath m ℓ z z').length = ℓ + 1 := by
  simp only [thetaBranchPath, List.length_cons, List.length_append, List.length_ofFn,
    List.length_nil]
  omega

/-- The branch path has no repeated vertices when its endpoints are distinct. -/
private theorem thetaBranchPath_nodup (m ℓ : ℕ) (z z' : Fin m) (hzz' : z ≠ z') :
    (thetaBranchPath m ℓ z z').Nodup := by
  rw [thetaBranchPath, List.nodup_cons]
  constructor
  · simp only [List.mem_append, List.mem_ofFn, List.mem_singleton]
    rintro (⟨i, hi⟩ | h)
    · exact Sum.inr_ne_inl hi
    · exact hzz' (Sum.inl_injective h)
  · rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr Sum.inr_injective, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hy' : y = Sum.inl z' := List.mem_singleton.mp hy
    subst y
    exact Sum.inr_ne_inl

/-- The interior of the branch path consists of all newly added vertices. -/
private theorem thetaBranchPath_interior (m ℓ : ℕ) (z z' : Fin m) :
    trackInterior (thetaBranchPath m ℓ z z') =
      List.ofFn (fun i : Fin (ℓ - 1) => Sum.inr i) := by
  simp only [thetaBranchPath, trackInterior, List.tail_cons, List.dropLast_concat]

/-- Every vertex of `Fin m ⊕ Fin (ℓ - 1)` is either an old vertex or in the branch interior. -/
private theorem thetaBranchPath_cover (m ℓ : ℕ) (z z' : Fin m) (v : Fin m ⊕ Fin (ℓ - 1)) :
    v ∈ Set.range (@Sum.inl (Fin m) (Fin (ℓ - 1))) ∨
      v ∈ trackInterior (thetaBranchPath m ℓ z z') := by
  cases v with
  | inl c => exact Or.inl ⟨c, rfl⟩
  | inr i =>
      right
      rw [thetaBranchPath_interior]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- The `i`-th consecutive edge along a vertex list `q`. -/
private def thetaEdgeAt {W : Type*} (q : List W) (i : Fin (q.length - 1)) : Sym2 W :=
  s(q[i.val]'(by have := i.isLt; omega), q[i.val + 1]'(by have := i.isLt; omega))

/-- Consecutive edges of a duplicate-free list are pairwise distinct. -/
private theorem thetaEdgeAt_injective {W : Type*} (q : List W) (hnd : q.Nodup) :
    Function.Injective (thetaEdgeAt q) := by
  intro i j hij
  dsimp only [thetaEdgeAt] at hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Fin.val_injective (hnd.getElem_inj_iff.mp h1)
  · have e1 := hnd.getElem_inj_iff.mp h1
    have e2 := hnd.getElem_inj_iff.mp h2
    exact Fin.val_injective (by omega)

/-- The track edge set of `q` is the range of `thetaEdgeAt q`. -/
private theorem thetaTrackEdges_eq_range {W : Type*} (q : List W) :
    trackEdges q = Set.range (thetaEdgeAt q) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by have := i.isLt; omega, rfl⟩

/-- A duplicate-free list produces no diagonal edges. -/
private theorem thetaTrackEdges_disjoint_diag {W : Type*} (q : List W) (hnd : q.Nodup) :
    Disjoint (trackEdges q) (@Sym2.diagSet W) := by
  rw [Set.disjoint_left]
  intro e he hdiag
  obtain ⟨i, hi, rfl⟩ := he
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  exact (by omega : i ≠ i + 1) (hnd.getElem_inj_iff.mp hdiag)

/-- Mapping a list commutes with taking its track edges. -/
private theorem thetaTrackEdges_map {A B : Type*} (g : A → B) (q : List A) :
    trackEdges (q.map g) = Sym2.map g '' trackEdges q := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i + 1 < q.length := by simpa only [List.length_map] using hi
    refine ⟨s(q[i]'(Nat.lt_of_succ_lt hi'), q[i + 1]'hi'), ⟨i, hi', rfl⟩, ?_⟩
    simp only [Sym2.map_mk, List.getElem_map]
  · rintro ⟨e, ⟨i, hi, rfl⟩, rfl⟩
    have hi' : i + 1 < (q.map g).length := by simpa only [List.length_map] using hi
    refine ⟨i, hi', ?_⟩
    simp only [Sym2.map_mk, List.getElem_map]

/-- Two consecutive edges along a duplicate-free track are adjacent in the line graph iff their
indices differ by `1`. -/
private theorem thetaLineGraph_edgeAt_adj_iff {W : Type*} (D : SimpleGraph W) (q : List W)
    (hnd : q.Nodup) (hedge : ∀ i : Fin (q.length - 1), thetaEdgeAt q i ∈ D.edgeSet)
    (i j : Fin (q.length - 1)) :
    D.lineGraph.Adj ⟨thetaEdgeAt q i, hedge i⟩ ⟨thetaEdgeAt q j, hedge j⟩ ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hvi, hvj⟩
    dsimp only [thetaEdgeAt] at hvi hvj
    rcases Sym2.mem_iff.mp hvi with hvi | hvi <;>
      rcases Sym2.mem_iff.mp hvj with hvj | hvj
    · have hidx := hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
      have hij : i = j := Fin.val_injective hidx
      subst j
      exact (hne rfl).elim
    · right
      exact hnd.getElem_inj_iff.mp (hvj.symm.trans hvi)
    · left
      exact hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
    · have hidx := hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
      have hijv : i.val = j.val := by omega
      have hij : i = j := Fin.val_injective hijv
      subst j
      exact (hne rfl).elim
  · intro hij
    have hne : (⟨thetaEdgeAt q i, hedge i⟩ : D.edgeSet) ≠
        ⟨thetaEdgeAt q j, hedge j⟩ := by
      intro h
      have hv : thetaEdgeAt q i = thetaEdgeAt q j := congrArg Subtype.val h
      have heq := thetaEdgeAt_injective q hnd hv
      have : i.val = j.val := congrArg Fin.val heq
      omega
    rcases hij with hij | hij
    · refine ⟨hne, q[i.val + 1]'(by have := i.isLt; omega), Sym2.mem_mk_right _ _, ?_⟩
      dsimp only [thetaEdgeAt]
      apply Sym2.mem_iff.mpr
      left
      exact hnd.getElem_inj_iff.mpr hij
    · refine ⟨hne, q[j.val + 1]'(by have := j.isLt; omega), ?_, Sym2.mem_mk_right _ _⟩
      dsimp only [thetaEdgeAt]
      apply Sym2.mem_iff.mpr
      left
      exact hnd.getElem_inj_iff.mpr hij

/-- An injective map of edges preserves and reflects adjacency in the line graph. -/
private theorem thetaLineGraph_map_adj_iff {A W : Type*} (Theta : SimpleGraph A)
    (D : SimpleGraph W) (r : A → W) (hr : Function.Injective r)
    (hedge : ∀ e : Theta.edgeSet, Sym2.map r (e : Sym2 A) ∈ D.edgeSet)
    (e f : Theta.edgeSet) :
    D.lineGraph.Adj ⟨Sym2.map r (e : Sym2 A), hedge e⟩
        ⟨Sym2.map r (f : Sym2 A), hedge f⟩ ↔
      Theta.lineGraph.Adj e f := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hve, hvf⟩
    refine ⟨?_, ?_⟩
    · intro hef
      apply hne
      apply Subtype.ext
      rw [hef]
    · obtain ⟨a, hae, hav⟩ := Sym2.mem_map.mp hve
      obtain ⟨b, hbf, hbv⟩ := Sym2.mem_map.mp hvf
      have hab : a = b := hr (hav.trans hbv.symm)
      subst b
      exact ⟨a, hae, hbf⟩
  · rintro ⟨hne, a, hae, haf⟩
    refine ⟨?_, r a, Sym2.mem_map.mpr ⟨a, hae, rfl⟩,
      Sym2.mem_map.mpr ⟨a, haf, rfl⟩⟩
    intro hef
    apply hne
    apply Subtype.ext
    exact Sym2.map.injective hr (congrArg Subtype.val hef)

/-- Adjacency between a vertex of the attached path `f` and an old prism vertex `φ e`. -/
private theorem thetaTarget_new_old_adj_iff {V : Type*}
    (G : SimpleGraph V) (K : Set V) (m : ℕ) (Theta : SimpleGraph (Fin m))
    (phi : Theta.lineGraph ≃g G.induce K) (z z' : Fin m)
    (f : List V) (f1 fn u u' w w' : V)
    (hf : IsPathFrom G f f1 fn)
    (hf1u : G.Adj f1 u) (hf1u' : G.Adj f1 u')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f1 ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w')))
    (hzinc : ∀ e : Theta.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(phi e) : V) = u ∨ (↑(phi e) : V) = u'))
    (hz'inc : ∀ e : Theta.edgeSet,
      z' ∈ (e : Sym2 (Fin m)) ↔ ((↑(phi e) : V) = w ∨ (↑(phi e) : V) = w'))
    (e : Theta.edgeSet) (i : Fin f.length) :
    G.Adj f[i.val] (↑(phi e) : V) ↔
      (i.val = 0 ∧ z ∈ (e : Sym2 (Fin m))) ∨
        (i.val + 1 = f.length ∧ z' ∈ (e : Sym2 (Fin m))) := by
  classical
  obtain ⟨⟨hne, hnd, -⟩, hhead, hlast⟩ := hf
  have hlen : 0 < f.length := List.length_pos_of_ne_nil hne
  have hf0 : f[0]'hlen = f1 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hhead
    exact Option.some.inj hhead
  have hflast : f[f.length - 1]'(by omega) = fn := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have himem : f[i.val] ∈ f := List.getElem_mem _
  constructor
  · intro hadj
    rcases hother f[i.val] himem (↑(phi e) : V) (phi e).property hadj with
      ⟨hif, h⟩ | ⟨hif, h⟩
    · left
      refine ⟨?_, (hzinc e).mpr h⟩
      exact hnd.getElem_inj_iff.mp (hif.trans hf0.symm)
    · right
      refine ⟨?_, (hz'inc e).mpr h⟩
      have hi : i.val = f.length - 1 :=
        hnd.getElem_inj_iff.mp (hif.trans hflast.symm)
      omega
  · rintro (⟨hi, hz⟩ | ⟨hi, hz'⟩)
    · have hfi : f[i.val] = f1 :=
        (hnd.getElem_inj_iff.mpr hi).trans hf0
      rcases (hzinc e).mp hz with he | he
      · rwa [hfi, he]
      · rwa [hfi, he]
    · have hilast : i.val = f.length - 1 := by omega
      have hfi : f[i.val] = fn :=
        (hnd.getElem_inj_iff.mpr hilast).trans hflast
      rcases (hz'inc e).mp hz' with he | he
      · rwa [hfi, he]
      · rwa [hfi, he]

/-- Extending `Θ` by a new branch of length `ℓ` between distinct vertices `z` and `z'` produces a
branch extension on `Fin (m + (ℓ - 1))`. -/
private theorem exists_thetaBranchHost {m ℓ : ℕ} (Θ : SimpleGraph (Fin m))
    (z z' : Fin m) (hzz' : z ≠ z') (hℓ : 0 < ℓ) :
    ∃ (H : SimpleGraph (Fin (m + (ℓ - 1))))
      (ρ : Fin m → Fin (m + (ℓ - 1)))
      (p : List (Fin (m + (ℓ - 1)))),
      IsBranchExtension Θ z z' H ρ p ∧ p.length = ℓ + 1 := by
  let p₀ : List (Fin m ⊕ Fin (ℓ - 1)) := thetaBranchPath m ℓ z z'
  have hp₀len : p₀.length = ℓ + 1 := thetaBranchPath_length m ℓ z z' hℓ
  have hp₀nd : p₀.Nodup := thetaBranchPath_nodup m ℓ z z' hzz'
  let oldEmb : Fin m ↪ (Fin m ⊕ Fin (ℓ - 1)) := Function.Embedding.inl
  let D : SimpleGraph (Fin m ⊕ Fin (ℓ - 1)) :=
    Θ.map oldEmb ⊔ SimpleGraph.fromEdgeSet (trackEdges p₀)
  have htrackEdgeSet : (SimpleGraph.fromEdgeSet (trackEdges p₀)).edgeSet = trackEdges p₀ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (thetaTrackEdges_disjoint_diag p₀ hp₀nd)
  have hDedges : D.edgeSet =
      Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) '' Θ.edgeSet ∪ trackEdges p₀ := by
    simp only [D, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map, htrackEdgeSet]
    rfl
  let finEquiv : (Fin m ⊕ Fin (ℓ - 1)) ≃ Fin (m + (ℓ - 1)) := finSumFinEquiv
  let H : SimpleGraph (Fin (m + (ℓ - 1))) := D.map finEquiv.toEmbedding
  let rho : Fin m → Fin (m + (ℓ - 1)) := fun c => finEquiv (Sum.inl c)
  let p : List (Fin (m + (ℓ - 1))) := p₀.map finEquiv
  have hinter : trackInterior p = (trackInterior p₀).map finEquiv := by
    simp only [p, trackInterior, List.map_tail, List.map_dropLast]
  refine ⟨H, rho, p, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact finEquiv.injective.comp Sum.inl_injective
  · intro c d hcd
    refine SimpleGraph.map_adj_apply.mpr ?_
    refine (SimpleGraph.mem_edgeSet D).mp ?_
    rw [hDedges]
    exact Or.inl ⟨s(c, d), hcd, rfl⟩
  · refine ⟨⟨?_, hp₀nd.map finEquiv.injective, ?_⟩, ?_, ?_⟩
    · simp only [p, p₀, thetaBranchPath, List.map_cons, ne_eq, reduceCtorEq, not_false_eq_true]
    · intro i hi
      simp only [p, List.getElem_map]
      refine SimpleGraph.map_adj_apply.mpr ?_
      refine (SimpleGraph.mem_edgeSet D).mp ?_
      rw [hDedges]
      exact Or.inr ⟨i, by simpa only [p, List.length_map] using hi, rfl⟩
    · simp only [p, p₀, thetaBranchPath, List.map_cons, List.head?_cons, rho]
    · dsimp only [p, rho]
      rw [List.getLast?_map]
      have hp₀last : p₀.getLast? = some (Sum.inl z') := by
        dsimp only [p₀, thetaBranchPath]
        rw [← List.cons_append]
        exact List.getLast?_concat
      rw [hp₀last]
      rfl
  · rw [List.length_map, hp₀len]
    omega
  · intro v hv
    rw [hinter] at hv
    obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hv
    rw [thetaBranchPath_interior] at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rintro ⟨c, hc⟩
    exact Sum.inr_ne_inl (finEquiv.injective (hxv.trans hc.symm))
  · intro v
    rcases thetaBranchPath_cover m ℓ z z' (finEquiv.symm v) with ⟨c, hc⟩ | hx
    · exact Or.inl ⟨c, by simpa only [rho, Equiv.apply_symm_apply] using congrArg finEquiv hc⟩
    · rw [hinter]
      exact Or.inr (List.mem_map.mpr ⟨finEquiv.symm v, hx, finEquiv.apply_symm_apply v⟩)
  · dsimp only [H, p]
    rw [SimpleGraph.edgeSet_map, hDedges, Set.image_union]
    have holdMap : Sym2.map (⇑finEquiv) ''
        (Sym2.map (@Sum.inl (Fin m) (Fin (ℓ - 1))) '' Θ.edgeSet) =
        Sym2.map rho '' Θ.edgeSet := by
      ext e
      simp only [Set.mem_image, exists_exists_and_eq_and, Sym2.map_map, Function.comp_def, rho]
    -- Unfold `finEquiv.toEmbedding.sym2Map` to `Sym2.map finEquiv`
    rw [show (⇑finEquiv.toEmbedding.sym2Map : Sym2 _ → _) = Sym2.map finEquiv from rfl,
      holdMap, thetaTrackEdges_map]
  · rw [List.length_map, hp₀len]

/-! ### Edge labelling for a branch extension

The lemmas below relate edges of a branch extension `H` to vertices of the prism `K` and the
attached path `f`, yielding the line-graph isomorphism with explicit edge labels. -/

/-- An embedded old vertex `ρ c` lies on the `i`-th edge of the new branch iff it is the start
endpoint at `i = 0` or the end endpoint at `i + 1 = ℓ`. -/
private theorem thetaExtension_old_mem_edgeAt_iff {m m' ℓ : ℕ}
    (Θ : SimpleGraph (Fin m)) (z z' : Fin m) (H : SimpleGraph (Fin m'))
    (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) (hplen : p.length = ℓ + 1)
    (c : Fin m) (i : Fin ℓ) :
    ρ c ∈ thetaEdgeAt p (Fin.cast (by omega) i) ↔
      (i.val = 0 ∧ c = z) ∨ (i.val + 1 = ℓ ∧ c = z') := by
  classical
  obtain ⟨hρ, -, ⟨⟨-, hnd, -⟩, hhead, hlast⟩, -, hnew, -, -⟩ := hext
  have hp0 : p[0]'(by omega) = ρ z := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hplast : p[p.length - 1]'(by omega) = ρ z' := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have old_at_index : ∀ (k : ℕ) (hk : k < p.length), ρ c = p[k]'hk →
      (k = 0 ∧ c = z) ∨ (k + 1 = p.length ∧ c = z') := by
    intro k hk heq
    by_cases hk0 : k = 0
    · left
      refine ⟨hk0, hρ ?_⟩
      subst k
      exact heq.trans hp0
    · right
      have hkl : k + 1 = p.length := by
        by_contra hne
        refine hnew (p[k]'hk) ?_ ⟨c, heq⟩
        refine (mem_trackInterior_iff p _).2 ⟨k - 1, by omega, hnd.getElem_inj_iff.mpr (by omega)⟩
      refine ⟨hkl, hρ ?_⟩
      exact heq.trans ((hnd.getElem_inj_iff.mpr (by omega)).trans hplast)
  constructor
  · intro hc
    dsimp only [thetaEdgeAt] at hc
    rcases Sym2.mem_iff.mp hc with hc | hc
    · rcases old_at_index i.val (by omega) hc with ⟨hi, hcz⟩ | ⟨hi, hcz'⟩
      · exact Or.inl ⟨hi, hcz⟩
      · exact Or.inr ⟨by omega, hcz'⟩
    · rcases old_at_index (i.val + 1) (by omega) hc with ⟨hi, hcz⟩ | ⟨hi, hcz'⟩
      · exact Or.inl ⟨by omega, hcz⟩
      · exact Or.inr ⟨by omega, hcz'⟩
  · rintro (⟨hi, rfl⟩ | ⟨hi, rfl⟩)
    · dsimp only [thetaEdgeAt]
      exact Sym2.mem_iff.mpr (Or.inl (hp0.symm.trans (hnd.getElem_inj_iff.mpr hi.symm)))
    · dsimp only [thetaEdgeAt, Fin.val_cast]
      have hidx : i.val + 1 = p.length - 1 := by omega
      exact Sym2.mem_iff.mpr (Or.inr (hplast.symm.trans (hnd.getElem_inj_iff.mpr hidx.symm)))

/-- No edge of `Θ` coincides with an edge of the new branch when `z` and `z'` are nonadjacent. -/
private theorem thetaExtension_old_ne_edgeAt {m m' ℓ : ℕ}
    (Θ : SimpleGraph (Fin m)) (z z' : Fin m) (hznadj : ¬ Θ.Adj z z')
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) (hplen : p.length = ℓ + 1)
    (e : Θ.edgeSet) (i : Fin ℓ) :
    Sym2.map ρ (e : Sym2 (Fin m)) ≠ thetaEdgeAt p (Fin.cast (by omega) i) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
      intro heq
      have hx : ρ x ∈ thetaEdgeAt p (Fin.cast (by omega) i) := by
        rw [← heq]
        exact Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left _ _, rfl⟩
      have hy : ρ y ∈ thetaEdgeAt p (Fin.cast (by omega) i) := by
        rw [← heq]
        exact Sym2.mem_map.mpr ⟨y, Sym2.mem_mk_right _ _, rfl⟩
      have hx' := (thetaExtension_old_mem_edgeAt_iff Θ z z' H ρ p hext hplen x i).mp hx
      have hy' := (thetaExtension_old_mem_edgeAt_iff Θ z z' H ρ p hext hplen y i).mp hy
      rcases hx' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        rcases hy' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact he.ne rfl
      · exact hznadj he
      · exact hznadj he.symm
      · exact he.ne rfl

/-- Adjacency in `H.lineGraph` between an embedded old edge and an edge of the new branch. -/
private theorem thetaLineGraph_old_new_adj_iff_extension {m m' ℓ : ℕ}
    (Θ : SimpleGraph (Fin m)) (z z' : Fin m) (hznadj : ¬ Θ.Adj z z')
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) (hplen : p.length = ℓ + 1)
    (hold : ∀ e : Θ.edgeSet, Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet)
    (hnew : ∀ i : Fin ℓ, thetaEdgeAt p (Fin.cast (by omega) i) ∈ H.edgeSet)
    (e : Θ.edgeSet) (i : Fin ℓ) :
    H.lineGraph.Adj ⟨Sym2.map ρ (e : Sym2 (Fin m)), hold e⟩
        ⟨thetaEdgeAt p (Fin.cast (by omega) i), hnew i⟩ ↔
      (i.val = 0 ∧ z ∈ (e : Sym2 (Fin m))) ∨
        (i.val + 1 = ℓ ∧ z' ∈ (e : Sym2 (Fin m))) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨-, w, hwold, hwnew⟩
    obtain ⟨c, hce, hcw⟩ := Sym2.mem_map.mp hwold
    have hcnew : ρ c ∈ thetaEdgeAt p (Fin.cast (by omega) i) := by
      rwa [hcw]
    rcases (thetaExtension_old_mem_edgeAt_iff Θ z z' H ρ p hext hplen c i).mp hcnew with
      ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · exact Or.inl ⟨hi, hce⟩
    · exact Or.inr ⟨hi, hce⟩
  · intro h
    refine ⟨fun heq => thetaExtension_old_ne_edgeAt Θ z z' hznadj H ρ p hext hplen e i
      (congrArg Subtype.val heq), ?_⟩
    rcases h with ⟨hi, hze⟩ | ⟨hi, hz'e⟩
    · refine ⟨ρ z, Sym2.mem_map.mpr ⟨z, hze, rfl⟩, ?_⟩
      exact (thetaExtension_old_mem_edgeAt_iff Θ z z' H ρ p hext hplen z i).mpr
        (Or.inl ⟨hi, rfl⟩)
    · refine ⟨ρ z', Sym2.mem_map.mpr ⟨z', hz'e, rfl⟩, ?_⟩
      exact (thetaExtension_old_mem_edgeAt_iff Θ z z' H ρ p hext hplen z' i).mpr
        (Or.inr ⟨hi, rfl⟩)

/-- The disjoint sum of `Θ.edgeSet` and `Fin ℓ` maps into `H.edgeSet` via `ρ` and `thetaEdgeAt`. -/
private def thetaBranchEdgeEmb {m m' ℓ : ℕ}
    (Θ : SimpleGraph (Fin m)) (H : SimpleGraph (Fin m'))
    (ρ : Fin m → Fin m') (p : List (Fin m')) (hpedge : p.length - 1 = ℓ)
    (hold : ∀ e : Θ.edgeSet, Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet)
    (hnew : ∀ i : Fin ℓ, thetaEdgeAt p (Fin.cast hpedge.symm i) ∈ H.edgeSet) :
    Θ.edgeSet ⊕ Fin ℓ → H.edgeSet
  | Sum.inl e => ⟨Sym2.map ρ (e : Sym2 (Fin m)), hold e⟩
  | Sum.inr i => ⟨thetaEdgeAt p (Fin.cast hpedge.symm i), hnew i⟩

/-- `thetaBranchEdgeEmb` is bijective whenever `H` is a branch extension between nonadjacent
vertices. -/
private theorem thetaBranchEdgeEmb_bijective {m m' ℓ : ℕ}
    (Θ : SimpleGraph (Fin m)) (z z' : Fin m) (hznadj : ¬ Θ.Adj z z')
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) (hplen : p.length = ℓ + 1)
    (hpedge : p.length - 1 = ℓ)
    (hold : ∀ e : Θ.edgeSet, Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet)
    (hnew : ∀ i : Fin ℓ, thetaEdgeAt p (Fin.cast hpedge.symm i) ∈ H.edgeSet) :
    Function.Bijective (thetaBranchEdgeEmb Θ H ρ p hpedge hold hnew) := by
  have ⟨hρ, _, ⟨⟨_, hnd, _⟩, _, _⟩, _, _, _, hedges⟩ := hext
  constructor
  · intro a b hab
    cases a with
    | inl e =>
      cases b with
      | inl e' =>
        exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective hρ (congrArg Subtype.val hab)))
      | inr i =>
        exact (thetaExtension_old_ne_edgeAt Θ z z' hznadj H ρ p hext hplen e i
          (congrArg Subtype.val hab)).elim
    | inr i =>
      cases b with
      | inl e =>
        exact (thetaExtension_old_ne_edgeAt Θ z z' hznadj H ρ p hext hplen e i
          (congrArg Subtype.val hab).symm).elim
      | inr j =>
        have hc := thetaEdgeAt_injective p hnd (congrArg Subtype.val hab)
        exact congrArg Sum.inr (Fin.ext (congrArg (fun k : Fin (p.length - 1) => k.val) hc))
  · intro e
    have he : (e : Sym2 (Fin m')) ∈ Sym2.map ρ '' Θ.edgeSet ∪ trackEdges p := by
      rw [← hedges]
      exact e.property
    rcases he with ⟨e₀, he₀, hval⟩ | he
    · exact ⟨Sum.inl ⟨e₀, he₀⟩, Subtype.ext hval⟩
    · rw [thetaTrackEdges_eq_range] at he
      obtain ⟨j, hj⟩ := he
      refine ⟨Sum.inr (Fin.cast hpedge j), Subtype.ext ?_⟩
      have hji : Fin.cast hpedge.symm (Fin.cast hpedge j) = j := Fin.ext rfl
      dsimp only [thetaBranchEdgeEmb]
      rw [hji]
      exact hj

/-- The disjoint sum of `Θ.edgeSet` and `Fin f.length` maps into `K ∪ {x | x ∈ f}` via `φ` and
list indexing along `f`. -/
private def thetaBranchVertexEmb {V : Type*} {G : SimpleGraph V} {K : Set V} {m : ℕ}
    {Θ : SimpleGraph (Fin m)} (φ : Θ.lineGraph ≃g G.induce K) (f : List V) :
    Θ.edgeSet ⊕ Fin f.length → (K ∪ {x : V | x ∈ f} : Set V)
  | Sum.inl e => ⟨(↑(φ e) : V), Or.inl (φ e).property⟩
  | Sum.inr i => ⟨f[i.val], Or.inr (List.getElem_mem _)⟩

/-- `thetaBranchVertexEmb` is bijective when `f` is duplicate-free and disjoint from `K`. -/
private theorem thetaBranchVertexEmb_bijective {V : Type*} {G : SimpleGraph V} {K : Set V}
    {m : ℕ} {Θ : SimpleGraph (Fin m)} (φ : Θ.lineGraph ≃g G.induce K) (f : List V)
    (hnd : f.Nodup) (hfK : ∀ x ∈ f, x ∈ Kᶜ) :
    Function.Bijective (thetaBranchVertexEmb φ f) := by
  constructor
  · intro a b hab
    cases a with
    | inl e =>
      cases b with
      | inl e' =>
        have hv : (↑(φ e) : V) = (↑(φ e') : V) :=
          congrArg (fun x : (K ∪ {x : V | x ∈ f} : Set V) => (x : V)) hab
        exact congrArg Sum.inl (φ.injective (Subtype.ext hv))
      | inr i =>
        have hv : (↑(φ e) : V) = f[i.val] := congrArg Subtype.val hab
        exact (hfK f[i.val] (List.getElem_mem i.isLt) (hv ▸ (φ e).property)).elim
    | inr i =>
      cases b with
      | inl e =>
        have hv : f[i.val] = (↑(φ e) : V) := congrArg Subtype.val hab
        exact (hfK f[i.val] (List.getElem_mem i.isLt) (hv.symm ▸ (φ e).property)).elim
      | inr j =>
        have hv : f[i.val] = f[j.val] := congrArg Subtype.val hab
        exact congrArg Sum.inr (Fin.ext (hnd.getElem_inj_iff.mp hv))
  · rintro ⟨x, hxK | hxf⟩
    · obtain ⟨e, he⟩ := φ.surjective ⟨x, hxK⟩
      have hv : (↑(φ e) : V) = x := congrArg Subtype.val he
      exact ⟨Sum.inl e, Subtype.ext hv⟩
    · obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxf
      exact ⟨Sum.inr ⟨i, hi⟩, Subtype.ext hix⟩

/-- `thetaBranchEdgeEmb` and `thetaBranchVertexEmb` intertwine adjacency between `H.lineGraph`
and `G.induce (K ∪ {x | x ∈ f})`. -/
private theorem thetaBranch_adj_iff {V : Type*}
    (G : SimpleGraph V) (K : Set V) (m : ℕ) (Θ : SimpleGraph (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K)
    (z z' : Fin m) (hznadj : ¬ Θ.Adj z z')
    (f : List V) (f₁ fn u u' w w' : V)
    (hf : IsPathFrom G f f₁ fn)
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w')))
    (hzinc : ∀ e : Θ.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = u ∨ (↑(φ e) : V) = u'))
    (hz'inc : ∀ e : Θ.edgeSet,
      z' ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = w ∨ (↑(φ e) : V) = w'))
    {m' : ℕ} (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) (hplen : p.length = f.length + 1)
    (hpedge : p.length - 1 = f.length)
    (hold : ∀ e : Θ.edgeSet, Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet)
    (hnew : ∀ i : Fin f.length, thetaEdgeAt p (Fin.cast hpedge.symm i) ∈ H.edgeSet)
    (a b : Θ.edgeSet ⊕ Fin f.length) :
    H.lineGraph.Adj (thetaBranchEdgeEmb Θ H ρ p hpedge hold hnew a)
        (thetaBranchEdgeEmb Θ H ρ p hpedge hold hnew b) ↔
      (G.induce (K ∪ {x : V | x ∈ f})).Adj
        (thetaBranchVertexEmb φ f a) (thetaBranchVertexEmb φ f b) := by
  have ⟨hρ, _, ⟨⟨_, hpnd, _⟩, _, _⟩, _, _, _, hedges⟩ := hext
  have ⟨⟨_, _, hfadj⟩, _, _⟩ := hf
  cases a with
  | inl e =>
    cases b with
    | inl e' =>
      exact (thetaLineGraph_map_adj_iff Θ H ρ hρ hold e e').trans φ.map_adj_iff.symm
    | inr i =>
      dsimp only [thetaBranchEdgeEmb, thetaBranchVertexEmb]
      rw [SimpleGraph.induce_adj, G.adj_comm]
      exact (thetaLineGraph_old_new_adj_iff_extension Θ z z' hznadj H ρ p hext hplen
        hold hnew e i).trans
        (thetaTarget_new_old_adj_iff G K m Θ φ z z' f f₁ fn u u' w w' hf
          hf₁u hf₁u' hfnw hfnw' hother hzinc hz'inc e i).symm
  | inr i =>
    cases b with
    | inl e =>
      dsimp only [thetaBranchEdgeEmb, thetaBranchVertexEmb]
      rw [H.lineGraph.adj_comm, SimpleGraph.induce_adj]
      exact (thetaLineGraph_old_new_adj_iff_extension Θ z z' hznadj H ρ p hext hplen
        hold hnew e i).trans
        (thetaTarget_new_old_adj_iff G K m Θ φ z z' f f₁ fn u u' w w' hf
          hf₁u hf₁u' hfnw hfnw' hother hzinc hz'inc e i).symm
    | inr j =>
      have ht := thetaLineGraph_edgeAt_adj_iff H p hpnd
        (fun k => by
          rw [hedges]
          exact Or.inr ((thetaTrackEdges_eq_range p).symm ▸ ⟨k, rfl⟩))
        (Fin.cast hpedge.symm i) (Fin.cast hpedge.symm j)
      exact ht.trans (hfadj i.val j.val i.isLt j.isLt).symm

/-- Builds the labelled line-graph isomorphism for a given branch extension `(H, ρ, p)`. -/
private theorem mkThetaBranchLabelledIso {V : Type*}
    (G : SimpleGraph V) (K : Set V) (m : ℕ) (Θ : SimpleGraph (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K)
    (z z' : Fin m) (hznadj : ¬ Θ.Adj z z')
    (f : List V) (f₁ fn u u' w w' : V)
    (hf : IsPathFrom G f f₁ fn) (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w')))
    (hzinc : ∀ e : Θ.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = u ∨ (↑(φ e) : V) = u'))
    (hz'inc : ∀ e : Θ.edgeSet,
      z' ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = w ∨ (↑(φ e) : V) = w'))
    {m' : ℕ} (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) (hplen : p.length = f.length + 1) :
    ∃ ψ : H.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ f}),
      (∀ (e : Θ.edgeSet) (he : Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet),
        (↑(ψ ⟨Sym2.map ρ (e : Sym2 (Fin m)), he⟩) : V) = (↑(φ e) : V)) ∧
      (∀ (i : ℕ) (hip : i + 1 < p.length) (hif : i < f.length)
          (he : s(p[i]'(by omega), p[i + 1]'hip) ∈ H.edgeSet),
        (↑(ψ ⟨s(p[i]'(by omega), p[i + 1]'hip), he⟩) : V) = f[i]'hif) := by
  classical
  have ⟨_, _, _, _, _, _, hedges⟩ := hext
  have ⟨⟨_, hfnd, _⟩, _, _⟩ := hf
  have hpedge : p.length - 1 = f.length := by omega
  have hold : ∀ e : Θ.edgeSet, Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet := fun e =>
    hedges.symm ▸ Or.inl ⟨e, e.property, rfl⟩
  have hnew : ∀ i : Fin f.length, thetaEdgeAt p (Fin.cast hpedge.symm i) ∈ H.edgeSet := fun i =>
    hedges.symm ▸ Or.inr ((thetaTrackEdges_eq_range p).symm ▸ ⟨Fin.cast hpedge.symm i, rfl⟩)
  let edgeEquiv : (Θ.edgeSet ⊕ Fin f.length) ≃ H.edgeSet :=
    Equiv.ofBijective _ (thetaBranchEdgeEmb_bijective Θ z z' hznadj H ρ p hext hplen hpedge
      hold hnew)
  let vertexEquiv : (Θ.edgeSet ⊕ Fin f.length) ≃ (K ∪ {x : V | x ∈ f} : Set V) :=
    Equiv.ofBijective _ (thetaBranchVertexEmb_bijective φ f hfnd hfK)
  let ψ : H.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ f}) :=
    { toEquiv := edgeEquiv.symm.trans vertexEquiv
      map_rel_iff' := by
        intro e e'
        have hr := (thetaBranch_adj_iff G K m Θ φ z z' hznadj f f₁ fn u u' w w' hf
          hf₁u hf₁u' hfnw hfnw' hother hzinc hz'inc H ρ p hext hplen hpedge hold hnew
          (edgeEquiv.symm e) (edgeEquiv.symm e')).symm
        have he : thetaBranchEdgeEmb Θ H ρ p hpedge hold hnew (edgeEquiv.symm e) = e :=
          edgeEquiv.apply_symm_apply e
        have he' : thetaBranchEdgeEmb Θ H ρ p hpedge hold hnew (edgeEquiv.symm e') = e' :=
          edgeEquiv.apply_symm_apply e'
        simpa only [vertexEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, he, he'] using hr }
  refine ⟨ψ, ?_, ?_⟩
  · intro e he
    have hedge : (⟨Sym2.map ρ (e : Sym2 (Fin m)), he⟩ : H.edgeSet) = edgeEquiv (Sum.inl e) :=
      Subtype.ext rfl
    dsimp only [ψ, RelIso.coe_fn_mk, Equiv.trans_apply]
    rw [hedge, edgeEquiv.symm_apply_apply]
    rfl
  · intro i hip hif he
    let ii : Fin f.length := ⟨i, hif⟩
    have hedge : (⟨s(p[i]'(by omega), p[i + 1]'hip), he⟩ : H.edgeSet) = edgeEquiv (Sum.inr ii) :=
      Subtype.ext rfl
    dsimp only [ψ, RelIso.coe_fn_mk, Equiv.trans_apply]
    rw [hedge, edgeEquiv.symm_apply_apply]
    rfl

/-- Let `φ` present the prism vertices `K` as the line graph of `Θ`, and let `z, z'` be distinct
nonadjacent vertices of `Θ` whose edges are sent to `{u, u'}` and `{w, w'}`. Let `f` be a path off
`K` whose first vertex sees `u, u'`, whose last vertex sees `w, w'`, with no other edges to `K`.
Then `K` together with `f` is the line graph of a branch extension of `Θ` whose new track has
`f.length` edges. -/
theorem exists_thetaBranchExtension {V : Type*}
    (G : SimpleGraph V) (K : Set V) (m : ℕ) (Θ : SimpleGraph (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K)
    (z z' : Fin m) (hzz' : z ≠ z') (hznadj : ¬ Θ.Adj z z')
    (f : List V) (f₁ fn u u' w w' : V)
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w')))
    (hzinc : ∀ e : Θ.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = u ∨ (↑(φ e) : V) = u'))
    (hz'inc : ∀ e : Θ.edgeSet,
      z' ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = w ∨ (↑(φ e) : V) = w')) :
    ∃ (H : SimpleGraph (Fin (m + (f.length - 1))))
      (ρ : Fin m → Fin (m + (f.length - 1)))
      (p : List (Fin (m + (f.length - 1))))
      (_ψ : H.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ f})),
      IsBranchExtension Θ z z' H ρ p ∧ p.length = f.length + 1 := by
  have hflen : 0 < f.length := List.length_pos_of_ne_nil hf.1.1
  obtain ⟨H, ρ, p, hext, hplen⟩ := exists_thetaBranchHost Θ z z' hzz' hflen
  obtain ⟨ψ, -, -⟩ := mkThetaBranchLabelledIso G K m Θ φ z z' hznadj f f₁ fn u u' w w' hf hfK
    hf₁u hf₁u' hfnw hfnw' hother hzinc hz'inc H ρ p hext hplen
  exact ⟨H, ρ, p, ψ, hext, hplen⟩

/-- The isomorphism in `exists_thetaBranchExtension` can be chosen so that old edges keep their
labels and the `i`-th edge of the new track is sent to the `i`-th vertex of `f`. -/
theorem exists_thetaBranchExtension_labelled_iso {V : Type*}
    (G : SimpleGraph V) (K : Set V) (m : ℕ) (Θ : SimpleGraph (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K)
    (z z' : Fin m) (hznadj : ¬ Θ.Adj z z')
    (f : List V) (f₁ fn u u' w w' : V)
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w')))
    (hzinc : ∀ e : Θ.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = u ∨ (↑(φ e) : V) = u'))
    (hz'inc : ∀ e : Θ.edgeSet,
      z' ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = w ∨ (↑(φ e) : V) = w'))
    (m' : ℕ) (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p)
    (hplen : p.length = f.length + 1) :
    ∃ ψ : H.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ f}),
      (∀ (e : Θ.edgeSet) (he : Sym2.map ρ (e : Sym2 (Fin m)) ∈ H.edgeSet),
        (↑(ψ ⟨Sym2.map ρ (e : Sym2 (Fin m)), he⟩) : V) = (↑(φ e) : V)) ∧
      (∀ (i : ℕ) (hip : i + 1 < p.length) (hif : i < f.length)
          (he : s(p[i]'(by omega), p[i + 1]'hip) ∈ H.edgeSet),
        (↑(ψ ⟨s(p[i]'(by omega), p[i + 1]'hip), he⟩) : V) = f[i]'hif) :=
  mkThetaBranchLabelledIso G K m Θ φ z z' hznadj f f₁ fn u u' w w' hf hfK
    hf₁u hf₁u' hfnw hfnw' hother hzinc hz'inc H ρ p hext hplen

end PaperLib.PerfectGraph
