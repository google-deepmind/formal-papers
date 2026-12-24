/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.BranchDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungLength
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.AddTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.CliqueTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.CliquesAfterAddition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ResidualAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchReplacement.NewSubdivision
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar

/-!
# The rung replacement construction

Let `φ` be an isomorphism from the line graph of `H` to `G` restricted to `K`, where `H` is a
bipartite subdivision of a 3-connected graph `J`. Each edge of `H` is labelled by a vertex of `G`.
The rung of a track of `H` is the set of labels of its edges, and `N_v` is the clique of labels of
edges at `v`. Rung replacement removes a branch `q` of `H`, from `b₁` to `b₂`, and puts in its place
a new track whose edges are labelled by the vertices of a new path `R'`. The replacement path `R'`
must meet the old appearance only inside the old rung `R`, attach to the rest of `K` only at its
ends and only to `N_{b₁}` minus `r₁` and `N_{b₂}` minus `r₂`, and have the parity of `R`. This file
builds the new appearance. It records, as equations of vertex sets, that `N_{b₁}` loses `r₁` and
gains `r'₁`, that `N_{b₂}` loses `r₂` and gains `r'₂`, that every other `N_v` is unchanged, and that
the other branches keep their rungs.

## Main definitions

* `IsRungReplacement`: the output of the construction

## Main results

* `exists_isRungReplacement`: the construction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- **The labelled output of replacing the rung of one branch.**

`H'` is the new subdivision with `m` vertices, `K'` the new vertex set, `φ'` the new appearance
isomorphism, and `ι` relabels the old vertices inside `H'`.  `q'` is the new branch, which joins the
same two vertices `ι b₁, ι b₂` as the old one and whose rung is exactly `R'`.

Every field is an equation of sets of vertices of `G`, not an abstract isomorphism. This lets a
caller read off `N′cᵢ = (Ncᵢ \ {rᵢ}) ∪ {r′ᵢ}` and `N′v = Nv` for every other `v`. -/
structure IsRungReplacement {V U W : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (q : List W) (b₁ b₂ : W) (R R' : List V) (r₁ r₂ r₁' r₂' : V) {m : ℕ}
    (H' : SimpleGraph (Fin m)) (K' : Set V) (φ' : H'.lineGraph ≃g G.induce K') (ι : W → Fin m)
    (q' : List (Fin m)) : Prop where
  /-- The new pair is another appearance of `J` in `G`. -/
  isAppearance : IsAppearance G J H' K'
  /-- `ι` is injective on the branch-vertices, which are exactly the vertices of `J`. -/
  injOn_branchVertices : Set.InjOn ι (branchVertices H)
  /-- The new branch is a branch of `H'`. -/
  isBranch : IsBranch H' q'
  /-- The new branch joins the images of the ends of the old one. -/
  isTrackFrom : IsTrackFrom H' q' (ι b₁) (ι b₂)
  /-- The new branch has one more edge than the replacement rung has vertices minus one. -/
  pathLength_eq : pathLength q' = pathLength R' + 1
  /-- The new appearance is the old one with the old rung swapped out for the new one. -/
  K'_eq : K' = (K \ {x : V | x ∈ R}) ∪ {x : V | x ∈ R'}
  /-- The rung of the new branch is the replacement path. -/
  rungSet_eq : rungSet G H' K' φ' q' = {x : V | x ∈ R'}
  /-- The clique at `b₁` loses `r₁` and gains `r'₁`. -/
  vertexStar_left : vertexStar G H' K' φ' (ι b₁) = (vertexStar G H K φ b₁ \ {r₁}) ∪ {r₁'}
  /-- The clique at `b₂` loses `r₂` and gains `r'₂`. -/
  vertexStar_right : vertexStar G H' K' φ' (ι b₂) = (vertexStar G H K φ b₂ \ {r₂}) ∪ {r₂'}
  /-- Every other vertex `c` of `H` keeps its clique, unless it is internal to the replaced branch.

  The condition `c ∉ interior q` holds for the branch-vertices of `H`, which are the vertices
  of `J`, since no branch-vertex is internal to a branch. It is needed: an internal vertex `c` of
  the replaced branch has `N_c ⊆ V(R)`, and the vertices of `R` are usually deleted, so no vertex
  of `H'` carries the clique `N_c`. -/
  vertexStar_other : ∀ c : W, c ∉ interior q → c ≠ b₁ → c ≠ b₂ →
    vertexStar G H' K' φ' (ι c) = vertexStar G H K φ c
  /-- Every other branch of `H` survives, with the same ends and the same rung. -/
  map_other_branch : ∀ (p : List W) (u v : W), IsBranch H p → IsTrackFrom H p u v →
    trackEdges p ≠ trackEdges q →
    IsBranch H' (p.map ι) ∧ IsTrackFrom H' (p.map ι) (ι u) (ι v) ∧
      rungSet G H' K' φ' (p.map ι) = rungSet G H K φ p

/-- Attaching the replacement path `R'` to the residual graph `resGraph H q` produces a branch
extension `D` with a line-graph isomorphism `psi` and matching branch parity. -/
private theorem residual_branch_extension_of_replacement {V U W : Type*} [Finite U]
    [Finite W] {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K} (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂) (hq2 : 2 ≤ q.length)
    (hb₁int : b₁ ∉ interior q) (hb₂int : b₂ ∉ interior q)
    {R : List V} (hR : IsPathList G R) (hrung : rungSet G H K φ q = {x : V | x ∈ R})
    {r₁ r₂ : V} (hr₁ : vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} = {r₁})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} = {r₂})
    {R' : List V} {r₁' r₂' : V} (hR' : IsPathFrom G R' r₁' r₂')
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ R)
    (hboundary : ∀ x ∈ R', ∀ y ∈ K, y ∉ R →
      (G.Adj x y ↔ (x = r₁' ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
        (x = r₂' ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength R))
    (φ₀ : (resGraph H q).lineGraph ≃g G.induce (K \ rungSet G H K φ q))
    (hA₁ : vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀ ⟨b₁, hb₁int⟩ = vertexStar G H K φ
        b₁ \ {r₁})
    (hA₂ : vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀ ⟨b₂, hb₂int⟩ = vertexStar G H K φ
        b₂ \ {r₂}) :
    ∃ (D : SimpleGraph (resVerts q ⊕ Fin (R'.length - 1)))
      (q'Z : List (resVerts q ⊕ Fin (R'.length - 1)))
      (psi : D.lineGraph ≃g G.induce ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'})),
      IsBranchExtension (resGraph H q) ⟨b₁, hb₁int⟩ ⟨b₂, hb₂int⟩ D Sum.inl q'Z ∧
      q'Z.length = R'.length + 1 ∧
      (∀ (e : Sym2 (resVerts q)) (he : e ∈ (resGraph H q).edgeSet)
        (he' : e.map Sum.inl ∈ D.edgeSet), (psi ⟨e.map Sum.inl, he'⟩ : V) = (φ₀ ⟨e, he⟩ : V)) ∧
      (∀ (i : ℕ) (hi : i + 1 < q'Z.length) (hiP : i < R'.length)
        (he : s(q'Z[i]'(by omega), q'Z[i + 1]'hi) ∈ D.edgeSet),
        (psi ⟨s(q'Z[i]'(by omega), q'Z[i + 1]'hi), he⟩ : V) = R'[i]'hiP) ∧
      (Even (pathLength q'Z) ↔ Even (pathLength q)) := by
  classical
  have hNK : ∀ c : W, vertexStar G H K φ c ⊆ K := by
    rintro c x ⟨e, he, -, rfl⟩; exact (φ ⟨e, he⟩).property
  have hb₁₂ : b₁ ≠ b₂ := by
    intro hcon
    have h0 : q[0]'(by omega) = b₁ := track_head hqf (by omega)
    have hL : q[q.length - 1]'(by omega) = b₂ := by
      have h' := hqf.getLast?_eq
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
      exact Option.some_injective _ h'
    have := hqf.nodup.getElem_inj_iff.mp
      (by rw [h0, hL, hcon] : q[0]'(by omega) = q[q.length - 1]'(by omega))
    omega
  have hne0 : (⟨b₁, hb₁int⟩ : resVerts q) ≠ ⟨b₂, hb₂int⟩ :=
    fun h => hb₁₂ (congrArg Subtype.val h)
  have hnadj := not_resGraph_adj_ends hJ hsub hq hqf hq2 hb₁int hb₂int
  have hR'ends := isPathFrom_ends_mem hR'
  have hnotR : ∀ (c : W) (r : V), vertexStar G H K φ c ∩ {x : V | x ∈ R} = {r} →
      ∀ y ∈ vertexStar G H K φ c \ {r}, y ∉ R := fun c r hcr y hy hyR =>
    hy.2 (hcr ▸ ⟨hy.1, hyR⟩ : y ∈ ({r} : Set V))
  have h₁ : ∀ (e : Sym2 (resVerts q)) (he : e ∈ (resGraph H q).edgeSet),
      (⟨b₁, hb₁int⟩ : resVerts q) ∈ e → G.Adj r₁' (↑(φ₀ ⟨e, he⟩) : V) := by
    intro e he hb
    have hy : (↑(φ₀ ⟨e, he⟩) : V) ∈ vertexStar G H K φ b₁ \ {r₁} := by
      rw [← hA₁]; exact ⟨e, he, ⟨he, hb⟩, rfl⟩
    exact (hboundary r₁' hR'ends.1 _ (hNK b₁ hy.1) (hnotR b₁ r₁ hr₁ _ hy)).mpr (Or.inl ⟨rfl, hy⟩)
  have h₂ : ∀ (e : Sym2 (resVerts q)) (he : e ∈ (resGraph H q).edgeSet),
      (⟨b₂, hb₂int⟩ : resVerts q) ∈ e → G.Adj r₂' (↑(φ₀ ⟨e, he⟩) : V) := by
    intro e he hb
    have hy : (↑(φ₀ ⟨e, he⟩) : V) ∈ vertexStar G H K φ b₂ \ {r₂} := by
      rw [← hA₂]; exact ⟨e, he, ⟨he, hb⟩, rfl⟩
    exact (hboundary r₂' hR'ends.2 _ (hNK b₂ hy.1) (hnotR b₂ r₂ hr₂ _ hy)).mpr (Or.inr ⟨rfl, hy⟩)
  have hPK : ∀ x ∈ R', x ∉ K \ rungSet G H K φ q := fun x hx hcon =>
    hcon.2 (hrung.symm ▸ hdisj x hx hcon.1)
  have hno : ∀ x ∈ R', ∀ y ∈ K \ rungSet G H K φ q, G.Adj x y →
      (x = r₁' ∧ ∃ (e : Sym2 (resVerts q)) (he : e ∈ (resGraph H q).edgeSet),
        (⟨b₁, hb₁int⟩ : resVerts q) ∈ e ∧ y = (↑(φ₀ ⟨e, he⟩) : V)) ∨
      (x = r₂' ∧ ∃ (e : Sym2 (resVerts q)) (he : e ∈ (resGraph H q).edgeSet),
        (⟨b₂, hb₂int⟩ : resVerts q) ∈ e ∧ y = (↑(φ₀ ⟨e, he⟩) : V)) := by
    intro x hx y hy hadj
    have hyR : y ∉ R := fun hcon => hy.2 (hrung.symm ▸ hcon)
    rcases (hboundary x hx y hy.1 hyR).mp hadj with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
    · obtain ⟨e, he, ⟨-, hb⟩, hyeq⟩ : y ∈ vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀
          ⟨b₁, hb₁int⟩ := by rw [hA₁]; exact hy1
      exact Or.inl ⟨hx1, e, he, hb, hyeq⟩
    · obtain ⟨e, he, ⟨-, hb⟩, hyeq⟩ : y ∈ vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀
          ⟨b₂, hb₂int⟩ := by rw [hA₂]; exact hy2
      exact Or.inr ⟨hx2, e, he, hb, hyeq⟩
  obtain ⟨D, q'Z, psi, hext, hqlen, hold, hnew⟩ :=
    exists_branchExtension_lineGraph_iso G (resGraph H q) (K \ rungSet G H K φ q) φ₀ R' r₁' r₂'
      hR' hPK ⟨b₁, hb₁int⟩ ⟨b₂, hb₂int⟩ hne0 hnadj h₁ h₂ hno
  have hR'pos : 0 < R'.length := List.length_pos_of_ne_nil hR'.ne_nil
  have hRpos : 0 < R.length := List.length_pos_of_ne_nil hR.ne_nil
  have hRlen : R.length = pathLength q :=
    rung_length_eq_pathLength φ q hq.1 (by simp only [pathLength]; omega) R hR hrung.symm
  have hparZ : Even (pathLength q'Z) ↔ Even (pathLength q) := by
    have h1 : pathLength q'Z = R'.length := by simp only [pathLength, hqlen]; omega
    rw [h1, ← hRlen]
    have e1 := hpar
    simp only [pathLength, Nat.even_iff] at e1 ⊢
    omega
  exact ⟨D, q'Z, psi, hext, hqlen, hold, hnew, hparZ⟩

/-- Every branch `p` of `H` distinct from the replaced branch `q` survives in the new subdivision
`Hfin` with the same ends and the same rung set. -/
private theorem rung_replacement_other_branch {V U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K} (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂) (hq2 : 2 ≤ q.length)
    (hb₁int : b₁ ∉ interior q) (hb₂int : b₂ ∉ interior q)
    (φ₀ : (resGraph H q).lineGraph ≃g G.induce (K \ rungSet G H K φ q))
    (hlab : ∀ (f : Sym2 (resVerts q)) (hf : f ∈ (resGraph H q).edgeSet),
      (φ₀ ⟨f, hf⟩ : V) = (φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩ : V))
    {R' : List V} {D : SimpleGraph (resVerts q ⊕ Fin (R'.length - 1))}
    {q'Z : List (resVerts q ⊕ Fin (R'.length - 1))}
    {psi : D.lineGraph ≃g G.induce ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'})}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁int⟩ ⟨b₂, hb₂int⟩ D Sum.inl q'Z)
    (hold : ∀ (e : Sym2 (resVerts q)) (he : e ∈ (resGraph H q).edgeSet)
      (he' : e.map Sum.inl ∈ D.edgeSet), (psi ⟨e.map Sum.inl, he'⟩ : V) = (φ₀ ⟨e, he⟩ : V))
    {m : ℕ} {Hfin : SimpleGraph (Fin m)} (χ : D ≃g Hfin)
    (hrungTrans : ∀ l : List (resVerts q ⊕ Fin (R'.length - 1)),
      rungSet G Hfin ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'})
        ((lineGraphIso χ).symm.trans psi) (l.map ⇑χ) =
        rungSet G D ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'}) psi l)
    {p : List W} {u v : W} (hp : IsBranch H p) (hpf : IsTrackFrom H p u v)
    (hpne : trackEdges p ≠ trackEdges q) :
    IsBranch Hfin (p.map (fun w => χ (Sum.inl (resEmb q b₁ hb₁int w)))) ∧
    IsTrackFrom Hfin (p.map (fun w => χ (Sum.inl (resEmb q b₁ hb₁int w))))
      (χ (Sum.inl (resEmb q b₁ hb₁int u))) (χ (Sum.inl (resEmb q b₁ hb₁int v))) ∧
    rungSet G Hfin ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'})
      ((lineGraphIso χ).symm.trans psi) (p.map (fun w => χ (Sum.inl (resEmb q b₁ hb₁int w)))) =
      rungSet G H K φ p := by
  classical
  have hp2 := two_le_length_of_isBranch hJ hsub hp
  have hpin := other_branch_avoids_interior hJ hsub hq hq2 hp hp2 hpne
  obtain ⟨hbr, htr⟩ := branch_survives hJ hsub hq hqf hq2 hb₁int hb₂int hext hp hp2 hpf hpne
  have hmapeq : p.map (fun w => χ (Sum.inl (resEmb q b₁ hb₁int w))) =
      (p.map (fun w => Sum.inl (resEmb q b₁ hb₁int w))).map ⇑χ := by rw [List.map_map]; rfl
  refine ⟨hmapeq.symm ▸ isBranch_map χ hbr, hmapeq.symm ▸ isTrackFrom_map χ htr, ?_⟩
  have hpE : ∀ (i : ℕ) (hi : i + 1 < p.length),
      s(p[i]'(by omega), p[i + 1]'hi) ∈ H.edgeSet := fun i hi => hp.1.adj i hi
  have hpq : ∀ (i : ℕ) (hi : i + 1 < p.length),
      s(p[i]'(by omega), p[i + 1]'hi) ∉ trackEdges q := fun i hi =>
    trackEdges_disjoint_of_ne hJ hsub hq hq2 hp hp2 hpne _ ⟨i, hi, rfl⟩
  have hlift : ∀ (i : ℕ) (hi : i + 1 < (p.map (resEmb q b₁ hb₁int)).length),
      s((p.map (resEmb q b₁ hb₁int))[i]'(by omega),
        (p.map (resEmb q b₁ hb₁int))[i + 1]'hi) ∈ (resGraph H q).edgeSet := by
    intro i hi
    have hi' : i + 1 < p.length := by simpa using hi
    simp only [List.getElem_map]
    rw [resEmb_of_notMem q b₁ hb₁int (hpin _ (List.getElem_mem _)),
      resEmb_of_notMem q b₁ hb₁int (hpin _ (List.getElem_mem _))]
    exact ⟨hpE i hi', hpq i hi'⟩
  have hmapeq2 : p.map (fun w => (Sum.inl (resEmb q b₁ hb₁int w) :
        resVerts q ⊕ Fin (R'.length - 1))) =
      (p.map (resEmb q b₁ hb₁int)).map
        (Sum.inl : resVerts q → resVerts q ⊕ Fin (R'.length - 1)) := by rw [List.map_map]; rfl
  rw [hmapeq, hrungTrans, hmapeq2]
  exact Eq.trans (rung_old hext hold (p.map (resEmb q b₁ hb₁int)) hlift)
    (rung_resGraph G H K φ q b₁ hb₁int φ₀ hlab p hpin hpE hpq)

/-- Let `q` be a branch of `H` from `b₁` to `b₂` with rung `R`, and let `rᵢ` be the vertex of `R` in
`N_{bᵢ}`. Let `R'` be a path from `r'₁` to `r'₂` that meets `K` only inside `R`, whose vertices see
a vertex of `K` outside `R` exactly when the vertex is `r'₁` and the other is in `N_{b₁}` minus
`r₁`, or the vertex is `r'₂` and the other is in `N_{b₂}` minus `r₂`, and whose length has the
parity of the length of `R`. Then there is a new appearance as described by `IsRungReplacement`.
-/
theorem exists_isRungReplacement {V U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (q : List W) (b₁ b₂ : W) (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (R : List V) (hR : IsPathList G R) (hRset : {x : V | x ∈ R} = rungSet G H K φ q)
    (r₁ r₂ : V)
    (hr₁ : vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} = {r₁})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} = {r₂})
    (R' : List V) (r₁' r₂' : V) (hR' : IsPathFrom G R' r₁' r₂')
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ R)
    (hboundary : ∀ x ∈ R', ∀ y ∈ K, y ∉ R →
      (G.Adj x y ↔
        (x = r₁' ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
        (x = r₂' ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength R)) :
    ∃ (m : ℕ) (H' : SimpleGraph (Fin m)) (K' : Set V) (φ' : H'.lineGraph ≃g G.induce K')
      (ι : W → Fin m) (q' : List (Fin m)),
      IsRungReplacement G J H K φ q b₁ b₂ R R' r₁ r₂ r₁' r₂' H' K' φ' ι q' := by
  classical
  obtain ⟨⟨hsub, hbip⟩, -⟩ := happ
  have hr₁mem : r₁ ∈ vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} := by rw [hr₁]; rfl
  have hq2 : 2 ≤ q.length := by
    obtain ⟨e, -, ⟨i, hi, -⟩, -⟩ : r₁ ∈ rungSet G H K φ q := hRset ▸ hr₁mem.2
    omega
  have hb₁int : b₁ ∉ interior q := fun h => hq.2.1 b₁ h hb₁
  have hb₂int : b₂ ∉ interior q := fun h => hq.2.1 b₂ h hb₂
  have hrung : rungSet G H K φ q = {x : V | x ∈ R} := hRset.symm
  have hclosed := edges_off_branch_avoid_interior hJ hsub hq hq2
  obtain ⟨φ₀, hlab⟩ := exists_resIso G H K φ q hclosed
  have hA₁ : vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀ ⟨b₁, hb₁int⟩ =
      vertexStar G H K φ b₁ \ {r₁} :=
    nset_resGraph G H K φ q hclosed φ₀ hlab b₁ hb₁int r₁ (hrung.symm ▸ hr₁)
  have hA₂ : vertexStar G (resGraph H q) (K \ rungSet G H K φ q) φ₀ ⟨b₂, hb₂int⟩ =
      vertexStar G H K φ b₂ \ {r₂} :=
    nset_resGraph G H K φ q hclosed φ₀ hlab b₂ hb₂int r₂ (hrung.symm ▸ hr₂)
  obtain ⟨D, q'Z, psi, hext, hqlen, hold, hnew, hparZ⟩ :=
    residual_branch_extension_of_replacement hJ hsub hq hqf hq2 hb₁int hb₂int hR hrung
      hr₁ hr₂ hR' hdisj hboundary hpar φ₀ hA₁ hA₂
  obtain ⟨Hfin, ⟨χ⟩⟩ := exists_iso_fin D
  have hsubD : IsSubdivision J D := subdivision_of_replacement hJ hsub hq hqf hq2 hb₁int hb₂int hext
  have hbipD : D.IsBipartite := bipartite_of_replacement hbip hq hqf hq2 hb₁int hb₂int hext hparZ
  have hembb₁ : resEmb q b₁ hb₁int b₁ = ⟨b₁, hb₁int⟩ := resEmb_of_notMem q b₁ hb₁int hb₁int
  have hembb₂ : resEmb q b₁ hb₁int b₂ = ⟨b₂, hb₂int⟩ := resEmb_of_notMem q b₁ hb₁int hb₂int
  have hR'pos : 0 < R'.length := List.length_pos_of_ne_nil hR'.ne_nil
  have hR'0 : R'[0]'hR'pos = r₁' := getElem_zero_of_head? hR'.head?_eq hR'pos
  have hR'last : R'[R'.length - 1]'(by omega) = r₂' :=
    getElem_last_of_getLast? hR'.getLast?_eq hR'pos
  have hrungTrans : ∀ l : List (resVerts q ⊕ Fin (R'.length - 1)),
      rungSet G Hfin ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'})
        ((lineGraphIso χ).symm.trans psi) (l.map ⇑χ) =
        rungSet G D ((K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'}) psi l := by
    intro l
    have h1 := rungSet_map χ psi (l.map ⇑χ)
    have hback : (l.map ⇑χ).map ⇑χ.symm = l := by rw [List.map_map]; simp
    rw [hback] at h1
    exact h1.symm
  refine ⟨Nat.card (resVerts q ⊕ Fin (R'.length - 1)), Hfin,
    (K \ rungSet G H K φ q) ∪ {x : V | x ∈ R'}, (lineGraphIso χ).symm.trans psi,
    fun w => χ (Sum.inl (resEmb q b₁ hb₁int w)), q'Z.map ⇑χ, {
    isAppearance :=
      ⟨⟨isSubdivision_of_iso χ hsubD, SimpleGraph.Colorable.of_hom χ.symm.toHom hbipD⟩,
        ⟨(lineGraphIso χ).symm.trans psi⟩⟩
    injOn_branchVertices := ?_
    isBranch := isBranch_map χ (isBranch_new hJ hsub hq hqf hq2 hb₁int hb₂int hext)
    isTrackFrom := by rw [hembb₁, hembb₂]; exact isTrackFrom_map χ hext.track
    pathLength_eq := by simp only [pathLength, List.length_map, hqlen]; omega
    K'_eq := by rw [hrung]
    rungSet_eq := by rw [hrungTrans q'Z]; exact rung_new hext hqlen hnew
    vertexStar_left := by
      rw [hembb₁, nset_map χ psi (Sum.inl (⟨b₁, hb₁int⟩ : resVerts q)),
        nset_left hext hqlen hR'pos hold hnew, hA₁, hR'0]
    vertexStar_right := by
      rw [hembb₂, nset_map χ psi (Sum.inl (⟨b₂, hb₂int⟩ : resVerts q)),
        nset_right hext hqlen hR'pos hold hnew, hA₂, hR'last]
    vertexStar_other := ?_
    map_other_branch := fun p u v hp hpf hpne =>
      rung_replacement_other_branch hJ hsub hq hqf hq2 hb₁int hb₂int φ₀ hlab
        hext hold χ hrungTrans hp hpf hpne }⟩
  · intro c hc c' hc' hcc
    have h1 : c ∉ interior q := fun h => hq.2.1 c h hc
    have h2 : c' ∉ interior q := fun h => hq.2.1 c' h hc'
    have h3 := (EquivLike.injective χ) hcc
    rw [resEmb_of_notMem q b₁ hb₁int h1, resEmb_of_notMem q b₁ hb₁int h2] at h3
    exact congrArg Subtype.val (Sum.inl_injective h3)
  · intro c hcint hc₁ hc₂
    have hcq : c ∉ q := fun hcon => by
      rcases mem_track_cases hqf hcon with h | h | h
      · exact hc₁ h
      · exact hc₂ h
      · exact hcint h
    rw [resEmb_of_notMem q b₁ hb₁int hcint, nset_map χ psi (Sum.inl (⟨c, hcint⟩ : resVerts q)),
      nset_other hext hold ⟨c, hcint⟩ (fun h => hc₁ (congrArg Subtype.val h))
        (fun h => hc₂ (congrArg Subtype.val h))]
    exact nset_resGraph_of_notMem G H K φ q hclosed φ₀ hlab c hcq hcint

end PaperLib.PerfectGraph
