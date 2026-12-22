/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.MixedHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.PrismTriangleLink
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Linking a neighbour of `p₁` onto the triangle at `p₂`

This file treats the case where `p₁` is adjacent to some but not all of the clique at `c`, and `p₂`
sees exactly an adjacent pair `r, s` of the rung. A hole through the clique at `c` and the rung is
cut into two arcs. These arcs link a neighbour `a` of `p₁` onto the triangle `{p₂, r, s}`.

## Main definitions

* `MixedSectors`: two arcs of a hole and a neighbour `a` of `p₁` between them

## Main results

* `mixed_link_of_sectors`: the arcs link `a` onto the triangle at `p₂`
* `exists_mixedSectors`: the arcs exist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- The two pieces of the cycle `C₂`, and the vertex `a ∈ A` between them.

`D₁` and `D₂` are the two regions of the appearance the two pieces live in; `T₁` and `T₂` are
the pieces themselves, ending at `pₙ`'s two neighbours `r` and `s`. -/
structure MixedSectors (G : SimpleGraph V) (K : Set V) (N : Fin n → Set V) (c : Fin n)
    (p₁ p₂ r s a : V) (D₁ D₂ : Set V) (T₁ T₂ : List V) : Prop where
  a_mem_N : a ∈ N c
  p₁_adj_a : G.Adj p₁ a
  D₁_subset_K : D₁ ⊆ K
  D₂_subset_K : D₂ ⊆ K
  disj : ∀ x ∈ D₁, x ∉ D₂
  p₁_not_adj_D₁ : ∀ x ∈ D₁, ¬ G.Adj p₁ x
  p₁_not_adj_D₂ : ∀ x ∈ D₂, ¬ G.Adj p₁ x
  last₁ : ∀ x ∈ D₁, G.Adj p₂ x → x = r
  last₂ : ∀ x ∈ D₂, G.Adj p₂ x → x = s
  cross : ∀ x ∈ D₁, ∀ y ∈ D₂, G.Adj x y → x = r ∧ y = s
  path₁ : IsPathList G T₁
  path₂ : IsPathList G T₂
  sub₁ : ∀ x ∈ T₁, x ∈ D₁
  sub₂ : ∀ x ∈ T₂, x ∈ D₂
  end₁ : T₁.getLast? = some r
  end₂ : T₂.getLast? = some s
  nbr₁ : ∃ x ∈ T₁, G.Adj a x
  nbr₂ : ∃ x ∈ T₂, G.Adj a x

/-- With the two pieces in hand, the link onto the triangle `{pₙ, r, s}` is a bookkeeping
exercise: the only edges from `F` to the appearance run from `p₁` into the star at `c` and
from `pₙ` into the branch, and both regions avoid the star. -/
theorem mixed_link_of_sectors (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    (hcq : c ∉ q)
    {r s a : V} {D₁ D₂ : Set V} {T₁ T₂ : List V}
    (hrs : G.Adj r s) (hpr : G.Adj p₂ r) (hps : G.Adj p₂ s)
    (hM : MixedSectors G K N c p₁ p₂ r s a D₁ D₂ T₁ T₂) :
    VertexCanBeLinkedOntoTriangle G a p₂ r s := by
  classical
  have hdisjq : Disjoint (N c) (edgeImage φ (trackEdges q)) := star_disjoint_branch h hcq
  have hFK : F ⊆ Kᶜ := h.ready.subset_compl
  have hPF : ∀ x ∈ P, x ∉ K := by
    intro x hx
    have : x ∈ F := by rw [← StarBranchContext.vertexSet_eq h]; exact hx
    exact hFK this
  -- the three paths and their sectors
  have hmain :=
    canBeLinkedOntoTriangle_of_sectors G a
      ![p₂, r, s] ![P, T₁, T₂] ![{x : V | x ∈ P}, D₁, D₂] ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hmain
  · -- the triangle
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hpr.symm, hps.symm, hrs.symm]
  · intro i
    fin_cases i
    · exact (StarBranchContext.isPathFrom_ends h).1
    · exact hM.path₁
    · exact hM.path₂
  · intro i
    fin_cases i
    · exact Or.inr (StarBranchContext.isPathFrom_ends h).2.2
    · exact Or.inr hM.end₁
    · exact Or.inr hM.end₂
  · intro i x hx
    fin_cases i
    · exact hx
    · exact hM.sub₁ x hx
    · exact hM.sub₂ x hx
  · -- pairwise disjointness of the sectors
    intro i j hij x hx hx'
    fin_cases i <;> fin_cases j <;> dsimp only at hx hx'
    · exact absurd rfl hij
    · exact hPF x hx (hM.D₁_subset_K hx')
    · exact hPF x hx (hM.D₂_subset_K hx')
    · exact hPF x hx' (hM.D₁_subset_K hx)
    · exact absurd rfl hij
    · exact hM.disj x hx hx'
    · exact hPF x hx' (hM.D₂_subset_K hx)
    · exact hM.disj x hx' hx
    · exact absurd rfl hij
  · -- the cross edges
    intro i j hij x hx y hy hadj
    have hPD : ∀ (D : Set V) (t : V), D ⊆ K → (∀ z ∈ D, ¬ G.Adj p₁ z) →
        (∀ z ∈ D, G.Adj p₂ z → z = t) → ∀ u ∈ P, ∀ v ∈ D, G.Adj u v → u = p₂ ∧ v = t := by
      intro D t hDK hDN hDt u hu v hv huv
      rcases edges_of_disjoint h hdisjq u hu v (hDK hv) huv with hh | hh
      · exact absurd (hh.1 ▸ huv) (hDN v hv)
      · exact ⟨hh.1, hDt v hv (hh.1 ▸ huv)⟩
    fin_cases i <;> fin_cases j <;> dsimp only at hx hy ⊢
    · exact absurd rfl hij
    · exact hPD D₁ r hM.D₁_subset_K hM.p₁_not_adj_D₁ hM.last₁ x hx y hy hadj
    · exact hPD D₂ s hM.D₂_subset_K hM.p₁_not_adj_D₂ hM.last₂ x hx y hy hadj
    · exact (hPD D₁ r hM.D₁_subset_K hM.p₁_not_adj_D₁ hM.last₁ y hy x hx hadj.symm).symm
    · exact absurd rfl hij
    · exact hM.cross x hx y hy hadj
    · exact (hPD D₂ s hM.D₂_subset_K hM.p₁_not_adj_D₂ hM.last₂ y hy x hx hadj.symm).symm
    · exact (hM.cross y hy x hx hadj.symm).symm
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · exact ⟨p₁, List.mem_of_mem_head? (StarBranchContext.isPathFrom_ends h).2.1, hM.p₁_adj_a.symm⟩
    · exact hM.nbr₁
    · exact hM.nbr₂

/-- If `c` is not on `q`, the neighbours of `p₂` in the appearance are exactly the adjacent pair `r,
s` of the rung, and `p₁` is adjacent to some but not all of the clique at `c`, then the data
`MixedSectors` exist. They come from a hole inside the appearance whose only vertex in the clique at
`c` adjacent to `p₁` is `a`, cut at `a` and at the edge `rs`. -/
theorem exists_mixedSectors (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    (hcq : c ∉ q)
    (r s : V) (hr : r ∈ edgeImage φ (trackEdges q)) (hs : s ∈ edgeImage φ (trackEdges q))
    (hrs : G.Adj r s) (hneighbors : ∀ x ∈ K, G.Adj p₂ x ↔ x = r ∨ x = s)
    (hA : ∃ a ∈ N c, G.Adj p₁ a) (hB : ∃ b ∈ N c, ¬ G.Adj p₁ b) :
    ∃ (a : V) (D₁ D₂ : Set V) (T₁ T₂ : List V),
      MixedSectors G K N c p₁ p₂ r s a D₁ D₂ T₁ T₂ := by
  classical
  obtain ⟨L, a, k, hL, hLK, hhead, haN, haAdj, hp1, hk1, hk2, hkr, hks⟩ :=
    exists_mixed_hole h hcq r s hr hs hrs hA hB
  have hn4 : 4 ≤ L.length := hL.1
  have hnd : L.Nodup := hL.2.1
  have hinj : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      (L[i]'hi) = (L[j]'hj) → i = j := fun i j hi hj he =>
    (List.Nodup.getElem_inj_iff hnd).mp he
  have ha0 : (L[0]'(by omega)) = a := getElem_zero_of_head? hhead (by omega)
  have hrk : (L[k]'(by omega)) = r := by
    rw [List.getElem?_eq_getElem (show k < L.length by omega)] at hkr
    exact Option.some_injective _ hkr
  have hsk : (L[k+1]'(by omega)) = s := by
    rw [List.getElem?_eq_getElem (show k + 1 < L.length by omega)] at hks
    exact Option.some_injective _ hks
  obtain ⟨T₁, T₂, hT₁, hT₂, hidx₁, hidx₂⟩ :=
    arcs_of_hole hL hk1 hk2 a
  have hmem₁ : ∀ x ∈ T₁, x ∈ L := by
    intro x hx
    obtain ⟨i, _, _, hi, rfl⟩ := hidx₁ x hx
    exact List.getElem_mem hi
  have hmem₂ : ∀ x ∈ T₂, x ∈ L := by
    intro x hx
    obtain ⟨i, _, _, hi, rfl⟩ := hidx₂ x hx
    exact List.getElem_mem hi
  have hne₁ : ∀ x ∈ T₁, x ≠ a := by
    intro x hx hxa
    obtain ⟨i, hi1, hik, hi, hix⟩ := hidx₁ x hx
    have : i = 0 := hinj i 0 hi (by omega) (by rw [hix, hxa, ha0])
    omega
  have hne₂ : ∀ x ∈ T₂, x ≠ a := by
    intro x hx hxa
    obtain ⟨i, hi1, hik, hi, hix⟩ := hidx₂ x hx
    have : i = 0 := hinj i 0 hi (by omega) (by rw [hix, hxa, ha0])
    omega
  have hdisj : ∀ x ∈ T₁, x ∉ T₂ := by
    intro x hx hx'
    obtain ⟨i, hi1, hik, hi, hix⟩ := hidx₁ x hx
    obtain ⟨j, hj1, hjn, hj, hjx⟩ := hidx₂ x hx'
    have : i = j := hinj i j hi hj (by rw [hix, hjx])
    omega
  have hsT₂ : s ∈ T₂ := by
    have := List.mem_of_mem_getLast? hT₂.2.2
    rwa [hsk] at this
  refine ⟨a, {x : V | x ∈ T₁}, {x : V | x ∈ T₂}, T₁, T₂, ?_⟩
  refine
    { a_mem_N := haN
      p₁_adj_a := haAdj
      D₁_subset_K := fun x hx => hLK x (hmem₁ x hx)
      D₂_subset_K := fun x hx => hLK x (hmem₂ x hx)
      disj := hdisj
      p₁_not_adj_D₁ := fun x hx => hp1 x (hmem₁ x hx) (hne₁ x hx)
      p₁_not_adj_D₂ := fun x hx => hp1 x (hmem₂ x hx) (hne₂ x hx)
      last₁ := ?_
      last₂ := ?_
      cross := ?_
      path₁ := hT₁.1
      path₂ := hT₂.1
      sub₁ := fun x hx => hx
      sub₂ := fun x hx => hx
      end₁ := by rw [hT₁.2.2, hrk]
      end₂ := by rw [hT₂.2.2, hsk]
      nbr₁ := ?_
      nbr₂ := ?_ }
  · intro x hx hadj
    rcases (hneighbors x (hLK x (hmem₁ x hx))).mp hadj with hxr | hxs
    · exact hxr
    · exact absurd (hxs ▸ hsT₂) (hdisj x hx)
  · intro x hx hadj
    rcases (hneighbors x (hLK x (hmem₂ x hx))).mp hadj with hxr | hxs
    · have hrT₁ : r ∈ T₁ := by
        have := List.mem_of_mem_getLast? hT₁.2.2
        rwa [hrk] at this
      exact absurd (hxr ▸ hx) (hdisj r hrT₁)
    · exact hxs
  · intro x hx y hy hadj
    obtain ⟨i, hi1, hik, hi, hix⟩ := hidx₁ x hx
    obtain ⟨j, hj1, hjn, hj, hjy⟩ := hidx₂ y hy
    have hadj' : G.Adj (L[i]'hi) (L[j]'hj) := by rw [hix, hjy]; exact hadj
    rcases (hL.2.2 i j hi hj).mp hadj' with hc | hc
    · rw [Nat.mod_eq_of_lt (show i + 1 < L.length by omega)] at hc
      have hik' : i = k := by omega
      have hjk' : j = k + 1 := by omega
      subst hik'
      subst hjk'
      exact ⟨by rw [← hix, hrk], by rw [← hjy, hsk]⟩
    · rcases Nat.lt_or_ge (j + 1) L.length with hjl | hjl
      · rw [Nat.mod_eq_of_lt hjl] at hc; omega
      · have hjn' : j + 1 = L.length := by omega
        rw [hjn', Nat.mod_self] at hc
        omega
  · refine ⟨L[1]'(by omega), List.mem_of_mem_head? hT₁.2.1, ?_⟩
    have := (hL.2.2 0 1 (by omega) (by omega)).mpr
      (Or.inl (by rw [Nat.mod_eq_of_lt (show 0 + 1 < L.length by omega)]))
    rwa [ha0] at this
  · refine ⟨L[L.length - 1]'(by omega), List.mem_of_mem_head? hT₂.2.1, ?_⟩
    have := (hL.2.2 0 (L.length - 1) (by omega) (by omega)).mpr
      (Or.inr (by rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]))
    rwa [ha0] at this

end PaperLib.PerfectGraph
