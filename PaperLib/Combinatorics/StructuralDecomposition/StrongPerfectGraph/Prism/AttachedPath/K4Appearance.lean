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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.K4OfPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic

/-!
# An appearance of `K₄` from an attached path

Suppose the two ends of a path `f` outside a prism of a Berge graph each see two adjacent vertices
of a path of the prism, for two different paths `R i` and `R j`, and there are no other edges. This
file finds an appearance of `K₄`. Cut `R i` and `R j` between the two neighbours. Then the four
parts, the third path of the prism and `f` are the six paths of an appearance of `K₄`. The four
vertices of `K₄` are the two triangles of the prism and the two triangles formed by an end of `f`
and its neighbours. If the appearance is degenerate, then the four parts are single vertices, so
`R i` and `R j` have only two vertices.

## Main results

* `JoinsTwoEdges.exists_adj_ends_or_exists_appearance`: the paths `R i` and `R j` have two vertices
  each, or there is a nondegenerate appearance of `K₄`
* `JoinsTwoEdges.exists_adj_ends`: the edges when there is no nondegenerate appearance of `K₄`
* `JoinsTwoEdges.exists_appearance`: the graph `K₄` appears if `s` is not major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
  {s t : V}

/-- A path can be cut between two adjacent vertices `u` and `v`. The two parts end at `x` and start
at `y` with `{x, y} = {u, v}`, and `xy` is the only edge between them. -/
private theorem exists_cut {p : List V} (hp : IsPathFrom G p s t) {u v : V} (hu : u ∈ p)
    (hv : v ∈ p) (huv : G.Adj u v) :
    ∃ L M x y, p = L ++ M ∧ IsPathFrom G L s x ∧ IsPathFrom G M y t ∧
      (∀ z, z = u ∨ z = v ↔ z = x ∨ z = y) ∧
      ∀ z ∈ L, ∀ w ∈ M, z ≠ w ∧ (G.Adj z w ↔ z = x ∧ w = y) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  wlog hij : i + 1 = j generalizing i j
  · obtain ⟨L, M, x, y, h1, h2, h3, h4, h5⟩ := this j hj hv i hi hu huv.symm
      (((hp.adj_iff hi hj).mp huv).resolve_left hij)
    exact ⟨L, M, x, y, h1, h2, h3, fun z => or_comm.trans (h4 z), h5⟩
  subst hij
  refine ⟨p.take (i + 1), p.drop (i + 1), p[i], p[i + 1], (List.take_append_drop _ _).symm,
    hp.take_succ hi, hp.drop hj, fun _ => Iff.rfl, fun z hz w hw => ?_⟩
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hz
  obtain ⟨l, hl, hil, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hw
  refine ⟨hp.isPathList.ne_of_ne_index hk hl (by omega), ?_⟩
  rw [hp.adj_iff hk hl, hp.nodup.getElem_inj_iff,
    hp.nodup.getElem_inj_iff]
  omega

/-- Let the paths `R i = L ++ M` and `R j = L' ++ M'` of a prism be cut at the edges `pq` and
`p'q'`. Let `f` be a path from `s` to `t` such that the edges between `f` and the prism are `sp`,
`sq`, `tp'` and `tq'`. Then the four parts, the third path `R k` and `f` are six paths for `K₄`. -/
private theorem isK4PathSystem_of_cut (h : IsPathOutsidePrism G a b R f s t) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {L M L' M' : List V} {p q p' q' : V}
    (hRi : R i = L ++ M) (hRj : R j = L' ++ M') (hL : IsPathFrom G L (a i) p)
    (hM : IsPathFrom G M q (b i)) (hL' : IsPathFrom G L' (a j) p') (hM' : IsPathFrom G M' q' (b j))
    (hLM : ∀ y ∈ L, ∀ z ∈ M, y ≠ z ∧ (G.Adj y z ↔ y = p ∧ z = q))
    (hLM' : ∀ y ∈ L', ∀ z ∈ M', y ≠ z ∧ (G.Adj y z ↔ y = p' ∧ z = q'))
    (hadj : ∀ x ∈ f, ∀ l, ∀ y ∈ R l, G.Adj x y ↔ (x = s ∧ (y = p ∨ y = q)) ∨
      (x = t ∧ (y = p' ∨ y = q'))) :
    IsK4PathSystem G
      ![![[], L, L', R k], ![[], [], f, M], ![[], [], [], M'], ![[], [], [], []]]
      ![![s, a i, a j, a k], ![p, s, s, q], ![p', t, t, q'], ![b k, b i, b j, s]] where
  isPathFrom u v huv := by
    have hf := h.isPathFrom
    have hRk := h.prism.isPathFrom k
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | assumption
  ne_and_adj_iff u v w x huv hwx hlt y hy z hz := by
    obtain ⟨h, hf, hfR⟩ := h
    -- the edges between two paths of the prism, and between the prism and `f`
    have hRR : ∀ {l m}, l ≠ m → ∀ {y z}, y ∈ R l → z ∈ R m →
        y ≠ z ∧ (G.Adj y z ↔ (y = a l ∧ z = a m) ∨ (y = b l ∧ z = b m)) := fun hlm _ _ hy hz =>
      ⟨fun he => h.disjoint hlm hy (he ▸ hz), h.adj_iff hlm hy hz⟩
    have hRf : ∀ {l y z}, y ∈ R l → z ∈ f → y ≠ z ∧
        (G.Adj y z ↔ (z = s ∧ (y = p ∨ y = q)) ∨ (z = t ∧ (y = p' ∨ y = q'))) :=
      fun hy hz => ⟨fun he => hfR hz _ (he ▸ hy), (G.adj_comm _ _).trans (hadj _ hz _ _ hy)⟩
    have hfR' : ∀ {l y z}, y ∈ f → z ∈ R l → y ≠ z ∧
        (G.Adj y z ↔ (y = s ∧ (z = p ∨ z = q)) ∨ (y = t ∧ (z = p' ∨ z = q'))) :=
      fun hy hz => ⟨fun he => hfR hy _ (he ▸ hz), hadj _ hy _ _ hz⟩
    -- the special vertices that are not on a given part
    obtain ⟨haL, hpL⟩ := hL.ends_mem
    obtain ⟨hqM, hbM⟩ := hM.ends_mem
    obtain ⟨haL', hpL'⟩ := hL'.ends_mem
    obtain ⟨hqM', hbM'⟩ := hM'.ends_mem
    have hLi : ∀ {y}, y ∈ L → y ∈ R i := fun hy => hRi ▸ List.mem_append_left _ hy
    have hMi : ∀ {y}, y ∈ M → y ∈ R i := fun hy => hRi ▸ List.mem_append_right _ hy
    have hLj : ∀ {y}, y ∈ L' → y ∈ R j := fun hy => hRj ▸ List.mem_append_left _ hy
    have hMj : ∀ {y}, y ∈ M' → y ∈ R j := fun hy => hRj ▸ List.mem_append_right _ hy
    have hi : ∀ {y}, y ∈ R i → y ≠ p' ∧ y ≠ q' := fun hy =>
      ⟨(hRR hij hy (hLj hpL')).1, (hRR hij hy (hMj hqM')).1⟩
    have hj : ∀ {y}, y ∈ R j → y ≠ p ∧ y ≠ q := fun hy =>
      ⟨(hRR hij.symm hy (hLi hpL)).1, (hRR hij.symm hy (hMi hqM)).1⟩
    have hk : ∀ {y}, y ∈ R k → (y ≠ p ∧ y ≠ q) ∧ y ≠ p' ∧ y ≠ q' := fun hy =>
      ⟨⟨(hRR hik.symm hy (hLi hpL)).1, (hRR hik.symm hy (hMi hqM)).1⟩,
        (hRR hjk.symm hy (hLj hpL')).1, (hRR hjk.symm hy (hMj hqM')).1⟩
    have hL₁ : ∀ {y}, y ∈ L → y ≠ b i ∧ y ≠ q := fun hy => ⟨(hLM _ hy _ hbM).1, (hLM _ hy _ hqM).1⟩
    have hM₁ : ∀ {y}, y ∈ M → y ≠ a i ∧ y ≠ p := fun hy =>
      ⟨(hLM _ haL _ hy).1.symm, (hLM _ hpL _ hy).1.symm⟩
    have hL₂ : ∀ {y}, y ∈ L' → y ≠ b j ∧ y ≠ q' := fun hy =>
      ⟨(hLM' _ hy _ hbM').1, (hLM' _ hy _ hqM').1⟩
    have hM₂ : ∀ {y}, y ∈ M' → y ≠ a j ∧ y ≠ p' := fun hy =>
      ⟨(hLM' _ haL' _ hy).1.symm, (hLM' _ hpL' _ hy).1.symm⟩
    fin_cases u <;> fin_cases v <;> simp at huv <;> fin_cases w <;> fin_cases x <;>
      simp at hwx hlt <;> simp only [MeetAtEnds] <;> simp at hy hz ⊢
    · simpa [hL₁ hy] using hRR hij (hLi hy) (hLj hz)
    · simpa [hL₁ hy] using hRR hik (hLi hy) hz
    · simpa [hL₁ hy, hi (hLi hy), and_comm] using hRf (hLi hy) hz
    · simpa using hLM y hy z hz
    · simpa [hL₁ hy, hM₂ hz] using hRR hij (hLi hy) (hMj hz)
    · simpa [hL₂ hy] using hRR hjk (hLj hy) hz
    · simpa [hL₂ hy, hj (hLj hy), and_comm] using hRf (hLj hy) hz
    · simpa [hL₂ hy, hM₁ hz] using hRR hij.symm (hLj hy) (hMi hz)
    · simpa using hLM' y hy z hz
    · simpa [hk hy] using hRf hy hz
    · simpa [hM₁ hz] using hRR hik.symm hy (hMi hz)
    · simpa [hM₂ hz] using hRR hjk.symm hy (hMj hz)
    · simpa [hM₁ hz, hi (hMi hz)] using hfR' hy (hMi hz)
    · simpa [hM₂ hz, hj (hMj hz)] using hfR' hy (hMj hz)
    · simpa [hM₁ hy] using hRR hij (hMi hy) (hMj hz)

/-- Two paths `R i` and `R j` of the prism have two vertices each, the vertex `s` is adjacent to
both ends of `R i`, and `t` is adjacent to both ends of `R j`. -/
private def SeesTwoRungs (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) (s t : V) :
    Prop :=
  ∃ i j, i ≠ j ∧ ((R i).length = 2 ∧ G.Adj s (a i) ∧ G.Adj s (b i)) ∧
    (R j).length = 2 ∧ G.Adj t (a j) ∧ G.Adj t (b j)

/-- In a Berge graph, let the ends of a path `f` outside a prism see an edge each on two different
paths of the prism, with no other edges. Then these two paths have only two vertices if `K₄` does
not appear or if the appearance is degenerate. In the first case, `f` is a single vertex. -/
private theorem exists_appearance_or_seesTwoRungs (hout : JoinsTwoEdges G R f s t) (hG : IsBerge G)
    (h : IsPathOutsidePrism G a b R f s t) :
    (s = t ∧ SeesTwoRungs G a b R s t) ∨
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
        IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
          (DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H → SeesTwoRungs G a b R s t) := by
  obtain ⟨i, j, hij, u, hu, u', hu', w, hw, w', hw', huu', hww', hadj⟩ := hout
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  have hp := h.prism
  have hf := h.isPathFrom
  obtain ⟨L, M, p, q, hRi, hL, hM, hpq, hLM⟩ := exists_cut (hp.isPathFrom i) hu hu' huu'
  obtain ⟨L', M', p', q', hRj, hL', hM', hpq', hLM'⟩ := exists_cut (hp.isPathFrom j) hw hw' hww'
  simp only [hpq, hpq'] at hadj
  have hQ :=
    isK4PathSystem_of_cut h hij hki.symm hkj.symm hRi hRj hL hM hL' hM' hLM hLM' hadj
  have hone : ∀ {l x y}, IsPathFrom G l x y → l.length = 1 → x = y := fun hl h1 =>
    by_contra fun hxy => by
      have := hl.two_le_length_of_ends_ne hxy
      omega
  have hshort : L.length = 1 → L'.length = 1 → M.length = 1 → M'.length = 1 →
      SeesTwoRungs G a b R s t := fun h1 h2 h3 h4 => by
    obtain ⟨hs, ht⟩ := hf.ends_mem
    obtain rfl := hone hL h1
    obtain rfl := hone hL' h2
    obtain rfl := hone hM h3
    obtain rfl := hone hM' h4
    exact ⟨i, j, hij, ⟨by simp [hRi, h1, h3], (hadj s hs i _ (hp.a_mem i)).mpr (by simp),
      (hadj s hs i _ (hp.b_mem i)).mpr (by simp)⟩, by simp [hRj, h2, h4],
      (hadj t ht j _ (hp.a_mem j)).mpr (by simp), (hadj t ht j _ (hp.b_mem j)).mpr (by simp)⟩
  by_cases hlen : 6 ≤ L.length + L'.length + f.length + M.length + M'.length
  · obtain ⟨n, H, K, happ, hdeg⟩ := hQ.exists_appearance hG (hp.two_le_length k) hlen
    exact Or.inr ⟨n, H, K, happ, fun hd =>
      let ⟨h1, h2, h3, h4⟩ := hdeg hd
      hshort h1 h2 h3 h4⟩
  · have pL := hL.isPathList.length_pos
    have pM := hM.isPathList.length_pos
    have pL' := hL'.isPathList.length_pos
    have pM' := hM'.isPathList.length_pos
    have pf := hf.isPathList.length_pos
    exact Or.inl ⟨hone hf (by omega), hshort (by omega) (by omega) (by omega) (by omega)⟩

/-- Let `f` be a path from `s` to `t` outside a prism of a Berge graph, such that the neighbours of
`s` in the prism are two adjacent vertices of one path, and those of `t` are two adjacent vertices
of another path. Then these two paths have two vertices each, or there is a nondegenerate appearance
of `K₄`. In the first case, `s` sees both ends of one of them and `t` sees both ends of the other
one. This is statement 10.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). It is
stated there for the path of statement 10.1, without the ends that `s` and `t` see. -/
theorem JoinsTwoEdges.exists_adj_ends_or_exists_appearance
    (hout : JoinsTwoEdges G R f s t) (hG : IsBerge G) (h : IsPathOutsidePrism G a b R f s t) :
    (∃ i j, i ≠ j ∧ ((R i).length = 2 ∧ G.Adj s (a i) ∧ G.Adj s (b i)) ∧
      (R j).length = 2 ∧ G.Adj t (a j) ∧ G.Adj t (b j)) ∨
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
  rcases exists_appearance_or_seesTwoRungs hout hG h with
    ⟨-, hsee⟩ | ⟨n, H, K, happ, hdeg⟩
  · exact Or.inl hsee
  · exact or_iff_not_imp_left.mpr fun hno => ⟨n, H, K, happ, fun hd => hno (hdeg hd)⟩

/-- In the setting of `JoinsTwoEdges.exists_adj_ends_or_exists_appearance`, if there is no
nondegenerate appearance of `K₄`, then `s` sees both ends of a path of the prism with two vertices,
and `t` sees both ends of another one. -/
theorem JoinsTwoEdges.exists_adj_ends (hout : JoinsTwoEdges G R f s t) (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G) (h : IsPathOutsidePrism G a b R f s t) :
    ∃ i j, i ≠ j ∧ ((R i).length = 2 ∧ G.Adj s (a i) ∧ G.Adj s (b i)) ∧
      (R j).length = 2 ∧ G.Adj t (a j) ∧ G.Adj t (b j) :=
  (hout.exists_adj_ends_or_exists_appearance hG h).resolve_right hK4

/-- In the setting of `JoinsTwoEdges.exists_adj_ends_or_exists_appearance`, the graph `K₄` appears
if `s` is not major. This is the last claim in the first outcome of statement 10.1 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem JoinsTwoEdges.exists_appearance (hout : JoinsTwoEdges G R f s t)
    (hG : IsBerge G) (h : IsPathOutsidePrism G a b R f s t) (hs : ¬ MajorForPrism G a b s) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K := by
  rcases exists_appearance_or_seesTwoRungs hout hG h with
    ⟨rfl, i, j, hij, ⟨-, hai, hbi⟩, -, haj, hbj⟩ | ⟨n, H, K, happ, -⟩
  · exact absurd ⟨⟨i, hai, j, haj, hij⟩, i, hbi, j, hbj, hij⟩ hs
  · exact ⟨n, H, K, happ⟩

end PaperLib.PerfectGraph
