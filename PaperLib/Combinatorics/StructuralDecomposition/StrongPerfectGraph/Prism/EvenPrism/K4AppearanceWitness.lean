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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.AddBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.AddBranchBipartite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.AddBranchK4
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.AddBranchNondegenerate
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# An appearance of `K₄` from a prism and a path

A prism together with a path whose ends each see two adjacent vertices on different paths of the
prism, and nothing else, form the line graph of a bipartite subdivision of `K₄`. The appearance is
nondegenerate, or it is degenerate and the two paths involved have length one.

## Main results

* `exists_k4_appearance_witness`: the appearance of `K₄` on the prism and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Any vertex of an edge in `trackEdges q` belongs to `q`. -/
private theorem mem_of_mem_trackEdges {W : Type*} {q : List W} {e : Sym2 W}
    (he : e ∈ trackEdges q) {w : W} (hw : w ∈ e) : w ∈ q := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> exact List.getElem_mem _

/-- Consecutive vertices on a prism rung correspond to the two edges incident with an internal
point of the matching theta track. -/
private theorem thetaAttachmentPoint_of_succ
    {V : Type*} {G : SimpleGraph V} {K : Set V} {m : ℕ} {Theta : SimpleGraph (Fin m)}
    {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (phi : Theta.lineGraph ≃g G.induce K)
    (hTheta : IsThetaDatum Theta x y Q)
    {i : Fin 3} {R : List V}
    (hQR : (Q i).length = R.length + 1)
    (hcorr : ∀ (k : ℕ) (hk : k + 1 < (Q i).length),
      ∃ he : s((Q i)[k]'(by omega), (Q i)[k + 1]'hk) ∈ Theta.edgeSet,
        R[k]? = some (↑(phi ⟨_, he⟩) : V))
    {p q : ℕ} (hp : p < R.length) (hq : q < R.length)
    {v v' : V} (hpv : R[p]'hp = v) (hqv : R[q]'hq = v') (hpq : p + 1 = q) :
    ∃ z : Fin m, z ∈ trackInterior (Q i) ∧
      ∀ e : Theta.edgeSet,
        z ∈ (e : Sym2 (Fin m)) ↔ ((↑(phi e) : V) = v ∨ (↑(phi e) : V) = v') := by
  obtain ⟨_, htrack, _, hdisj, _, _, hedges⟩ := hTheta
  subst q
  have hpQ : p + 1 < (Q i).length := by rw [hQR]; omega
  have hp2Q : p + 2 < (Q i).length := by rw [hQR]; omega
  let z : Fin m := (Q i)[p + 1]'hpQ
  have hz : z ∈ trackInterior (Q i) := mem_trackInterior_getElem (Q i) p hp2Q
  obtain ⟨hep, hmapp⟩ := hcorr p hpQ
  obtain ⟨heq, hmapq⟩ := hcorr (p + 1) hp2Q
  let ep : Theta.edgeSet := ⟨s((Q i)[p]'(by omega), (Q i)[p + 1]'hpQ), hep⟩
  let eq : Theta.edgeSet := ⟨s((Q i)[p + 1]'hpQ, (Q i)[p + 2]'hp2Q), heq⟩
  have hphiEp : (↑(phi ep) : V) = v := by
    rw [List.getElem?_eq_getElem hp] at hmapp
    exact (Option.some_injective _ hmapp).symm.trans hpv
  have hphiEq : (↑(phi eq) : V) = v' := by
    rw [List.getElem?_eq_getElem hq] at hmapq
    exact (Option.some_injective _ hmapq).symm.trans hqv
  refine ⟨z, hz, fun e => ⟨fun hze => ?_, ?_⟩⟩
  · have heUnion : (e : Sym2 (Fin m)) ∈ ⋃ r : Fin 3, trackEdges (Q r) := by
      rw [← hedges]; exact e.property
    simp only [Set.mem_iUnion] at heUnion
    obtain ⟨r, her⟩ := heUnion
    have hri : r = i := by
      by_contra hne
      exact hdisj i r (fun h => hne h.symm) z hz (mem_of_mem_trackEdges her hze)
    subst r
    obtain ⟨t, ht, het⟩ := her
    have hends : z = (Q i)[t]'(by omega) ∨ z = (Q i)[t + 1]'ht := by
      rw [het] at hze; exact Sym2.mem_iff.mp hze
    have hnd : (Q i).Nodup := (htrack i).1.2.1
    have hindex : t = p ∨ t = p + 1 := by
      rcases hends with h | h
      · exact Or.inr (hnd.getElem_inj_iff.mp h).symm
      · have := hnd.getElem_inj_iff.mp h; exact Or.inl (by omega)
    rcases hindex with rfl | rfl
    · exact Or.inl ((Subtype.ext het : e = ep) ▸ hphiEp)
    · exact Or.inr ((Subtype.ext het : e = eq) ▸ hphiEq)
  · rintro (hmap | hmap)
    · have heEp : e = ep := phi.injective (Subtype.ext (hmap.trans hphiEp.symm))
      rw [heEp]; exact Sym2.mem_mk_right _ _
    · have heEq : e = eq := phi.injective (Subtype.ext (hmap.trans hphiEq.symm))
      rw [heEq]; exact Sym2.mem_mk_left _ _

/-- The two host-graph edges representing adjacent vertices of one prism rung meet at an
internal point of the corresponding theta track, and these are exactly the two edges incident
with that point. -/
private theorem thetaAttachmentPoint
    {V : Type*} {G : SimpleGraph V} {K : Set V} {m : ℕ} {Theta : SimpleGraph (Fin m)}
    {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (phi : Theta.lineGraph ≃g G.induce K)
    (hTheta : IsThetaDatum Theta x y Q)
    {i : Fin 3} {R : List V}
    (hQR : (Q i).length = R.length + 1)
    (hcorr : ∀ (k : ℕ) (hk : k + 1 < (Q i).length),
      ∃ he : s((Q i)[k]'(by omega), (Q i)[k + 1]'hk) ∈ Theta.edgeSet,
        R[k]? = some (↑(phi ⟨_, he⟩) : V))
    (hR : IsPathList G R) {u u' : V}
    (hu : u ∈ R) (hu' : u' ∈ R) (huu' : G.Adj u u') :
    ∃ z : Fin m, z ∈ trackInterior (Q i) ∧
      ∀ e : Theta.edgeSet,
        z ∈ (e : Sym2 (Fin m)) ↔ ((↑(phi e) : V) = u ∨ (↑(phi e) : V) = u') := by
  obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp hu'
  have hadj : G.Adj (R[j]'hj) (R[k]'hk) := by simpa [hju, hku] using huu'
  rcases (hR.adj_iff hj hk).mp hadj with hjk | hkj
  · exact thetaAttachmentPoint_of_succ phi hTheta hQR hcorr hj hk hju hku hjk
  · obtain ⟨z, hz, hinc⟩ :=
      thetaAttachmentPoint_of_succ phi hTheta hQR hcorr hk hj hku hju hkj
    exact ⟨z, hz, fun e => by rw [hinc e]; tauto⟩

/-- Let `f` be a path from `f₁` to `fn` off a prism, where `f₁` sees exactly two adjacent vertices
`u, u'` of the first path, `fn` sees exactly two adjacent vertices `w, w'` of the second path, and
there are no other edges from `f` to the prism. Then the prism together with `f` is an appearance of
`K₄`. It is nondegenerate, or it is degenerate and the first two paths of the prism have length one.
-/
theorem exists_k4_appearance_witness
    {V : Type*}
    (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V)
    (K : Set V) (f : List V) (f₁ fn u u' w w' : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hfNonmajor : ∀ x ∈ f, ¬ MajorForPrism G a b x)
    (hu : u ∈ R 0) (hu' : u' ∈ R 0) (huu' : G.Adj u u')
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hw : w ∈ R 1) (hw' : w' ∈ R 1) (hww' : G.Adj w w')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (K' : Set V),
      K' = K ∪ {x : V | x ∈ f} ∧
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
      (NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∨
        (DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ∧
          pathLength (R 0) = 1 ∧ pathLength (R 1) = 1)) := by
  classical
  obtain ⟨-, -, hab, hR0, hR1, hR2, -, -, -⟩ := id hprism
  obtain ⟨Theta, x, y, Q, phi, hTheta⟩ := exists_isPrismTheta G a b R K hprism hK
  obtain ⟨z, hz, hzinc⟩ := thetaAttachmentPoint phi hTheta.1
    (hTheta.2.1 0) (hTheta.2.2 0) hR0.1 hu hu' huu'
  obtain ⟨z', hz', hz'inc⟩ := thetaAttachmentPoint phi hTheta.1
    (hTheta.2.1 1) (hTheta.2.2 1) hR1.1 hw hw' hww'
  obtain ⟨hxy, htracks, hlengths, hdisjoint, hinteriors, hcover, hedges⟩ := hTheta.1
  have hz'Q1 : z' ∈ Q 1 := List.mem_of_mem_tail (List.mem_of_mem_dropLast hz')
  have hzz' : z ≠ z' := fun heq => hdisjoint 0 1 (by decide) z hz (heq ▸ hz'Q1)
  have hznadj : ¬ Theta.Adj z z' := by
    intro hadj
    have hedge : s(z, z') ∈ Theta.edgeSet := (SimpleGraph.mem_edgeSet Theta).mpr hadj
    rw [hedges] at hedge
    simp only [Set.mem_iUnion] at hedge
    obtain ⟨i, hi⟩ := hedge
    have hi0 : i = 0 := by
      by_contra hne
      exact hdisjoint 0 i (fun h => hne h.symm) z hz
        (mem_of_mem_trackEdges hi (Sym2.mem_mk_left _ _))
    subst i
    exact hdisjoint 1 0 (by decide) z' hz' (mem_of_mem_trackEdges hi (Sym2.mem_mk_right _ _))
  have huK : u ∈ K := by rw [hK]; exact Or.inl (Or.inl hu)
  have hu'K : u' ∈ K := by rw [hK]; exact Or.inl (Or.inl hu')
  have hwK : w ∈ K := by rw [hK]; exact Or.inl (Or.inr hw)
  have hw'K : w' ∈ K := by rw [hK]; exact Or.inl (Or.inr hw')
  obtain ⟨H, rho, p, psi, hext, hplen⟩ :=
    exists_thetaBranchExtension G K _ Theta phi z z' hzz' hznadj
      f f₁ fn u u' w w' hf hfK
      hf₁u hf₁u' hfnw hfnw' hother hzinc hz'inc
  have hbranch :=
    isSubdivision_k4_of_thetaBranchExtension Theta x y Q
      ⟨hxy, htracks, hlengths, hdisjoint, hinteriors, hcover, hedges⟩
      z z' hz hz' H rho p hext
  have hparity := formPrism_rungs_same_parity G hG a b (R 0) (R 1) (R 2) hprism
  have hbip :=
    isBipartite_thetaBranchExtension_of_prism G hG a b R K hprism hK hparity _ Theta x y Q phi
      hTheta z z' hz hz' f f₁ fn u u' w w' hf hfK hfNonmajor
      hu hu' hf₁u hf₁u' hw hw' hfnw hfnw' hother hzinc hz'inc
      _ H rho p hext hplen
  have hRtwo : ∀ i : Fin 3, 2 ≤ (R i).length := by
    intro i
    have hpath : IsPathFrom G (R i) (a i) (b i) := by
      fin_cases i
      · exact hR0
      · exact hR1
      · exact hR2
    have hpos : 0 < (R i).length := path_length_pos hpath.1
    by_contra hlt
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (show (R i).length = 1 by omega)
    have haeq : c = a i := by simpa [hc] using hpath.2.1
    have hbeq : c = b i := by simpa [hc] using hpath.2.2
    exact hab i i (haeq.symm.trans hbeq)
  have hnondeg :=
    nondegenerate_or_short_rungs_of_thetaBranchExtension R hRtwo _ _ Theta x y Q
      ⟨hxy, htracks, hlengths, hdisjoint, hinteriors, hcover, hedges⟩
      hTheta.2.1 z z' hz hz' H rho p hext hbranch.1
  refine ⟨_, H, K ∪ {x : V | x ∈ f}, rfl, ⟨⟨hbranch.2, hbip⟩, ⟨psi⟩⟩, ?_⟩
  rcases hnondeg with hnondeg | hlens
  · exact Or.inl hnondeg
  · by_cases hdeg : DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H
    · exact Or.inr ⟨hdeg, hlens⟩
    · exact Or.inl hdeg

end PaperLib.PerfectGraph
