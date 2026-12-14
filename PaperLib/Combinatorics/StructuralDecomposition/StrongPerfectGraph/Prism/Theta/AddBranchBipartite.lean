/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.PrismLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# When a theta graph with an extra branch is bipartite

A branch extension of a theta graph is a subdivision of `K₄`, so its cycle space is spanned by four
cycles. This file checks that these cycles are even under a parity condition on the track lengths.
For the branch extension coming from a prism and a path in a Berge graph, the condition holds
because the three paths of the prism have the same parity.

## Main results

* `isBipartite_thetaBranchExtension_of_parity`: a parity criterion for bipartiteness
* `isBipartite_thetaBranchExtension_of_prism`: the extension from a prism and a path is bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Two distinct elements belonging to a two-element set determine the same membership predicate. -/
private theorem pair_mem_iff_of_injective_pair {X : Type*} {a b c d : X}
    (hab : a ≠ b) (ha : a = c ∨ a = d) (hb : b = c ∨ b = d) :
    ∀ t : X, (t = a ∨ t = b) ↔ (t = c ∨ t = d) := by
  intro t
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · simp only [ha, hb]
  · simp only [ha, hb, or_comm]
  · exact (hab (ha.trans hb.symm)).elim

/-- A nonempty sub-slice of an induced path is an induced path between its endpoints. -/
private theorem isPathFrom_slice_le {V : Type*} {G : SimpleGraph V} {q : List V}
    (hq : IsPathList G q) {i j : ℕ} (hij : i ≤ j) (hj : j < q.length) :
    IsPathFrom G (trackSlice q i j)
      (q[i]'(by omega)) (q[j]'hj) := by
  refine ⟨?_, head?_slice q hij hj, getLast?_slice q hij hj⟩
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hlen : (trackSlice q i j).length = 1 := by
      rw [length_trackSlice q hj hij]
      omega
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
    rw [hv]
    exact isPathList_singleton G v
  · exact isPathList_slice hq hlt hj

/-- Equivalent evenness implies equality modulo two. -/
private theorem mod_two_eq_of_even_iff {r s : ℕ} (h : Even r ↔ Even s) :
    r % 2 = s % 2 := by
  rw [Nat.even_iff, Nat.even_iff] at h
  have hr := Nat.mod_lt r (by decide : 0 < 2)
  have hs := Nat.mod_lt s (by decide : 0 < 2)
  omega

/-- A theta graph whose three tracks have lengths of the same parity admits a proper `{0, 1}`
coloring agreeing with index parity along every track. -/
private theorem exists_theta_parity_coloring {m : ℕ}
    (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (hΘ : IsThetaDatum Θ x y Q)
    (hQpar : ∀ i : Fin 3, trackLength (Q i) % 2 = trackLength (Q 0) % 2) :
    ∃ cΘ : Fin m → ℕ,
      (∀ v, cΘ v < 2) ∧
      (∀ (i : Fin 3) (k : ℕ) (hk : k < (Q i).length), cΘ ((Q i)[k]'hk) = k % 2) ∧
      (∀ {c d : Fin m}, Θ.Adj c d → cΘ c ≠ cΘ d) := by
  classical
  obtain ⟨hxy, hQtrack, hQlen, hQdisj, -, hQcover, hΘedges⟩ := hΘ
  have hQmem : ∀ v : Fin m, ∃ i : Fin 3, v ∈ Q i := by
    intro v
    rcases hQcover v with rfl | rfl | ⟨i, hi⟩
    · exact ⟨0, List.mem_of_mem_head? (hQtrack 0).2.1⟩
    · exact ⟨0, List.mem_of_mem_getLast? (hQtrack 0).2.2⟩
    · exact ⟨i, mem_track_of_mem_trackInterior hi⟩
  let RepΘ := Σ i : Fin 3, Fin ((Q i).length)
  have hRepΘ : ∀ v : Fin m, ∃ r : RepΘ, (Q r.1)[r.2.val]'r.2.isLt = v := by
    intro v
    obtain ⟨i, hi⟩ := hQmem v
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hi
    exact ⟨⟨i, ⟨k, hk⟩⟩, hkv⟩
  let repΘ : Fin m → RepΘ := fun v => Classical.choose (hRepΘ v)
  have hrepΘ : ∀ v : Fin m, (Q (repΘ v).1)[(repΘ v).2.val]'(repΘ v).2.isLt = v :=
    fun v => Classical.choose_spec (hRepΘ v)
  have hreprParity : ∀ {i j : Fin 3} {ki kj : ℕ}
      (hki : ki < (Q i).length) (hkj : kj < (Q j).length),
      (Q i)[ki]'hki = (Q j)[kj]'hkj → ki % 2 = kj % 2 := by
    intro i j ki kj hki hkj heq
    have ⟨⟨_, hndi, _⟩, hheadi?, hlasti?⟩ := hQtrack i
    have ⟨⟨_, hndj, _⟩, hheadj?, hlastj?⟩ := hQtrack j
    by_cases hij : i = j
    · subst j
      have hkij : ki = kj := hndi.getElem_inj_iff.mp heq
      omega
    · have hni : (Q i)[ki]'hki ∉ trackInterior (Q i) := fun hint =>
        hQdisj i j hij _ hint (heq.symm ▸ List.getElem_mem hkj)
      have hnj : (Q j)[kj]'hkj ∉ trackInterior (Q j) := fun hint =>
        hQdisj j i (Ne.symm hij) _ hint (heq ▸ List.getElem_mem hki)
      have hiEnds := mem_ends_of_mem hheadi? hlasti? (List.getElem_mem hki) hni
      have hjEnds := mem_ends_of_mem hheadj? hlastj? (List.getElem_mem hkj) hnj
      have hposi : 0 < (Q i).length := by have := hQlen i; omega
      have hposj : 0 < (Q j).length := by have := hQlen j; omega
      have hheadi : (Q i)[0]'hposi = x := track_head (hQtrack i) hposi
      have hheadj : (Q j)[0]'hposj = x := track_head (hQtrack j) hposj
      have hlasti : (Q i)[(Q i).length - 1]'(by omega) = y :=
        getElem_last_of_getLast? hlasti? hposi
      have hlastj : (Q j)[(Q j).length - 1]'(by omega) = y :=
        getElem_last_of_getLast? hlastj? hposj
      rcases hiEnds with hiX | hiY <;> rcases hjEnds with hjX | hjY
      · have eki : ki = 0 := hndi.getElem_inj_iff.mp (hiX.trans hheadi.symm)
        have ekj : kj = 0 := hndj.getElem_inj_iff.mp (hjX.trans hheadj.symm)
        omega
      · exact (hxy (hiX.symm.trans (heq.trans hjY))).elim
      · exact (hxy (hjX.symm.trans (heq.symm.trans hiY))).elim
      · have eki : ki = (Q i).length - 1 := hndi.getElem_inj_iff.mp (hiY.trans hlasti.symm)
        have ekj : kj = (Q j).length - 1 := hndj.getElem_inj_iff.mp (hjY.trans hlastj.symm)
        have hpij : trackLength (Q i) % 2 = trackLength (Q j) % 2 := by rw [hQpar i, hQpar j]
        simp only [trackLength] at hpij
        omega
  let cΘ : Fin m → ℕ := fun v => (repΘ v).2.val % 2
  have hcΘ_at : ∀ (i : Fin 3) (k : ℕ) (hk : k < (Q i).length), cΘ ((Q i)[k]'hk) = k % 2 :=
    fun i k hk => hreprParity (repΘ ((Q i)[k]'hk)).2.isLt hk (hrepΘ _)
  refine ⟨cΘ, fun v => Nat.mod_lt _ (by decide), hcΘ_at, ?_⟩
  intro c d hcd
  have hedge : s(c, d) ∈ Θ.edgeSet := (SimpleGraph.mem_edgeSet Θ).mpr hcd
  rw [hΘedges] at hedge
  simp only [Set.mem_iUnion] at hedge
  obtain ⟨i, k, hk, he⟩ := hedge
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcΘ_at i k (by omega), hcΘ_at i (k + 1) hk]
    omega
  · rw [hcΘ_at i (k + 1) hk, hcΘ_at i k (by omega)]
    omega

/-- A branch extension is bipartite when all theta tracks share parity and the new track matches
the parity shift between its attachment indices. -/
private theorem thetaExtension_isBipartite_of_parity {m m' : ℕ}
    (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (hΘ : IsThetaDatum Θ x y Q)
    (z z' : Fin m) (k0 k1 : ℕ)
    (hk0 : k0 < (Q 0).length) (hk1 : k1 < (Q 1).length)
    (hzpos : (Q 0)[k0]'hk0 = z) (hz'pos : (Q 1)[k1]'hk1 = z')
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p)
    (hQpar : ∀ i : Fin 3, trackLength (Q i) % 2 = trackLength (Q 0) % 2)
    (hpPar : (k0 + trackLength p) % 2 = k1 % 2) :
    H.IsBipartite := by
  classical
  obtain ⟨hρ, -, hpTrack, hp2, hpNew, hHcover, hHedges⟩ := hext
  have ⟨⟨_, hpnd, _⟩, hphead?, hplast?⟩ := hpTrack
  obtain ⟨cΘ, hcΘ_lt, hcΘ_at, hcΘ_valid⟩ := exists_theta_parity_coloring Θ x y Q hΘ hQpar
  have hpPos : 0 < p.length := by omega
  let RepH := Fin m ⊕ Fin p.length
  let repVal : RepH → Fin m' := Sum.elim ρ (fun k => p[k.val]'k.isLt)
  have hRepH : ∀ v : Fin m', ∃ r : RepH, repVal r = v := by
    intro v
    rcases hHcover v with ⟨c, rfl⟩ | hv
    · exact ⟨Sum.inl c, rfl⟩
    · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (mem_track_of_mem_trackInterior hv)
      exact ⟨Sum.inr ⟨k, hk⟩, hkv⟩
  let repH : Fin m' → RepH := fun v => Classical.choose (hRepH v)
  have hrepH : ∀ v : Fin m', repVal (repH v) = v := fun v => Classical.choose_spec (hRepH v)
  let repColor : RepH → ℕ := Sum.elim cΘ (fun k => (k0 + k.val) % 2)
  have hcΘz : cΘ z = k0 % 2 := by simpa only [hzpos] using hcΘ_at 0 k0 hk0
  have hcΘz' : cΘ z' = k1 % 2 := by simpa only [hz'pos] using hcΘ_at 1 k1 hk1
  have hcrossColor : ∀ (c : Fin m) (j : Fin p.length),
      repVal (Sum.inl c) = repVal (Sum.inr j) →
        repColor (Sum.inl c) = repColor (Sum.inr j) := by
    intro c j hrs
    simp only [repVal, Sum.elim_inl, Sum.elim_inr] at hrs
    have hjnot : p[j.val]'j.isLt ∉ trackInterior p := fun hjint => hpNew _ hjint ⟨c, hrs⟩
    rcases mem_ends_of_mem hphead? hplast? (List.getElem_mem j.isLt) hjnot with hjz | hjz'
    · have hc : c = z := hρ (hrs.trans hjz)
      have hj0 : j.val = 0 := hpnd.getElem_inj_iff.mp (hjz.trans (track_head hpTrack hpPos).symm)
      subst c
      simp only [repColor, Sum.elim_inl, Sum.elim_inr, hcΘz]
      omega
    · have hc : c = z' := hρ (hrs.trans hjz')
      have hjlast : j.val = p.length - 1 :=
        hpnd.getElem_inj_iff.mp (hjz'.trans (getElem_last_of_getLast? hplast? hpPos).symm)
      subst c
      simp only [repColor, Sum.elim_inl, Sum.elim_inr, hcΘz']
      simp only [trackLength] at hpPar
      omega
  have hrepColor : ∀ {r s : RepH}, repVal r = repVal s → repColor r = repColor s := by
    intro r s hrs
    rcases r with c | i <;> rcases s with d | j
    · simp only [repVal, Sum.elim_inl] at hrs
      rw [hρ hrs]
    · exact hcrossColor c j hrs
    · exact (hcrossColor d i hrs.symm).symm
    · simp only [repVal, Sum.elim_inr] at hrs
      have hij : i.val = j.val := hpnd.getElem_inj_iff.mp hrs
      simp only [repColor, Sum.elim_inr]
      omega
  let colorNat : Fin m' → ℕ := fun v => repColor (repH v)
  have hcolor_at : ∀ r : RepH, colorNat (repVal r) = repColor r :=
    fun r => hrepColor (hrepH _)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨colorNat v, by
      dsimp only [colorNat, repColor]
      rcases repH v with c | i
      · exact hcΘ_lt c
      · exact Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro c d hcd hsame
  have hedge : s(c, d) ∈ H.edgeSet := (SimpleGraph.mem_edgeSet H).mpr hcd
  rw [hHedges] at hedge
  rcases hedge with ⟨e, he, hemap⟩ | ⟨k, hk, he⟩
  · induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : Θ.Adj u v := (SimpleGraph.mem_edgeSet Θ).mp he
      have hmap : s(ρ u, ρ v) = s(c, d) := by simpa only [Sym2.map_mk] using hemap
      have hcu : colorNat (ρ u) = cΘ u := hcolor_at (Sum.inl u)
      have hcv : colorNat (ρ v) = cΘ v := hcolor_at (Sum.inl v)
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcΘ_valid huv (by simpa only [hcu, hcv] using congrArg Fin.val hsame)
      · exact hcΘ_valid huv (by simpa only [hcu, hcv] using (congrArg Fin.val hsame).symm)
  · have hc0 : colorNat (p[k]'(by omega)) = (k0 + k) % 2 :=
      hcolor_at (Sum.inr ⟨k, by omega⟩)
    have hc1 : colorNat (p[k + 1]'hk) = (k0 + (k + 1)) % 2 :=
      hcolor_at (Sum.inr ⟨k + 1, hk⟩)
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hv := congrArg Fin.val hsame
      simp only [hc0, hc1] at hv
      omega
    · have hv := congrArg Fin.val hsame
      simp only [hc0, hc1] at hv
      omega

/-- The two rung vertices adjacent to the split vertex `z = (Q i)[k]` form the attachment pair
`{u, u'}` and are both adjacent to `f₀`. -/
private theorem prism_track_split_attachments {V : Type*} {G : SimpleGraph V}
    {R : Fin 3 → List V} {K : Set V} {m : ℕ} {Θ : SimpleGraph (Fin m)} {x y : Fin m}
    {Q : Fin 3 → List (Fin m)} {φ : Θ.lineGraph ≃g G.induce K}
    (hΘ : IsPrismTheta G R K Θ x y Q φ) {i : Fin 3} (hRi : IsPathList G (R i))
    {k : ℕ} (hk0 : 0 < k) (hknext : k + 1 < (Q i).length) (hkR : k < (R i).length)
    {z : Fin m} (hzpos : (Q i)[k]'(by omega) = z)
    {u u' f₀ : V} (hf₀u : G.Adj f₀ u) (hf₀u' : G.Adj f₀ u')
    (hzinc : ∀ e : Θ.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = u ∨ (↑(φ e) : V) = u')) :
    (∀ t : V, (t = (R i)[k - 1]'(by omega) ∨ t = (R i)[k]'hkR) ↔ (t = u ∨ t = u')) ∧
      G.Adj f₀ ((R i)[k - 1]'(by omega)) ∧ G.Adj f₀ ((R i)[k]'hkR) := by
  obtain ⟨-, -, hφedge⟩ := hΘ
  obtain ⟨heL, hphiL⟩ := hφedge i (k - 1) (by omega)
  obtain ⟨heR, hphiR⟩ := hφedge i k hknext
  have hmapL : (↑(φ ⟨_, heL⟩) : V) = (R i)[k - 1]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega)] at hphiL
    exact (Option.some_injective _ hphiL).symm
  have hmapR : (↑(φ ⟨_, heR⟩) : V) = (R i)[k]'hkR := by
    rw [List.getElem?_eq_getElem hkR] at hphiR
    exact (Option.some_injective _ hphiR).symm
  have hzL : z ∈ s((Q i)[k - 1]'(by omega), (Q i)[k - 1 + 1]'(by omega)) := by
    rw [getElem_eq_of_index_eq (Q i) (Nat.sub_add_cancel hk0) _ (by omega), hzpos]
    exact Sym2.mem_mk_right _ _
  have hpairL : (R i)[k - 1]'(by omega) = u ∨ (R i)[k - 1]'(by omega) = u' := by
    rw [← hmapL]
    exact (hzinc ⟨_, heL⟩).mp hzL
  have hpairR : (R i)[k]'hkR = u ∨ (R i)[k]'hkR = u' := by
    rw [← hmapR]
    exact (hzinc ⟨_, heR⟩).mp (hzpos ▸ Sym2.mem_mk_left _ _)
  have hne : (R i)[k - 1]'(by omega) ≠ (R i)[k]'hkR :=
    path_ne_of_ne_index hRi (by omega) hkR (by omega)
  refine ⟨pair_mem_iff_of_injective_pair hne hpairL hpairR, ?_, ?_⟩
  · rcases hpairL with h | h <;> simpa only [h]
  · rcases hpairR with h | h <;> simpa only [h]

/-- A vertex of a duplicate-free list at an index outside `[a, b]` does not lie in
`trackSlice q a b`. -/
private theorem getElem_not_mem_trackSlice {V : Type*} {q : List V} (hnd : q.Nodup)
    {a b t : ℕ} (hb : b < q.length) (hab : a ≤ b) (ht : t < q.length)
    (hout : ¬ (a ≤ t ∧ t ≤ b)) : q[t]'ht ∉ trackSlice q a b := by
  intro hc
  obtain ⟨s, hs, has, hsb, heq⟩ := (mem_trackSlice_iff hb hab).mp hc
  have hst : s = t := hnd.getElem_inj_iff.mp heq
  exact hout ⟨hst ▸ has, hst ▸ hsb⟩

/-- Gluing a rung-0 slice, the path `f`, and a reversed rung-1 slice yields an even hole in a Berge
graph whenever the combined length is at least `4`. -/
private theorem prism_side_hole_even {V : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {R : Fin 3 → List V} {K : Set V}
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hdisj01 : ∀ q ∈ R 0, q ∉ R 1)
    {f : List V} {f₁ fn u u' w w' : V} (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ v ∈ f, v ∈ Kᶜ)
    (hu : u ∈ R 0) (hu' : u' ∈ R 0) (hw : w ∈ R 1) (hw' : w' ∈ R 1)
    (hother : ∀ v ∈ f, ∀ k ∈ K, G.Adj v k →
      (v = f₁ ∧ (k = u ∨ k = u')) ∨ (v = fn ∧ (k = w ∨ k = w')))
    {S0 S1 : List V} {e0 r0 e1 r1 : V}
    (hS0 : IsPathFrom G S0 e0 r0) (hS1 : IsPathFrom G S1 e1 r1)
    (hS0sub : ∀ q ∈ S0, q ∈ R 0) (hS1sub : ∀ q ∈ S1, q ∈ R 1) (he1R : e1 ∈ R 1)
    (hS0att : ∀ q ∈ S0, (q = u ∨ q = u') → q = r0)
    (hS1att : ∀ q ∈ S1, (q = w ∨ q = w') → q = r1)
    (hf₁r0 : G.Adj f₁ r0) (hfnr1 : G.Adj fn r1)
    (hcrossS : ∀ q ∈ S0, ∀ r ∈ S1, G.Adj q r ↔ q = e0 ∧ r = e1)
    (h4 : 4 ≤ S0.length + f.length + S1.length) :
    Even (S0.length + f.length + S1.length) := by
  have hmemK0 : ∀ q ∈ R 0, q ∈ K := fun q hq => hK.symm ▸ Or.inl (Or.inl hq)
  have hmemK1 : ∀ q ∈ R 1, q ∈ K := fun q hq => hK.symm ▸ Or.inl (Or.inr hq)
  have hdisj_f_S1 : ∀ v ∈ f, v ∉ S1 := fun v hv hv1 => hfK v hv (hmemK1 v (hS1sub v hv1))
  have hcross_f_S1 : ∀ v ∈ f, ∀ q ∈ S1, G.Adj v q ↔ v = fn ∧ q = r1 := by
    intro v hv q hq
    have hqR := hS1sub q hq
    refine ⟨fun hadj => ?_, fun ⟨hv1, hq1⟩ => hv1 ▸ hq1 ▸ hfnr1⟩
    rcases hother v hv q (hmemK1 q hqR) hadj with ⟨-, hqu | hqu⟩ | ⟨hvn, hqw⟩
    · exact (hdisj01 u hu (hqu ▸ hqR)).elim
    · exact (hdisj01 u' hu' (hqu ▸ hqR)).elim
    · exact ⟨hvn, hS1att q hq hqw⟩
  have hcross_S0_f : ∀ q ∈ S0, ∀ v ∈ f, G.Adj q v ↔ q = r0 ∧ v = f₁ := by
    intro q hq v hv
    have hqR := hS0sub q hq
    rw [SimpleGraph.adj_comm]
    refine ⟨fun hadj => ?_, fun ⟨hq1, hv1⟩ => hq1 ▸ hv1 ▸ hf₁r0⟩
    rcases hother v hv q (hmemK0 q hqR) hadj with ⟨hv1, hqu⟩ | ⟨-, hqw | hqw⟩
    · exact ⟨hS0att q hq hqu, hv1⟩
    · exact (hdisj01 q hqR (hqw ▸ hw)).elim
    · exact (hdisj01 q hqR (hqw ▸ hw')).elim
  have hpath_fS1 : IsPathFrom G (f ++ S1.reverse) f₁ e1 := by
    refine glue_path hf (isPathFrom_reverse hS1) ?_ ?_
    · intro v hv
      simpa only [List.mem_reverse] using hdisj_f_S1 v hv
    · intro v hv q hq
      rw [List.mem_reverse] at hq
      exact hcross_f_S1 v hv q hq
  have hdisj_S0_fS1 : ∀ q ∈ S0, q ∉ f ++ S1.reverse := by
    intro q hq hc
    rw [List.mem_append, List.mem_reverse] at hc
    rcases hc with hqf | hq1
    · exact hfK q hqf (hmemK0 q (hS0sub q hq))
    · exact hdisj01 q (hS0sub q hq) (hS1sub q hq1)
  have hcross_side : ∀ q ∈ S0, ∀ v ∈ f ++ S1.reverse,
      G.Adj q v ↔ (q = r0 ∧ v = f₁) ∨ (q = e0 ∧ v = e1) := by
    intro q hq v hv
    rw [List.mem_append, List.mem_reverse] at hv
    rcases hv with hvf | hv1
    · rw [hcross_S0_f q hq v hvf]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨-, hv⟩)
      · exact h
      · exact (hfK v hvf (hv ▸ hmemK1 e1 he1R)).elim
    · rw [hcrossS q hq v hv1]
      refine ⟨Or.inr, ?_⟩
      rintro (⟨-, hv⟩ | h)
      · exact (hdisj_f_S1 v (hv ▸ List.mem_of_mem_head? hf.2.1) hv1).elim
      · exact h
  have hhole : IsHoleList G (S0 ++ (f ++ S1.reverse)) := by
    refine glue_hole hS0 hpath_fS1 hdisj_S0_fS1 hcross_side ?_
    simpa only [List.length_append, List.length_reverse, add_assoc] using h4
  simpa only [holeLength, List.length_append, List.length_reverse, add_assoc] using
    hG.even_of_isHoleList hhole

/-- A vertex adjacent to two ends of the `a`-triangle and two ends of the `b`-triangle is major
for the prism. -/
private theorem majorForPrism_of_adj_four_ends {V : Type*} {G : SimpleGraph V}
    {a b : Fin 3 → V} (ha01 : a 0 ≠ a 1) (hb01 : b 0 ≠ b 1) {v : V}
    (hva0 : G.Adj v (a 0)) (hva1 : G.Adj v (a 1))
    (hvb0 : G.Adj v (b 0)) (hvb1 : G.Adj v (b 1)) :
    MajorForPrism G a b v := by
  have sat : ∀ {x0 x1 x2 : V}, x0 ≠ x1 → G.Adj v x0 → G.Adj v x1 →
      2 ≤ (({x0, x1, x2} : Set V) ∩ G.neighborSet v).ncard := by
    intro x0 x1 x2 hne hx0 hx1
    have hsub : ({x0, x1} : Set V) ⊆ ({x0, x1, x2} : Set V) ∩ G.neighborSet v := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      rcases hq with hq | hq
      · exact ⟨Or.inl hq, hq ▸ (SimpleGraph.mem_neighborSet G v x0).mpr hx0⟩
      · exact ⟨Or.inr (Or.inl hq), hq ▸ (SimpleGraph.mem_neighborSet G v x1).mpr hx1⟩
    calc
      2 = ({x0, x1} : Set V).ncard := (Set.ncard_pair hne).symm
      _ ≤ (({x0, x1, x2} : Set V) ∩ G.neighborSet v).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite ({x0, x1, x2} : Set V)).inter_of_left _)
  exact ⟨sat ha01 hva0 hva1, sat hb01 hvb0 hvb1⟩

/-- Splitting the first two rungs of a prism at `k0` and `k1` yields two candidate holes whose
lengths are even whenever they are at least `4`. -/
private theorem prism_split_sides_even {V : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    {f : List V} {f₁ fn u u' w w' : V} (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ v ∈ f, v ∈ Kᶜ)
    (hu : u ∈ R 0) (hu' : u' ∈ R 0) (hw : w ∈ R 1) (hw' : w' ∈ R 1)
    (hother : ∀ v ∈ f, ∀ k ∈ K, G.Adj v k →
      (v = f₁ ∧ (k = u ∨ k = u')) ∨ (v = fn ∧ (k = w ∨ k = w')))
    {k0 k1 : ℕ} (hk0pos : 0 < k0) (hk1pos : 0 < k1)
    (hk0R : k0 < (R 0).length) (hk1R : k1 < (R 1).length)
    (hpair0 : ∀ t : V, (t = (R 0)[k0 - 1]'(by omega) ∨ t = (R 0)[k0]'hk0R) ↔ (t = u ∨ t = u'))
    (hpair1 : ∀ t : V, (t = (R 1)[k1 - 1]'(by omega) ∨ t = (R 1)[k1]'hk1R) ↔ (t = w ∨ t = w'))
    (hf1r0L : G.Adj f₁ ((R 0)[k0 - 1]'(by omega))) (hf1r0R : G.Adj f₁ ((R 0)[k0]'hk0R))
    (hfnr1L : G.Adj fn ((R 1)[k1 - 1]'(by omega))) (hfnr1R : G.Adj fn ((R 1)[k1]'hk1R)) :
    (4 ≤ k0 + f.length + k1 → Even (k0 + f.length + k1)) ∧
      (4 ≤ ((R 0).length - k0) + f.length + ((R 1).length - k1) →
        Even (((R 0).length - k0) + f.length + ((R 1).length - k1))) := by
  have ⟨_, _, _, hR, hcross⟩ := formPrism_family.mp hprism
  have ⟨⟨_, hR0nd, _⟩, hR0head?, hR0last?⟩ := hR 0
  have ⟨⟨_, hR1nd, _⟩, hR1head?, hR1last?⟩ := hR 1
  let L0 := trackSlice (R 0) 0 (k0 - 1)
  let U0 := trackSlice (R 0) k0 ((R 0).length - 1)
  let L1 := trackSlice (R 1) 0 (k1 - 1)
  let U1 := trackSlice (R 1) k1 ((R 1).length - 1)
  have hL0len : L0.length = k0 := by rw [length_trackSlice (R 0) (by omega) (by omega)]; omega
  have hU0len : U0.length = (R 0).length - k0 := by
    rw [length_trackSlice (R 0) (by omega) (by omega)]; omega
  have hL1len : L1.length = k1 := by rw [length_trackSlice (R 1) (by omega) (by omega)]; omega
  have hU1len : U1.length = (R 1).length - k1 := by
    rw [length_trackSlice (R 1) (by omega) (by omega)]; omega
  have hR0head : (R 0)[0]'(by omega) = a 0 := getElem_zero_of_head? hR0head? (by omega)
  have hR0last : (R 0)[(R 0).length - 1]'(by omega) = b 0 :=
    getElem_last_of_getLast? hR0last? (by omega)
  have hR1head : (R 1)[0]'(by omega) = a 1 := getElem_zero_of_head? hR1head? (by omega)
  have hR1last : (R 1)[(R 1).length - 1]'(by omega) = b 1 :=
    getElem_last_of_getLast? hR1last? (by omega)
  have hL0 : IsPathFrom G L0 (a 0) ((R 0)[k0 - 1]'(by omega)) :=
    hR0head ▸ isPathFrom_slice_le (hR 0).1 (by omega) (by omega)
  have hU0 : IsPathFrom G U0 ((R 0)[k0]'hk0R) (b 0) :=
    hR0last ▸ isPathFrom_slice_le (hR 0).1 (by omega) (by omega)
  have hL1 : IsPathFrom G L1 (a 1) ((R 1)[k1 - 1]'(by omega)) :=
    hR1head ▸ isPathFrom_slice_le (hR 1).1 (by omega) (by omega)
  have hU1 : IsPathFrom G U1 ((R 1)[k1]'hk1R) (b 1) :=
    hR1last ▸ isPathFrom_slice_le (hR 1).1 (by omega) (by omega)
  have hdisj01 : ∀ q ∈ R 0, q ∉ R 1 := formPrism_disjoint hprism (by decide)
  have hL0_no_r : (R 0)[k0]'hk0R ∉ L0 :=
    getElem_not_mem_trackSlice hR0nd (by omega) (by omega) hk0R (by omega)
  have hL1_no_r : (R 1)[k1]'hk1R ∉ L1 :=
    getElem_not_mem_trackSlice hR1nd (by omega) (by omega) hk1R (by omega)
  have hU0_no_l : (R 0)[k0 - 1]'(by omega) ∉ U0 :=
    getElem_not_mem_trackSlice hR0nd (by omega) (by omega) (by omega) (by omega)
  have hU1_no_l : (R 1)[k1 - 1]'(by omega) ∉ U1 :=
    getElem_not_mem_trackSlice hR1nd (by omega) (by omega) (by omega) (by omega)
  have hL0_no_b : b 0 ∉ L0 := hR0last ▸
    getElem_not_mem_trackSlice hR0nd (by omega) (by omega) (by omega) (by omega)
  have hU0_no_a : a 0 ∉ U0 := hR0head ▸
    getElem_not_mem_trackSlice hR0nd (by omega) (by omega) (by omega) (by omega)
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · have he := prism_side_hole_even hG hK hdisj01 hf hfK hu hu' hw hw' hother hL0 hL1
      (fun _ => mem_of_mem_trackSlice) (fun _ => mem_of_mem_trackSlice)
      (List.mem_of_mem_head? hR1head?)
      (fun q hq hqu => ((hpair0 q).mpr hqu).resolve_right (fun hr => hL0_no_r (hr ▸ hq)))
      (fun q hq hqw => ((hpair1 q).mpr hqw).resolve_right (fun hr => hL1_no_r (hr ▸ hq)))
      hf1r0L hfnr1L
      (fun q hq r hr => by
        rw [hcross 0 1 (by decide) q (mem_of_mem_trackSlice hq) r (mem_of_mem_trackSlice hr)]
        exact ⟨fun h => h.resolve_right (fun hb => hL0_no_b (hb.1 ▸ hq)), Or.inl⟩)
      (by simpa only [hL0len, hL1len] using h4)
    simpa only [hL0len, hL1len] using he
  · have he := prism_side_hole_even hG hK hdisj01 hf hfK hu hu' hw hw' hother
      (isPathFrom_reverse hU0) (isPathFrom_reverse hU1)
      (fun _ hq => mem_of_mem_trackSlice (List.mem_reverse.mp hq))
      (fun _ hq => mem_of_mem_trackSlice (List.mem_reverse.mp hq))
      (List.mem_of_mem_getLast? hR1last?)
      (fun q hq hqu => ((hpair0 q).mpr hqu).resolve_left
        (fun hl => hU0_no_l (hl ▸ List.mem_reverse.mp hq)))
      (fun q hq hqw => ((hpair1 q).mpr hqw).resolve_left
        (fun hl => hU1_no_l (hl ▸ List.mem_reverse.mp hq)))
      hf1r0R hfnr1R
      (fun q hq r hr => by
        rw [hcross 0 1 (by decide) q (mem_of_mem_trackSlice (List.mem_reverse.mp hq)) r
          (mem_of_mem_trackSlice (List.mem_reverse.mp hr))]
        exact ⟨fun h => h.resolve_left (fun ha =>
          hU0_no_a (ha.1 ▸ List.mem_reverse.mp hq)), Or.inr⟩)
      (by simpa only [List.length_reverse, hU0len, hU1len] using h4)
    simpa only [List.length_reverse, hU0len, hU1len] using he

/-- Let `Θ` be the theta graph of a prism in a Berge graph, with `z` and `z'` on the rung edges `u
u'` and `w w'`. Let `H` be `Θ` with an extra track from `z` to `z'` whose length matches a path `f`
as in `exists_thetaBranchExtension`. If the three paths of the prism have the same parity, then `H`
is bipartite. -/
theorem isBipartite_thetaBranchExtension_of_prism {V : Type*}
    (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (h72 : (Even (pathLength (R 0)) ↔ Even (pathLength (R 1))) ∧
      (Even (pathLength (R 0)) ↔ Even (pathLength (R 2))))
    (m : ℕ) (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (φ : Θ.lineGraph ≃g G.induce K)
    (hΘ : IsPrismTheta G R K Θ x y Q φ)
    (z z' : Fin m) (hz : z ∈ trackInterior (Q 0)) (hz' : z' ∈ trackInterior (Q 1))
    (f : List V) (f₁ fn u u' w w' : V)
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ v ∈ f, v ∈ Kᶜ)
    (hfNonmajor : ∀ v ∈ f, ¬ MajorForPrism G a b v)
    (hu : u ∈ R 0) (hu' : u' ∈ R 0)
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hw : w ∈ R 1) (hw' : w' ∈ R 1)
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ v ∈ f, ∀ k ∈ K, G.Adj v k →
      (v = f₁ ∧ (k = u ∨ k = u')) ∨ (v = fn ∧ (k = w ∨ k = w')))
    (hzinc : ∀ e : Θ.edgeSet,
      z ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = u ∨ (↑(φ e) : V) = u'))
    (hz'inc : ∀ e : Θ.edgeSet,
      z' ∈ (e : Sym2 (Fin m)) ↔ ((↑(φ e) : V) = w ∨ (↑(φ e) : V) = w'))
    (m' : ℕ) (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p)
    (hplen : p.length = f.length + 1) :
    H.IsBipartite := by
  classical
  have ⟨hA, hB, _, hR, _⟩ := formPrism_family.mp hprism
  have ⟨hΘdatum, hQlenR, _⟩ := hΘ
  obtain ⟨j0, hj0, hzpos0⟩ := (mem_trackInterior_iff (Q 0) z).mp hz
  obtain ⟨j1, hj1, hzpos1⟩ := (mem_trackInterior_iff (Q 1) z').mp hz'
  let k0 := j0 + 1
  let k1 := j1 + 1
  have hk0 : k0 < (Q 0).length := by dsimp only [k0]; omega
  have hk0next : k0 + 1 < (Q 0).length := by dsimp only [k0]; omega
  have hk1 : k1 < (Q 1).length := by dsimp only [k1]; omega
  have hk1next : k1 + 1 < (Q 1).length := by dsimp only [k1]; omega
  have hR0len : (Q 0).length = (R 0).length + 1 := hQlenR 0
  have hR1len : (Q 1).length = (R 1).length + 1 := hQlenR 1
  have hk0R : k0 < (R 0).length := by omega
  have hk1R : k1 < (R 1).length := by omega
  have hfpos : 0 < f.length := path_length_pos hf.1
  obtain ⟨hpair0, hf1r0L, hf1r0R⟩ := prism_track_split_attachments hΘ (hR 0).1
    (by dsimp only [k0]; omega) hk0next hk0R hzpos0 hf₁u hf₁u' hzinc
  obtain ⟨hpair1, hfnr1L, hfnr1R⟩ := prism_track_split_attachments hΘ (hR 1).1
    (by dsimp only [k1]; omega) hk1next hk1R hzpos1 hfnw hfnw' hz'inc
  obtain ⟨hleftEven, hrightEven⟩ := prism_split_sides_even hG hprism hK hf hfK hu hu' hw hw'
    hother (by dsimp only [k0]; omega) (by dsimp only [k1]; omega) hk0R hk1R hpair0 hpair1
    hf1r0L hf1r0R hfnr1L hfnr1R
  have hRlenPar01 : (R 0).length % 2 = (R 1).length % 2 := by
    have h := mod_two_eq_of_even_iff h72.1
    have h0 := formPrism_two_le_length hprism 0
    have h1 := formPrism_two_le_length hprism 1
    simp only [pathLength] at h; omega
  have hRlenPar02 : (R 0).length % 2 = (R 2).length % 2 := by
    have h := mod_two_eq_of_even_iff h72.2
    have h0 := formPrism_two_le_length hprism 0
    have h2 := formPrism_two_le_length hprism 2
    simp only [pathLength] at h; omega
  have hleft4 : 4 ≤ k0 + f.length + k1 := by
    by_contra hnot
    by_cases hr4 : 4 ≤ ((R 0).length - k0) + f.length + ((R 1).length - k1)
    · have hre := Nat.even_iff.mp (hrightEven hr4)
      dsimp only [k0, k1] at hnot hre ⊢
      omega
    · have hk0one : k0 = 1 := by dsimp only [k0, k1] at hnot ⊢; omega
      have hk1one : k1 = 1 := by dsimp only [k0, k1] at hnot ⊢; omega
      have hfone : f.length = 1 := by dsimp only [k0, k1] at hnot ⊢; omega
      have hR0eq : (R 0).length = 2 := by omega
      have hR1eq : (R 1).length = 2 := by omega
      obtain ⟨c, hfc⟩ := List.length_eq_one_iff.mp hfone
      have hf1fn : f₁ = fn :=
        (Option.some_injective _ (by simpa only [hfc, List.head?_cons] using hf.2.1)).symm.trans
          (Option.some_injective _ (by simpa only [hfc, List.getLast?_singleton] using hf.2.2))
      have hr0La : (R 0)[k0 - 1]'(by omega) = a 0 := by
        simpa only [hk0one, Nat.sub_self] using getElem_zero_of_head? (hR 0).2.1 (by omega)
      have hr0Rb : (R 0)[k0]'hk0R = b 0 := by
        simpa only [hk0one, hR0eq, Nat.reduceSub] using
          getElem_last_of_getLast? (hR 0).2.2 (by omega)
      have hr1La : (R 1)[k1 - 1]'(by omega) = a 1 := by
        simpa only [hk1one, Nat.sub_self] using getElem_zero_of_head? (hR 1).2.1 (by omega)
      have hr1Rb : (R 1)[k1]'hk1R = b 1 := by
        simpa only [hk1one, hR1eq, Nat.reduceSub] using
          getElem_last_of_getLast? (hR 1).2.2 (by omega)
      exact hfNonmajor f₁ (List.mem_of_mem_head? hf.2.1)
        (majorForPrism_of_adj_four_ends (hA 0 1 (by decide)).ne (hB 0 1 (by decide)).ne
          (hr0La ▸ hf1r0L) (hf1fn ▸ hr1La ▸ hfnr1L) (hr0Rb ▸ hf1r0R) (hf1fn ▸ hr1Rb ▸ hfnr1R))
  have hleftE : (k0 + f.length + k1) % 2 = 0 := Nat.even_iff.mp (hleftEven hleft4)
  have hQpar : ∀ i : Fin 3, trackLength (Q i) % 2 = trackLength (Q 0) % 2 := by
    intro i
    have htr : ∀ j : Fin 3, trackLength (Q j) = (R j).length := fun j => by
      have := hQlenR j; simp only [trackLength]; omega
    rw [htr i, htr 0]
    match i with
    | 0 => rfl
    | 1 => exact hRlenPar01.symm
    | 2 => exact hRlenPar02.symm
  have hpPar : (k0 + trackLength p) % 2 = k1 % 2 := by
    simp only [trackLength]
    omega
  exact thetaExtension_isBipartite_of_parity Θ x y Q hΘdatum z z' k0 k1 hk0 hk1 hzpos0 hzpos1
    H ρ p hext hQpar hpPar

/-- Let `z` and `z'` sit at positions `k0` and `k1` of the first two tracks of a theta graph whose
three tracks have lengths of the same parity. If `k0` plus the length of the new track has the
parity of `k1`, then the branch extension is bipartite. -/
theorem isBipartite_thetaBranchExtension_of_parity {m m' : ℕ}
    (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (hΘ : IsThetaDatum Θ x y Q)
    (z z' : Fin m) (k0 k1 : ℕ)
    (hk0 : k0 < (Q 0).length) (hk1 : k1 < (Q 1).length)
    (hzpos : (Q 0)[k0]'hk0 = z) (hz'pos : (Q 1)[k1]'hk1 = z')
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p)
    (hQpar : ∀ i : Fin 3, trackLength (Q i) % 2 = trackLength (Q 0) % 2)
    (hpPar : (k0 + trackLength p) % 2 = k1 % 2) :
    H.IsBipartite :=
  thetaExtension_isBipartite_of_parity Θ x y Q hΘ z z' k0 k1 hk0 hk1 hzpos hz'pos
    H ρ p hext hQpar hpPar

end PaperLib.PerfectGraph
