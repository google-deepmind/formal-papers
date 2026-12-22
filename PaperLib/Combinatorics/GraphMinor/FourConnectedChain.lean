module

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.GraphMinor.CubicLineExclusion
import PaperLib.Combinatorics.GraphMinor.FourSplitEscape
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Contraction Chains for 4-Connected Graphs and Cubic Line-Graph Exclusion

This module formalizes structural edge-contraction chain theorems for finite 4-vertex-connected
simple graphs and the excluded-minor characterization of non-planar line graphs of cyclically
4-connected cubic graphs:

1. **Degree regularity and small cycle-power models**:
   `SimpleGraph.forall_ncard_neighborSet_eq_iff_isRegularOfDegree`,
   `SimpleGraph.cyclePowerFiveIso` ($C_5^2 \cong K_5$),
   `SimpleGraph.lineGraphCompleteGraphFin4Iso` ($L(K_4) \cong C_6^2$),
   `SimpleGraph.isVertexConnected_four_cyclePowerGraph_six_two`, and
   `SimpleGraph.isTopologicallyPlanar_cyclePowerGraph_six_two`.
2. **Atomic published pillars and contraction-chain corollaries**:
   Qin and Ding's planar and non-planar 4-connected contraction chain theorems
   (`SimpleGraph.qin_ding_planar_fourConnectedChain`,
   `SimpleGraph.qin_ding_nonplanar_fourConnectedChain`), the combined dichotomy
   `SimpleGraph.qin_ding_fourConnectedChain`, Martinov's 4-connected contraction chain theorem
   (`SimpleGraph.martinov_exists_fourConnectedChain`), and the characterization of $K_{3,3}$ as the
   unique cyclically 4-connected cubic graph with non-planar $K_{3,3}+v$-minor-free line graph
   (`SimpleGraph.jia_kou_qin_yang_cubic_lineGraph_not_isMinor_k33PlusV`).
3. **Base cases and hypothesis-sharpness witnesses under standard Lean axioms**:
   unconditional 4-connected contraction chain witness on $K_6$
   (`SimpleGraph.isFourConnectedChain_completeGraph_fin6_fin5`), sharpness of excluding line graphs
   of cyclically 4-connected cubic graphs on $L(K_{3,3})$
   (`SimpleGraph.not_isFourConnectedChain_lineGraph_completeBipartiteGraph_fin3`), and sharpness of
   non-planarity of $L(R)$ on $R = K_4$
   (`SimpleGraph.isCyclicallyFourConnected_and_planar_lineGraph_completeGraph_fin4`).

## Main declarations

* `SimpleGraph.forall_ncard_neighborSet_eq_iff_isRegularOfDegree`,
  `SimpleGraph.cyclePowerFiveIso`, `SimpleGraph.lineGraphCompleteGraphFin4Iso`,
  `SimpleGraph.isVertexConnected_four_cyclePowerGraph_six_two`,
  `SimpleGraph.isTopologicallyPlanar_cyclePowerGraph_six_two`.
* `SimpleGraph.qin_ding_planar_fourConnectedChain`,
  `SimpleGraph.qin_ding_nonplanar_fourConnectedChain`,
  `SimpleGraph.qin_ding_fourConnectedChain`,
  `SimpleGraph.martinov_exists_fourConnectedChain`,
  `SimpleGraph.jia_kou_qin_yang_cubic_lineGraph_not_isMinor_k33PlusV`.
* `SimpleGraph.isFourConnectedChain_completeGraph_fin6_fin5`,
  `SimpleGraph.not_isFourConnectedChain_lineGraph_completeBipartiteGraph_fin3`,
  `SimpleGraph.isCyclicallyFourConnected_and_planar_lineGraph_completeGraph_fin4`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Regularity Equivalence and Octahedral Models ($C_5^2 \cong K_5$, $L(K_4) \cong C_6^2$) -/

section Models

/-- On a `Fintype` simple graph with decidable adjacency, having constant `Set.ncard` of neighbor
sets is equivalent to `SimpleGraph.IsRegularOfDegree`. -/
theorem forall_ncard_neighborSet_eq_iff_isRegularOfDegree
    {W : Type*} [Fintype W] {R : SimpleGraph W} [DecidableRel R.Adj] {d : ℕ} :
    (∀ w : W, (R.neighborSet w).ncard = d) ↔ R.IsRegularOfDegree d := by
  refine forall_congr' fun w ↦ ?_
  rw [← R.coe_neighborFinset w, Set.ncard_coe_finset, R.card_neighborFinset_eq_degree]

/-- Graph isomorphism between the square of the 5-cycle `cyclePowerGraph 5 2` and the complete
graph `completeGraph (Fin 5)`. -/
def cyclePowerFiveIso : cyclePowerGraph 5 2 ≃g completeGraph (Fin 5) where
  toEquiv := Equiv.refl (Fin 5)
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> decide

@[simp] theorem cyclePowerFiveIso_apply (x : Fin 5) : cyclePowerFiveIso x = x := by rfl

@[simp] theorem cyclePowerFiveIso_symm_apply (x : Fin 5) : cyclePowerFiveIso.symm x = x := by rfl

private def k4EdgeOfFin6 : Fin 6 → (completeGraph (Fin 4)).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(0, 2), by decide⟩
  | 2 => ⟨s(0, 3), by decide⟩
  | 3 => ⟨s(2, 3), by decide⟩
  | 4 => ⟨s(1, 3), by decide⟩
  | 5 => ⟨s(1, 2), by decide⟩

private def fin6OfSym2Fin4 (e : Sym2 (Fin 4)) : Fin 6 :=
  if e = s(0, 1) then 0
  else if e = s(0, 2) then 1
  else if e = s(0, 3) then 2
  else if e = s(2, 3) then 3
  else if e = s(1, 3) then 4
  else 5

private def cyclePowerSixIsoLineGraphK4 :
    cyclePowerGraph 6 2 ≃g (completeGraph (Fin 4)).lineGraph where
  toFun := k4EdgeOfFin6
  invFun e := fin6OfSym2Fin4 e.val
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    rintro ⟨e, he⟩
    change k4EdgeOfFin6 (fin6OfSym2Fin4 e) = ⟨e, he⟩
    apply Subtype.ext
    change (k4EdgeOfFin6 (fin6OfSym2Fin4 e)).val = e
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (completeGraph (Fin 4)).mem_edgeSet.mp he
      fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
  map_rel_iff' {i j} := by
    rw [lineGraph_adj_iff_exists]
    fin_cases i <;> fin_cases j <;> decide

/-- Graph isomorphism between the line graph `(completeGraph (Fin 4)).lineGraph` of $K_4$ and the
octahedral cycle-square `cyclePowerGraph 6 2`. -/
def lineGraphCompleteGraphFin4Iso :
    (completeGraph (Fin 4)).lineGraph ≃g cyclePowerGraph 6 2 :=
  cyclePowerSixIsoLineGraphK4.symm

/-- The octahedral graph `cyclePowerGraph 6 2` ($C_6^2$) is 4-vertex-connected. -/
theorem isVertexConnected_four_cyclePowerGraph_six_two :
    (cyclePowerGraph 6 2).IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  · by_cases heq : u₁ = u₂
    · subst heq; exact Reachable.refl _
    · by_cases hadj : (cyclePowerGraph 6 2).Adj u₁ u₂
      · exact Adj.reachable hadj
      · let T : Set (Fin 6) := {z : Fin 6 | z ≠ u₁ ∧ z ≠ u₂}
        have hcard : 4 ≤ T.encard := by
          rw [← (Set.toFinite T).cast_ncard_eq, ← Set.coe_toFinset T, Set.ncard_coe_finset]
          norm_cast
          dsimp only [T]
          fin_cases u₁ <;> fin_cases u₂ <;>
            first | exact (heq rfl).elim | exact (hadj (by decide)).elim | decide
        obtain ⟨z, ⟨hz₁, hz₂⟩, hzs⟩ := Set.not_subset.mp fun hsub ↦
          not_lt_of_ge hcard (lt_of_le_of_lt (Set.encard_le_encard hsub) hs)
        have hadj₁ : (cyclePowerGraph 6 2).Adj u₁ z := by
          fin_cases u₁ <;> fin_cases u₂ <;>
            first | exact (heq rfl).elim | exact (hadj (by decide)).elim |
              (fin_cases z <;> first | exact (hz₁ rfl).elim | exact (hz₂ rfl).elim | decide)
        have hadj₂ : (cyclePowerGraph 6 2).Adj z u₂ := by
          fin_cases u₁ <;> fin_cases u₂ <;>
            first | exact (heq rfl).elim | exact (hadj (by decide)).elim |
              (fin_cases z <;> first | exact (hz₁ rfl).elim | exact (hz₂ rfl).elim | decide)
        exact (Adj.reachable (G := (cyclePowerGraph 6 2).induce sᶜ)
          (u := ⟨u₁, hu₁⟩) (v := ⟨z, hzs⟩) hadj₁).trans
          (Adj.reachable (G := (cyclePowerGraph 6 2).induce sᶜ)
            (u := ⟨z, hzs⟩) (v := ⟨u₂, hu₂⟩) hadj₂)

private lemma not_adj_cyclePowerGraph_six_of_mod_three_eq {x y : Fin 6}
    (hne : x ≠ y) (hmod : x.val % 3 = y.val % 3) : ¬ (cyclePowerGraph 6 2).Adj x y := by
  revert hne hmod
  fin_cases x <;> fin_cases y <;> decide

private lemma sum_ncard_branch_le {W V : Type*} [Fintype W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B) :
    ∑ w : W, (B w).ncard ≤ Nat.card V := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hcard : ∀ w : W, (B w).ncard = (B w).toFinset.card := fun w ↦ by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  simp_rw [hcard, ← Finset.card_biUnion (fun _ _ _ _ huv ↦
    Set.disjoint_toFinset.mpr (hB.disjoint huv))]
  exact Finset.card_le_univ _

private def antipodeSix (x : Fin 6) : Fin 6 :=
  ⟨(x.val + 3) % 6, Nat.mod_lt _ (by decide)⟩

private lemma antipodeSix_ne (x : Fin 6) : antipodeSix x ≠ x := by
  fin_cases x <;> decide

private lemma antipodeSix_invol (x : Fin 6) : antipodeSix (antipodeSix x) = x := by
  fin_cases x <;> decide

private lemma not_adj_antipodeSix (x : Fin 6) :
    ¬ (cyclePowerGraph 6 2).Adj x (antipodeSix x) := by
  fin_cases x <;> decide

/-- The octahedral graph `cyclePowerGraph 6 2` ($C_6^2$) is topologically planar. -/
theorem isTopologicallyPlanar_cyclePowerGraph_six_two :
    (cyclePowerGraph 6 2).IsTopologicallyPlanar := by
  classical
  rw [isTopologicallyPlanar_iff_isWagnerPlanar, isWagnerPlanar_iff]
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h5
    have hsum : ∑ i : Fin 5, (B i).ncard ≤ 6 := by
      simpa using sum_ncard_branch_le hB
    have hpos : ∀ i : Fin 5, 1 ≤ (B i).ncard :=
      fun i ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty i)
    let S : Finset (Fin 5) := Finset.univ.filter fun i ↦ (B i).ncard = 1
    have hScard : 4 ≤ S.card := by
      by_contra! hlt
      have hge2 : ∀ i ∈ Sᶜ, 2 ≤ (B i).ncard := fun i hi ↦ by
        have hne1 : (B i).ncard ≠ 1 := by simpa [S] using hi
        have h1 := hpos i
        omega
      have htot := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at htot
      have hsplit := (Finset.sum_add_sum_compl S (fun i ↦ (B i).ncard)).symm
      have hs1 : ∑ i ∈ S, (B i).ncard = S.card := by
        trans ∑ _i ∈ S, 1
        · exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        · simp
      have hs2 : 2 * Sᶜ.card ≤ ∑ i ∈ Sᶜ, (B i).ncard := by
        simpa [mul_comm] using Finset.sum_le_sum hge2
      omega
    let pick : S → Fin 6 := fun i ↦ (hB.nonempty i.val).some
    have hmem_pick : ∀ i : S, pick i ∈ B i.val := fun i ↦ (hB.nonempty i.val).some_mem
    have heq_singleton : ∀ i : S, B i.val = {pick i} := fun i ↦
      (Set.ncard_eq_one.mp (Finset.mem_filter.mp i.property).2).elim fun z hz ↦ by
        have hzp : pick i = z := by simpa [hz] using hmem_pick i
        rw [hz, hzp]
    have hcard_dom : Fintype.card (Fin 3) < Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨i, j, hij, hmod⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : S ↦ (⟨(pick k).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) hcard_dom
    have hij_val : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj (G := cyclePowerGraph 6 2) hij_val
    rw [heq_singleton i, Set.mem_singleton_iff] at hu
    rw [heq_singleton j, Set.mem_singleton_iff] at hv
    subst hu hv
    have hp_ne : pick i ≠ pick j := fun h ↦
      Set.disjoint_left.mp (hB.disjoint hij_val) (hmem_pick i) (h ▸ hmem_pick j)
    exact not_adj_cyclePowerGraph_six_of_mod_three_eq hp_ne (congrArg Fin.val hmod) hadj
  · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h33
    have hsum : ∑ w : Fin 3 ⊕ Fin 3, (B w).ncard ≤ 6 := by
      simpa using sum_ncard_branch_le hB
    have hpos : ∀ w : Fin 3 ⊕ Fin 3, 1 ≤ (B w).ncard :=
      fun w ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty w)
    have hone : ∀ w : Fin 3 ⊕ Fin 3, (B w).ncard = 1 := fun w ↦ by
      by_contra hne
      have h2 : 2 ≤ (B w).ncard := by have := hpos w; omega
      have h6 : 6 < ∑ u : Fin 3 ⊕ Fin 3, (B u).ncard := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
        have hrest : 5 ≤ ∑ u ∈ Finset.univ.erase w, (B u).ncard := by
          calc 5 = ∑ _u ∈ Finset.univ.erase w, 1 := by simp
            _ ≤ ∑ u ∈ Finset.univ.erase w, (B u).ncard := Finset.sum_le_sum fun u _ ↦ hpos u
        omega
      omega
    let f : Fin 3 ⊕ Fin 3 → Fin 6 := fun w ↦ (hB.nonempty w).some
    have hf_mem : ∀ w, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
    have hB_eq : ∀ w, B w = {f w} := fun w ↦
      (Set.ncard_eq_one.mp (hone w)).elim fun z hz ↦ by
        have hzf : f w = z := by simpa [hz] using hf_mem w
        rw [hz, hzf]
    have hf_inj : Function.Injective f := fun w₁ w₂ hfw ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem w₁) (hfw ▸ hf_mem w₂)
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by decide⟩).2
    have hf_adj : ∀ (i j : Fin 3), (cyclePowerGraph 6 2).Adj (f (.inl i)) (f (.inr j)) := by
      intro i j
      obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj
        (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) by simp)
      rw [hB_eq (.inl i), Set.mem_singleton_iff] at hu
      rw [hB_eq (.inr j), Set.mem_singleton_iff] at hv
      rwa [← hu, ← hv]
    have hex_left : ∀ i : Fin 3, ∃ k : Fin 3, f (.inl k) = antipodeSix (f (.inl i)) := by
      intro i
      obtain ⟨k | j, hk⟩ := hf_surj (antipodeSix (f (.inl i)))
      · exact ⟨k, hk⟩
      · exact (not_adj_antipodeSix (f (.inl i)) (hk ▸ hf_adj i j)).elim
    let g : Fin 3 → Fin 3 := fun i ↦ (hex_left i).choose
    have hg_spec : ∀ i : Fin 3, f (.inl (g i)) = antipodeSix (f (.inl i)) :=
      fun i ↦ (hex_left i).choose_spec
    have hg_ne : ∀ i : Fin 3, g i ≠ i := fun i h ↦
      antipodeSix_ne (f (.inl i)) (by rw [← hg_spec i, h])
    have hg_inv : ∀ i : Fin 3, g (g i) = i := fun i ↦
      Sum.inl_injective <| hf_inj <| by
        rw [hg_spec (g i), hg_spec i, antipodeSix_invol]
    have h0 := hg_ne 0; have h1 := hg_ne 1; have h2 := hg_ne 2
    have hi0 := hg_inv 0; have hi1 := hg_inv 1; have hi2 := hg_inv 2
    obtain ⟨a0, ha0⟩ : ∃ a0, g 0 = a0 := ⟨g 0, rfl⟩
    obtain ⟨a1, ha1⟩ : ∃ a1, g 1 = a1 := ⟨g 1, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ a2, g 2 = a2 := ⟨g 2, rfl⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all

end Models

/-! ### 2. Chain Theorems and Cubic Line-Graph Exclusion -/

section ChainPillars

/-- **Planar 4-Connected Contraction Chain Theorem** (Qin and Ding 2019): every finite
4-vertex-connected topologically planar simple graph `G` not isomorphic to any `cyclePowerGraph n 2`
(`5 ≤ n`) nor to the line graph of any finite cyclically 4-connected 3-regular simple graph admits
a 4-connected contraction chain to `cyclePowerGraph 6 2`. -/
theorem qin_ding_planar_fourConnectedChain
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hplan : G.IsTopologicallyPlanar)
    (hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2))
    (hnotL : ∀ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
        IsEmpty (G ≃g R.lineGraph)) :
    G.IsFourConnectedChain (cyclePowerGraph 6 2) := by
  have hind : ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
      F.IsVertexConnected 4 →
      F.IsTopologicallyPlanar →
      (∀ n : ℕ, 5 ≤ n → IsEmpty (F ≃g cyclePowerGraph n 2)) →
      (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
          IsEmpty (F ≃g R.lineGraph)) →
      F.IsFourConnectedChain (cyclePowerGraph 6 2) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hF4 hFplan hFnotC hFnotL
      obtain ⟨x, y, hxy, hH4, hHplan, hterm⟩ :=
        PaperLib.Combinatorics.GraphMinor.exists_planar_fourConnectedChain_step
          hF4 hFplan hFnotC hFnotL
      have hsplit : (F.contractEdge s(x, y)).IsFourSplit F :=
        hxy.isFourSplit_contractEdge (hF4.le_ncard_neighborSet x) (hF4.le_ncard_neighborSet y)
      have hstep : F.IsFourConnectedChain (F.contractEdge s(x, y)) :=
        (IsRepeatedFourSplit.of_isFourSplit hsplit).isFourConnectedChain hH4
      rcases hterm with ⟨⟨e6⟩⟩ | ⟨hnotC', hnotL'⟩
      · exact (Iso.isFourConnectedChain_congr (Iso.refl : F ≃g F) e6).mp hstep
      · obtain ⟨k', ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Quotient (edgeSetoid s(x, y)))
        let F' : SimpleGraph (Fin k') := (F.contractEdge s(x, y)).comap eQ.symm
        let isoQ : F.contractEdge s(x, y) ≃g F' :=
          { toEquiv := eQ, map_rel_iff' := by simp [F'] }
        have hk' : k' < k := by
          have h1 := hxy.natCard_quotient_edgeSetoid_add_one
          have h2 : Nat.card (Quotient (edgeSetoid s(x, y))) = k' := by
            simpa using Nat.card_congr eQ
          rw [Nat.card_fin] at h1
          omega
        have hstep' : F.IsFourConnectedChain F' :=
          (Iso.isFourConnectedChain_congr (Iso.refl : F ≃g F) isoQ).mp hstep
        exact hstep'.trans (ih k' hk' F'
          (isoQ.isVertexConnected_iff.mpr hH4)
          (isoQ.isTopologicallyPlanar_iff.mp hHplan)
          (fun n hn ↦ ⟨fun e ↦ (hnotC' n hn).false (isoQ.trans e)⟩)
          (fun m R hreg hcyc ↦ ⟨fun e ↦ (hnotL' m R hreg hcyc).false (isoQ.trans e)⟩))
  obtain ⟨k, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let F₀ : SimpleGraph (Fin k) := G.comap eV.symm
  let isoV : G ≃g F₀ := { toEquiv := eV, map_rel_iff' := by simp [F₀] }
  exact (Iso.isFourConnectedChain_congr isoV (Iso.refl : cyclePowerGraph 6 2 ≃g _)).mpr
    (hind k F₀
      (isoV.isVertexConnected_iff.mpr h4)
      (isoV.isTopologicallyPlanar_iff.mp hplan)
      (fun n hn ↦ ⟨fun e ↦ (hnotC n hn).false (isoV.trans e)⟩)
      (fun m R hreg hcyc ↦ ⟨fun e ↦ (hnotL m R hreg hcyc).false (isoV.trans e)⟩))

/-- **Non-Planar 4-Connected Contraction Chain Theorem** (Qin and Ding 2019): every finite
4-vertex-connected non-planar simple graph `G` not isomorphic to any `cyclePowerGraph n 2`
(`5 ≤ n`) nor to the line graph of any finite cyclically 4-connected 3-regular simple graph admits
a 4-connected contraction chain to `completeGraph (Fin 5)`. -/
theorem qin_ding_nonplanar_fourConnectedChain
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnonplan : ¬ G.IsTopologicallyPlanar)
    (hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2))
    (hnotL : ∀ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
        IsEmpty (G ≃g R.lineGraph)) :
    G.IsFourConnectedChain (completeGraph (Fin 5)) := by
  have hind : ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
      F.IsVertexConnected 4 →
      ¬ F.IsTopologicallyPlanar →
      (∀ n : ℕ, 5 ≤ n → IsEmpty (F ≃g cyclePowerGraph n 2)) →
      (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
          IsEmpty (F ≃g R.lineGraph)) →
      F.IsFourConnectedChain (completeGraph (Fin 5)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hF4 hFnp hFnotC hFnotL
      obtain ⟨x, y, hxy, hH4, hHnp, hterm⟩ :=
        PaperLib.Combinatorics.GraphMinor.exists_nonplanar_fourConnectedChain_step
          hF4 hFnp hFnotC hFnotL
      have hsplit : (F.contractEdge s(x, y)).IsFourSplit F :=
        hxy.isFourSplit_contractEdge (hF4.le_ncard_neighborSet x) (hF4.le_ncard_neighborSet y)
      have hstep : F.IsFourConnectedChain (F.contractEdge s(x, y)) :=
        (IsRepeatedFourSplit.of_isFourSplit hsplit).isFourConnectedChain hH4
      rcases hterm with ⟨⟨e5⟩⟩ | ⟨hnotC', hnotL'⟩
      · exact (Iso.isFourConnectedChain_congr (Iso.refl : F ≃g F) e5).mp hstep
      · obtain ⟨k', ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Quotient (edgeSetoid s(x, y)))
        let F' : SimpleGraph (Fin k') := (F.contractEdge s(x, y)).comap eQ.symm
        let isoQ : F.contractEdge s(x, y) ≃g F' :=
          { toEquiv := eQ, map_rel_iff' := by simp [F'] }
        have hk' : k' < k := by
          have h1 := hxy.natCard_quotient_edgeSetoid_add_one
          have h2 : Nat.card (Quotient (edgeSetoid s(x, y))) = k' := by
            simpa using Nat.card_congr eQ
          rw [Nat.card_fin] at h1
          omega
        have hstep' : F.IsFourConnectedChain F' :=
          (Iso.isFourConnectedChain_congr (Iso.refl : F ≃g F) isoQ).mp hstep
        exact hstep'.trans (ih k' hk' F'
          (isoQ.isVertexConnected_iff.mpr hH4)
          (fun hp ↦ hHnp (isoQ.isTopologicallyPlanar_iff.mpr hp))
          (fun n hn ↦ ⟨fun e ↦ (hnotC' n hn).false (isoQ.trans e)⟩)
          (fun m R hreg hcyc ↦ ⟨fun e ↦ (hnotL' m R hreg hcyc).false (isoQ.trans e)⟩))
  obtain ⟨k, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let F₀ : SimpleGraph (Fin k) := G.comap eV.symm
  let isoV : G ≃g F₀ := { toEquiv := eV, map_rel_iff' := by simp [F₀] }
  exact (Iso.isFourConnectedChain_congr isoV (Iso.refl : completeGraph (Fin 5) ≃g _)).mpr
    (hind k F₀
      (isoV.isVertexConnected_iff.mpr h4)
      (fun hp ↦ hnonplan (isoV.isTopologicallyPlanar_iff.mpr hp))
      (fun n hn ↦ ⟨fun e ↦ (hnotC n hn).false (isoV.trans e)⟩)
      (fun m R hreg hcyc ↦ ⟨fun e ↦ (hnotL m R hreg hcyc).false (isoV.trans e)⟩))

/-- **Excluded-Minor Characterization of Non-Planar Cubic Line Graphs** (Maharry and Robertson
2016; Jia, Kou, Qin, and Yang 2022): if `R` is a finite cyclically 4-connected 3-regular simple
graph whose line graph `R.lineGraph` is not topologically planar and excludes `k33PlusV` as a
minor, then `R` is isomorphic to `completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem jia_kou_qin_yang_cubic_lineGraph_not_isMinor_k33PlusV
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected)
    (hnonplan : ¬ R.lineGraph.IsTopologicallyPlanar)
    (hfree : ¬ IsMinor k33PlusV R.lineGraph) :
    Nonempty (R ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
  PaperLib.Combinatorics.GraphMinor.nonempty_iso_k33_of_cubic_lineGraph_not_isMinor_k33PlusV
    hreg hcyc hnonplan hfree

/-- Combined planar and non-planar dichotomy for 4-connected contraction chains (Qin and Ding
2019): every finite 4-vertex-connected graph `G` outside the cycle-square and cyclically
4-connected cubic line-graph families either is topologically planar with a 4-connected contraction
chain to `cyclePowerGraph 6 2`, or is non-planar with a 4-connected contraction chain to
`completeGraph (Fin 5)`. -/
theorem qin_ding_fourConnectedChain
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2))
    (hnotL : ∀ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
        IsEmpty (G ≃g R.lineGraph)) :
    (G.IsTopologicallyPlanar ∧ G.IsFourConnectedChain (cyclePowerGraph 6 2)) ∨
      (¬ G.IsTopologicallyPlanar ∧ G.IsFourConnectedChain (completeGraph (Fin 5))) := by
  by_cases hplan : G.IsTopologicallyPlanar
  · exact Or.inl ⟨hplan, qin_ding_planar_fourConnectedChain h4 hplan hnotC hnotL⟩
  · exact Or.inr ⟨hplan, qin_ding_nonplanar_fourConnectedChain h4 hplan hnotC hnotL⟩

/-- **Martinov's 4-Connected Contraction Chain Theorem** (Martinov 1982): every finite
4-vertex-connected simple graph `G` admits a 4-connected contraction chain to a finite graph `H`
that is isomorphic either to `cyclePowerGraph n 2` for some `5 ≤ n` or to `R.lineGraph` for some
finite cyclically 4-connected 3-regular simple graph `R`. -/
theorem martinov_exists_fourConnectedChain
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), G.IsFourConnectedChain H ∧
      ((∃ n : ℕ, 5 ≤ n ∧ Nonempty (H ≃g cyclePowerGraph n 2)) ∨
        ∃ (k : ℕ) (R : SimpleGraph (Fin k)),
          (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
            Nonempty (H ≃g R.lineGraph)) := by
  by_cases hC : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃g cyclePowerGraph n 2)
  · obtain ⟨n, hn, ⟨e⟩⟩ := hC
    exact ⟨n, cyclePowerGraph n 2,
      (Iso.isFourConnectedChain_congr (Iso.refl : G ≃g G) e).mp (IsFourConnectedChain.refl h4),
      Or.inl ⟨n, hn, ⟨Iso.refl⟩⟩⟩
  · by_cases hL : ∃ (k : ℕ) (R : SimpleGraph (Fin k)),
        (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
          Nonempty (G ≃g R.lineGraph)
    · obtain ⟨k, R, hreg, hcyc, ⟨e⟩⟩ := hL
      obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin R.edgeSet
      let H : SimpleGraph (Fin m) := R.lineGraph.comap f.symm
      let iso : R.lineGraph ≃g H := { toEquiv := f, map_rel_iff' := by simp [H] }
      exact ⟨m, H,
        (Iso.isFourConnectedChain_congr (Iso.refl : G ≃g G) (e.trans iso)).mp
          (IsFourConnectedChain.refl h4),
        Or.inr ⟨k, R, hreg, hcyc, ⟨iso.symm⟩⟩⟩
    · have hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g cyclePowerGraph n 2) := fun n hn ↦
        not_nonempty_iff.mp fun hne ↦ hC ⟨n, hn, hne⟩
      have hnotL : ∀ (k : ℕ) (R : SimpleGraph (Fin k)),
          (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
            IsEmpty (G ≃g R.lineGraph) := fun k R hreg hcyc ↦
        not_nonempty_iff.mp fun hne ↦ hL ⟨k, R, hreg, hcyc, hne⟩
      rcases qin_ding_fourConnectedChain h4 hnotC hnotL with ⟨_, hch⟩ | ⟨_, hch⟩
      · exact ⟨6, cyclePowerGraph 6 2, hch, Or.inl ⟨6, by omega, ⟨Iso.refl⟩⟩⟩
      · exact ⟨5, completeGraph (Fin 5), hch, Or.inl ⟨5, le_rfl, ⟨cyclePowerFiveIso.symm⟩⟩⟩

end ChainPillars

/-! ### 3. Base Cases and Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section BaseAndSharpness

private lemma isVertexConnected_completeGraph_fin {k n : ℕ} (hkn : k + 1 ≤ n) :
    (completeGraph (Fin n)).IsVertexConnected k := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  · by_cases h : u₁ = u₂
    · subst h; exact Reachable.refl _
    · exact Adj.reachable (G := (completeGraph (Fin n)).induce sᶜ)
        (u := ⟨u₁, hu₁⟩) (v := ⟨u₂, hu₂⟩) h

private lemma ncard_neighborSet_lineGraph_le_four {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (x : R.edgeSet) :
    (R.lineGraph.neighborSet x).ncard ≤ 4 := by
  rcases x with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : R.Adj u v := R.mem_edgeSet.mp hs
    let Su : Set (Sym2 W) := (fun z ↦ s(u, z)) '' (R.neighborSet u \ {v})
    let Sv : Set (Sym2 W) := (fun z ↦ s(v, z)) '' (R.neighborSet v \ {u})
    have hsub : Subtype.val '' R.lineGraph.neighborSet ⟨s(u, v), hs⟩ ⊆ Su ∪ Sv := by
      rintro _ ⟨⟨e, he⟩, hadj, rfl⟩
      rw [mem_neighborSet, lineGraph_adj_iff_exists] at hadj
      obtain ⟨hne, w, hw1, hw2⟩ := hadj
      have hne_val : e ≠ s(u, v) := fun h ↦ hne (Subtype.ext h.symm)
      induction e using Sym2.ind with
      | _ a b =>
        have hab : R.Adj a b := R.mem_edgeSet.mp he
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl
        · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
          · exact Or.inl ⟨b, ⟨hab, fun hbv ↦ hne_val (hbv ▸ rfl)⟩, rfl⟩
          · exact Or.inl ⟨a, ⟨hab.symm, fun hav ↦ hne_val (hav ▸ Sym2.eq_swap)⟩, Sym2.eq_swap⟩
        · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
          · exact Or.inr ⟨b, ⟨hab, fun hbu ↦ hne_val (hbu ▸ Sym2.eq_swap)⟩, rfl⟩
          · exact Or.inr ⟨a, ⟨hab.symm, fun hau ↦ hne_val (hau ▸ rfl)⟩, Sym2.eq_swap⟩
    have hcard_img : (Subtype.val '' R.lineGraph.neighborSet ⟨s(u, v), hs⟩).ncard =
        (R.lineGraph.neighborSet ⟨s(u, v), hs⟩).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    have hu_diff : (R.neighborSet u \ {v}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem huv, hreg u]
    have hv_diff : (R.neighborSet v \ {u}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem huv.symm, hreg v]
    have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le Su Sv)
    have hSu : Su.ncard ≤ 2 := hu_diff ▸ Set.ncard_image_le (Set.toFinite _)
    have hSv : Sv.ncard ≤ 2 := hv_diff ▸ Set.ncard_image_le (Set.toFinite _)
    omega

private def completeGraphFin5IsoContractFin6 :
    completeGraph (Fin 5) ≃g (completeGraph (Fin 6)).contractEdge s(4, 5) := by
  let e₀ : Sym2 (Fin 6) := s(4, 5)
  let col : Fin 6 → Fin 5 := fun x ↦ if hx : x.val < 5 then ⟨x.val, hx⟩ else 4
  have hcol : ∀ x y : Fin 6, (edgeSetoid e₀).r x y → col x = col y := fun x y h ↦ by
    rcases h with rfl | h
    · rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hleft : ∀ i : Fin 5, Quotient.lift col hcol (contractProj e₀ i.castSucc) = i := fun i ↦ by
    fin_cases i <;> rfl
  refine
    { toFun := fun i ↦ contractProj e₀ i.castSucc
      invFun := Quotient.lift col hcol
      left_inv := hleft
      right_inv := Quotient.ind fun x ↦ by
        fin_cases x <;> first | rfl | exact contractProj_eq_iff.mpr (Or.inr rfl)
      map_rel_iff' := fun {i j} ↦ ?_ }
  change ((completeGraph (Fin 6)).contractEdge e₀).Adj
      (contractProj e₀ i.castSucc) (contractProj e₀ j.castSucc) ↔ i ≠ j
  refine ⟨fun hadj hij ↦ hadj.ne (congrArg (contractProj e₀ ∘ Fin.castSucc) hij), fun hij ↦ ?_⟩
  exact contractEdge_adj_iff.mpr
    ⟨fun h ↦ hij (by rw [← hleft i, ← hleft j, h]),
      i.castSucc, j.castSucc, (Fin.castSucc_injective 5).ne hij, rfl, rfl⟩

/-- **Unconditional Base Case on $K_6$**: `completeGraph (Fin 6)` satisfies every hypothesis of
`SimpleGraph.qin_ding_nonplanar_fourConnectedChain` and admits an explicit 1-step 4-connected
contraction chain to `completeGraph (Fin 5)` under standard Lean axioms. -/
theorem isFourConnectedChain_completeGraph_fin6_fin5 :
    (completeGraph (Fin 6)).IsVertexConnected 4 ∧
      ¬ (completeGraph (Fin 6)).IsTopologicallyPlanar ∧
      (∀ n : ℕ, 5 ≤ n → IsEmpty (completeGraph (Fin 6) ≃g cyclePowerGraph n 2)) ∧
      (∀ (m : ℕ) (R : SimpleGraph (Fin m)),
        (∀ w, (R.neighborSet w).ncard = 3) →
          IsEmpty (completeGraph (Fin 6) ≃g R.lineGraph)) ∧
      (completeGraph (Fin 6)).IsFourConnectedChain (completeGraph (Fin 5)) := by
  refine ⟨isVertexConnected_completeGraph_fin (by decide), ?_, ?_, ?_, ?_⟩
  · intro hplan
    let f : Copy (completeGraph (Fin 5)) (completeGraph (Fin 6)) :=
      { toHom :=
          { toFun := Fin.castSucc
            map_rel' := fun h ↦ (Fin.castSucc_injective 5).ne h }
        injective' := Fin.castSucc_injective 5 }
    exact not_isTopologicallyPlanar_completeGraph_fin5 (f.isTopologicallyPlanar hplan)
  · intro n _
    refine ⟨fun e ↦ ?_⟩
    have hn : 6 = n := by simpa using Fintype.card_congr e.toEquiv
    subst hn
    have hne : e.symm 0 ≠ e.symm 3 := e.symm.injective.ne (by decide)
    have hadj : (cyclePowerGraph 6 2).Adj 0 3 := e.symm.map_rel_iff.mp hne
    exact absurd hadj (by decide)
  · intro m R hreg
    refine ⟨fun e ↦ ?_⟩
    have himg : e '' (completeGraph (Fin 6)).neighborSet 0 =
        R.lineGraph.neighborSet (e 0) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact e.map_rel_iff.mpr hx
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [mem_neighborSet, ← e.symm_apply_apply 0]
        exact e.symm.map_rel_iff.mpr hy
    have h5 : ((completeGraph (Fin 6)).neighborSet 0).ncard = 5 := by
      rw [← (completeGraph (Fin 6)).coe_neighborFinset 0, Set.ncard_coe_finset]
      decide
    have heq : (R.lineGraph.neighborSet (e 0)).ncard = 5 := by
      rw [← himg, Set.ncard_image_of_injective _ e.injective, h5]
    have hle := ncard_neighborSet_lineGraph_le_four hreg (e 0)
    omega
  · rw [isFourConnectedChain_iff]
    let nSeq : Fin 2 → ℕ := Fin.cases 6 (fun _ ↦ 5)
    let FSeq : ∀ i : Fin 2, SimpleGraph (Fin (nSeq i)) :=
      Fin.cases (completeGraph (Fin 6)) (fun _ ↦ completeGraph (Fin 5))
    refine ⟨1, nSeq, FSeq, fun i ↦ ?_, ⟨Iso.refl⟩, ⟨Iso.refl⟩, fun i ↦ ?_⟩
    · refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact isVertexConnected_completeGraph_fin (by decide)
      · exact isVertexConnected_completeGraph_fin (by decide)
    · rcases Subsingleton.elim i 0 with rfl
      change ∃ e ∈ (completeGraph (Fin 6)).edgeSet,
        Nonempty (completeGraph (Fin 5) ≃g (completeGraph (Fin 6)).contractEdge e)
      exact ⟨s(4, 5), by decide, ⟨completeGraphFin5IsoContractFin6⟩⟩

private def rookThree : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩

private def pairOfEndsK33 : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → Fin 3 × Fin 3
  | .inl i, .inr j => (i, j)
  | .inr j, .inl i => (i, j)
  | _, _ => (0, 0)

private def rookThreeIsoLineGraphK33 :
    rookThree ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph where
  toFun p := ⟨s(.inl p.1, .inr p.2), by simp⟩
  invFun e := Sym2.lift ⟨pairOfEndsK33, fun u w ↦ by
    rcases u with i | j <;> rcases w with i' | j' <;> rfl⟩ e.val
  left_inv p := rfl
  right_inv := by
    rintro ⟨s, hs⟩
    apply Subtype.ext
    induction s using Sym2.ind with
    | _ u w =>
      rcases u with i | j <;> rcases w with i' | j'
      · simp at hs
      · rfl
      · exact Sym2.eq_swap
      · simp at hs
  map_rel_iff' {p q} := by
    rw [lineGraph_adj_iff_exists]
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    change (Subtype.mk s(Sum.inl i₁, Sum.inr j₁) _ ≠ Subtype.mk s(Sum.inl i₂, Sum.inr j₂) _ ∧
      ∃ v, v ∈ s(Sum.inl i₁, Sum.inr j₁) ∧ v ∈ s(Sum.inl i₂, Sum.inr j₂)) ↔
      (i₁ = i₂ ∧ j₁ ≠ j₂) ∨ (i₁ ≠ i₂ ∧ j₁ = j₂)
    rw [ne_eq, Subtype.mk.injEq, Sym2.eq_iff]
    refine ⟨fun ⟨hne, v, hv1, hv2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv2 with h2 | h2
      · injection h2 with hi
        exact Or.inl ⟨hi, fun hj ↦ hne (Or.inl ⟨congrArg Sum.inl hi, congrArg Sum.inr hj⟩)⟩
      · simp at h2
      · simp at h2
      · injection h2 with hj
        exact Or.inr ⟨fun hi ↦ hne (Or.inl ⟨congrArg Sum.inl hi, congrArg Sum.inr hj⟩), hj⟩
    · rcases h with ⟨rfl, hj⟩ | ⟨hi, rfl⟩
      · exact ⟨by simp [hj], .inl i₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨by simp [hi], .inr j₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

private def thirdFin3 (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private lemma thirdFin3_ne {a b : Fin 3} (hab : a ≠ b) :
    thirdFin3 a b ≠ a ∧ thirdFin3 a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

private lemma thirdFin3_cover {a b : Fin 3} (hab : a ≠ b) (z : Fin 3) :
    z = a ∨ z = b ∨ z = thirdFin3 a b := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | (fin_cases z <;> decide)

private lemma add_cover_fin3 (a z : Fin 3) : z = a ∨ z = a + 1 ∨ z = a + 2 := by
  fin_cases a <;> fin_cases z <;> decide

private lemma isVertexConnected_four_rookThree : rookThree.IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
    norm_cast
  · by_cases heq : u = v
    · subst heq; exact Reachable.refl _
    · by_cases hadj : rookThree.Adj u v
      · exact Adj.reachable hadj
      · have hu1 : u.1 ≠ v.1 := fun h1 ↦ hadj (Or.inl ⟨h1, fun h2 ↦ heq (Prod.ext h1 h2)⟩)
        have hu2 : u.2 ≠ v.2 := fun h2 ↦ hadj (Or.inr ⟨hu1, h2⟩)
        let i₃ := thirdFin3 u.1 v.1
        have ⟨hi₃u, hi₃v⟩ := thirdFin3_ne hu1
        let j₃ := thirdFin3 u.2 v.2
        have ⟨hj₃u, hj₃v⟩ := thirdFin3_ne hu2
        let r := fun (x y : Fin 3 × Fin 3) (hx : x ∈ sᶜ) (hy : y ∈ sᶜ) (h : rookThree.Adj x y) ↦
          Adj.reachable (G := rookThree.induce sᶜ) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) h
        by_cases h0 : (u.1, v.2) ∈ sᶜ
        · exact (r u (u.1, v.2) hu h0 (Or.inl ⟨rfl, hu2⟩)).trans
            (r (u.1, v.2) v h0 hv (Or.inr ⟨hu1, rfl⟩))
        · by_cases h1 : (v.1, u.2) ∈ sᶜ
          · exact (r u (v.1, u.2) hu h1 (Or.inr ⟨hu1, rfl⟩)).trans
              (r (v.1, u.2) v h1 hv (Or.inl ⟨rfl, hu2⟩))
          · by_cases h2 : (u.1, j₃) ∈ sᶜ ∧ (v.1, j₃) ∈ sᶜ
            · exact (r u (u.1, j₃) hu h2.1 (Or.inl ⟨rfl, hj₃u.symm⟩)).trans
                ((r (u.1, j₃) (v.1, j₃) h2.1 h2.2 (Or.inr ⟨hu1, rfl⟩)).trans
                  (r (v.1, j₃) v h2.2 hv (Or.inl ⟨rfl, hj₃v⟩)))
            · by_cases h3 : (i₃, u.2) ∈ sᶜ ∧ (i₃, v.2) ∈ sᶜ
              · exact (r u (i₃, u.2) hu h3.1 (Or.inr ⟨hi₃u.symm, rfl⟩)).trans
                  ((r (i₃, u.2) (i₃, v.2) h3.1 h3.2 (Or.inl ⟨rfl, hu2⟩)).trans
                    (r (i₃, v.2) v h3.2 hv (Or.inr ⟨hi₃v, rfl⟩)))
              · exfalso
                simp only [Set.mem_compl_iff, not_and_or, not_not] at h0 h1 h2 h3
                obtain ⟨x₂, hx₂1, hx₂2, hx₂s⟩ :
                    ∃ x₂ : Fin 3 × Fin 3, (x₂.1 = u.1 ∨ x₂.1 = v.1) ∧ x₂.2 = j₃ ∧ x₂ ∈ s :=
                  h2.elim (fun h ↦ ⟨(u.1, j₃), Or.inl rfl, rfl, h⟩)
                    (fun h ↦ ⟨(v.1, j₃), Or.inr rfl, rfl, h⟩)
                obtain ⟨x₃, hx₃P, hx₃s⟩ :
                    ∃ x₃ : Fin 3 × Fin 3, x₃.1 = i₃ ∧ x₃ ∈ s :=
                  h3.elim (fun h ↦ ⟨(i₃, u.2), rfl, h⟩) (fun h ↦ ⟨(i₃, v.2), rfl, h⟩)
                let g : Fin 4 → Fin 3 × Fin 3
                  | 0 => (u.1, v.2)
                  | 1 => (v.1, u.2)
                  | 2 => x₂
                  | 3 => x₃
                have hg_inj : Function.Injective g := by
                  intro a b hab
                  have hc1 := congrArg Prod.fst hab
                  have hc2 := congrArg Prod.snd hab
                  fin_cases a <;> fin_cases b <;> simp only [g] at hc1 hc2 ⊢
                  all_goals first
                    | exact (hu1 hc1).elim
                    | exact (hu1 hc1.symm).elim
                    | exact (hj₃v (hx₂2.symm.trans hc2.symm)).elim
                    | exact (hj₃v (hx₂2.symm.trans hc2)).elim
                    | exact (hj₃u (hx₂2.symm.trans hc2.symm)).elim
                    | exact (hj₃u (hx₂2.symm.trans hc2)).elim
                    | exact (hi₃u (hx₃P.symm.trans hc1.symm)).elim
                    | exact (hi₃u (hx₃P.symm.trans hc1)).elim
                    | exact (hi₃v (hx₃P.symm.trans hc1.symm)).elim
                    | exact (hi₃v (hx₃P.symm.trans hc1)).elim
                    | (rcases hx₂1 with h | h <;>
                        [exact (hi₃u (hx₃P.symm.trans (hc1.symm.trans h))).elim;
                         exact (hi₃v (hx₃P.symm.trans (hc1.symm.trans h))).elim])
                    | (rcases hx₂1 with h | h <;>
                        [exact (hi₃u (hx₃P.symm.trans (hc1.trans h))).elim;
                         exact (hi₃v (hx₃P.symm.trans (hc1.trans h))).elim])
                have hsub : Set.range g ⊆ s := by
                  rintro _ ⟨k, rfl⟩
                  fin_cases k <;> assumption
                have h4 : (4 : ℕ∞) ≤ s.encard := by
                  calc (4 : ℕ∞) = (Set.univ : Set (Fin 4)).encard := by simp
                    _ = (Set.range g).encard := by
                        rw [← Set.image_univ, hg_inj.encard_image]
                    _ ≤ s.encard := Set.encard_le_encard hsub
                exact not_lt_of_ge h4 hs

private def rookBranch : Fin 3 ⊕ Fin 3 → Set (Fin 3 × Fin 3)
  | .inl 0 => {(0, 0), (0, 1)}
  | .inl 1 => {(1, 1), (1, 2)}
  | .inl 2 => {(2, 2), (2, 0)}
  | .inr 0 => {(1, 0)}
  | .inr 1 => {(2, 1)}
  | .inr 2 => {(0, 2)}

private def rookBranchOwner : Fin 3 × Fin 3 → Fin 3 ⊕ Fin 3
  | (0, 0) | (0, 1) => .inl 0
  | (1, 1) | (1, 2) => .inl 1
  | (2, 2) | (2, 0) => .inl 2
  | (1, 0) => .inr 0
  | (2, 1) => .inr 1
  | (0, 2) => .inr 2

private lemma rookBranchOwner_eq {w : Fin 3 ⊕ Fin 3} {p : Fin 3 × Fin 3}
    (hp : p ∈ rookBranch w) : rookBranchOwner p = w := by
  rcases w with i | j <;> [fin_cases i; fin_cases j] <;>
    rcases p with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
      simp_all [rookBranch, rookBranchOwner]

private lemma pair_connected_rookThree {p q : Fin 3 × Fin 3} (hadj : rookThree.Adj p q) :
    (rookThree.induce ({p, q} : Set (Fin 3 × Fin 3))).Connected := by
  have : Nonempty ({p, q} : Set (Fin 3 × Fin 3)) := ⟨⟨p, Or.inl rfl⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · subst ha hb; exact Reachable.refl _
  · exact Adj.reachable (by subst ha hb; exact hadj)
  · exact (Adj.reachable (by subst ha hb; exact hadj)).symm
  · subst ha hb; exact Reachable.refl _

private lemma singleton_connected_rookThree (p : Fin 3 × Fin 3) :
    (rookThree.induce ({p} : Set (Fin 3 × Fin 3))).Connected := by
  have : Nonempty ({p} : Set (Fin 3 × Fin 3)) := ⟨⟨p, rfl⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact Reachable.refl _

private lemma not_isTopologicallyPlanar_rookThree : ¬ rookThree.IsTopologicallyPlanar := by
  intro hplan
  refine hplan.not_isMinor_completeBipartiteGraph_fin3 ((isMinor_iff _ _).mpr ⟨rookBranch, ?_⟩)
  rw [isMinorModel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | j) <;> [fin_cases i; fin_cases j] <;> simp [rookBranch]
  · rintro (i | j)
    · fin_cases i
      · exact pair_connected_rookThree (Or.inl ⟨rfl, by decide⟩)
      · exact pair_connected_rookThree (Or.inl ⟨rfl, by decide⟩)
      · exact pair_connected_rookThree (Or.inl ⟨rfl, by decide⟩)
    · fin_cases j <;> exact singleton_connected_rookThree _
  · intro u v huv
    exact Set.disjoint_left.mpr fun p hpu hpv ↦
      huv ((rookBranchOwner_eq hpu).symm.trans (rookBranchOwner_eq hpv))
  · intro u v hadj
    have hmem_adj : ∀ (i j : Fin 3),
        ∃ x ∈ rookBranch (.inl i), ∃ y ∈ rookBranch (.inr j), rookThree.Adj x y := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨(0, 0), Or.inl rfl, (1, 0), rfl, Or.inr ⟨by decide, rfl⟩⟩
      · exact ⟨(0, 1), Or.inr rfl, (2, 1), rfl, Or.inr ⟨by decide, rfl⟩⟩
      · exact ⟨(0, 0), Or.inl rfl, (0, 2), rfl, Or.inl ⟨rfl, by decide⟩⟩
      · exact ⟨(1, 1), Or.inl rfl, (1, 0), rfl, Or.inl ⟨rfl, by decide⟩⟩
      · exact ⟨(1, 1), Or.inl rfl, (2, 1), rfl, Or.inr ⟨by decide, rfl⟩⟩
      · exact ⟨(1, 2), Or.inr rfl, (0, 2), rfl, Or.inr ⟨by decide, rfl⟩⟩
      · exact ⟨(2, 0), Or.inr rfl, (1, 0), rfl, Or.inr ⟨by decide, rfl⟩⟩
      · exact ⟨(2, 2), Or.inl rfl, (2, 1), rfl, Or.inl ⟨rfl, by decide⟩⟩
      · exact ⟨(2, 2), Or.inl rfl, (0, 2), rfl, Or.inr ⟨by decide, rfl⟩⟩
    rcases u with i | j <;> rcases v with i' | j'
    · simp at hadj
    · exact hmem_adj i j'
    · obtain ⟨x, hx, y, hy, hxy⟩ := hmem_adj i' j
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp at hadj

private lemma eq_of_common_adj_rookThree {p q r₁ r₂ : Fin 3 × Fin 3}
    (hpq : rookThree.Adj p q) (hp1 : rookThree.Adj p r₁) (hq1 : rookThree.Adj q r₁)
    (hp2 : rookThree.Adj p r₂) (hq2 : rookThree.Adj q r₂) : r₁ = r₂ := by
  have huniq : ∀ {a b x y : Fin 3}, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
    intro a b x y hab hxa hxb hya hyb
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all
  rcases hpq with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
  · have hr1 : r₁.1 = p.1 := by
      rcases hp1 with ⟨h, _⟩ | ⟨hne, h⟩
      · exact h.symm
      · rcases hq1 with ⟨hq, _⟩ | ⟨_, hq⟩
        · exact (hne (hrow.trans hq)).elim
        · exact (hcol (h.trans hq.symm)).elim
    have hr2 : r₂.1 = p.1 := by
      rcases hp2 with ⟨h, _⟩ | ⟨hne, h⟩
      · exact h.symm
      · rcases hq2 with ⟨hq, _⟩ | ⟨_, hq⟩
        · exact (hne (hrow.trans hq)).elim
        · exact (hcol (h.trans hq.symm)).elim
    have hc1p : r₁.2 ≠ p.2 :=
      (hp1.elim (fun h ↦ h.2) (fun h ↦ (h.1 hr1.symm).elim)).symm
    have hc1q : r₁.2 ≠ q.2 :=
      (hq1.elim (fun h ↦ h.2) (fun h ↦ (h.1 (hrow.symm.trans hr1.symm)).elim)).symm
    have hc2p : r₂.2 ≠ p.2 :=
      (hp2.elim (fun h ↦ h.2) (fun h ↦ (h.1 hr2.symm).elim)).symm
    have hc2q : r₂.2 ≠ q.2 :=
      (hq2.elim (fun h ↦ h.2) (fun h ↦ (h.1 (hrow.symm.trans hr2.symm)).elim)).symm
    exact Prod.ext (hr1.trans hr2.symm) (huniq hcol hc1p hc1q hc2p hc2q)
  · have hc1 : r₁.2 = p.2 := by
      rcases hp1 with ⟨h, hne⟩ | ⟨_, h⟩
      · rcases hq1 with ⟨hq, _⟩ | ⟨_, hq⟩
        · exact (hrow (h.trans hq.symm)).elim
        · exact (hne (hcol.trans hq)).elim
      · exact h.symm
    have hc2 : r₂.2 = p.2 := by
      rcases hp2 with ⟨h, hne⟩ | ⟨_, h⟩
      · rcases hq2 with ⟨hq, _⟩ | ⟨_, hq⟩
        · exact (hrow (h.trans hq.symm)).elim
        · exact (hne (hcol.trans hq)).elim
      · exact h.symm
    have hr1p : r₁.1 ≠ p.1 :=
      (hp1.elim (fun h ↦ (h.2 hc1.symm).elim) (fun h ↦ h.1)).symm
    have hr1q : r₁.1 ≠ q.1 :=
      (hq1.elim (fun h ↦ (h.2 (hcol.symm.trans hc1.symm)).elim) (fun h ↦ h.1)).symm
    have hr2p : r₂.1 ≠ p.1 :=
      (hp2.elim (fun h ↦ (h.2 hc2.symm).elim) (fun h ↦ h.1)).symm
    have hr2q : r₂.1 ≠ q.1 :=
      (hq2.elim (fun h ↦ (h.2 (hcol.symm.trans hc2.symm)).elim) (fun h ↦ h.1)).symm
    exact Prod.ext (huniq hrow hr1p hr1q hr2p hr2q) (hc1.trans hc2.symm)

private lemma exists_triangle_witness_rookThree {a b : Fin 3 × Fin 3} (hab : rookThree.Adj a b) :
    ∃ c d₁ d₂ : Fin 3 × Fin 3, c ≠ a ∧ c ≠ b ∧
      ∀ z : Fin 3 × Fin 3, rookThree.Adj c z → z = a ∨ z = b ∨ z = d₁ ∨ z = d₂ := by
  rcases hab with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
  · let j₃ := thirdFin3 a.2 b.2
    obtain ⟨hj₃a, hj₃b⟩ := thirdFin3_ne hcol
    refine ⟨(a.1, j₃), (a.1 + 1, j₃), (a.1 + 2, j₃),
      fun h ↦ hj₃a (congrArg Prod.snd h), fun h ↦ hj₃b (congrArg Prod.snd h), fun z hz ↦ ?_⟩
    rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · rcases thirdFin3_cover hcol z.2 with h | h | h
      · exact Or.inl (Prod.ext hz1.symm h)
      · exact Or.inr (Or.inl (Prod.ext (hz1.symm.trans hrow) h))
      · exact (hz2 h.symm).elim
    · rcases add_cover_fin3 a.1 z.1 with h | h | h
      · exact (hz1 h.symm).elim
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h hz2.symm)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext h hz2.symm)))
  · let i₃ := thirdFin3 a.1 b.1
    obtain ⟨hi₃a, hi₃b⟩ := thirdFin3_ne hrow
    refine ⟨(i₃, a.2), (i₃, a.2 + 1), (i₃, a.2 + 2),
      fun h ↦ hi₃a (congrArg Prod.fst h), fun h ↦ hi₃b (congrArg Prod.fst h), fun z hz ↦ ?_⟩
    rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · rcases add_cover_fin3 a.2 z.2 with h | h | h
      · exact (hz2 h.symm).elim
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hz1.symm h)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext hz1.symm h)))
    · rcases thirdFin3_cover hrow z.1 with h | h | h
      · exact Or.inl (Prod.ext h hz2.symm)
      · exact Or.inr (Or.inl (Prod.ext h (hz2.symm.trans hcol)))
      · exact (hz1 h.symm).elim

/-- **Sharpness of Cubic Line-Graph Exclusion on $L(K_{3,3})$**: the line graph
`G := (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph` satisfies `IsVertexConnected 4`,
`¬ IsTopologicallyPlanar`, and `∀ n ≥ 5, IsEmpty (G ≃g cyclePowerGraph n 2)`, yet admits no
4-connected contraction chain to `completeGraph (Fin 5)`. -/
theorem not_isFourConnectedChain_lineGraph_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.IsVertexConnected 4 ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.IsTopologicallyPlanar ∧
      (∀ n : ℕ, 5 ≤ n →
        IsEmpty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g cyclePowerGraph n 2)) ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.IsFourConnectedChain
          (completeGraph (Fin 5)) := by
  refine ⟨rookThreeIsoLineGraphK33.isVertexConnected_iff.mpr isVertexConnected_four_rookThree,
    fun hp ↦ not_isTopologicallyPlanar_rookThree
      (rookThreeIsoLineGraphK33.isTopologicallyPlanar_iff.mpr hp),
    fun n _ ↦ ⟨fun e ↦ ?_⟩, fun hchain ↦ ?_⟩
  · let iso := rookThreeIsoLineGraphK33.trans e
    have hn : 9 = n := by simpa using Fintype.card_congr iso.toEquiv
    subst hn
    have h01 : rookThree.Adj (iso.symm 0) (iso.symm 1) := iso.symm.map_rel_iff.mpr (by decide)
    have h02 : rookThree.Adj (iso.symm 0) (iso.symm 2) := iso.symm.map_rel_iff.mpr (by decide)
    have h08 : rookThree.Adj (iso.symm 0) (iso.symm 8) := iso.symm.map_rel_iff.mpr (by decide)
    have h12 : rookThree.Adj (iso.symm 1) (iso.symm 2) := iso.symm.map_rel_iff.mpr (by decide)
    have h18 : rookThree.Adj (iso.symm 1) (iso.symm 8) := iso.symm.map_rel_iff.mpr (by decide)
    exact iso.symm.injective.ne (by decide : (2 : Fin 9) ≠ 8)
      (eq_of_common_adj_rookThree h01 h02 h12 h08 h18)
  · have hrook : rookThree.IsFourConnectedChain (completeGraph (Fin 5)) :=
      (Iso.isFourConnectedChain_congr rookThreeIsoLineGraphK33.symm
        (Iso.refl : completeGraph (Fin 5) ≃g _)).mp hchain
    rw [isFourConnectedChain_iff] at hrook
    obtain ⟨t, n, F, hconn, ⟨eG⟩, ⟨eH⟩, hstep⟩ := hrook
    cases t with
    | zero =>
      have hcard := Fintype.card_congr (eG.trans eH.symm).toEquiv
      simp at hcard
    | succ s =>
      obtain ⟨e, he, ⟨e_iso⟩⟩ := hstep 0
      induction e using Sym2.ind with
      | _ u' v' =>
        have hadj_F0 : (F 0).Adj u' v' := (F 0).mem_edgeSet.mp he
        have hadj_ab : rookThree.Adj (eG.symm u') (eG.symm v') :=
          eG.symm.map_rel_iff.mpr hadj_F0
        obtain ⟨c, d₁, d₂, hca, hcb, hcov⟩ := exists_triangle_witness_rookThree hadj_ab
        let H := (F 0).contractEdge s(u', v')
        have hH4 : H.IsVertexConnected 4 := e_iso.isVertexConnected_iff.mpr (hconn 1)
        let q₀ := contractProj s(u', v') (eG c)
        have hcu : eG c ≠ u' := fun h ↦ hca (by simpa using congrArg eG.symm h)
        have hcv : eG c ≠ v' := fun h ↦ hcb (by simpa using congrArg eG.symm h)
        have hsub : H.neighborSet q₀ ⊆
            {contractProj s(u', v') u', contractProj s(u', v') (eG d₁),
              contractProj s(u', v') (eG d₂)} := by
          intro q hq
          obtain ⟨_, x', y', hxy', hpx', hpy'⟩ := contractEdge_adj_iff.mp hq
          have hx'_eq : x' = eG c := by
            rcases contractProj_eq_iff.mp hpx' with rfl | hpair
            · rfl
            · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                [exact (hcv h2).elim; exact (hcu h2).elim]
          subst hx'_eq
          have hy_adj : rookThree.Adj c (eG.symm y') := by
            simpa using eG.symm.map_rel_iff.mpr hxy'
          rcases hcov (eG.symm y') hy_adj with hy | hy | hy | hy
          · have hy' : y' = u' := eG.symm.injective hy
            exact Set.mem_insert_iff.mpr (Or.inl (hpy'.symm.trans (congrArg _ hy')))
          · have hy' : y' = v' := eG.symm.injective hy
            have hpv : contractProj s(u', v') v' = contractProj s(u', v') u' :=
              contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
            exact Set.mem_insert_iff.mpr (Or.inl (hpy'.symm.trans (by rw [hy', hpv])))
          · have hy' : y' = eG d₁ := eG.symm.injective (by rw [hy, eG.symm_apply_apply])
            exact Set.mem_insert_iff.mpr
              (Or.inr (Set.mem_insert_iff.mpr (Or.inl (hpy'.symm.trans (congrArg _ hy')))))
          · have hy' : y' = eG d₂ := eG.symm.injective (by rw [hy, eG.symm_apply_apply])
            exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
              (Or.inr (Set.mem_singleton_iff.mpr (hpy'.symm.trans (congrArg _ hy'))))))
        have hle3 : (H.neighborSet q₀).ncard ≤ 3 := by
          refine (Set.ncard_le_ncard hsub).trans ?_
          exact (Set.ncard_insert_le _ _).trans
            (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
        have hge4 : 4 ≤ (H.neighborSet q₀).ncard := hH4.le_ncard_neighborSet q₀
        omega

/-- **Sharpness of Non-Planarity in Cubic Line-Graph Exclusion on $K_4$**: `completeGraph (Fin 4)`
is 3-regular and cyclically 4-connected with a `k33PlusV`-minor-free line graph, yet its line graph
is topologically planar and `completeGraph (Fin 4)` is not isomorphic to
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem isCyclicallyFourConnected_and_planar_lineGraph_completeGraph_fin4 :
    (∀ w : Fin 4, ((completeGraph (Fin 4)).neighborSet w).ncard = 3) ∧
      (completeGraph (Fin 4)).IsCyclicallyFourConnected ∧
      (completeGraph (Fin 4)).lineGraph.IsTopologicallyPlanar ∧
      ¬ IsMinor k33PlusV (completeGraph (Fin 4)).lineGraph ∧
      IsEmpty (completeGraph (Fin 4) ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine ⟨fun w ↦ ?_, isCyclicallyFourConnected_completeGraph_fin4,
    lineGraphCompleteGraphFin4Iso.isTopologicallyPlanar_iff.mpr
      isTopologicallyPlanar_cyclePowerGraph_six_two, fun hmin ↦ ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [← (completeGraph (Fin 4)).coe_neighborFinset w, Set.ncard_coe_finset]
    fin_cases w <;> decide
  · have hmin6 : IsMinor k33PlusV (cyclePowerGraph 6 2) :=
      (Iso.isMinor_congr_right lineGraphCompleteGraphFin4Iso).mp hmin
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin6
    have hle := sum_ncard_branch_le hB
    have hpos : ∀ w : Option (Fin 3 ⊕ Fin 3), 1 ≤ (B w).ncard :=
      fun w ↦ (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty w)
    have h7 : 7 ≤ ∑ w : Option (Fin 3 ⊕ Fin 3), (B w).ncard := by
      calc 7 = ∑ _w : Option (Fin 3 ⊕ Fin 3), 1 := by decide
        _ ≤ ∑ w : Option (Fin 3 ⊕ Fin 3), (B w).ncard := Finset.sum_le_sum fun w _ ↦ hpos w
    have h6 : Nat.card (Fin 6) = 6 := Nat.card_fin 6
    omega
  · have hcard := Fintype.card_congr e.toEquiv
    simp at hcard

end BaseAndSharpness

end SimpleGraph
