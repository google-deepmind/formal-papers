module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexThirdArm

/-!
# Smirnov Color-Switching Bijection on Hexagonal Jordan Domains

This file completes the discrete color-switching symmetry for Smirnov's parafermionic percolation
observables on an arbitrary hexagonal Jordan domain `D` with three convex arc corners
`IsThreeArcCorners D e₀ k₁ k₂`:
`critProb (E_A(hexNeighbor z j) \ E_A(z)) = critProb (E_B(hexNeighbor z (j + 1)) \ E_B(z))`
at every interior hexagonal vertex `z`.

## Main Results
1. `walkA` and `expArmEvent`: bichromatic exploration walk stopped at `hexRev (z, j + 2)` or `arcC`,
   paired with a third arm of color `c` in the unexplored region `D \ exploredFaces D walkA`.
2. `critProb_expArmEvent_true_eq_false`: exact color-switching equality via fiber conditioning and
   spin-flip symmetry in the unexplored region.
3. `expArmEvent_true_eq_sepEvent_sdiff` and `expArmEvent_false_eq_preimage_flipConfig_rot`:
   exact deterministic identification of the exploration-arm events with the separation differences
   via the mixed-arm dual-cut potential `φ`.
4. `critProb_sepEvent_sdiff_eq_rot`: Smirnov's discrete color-switching identity.
-/

@[expose] public section

namespace ProbabilityTheory

open scoped Topology

/-! ### Section 1: Exploration Walk `walkA` and Fiber Color-Switching -/

section ExplorationColorSwitch

/-- Bichromatic exploration walk from `v(k₁)` under `flipConfig σ`, stopping when it reaches
`hexRev (z, j + 2)` or hits `arcC = [k₂, N)`. Along this walk, `leftFaces` have `σ = false`
(touching `arcA`) and `rightFaces` have `σ = true` (touching `arcB`). -/
noncomputable def walkA (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex)
    (j : Fin 3) (σ : (ℤ × ℤ) → Bool) : List HexDirEdge :=
  exploreWalk D (bdryBeta D e₀ k₁) (flipConfig σ)
    (fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀)))
    (startEdge D e₀ k₁ (flipConfig σ))

/-- The exploration-arm event: `walkA` terminates at `hexRev (z, j + 2)` and the unexplored
complement `D \ exploredFaces D walkA` contains a color-`c` primal walk from `hexFace z j` to
`edgeFaces arcC`. -/
def expArmEvent (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) (j : Fin 3)
    (c : Bool) : Set ((ℤ × ℤ) → Bool) :=
  {σ | (walkA D e₀ k₁ k₂ z j σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) = hexRev (z, j + 2) ∧
    HasPrimalWalk (D \ exploredFaces D (walkA D e₀ k₁ k₂ z j σ)) σ c
      {hexFace z j} (edgeFaces (bdryArc D e₀ k₂ (bdryOrbitLen D e₀)))}

@[simp] theorem mem_expArmEvent_iff {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} {k₁ k₂ : ℕ}
    {z : HexVertex} {j : Fin 3} {c : Bool} {σ : (ℤ × ℤ) → Bool} :
    σ ∈ expArmEvent D e₀ k₁ k₂ z j c ↔
      (walkA D e₀ k₁ k₂ z j σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) = hexRev (z, j + 2) ∧
      HasPrimalWalk (D \ exploredFaces D (walkA D e₀ k₁ k₂ z j σ)) σ c
        {hexFace z j} (edgeFaces (bdryArc D e₀ k₂ (bdryOrbitLen D e₀))) := Iff.rfl

private theorem startEdge_eq (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (M : ℕ)
    (σ : (ℤ × ℤ) → Bool) :
    startEdge D e₀ M σ =
      if σ (hexLeft ((bdryNext D)^[M - 1] e₀)) = true then
        (bdryNext D)^[M - 1] e₀
      else hexRev ((bdryNext D)^[M - 1] e₀) := rfl

private theorem endEdge_eq (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (σ : (ℤ × ℤ) → Bool) :
    endEdge D e₀ σ =
      if σ (hexLeft ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀)) = true then
        (bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀
      else hexRev ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀) := rfl

private theorem exploreWalk_eq (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool)
    (σ : (ℤ × ℤ) → Bool) (stop : HexDirEdge → Bool) (e_start : HexDirEdge) :
    exploreWalk D β σ stop e_start =
      exploreWalkAux D β σ stop (inDomEdges D).card e_start := rfl

private theorem exploreWalkAux_zero_eq (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool)
    (σ : (ℤ × ℤ) → Bool) (stop : HexDirEdge → Bool) (e : HexDirEdge) :
    exploreWalkAux D β σ stop 0 e = [e] := rfl

private theorem exploreWalkAux_succ_eq (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool)
    (σ : (ℤ × ℤ) → Bool) (stop : HexDirEdge → Bool) (n : ℕ) (e : HexDirEdge) :
    exploreWalkAux D β σ stop (n + 1) e =
      if stop e || !invTgt D β σ e then [e]
      else e :: exploreWalkAux D β σ stop n (exploreNext D β σ e) := rfl

theorem walkA_eq_of_eqOn_exploredFaces {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ} {z : HexVertex} {j : Fin 3}
    {σ σ' : (ℤ × ℤ) → Bool}
    (heq : ∀ u ∈ exploredFaces D (walkA D e₀ k₁ k₂ z j σ), σ' u = σ u) :
    walkA D e₀ k₁ k₂ z j σ' = walkA D e₀ k₁ k₂ z j σ := by
  have heq_flip : ∀ u ∈ exploredFaces D (walkA D e₀ k₁ k₂ z j σ),
      flipConfig σ' u = flipConfig σ u := fun u hu ↦ by
    rw [flipConfig_apply, flipConfig_apply, heq u hu]
  set ek := (bdryNext D)^[k₁ - 1] e₀
  have hek_L : hexLeft ek ∈ D := (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₁ - 1))).1
  have hstart_mem : startEdge D e₀ k₁ (flipConfig σ) ∈ walkA D e₀ k₁ k₂ z j σ := by
    have h0 : (walkA D e₀ k₁ k₂ z j σ)[0]'(List.length_pos_iff.mpr
        (exploreWalkAux_ne_nil _ _ _ _ _ _)) = startEdge D e₀ k₁ (flipConfig σ) :=
      exploreWalkAux_getElem_zero _ _
    rw [← h0]; exact List.getElem_mem _
  have hp0_exp : hexLeft ek ∈ exploredFaces D (walkA D e₀ k₁ k₂ z j σ) := by
    rw [mem_exploredFaces_iff]
    refine ⟨⟨startEdge D e₀ k₁ (flipConfig σ), hstart_mem, ?_⟩, hek_L⟩
    rw [startEdge_eq]
    split_ifs
    · left; rfl
    · right; rw [hexRight_hexRev]
  have hstart_eq : startEdge D e₀ k₁ (flipConfig σ') = startEdge D e₀ k₁ (flipConfig σ) := by
    change (if flipConfig σ' (hexLeft ek) = true then ek else hexRev ek) =
      (if flipConfig σ (hexLeft ek) = true then ek else hexRev ek)
    rw [heq_flip _ hp0_exp]
  unfold walkA
  rw [exploreWalk_eq, exploreWalk_eq, hstart_eq]
  exact exploreWalkAux_eq_of_eqOn_exploredFaces heq_flip

theorem dependsOnlyOn_walkA_fiber {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (k₁ k₂ : ℕ) (z : HexVertex) (j : Fin 3) (W₀ : List HexDirEdge) :
    DependsOnlyOn (exploredFaces D W₀) {σ | walkA D e₀ k₁ k₂ z j σ = W₀} := by
  intro σ σ' heq
  constructor
  · intro hW
    simp only [Set.mem_ofPred_eq] at hW ⊢
    rw [← hW] at heq ⊢
    exact walkA_eq_of_eqOn_exploredFaces he₀ fun u hu ↦ (heq u hu).symm
  · intro hW
    simp only [Set.mem_ofPred_eq] at hW ⊢
    rw [← hW] at heq ⊢
    exact walkA_eq_of_eqOn_exploredFaces he₀ fun u hu ↦ heq u hu

/-- **Fiber Color-Switching Equality**: flipping the color of the third arm in the unexplored
complement preserves `critProb`. -/
theorem critProb_expArmEvent_true_eq_false {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (k₁ k₂ : ℕ) (z : HexVertex) (j : Fin 3) :
    critProb (expArmEvent D e₀ k₁ k₂ z j true) = critProb (expArmEvent D e₀ k₁ k₂ z j false) := by
  classical
  let extCfg : (D → Bool) → ((ℤ × ℤ) → Bool) := fun τ u ↦ if h : u ∈ D then τ ⟨u, h⟩ else false
  let I : Finset (List HexDirEdge) :=
    ((Finset.univ : Finset (D → Bool)).image (fun τ ↦ walkA D e₀ k₁ k₂ z j (extCfg τ))).filter
      (fun W ↦ W.getLast? = some (hexRev (z, j + 2)))
  let F : List HexDirEdge → Set ((ℤ × ℤ) → Bool) := fun W₀ ↦ {σ | walkA D e₀ k₁ k₂ z j σ = W₀}
  let E : Bool → List HexDirEdge → Set ((ℤ × ℤ) → Bool) := fun c W₀ ↦
    walkEvent (D \ exploredFaces D W₀) {hexFace z j}
      (edgeFaces (bdryArc D e₀ k₂ (bdryOrbitLen D e₀))) c
  have hEq : ∀ c : Bool, expArmEvent D e₀ k₁ k₂ z j c = ⋃ W₀ ∈ I, (F W₀ ∩ E c W₀) := by
    intro c
    ext σ
    simp only [mem_expArmEvent_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hlast, hwalk⟩
      refine ⟨walkA D e₀ k₁ k₂ z j σ, ?_, rfl, hwalk⟩
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨fun u ↦ σ u.val, Finset.mem_univ _, ?_⟩, ?_⟩
      · apply walkA_eq_of_eqOn_exploredFaces he₀
        intro u hu
        have huD : u ∈ D := (mem_exploredFaces_iff.mp hu).2
        simp only [extCfg, huD, ↓reduceDIte]
      · have hne : walkA D e₀ k₁ k₂ z j σ ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
        rw [List.getLast?_eq_some_getLast hne, hlast]
    · rintro ⟨W₀, hW₀, hEqW, hwalk⟩
      have hlast? : W₀.getLast? = some (hexRev (z, j + 2)) := (Finset.mem_filter.mp hW₀).2
      have hW_eq : walkA D e₀ k₁ k₂ z j σ = W₀ := hEqW
      have hlast : (walkA D e₀ k₁ k₂ z j σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) =
          hexRev (z, j + 2) := by
        have hne : walkA D e₀ k₁ k₂ z j σ ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
        have h1 : (walkA D e₀ k₁ k₂ z j σ).getLast? =
            some ((walkA D e₀ k₁ k₂ z j σ).getLast hne) := List.getLast?_eq_some_getLast hne
        have h2 : (walkA D e₀ k₁ k₂ z j σ).getLast? = some (hexRev (z, j + 2)) :=
          hW_eq ▸ hlast?
        exact Option.some.inj (h1.symm.trans h2)
      exact ⟨hlast, hW_eq ▸ hwalk⟩
  have hdisj : ∀ c : Bool,
      Set.PairwiseDisjoint (I : Set (List HexDirEdge)) (fun W₀ ↦ F W₀ ∩ E c W₀) := by
    intro c W₁ _ W₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hmeas : ∀ c : Bool, ∀ W₀ ∈ I, MeasurableSet (F W₀ ∩ E c W₀) := fun c W₀ _ ↦
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_walkA_fiber he₀ k₁ k₂ z j W₀)).inter
      (measurableSet_walkEvent _ _ _ _)
  rw [hEq true, hEq false,
    critProb_biUnion_finset I _ (hdisj true) (hmeas true),
    critProb_biUnion_finset I _ (hdisj false) (hmeas false)]
  refine Finset.sum_congr rfl fun W₀ _ ↦ ?_
  have hdisj_S : Disjoint (exploredFaces D W₀) (D \ exploredFaces D W₀) :=
    Finset.disjoint_sdiff
  rw [critProb_inter_eq_mul_of_disjoint hdisj_S
      (dependsOnlyOn_walkA_fiber he₀ k₁ k₂ z j W₀) (dependsOnlyOn_walkEvent _ _ _ _),
    critProb_inter_eq_mul_of_disjoint hdisj_S
      (dependsOnlyOn_walkA_fiber he₀ k₁ k₂ z j W₀) (dependsOnlyOn_walkEvent _ _ _ _),
    critProb_walkEvent_false]

end ExplorationColorSwitch

/-! ### Section 2: Prefix Property, Mixed-Arm Potential, and Exact Event Identifications -/

section EventIdentifications

private theorem exploreWalkAux_take_of_first_stop {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} :
    ∀ {n : ℕ} {e₀ : HexDirEdge} {i₀ : ℕ}
      (hi₀ : i₀ < (exploreWalkAux D β σ (fun _ ↦ false) n e₀).length),
      (∀ i (hi : i < i₀),
        stop ((exploreWalkAux D β σ (fun _ ↦ false) n e₀)[i]'(lt_trans hi hi₀)) = false) →
      stop ((exploreWalkAux D β σ (fun _ ↦ false) n e₀)[i₀]'hi₀) = true →
      exploreWalkAux D β σ stop n e₀ =
        (exploreWalkAux D β σ (fun _ ↦ false) n e₀).take (i₀ + 1)
  | 0, e₀, i₀, hi₀, _, _ => by
    rw [exploreWalkAux_zero_eq] at hi₀ ⊢
    simp only [List.length_singleton] at hi₀
    have : i₀ = 0 := by omega
    subst this; rfl
  | n + 1, e₀, i₀, hi₀, hprev, hstop => by
    cases hi₀_cases : i₀ with
    | zero =>
      subst hi₀_cases
      have h0 : (exploreWalkAux D β σ (fun _ ↦ false) (n + 1) e₀)[0]'hi₀ = e₀ :=
        exploreWalkAux_getElem_zero _ _
      rw [h0] at hstop
      have hdef_stop : exploreWalkAux D β σ stop (n + 1) e₀ = [e₀] := by
        rw [exploreWalkAux_succ_eq]
        simp only [hstop, Bool.true_or, ↓reduceIte]
      rw [hdef_stop, exploreWalkAux_succ_eq]
      cases !invTgt D β σ e₀ <;> simp
    | succ k =>
      subst hi₀_cases
      have h0 : stop e₀ = false := by
        have := hprev 0 (Nat.zero_lt_succ k)
        rwa [exploreWalkAux_getElem_zero] at this
      have hinv : invTgt D β σ e₀ = true := by
        by_contra hne
        have hfalse : invTgt D β σ e₀ = false := Bool.eq_false_iff.mpr hne
        have hdef : exploreWalkAux D β σ (fun _ ↦ false) (n + 1) e₀ = [e₀] := by
          rw [exploreWalkAux_succ_eq]
          simp only [hfalse, Bool.not_false, Bool.false_or, ↓reduceIte]
        rw [hdef, List.length_singleton] at hi₀
        omega
      have hdef_full : exploreWalkAux D β σ (fun _ ↦ false) (n + 1) e₀ =
          e₀ :: exploreWalkAux D β σ (fun _ ↦ false) n (exploreNext D β σ e₀) := by
        rw [exploreWalkAux_succ_eq]
        simp only [hinv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hdef_stop : exploreWalkAux D β σ stop (n + 1) e₀ =
          e₀ :: exploreWalkAux D β σ stop n (exploreNext D β σ e₀) := by
        rw [exploreWalkAux_succ_eq]
        simp only [h0, hinv, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hk_lt : k < (exploreWalkAux D β σ (fun _ ↦ false) n (exploreNext D β σ e₀)).length := by
        rw [hdef_full, List.length_cons] at hi₀; omega
      have hprev' : ∀ i (hi : i < k),
          stop ((exploreWalkAux D β σ (fun _ ↦ false) n (exploreNext D β σ e₀))[i]'
            (lt_trans hi hk_lt)) = false := fun i hi ↦ by
        have := hprev (i + 1) (Nat.succ_lt_succ hi)
        simpa only [hdef_full, List.getElem_cons_succ] using this
      have hstop' : stop ((exploreWalkAux D β σ (fun _ ↦ false) n
          (exploreNext D β σ e₀))[k]'hk_lt) = true := by
        simpa only [hdef_full, List.getElem_cons_succ] using hstop
      rw [hdef_stop, hdef_full, List.take_succ_cons,
        exploreWalkAux_take_of_first_stop hk_lt hprev' hstop']

/-- **Unified Forward Identification** (via the mixed-arm dual-cut potential `φ`): whenever there
exist a `false` simple path `w_A` (`f₁ → arcA`), a `true` simple path `w_B` (`arcB → f₂`), and a
color-`c` walk `w_C` (`f₀ → arcC`) disjoint from `w_A` and `w_B`, the configuration `σ` belongs to
`expArmEvent D e₀ k₁ k₂ z j c`. -/
private theorem mem_expArmEvent_of_three_arms {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3)
    {σ : (ℤ × ℤ) → Bool} {c : Bool}
    {r p q : ℕ} (hr : r < k₁) (hp1 : k₁ ≤ p) (hp2 : p < k₂) (hq1 : k₂ ≤ q)
    (hq2 : q < bdryOrbitLen D e₀)
    (w_A : SimpleGraph.triangularLatticeGraph.Walk (hexFace z (j + 1))
      (hexLeft ((bdryNext D)^[r] e₀)))
    (hwA_path : w_A.IsPath) (hwAσ : ∀ f ∈ w_A.support, f ∈ D ∧ σ f = false)
    (w_B : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[p] e₀))
      (hexFace z (j + 2)))
    (hwB_path : w_B.IsPath) (hwBσ : ∀ f ∈ w_B.support, f ∈ D ∧ σ f = true)
    (w_C : SimpleGraph.triangularLatticeGraph.Walk (hexFace z j) (hexLeft ((bdryNext D)^[q] e₀)))
    (hwCσ : ∀ f ∈ w_C.support, f ∈ D ∧ σ f = c)
    (hdisj_CA : ∀ f ∈ w_C.support, f ∉ w_A.support)
    (hdisj_CB : ∀ f ∈ w_C.support, f ∉ w_B.support) :
    σ ∈ expArmEvent D e₀ k₁ k₂ z j c := by
  let N := bdryOrbitLen D e₀
  have hN_eq : N = bdryOrbitLen D e₀ := rfl
  let ec := (bdryNext D)^[r] e₀
  let ea := (bdryNext D)^[p] e₀
  let e_tgt := hexRev (z, j + 2)
  have hrp : r < p := lt_of_lt_of_le hr hp1
  have hpN : p < N := lt_trans hp2 hc.k2_lt_N
  have hec_m : ec ∈ bdryEdges D := bdryNext_iterate_mem he₀ r
  have hea_m : ea ∈ bdryEdges D := bdryNext_iterate_mem he₀ p
  have hne_ca : ec ≠ ea := fun h ↦ by
    have := bdryOrbit_injOn he₀ (lt_trans hrp hpN) hpN h; omega
  have hj12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have hadj₁₂ : SimpleGraph.triangularLatticeGraph.Adj (hexFace z (j + 1)) (hexFace z (j + 2)) :=
    hexFace_adj_hexFace z hj12
  have hdisj_AB : ∀ f ∈ w_A.reverse.support, f ∉ w_B.reverse.support := fun f hfA hfB ↦ by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hfA hfB
    exact Bool.noConfusion ((hwAσ f hfA).2.symm.trans (hwBσ f hfB).2)
  let w_mix := w_A.reverse.append (SimpleGraph.Walk.cons hadj₁₂ w_B.reverse)
  have hw_mix_path : w_mix.IsPath :=
    isPath_append_cons_of_disjoint hadj₁₂ hwA_path.reverse hwB_path.reverse hdisj_AB
  have hw_mix_D : ∀ f ∈ w_mix.support, f ∈ D := fun f hf ↦ by
    dsimp only [w_mix] at hf
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
      SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_reverse,
      List.mem_append, List.mem_reverse, List.mem_reverse] at hf
    rcases hf with h1 | h2
    · exact (hwAσ f h1).1
    · exact (hwBσ f h2).1
  obtain ⟨φ, hφ0, hφ⟩ := exists_dualCutPotential hD he₀ hec_m hea_m hne_ca hw_mix_path hw_mix_D
  have hφ_bdry := dualCutPotential_bdry he₀ hrp hpN hw_mix_D hφ0 hφ
  let β := bdryBeta D e₀ k₁
  let σ' := flipConfig σ
  let e_s := startEdge D e₀ k₁ σ'
  let W_full := exploreWalkAux D β σ' (fun _ ↦ false) (inDomEdges D).card e_s
  have hW_len : W_full.length =
      (exploreWalkAux D β σ' (fun _ ↦ false) (inDomEdges D).card e_s).length := rfl
  have hW_ne : W_full ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
  have hW_pos : 0 < W_full.length := List.length_pos_iff.mpr hW_ne
  have he_s_in : e_s ∈ inDomEdges D := startEdge_mem_inDomEdges he₀ k₁ σ'
  have hM0 : 0 < k₁ := hc.k1_pos
  have hMN : k₁ < N := lt_trans hc.k1_lt_k2 hc.k2_lt_N
  have he_s_src : invSrc D β σ' e_s = false := invSrc_startEdge he₀ hM0 hMN σ'
  have he_s_tgt : invTgt D β σ' e_s = true := invTgt_startEdge he₀ hM0 hMN σ'
  -- Step 1: `φ (hexTarget W_full[0]) = 1`.
  have hφ_start : φ (hexTarget (W_full[0]'hW_pos)) = 1 := by
    have h0 : W_full[0]'hW_pos = e_s := exploreWalkAux_getElem_zero _ _
    rw [h0]
    dsimp only [e_s]
    rw [startEdge_eq]
    split_ifs with hσ'
    · rw [bdryNext_target_eq_source_succ, show k₁ - 1 + 1 = k₁ by omega]
      have hb := hφ_bdry k₁ (le_of_lt hMN)
      have hcond : r < k₁ ∧ k₁ ≤ p := ⟨hr, hp1⟩
      simpa [hcond] using hb
    · rw [hexTarget_hexRev]
      have hσ_true : σ (hexLeft ((bdryNext D)^[k₁ - 1] e₀)) = true := by
        simpa [σ', flipConfig_apply] using hσ'
      have hr_ne : r ≠ k₁ - 1 := by
        intro heq
        have hfalse := (hwAσ _ (SimpleGraph.Walk.end_mem_support w_A)).2
        rw [heq] at hfalse
        exact Bool.noConfusion (hfalse.symm.trans hσ_true)
      have hb := hφ_bdry (k₁ - 1) (by omega)
      have hcond : r < k₁ - 1 ∧ k₁ - 1 ≤ p := by omega
      simpa [hcond] using hb
  -- Step 2: `φ (hexTarget W_full.getLast) = 0`.
  have hφ_end : φ (hexTarget (W_full.getLast hW_ne)) = 0 := by
    have hterm := exploreWalk_terminated (D := D) (β := β) (σ := σ') (stop := fun _ ↦ false)
      he_s_in he_s_src
    have hinvF : invTgt D β σ' (W_full.getLast hW_ne) = false := by
      rcases hterm with h | h
      · exact absurd h (by decide)
      · exact h
    have hlen_gt1 : 1 < W_full.length := by
      by_contra hle
      have hlen1 : W_full.length = 1 := by omega
      have hlast0 : W_full.getLast hW_ne = e_s := by
        rw [List.getLast_eq_getElem hW_ne]
        have hidx0 : W_full.length - 1 = 0 := by omega
        simpa only [hidx0] using exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ')
          (stop := fun _ ↦ false) (inDomEdges D).card e_s
      rw [hlast0, he_s_tgt] at hinvF
      exact Bool.noConfusion hinvF
    have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ') (stop := fun _ ↦ false)
      (n := (inDomEdges D).card) (e := e_s) (i := W_full.length - 2) (by omega)
    have hlast_idx : W_full.length - 2 + 1 = W_full.length - 1 := by omega
    have hinvS : invSrc D β σ' (W_full.getLast hW_ne) = true := by
      have hlast_eq : W_full.getLast hW_ne =
          exploreNext D β σ' (W_full[W_full.length - 2]'(by omega)) := by
        rw [List.getLast_eq_getElem hW_ne]
        simpa only [hlast_idx] using hstep.2.2
      rw [hlast_eq]
      exact exploreNext_invSrc hstep.2.1
    have hlast_in : W_full.getLast hW_ne ∈ inDomEdges D :=
      exploreWalkAux_subset_inDomEdges he_s_in _ (List.getLast_mem hW_ne)
    have hlast_end : W_full.getLast hW_ne = endEdge D e₀ σ' :=
      eq_endEdge_of_invSrc_not_invTgt hD he₀ hM0 hMN hlast_in hinvS hinvF
    rw [hlast_end, endEdge_eq]
    split_ifs
    · rw [bdryNext_target_eq_source_succ, show bdryOrbitLen D e₀ - 1 + 1 = bdryOrbitLen D e₀ by
        have := hc.k2_lt_N; omega, (bdryOrbitLen_spec he₀).2.1]
      exact hφ0
    · rw [hexTarget_hexRev]
      have hb := hφ_bdry (N - 1) (by omega)
      have hnot : ¬ (r < N - 1 ∧ N - 1 ≤ p) := by omega
      simpa only [hnot, ↓reduceIte] using hb
  -- Step 3: For every `1 ≤ i < W_full.length`, if `W_full[i] ≠ e_tgt` then `dualCutPred = 0`.
  have hcut_zero : ∀ i (hi0 : 0 < i) (hi : i < W_full.length),
      W_full[i]'hi ≠ e_tgt → dualCutPred w_mix ec ea (W_full[i]'hi) = 0 := by
    intro i hi0 hi hne_tgt
    let e := W_full[i]'hi
    have he_mem : e ∈ W_full := List.getElem_mem hi
    have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ') (stop := fun _ ↦ false)
      (n := (inDomEdges D).card) (e := e_s) (i := i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    have he_src : invSrc D β σ' e = true := by
      have he_eq : e = exploreNext D β σ' (W_full[i - 1]'(by omega)) := by
        simpa only [e, hidx] using hstep.2.2
      rw [he_eq]; exact exploreNext_invSrc hstep.2.1
    have hLR := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ')
      (stop := fun _ ↦ false) (n := (inDomEdges D).card) he_s_tgt
    rw [dualCutPred_eq_zero_iff]
    rintro (h | h | h | h | h)
    · dsimp only [e] at he_src
      rw [h, invSrc_bdryEdge_iff he₀ hMN (lt_trans hr hMN)] at he_src
      omega
    · have he_rev : e = hexRev ec := by rw [← h, hexRev_hexRev]
      rw [he_rev, invSrc_rev_bdryEdge_iff he₀ hMN (lt_trans hr hMN)] at he_src
      have hσ_true : σ (hexLeft ec) = true := by simpa [σ', flipConfig_apply] using he_src.2
      exact Bool.noConfusion ((hwAσ _ (SimpleGraph.Walk.end_mem_support w_A)).2.symm.trans hσ_true)
    · dsimp only [e] at he_src
      rw [h, invSrc_bdryEdge_iff he₀ hMN hpN] at he_src
      have hσ_false : σ (hexLeft ea) = false := by simpa [σ', flipConfig_apply] using he_src.1
      exact Bool.noConfusion (hσ_false.symm.trans
        (hwBσ _ (SimpleGraph.Walk.start_mem_support w_B)).2)
    · have he_rev : e = hexRev ea := by rw [← h, hexRev_hexRev]
      rw [he_rev, invSrc_rev_bdryEdge_iff he₀ hMN hpN] at he_src
      have hmod : (p + 1) % N = p + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at he_src
      omega
    · have hL_in : hexLeft e ∈ D := hw_mix_D _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h)
      have hR_in : hexRight e ∈ D := hw_mix_D _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h)
      have hσL : σ (hexLeft e) = false := by
        have := hLR.1 (hexLeft e) (mem_leftFaces_iff.mpr ⟨⟨e, he_mem, rfl⟩, hL_in⟩)
        simpa [σ', flipConfig_apply] using this
      have hσR : σ (hexRight e) = true := by
        have := hLR.2 (hexRight e) (mem_rightFaces_iff.mpr ⟨⟨e, he_mem, rfl⟩, hR_in⟩)
        simpa [σ', flipConfig_apply] using this
      dsimp only [w_mix] at h
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.mem_append,
        List.mem_cons] at h
      rcases h with hA | hmid | hB
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hA
        have hR_A := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hA
        exact Bool.noConfusion ((hwAσ _ hR_A).2.symm.trans hσR)
      · have hset : ({hexLeft e, hexRight e} : Set (ℤ × ℤ)) =
            {hexLeft e_tgt, hexRight e_tgt} := by
          have he_tgt_L : hexLeft e_tgt = hexFace z (j + 1) := by
            rw [hexLeft_hexRev, hexRight_def]
            have : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
            rw [this]
          have he_tgt_R : hexRight e_tgt = hexFace z (j + 2) := by
            rw [hexRight_hexRev, hexLeft_def]
          rw [he_tgt_L, he_tgt_R]
          rw [Sym2.eq_iff] at hmid
          rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Set.pair_comm]
        rcases hexDirEdge_eq_or_rev_of_faces_eq hset with heq | hrev
        · exact hne_tgt heq
        · have he_L : hexLeft e = hexFace z (j + 2) := by
            rw [hrev, hexLeft_hexRev, hexRight_hexRev, hexLeft_def]
          rw [he_L] at hσL
          exact Bool.noConfusion (hσL.symm.trans (hwBσ _ (SimpleGraph.Walk.end_mem_support w_B)).2)
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hB
        have hL_B := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hB
        exact Bool.noConfusion (hσL.symm.trans (hwBσ _ hL_B).2)
  -- Step 4: `W_full` hits `e_tgt`, and before first hit `i₀`, `φ (hexTarget W_full[i]) = 1`.
  have hφ_const_before : ∀ k (hk : k < W_full.length),
      (∀ i (hi0 : 0 < i) (hik : i ≤ k), W_full[i]'(by omega) ≠ e_tgt) →
      φ (hexTarget (W_full[k]'hk)) = 1 := by
    intro k
    induction k with
    | zero => intro hk _; exact hφ_start
    | succ k ih =>
      intro hk hno
      have hprev := ih (by omega) (fun i hi0 hik ↦ hno i hi0 (by omega))
      have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ') (stop := fun _ ↦ false)
        (n := (inDomEdges D).card) (e := e_s) (i := k) hk
      have hsrc_eq : (W_full[k + 1]'hk).1 = hexTarget (W_full[k]'(by omega)) := by
        have := congrArg Prod.fst hstep.2.2
        rwa [exploreNext_src] at this
      have hin : W_full[k + 1]'hk ∈ inDomEdges D :=
        exploreWalkAux_subset_inDomEdges he_s_in _ (List.getElem_mem hk)
      have hcut := hcut_zero (k + 1) (Nat.zero_lt_succ k) hk
        (hno (k + 1) (Nat.zero_lt_succ k) le_rfl)
      have hψe := hφ _ hin
      rw [hcut, hsrc_eq, hprev] at hψe
      have := congrArg (· + (1 : ZMod 2)) hψe
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  have hex_tgt : ∃ i, ∃ hi : i < W_full.length, W_full[i]'hi = e_tgt := by
    by_contra hno
    push Not at hno
    have hlast_one := hφ_const_before (W_full.length - 1) (by omega)
      (fun i _ _ ↦ hno i (by omega))
    rw [← List.getLast_eq_getElem hW_ne, hφ_end] at hlast_one
    exact zero_ne_one hlast_one
  classical
  let i₀ := Nat.find hex_tgt
  obtain ⟨hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex_tgt
  have hi₀_pos : 0 < i₀ := by
    by_contra h0
    have hi0 : i₀ = 0 := by omega
    have h0_eq : e_s = e_tgt := by
      have h0W : W_full[0]'hW_pos = e_s := exploreWalkAux_getElem_zero _ _
      have hidx : W_full[0]'hW_pos = W_full[i₀]'hi₀_lt := by simp only [hi0]
      exact h0W.symm.trans (hidx.trans hi₀_eq)
    have he_tgt_R : hexRight e_tgt ∈ D := by
      rw [hexRight_hexRev, hexLeft_def]; exact hz (j + 2)
    have he_tgt_L : hexLeft e_tgt ∈ D := by
      rw [hexLeft_hexRev, hexRight_def]; exact hz (j + 2 + 2)
    dsimp only [e_s] at h0_eq
    rw [startEdge_eq] at h0_eq
    split_ifs at h0_eq
    · exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₁ - 1))).2 (h0_eq ▸ he_tgt_R)
    · rw [← h0_eq, hexLeft_hexRev] at he_tgt_L
      exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₁ - 1))).2 he_tgt_L
  have hno_before : ∀ i (hi : i < i₀), W_full[i]'(lt_trans hi hi₀_lt) ≠ e_tgt := fun i hi heq ↦
    Nat.find_min hex_tgt hi ⟨lt_trans hi hi₀_lt, heq⟩
  have hφ_before : ∀ i (hi : i < i₀), φ (hexTarget (W_full[i]'(lt_trans hi hi₀_lt))) = 1 :=
    fun i hi ↦ hφ_const_before i (lt_trans hi hi₀_lt) (fun s _ hsi ↦ hno_before s (by omega))
  -- Step 5: `W_full` does not hit `arcC` before `i₀`, so `walkA = W_full.take (i₀ + 1)`.
  have hno_arcC : ∀ i (hi : i < i₀), W_full[i]'(lt_trans hi hi₀_lt) ∉ bdryArc D e₀ k₂ N := by
    intro i hi hmemC
    rw [mem_bdryArc_iff] at hmemC
    obtain ⟨s, hs1, hs2, hseq⟩ := hmemC
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      have h0 : W_full[0]'hW_pos = e_s := exploreWalkAux_getElem_zero _ _
      rw [h0] at hseq
      dsimp only [e_s] at hseq
      rw [startEdge_eq] at hseq
      split_ifs at hseq
      · have := hc.k1_lt_k2
        have hMN' : k₁ < bdryOrbitLen D e₀ := hN_eq ▸ hMN
        have := bdryOrbit_injOn he₀ (Set.mem_Iio.mpr (hN_eq ▸ hs2))
          (Set.mem_Iio.mpr (by omega)) hseq
        omega
      · have hR := (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ s)).1
        rw [hseq, hexLeft_hexRev] at hR
        exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₁ - 1))).2 hR
    · have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ') (stop := fun _ ↦ false)
        (n := (inDomEdges D).card) (e := e_s) (i := i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      have hsrc1 : φ (W_full[i]'(lt_trans hi hi₀_lt)).1 = 1 := by
        have hsrc_eq : (W_full[i]'(lt_trans hi hi₀_lt)).1 =
            hexTarget (W_full[i - 1]'(by omega)) := by
          have := congrArg Prod.fst hstep.2.2
          rw [exploreNext_src] at this
          simpa only [hidx] using this
        rw [hsrc_eq]
        exact hφ_before (i - 1) (by omega)
      rw [← hseq] at hsrc1
      have hb := hφ_bdry s (le_of_lt hs2)
      have hnot : ¬ (r < s ∧ s ≤ p) := by omega
      simp only [hnot, ↓reduceIte] at hb
      rw [hb] at hsrc1
      exact zero_ne_one hsrc1
  have hwalkA_eq : walkA D e₀ k₁ k₂ z j σ = W_full.take (i₀ + 1) := by
    apply exploreWalkAux_take_of_first_stop hi₀_lt
    · intro i hi
      simp only [decide_eq_false_iff_not, not_or]
      exact ⟨hno_before i hi, hno_arcC i hi⟩
    · exact decide_eq_true (Or.inl hi₀_eq)
  -- Step 6: `walkA.getLast = e_tgt`, and every `e ∈ walkA` has `φ e.1 = 1 ∨ φ (hexTarget e) = 1`.
  have hlast_eq : (walkA D e₀ k₁ k₂ z j σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) = e_tgt := by
    have hne : walkA D e₀ k₁ k₂ z j σ ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
    have hlen : (walkA D e₀ k₁ k₂ z j σ).length = i₀ + 1 := by
      rw [hwalkA_eq, List.length_take]; omega
    rw [List.getLast_eq_getElem hne]
    have hidx : (walkA D e₀ k₁ k₂ z j σ).length - 1 = i₀ := by omega
    have h1 : (walkA D e₀ k₁ k₂ z j σ)[(walkA D e₀ k₁ k₂ z j σ).length - 1]'(by omega) =
        (walkA D e₀ k₁ k₂ z j σ)[i₀]'(by omega) := by
      simp only [hidx]
    rw [h1]
    simp only [hwalkA_eq, List.getElem_take]
    exact hi₀_eq
  have hwalkA_φ1 : ∀ e ∈ walkA D e₀ k₁ k₂ z j σ, φ e.1 = 1 ∨ φ (hexTarget e) = 1 := by
    intro e he
    rw [hwalkA_eq] at he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hk_le : k ≤ i₀ := by rw [List.length_take] at hk; omega
    rw [List.getElem_take]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Or.inr hφ_start
    · left
      have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ') (stop := fun _ ↦ false)
        (n := (inDomEdges D).card) (e := e_s) (i := k - 1) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      have hsrc_eq : (W_full[k]'(by omega)).1 = hexTarget (W_full[k - 1]'(by omega)) := by
        have := congrArg Prod.fst hstep.2.2
        rw [exploreNext_src] at this
        simpa only [hidx] using this
      rw [hsrc_eq]
      exact hφ_before (k - 1) (by omega)
  -- Step 7: `φ = 0` on all 6 vertices of each face of `w_C`, so `w_C` avoids `exploredFaces walkA`.
  have hφ_z : φ z = 0 := by
    have hor := oriented_crossing_of_append he₀ hrp hpN hw_mix_path hw_mix_D hφ0 hφ
      w_A.reverse hadj₁₂ w_B.reverse rfl (e := (z, j + 2))
      (by rw [hexRight_def]; dsimp only; have : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
          rw [this])
      (by rw [hexLeft_def])
    exact hor.1
  have hwC_disj_mix : ∀ f ∈ w_C.support, f ∉ w_mix.support := fun f hf hfmix ↦ by
    dsimp only [w_mix] at hfmix
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
      SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_reverse,
      List.mem_append, List.mem_reverse, List.mem_reverse] at hfmix
    rcases hfmix with hA | hB
    · exact hdisj_CA f hf hA
    · exact hdisj_CB f hf hB
  have hwC_φ0 : ∀ f ∈ w_C.support, ∀ i : Fin 6, φ (faceEdge f i).1 = 0 := by
    intro f hf i
    obtain ⟨iz, hiz⟩ := exists_faceEdge_of_hexLeft (e := (z, j)) (by rw [hexLeft_def])
    have hconst := dualCutPotential_const_on_disjoint_walk hec_m hea_m hφ
      (w_C.takeUntil f hf) (fun u hu ↦ (hwCσ u (SimpleGraph.Walk.support_takeUntil_subset_support
        w_C hf hu)).1)
      (fun u hu ↦ hwC_disj_mix u (SimpleGraph.Walk.support_takeUntil_subset_support w_C hf hu))
      iz i
    have hz_eq : (faceEdge (hexFace z j) iz).1 = z := by rw [hiz]
    rw [hz_eq, hφ_z] at hconst
    exact hconst.symm
  refine ⟨hlast_eq, hexFace z j, Finset.mem_singleton_self _, hexLeft ((bdryNext D)^[q] e₀),
    mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, rfl⟩, w_C, fun f hf ↦ ?_⟩
  refine ⟨Finset.mem_sdiff.mpr ⟨(hwCσ f hf).1, fun hexp ↦ ?_⟩, (hwCσ f hf).2⟩
  obtain ⟨⟨e, heW, hLR⟩, -⟩ := mem_exploredFaces_iff.mp hexp
  have hboth0 : φ e.1 = 0 ∧ φ (hexTarget e) = 0 := by
    rcases hLR with hL | hR
    · obtain ⟨i, hi⟩ := exists_faceEdge_of_hexLeft hL
      have h1 : φ e.1 = 0 := by rw [← hi]; exact hwC_φ0 f hf i
      have h2 : φ (hexTarget e) = 0 := by
        rw [← hi, hexTarget_faceEdge]; exact hwC_φ0 f hf (i + 1)
      exact ⟨h1, h2⟩
    · have hrevL : hexLeft (hexRev e) = f := by rw [hexLeft_hexRev, hR]
      obtain ⟨i, hi⟩ := exists_faceEdge_of_hexLeft hrevL
      have h1 : φ (hexTarget e) = 0 := by
        have hsrc : (hexRev e).1 = hexTarget e := rfl
        rw [← hsrc, ← hi]; exact hwC_φ0 f hf i
      have h2 : φ e.1 = 0 := by
        rw [← hexTarget_hexRev e, ← hi, hexTarget_faceEdge]; exact hwC_φ0 f hf (i + 1)
      exact ⟨h2, h1⟩
  rcases hwalkA_φ1 e heW with h1 | h2
  · exact zero_ne_one (hboth0.1.symm.trans h1)
  · exact zero_ne_one (hboth0.2.symm.trans h2)

/-- Extracting the `σ = true` walk in `rightFaces D walkA` from `edgeFaces arcB` to
`hexFace z (j + 2)` whenever `walkA` terminates at `hexRev (z, j + 2)`. -/
private theorem exists_true_walk_in_walkA_rightFaces {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z) (j : Fin 3)
    {σ : (ℤ × ℤ) → Bool}
    (hlast : (walkA D e₀ k₁ k₂ z j σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) =
      hexRev (z, j + 2)) :
    ∃ u ∈ edgeFaces (bdryArc D e₀ k₁ k₂),
      ∃ w : SimpleGraph.triangularLatticeGraph.Walk u (hexFace z (j + 2)),
        ∀ f ∈ w.support, f ∈ rightFaces D (walkA D e₀ k₁ k₂ z j σ) := by
  classical
  let N := bdryOrbitLen D e₀
  let β := bdryBeta D e₀ k₁
  let σ' := flipConfig σ
  let stop : HexDirEdge → Bool :=
    fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N)
  let e_s := startEdge D e₀ k₁ σ'
  let W := exploreWalkAux D β σ' stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ' stop (inDomEdges D).card e_s).length := rfl
  have hW_ne : W ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
  have hW_pos : 0 < W.length := List.length_pos_iff.mpr hW_ne
  let b := W.length - 1
  have hb : b < W.length := by omega
  have hWb : W[b]'hb = hexRev (z, j + 2) := by
    rw [← List.getLast_eq_getElem hW_ne]; exact hlast
  have hbR : hexRight (W[b]'hb) ∈ D := by
    rw [hWb, hexRight_hexRev, hexLeft_def]; exact hz (j + 2)
  have he_s_in : e_s ∈ inDomEdges D := startEdge_mem_inDomEdges he₀ k₁ σ'
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  let P : ℕ → Prop := fun a ↦
    a ≤ b ∧ ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ b), hexRight (W[i]'(by omega)) ∈ D
  have hexP : ∃ a, P a := ⟨b, le_rfl, fun i hi1 hi2 ↦ by
    have : i = b := le_antisymm hi2 hi1; subst this; exact hbR⟩
  let a := Nat.find hexP
  have ha : P a := Nat.find_spec hexP
  obtain ⟨w, hw⟩ := exists_walk_rightFaces (D := D) (β := β) (σ := σ') (stop := stop)
    (n := (inDomEdges D).card) (e_start := e_s) ha.1 hb ha.2
  have hWb_R : hexRight (W[b]'hb) = hexFace z (j + 2) := by
    rw [hWb, hexRight_hexRev, hexLeft_def]
  refine ⟨hexRight (W[a]'(by omega)), ?_, w.copy rfl hWb_R, fun f hf ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · have h0 : W[a]'(by omega) = e_s := by
        simp only [ha0]; exact exploreWalkAux_getElem_zero _ _
      rw [h0]
      have hR0 : hexRight e_s ∈ D := h0 ▸ ha.2 a le_rfl ha.1
      dsimp only [e_s] at hR0 ⊢
      rw [startEdge_eq] at hR0 ⊢
      split_ifs at hR0 ⊢ with hσ'
      · exfalso
        exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₁ - 1))).2 hR0
      · rw [hexRight_hexRev, hc.corner1]
        exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₁, le_rfl, hc.k1_lt_k2, rfl⟩, rfl⟩
    · have hnot : hexRight (W[a - 1]'(by omega)) ∉ D := fun hmem ↦
        Nat.find_min hexP (by omega : a - 1 < a) ⟨by omega, fun i hi1 hi2 ↦ by
          rcases (show i = a - 1 ∨ a ≤ i by omega) with rfl | hge
          · exact hmem
          · exact ha.2 i hge hi2⟩
      have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ') (stop := stop)
        (n := (inDomEdges D).card) (e := e_s) (i := a - 1) (by omega)
      have hWa_eq : W[a]'(by omega) = exploreNext D β σ' (W[a - 1]'(by omega)) := by
        have hidx : a - 1 + 1 = a := by omega
        simpa [hidx] using hstep.2.2
      have hL : hexLeft (W[a - 1]'(by omega)) ∈ D := by
        have hin := exploreWalkAux_subset_inDomEdges he_s_in _
          (List.getElem_mem (l := W) (n := a - 1) (by omega))
        rcases mem_inDomEdges_iff.mp hin with hL | hR
        · exact hL
        · exact absurd hR hnot
      have hbdry : W[a - 1]'(by omega) ∈ bdryEdges D := mem_bdryEdges_iff.mpr ⟨hL, hnot⟩
      obtain ⟨r, hrN, hreq⟩ := hsingle _ hbdry
      have hstop_prev : stop (W[a - 1]'(by omega)) = false := hstep.1
      have hnotC : W[a - 1]'(by omega) ∉ bdryArc D e₀ k₂ N := fun hC ↦ by
        have : stop (W[a - 1]'(by omega)) = true := decide_eq_true (Or.inr hC)
        exact Bool.noConfusion (hstop_prev.symm.trans this)
      have hr_lt2 : r < k₂ := by
        by_contra hge
        exact hnotC (mem_bdryArc_iff.mpr ⟨r, not_lt.mp hge, hrN, hreq⟩)
      have hr_ge : k₁ ≤ (r + 1) % N := by
        have ht := hstep.2.1
        rw [← hreq, invTgt_bdryEdge_iff he₀ (lt_trans hc.k1_lt_k2 hc.k2_lt_N) hrN] at ht
        exact ht.2
      have hr1_ge : k₁ ≤ r + 1 := by
        have hmod : (r + 1) % N = r + 1 := Nat.mod_eq_of_lt (lt_of_le_of_lt hr_lt2 hc.k2_lt_N)
        rwa [hmod] at hr_ge
      have hRa_eq : hexRight (W[a]'(by omega)) = hexLeft (bdryNext D ((bdryNext D)^[r] e₀)) := by
        rw [hWa_eq, ← hreq]
        exact hexRight_exploreNext_of_bdry (bdryNext_iterate_mem he₀ r)
          (by rw [hreq, ← hWa_eq]; exact ha.2 a le_rfl ha.1)
      rw [hRa_eq, ← Function.iterate_succ_apply' (bdryNext D) r e₀, show r.succ = r + 1 from rfl]
      rcases (show r + 1 < k₂ ∨ r + 1 = k₂ by omega) with hlt | heq
      · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨r + 1, hr1_ge, hlt, rfl⟩, rfl⟩
      · rw [heq, ← hc.corner2]
        exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₂ - 1, by have := hc.k1_lt_k2; omega,
          by have := hc.k1_lt_k2; omega, rfl⟩, rfl⟩
  · have hcp : f ∈ w.support := by simpa only [SimpleGraph.Walk.support_copy] using hf
    exact hw f hcp

/-- Exact identification `expArmEvent ... true = E_A(hexNeighbor z j) \ E_A(z)`. -/
theorem expArmEvent_true_eq_sepEvent_sdiff {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z)
    (j : Fin 3) :
    expArmEvent D e₀ k₁ k₂ z j true =
      sepEvent D e₀ k₁ k₂ (hexNeighbor z j) \ sepEvent D e₀ k₁ k₂ z := by
  let N := bdryOrbitLen D e₀
  ext σ
  constructor
  · intro hmem
    rw [mem_expArmEvent_iff] at hmem
    obtain ⟨hlast, uC, huC, vC, hvC, wC_raw, hwC_raw⟩ := hmem
    rw [Finset.mem_singleton] at huC; subst huC
    obtain ⟨eb, heb, hveb⟩ := mem_edgeFaces.mp hvC
    rw [mem_bdryArc_iff] at heb
    obtain ⟨q, hq1, hq2, rfl⟩ := heb
    let W := exploreWalk D (bdryBeta D e₀ k₁) (flipConfig σ)
      (fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (startEdge D e₀ k₁ (flipConfig σ))
    have hW_len : W.length = (exploreWalk D (bdryBeta D e₀ k₁) (flipConfig σ)
      (fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (startEdge D e₀ k₁ (flipConfig σ))).length := rfl
    have hW_ne : W ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
    have hW_pos : 0 < W.length := List.length_pos_iff.mpr hW_ne
    have hMN : k₁ < N := lt_trans hc.k1_lt_k2 hc.k2_lt_N
    have hLR := exploreWalkAux_left_true_right_false (D := D) (β := bdryBeta D e₀ k₁)
      (σ := flipConfig σ)
      (stop := fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k1_pos hMN (flipConfig σ))
    -- `leftFaces` gives a `σ = false` walk from `arcA` to `f₁` ⇒ `σ ∉ E_A(z)`.
    have hWb : W[W.length - 1]'(by omega) = hexRev (z, j + 2) := by
      rw [← List.getLast_eq_getElem hW_ne]; exact hlast
    have hWb_L : hexLeft (W[W.length - 1]'(by omega)) = hexFace z (j + 1) := by
      rw [hWb, hexLeft_hexRev, hexRight_def]
      have : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
      rw [this]
    obtain ⟨uA, huA, wA, hwA⟩ := exists_true_walk_in_leftFaces hD he₀ hc.k1_pos hMN hc.corner0
      (σ := flipConfig σ)
      (stop := fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (b := W.length - 1) (by omega) (hWb_L ▸ hz (j + 1))
    have hnot_z : σ ∉ sepEvent D e₀ k₁ k₂ z := by
      apply not_mem_sepEvent_of_false_walk_to_arcA hD he₀ hc (j := j + 1)
      refine ⟨hexFace z (j + 1), Finset.mem_singleton_self _, uA, huA,
        (wA.copy rfl hWb_L).reverse, fun f hf ↦ ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hf
      have hfL := hwA f hf
      have hσ' := hLR.1 f hfL
      exact ⟨(mem_leftFaces_iff.mp hfL).2, by simpa [flipConfig_apply] using hσ'⟩
    -- `rightFaces` gives a `σ = true` walk from `arcB` to `f₂`, disjoint from `wC_raw`.
    obtain ⟨uB, huB, wB_raw, hwB_raw⟩ :=
      exists_true_walk_in_walkA_rightFaces hD he₀ hc hz j hlast
    obtain ⟨ea, hea, huea⟩ := mem_edgeFaces.mp huB
    rw [mem_bdryArc_iff] at hea
    obtain ⟨p, hp1, hp2, rfl⟩ := hea
    set wB := (wB_raw.copy huea.symm rfl).toPath.val
    set wC := (wC_raw.copy rfl hveb.symm).toPath.val
    have hwB_path : wB.IsPath := (wB_raw.copy huea.symm rfl).toPath.property
    have hwC_path : wC.IsPath := (wC_raw.copy rfl hveb.symm).toPath.property
    have hwB_in : ∀ f ∈ wB.support, f ∈ rightFaces D W := fun f hf ↦ by
      have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
      rw [SimpleGraph.Walk.support_copy] at h1
      exact hwB_raw f h1
    have hwC_in : ∀ f ∈ wC.support, f ∈ D \ exploredFaces D W ∧ σ f = true := fun f hf ↦ by
      have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
      rw [SimpleGraph.Walk.support_copy] at h1
      exact hwC_raw f h1
    have hdisj_BC : ∀ f ∈ wB.support, f ∉ wC.support := fun f hfB hfC ↦
      (Finset.mem_sdiff.mp (hwC_in f hfC).1).2 (Finset.mem_union_right _ (hwB_in f hfB))
    have hj20 : j + 2 ≠ j := by fin_cases j <;> decide
    have hadj₂₀ : SimpleGraph.triangularLatticeGraph.Adj (hexFace z (j + 2)) (hexFace z j) :=
      hexFace_adj_hexFace z hj20
    set w := wB.append (SimpleGraph.Walk.cons hadj₂₀ wC)
    have hw_path : w.IsPath := isPath_append_cons_of_disjoint hadj₂₀ hwB_path hwC_path hdisj_BC
    have hwσ : ∀ f ∈ w.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
      dsimp only [w] at hf
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        List.mem_append] at hf
      rcases hf with h1 | h2
      · have hfR := hwB_in f h1
        have hσ' := hLR.2 f hfR
        exact ⟨(mem_rightFaces_iff.mp hfR).2, by simpa [flipConfig_apply] using hσ'⟩
      · exact ⟨(Finset.mem_sdiff.mp (hwC_in f h2).1).1, (hwC_in f h2).2⟩
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hw_path
      (fun f hf ↦ (hwσ f hf).1)
    have hor := oriented_crossing_of_append he₀ hpq hq2 hw_path (fun f hf ↦ (hwσ f hf).1)
      hψ0 hψ wB hadj₂₀ wC rfl (e := (z, j)) (by rw [hexRight_def]) (by rw [hexLeft_def])
    refine ⟨⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, w, hw_path, hwσ, ?_⟩, hnot_z⟩
    exact (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw_path (fun f hf ↦ (hwσ f hf).1)
      hψ0 hψ (hz.neighbor_mem_domVerts j)).mpr hor.2
  · rintro ⟨hmem_w, hnot_z⟩
    obtain ⟨uA, huA, vA, hvA, wA_raw, hwA_raw⟩ :=
      exists_false_walk_to_arcA_of_sep_sdiff hD he₀ hc hz j hmem_w hnot_z
    rw [Finset.mem_singleton] at huA; subst huA
    obtain ⟨ec, hec, hvec⟩ := mem_edgeFaces.mp hvA
    rw [mem_bdryArc_iff] at hec
    obtain ⟨r, _, hr, rfl⟩ := hec
    obtain ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩ := hmem_w
    rw [mem_bdryArc_iff] at hea heb
    obtain ⟨p, hp1, hp2, rfl⟩ := hea
    obtain ⟨q, hq1, hq2, rfl⟩ := heb
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
    have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hw hwD
    have hψw := (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ
      (hz.neighbor_mem_domVerts j)).mp hsep
    have hψz : ψ z = 0 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ψ z) with h0 | h1
      · exact h0
      · exact absurd ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
          _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, w, hw, hwσ,
          (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ
            hz.mem_domVerts).mpr h1⟩ hnot_z
    have hL : hexLeft (z, j) ∈ D := by rw [hexLeft_def]; exact hz j
    have hR : hexRight (z, j) ∈ D := by rw [hexRight_def]; exact hz (j + 2)
    obtain ⟨w₁, hadj, w₂, hw_eq⟩ := walk_splits_at_oriented_cut he₀ hpq hq2 hw hwD hψ0 hψ hL hR
      hψz (by simpa [hexTarget_def] using hψw)
    rw [hw_eq] at hw
    obtain ⟨hw₁, -, hdisj_w⟩ := isPath_split_append_cons hw
    have hw₁σ : ∀ f ∈ w₁.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
      apply hwσ; rw [hw_eq, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ hf
    have hw₂σ : ∀ f ∈ w₂.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
      apply hwσ; rw [hw_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        List.tail_cons]
      exact List.mem_append_right _ hf
    set wA := (wA_raw.copy rfl hvec.symm).toPath.val
    have hwA_path : wA.IsPath := (wA_raw.copy rfl hvec.symm).toPath.property
    have hwAσ : ∀ f ∈ wA.support, f ∈ D ∧ σ f = false := fun f hf ↦ by
      have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
      rw [SimpleGraph.Walk.support_copy] at h1
      exact hwA_raw f h1
    refine mem_expArmEvent_of_three_arms hD he₀ hc hz j hr hp1 hp2 hq1 hq2
      wA hwA_path hwAσ (w₁.copy rfl (hexRight_def (z, j)))
      (by simpa [SimpleGraph.Walk.isPath_def] using hw₁)
      (fun f hf ↦ by rw [SimpleGraph.Walk.support_copy] at hf; exact hw₁σ f hf)
      (w₂.copy (hexLeft_def (z, j)) rfl)
      (fun f hf ↦ by rw [SimpleGraph.Walk.support_copy] at hf; exact hw₂σ f hf)
      (fun f hfC hfA ↦ by
        rw [SimpleGraph.Walk.support_copy] at hfC
        exact Bool.noConfusion ((hw₂σ f hfC).2.symm.trans (hwAσ f hfA).2))
      (fun f hfC hfB ↦ by
        rw [SimpleGraph.Walk.support_copy] at hfC hfB
        exact hdisj_w f hfB hfC)

/-- Exact identification `expArmEvent ... false = flipConfig ⁻¹' (E_B(w_{j+1}) \ E_B(z))`. -/
theorem expArmEvent_false_eq_preimage_flipConfig_rot {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z)
    (j : Fin 3) :
    expArmEvent D e₀ k₁ k₂ z j false =
      flipConfig ⁻¹'
        (sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁)
            (hexNeighbor z (j + 1)) \
          sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z) := by
  let N := bdryOrbitLen D e₀
  let e₁ := (bdryNext D)^[k₁] e₀
  have he₁ : e₁ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hN₁ : bdryOrbitLen D e₁ = N := bdryOrbitLen_shift he₀ k₁
  have hc' := hc.rot he₀
  have h12 := hc.k1_lt_k2
  have h2N := hc.k2_lt_N
  have hshift : ∀ t, (bdryNext D)^[t] e₁ = (bdryNext D)^[t + k₁] e₀ := fun t ↦ by
    rw [← Function.iterate_add_apply]
  have hwrap : ∀ r, r < k₁ → (bdryNext D)^[N - k₁ + r] e₁ = (bdryNext D)^[r] e₀ := fun r hr ↦ by
    rw [hshift, show N - k₁ + r + k₁ = r + N by omega, Function.iterate_add_apply,
      (bdryOrbitLen_spec he₀).2.1]
  ext σ
  simp only [Set.mem_preimage, Set.mem_sdiff]
  constructor
  · intro hmem
    rw [mem_expArmEvent_iff] at hmem
    obtain ⟨hlast, uC, huC, vC, hvC, wC_raw, hwC_raw⟩ := hmem
    rw [Finset.mem_singleton] at huC; subst huC
    obtain ⟨eb, heb, hveb⟩ := mem_edgeFaces.mp hvC
    rw [mem_bdryArc_iff] at heb
    obtain ⟨q, hq1, hq2, rfl⟩ := heb
    let W := exploreWalk D (bdryBeta D e₀ k₁) (flipConfig σ)
      (fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (startEdge D e₀ k₁ (flipConfig σ))
    have hW_len : W.length = (exploreWalk D (bdryBeta D e₀ k₁) (flipConfig σ)
      (fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (startEdge D e₀ k₁ (flipConfig σ))).length := rfl
    have hW_ne : W ≠ [] := exploreWalkAux_ne_nil _ _ _ _ _ _
    have hW_pos : 0 < W.length := List.length_pos_iff.mpr hW_ne
    have hMN : k₁ < N := lt_trans h12 h2N
    have hLR := exploreWalkAux_left_true_right_false (D := D) (β := bdryBeta D e₀ k₁)
      (σ := flipConfig σ)
      (stop := fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k1_pos hMN (flipConfig σ))
    -- `rightFaces` gives a `σ = true` (i.e. `flipConfig σ = false`) walk from `arcB` to `f₂`.
    obtain ⟨uB, huB, wB_raw, hwB_raw⟩ :=
      exists_true_walk_in_walkA_rightFaces hD he₀ hc hz j hlast
    have hnot_z : flipConfig σ ∉ sepEvent D e₁ (k₂ - k₁) (N - k₁) z := by
      have hj11 : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
      apply not_mem_sepEvent_of_false_walk_to_arcA hD he₁ hc' (j := j + 1 + 1)
      rw [hj11, bdryArc_rot_A he₀ hc]
      refine ⟨hexFace z (j + 2), Finset.mem_singleton_self _, uB, huB, wB_raw.reverse,
        fun f hf ↦ ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hf
      have hfR := hwB_raw f hf
      exact ⟨(mem_rightFaces_iff.mp hfR).2, hLR.2 f hfR⟩
    -- `leftFaces` gives a `flipConfig σ = true` walk from `arcA = arcC'` to `f₁`, avoiding `wC`.
    have hWb : W[W.length - 1]'(by omega) = hexRev (z, j + 2) := by
      rw [← List.getLast_eq_getElem hW_ne]; exact hlast
    have hWb_L : hexLeft (W[W.length - 1]'(by omega)) = hexFace z (j + 1) := by
      rw [hWb, hexLeft_hexRev, hexRight_def]
      have : j + 2 + 2 = j + 1 := by fin_cases j <;> decide
      rw [this]
    obtain ⟨uA, huA, wA_raw, hwA_raw⟩ := exists_true_walk_in_leftFaces hD he₀ hc.k1_pos hMN
      hc.corner0 (σ := flipConfig σ)
      (stop := fun e ↦ decide (e = hexRev (z, j + 2) ∨ e ∈ bdryArc D e₀ k₂ N))
      (b := W.length - 1) (by omega) (hWb_L ▸ hz (j + 1))
    obtain ⟨ec, hec, huec⟩ := mem_edgeFaces.mp huA
    rw [mem_bdryArc_iff] at hec
    obtain ⟨r, _, hr, rfl⟩ := hec
    have hq_eq : hexLeft ((bdryNext D)^[q] e₀) = hexLeft ((bdryNext D)^[q - k₁] e₁) := by
      rw [hshift, show q - k₁ + k₁ = q by omega]
    have hr_eq : hexLeft ((bdryNext D)^[r] e₀) = hexLeft ((bdryNext D)^[N - k₁ + r] e₁) := by
      rw [hwrap r hr]
    set wC := (wC_raw.copy rfl (hveb.symm.trans hq_eq)).reverse.toPath.val
    set wA := (wA_raw.copy (huec.symm.trans hr_eq) hWb_L).reverse.toPath.val
    have hwC_path : wC.IsPath := (wC_raw.copy rfl (hveb.symm.trans hq_eq)).reverse.toPath.property
    have hwA_path : wA.IsPath := (wA_raw.copy (huec.symm.trans hr_eq) hWb_L).reverse.toPath.property
    have hwC_in : ∀ f ∈ wC.support, f ∈ D \ exploredFaces D W ∧ flipConfig σ f = true :=
      fun f hf ↦ by
        have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_copy] at h1
        exact ⟨(hwC_raw f h1).1, by simp [flipConfig_apply, (hwC_raw f h1).2]⟩
    have hwA_in : ∀ f ∈ wA.support, f ∈ leftFaces D W := fun f hf ↦ by
      have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_copy] at h1
      exact hwA_raw f h1
    have hdisj_CA : ∀ f ∈ wC.support, f ∉ wA.support := fun f hfC hfA ↦
      (Finset.mem_sdiff.mp (hwC_in f hfC).1).2 (Finset.mem_union_left _ (hwA_in f hfA))
    have hj01 : j ≠ j + 1 := by fin_cases j <;> decide
    have hadj₀₁ : SimpleGraph.triangularLatticeGraph.Adj (hexFace z j) (hexFace z (j + 1)) :=
      hexFace_adj_hexFace z hj01
    set w := wC.append (SimpleGraph.Walk.cons hadj₀₁ wA)
    have hw_path : w.IsPath := isPath_append_cons_of_disjoint hadj₀₁ hwC_path hwA_path hdisj_CA
    have hwσ' : ∀ f ∈ w.support, f ∈ D ∧ flipConfig σ f = true := fun f hf ↦ by
      dsimp only [w] at hf
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        List.mem_append] at hf
      rcases hf with h1 | h2
      · exact ⟨(Finset.mem_sdiff.mp (hwC_in f h1).1).1, (hwC_in f h1).2⟩
      · have hfL := hwA_in f h2
        exact ⟨(mem_leftFaces_iff.mp hfL).2, hLR.1 f hfL⟩
    have hpq' : q - k₁ < N - k₁ + r := by omega
    have hqN' : N - k₁ + r < bdryOrbitLen D e₁ := by rw [hN₁]; omega
    have hea'_m := bdryNext_iterate_mem he₁ (q - k₁)
    have heb'_m := bdryNext_iterate_mem he₁ (N - k₁ + r)
    have hne' : (bdryNext D)^[q - k₁] e₁ ≠ (bdryNext D)^[N - k₁ + r] e₁ := fun h ↦ by
      have := bdryOrbit_injOn he₁ (lt_trans hpq' hqN') hqN' h; omega
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₁ hea'_m heb'_m hne' hw_path
      (fun f hf ↦ (hwσ' f hf).1)
    have hor := oriented_crossing_of_append he₁ hpq' hqN' hw_path (fun f hf ↦ (hwσ' f hf).1)
      hψ0 hψ wC hadj₀₁ wA rfl (e := (z, j + 1))
      (by rw [hexRight_def]; dsimp only; have : j + 1 + 2 = j := by fin_cases j <;> decide
          rw [this])
      (by rw [hexLeft_def])
    refine ⟨⟨_, mem_bdryArc_iff.mpr ⟨q - k₁, by omega, by omega, rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨N - k₁ + r, by omega, hqN', rfl⟩, w, hw_path, hwσ', ?_⟩, hnot_z⟩
    exact (dualSep_iff_potential_eq_one hD he₁ hea'_m heb'_m hne' hw_path
      (fun f hf ↦ (hwσ' f hf).1) hψ0 hψ (hz.neighbor_mem_domVerts (j + 1))).mpr hor.2
  · rintro ⟨hmem_w, hnot_z⟩
    have hj11 : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
    have hj12 : j + 1 + 2 = j := by fin_cases j <;> decide
    obtain ⟨uB, huB, vB, hvB, wB_raw, hwB_raw⟩ :=
      exists_false_walk_to_arcA_of_sep_sdiff hD he₁ hc' hz (j + 1) hmem_w hnot_z
    rw [Finset.mem_singleton] at huB; subst huB
    rw [bdryArc_rot_A he₀ hc] at hvB
    obtain ⟨ea, hea, hvea⟩ := mem_edgeFaces.mp hvB
    rw [mem_bdryArc_iff] at hea
    obtain ⟨p, hp1, hp2, rfl⟩ := hea
    obtain ⟨eb', heb', ec', hec', w, hw, hwσ', hsep⟩ := hmem_w
    rw [mem_bdryArc_iff] at heb' hec'
    obtain ⟨q', hq'1, hq'2, rfl⟩ := heb'
    obtain ⟨r', hr'1, hr'2, rfl⟩ := hec'
    have hqr' : q' < r' := lt_of_lt_of_le hq'2 hr'1
    have heb'_m := bdryNext_iterate_mem he₁ q'
    have hec'_m := bdryNext_iterate_mem he₁ r'
    have hne' : (bdryNext D)^[q'] e₁ ≠ (bdryNext D)^[r'] e₁ := fun h ↦ by
      have := bdryOrbit_injOn he₁ (lt_trans hqr' hr'2) hr'2 h; omega
    have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ' f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₁ heb'_m hec'_m hne' hw hwD
    have hψw := (dualSep_iff_potential_eq_one hD he₁ heb'_m hec'_m hne' hw hwD hψ0 hψ
      (hz.neighbor_mem_domVerts (j + 1))).mp hsep
    have hψz : ψ z = 0 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ψ z) with h0 | h1
      · exact h0
      · exact absurd ⟨_, mem_bdryArc_iff.mpr ⟨q', hq'1, hq'2, rfl⟩,
          _, mem_bdryArc_iff.mpr ⟨r', hr'1, hr'2, rfl⟩, w, hw, hwσ',
          (dualSep_iff_potential_eq_one hD he₁ heb'_m hec'_m hne' hw hwD hψ0 hψ
            hz.mem_domVerts).mpr h1⟩ hnot_z
    have hL : hexLeft (z, j + 1) ∈ D := by rw [hexLeft_def]; exact hz (j + 1)
    have hR : hexRight (z, j + 1) ∈ D := by rw [hexRight_def]; exact hz (j + 1 + 2)
    obtain ⟨w₁, hadj, w₂, hw_eq⟩ := walk_splits_at_oriented_cut he₁ hqr' hr'2 hw hwD hψ0 hψ hL hR
      hψz (by simpa [hexTarget_def] using hψw)
    rw [hw_eq] at hw
    obtain ⟨-, hw₂, hdisj_w⟩ := isPath_split_append_cons hw
    have hw₁σ : ∀ f ∈ w₁.support, f ∈ D ∧ σ f = false := fun f hf ↦ by
      have h1 := hwσ' f (by
        rw [hw_eq, SimpleGraph.Walk.support_append]; exact List.mem_append_left _ hf)
      exact ⟨h1.1, by simpa [flipConfig_apply] using h1.2⟩
    have hw₂σ : ∀ f ∈ w₂.support, f ∈ D ∧ σ f = false := fun f hf ↦ by
      have h1 := hwσ' f (by
        rw [hw_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          List.tail_cons]; exact List.mem_append_right _ hf)
      exact ⟨h1.1, by simpa [flipConfig_apply] using h1.2⟩
    set r := r' - (N - k₁)
    set q := q' + k₁
    have hr_lt : r < k₁ := by rw [hN₁] at hr'2; omega
    have hq_ge : k₂ ≤ q := by omega
    have hq_lt : q < N := by omega
    have hr'_eq : hexLeft ((bdryNext D)^[r'] e₁) = hexLeft ((bdryNext D)^[r] e₀) := by
      have : r' = N - k₁ + r := by omega
      rw [this, hwrap r hr_lt]
    have hq'_eq : hexLeft ((bdryNext D)^[q'] e₁) = hexLeft ((bdryNext D)^[q] e₀) := by
      rw [hshift]
    set wB := (wB_raw.copy (by rw [hj11]) hvea.symm).reverse.toPath.val
    have hwB_path : wB.IsPath := (wB_raw.copy (by rw [hj11]) hvea.symm).reverse.toPath.property
    have hwBσ : ∀ f ∈ wB.support, f ∈ D ∧ σ f = true := fun f hf ↦ by
      have h1 := SimpleGraph.Walk.support_toPath_subset_support _ hf
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1
      exact ⟨(hwB_raw f h1).1, by simpa [flipConfig_apply] using (hwB_raw f h1).2⟩
    refine mem_expArmEvent_of_three_arms hD he₀ hc hz j hr_lt hp1 hp2 hq_ge hq_lt
      (w₂.copy (hexLeft_def (z, j + 1)) hr'_eq)
      (by simpa [SimpleGraph.Walk.isPath_def] using hw₂)
      (fun f hf ↦ by rw [SimpleGraph.Walk.support_copy] at hf; exact hw₂σ f hf)
      wB hwB_path hwBσ
      (w₁.copy hq'_eq (by rw [hexRight_def, hj12])).reverse
      (fun f hf ↦ by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_copy] at hf
        exact hw₁σ f hf)
      (fun f hfC hfA ↦ by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_copy] at hfC
        rw [SimpleGraph.Walk.support_copy] at hfA
        exact hdisj_w f hfC hfA)
      (fun f hfC hfB ↦ by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_copy] at hfC
        exact Bool.noConfusion ((hw₁σ f hfC).2.symm.trans (hwBσ f hfB).2))

/-- **Smirnov Color-Switching Identity**: at every interior hexagonal vertex `z` of a hexagonal
Jordan domain `D` with three convex arc corners, rotating the boundary arcs by one cyclic step
and the outgoing dual direction `j ↦ j + 1` preserves the critical Bernoulli(1/2) probability of
the separation difference event `E_A(hexNeighbor z j) \ E_A(z)`. -/
theorem critProb_sepEvent_sdiff_eq_rot {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {z : HexVertex} (hz : IsInteriorHexVertex D z)
    (j : Fin 3) :
    critProb (sepEvent D e₀ k₁ k₂ (hexNeighbor z j) \ sepEvent D e₀ k₁ k₂ z) =
    critProb (sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁)
        (hexNeighbor z (j + 1)) \
      sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z) := by
  have hmeas : MeasurableSet
      (sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁)
          (hexNeighbor z (j + 1)) \
        sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁) z) :=
    (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D _ _ _ _)).diff
      (measurableSet_of_dependsOnlyOn (dependsOnlyOn_sepEvent D _ _ _ _))
  rw [← expArmEvent_true_eq_sepEvent_sdiff hD he₀ hc hz j,
    critProb_expArmEvent_true_eq_false he₀ k₁ k₂ z j,
    expArmEvent_false_eq_preimage_flipConfig_rot hD he₀ hc hz j,
    critProb_preimage_flipConfig hmeas]

end EventIdentifications

end ProbabilityTheory
