module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Connected Planar Rotation Systems and Triangle-Free Face Incidence Bounds

Connects `SimpleGraph.PlanarRotation` (`CombinatorialWagner`) to `SimpleGraph.IsGraphRotation` and
`SimpleGraph.rotationGenus`, extends Wagner's planar rotation theorem across cut vertices to all
connected finite Wagner-planar (and topologically planar) simple graphs, proves triangle-free
degeneracy (`∃ v, G.degree v ≤ 3`), introduces `SimpleGraph.HasNoNormAdjFourCycle`, and
establishes planar face-incidence bounds and the Euler double-charge identity.

## Main declarations

* `SimpleGraph.PlanarRotation.isGraphRotation`, `SimpleGraph.PlanarRotation.rotationGenus_eq_zero`:
  every `PlanarRotation` yields a genus-`0` graph rotation system.
* `SimpleGraph.IsWagnerPlanar.exists_isGraphRotation_rotationGenus_zero`,
  `SimpleGraph.IsTopologicallyPlanar.exists_isGraphRotation_rotationGenus_zero`:
  connected finite Wagner-planar and topologically planar graphs with an edge admit genus-`0`
  graph rotation systems.
* `SimpleGraph.IsWagnerPlanar.exists_degree_le_three_of_cliqueFree`,
  `SimpleGraph.IsTopologicallyPlanar.exists_degree_le_three_of_cliqueFree`:
  nonempty finite triangle-free planar graphs have a vertex of degree at most `3`.
* `SimpleGraph.HasNoNormAdjFourCycle`, `SimpleGraph.hasNoNormAdjFourCycle_def`,
  `SimpleGraph.hasNoNormAdjFourCycle_iff`, `SimpleGraph.Iso.hasNoNormAdjFourCycle_iff`,
  `SimpleGraph.HasNoNormAdjFourCycle.induce`: absence of two `4`-cycles sharing a unique edge.
* `SimpleGraph.rotationFaceEdges`,
  `SimpleGraph.disjoint_faceEdges_of_fourFace`, `SimpleGraph.card_fourFace_darts_at_vertex_le`,
  `SimpleGraph.card_shared_edges_fourFace_fiveFace_le_one`,
  `SimpleGraph.sum_doubleVertexCharge_add_faceCharge_eq`:
  face-degree bounds, `4`-face edge disjointness, local `4`-face dart cap, `4`- and `5`-face
  shared-edge bound, and the planar double-charge Euler identity.
* `SimpleGraph.isGraphRotation_rotationGenus_zero_completeGraph_fin_four`,
  `SimpleGraph.hasNoNormAdjFourCycle_completeBipartiteGraph_fin_two_three`,
  `SimpleGraph.not_hasNoNormAdjFourCycle_hypercubeGraph_three`:
  concrete witnesses on $K_4$, $K_{2,3}$, and $Q_3$ (`hypercubeGraph 3`).

## References

* Huan Zhou, Xuding Zhu, *Multiple DP-coloring of planar graphs without 3-cycles and normally
  adjacent 4-cycles*, arXiv:2201.12028 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Connected Planar Rotation Theorem (Extending `CombinatorialWagner` to Cut Vertices) -/

section PlanarRotationBridge

private lemma dartRev_eq_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    dartRev G = dartSymmPerm G :=
  Equiv.ext fun d ↦ (dartRev_apply G d).trans (dartSymmPerm_apply G d).symm

/-- The rotation permutation `P.rot` of a `SimpleGraph.PlanarRotation` is a graph rotation system
(`SimpleGraph.IsGraphRotation`). -/
theorem PlanarRotation.isGraphRotation {V : Type*} {G : SimpleGraph V} (P : PlanarRotation G) :
    IsGraphRotation G P.rot := by
  rw [isGraphRotation_iff]
  exact fun d₁ d₂ ↦ ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, P.fst_rot_zpow], P.sameCycle_of_fst_eq d₁ d₂⟩

/-- On a connected finite simple graph with at least one dart, every `PlanarRotation` has
`rotationGenus` equal to `0`. -/
theorem PlanarRotation.rotationGenus_eq_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (hconn : G.Connected) (hd : Nonempty G.Dart) :
    rotationGenus G P.rot = 0 := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have horb :
      Nat.card (orbitRel.Quotient (Subgroup.closure {P.rot, dartSymmPerm G}) G.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one _ G.Dart _ _ hd
      (isPretransitive_closure_of_connected hconn P.isGraphRotation)
  have hχ : dartEulerChar P.rot (dartSymmPerm G) = 2 := by
    rw [dartEulerChar_eq_sum_sub_card, ← dartRev_eq_dartSymmPerm G, ← Nat.card_eq_fintype_card]
    have := P.euler_eq_two; omega
  have htwo := two_mul_rotationGenus G P.rot; rw [horb, hχ] at htwo; omega

end PlanarRotationBridge

section CutVertexGluing

private lemma exists_isGraphRotation_of_card_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V ≤ 2) (hconn : G.Connected) (hd : Nonempty G.Dart) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0 := by
  classical
  cases nonempty_fintype V; obtain ⟨d₀⟩ := hd
  have hpair : ({d₀.fst, d₀.snd} : Finset V) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle : ({d₀.fst, d₀.snd} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair d₀.fst_ne_snd, ← Nat.card_eq_fintype_card] at hle ⊢; omega
  have hd_mem : ∀ d : G.Dart, d = d₀ ∨ d = d₀.symm := fun d ↦ by
    have h1 : d.fst ∈ ({d₀.fst, d₀.snd} : Finset V) := hpair ▸ Finset.mem_univ _
    have h2 : d.snd ∈ ({d₀.fst, d₀.snd} : Finset V) := hpair ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with hf | hf <;> rcases h2 with hs | hs
    · exact (d.fst_ne_snd (hf.trans hs.symm)).elim
    · exact Or.inl (Dart.ext _ _ (Prod.ext hf hs))
    · exact Or.inr (Dart.ext _ _ (Prod.ext hf hs))
    · exact (d.fst_ne_snd (hf.trans hs.symm)).elim
  have hrot : IsGraphRotation G (1 : Perm G.Dart) := by
    rw [isGraphRotation_iff]; intro d₁ d₂; rw [sameCycle_one]
    refine ⟨fun h ↦ h ▸ rfl, fun hfst ↦ ?_⟩
    rcases hd_mem d₁ with rfl | rfl <;> rcases hd_mem d₂ with rfl | rfl <;>
      first | rfl | exact (Dart.fst_ne_snd _ hfst).elim
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have horb : Nat.card (orbitRel.Quotient
      (Subgroup.closure {(1 : Perm G.Dart), dartSymmPerm G}) G.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one _ G.Dart _ _ ⟨d₀⟩
      (isPretransitive_closure_of_connected hconn hrot)
  have hcardD : Nat.card G.Dart = 2 := by
    rw [Nat.card_congr (show G.Dart ≃ Bool from
      { toFun := fun d ↦ if d = d₀ then false else true
        invFun := fun | false => d₀ | true => d₀.symm
        left_inv := fun d ↦ by rcases hd_mem d with rfl | rfl <;> simp [Dart.symm_ne]
        right_inv := fun | false => by simp | true => by simp [Dart.symm_ne] }),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have hpm := (isPerfectMatching_dartSymmPerm G).two_mul_orbitCount
  have hχ : dartEulerChar (1 : Perm G.Dart) (dartSymmPerm G) = 2 := by
    rw [dartEulerChar_one_left]; omega
  have htwo := two_mul_rotationGenus G (1 : Perm G.Dart)
  rw [horb, hχ] at htwo; exact ⟨1, hrot, by omega⟩

private lemma connected_induce_of_closed {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {c v₀ : V} {S : Set V} (hc : c ∈ S) (hv₀ : v₀ ∉ S)
    (hclosed : ∀ x ∈ S, x ≠ c → ∀ y : V, G.Adj x y → y ∈ S) : (G.induce S).Connected := by
  have hwalk : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ S), v ∉ S →
      (G.induce S).Reachable ⟨u, hu⟩ ⟨c, hc⟩ := by
    intro u v p; induction p with
    | nil => intro hu hv; exact (hv hu).elim
    | @cons u w v hadj q ih =>
      intro hu hv; by_cases huc : u = c
      · subst huc; exact .refl _
      · have hw := hclosed u hu huc w hadj
        exact (Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨w, hw⟩ from hadj)).trans (ih hw hv)
  have hreach_c : ∀ x : S, (G.induce S).Reachable x ⟨c, hc⟩ := fun ⟨x, hx⟩ ↦
    let ⟨p⟩ := hconn.preconnected x v₀; hwalk p hx hv₀
  exact { preconnected := fun x y ↦ (hreach_c x).trans (hreach_c y).symm, nonempty := ⟨⟨c, hc⟩⟩ }

private lemma dartEulerChar_eq_two_of_rotationGenus_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.Dart] {ρ : Perm G.Dart} (hconn : G.Connected)
    (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ) (hg : rotationGenus G ρ = 0) :
    dartEulerChar ρ (dartSymmPerm G) = 2 := by
  have horb : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one _ G.Dart _ _ hd
      (isPretransitive_closure_of_connected hconn hρ)
  have htwo := two_mul_rotationGenus G ρ; rw [hg, horb] at htwo; omega

private lemma glue_rotation_at_cut {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hd : Nonempty G.Dart) {c : V} {S₁ S₂ : Set V}
    (hS₁₂ : ∀ x : V, x ∈ S₁ → x ∈ S₂ → x = c)
    (e : G.Dart ≃ (G.induce S₁).Dart ⊕ (G.induce S₂).Dart)
    (he_inl : ∀ d₁ : (G.induce S₁).Dart, (e.symm (Sum.inl d₁)).fst = d₁.fst.val)
    (he_inr : ∀ d₂ : (G.induce S₂).Dart, (e.symm (Sum.inr d₂)).fst = d₂.fst.val)
    (he_α : e.symm.permCongr (Perm.sumCongr (dartSymmPerm (G.induce S₁))
      (dartSymmPerm (G.induce S₂))) = dartSymmPerm G)
    (hconn₁ : (G.induce S₁).Connected) (hconn₂ : (G.induce S₂).Connected)
    {d₁ : (G.induce S₁).Dart} (hd₁ : d₁.fst.val =
        c) {d₂ : (G.induce S₂).Dart} (hd₂ : d₂.fst.val = c)
    {ρ₁ : Perm (G.induce S₁).Dart} (hrot₁ : IsGraphRotation (G.induce S₁) ρ₁)
    (hg₁ : rotationGenus (G.induce S₁) ρ₁ = 0)
    {ρ₂ : Perm (G.induce S₂).Dart} (hrot₂ : IsGraphRotation (G.induce S₂) ρ₂)
    (hg₂ : rotationGenus (G.induce S₂) ρ₂ = 0) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0 := by
  classical
  let σ := Perm.sumCongr ρ₁ ρ₂; let ρ₀ := Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * σ
  let ρ := e.symm.permCongr ρ₀
  have _ : Finite (G.induce S₁).Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (G.induce S₂).Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype (G.induce S₁).Dart := Fintype.ofFinite _
  let _ : Fintype (G.induce S₂).Dart := Fintype.ofFinite _
  let _ : Fintype G.Dart := Fintype.ofFinite _
  have hc_sum : ∀ x, (σ.SameCycle x (Sum.inl d₁) ∨ σ.SameCycle x (Sum.inr d₂)) ↔
      (e.symm x).fst = c := by
    rintro (a | b)
    · simp only [σ, Perm.sameCycle_sumCongr_inl, Perm.not_sameCycle_sumCongr_inl_inr, or_false,
        he_inl]
      exact ⟨fun h ↦ (congrArg Subtype.val ((hrot₁ a d₁).mp h)).trans hd₁,
        fun h ↦ (hrot₁ a d₁).mpr (Subtype.ext (h.trans hd₁.symm))⟩
    · have hnot : ¬ σ.SameCycle (Sum.inr b) (Sum.inl d₁) :=
        fun h ↦ Perm.not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ d₁ b h.symm
      simp only [σ, hnot, Perm.sameCycle_sumCongr_inr, false_or, he_inr]
      exact ⟨fun h ↦ (congrArg Subtype.val ((hrot₂ b d₂).mp h)).trans hd₂,
        fun h ↦ (hrot₂ b d₂).mpr (Subtype.ext (h.trans hd₂.symm))⟩
  have hjoin : ρ₀.SameCycle (Sum.inl d₁) (Sum.inr d₂) :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (σ.injective.mem_periodicPts (Sum.inr d₂))
      (Perm.not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ d₁ d₂)
  have hrot : IsGraphRotation G ρ := by
    rw [isGraphRotation_iff]; intro x₁ x₂
    obtain ⟨y₁, rfl⟩ := e.symm.surjective x₁; obtain ⟨y₂, rfl⟩ := e.symm.surjective x₂
    rw [Perm.sameCycle_permCongr]; refine ⟨fun hsc ↦ ?_, fun hfst ↦ ?_⟩
    · rcases hsc.sameCycle_or_of_swap_mul with hσ | ⟨h1, h2⟩
      · rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
        · rw [he_inl, he_inl]
          exact congrArg Subtype.val ((hrot₁ a₁ a₂).mp (Perm.sameCycle_sumCongr_inl.mp hσ))
        · exact (Perm.not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ a₁ b₂ hσ).elim
        · exact (Perm.not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ a₂ b₁ hσ.symm).elim
        · rw [he_inr, he_inr]
          exact congrArg Subtype.val ((hrot₂ b₁ b₂).mp (Perm.sameCycle_sumCongr_inr.mp hσ))
      · exact ((hc_sum y₁).mp h1).trans ((hc_sum y₂).mp h2).symm
    · by_cases hyc : (e.symm y₁).fst = c
      · have hto : ∀ z, (e.symm z).fst = c → ρ₀.SameCycle z (Sum.inl d₁) := fun z hz ↦ by
          rcases (hc_sum z).mpr hz with h | h
          · exact hjoin.swap_mul_of_sameCycle h
          · exact (hjoin.swap_mul_of_sameCycle h).trans hjoin.symm
        exact (hto y₁ hyc).trans (hto y₂ (hfst.symm.trans hyc)).symm
      · rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
        · exact hjoin.swap_mul_of_sameCycle (Perm.sameCycle_sumCongr_inl.mpr
            ((hrot₁ a₁ a₂).mpr (Subtype.ext ((he_inl a₁).symm.trans (hfst.trans (he_inl a₂))))))
        · exact (hyc (hS₁₂ _ (he_inl a₁ ▸ a₁.fst.property)
            (hfst ▸ he_inr b₂ ▸ b₂.fst.property))).elim
        · exact (hyc (hS₁₂ _ (hfst ▸ he_inl a₂ ▸ a₂.fst.property)
            (he_inr b₁ ▸ b₁.fst.property))).elim
        · exact hjoin.swap_mul_of_sameCycle (Perm.sameCycle_sumCongr_inr.mpr
            ((hrot₂ b₁ b₂).mpr (Subtype.ext ((he_inr b₁).symm.trans (hfst.trans (he_inr b₂))))))
  let α₀ := Perm.sumCongr (dartSymmPerm (G.induce S₁)) (dartSymmPerm (G.induce S₂))
  have hE : involutionEdgeCount α₀ = involutionEdgeCount (dartSymmPerm (G.induce S₁)) +
      involutionEdgeCount (dartSymmPerm (G.induce S₂)) := by
    have h1 := involutionEdgeCount_add_orbitCount (dartSymmPerm (G.induce S₁))
    have h2 := involutionEdgeCount_add_orbitCount (dartSymmPerm (G.induce S₂))
    have h0 := involutionEdgeCount_add_orbitCount α₀
    have horb0 : orbitCount α₀ =
        orbitCount (dartSymmPerm (G.induce S₁)) + orbitCount (dartSymmPerm (G.induce S₂)) :=
      Perm.orbitCount_sumCongr _ _
    have hcard0 : Fintype.card ((G.induce S₁).Dart ⊕ (G.induce S₂).Dart) =
        Fintype.card (G.induce S₁).Dart + Fintype.card (G.induce S₂).Dart := Fintype.card_sum
    omega
  have hα₀_swap : α₀ * ρ₀ = Equiv.swap (α₀ (Sum.inl d₁)) (α₀ (Sum.inr d₂)) * (α₀ * σ) := by
    ext y; change α₀ (Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (σ y)) =
      Equiv.swap (α₀ (Sum.inl d₁)) (α₀ (Sum.inr d₂)) (α₀ (σ y))
    by_cases hy1 : σ y = Sum.inl d₁
    · rw [hy1, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hy2 : σ y = Sum.inr d₂
      · rw [hy2, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hy1 (α₀.injective h)) (fun h ↦ hy2 (α₀.injective h))]
  have hV : orbitCount ρ₀ + 1 = orbitCount ρ₁ + orbitCount ρ₂ := by
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
      (Perm.not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ d₁ d₂)
    rwa [Perm.orbitCount_sumCongr] at h
  have hF : orbitCount (α₀ * ρ₀) + 1 = orbitCount (dartSymmPerm (G.induce S₁) * ρ₁) +
      orbitCount (dartSymmPerm (G.induce S₂) * ρ₂) := by
    have hmul : α₀ * σ =
        Perm.sumCongr (dartSymmPerm (G.induce S₁) * ρ₁) (dartSymmPerm (G.induce S₂) * ρ₂) :=
      Equiv.ext fun x ↦ by cases x <;> rfl
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle (by
      rw [hmul]; exact Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _ :
      ¬ (α₀ * σ).SameCycle (α₀ (Sum.inl d₁)) (α₀ (Sum.inr d₂)))
    rwa [← hα₀_swap, hmul, Perm.orbitCount_sumCongr] at h
  have hχ₁ := dartEulerChar_eq_two_of_rotationGenus_zero hconn₁ ⟨d₁⟩ hrot₁ hg₁
  have hχ₂ := dartEulerChar_eq_two_of_rotationGenus_zero hconn₂ ⟨d₂⟩ hrot₂ hg₂
  have hχ : dartEulerChar ρ (dartSymmPerm G) = 2 := by
    rw [← he_α, dartEulerChar_permCongr, dartEulerChar_def]
    change (orbitCount ρ₀ : ℤ) - involutionEdgeCount α₀ + orbitCount (α₀ * ρ₀) = 2
    rw [hE]; rw [dartEulerChar_def] at hχ₁ hχ₂; omega
  have horb_G :
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one _ G.Dart _ _ hd
      (isPretransitive_closure_of_connected hconn hrot)
  have htwo := two_mul_rotationGenus G ρ; rw [horb_G, hχ] at htwo; exact ⟨ρ, hrot, by omega⟩

private lemma exists_isGraphRotation_rotationGenus_zero_aux.{u} (n : ℕ) :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsWagnerPlanar → G.Connected → Nonempty G.Dart →
      ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hW hconn hd
    classical
    cases nonempty_fintype V
    by_cases hn2 : n ≤ 2
    · exact exists_isGraphRotation_of_card_le_two (hcard ▸ hn2) hconn hd
    by_cases h2 : G.IsVertexConnected 2
    · obtain ⟨P⟩ := hW.hasPlanarRotation_of_isVertexConnected_two h2
      exact ⟨P.rot, P.isGraphRotation, P.rotationGenus_eq_zero hconn hd⟩
    have hcard3 : 3 ≤ ENat.card V := by
      rw [ENat.card_eq_coe_natCard, hcard]; exact_mod_cast (by omega : 3 ≤ n)
    obtain ⟨c, hc_cut⟩ : ∃ c : V, G.IsCutVertex c := by
      by_contra hnone; push Not at hnone
      exact h2 (isVertexConnected_two_iff.mpr ⟨hcard3, hconn, hnone⟩)
    obtain ⟨a₀, b₀, hac, hbc, _, hall⟩ :=
      isCutVertex_iff_exists_forall_walk_mem_support.mp hc_cut
    have hnr : ¬ (G.induce ({c}ᶜ : Set V)).Reachable ⟨a₀, hac⟩ ⟨b₀, hbc⟩ := fun hr ↦ by
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp hr; exact hp c (hall p) rfl
    let A : Set V := {x : V | ∃ hx : x ∈ ({c}ᶜ : Set V),
      (G.induce ({c}ᶜ : Set V)).Reachable ⟨a₀, hac⟩ ⟨x, hx⟩}
    let S₁ : Set V := insert c A; let S₂ : Set V := insert c (({c}ᶜ : Set V) \ A)
    have ha₀A : a₀ ∈ A := ⟨hac, .refl _⟩
    have hb₀B : b₀ ∈ ({c}ᶜ : Set V) \ A := ⟨hbc, fun ⟨_, hr⟩ ↦ hnr hr⟩
    have hA_cl : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ≠ c → y ∈ A := fun x ⟨hx, hr⟩ y hadj hyc ↦
      ⟨hyc, hr.trans (Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hyc⟩
        from hadj))⟩
    have hS₁_cl : ∀ x ∈ S₁, x ≠ c → ∀ y : V, G.Adj x y → y ∈ S₁ := fun x hxS hxc y hadj ↦
      if hyc : y = c then hyc ▸ Set.mem_insert c A
      else Set.mem_insert_of_mem c (hA_cl x (hxS.resolve_left hxc) y hadj hyc)
    have hS₂_cl : ∀ x ∈ S₂, x ≠ c → ∀ y : V, G.Adj x y → y ∈ S₂ := fun x hxS hxc y hadj ↦
      if hyc : y = c then hyc ▸ Set.mem_insert c _
      else Set.mem_insert_of_mem c ⟨hyc, fun hyA ↦
        (hxS.resolve_left hxc).2 (hA_cl y hyA x hadj.symm (hxS.resolve_left hxc).1)⟩
    have ha₀_nS₂ : a₀ ∉ S₂ := fun h ↦ h.elim hac fun hB ↦ hB.2 ha₀A
    have hb₀_nS₁ : b₀ ∉ S₁ := fun h ↦ h.elim hbc hb₀B.2
    have hlt : ∀ {S : Set V} {v : V}, v ∉ S → Nat.card S < n := fun {S v} hv ↦ by
      rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦
        hv (Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2⟩)
    have hconn₁ := connected_induce_of_closed hconn (Set.mem_insert c A) hb₀_nS₁ hS₁_cl
    have hconn₂ := connected_induce_of_closed hconn (Set.mem_insert c _) ha₀_nS₂ hS₂_cl
    have hex_d : ∀ {S : Set V} (hS : (G.induce S).Connected) (x y : S), x ≠ y →
        ∃ d : (G.induce S).Dart, d.fst = x := fun hS x y hxy ↦ by
      obtain ⟨p⟩ := hS.preconnected x y
      cases p with | nil => exact (hxy rfl).elim | @cons _ w _ h _ => exact ⟨⟨(x, w), h⟩, rfl⟩
    obtain ⟨d₁, hd₁⟩ := hex_d hconn₁ ⟨c, Set.mem_insert c A⟩ ⟨a₀, Set.mem_insert_of_mem c ha₀A⟩
      (fun h ↦ hac (congrArg Subtype.val h).symm)
    obtain ⟨d₂, hd₂⟩ := hex_d hconn₂ ⟨c, Set.mem_insert c _⟩ ⟨b₀, Set.mem_insert_of_mem c hb₀B⟩
      (fun h ↦ hbc (congrArg Subtype.val h).symm)
    obtain ⟨ρ₁, hrot₁, hg₁⟩ := ih _ (hlt hb₀_nS₁) rfl
      (hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h))
      hconn₁ ⟨d₁⟩
    obtain ⟨ρ₂, hrot₂, hg₂⟩ := ih _ (hlt ha₀_nS₂) rfl
      (hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h))
      hconn₂ ⟨d₂⟩
    have hS₁₂ : ∀ x : V, x ∈ S₁ → x ∈ S₂ → x = c := fun x h1 h2 ↦
      h1.elim id fun hxA ↦ h2.elim id fun hxB ↦ (hxB.2 hxA).elim
    have hnotS₁_S₂ : ∀ d : G.Dart, ¬ (d.fst ∈ S₁ ∧ d.snd ∈ S₁) → d.fst ∈ S₂ ∧ d.snd ∈ S₂ := by
      intro d hnot
      have hS₂_of : ∀ x : V, x ∉ S₁ → x ∈ S₂ := fun x hx ↦
        Set.mem_insert_of_mem c ⟨fun hxc ↦ hx (hxc ▸ Set.mem_insert c A),
          fun hxA ↦ hx (Set.mem_insert_of_mem c hxA)⟩
      by_cases hf : d.fst ∈ S₁
      · have hs : d.snd ∉ S₁ := fun hs ↦ hnot ⟨hf, hs⟩
        have hfc : d.fst = c := by by_contra hne; exact hs (hS₁_cl d.fst hf hne d.snd d.adj)
        exact ⟨hfc ▸ Set.mem_insert c _, hS₂_of d.snd hs⟩
      · have hf₂ := hS₂_of d.fst hf
        exact ⟨hf₂, hS₂_cl d.fst hf₂ (fun h ↦ hf (h ▸ Set.mem_insert c A)) d.snd d.adj⟩
    let e : G.Dart ≃ (G.induce S₁).Dart ⊕ (G.induce S₂).Dart :=
      { toFun := fun d ↦
          if h : d.fst ∈ S₁ ∧ d.snd ∈ S₁ then Sum.inl ⟨(⟨d.fst, h.1⟩, ⟨d.snd, h.2⟩), d.adj⟩
          else let h2 := hnotS₁_S₂ d h; Sum.inr ⟨(⟨d.fst, h2.1⟩, ⟨d.snd, h2.2⟩), d.adj⟩
        invFun := Sum.elim (fun d ↦ ⟨(d.fst.val, d.snd.val), d.adj⟩)
          (fun d ↦ ⟨(d.fst.val, d.snd.val), d.adj⟩)
        left_inv := fun d ↦ by dsimp only; split_ifs <;> exact Dart.ext _ _ rfl
        right_inv := by
          rintro (x | x)
          · dsimp only [Sum.elim_inl]; split_ifs with h
            · exact congrArg Sum.inl (Dart.ext _ _ rfl)
            · exact (h ⟨x.fst.property, x.snd.property⟩).elim
          · dsimp only [Sum.elim_inr]; split_ifs with h
            · exact (x.fst_ne_snd (Subtype.ext ((hS₁₂ _ h.1 x.fst.property).trans
                (hS₁₂ _ h.2 x.snd.property).symm))).elim
            · exact congrArg Sum.inr (Dart.ext _ _ rfl) }
    exact glue_rotation_at_cut hconn hd hS₁₂ e (fun _ ↦ rfl) (fun _ ↦ rfl)
      (Equiv.ext fun d ↦ by
        obtain ⟨y, rfl⟩ := e.symm.surjective d
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
          dartSymmPerm_apply]
        rcases y with a | b <;> exact Dart.ext _ _ rfl)
      hconn₁ hconn₂ (congrArg Subtype.val hd₁) (congrArg Subtype.val hd₂) hrot₁ hg₁ hrot₂ hg₂

/-- **Connected Planar Rotation Theorem**: every connected finite Wagner-planar simple graph with
at least one dart admits a graph rotation system of `rotationGenus` `0`. -/
theorem IsWagnerPlanar.exists_isGraphRotation_rotationGenus_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) (hconn : G.Connected) (hd : Nonempty G.Dart) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0 :=
  exists_isGraphRotation_rotationGenus_zero_aux (Nat.card V) rfl hW hconn hd

/-- Every connected finite topologically planar simple graph with at least one dart admits a graph
rotation system of `rotationGenus` `0`. -/
theorem IsTopologicallyPlanar.exists_isGraphRotation_rotationGenus_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) (hconn : G.Connected)
    (hd : Nonempty G.Dart) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0 :=
  hP.isWagnerPlanar.exists_isGraphRotation_rotationGenus_zero hconn hd

end CutVertexGluing

/-! ### 2. Adjacent Four-Cycle Absence, Face Degrees, and Triangle-Free Degeneracy -/

section HasNoNormAdjFourCycleAPI

/-- A simple graph `G` has **no normally adjacent `4`-cycles** (`SimpleGraph.HasNoNormAdjFourCycle`)
if no two `4`-cycles of `G` share a unique undirected edge (`Set.ncard (E₁ ∩ E₂) ≠ 1`). -/
def HasNoNormAdjFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : V, a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
    G.Adj a₁ b₁ → G.Adj b₁ c₁ → G.Adj c₁ d₁ → G.Adj d₁ a₁ →
    a₂ ≠ b₂ → a₂ ≠ c₂ → a₂ ≠ d₂ → b₂ ≠ c₂ → b₂ ≠ d₂ → c₂ ≠ d₂ →
    G.Adj a₂ b₂ → G.Adj b₂ c₂ → G.Adj c₂ d₂ → G.Adj d₂ a₂ →
    (({s(a₁, b₁), s(b₁, c₁), s(c₁, d₁), s(d₁, a₁)} : Set (Sym2 V)) ∩
      {s(a₂, b₂), s(b₂, c₂), s(c₂, d₂), s(d₂, a₂)}).ncard ≠ 1

/-- Definitional expansion of `SimpleGraph.HasNoNormAdjFourCycle`. -/
lemma hasNoNormAdjFourCycle_def {V : Type*} (G : SimpleGraph V) :
    G.HasNoNormAdjFourCycle = (∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : V,
      a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
      G.Adj a₁ b₁ → G.Adj b₁ c₁ → G.Adj c₁ d₁ → G.Adj d₁ a₁ →
      a₂ ≠ b₂ → a₂ ≠ c₂ → a₂ ≠ d₂ → b₂ ≠ c₂ → b₂ ≠ d₂ → c₂ ≠ d₂ →
      G.Adj a₂ b₂ → G.Adj b₂ c₂ → G.Adj c₂ d₂ → G.Adj d₂ a₂ →
      (({s(a₁, b₁), s(b₁, c₁), s(c₁, d₁), s(d₁, a₁)} : Set (Sym2 V)) ∩
        {s(a₂, b₂), s(b₂, c₂), s(c₂, d₂), s(d₂, a₂)}).ncard ≠ 1) := rfl

/-- Characterization of `SimpleGraph.HasNoNormAdjFourCycle`. -/
@[simp, grind =]
lemma hasNoNormAdjFourCycle_iff {V : Type*} (G : SimpleGraph V) :
    G.HasNoNormAdjFourCycle ↔ ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : V,
      a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
      G.Adj a₁ b₁ → G.Adj b₁ c₁ → G.Adj c₁ d₁ → G.Adj d₁ a₁ →
      a₂ ≠ b₂ → a₂ ≠ c₂ → a₂ ≠ d₂ → b₂ ≠ c₂ → b₂ ≠ d₂ → c₂ ≠ d₂ →
      G.Adj a₂ b₂ → G.Adj b₂ c₂ → G.Adj c₂ d₂ → G.Adj d₂ a₂ →
      (({s(a₁, b₁), s(b₁, c₁), s(c₁, d₁), s(d₁, a₁)} : Set (Sym2 V)) ∩
        {s(a₂, b₂), s(b₂, c₂), s(c₂, d₂), s(d₂, a₂)}).ncard ≠ 1 := Iff.rfl

private lemma hasNoNormAdjFourCycle_of_hom_injective {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (hH : H.HasNoNormAdjFourCycle) : G.HasNoNormAdjFourCycle := by
  intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hab hbc hcd hda
    k₁₂ k₁₃ k₁₄ k₂₃ k₂₄ k₃₄ puv pvw pwx pxu
  have hmap := hH (f a₁) (f b₁) (f c₁) (f d₁) (f a₂) (f b₂) (f c₂) (f d₂)
    (hf.ne h₁₂) (hf.ne h₁₃) (hf.ne h₁₄) (hf.ne h₂₃) (hf.ne h₂₄) (hf.ne h₃₄)
    (f.map_adj hab) (f.map_adj hbc) (f.map_adj hcd) (f.map_adj hda)
    (hf.ne k₁₂) (hf.ne k₁₃) (hf.ne k₁₄) (hf.ne k₂₃) (hf.ne k₂₄) (hf.ne k₃₄)
    (f.map_adj puv) (f.map_adj pvw) (f.map_adj pwx) (f.map_adj pxu)
  have hinj2 : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have himg : Sym2.map f ''
      (({s(a₁, b₁), s(b₁, c₁), s(c₁, d₁), s(d₁, a₁)} : Set (Sym2 V)) ∩
        {s(a₂, b₂), s(b₂, c₂), s(c₂, d₂), s(d₂, a₂)}) =
      ({s(f a₁, f b₁), s(f b₁, f c₁), s(f c₁, f d₁), s(f d₁, f a₁)} : Set (Sym2 W)) ∩
        {s(f a₂, f b₂), s(f b₂, f c₂), s(f c₂, f d₂), s(f d₂, f a₂)} := by
    rw [Set.image_inter hinj2]; simp [Set.image_insert_eq]
  rwa [← himg, Set.ncard_image_of_injective _ hinj2] at hmap

/-- `SimpleGraph.HasNoNormAdjFourCycle` is invariant under graph isomorphism. -/
theorem Iso.hasNoNormAdjFourCycle_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.HasNoNormAdjFourCycle ↔ G.HasNoNormAdjFourCycle :=
  ⟨hasNoNormAdjFourCycle_of_hom_injective e.toHom e.injective,
   hasNoNormAdjFourCycle_of_hom_injective e.symm.toHom e.symm.injective⟩

/-- `SimpleGraph.HasNoNormAdjFourCycle` is hereditary under taking induced subgraphs. -/
theorem HasNoNormAdjFourCycle.induce {V : Type*} {G : SimpleGraph V}
    (h : G.HasNoNormAdjFourCycle) (s : Set V) : (G.induce s).HasNoNormAdjFourCycle :=
  hasNoNormAdjFourCycle_of_hom_injective (Embedding.induce s).toHom Subtype.val_injective h

end HasNoNormAdjFourCycleAPI

section TriangleFreePlanarDegeneracy

/-- Every nonempty finite triangle-free Wagner-planar simple graph has a vertex of degree at most
`3`. -/
theorem IsWagnerPlanar.exists_degree_le_three_of_cliqueFree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hW : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) :
    ∃ v : V, G.degree v ≤ 3 := by
  classical
  by_contra hnone; push Not at hnone; obtain ⟨v₀⟩ := ‹Nonempty V›
  let S : Set V := {x : V | G.Reachable v₀ x}; let H : SimpleGraph S := G.induce S
  have hconnH : H.Connected :=
    { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hr : ∀ {z : V} (hz : G.Reachable v₀ z), H.Reachable ⟨v₀, .refl _⟩ ⟨z, hz⟩ := by
          rintro z ⟨p⟩; exact reachable_induce_iff.mpr ⟨p, fun w hw ↦ (p.takeUntil w hw).reachable⟩
        exact (hr hx).symm.trans (hr hy)
      nonempty := ⟨⟨v₀, .refl _⟩⟩ }
  have hdeg_eq : ∀ u : S, H.degree u = G.degree u.val := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree u.val]
    refine Finset.card_bij (fun w _ ↦ w.val)
      (fun w hw ↦ (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hw))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    have hadj : G.Adj u.val w := (G.mem_neighborFinset _ _).mp hw
    exact ⟨⟨w, u.property.trans hadj.reachable⟩, (H.mem_neighborFinset _ _).mpr hadj, rfl⟩
  have hminH : ∀ u : S, 4 ≤ H.degree u := fun u ↦ by rw [hdeg_eq u]; exact hnone u.val
  have hdv₀ : 0 < (H.neighborFinset ⟨v₀, .refl _⟩).card := by
    rw [H.card_neighborFinset_eq_degree]; have := hminH ⟨v₀, .refl _⟩; omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdv₀
  have hdH : Nonempty H.Dart := ⟨⟨(⟨v₀, .refl _⟩, w₀), (H.mem_neighborFinset _ _).mp hw₀⟩⟩
  have hWH : H.IsWagnerPlanar :=
    hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
  have hcfH : H.CliqueFree 3 := fun s hs ↦ hcf (s.map ⟨Subtype.val, Subtype.val_injective⟩)
    ⟨fun x hx y hy hxy ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hs.isClique ha hb (fun h ↦ hxy (congrArg Subtype.val h)), by simp [hs.card_eq]⟩
  obtain ⟨ρ, hρ, hg⟩ := hWH.exists_isGraphRotation_rotationGenus_zero hconnH hdH
  have h4F : ∀ f : RotationFace H ρ, 4 ≤ rotationFaceDegree H ρ f := fun f ↦
    four_le_rotationFaceDegree_of_cliqueFree hρ (fun u ↦ by have := hminH u; omega) hcfH f
  have hF_le : 4 * Fintype.card (RotationFace H ρ) ≤ 2 * H.edgeFinset.card := by
    calc 4 * Fintype.card (RotationFace H ρ) = ∑ _ : RotationFace H ρ, 4 := by simp [mul_comm]
      _ ≤ ∑ f : RotationFace H ρ, rotationFaceDegree H ρ f := Finset.sum_le_sum fun f _ ↦ h4F f
      _ = 2 * H.edgeFinset.card := sum_rotationFaceDegree_eq_two_mul_card_edges H ρ
  have hV_le : 4 * Fintype.card S ≤ 2 * H.edgeFinset.card := by
    calc 4 * Fintype.card S = ∑ _ : S, 4 := by simp [mul_comm]
      _ ≤ ∑ u : S, H.degree u := Finset.sum_le_sum fun u _ ↦ hminH u
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have heuler := euler_formula_of_isGraphRotation hconnH hdH hρ; rw [hg] at heuler; omega

/-- Every nonempty finite triangle-free topologically planar simple graph has a vertex of degree at
most `3`. -/
theorem IsTopologicallyPlanar.exists_degree_le_three_of_cliqueFree {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hP : G.IsTopologicallyPlanar)
    (hcf : G.CliqueFree 3) : ∃ v : V, G.degree v ≤ 3 :=
  hP.isWagnerPlanar.exists_degree_le_three_of_cliqueFree hcf

end TriangleFreePlanarDegeneracy

/-! ### 3. Planar Face Incidence Bounds and Double-Charge Identity -/

section FaceIncidenceBounds

/-- The finset of undirected edges `{s(d.fst, d.snd) | d ∈ rotationFaceDarts G ρ f}` bounding a
rotation face `f`. -/
def rotationFaceEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) : Finset (Sym2 V) :=
  (rotationFaceDarts G ρ f).image fun d ↦ s(d.fst, d.snd)

/-- Definitional expansion of `SimpleGraph.rotationFaceEdges`. -/
lemma rotationFaceEdges_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) :
    rotationFaceEdges G ρ f = (rotationFaceDarts G ρ f).image fun d ↦ s(d.fst, d.snd) := rfl

/-- Membership characterization for `SimpleGraph.rotationFaceEdges`. -/
@[simp, grind =]
lemma mem_rotationFaceEdges_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] {f : RotationFace G ρ} {e : Sym2 V} :
    e ∈ rotationFaceEdges G ρ f ↔
      ∃ d ∈ rotationFaceDarts G ρ f, s(d.fst, d.snd) = e := by
  simp [rotationFaceEdges_def]

private lemma degree_le_two_of_two_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {b a c : V}
    (hab : G.Adj b a) (hbc : G.Adj b c)
    (h1 : ρ ⟨(b, a), hab⟩ = ⟨(b, c), hbc⟩) (h2 : ρ ⟨(b, c), hbc⟩ = ⟨(b, a), hab⟩) :
    G.degree b ≤ 2 := by
  classical
  have htwo : ∀ c' : G.Dart, ρ.SameCycle ⟨(b, a), hab⟩ c' →
      c' = ⟨(b, a), hab⟩ ∨ c' = ⟨(b, c), hbc⟩ := fun c' ⟨k, hk⟩ ↦ by
    have hia : ρ⁻¹ ⟨(b, a), hab⟩ = ⟨(b, c), hbc⟩ := by rw [← h2]; simp
    have hib : ρ⁻¹ ⟨(b, c), hbc⟩ = ⟨(b, a), hab⟩ := by rw [← h1]; simp
    have hpow : ∀ m : ℤ, (ρ ^ m) ⟨(b, a), hab⟩ = ⟨(b, a), hab⟩ ∨
        (ρ ^ m) ⟨(b, a), hab⟩ = ⟨(b, c), hbc⟩ := fun m ↦
      Int.induction_on m (Or.inl rfl)
        (fun _ ih ↦ by
          rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h] <;> [exact Or.inr h1; exact Or.inl h2])
        (fun _ ih ↦ by
          rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h] <;> [exact Or.inr hia; exact Or.inl hib])
    rcases hpow k with h | h <;> [exact Or.inl (hk.symm.trans h); exact Or.inr (hk.symm.trans h)]
  have hsub : G.neighborFinset b ⊆ ({a, c} : Finset V) := fun w hw ↦ by
    rcases htwo ⟨(b, w), (G.mem_neighborFinset b w).mp hw⟩ ((hρ ⟨(b, a), hab⟩ _).mpr rfl) with
      h | h
    · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun z : G.Dart ↦ z.snd) h))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr (congrArg (fun z : G.Dart ↦ z.snd) h))
  rw [← G.card_neighborFinset_eq_degree b]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma not_two_shared_edges_at_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 3 ≤ G.degree v) {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hinj₁ : ∀ x ∈ rotationFaceDarts G ρ f₁, ∀ y ∈ rotationFaceDarts G ρ f₁, x.fst = y.fst → x = y)
    (hinj₂ : ∀ x ∈ rotationFaceDarts G ρ f₂, ∀ y ∈ rotationFaceDarts G ρ f₂, x.fst = y.fst → x = y)
    {a b c : V} (hac : a ≠ c) (hba : G.Adj b a) (hbc : G.Adj b c)
    (ha₁ : s(a, b) ∈ rotationFaceEdges G ρ f₁) (hc₁ : s(b, c) ∈ rotationFaceEdges G ρ f₁)
    (ha₂ : s(a, b) ∈ rotationFaceEdges G ρ f₂) (hc₂ : s(b, c) ∈ rotationFaceEdges G ρ f₂) :
    False := by
  let dab : G.Dart := ⟨(b, a), hba⟩; let dbc : G.Dart := ⟨(b, c), hbc⟩
  have hne_d : dab ≠ dbc := fun h ↦ hac (congrArg (fun d : G.Dart ↦ d.snd) h)
  have hord : ∀ f : RotationFace G ρ,
      (∀ x ∈ rotationFaceDarts G ρ f, ∀ y ∈ rotationFaceDarts G ρ f, x.fst = y.fst → x = y) →
      s(a, b) ∈ rotationFaceEdges G ρ f → s(b, c) ∈ rotationFaceEdges G ρ f →
      (dab ∈ rotationFaceDarts G ρ f ∧ ρ dab = dbc) ∨
        (dbc ∈ rotationFaceDarts G ρ f ∧ ρ dbc = dab) := fun f hinj ha hc ↦ by
    have hstep : ∀ {u : V} (hbu : G.Adj b u), s(b, u) ∈ rotationFaceEdges G ρ f →
        (⟨(b, u), hbu⟩ ∈ rotationFaceDarts G ρ f) ∨
          ∃ y ∈ rotationFaceDarts G ρ f, y.fst = b ∧ ρ y = ⟨(b, u), hbu⟩ := fun hbu he ↦ by
      obtain ⟨x, hxf, hxs⟩ := (mem_rotationFaceEdges_iff G ρ).mp he
      rcases Sym2.eq_iff.mp hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hxf
      · refine Or.inr ⟨rotationFacePerm G ρ x, ?_, rotationFacePerm_fst hρ x, ?_⟩
        · rw [mem_rotationFaceDarts_iff] at hxf ⊢; exact (rotationFaceOf_facePerm G ρ x).trans hxf
        · change ρ (ρ⁻¹ x.symm) = _; rw [Perm.inv_def, ρ.apply_symm_apply]; exact Dart.ext _ _ rfl
    rcases hstep hba (Sym2.eq_swap ▸ ha) with hba1 | ⟨y₁, hy₁f, hy₁b, hy₁r⟩ <;>
      rcases hstep hbc hc with hbc2 | ⟨y₂, hy₂f, hy₂b, hy₂r⟩
    · exact (hne_d (hinj dab hba1 dbc hbc2 rfl)).elim
    · obtain rfl : y₂ = dab := hinj y₂ hy₂f dab hba1 hy₂b; exact Or.inl ⟨hba1, hy₂r⟩
    · obtain rfl : y₁ = dbc := hinj y₁ hy₁f dbc hbc2 hy₁b; exact Or.inr ⟨hbc2, hy₁r⟩
    · obtain rfl : y₁ = y₂ := hinj y₁ hy₁f y₂ hy₂f (hy₁b.trans hy₂b.symm)
      exact (hne_d (hy₁r.symm.trans hy₂r)).elim
  rcases hord f₁ hinj₁ ha₁ hc₁ with ⟨hd₁, hr₁⟩ | ⟨hd₁, hr₁⟩ <;>
    rcases hord f₂ hinj₂ ha₂ hc₂ with ⟨hd₂, hr₂⟩ | ⟨hd₂, hr₂⟩
  · exact hne (((mem_rotationFaceDarts_iff G ρ).mp hd₁).symm.trans
      ((mem_rotationFaceDarts_iff G ρ).mp hd₂))
  · have := degree_le_two_of_two_cycle hρ hba hbc hr₁ hr₂; have := hmin b; omega
  · have := degree_le_two_of_two_cycle hρ hba hbc hr₂ hr₁; have := hmin b; omega
  · exact hne (((mem_rotationFaceDarts_iff G ρ).mp hd₁).symm.trans
      ((mem_rotationFaceDarts_iff G ρ).mp hd₂))

private lemma fourFace_fst_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) :
    ∀ x ∈ rotationFaceDarts G ρ f, ∀ y ∈ rotationFaceDarts G ρ f, x.fst = y.fst → x = y := by
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective G ρ f
  obtain ⟨_, _, _, _, _, n01, n02, n03, n12, n13, n23, hdarts⟩ := fourFace_spec hρ hmin hf
  intro x hx y hy hfst; rw [hdarts] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hfst n01 | exact absurd hfst.symm n01 | exact absurd hfst n02 |
      exact absurd hfst.symm n02 | exact absurd hfst n03 | exact absurd hfst.symm n03 |
      exact absurd hfst n12 | exact absurd hfst.symm n12 | exact absurd hfst n13 |
      exact absurd hfst.symm n13 | exact absurd hfst n23 | exact absurd hfst.symm n23

private lemma fiveFace_fst_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 5) :
    ∀ x ∈ rotationFaceDarts G ρ f, ∀ y ∈ rotationFaceDarts G ρ f, x.fst = y.fst → x = y := by
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective G ρ f
  obtain ⟨_, _, _, _, _, _, hnodup, hdarts⟩ := fiveFace_spec hρ hmin hf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  intro x hx y hy hfst; rw [hdarts] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hfst n01 | exact absurd hfst.symm n01 | exact absurd hfst n02 |
      exact absurd hfst.symm n02 | exact absurd hfst n03 | exact absurd hfst.symm n03 |
      exact absurd hfst n04 | exact absurd hfst.symm n04 | exact absurd hfst n12 |
      exact absurd hfst.symm n12 | exact absurd hfst n13 | exact absurd hfst.symm n13 |
      exact absurd hfst n14 | exact absurd hfst.symm n14 | exact absurd hfst n23 |
      exact absurd hfst.symm n23 | exact absurd hfst n24 | exact absurd hfst.symm n24 |
      exact absurd hfst n34 | exact absurd hfst.symm n34

private lemma fourFace_edges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 2 ≤ G.degree v) {d : G.Dart}
    (hf : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    let d₁ := rotationFacePerm G ρ d; let d₂ := rotationFacePerm G ρ d₁
    let d₃ := rotationFacePerm G ρ d₂
    (rotationFaceEdges G ρ (rotationFaceOf G ρ d) : Set (Sym2 V)) =
      {s(d.fst, d₁.fst), s(d₁.fst, d₂.fst), s(d₂.fst, d₃.fst), s(d₃.fst, d.fst)} := by
  obtain ⟨_, h01, h12, h23, h30, _, _, _, _, _, _, hdarts⟩ := fourFace_spec hρ hmin hf
  ext e; simp only [Finset.mem_coe, mem_rotationFaceEdges_iff, hdarts, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (by rw [h01])
    · exact Or.inr (Or.inl (by rw [h12]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h23])))
    · exact Or.inr (Or.inr (Or.inr (by rw [h30])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨d, Or.inl rfl, by rw [h01]⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by rw [h12]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [h23]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by rw [h30]⟩

private lemma opp_edges_impossible_of_fourFace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hcf : G.CliqueFree 3) {d₁ : G.Dart}
    (hf₁ : rotationFaceDegree G ρ (rotationFaceOf G ρ d₁) = 4)
    {f₂ : RotationFace G ρ} (hne : rotationFaceOf G ρ d₁ ≠ f₂)
    (hinj₂ : ∀ x ∈ rotationFaceDarts G ρ f₂, ∀ y ∈ rotationFaceDarts G ρ f₂, x.fst = y.fst → x = y)
    {m : ℕ} [NeZero m] (hm : rotationFaceDegree G ρ f₂ = m)
    (hbr : ∀ a b : Fin m, a ≠ b → a ≠ b + 1 → a + 1 ≠ b → a + 1 ≠ b + 1 → b = a + 2 ∨ a = b + 2)
    (hplus : ∀ p : Fin m, p + 2 = (p + 1) + 1)
    (he0 : s(d₁.fst, (rotationFacePerm G ρ d₁).fst) ∈ rotationFaceEdges G ρ f₂)
    (he2 : s((rotationFacePerm G ρ (rotationFacePerm G ρ d₁)).fst,
      (rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₁))).fst) ∈
        rotationFaceEdges G ρ f₂) : False := by
  have hmin2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by have := hmin v; omega
  have hinj₁ := fourFace_fst_injective hρ hmin2 hf₁
  obtain ⟨_, h01, h12, h23, h30, _, n02, n03, n12, n13, _, _⟩ := fourFace_spec hρ hmin2 hf₁
  let x₁ := rotationFacePerm G ρ d₁; let x₂ := rotationFacePerm G ρ x₁
  let x₃ := rotationFacePerm G ρ x₂
  have hE₁ := fourFace_edges_eq hρ hmin2 hf₁
  have ha01 : G.Adj d₁.fst x₁.fst := h01 ▸ d₁.adj; have ha12 : G.Adj x₁.fst x₂.fst := h12 ▸ x₁.adj
  have ha23 : G.Adj x₂.fst x₃.fst := h23 ▸ x₂.adj; have ha30 : G.Adj x₃.fst d₁.fst := h30 ▸ x₃.adj
  have he0_f1 : s(d₁.fst, x₁.fst) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₁) := by
    rw [← Finset.mem_coe, hE₁]; exact Or.inl rfl
  obtain ⟨d₂, rfl⟩ := rotationFaceOf_surjective G ρ f₂
  let δ : Fin m → G.Dart := fun k ↦ (faceCycleEquiv G ρ d₂ (Fin.cast hm.symm k)).val
  let u : Fin m → V := fun k ↦ (δ k).fst
  have hδ_succ : ∀ k : Fin m, (δ (k + 1)).fst = (δ k).snd := fun k ↦ by
    have hcast : Fin.cast hm.symm (k + 1) = Fin.cast hm.symm k + 1 :=
      Fin.ext (by simp [Fin.val_add, hm])
    change (faceCycleEquiv G ρ d₂ (Fin.cast hm.symm (k + 1))).val.fst = (δ k).snd
    rw [hcast, faceCycleEquiv_add_one]; exact rotationFacePerm_fst hρ (δ k)
  have hu_edge : ∀ k : Fin m,
      s(u k, u (k + 1)) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₂) ∧
        G.Adj (u k) (u (k + 1)) := fun k ↦
    ⟨(mem_rotationFaceEdges_iff G ρ).mpr ⟨δ k, (mem_rotationFaceDarts_iff G ρ).mpr
      (faceCycleEquiv G ρ d₂ (Fin.cast hm.symm k)).property, by dsimp [u]; rw [hδ_succ k]; rfl⟩,
      by dsimp [u]; rw [hδ_succ k]; exact (δ k).adj⟩
  have hE2_ex : ∀ e ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₂),
      ∃ k : Fin m, s(u k, u (k + 1)) = e := fun e he ↦ by
    obtain ⟨z, hzf, hze⟩ := (mem_rotationFaceEdges_iff G ρ).mp he
    let idx := Fin.cast hm
      ((faceCycleEquiv G ρ d₂).symm ⟨z, (mem_rotationFaceDarts_iff G ρ).mp hzf⟩)
    have hδ : δ idx = z := congrArg Subtype.val
      ((faceCycleEquiv G ρ d₂).apply_symm_apply ⟨z, (mem_rotationFaceDarts_iff G ρ).mp hzf⟩)
    exact ⟨idx, by dsimp [u]; rw [hδ_succ idx, hδ]; exact hze⟩
  obtain ⟨i, hi⟩ := hE2_ex _ he0; obtain ⟨j, hj⟩ := hE2_ex _ he2
  have hm1 : ∀ k a b, s(u k, u (k + 1)) = s(a, b) → u k = a ∨ u k = b := fun k a b hk ↦ by
    rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
  have hm2 : ∀ k a b, s(u k, u (k + 1)) = s(a, b) → u (k + 1) = a ∨ u (k + 1) = b :=
    fun k a b hk ↦ by
      rcases Sym2.eq_iff.mp hk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2]
  have hneq_ij : ∀ p q : Fin m, u p = d₁.fst ∨ u p = x₁.fst →
      u q = x₂.fst ∨ u q = x₃.fst → p ≠ q := fun p q hp hq hpq ↦ by
    rw [hpq] at hp; rcases hp with h | h <;> rcases hq with h' | h' <;>
      first | exact n02 (h.symm.trans h') | exact n03 (h.symm.trans h') |
        exact n12 (h.symm.trans h') | exact n13 (h.symm.trans h')
  have hbr := hbr i j (hneq_ij i j (hm1 i _ _ hi) (hm1 j _ _ hj))
    (hneq_ij i (j + 1) (hm1 i _ _ hi) (hm2 j _ _ hj))
    (hneq_ij (i + 1) j (hm2 i _ _ hi) (hm1 j _ _ hj))
    (hneq_ij (i + 1) (j + 1) (hm2 i _ _ hi) (hm2 j _ _ hj))
  have hxy : ∃ a ∈ ({d₁.fst, x₁.fst} : Set V), ∃ b ∈ ({x₂.fst, x₃.fst} : Set V),
      s(a, b) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₂) ∧ G.Adj a b := by
    rcases hbr with rfl | rfl
    · exact ⟨u (i + 1), hm2 i _ _ hi, u (i + 2), hm1 (i + 2) _ _ hj,
        by rw [hplus i]; exact (hu_edge (i + 1)).1, by rw [hplus i]; exact (hu_edge (i + 1)).2⟩
    · exact ⟨u (j + 2), hm1 (j + 2) _ _ hi, u (j + 1), hm2 j _ _ hj,
        by rw [hplus j, Sym2.eq_swap]; exact (hu_edge (j + 1)).1,
        by rw [hplus j]; exact (hu_edge (j + 1)).2.symm⟩
  obtain ⟨a, ha, b, hb, hed, hadj⟩ := hxy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact cliqueFree_three_iff.mp hcf _ _ ha01.symm _ ha12 hadj
  · exact not_two_shared_edges_at_vertex hρ hmin hne hinj₁ hinj₂ n13.symm ha30.symm ha01
      (by rw [← Finset.mem_coe, hE₁]; exact Or.inr (Or.inr (Or.inr rfl))) he0_f1
      (Sym2.eq_swap ▸ hed) he0
  · exact not_two_shared_edges_at_vertex hρ hmin hne hinj₁ hinj₂ n02 ha01.symm ha12
      he0_f1 (by rw [← Finset.mem_coe, hE₁]; exact Or.inr (Or.inl rfl)) he0 hed
  · exact cliqueFree_three_iff.mp hcf _ _ ha12.symm _ ha23 hadj

/-- Two distinct `4`-faces of a rotation system on a triangle-free graph with minimum degree at
least `3` and no normally adjacent `4`-cycles share no undirected edge. -/
theorem disjoint_faceEdges_of_fourFace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hcf : G.CliqueFree 3) (h4 : G.HasNoNormAdjFourCycle)
    {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4)
    {d₁ d₂ : G.Dart} (hd₁ : d₁ ∈ rotationFaceDarts G ρ f₁) (hd₂ : d₂ ∈ rotationFaceDarts G ρ f₂) :
    s(d₁.fst, d₁.snd) ≠ s(d₂.fst, d₂.snd) := by
  intro heq
  have hmin2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by have := hmin v; omega
  have hinj₁ := fourFace_fst_injective hρ hmin2 hf₁
  have hinj₂ := fourFace_fst_injective hρ hmin2 hf₂
  obtain rfl : rotationFaceOf G ρ d₁ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd₁
  obtain rfl : rotationFaceOf G ρ d₂ = f₂ := (mem_rotationFaceDarts_iff G ρ).mp hd₂
  obtain ⟨_, h01, h12, h23, h30, n01, n02, n03, n12, n13, n23, _⟩ := fourFace_spec hρ hmin2 hf₁
  obtain ⟨_, k01, k12, k23, k30, m01, m02, m03, m12, m13, m23, _⟩ := fourFace_spec hρ hmin2 hf₂
  let x₁ := rotationFacePerm G ρ d₁; let x₂ := rotationFacePerm G ρ x₁
  let x₃ := rotationFacePerm G ρ x₂; let y₁ := rotationFacePerm G ρ d₂
  let y₂ := rotationFacePerm G ρ y₁; let y₃ := rotationFacePerm G ρ y₂
  have hE₁ := fourFace_edges_eq hρ hmin2 hf₁; have hE₂ := fourFace_edges_eq hρ hmin2 hf₂
  have ha01 : G.Adj d₁.fst x₁.fst := h01 ▸ d₁.adj; have ha12 : G.Adj x₁.fst x₂.fst := h12 ▸ x₁.adj
  have ha30 : G.Adj x₃.fst d₁.fst := h30 ▸ x₃.adj
  have hncard := h4 d₁.fst x₁.fst x₂.fst x₃.fst d₂.fst y₁.fst y₂.fst y₃.fst
    n01 n02 n03 n12 n13 n23 ha01 ha12 (h23 ▸ x₂.adj) ha30
    m01 m02 m03 m12 m13 m23 (k01 ▸ d₂.adj) (k12 ▸ y₁.adj) (k23 ▸ y₂.adj) (k30 ▸ y₃.adj)
  have hmem_shared : s(d₁.fst, x₁.fst) ∈
      ({s(d₁.fst, x₁.fst), s(x₁.fst, x₂.fst), s(x₂.fst, x₃.fst), s(x₃.fst, d₁.fst)} :
        Set (Sym2 V)) ∩
        {s(d₂.fst, y₁.fst), s(y₁.fst, y₂.fst), s(y₂.fst, y₃.fst), s(y₃.fst, d₂.fst)} :=
    ⟨Or.inl rfl, Or.inl (by rw [← h01, ← k01]; exact heq)⟩
  obtain ⟨e, ⟨he1, he2⟩, hne_e⟩ : ∃ e ∈
      ({s(d₁.fst, x₁.fst), s(x₁.fst, x₂.fst), s(x₂.fst, x₃.fst), s(x₃.fst, d₁.fst)} :
        Set (Sym2 V)) ∩
        {s(d₂.fst, y₁.fst), s(y₁.fst, y₂.fst), s(y₂.fst, y₃.fst), s(y₃.fst, d₂.fst)},
      e ≠ s(d₁.fst, x₁.fst) := by
    by_contra hnone; push Not at hnone
    have hsing :
        ({s(d₁.fst, x₁.fst), s(x₁.fst, x₂.fst), s(x₂.fst, x₃.fst), s(x₃.fst, d₁.fst)} :
          Set (Sym2 V)) ∩
          {s(d₂.fst, y₁.fst), s(y₁.fst, y₂.fst), s(y₂.fst, y₃.fst), s(y₃.fst, d₂.fst)} =
          {s(d₁.fst, x₁.fst)} :=
      Set.ext fun e ↦ ⟨fun he ↦ hnone e he, fun he ↦ (Set.mem_singleton_iff.mp he) ▸ hmem_shared⟩
    rw [hsing, Set.ncard_singleton] at hncard; exact hncard rfl
  have h01_f1 : s(d₁.fst, x₁.fst) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₁) := by
    rw [← Finset.mem_coe, hE₁]; exact Or.inl rfl
  have h01_f2 : s(d₁.fst, x₁.fst) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₂) := by
    rw [← Finset.mem_coe, hE₂]; exact hmem_shared.2
  have he_f2 : e ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₂) := by
    rw [← Finset.mem_coe, hE₂]; exact he2
  rcases he1 with rfl | rfl | rfl | rfl
  · exact (hne_e rfl).elim
  · exact not_two_shared_edges_at_vertex hρ hmin hne hinj₁ hinj₂ n02 ha01.symm ha12
      h01_f1 (by rw [← Finset.mem_coe, hE₁]; exact Or.inr (Or.inl rfl)) h01_f2 he_f2
  · exact opp_edges_impossible_of_fourFace hρ hmin hcf hf₁ hne hinj₂ hf₂
      (by decide) (fun p ↦ (add_assoc p 1 1).symm) h01_f2 he_f2
  · exact not_two_shared_edges_at_vertex hρ hmin hne hinj₁ hinj₂ n13.symm ha30.symm ha01
      (by rw [← Finset.mem_coe, hE₁]; exact Or.inr (Or.inr (Or.inr rfl))) h01_f1 he_f2 h01_f2

/-- At any vertex `v`, at most `G.degree v / 2` outgoing darts bound `4`-faces. -/
theorem card_fourFace_darts_at_vertex_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hcf : G.CliqueFree 3) (h4 : G.HasNoNormAdjFourCycle)
    (v : V) :
    (Finset.univ.filter fun d : G.Dart ↦
      d.fst = v ∧ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4).card ≤ G.degree v / 2 := by
  have hvpos : 0 < G.degree v := by have := hmin v; omega
  have _ : NeZero (G.degree v) := ⟨hvpos.ne'⟩
  have hnbpos : 0 < (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hnbpos
  let d₀ : G.Dart := ⟨(v, w₀), (G.mem_neighborFinset v w₀).mp hw₀⟩
  let eqv := vertexCycleEquiv hρ d₀ rfl
  let P : Fin (G.degree v) → Prop := fun i ↦
    rotationFaceDegree G ρ (rotationFaceOf G ρ (eqv i).val) = 4
  have hcard_eq :
      (Finset.univ.filter P).card =
      (Finset.univ.filter fun d : G.Dart ↦
        d.fst = v ∧ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4).card := by
    refine Finset.card_bij (fun i _ ↦ (eqv i).val)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv i).property,
          (Finset.mem_filter.mp hi).2⟩)
      (fun i j _ _ h ↦ eqv.injective (Subtype.ext h)) (fun d hd ↦ ?_)
    obtain ⟨hd1, hd4⟩ := (Finset.mem_filter.mp hd).2
    refine ⟨eqv.symm ⟨d, hd1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [P] using hd4
    · exact congrArg Subtype.val (eqv.apply_symm_apply ⟨d, hd1⟩)
  rw [← hcard_eq]
  refine card_filter_le_div_two_of_no_adj_cyclic P fun i ⟨hPi, hPi1⟩ ↦ ?_
  let d := (eqv i).val; let d' := (eqv (i + 1)).val
  have hsymm_face : rotationFaceOf G ρ d'.symm = rotationFaceOf G ρ d := by
    rw [show d' = ρ d from vertexCycleEquiv_add_one hρ d₀ rfl i, rotationFaceOf_rot_symm]
  have hf_ne : rotationFaceOf G ρ d ≠ rotationFaceOf G ρ d' := fun heq ↦ by
    have hinj := fourFace_fst_injective hρ (fun u ↦ by have := hmin u; omega) hPi
    have hmem2 : d'.symm ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d) :=
      (mem_rotationFaceDarts_iff G ρ).mpr hsymm_face
    have hnext : rotationFacePerm G ρ d' ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d) := by
      rw [mem_rotationFaceDarts_iff]; exact (rotationFaceOf_facePerm G ρ d').trans heq.symm
    exact rotationFacePerm_snd_ne_fst hρ (by have := hmin d'.snd; omega)
      (congrArg (fun x : G.Dart ↦ x.snd) (hinj _ hnext _ hmem2 (rotationFacePerm_fst hρ d')))
  exact disjoint_faceEdges_of_fourFace hρ hmin hcf h4 hf_ne hPi hPi1
    ((mem_rotationFaceDarts_iff G ρ).mpr hsymm_face) ((mem_rotationFaceDarts_iff G ρ).mpr rfl)
    Sym2.eq_swap

/-- A `4`-face and a `5`-face of a rotation system on a triangle-free graph with minimum degree at
least `3` share at most `1` undirected edge. -/
theorem card_shared_edges_fourFace_fiveFace_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hcf : G.CliqueFree 3)
    {f₁ f₂ : RotationFace G ρ}
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 5) :
    (rotationFaceEdges G ρ f₁ ∩ rotationFaceEdges G ρ f₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_; by_contra hne_e
  have hne : f₁ ≠ f₂ := fun h ↦ by rw [h, hf₂] at hf₁; cases hf₁
  have hmin2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by have := hmin v; omega
  have hinj₁ := fourFace_fst_injective hρ hmin2 hf₁
  have hinj₂ := fiveFace_fst_injective hρ hmin2 hf₂
  obtain ⟨he₁_1, he₁_2⟩ := Finset.mem_inter.mp he₁
  obtain ⟨he₂_1, he₂_2⟩ := Finset.mem_inter.mp he₂
  obtain ⟨d₁, hd₁f, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he₁_1
  obtain rfl : rotationFaceOf G ρ d₁ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd₁f
  obtain ⟨_, h01, h12, _, h30, _, n02, _, _, n13, _, _⟩ := fourFace_spec hρ hmin2 hf₁
  let x₁ := rotationFacePerm G ρ d₁; let x₂ := rotationFacePerm G ρ x₁
  let x₃ := rotationFacePerm G ρ x₂
  have hE₁ := fourFace_edges_eq hρ hmin2 hf₁
  have ha01 : G.Adj d₁.fst x₁.fst := h01 ▸ d₁.adj; have ha12 : G.Adj x₁.fst x₂.fst := h12 ▸ x₁.adj
  have ha30 : G.Adj x₃.fst d₁.fst := h30 ▸ x₃.adj
  have he₁_1' : s(d₁.fst, x₁.fst) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₁) := by
    rw [← Finset.mem_coe, hE₁]; exact Or.inl rfl
  have he₁_2' : s(d₁.fst, x₁.fst) ∈ rotationFaceEdges G ρ f₂ := by rw [← h01]; exact he₁_2
  have he₂_1_set : e₂ ∈ ({s(d₁.fst, x₁.fst), s(x₁.fst, x₂.fst), s(x₂.fst, x₃.fst),
      s(x₃.fst, d₁.fst)} : Set (Sym2 V)) := by rw [← hE₁]; exact Finset.mem_coe.mpr he₂_1
  rcases he₂_1_set with rfl | rfl | rfl | rfl
  · exact hne_e (by rw [h01])
  · exact not_two_shared_edges_at_vertex hρ hmin hne hinj₁ hinj₂ n02 ha01.symm ha12
      he₁_1' he₂_1 he₁_2' he₂_2
  · exact opp_edges_impossible_of_fourFace hρ hmin hcf hf₁ hne hinj₂ hf₂
      (by decide) (fun p ↦ (add_assoc p 1 1).symm) he₁_2' he₂_2
  · exact not_two_shared_edges_at_vertex hρ hmin hne hinj₁ hinj₂ n13.symm ha30.symm ha01
      he₂_1 he₁_1' he₂_2 he₁_2'

/-- **Euler Double-Charge Identity**: on any connected finite simple graph with at least one dart
and a rotation system `ρ` of genus `0`, the sum of vertex charges `2 * deg(v) - 6` and face
charges `deg(f) - 6` equals `-12`. -/
theorem sum_doubleVertexCharge_add_faceCharge_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hconn : G.Connected) (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ)
    (hg : rotationGenus G ρ = 0) :
    (∑ v : V, (2 * (G.degree v : ℚ) - 6)) +
        (∑ f : RotationFace G ρ, ((rotationFaceDegree G ρ f : ℚ) - 6)) = -12 := by
  have heulerQ :
      (Fintype.card V : ℚ) - G.edgeFinset.card + Fintype.card (RotationFace G ρ) = 2 := by
    have h := euler_formula_of_isGraphRotation hconn hd hρ; rw [hg] at h; exact_mod_cast h
  have hdegV : (∑ v : V, (G.degree v : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdegF : (∑ f : RotationFace G ρ, (rotationFaceDegree G ρ f : ℚ)) =
      2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hdegV, hdegF]
  linarith

end FaceIncidenceBounds

/-! ### 4. Concrete Witnesses and Sharpness Separation -/

section Witnesses

/-- $K_4$ admits an explicit graph rotation system of `rotationGenus` `0`. -/
theorem isGraphRotation_rotationGenus_zero_completeGraph_fin_four :
    IsGraphRotation (⊤ : SimpleGraph (Fin 4)) PlanarRotation.ofCompleteGraphFin4.rot ∧
      rotationGenus (⊤ : SimpleGraph (Fin 4)) PlanarRotation.ofCompleteGraphFin4.rot = 0 :=
  ⟨PlanarRotation.ofCompleteGraphFin4.isGraphRotation,
    PlanarRotation.ofCompleteGraphFin4.rotationGenus_eq_zero
      { preconnected := fun a b ↦ by
          by_cases h : a = b
          · subst h; exact .refl _
          · exact Adj.reachable h
        nonempty := ⟨0⟩ }
      ⟨⟨(0, 1), by decide⟩⟩⟩

/-- The complete bipartite graph $K_{2,3}$ has no two `4`-cycles sharing a unique edge. -/
theorem hasNoNormAdjFourCycle_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).HasNoNormAdjFourCycle := by
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  have hcycle : ∀ a b c d : Fin 2 ⊕ Fin 3,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a →
      ∃ x y : Fin 3, x ≠ y ∧
        ({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 (Fin 2 ⊕ Fin 3))) =
          {s(Sum.inl 0, Sum.inr x), s(Sum.inl 0, Sum.inr y),
            s(Sum.inl 1, Sum.inr x), s(Sum.inl 1, Sum.inr y)} := by
    intro a b c d _ hac _ _ hbd _ hab hbc hcd hda
    rcases a with i | x <;> rcases b with j | y <;>
      rcases c with k | z <;> rcases d with l | w <;>
      simp [K, completeBipartiteGraph_adj] at hab hbc hcd hda
    · refine ⟨y, w, fun h ↦ hbd (congrArg Sum.inr h), ?_⟩
      fin_cases i <;> fin_cases k <;>
        first | exact (hac rfl).elim | (ext e; simp [Sym2.eq_swap]; tauto)
    · refine ⟨x, z, fun h ↦ hac (congrArg Sum.inr h), ?_⟩
      fin_cases j <;> fin_cases l <;>
        first | exact (hbd rfl).elim | (ext e; simp [Sym2.eq_swap]; tauto)
  intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hab hbc hcd hda
    k₁₂ k₁₃ k₁₄ k₂₃ k₂₄ k₃₄ puv pvw pwx pxu
  obtain ⟨x₁, y₁, hxy₁, hE₁⟩ := hcycle a₁ b₁ c₁ d₁ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hab hbc hcd hda
  obtain ⟨x₂, y₂, hxy₂, hE₂⟩ := hcycle a₂ b₂ c₂ d₂ k₁₂ k₁₃ k₁₄ k₂₃ k₂₄ k₃₄ puv pvw pwx pxu
  rw [hE₁, hE₂]
  have hcommon : ∃ z : Fin 3, (z = x₁ ∨ z = y₁) ∧ (z = x₂ ∨ z = y₂) := by
    by_contra hnone; push Not at hnone
    have h1 := hnone x₁ (Or.inl rfl); have h2 := hnone y₁ (Or.inr rfl)
    have ha : x₁.val ≠ x₂.val := fun h ↦ h1.1 (Fin.ext h)
    have hb : x₁.val ≠ y₂.val := fun h ↦ h1.2 (Fin.ext h)
    have hc : y₁.val ≠ x₂.val := fun h ↦ h2.1 (Fin.ext h)
    have hd : y₁.val ≠ y₂.val := fun h ↦ h2.2 (Fin.ext h)
    have hne1 : x₁.val ≠ y₁.val := Fin.val_ne_of_ne hxy₁
    have hne2 : x₂.val ≠ y₂.val := Fin.val_ne_of_ne hxy₂
    omega
  obtain ⟨z, hz1, hz2⟩ := hcommon
  let e₀ : Sym2 (Fin 2 ⊕ Fin 3) := s(Sum.inl 0, Sum.inr z)
  let e₁ : Sym2 (Fin 2 ⊕ Fin 3) := s(Sum.inl 1, Sum.inr z)
  have he_ne : e₀ ≠ e₁ := by simp [e₀, e₁]
  have hsub : ({e₀, e₁} : Set (Sym2 (Fin 2 ⊕ Fin 3))) ⊆
      ({s(Sum.inl 0, Sum.inr x₁), s(Sum.inl 0, Sum.inr y₁),
        s(Sum.inl 1, Sum.inr x₁), s(Sum.inl 1, Sum.inr y₁)} : Set (Sym2 (Fin 2 ⊕ Fin 3))) ∩
        {s(Sum.inl 0, Sum.inr x₂), s(Sum.inl 0, Sum.inr y₂),
          s(Sum.inl 1, Sum.inr x₂), s(Sum.inl 1, Sum.inr y₂)} := fun e he ↦ by
    rcases he with rfl | rfl
    · constructor <;> [rcases hz1 with rfl | rfl; rcases hz2 with rfl | rfl] <;> simp [e₀]
    · constructor <;> [rcases hz1 with rfl | rfl; rcases hz2 with rfl | rfl] <;> simp [e₁]
  have hle := Set.ncard_le_ncard hsub; rw [Set.ncard_pair he_ne] at hle; omega

/-- The $3$-cube graph `hypercubeGraph 3` fails `HasNoNormAdjFourCycle`: two adjacent square faces
share a unique edge. -/
theorem not_hasNoNormAdjFourCycle_hypercubeGraph_three :
    ¬ (hypercubeGraph 3).HasNoNormAdjFourCycle := by
  intro h
  let v000 : Fin 3 → Bool := fun | 0 => false | 1 => false | 2 => false
  let v100 : Fin 3 → Bool := fun | 0 => true  | 1 => false | 2 => false
  let v101 : Fin 3 → Bool := fun | 0 => true  | 1 => false | 2 => true
  let v001 : Fin 3 → Bool := fun | 0 => false | 1 => false | 2 => true
  let v010 : Fin 3 → Bool := fun | 0 => false | 1 => true  | 2 => false
  let v011 : Fin 3 → Bool := fun | 0 => false | 1 => true  | 2 => true
  have hne : ∀ {f g : Fin 3 → Bool} (i : Fin 3), f i ≠ g i → f ≠ g := fun i hi he ↦
    hi (congrFun he i)
  have hadj : ∀ {f g : Fin 3 → Bool} (i : Fin 3), f i ≠ g i →
      (∀ j : Fin 3, j ≠ i → f j = g j) → (hypercubeGraph 3).Adj f g :=
    fun i hi heq ↦ hypercubeGraph_adj.mpr ⟨i, hi, heq⟩
  have hncard := h v000 v100 v101 v001 v000 v010 v011 v001
    (hne 0 (by decide)) (hne 0 (by decide)) (hne 2 (by decide))
    (hne 2 (by decide)) (hne 0 (by decide)) (hne 0 (by decide))
    (hadj 0 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hadj 2 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hadj 0 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hadj 2 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hne 1 (by decide)) (hne 1 (by decide)) (hne 2 (by decide))
    (hne 2 (by decide)) (hne 1 (by decide)) (hne 1 (by decide))
    (hadj 1 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hadj 2 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hadj 1 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
    (hadj 2 (by decide) (fun j hj ↦ by fin_cases j <;> first | exact (hj rfl).elim | rfl))
  have h1_c1 : ∀ x y : Fin 3 → Bool,
      s(x, y) ∈ ({s(v000, v100), s(v100, v101), s(v101, v001), s(v001, v000)} :
        Set (Sym2 (Fin 3 → Bool))) → x 1 = false ∧ y 1 = false := by
    intro x y hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩
  have hinter :
      ({s(v000, v100), s(v100, v101), s(v101, v001), s(v001, v000)} : Set (Sym2 (Fin 3 → Bool))) ∩
        {s(v000, v010), s(v010, v011), s(v011, v001), s(v001, v000)} = {s(v001, v000)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
    refine ⟨fun ⟨hm1, hm2⟩ ↦ ?_, fun hm ↦ ?_⟩
    · obtain ⟨hx1, hy1⟩ := h1_c1 x y hm1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm2
      rcases hm2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [v010] at hy1
      · simp [v010] at hx1
      · simp [v010] at hx1
      · simp [v011] at hx1
      · simp [v011] at hx1
      · simp [v011] at hy1
      · exact Set.mem_singleton_iff.mpr rfl
      · exact Set.mem_singleton_iff.mpr Sym2.eq_swap
    · rw [Set.mem_singleton_iff.mp hm]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
  rw [hinter, Set.ncard_singleton] at hncard; exact hncard rfl

end Witnesses

end SimpleGraph
