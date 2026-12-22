module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Perfect

import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.DisjointCover
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Perfect

/-!
# Cantor Spaces, Brouwer's Uniqueness Theorem, and Locally Cantor Spaces

This module develops the intrinsic topological theory of Cantor spaces (`IsCantorSpace`) and
locally Cantor spaces (`IsLocalCantorSpace`), Brouwer's uniqueness theorem classifying every Cantor
space up to homeomorphism, and canonical arithmetic instances on `p`-adic integers and
non-archimedean local fields:

1. **Cantor spaces (`IsCantorSpace`)**: nonempty, compact, totally disconnected, metrizable
   topological spaces without isolated points (`PerfectSpace`), together with equational unfolding
   (`isCantorSpace_def`, `isCantorSpace_iff`), homeomorphism and nonempty clopen subspace
   permanence (`IsCantorSpace.of_homeomorph`, `IsCantorSpace.isClopen_subtype`), countable products
   of nontrivial finite discrete spaces (`instIsCantorSpacePiNat`, `instIsCantorSpacePiNatBool`),
   and separating negative witnesses (`not_isCantorSpace_of_finite`,
   `not_isCantorSpace_unitInterval`).
2. **Brouwer's Cantor Set Uniqueness Theorem**: any Cantor space is homeomorphic to `{0, 1}^ℕ`
   (`IsCantorSpace.nonempty_homeomorph_nat_bool`), and any two Cantor spaces are homeomorphic
   (`IsCantorSpace.nonempty_homeomorph`).
3. **Locally Cantor spaces and local-field instances (`IsLocalCantorSpace`)**: second-countable
   Hausdorff spaces in which every point admits an open neighborhood that is a Cantor space, the
   inclusion `IsCantorSpace.toIsLocalCantorSpace`, Cantorness of positive-radius closed balls in
   proper ultrametric nontrivially normed fields (`IsUltrametricDist.isCantorSpace_closedBall`) and
   non-archimedean local fields (`IsNonarchimedeanLocalField.isCantorSpace_closedBall`), and the
   canonical instances `PadicInt.instIsCantorSpace` and
   `IsNonarchimedeanLocalField.instIsLocalCantorSpace`.

## Main declarations

- `PaperLib.IsCantorSpace`, `PaperLib.isCantorSpace_def`, `PaperLib.isCantorSpace_iff`,
  `PaperLib.IsCantorSpace.of_homeomorph`, `PaperLib.IsCantorSpace.isClopen_subtype`,
  `PaperLib.instIsCantorSpacePiNat`, `PaperLib.instIsCantorSpacePiNatBool`,
  `PaperLib.not_isCantorSpace_of_finite`, `PaperLib.not_isCantorSpace_unitInterval`.
- `PaperLib.IsCantorSpace.nonempty_homeomorph_nat_bool`,
  `PaperLib.IsCantorSpace.nonempty_homeomorph`.
- `PaperLib.IsLocalCantorSpace`, `PaperLib.isLocalCantorSpace_def`,
  `PaperLib.isLocalCantorSpace_iff`, `PaperLib.IsCantorSpace.toIsLocalCantorSpace`.
- `PaperLib.IsUltrametricDist.isCantorSpace_closedBall`, `PaperLib.PadicInt.instIsCantorSpace`,
  `PaperLib.IsNonarchimedeanLocalField.isCantorSpace_closedBall`,
  `PaperLib.IsNonarchimedeanLocalField.instIsLocalCantorSpace`,
  `PaperLib.Padic.instIsLocalCantorSpace`.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  Springer-Verlag, 1995. DOI: `10.1007/978-1-4612-4190-4`.
- S. Willard, *General Topology*, Dover Publications, 2004. ISBN: `0-486-43479-6`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, 1989. ISBN: `3-88538-006-4`.
* Patrick Erik Bradley, *Vladimirov-Pearson Operators on $ζ$-regular Ultrametric Cantor Sets*,
  arXiv:2504.20753 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Filter Function Metric Set TopologicalSpace Topology

/-! ### Cantor spaces and permanence properties -/

section CantorSpaceClass

/-- A topological space $C$ is a *Cantor space* if it is nonempty, compact, totally disconnected,
metrizable, and perfect (has no isolated points). -/
class IsCantorSpace (C : Type*) [TopologicalSpace C] : Prop where
  /-- A Cantor space is nonempty. -/
  toNonempty : Nonempty C
  /-- A Cantor space is compact. -/
  toCompactSpace : CompactSpace C
  /-- A Cantor space is totally disconnected. -/
  toTotallyDisconnectedSpace : TotallyDisconnectedSpace C
  /-- A Cantor space is metrizable. -/
  toMetrizableSpace : MetrizableSpace C
  /-- A Cantor space has no isolated points. -/
  toPerfectSpace : PerfectSpace C

namespace IsCantorSpace
attribute [scoped instance] toNonempty toCompactSpace toTotallyDisconnectedSpace
  toMetrizableSpace toPerfectSpace
end IsCantorSpace

open scoped IsCantorSpace

/-- Definitional characterization of `IsCantorSpace`. -/
theorem isCantorSpace_def (C : Type*) [TopologicalSpace C] :
    IsCantorSpace C =
      (Nonempty C ∧ CompactSpace C ∧ TotallyDisconnectedSpace C ∧ MetrizableSpace C ∧
        PerfectSpace C) :=
  propext
    ⟨fun h ↦ ⟨h.toNonempty, h.toCompactSpace, h.toTotallyDisconnectedSpace, h.toMetrizableSpace,
      h.toPerfectSpace⟩,
     fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, h1, h2, h3, h4⟩⟩

/-- Unfolding equivalence for `IsCantorSpace`. -/
@[grind =]
theorem isCantorSpace_iff (C : Type*) [TopologicalSpace C] :
    IsCantorSpace C ↔
      Nonempty C ∧ CompactSpace C ∧ TotallyDisconnectedSpace C ∧ MetrizableSpace C ∧
        PerfectSpace C :=
  (isCantorSpace_def C).to_iff

/-- Any topological space homeomorphic to a Cantor space is itself a Cantor space. -/
theorem IsCantorSpace.of_homeomorph {C₁ C₂ : Type*} [TopologicalSpace C₁] [TopologicalSpace C₂]
    [IsCantorSpace C₁] (e : C₁ ≃ₜ C₂) : IsCantorSpace C₂ where
  toNonempty := Nonempty.map e inferInstance
  toCompactSpace := e.compactSpace
  toTotallyDisconnectedSpace := e.totallyDisconnectedSpace
  toMetrizableSpace := e.symm.isEmbedding.metrizableSpace
  toPerfectSpace := perfectSpace_iff_forall_not_isolated.mpr fun y ↦ neBot_iff.mpr fun hbot ↦
    (perfectSpace_iff_forall_not_isolated.mp (inferInstance : PerfectSpace C₁) (e.symm y)).ne
      ((isOpen_singleton_iff_punctured_nhds (e.symm y)).mp
        (by
          have hopen : IsOpen ({y} : Set C₂) := (isOpen_singleton_iff_punctured_nhds y).mpr hbot
          have hpre : e ⁻¹' {y} = {e.symm y} := by
            ext x
            simp [e.eq_symm_apply]
          simpa [hpre] using hopen.preimage e.continuous))

private lemma perfectSpace_subtype_of_preperfect {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : Preperfect U) : PerfectSpace U := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro ⟨x, hx⟩
  rw [neBot_iff]
  intro hbot
  have hopenU : IsOpen ({(⟨x, hx⟩ : U)} : Set U) :=
    (isOpen_singleton_iff_punctured_nhds _).mpr hbot
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopenU
  have hxV : x ∈ V := by
    have : (⟨x, hx⟩ : U) ∈ ((↑) : U → X) ⁻¹' V := by
      rw [hVeq]
      rfl
    exact this
  obtain ⟨y, ⟨hyV, hyU⟩, hyx⟩ := preperfect_iff_nhds.mp hU x hx V (hV.mem_nhds hxV)
  have hmem : (⟨y, hyU⟩ : U) ∈ ({(⟨x, hx⟩ : U)} : Set U) := by
    rw [← hVeq]
    exact hyV
  exact hyx (congrArg Subtype.val (mem_singleton_iff.mp hmem))

/-- Every nonempty clopen subset of a Cantor space is a Cantor space in the subspace topology. -/
theorem IsCantorSpace.isClopen_subtype {C : Type*} [TopologicalSpace C] [IsCantorSpace C]
    {U : Set C} (hU : IsClopen U) (hne : U.Nonempty) : IsCantorSpace U where
  toNonempty := hne.to_subtype
  toCompactSpace := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  toTotallyDisconnectedSpace := inferInstance
  toMetrizableSpace := inferInstance
  toPerfectSpace := perfectSpace_subtype_of_preperfect hU.isOpen.preperfect

/-- Every countable product of nontrivial finite discrete spaces is a Cantor space. -/
instance instIsCantorSpacePiNat {α : ℕ → Type*} [∀ n, TopologicalSpace (α n)]
    [∀ n, DiscreteTopology (α n)] [∀ n, Finite (α n)] [∀ n, Nontrivial (α n)] :
    IsCantorSpace (∀ n : ℕ, α n) where
  toNonempty := inferInstance
  toCompactSpace := inferInstance
  toTotallyDisconnectedSpace := inferInstance
  toMetrizableSpace :=
    let _ : MetricSpace (∀ n, α n) := PiNat.metricSpace
    inferInstance
  toPerfectSpace := TauCeti.perfectSpace_pi

/-- The binary sequence space `ℕ → Bool` is a Cantor space. -/
instance instIsCantorSpacePiNatBool : IsCantorSpace (ℕ → Bool) :=
  instIsCantorSpacePiNat

/-- No finite `T₁` topological space is a Cantor space. -/
theorem not_isCantorSpace_of_finite (X : Type*) [TopologicalSpace X] [T1Space X] [Finite X] :
    ¬ IsCantorSpace X := by
  intro hX
  have : DiscreteTopology X := inferInstance
  obtain ⟨x⟩ := hX.toNonempty
  have hbot : 𝓝[≠] x = ⊥ := (isOpen_singleton_iff_punctured_nhds x).mp (isOpen_discrete {x})
  exact (perfectSpace_iff_forall_not_isolated.mp hX.toPerfectSpace x).ne hbot

/-- The closed unit interval `unitInterval` is not a Cantor space. -/
theorem not_isCantorSpace_unitInterval : ¬ IsCantorSpace unitInterval := by
  intro hI
  have : TotallyDisconnectedSpace unitInterval := hI.toTotallyDisconnectedSpace
  have hsub : Subsingleton unitInterval := subsingleton_of_preconnected_totallyDisconnected
  exact zero_ne_one (Subsingleton.elim (0 : unitInterval) 1)

end CantorSpaceClass

/-! ### Brouwer's Cantor Set Uniqueness Theorem -/

section BrouwerTheorem

private lemma exists_split_clopen {C : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] (U : Clopens C) (hne : (U : Set C).Nonempty) :
    ∃ V₀ V₁ : Clopens C, (V₀ : Set C).Nonempty ∧ (V₁ : Set C).Nonempty ∧
      Disjoint V₀ V₁ ∧ V₀ ⊔ V₁ = U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hyU, hyx⟩ :=
    preperfect_iff_nhds.mp (PerfectSpace.univ_preperfect (α := C)) x trivial U
      (U.isOpen.mem_nhds hx)
  have : TotallySeparatedSpace C :=
    (totallyDisconnectedSpace_iff_totallySeparatedSpace (X := C)).mp inferInstance
  obtain ⟨W, hW, hyW, hxW⟩ := exists_isClopen_of_totally_separated hyx
  refine ⟨U ⊓ ⟨W, hW⟩, U ⊓ ⟨Wᶜ, hW.compl⟩, ⟨y, hyU.1, hyW⟩, ⟨x, hx, hxW⟩, ?_, ?_⟩
  · rw [← Clopens.coe_disjoint]
    exact disjoint_left.mpr fun z hz₀ hz₁ ↦ hz₁.2 hz₀.2
  · apply SetLike.coe_injective
    ext z
    simp only [Clopens.coe_sup, Clopens.coe_inf, Clopens.coe_mk, mem_union, mem_inter_iff,
      mem_compl_iff]
    tauto

private lemma exists_clopen_cover_diam_lt {C : Type*} [MetricSpace C] [CompactSpace C]
    [TotallyDisconnectedSpace C] (U : Clopens C) (hne : (U : Set C).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (W : Fin m → Clopens C), 0 < m ∧ (∀ j, (W j : Set C).Nonempty) ∧
      (∀ j, ∀ a ∈ W j, ∀ b ∈ W j, dist a b < ε) ∧
      Pairwise (Disjoint on W) ∧ ⋃ j, (W j : Set C) = U := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  have : ZeroDimensionalSpace U := inferInstance
  let O : U → Opens U :=
    fun x ↦ ⟨((↑) : U → C) ⁻¹' Metric.ball x.val (ε / 2),
      Metric.isOpen_ball.preimage continuous_subtypeVal⟩
  have hO : TopologicalSpace.IsOpenCover O :=
    IsOpenCover.of_sets _ (eq_univ_iff_forall.mpr fun x ↦
      mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩)
  obtain ⟨m, V, hVne, hVun, hVdisj⟩ := hO.exists_finite_nonempty_disjoint_clopen_cover
  have hopenEmb : IsOpenEmbedding ((↑) : U → C) := U.isOpen.isOpenEmbedding_subtypeVal
  have hclosedEmb : IsClosedEmbedding ((↑) : U → C) := U.isClosed.isClosedEmbedding_subtypeVal
  let W : Fin m → Clopens C := fun j ↦
    ⟨((↑) : U → C) '' (V j : Set U),
      hclosedEmb.isClosedMap _ (V j).isClosed,
      hopenEmb.isOpenMap _ (V j).isOpen⟩
  have hm_pos : 0 < m := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨j, _⟩ := mem_iUnion.mp (hVun (mem_univ (⟨x, hx⟩ : U)))
    exact Fin.pos j
  refine ⟨m, W, hm_pos, ?_, ?_, ?_, ?_⟩
  · intro j
    have hV_nonempty : (V j : Set U).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hbot
      apply (hVne j).1
      exact SetLike.coe_injective hbot
    exact hV_nonempty.image _
  · intro j a ha b hb
    obtain ⟨i, hi⟩ := (hVne j).2
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have ha_ball : dist a'.val i.val < ε / 2 := Metric.mem_ball.mp (hi ha')
    have hb_ball : dist b'.val i.val < ε / 2 := Metric.mem_ball.mp (hi hb')
    linarith [dist_triangle a'.val i.val b'.val, dist_comm i.val b'.val]
  · intro j₁ j₂ hj
    dsimp only [onFun]
    rw [← Clopens.coe_disjoint]
    have hdisj : Disjoint (V j₁ : Set U) (V j₂ : Set U) :=
      Clopens.coe_disjoint.mpr (hVdisj hj)
    exact disjoint_left.mpr fun _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ ↦
      disjoint_left.mp hdisj ha (Subtype.val_injective (ha'.trans hb'.symm) ▸ hb)
  · apply Subset.antisymm
    · refine iUnion_subset fun j ↦ ?_
      rintro x ⟨y, _, rfl⟩
      exact y.property
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hVun (mem_univ (⟨x, hx⟩ : U)))
      exact mem_iUnion.mpr ⟨j, ⟨x, hx⟩, hj, rfl⟩

private lemma exists_padded_clopen_list {C : Type*} [MetricSpace C] [CompactSpace C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] (U : Clopens C) {ε : ℝ} :
    ∀ (d : ℕ) (L : List (Clopens C)), L ≠ [] →
      (∀ A ∈ L, (A : Set C).Nonempty) →
      (∀ A ∈ L, ∀ a ∈ A, ∀ b ∈ A, dist a b < ε) →
      L.Pairwise Disjoint →
      (⋃ A ∈ L, (A : Set C)) = U →
      ∃ L' : List (Clopens C), L'.length = L.length + d ∧
        (∀ A ∈ L', (A : Set C).Nonempty) ∧
        (∀ A ∈ L', ∀ a ∈ A, ∀ b ∈ A, dist a b < ε) ∧
        L'.Pairwise Disjoint ∧
        (⋃ A ∈ L', (A : Set C)) = U := by
  intro d
  induction d with
  | zero =>
    intro L _ hne hdiam hdisj hun
    exact ⟨L, by simp, hne, hdiam, hdisj, hun⟩
  | succ d ih =>
    intro L hLnil hne hdiam hdisj hun
    cases L with
    | nil => exact False.elim (hLnil rfl)
    | cons A As =>
      obtain ⟨A₀, A₁, hA₀ne, hA₁ne, hAdisj, hAsup⟩ :=
        exists_split_clopen A (hne A List.mem_cons_self)
      have hA₀le : A₀ ≤ A := by rw [← hAsup]; exact le_sup_left
      have hA₁le : A₁ ≤ A := by rw [← hAsup]; exact le_sup_right
      have hsub_ne : ∀ B ∈ A₀ :: A₁ :: As, (B : Set C).Nonempty := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hA₀ne
        · rcases List.mem_cons.mp hB with rfl | hB
          · exact hA₁ne
          · exact hne B (List.mem_cons_of_mem A hB)
      have hsub_diam : ∀ B ∈ A₀ :: A₁ :: As, ∀ a ∈ B, ∀ b ∈ B, dist a b < ε := by
        intro B hB a ha b hb
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hdiam A List.mem_cons_self a (hA₀le ha) b (hA₀le hb)
        · rcases List.mem_cons.mp hB with rfl | hB
          · exact hdiam A List.mem_cons_self a (hA₁le ha) b (hA₁le hb)
          · exact hdiam B (List.mem_cons_of_mem A hB) a ha b hb
      have hAs_disj : (A :: As).Pairwise Disjoint := hdisj
      have hA_As : ∀ B ∈ As, Disjoint A B := (List.pairwise_cons.mp hAs_disj).1
      have hsub_disj : (A₀ :: A₁ :: As).Pairwise Disjoint := by
        refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
        · rcases List.mem_cons.mp hB with rfl | hB
          · exact hAdisj
          · exact (hA_As B hB).mono_left hA₀le
        · exact fun B hB ↦ (hA_As B hB).mono_left hA₁le
        · exact (List.pairwise_cons.mp hAs_disj).2
      have hsub_union : (⋃ B ∈ A₀ :: A₁ :: As, (B : Set C)) = U := by
        rw [← hun]
        ext z
        simp only [mem_iUnion, List.mem_cons, exists_prop]
        constructor
        · rintro ⟨B, rfl | rfl | hB, hz⟩
          · exact ⟨A, Or.inl rfl, hA₀le hz⟩
          · exact ⟨A, Or.inl rfl, hA₁le hz⟩
          · exact ⟨B, Or.inr hB, hz⟩
        · rintro ⟨B, hB, hz⟩
          rcases hB with rfl | hB
          · have hz' : z ∈ (A₀ : Set C) ∪ (A₁ : Set C) := by
              have hco : (A₀ : Set C) ∪ (A₁ : Set C) = (B : Set C) := by
                have := congrArg (fun X : Clopens C ↦ (X : Set C)) hAsup
                simpa using this
              rw [hco]
              exact hz
            rcases hz' with hz₀ | hz₁
            · exact ⟨A₀, Or.inl rfl, hz₀⟩
            · exact ⟨A₁, Or.inr (Or.inl rfl), hz₁⟩
          · exact ⟨B, Or.inr (Or.inr hB), hz⟩
      obtain ⟨L', hlen, hne', hdiam', hdisj', hun'⟩ :=
        ih (A₀ :: A₁ :: As) (List.cons_ne_nil _ _) hsub_ne hsub_diam hsub_disj hsub_union
      refine ⟨L', ?_, hne', hdiam', hdisj', hun'⟩
      simp only [List.length_cons] at hlen ⊢
      omega

private lemma exists_pow_two_clopen_partition_of_cover {C : Type*} [MetricSpace C]
    [CompactSpace C] [TotallyDisconnectedSpace C] [PerfectSpace C] (U : Clopens C)
    {ε : ℝ} {m k : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ 2 ^ k) (W : Fin m → Clopens C)
    (hWne : ∀ j, (W j : Set C).Nonempty)
    (hWdiam : ∀ j, ∀ a ∈ W j, ∀ b ∈ W j, dist a b < ε)
    (hWdisj : Pairwise (Disjoint on W)) (hWun : ⋃ j, (W j : Set C) = U) :
    ∃ Q : (Fin k → Bool) → Clopens C,
      (∀ u, (Q u : Set C).Nonempty) ∧
      (∀ u, (Q u : Set C) ⊆ U) ∧
      (∀ u, ∀ a ∈ Q u, ∀ b ∈ Q u, dist a b < ε) ∧
      Pairwise (Disjoint on Q) ∧
      ⋃ u, (Q u : Set C) = U := by
  classical
  let L₀ : List (Clopens C) := List.ofFn W
  have hL₀_nil : L₀ ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [L₀, List.length_ofFn, List.length_nil] at this
    omega
  have hL₀_ne : ∀ A ∈ L₀, (A : Set C).Nonempty := by
    intro A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact hWne i
  have hL₀_diam : ∀ A ∈ L₀, ∀ a ∈ A, ∀ b ∈ A, dist a b < ε := by
    intro A hA a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact hWdiam i a ha b hb
  have hL₀_disj : L₀.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [L₀, List.getElem_ofFn]
    exact hWdisj (Fin.ne_of_lt hij)
  have hL₀_un : (⋃ A ∈ L₀, (A : Set C)) = U := by
    rw [← hWun]
    ext z
    simp only [L₀, mem_iUnion, List.mem_ofFn, exists_prop]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hz⟩ ↦ ⟨j, hz⟩, fun ⟨j, hz⟩ ↦ ⟨W j, ⟨j, rfl⟩, hz⟩⟩
  obtain ⟨L', hlen', hne', hdiam', hdisj', hun'⟩ :=
    exists_padded_clopen_list U (2 ^ k - m) L₀ hL₀_nil hL₀_ne hL₀_diam hL₀_disj hL₀_un
  have hL'_len : L'.length = 2 ^ k := by
    rw [hlen']
    simp only [L₀, List.length_ofFn]
    omega
  let e : (Fin k → Bool) ≃ Fin L'.length :=
    (Fintype.equivFin (Fin k → Bool)).trans
      (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hL'_len]))
  let Q : (Fin k → Bool) → Clopens C := fun u ↦ L'[e u]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact hne' (Q u) (List.getElem_mem _)
  · intro u z hz
    rw [← hun']
    exact mem_iUnion₂.mpr ⟨Q u, List.getElem_mem _, hz⟩
  · intro u a ha b hb
    exact hdiam' (Q u) (List.getElem_mem _) a ha b hb
  · intro u₁ u₂ hu
    have hne_fin : (e u₁ : ℕ) ≠ (e u₂ : ℕ) :=
      fun h ↦ hu (e.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne_fin with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hdisj') _ _ (e u₁).isLt (e u₂).isLt hlt
    · exact ((List.pairwise_iff_getElem.mp hdisj') _ _ (e u₂).isLt (e u₁).isLt hgt).symm
  · rw [← hun']
    ext z
    simp only [Q, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hz⟩
      exact ⟨L'[e u], List.getElem_mem _, hz⟩
    · rintro ⟨A, hA, hz⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
      exact ⟨e.symm ⟨i, hi⟩, by simpa using hz⟩

private structure CantorPartition (C : Type*) [MetricSpace C] (ε : ℝ) where
  len : ℕ
  pieces : (Fin len → Bool) → Clopens C
  nonempty : ∀ w, (pieces w : Set C).Nonempty
  disjoint : Pairwise (Disjoint on pieces)
  iUnion_eq : ⋃ w, (pieces w : Set C) = Set.univ
  diam_lt : ∀ w, ∀ a ∈ pieces w, ∀ b ∈ pieces w, dist a b < ε

private lemma CantorPartition.exists_init {C : Type*} [MetricSpace C] [CompactSpace C]
    [Nonempty C] [TotallyDisconnectedSpace C] [PerfectSpace C] :
    ∃ P : CantorPartition C (1 / (((0 : ℕ) : ℝ) + 1)), 1 ≤ P.len := by
  have hε : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) := by norm_num
  obtain ⟨m, W, hm_pos, hWne, hWdiam, hWdisj, hWun⟩ :=
    exists_clopen_cover_diam_lt (⊤ : Clopens C) univ_nonempty hε
  obtain ⟨P, hPne, _, hPdiam, hPdisj, hPun⟩ :=
    exists_pow_two_clopen_partition_of_cover (⊤ : Clopens C) hm_pos
      (Nat.lt_two_pow_self.le : m ≤ 2 ^ m) W hWne hWdiam hWdisj hWun
  exact ⟨⟨m, P, hPne, hPdisj, by simpa using hPun, hPdiam⟩, hm_pos⟩

private lemma CantorPartition.exists_refine {C : Type*} [MetricSpace C] [CompactSpace C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (P : CantorPartition C ε₁) :
    ∃ P' : CantorPartition C ε₂, ∃ hlt : P.len < P'.len,
      ∀ v : Fin P'.len → Bool,
        P'.pieces v ≤ P.pieces (fun i ↦ v (Fin.castLE hlt.le i)) := by
  classical
  have hex : ∀ w : Fin P.len → Bool,
      ∃ (m : ℕ) (W : Fin m → Clopens C), 0 < m ∧ (∀ j, (W j : Set C).Nonempty) ∧
        (∀ j, (W j : Set C) ⊆ P.pieces w) ∧
        (∀ j, ∀ a ∈ W j, ∀ b ∈ W j, dist a b < ε₂) ∧
        Pairwise (Disjoint on W) ∧ ⋃ j, (W j : Set C) = P.pieces w := by
    intro w
    obtain ⟨m, W, hm, hne, hdiam, hdisj, hun⟩ :=
      exists_clopen_cover_diam_lt (P.pieces w) (P.nonempty w) hε₂
    refine ⟨m, W, hm, hne, fun j z hz ↦ ?_, hdiam, hdisj, hun⟩
    rw [← hun]
    exact mem_iUnion.mpr ⟨j, hz⟩
  choose mw Ww hmw hWne _hWsub hWdiam hWdisj hWun using hex
  let k : ℕ := 1 + Finset.univ.sup mw
  have hk_pos : 0 < k := by omega
  have hm_le_pow : ∀ w, mw w ≤ 2 ^ k := by
    intro w
    have hle : mw w ≤ k :=
      (Finset.le_sup (f := mw) (Finset.mem_univ w)).trans (Nat.le_add_left _ 1)
    exact hle.trans Nat.lt_two_pow_self.le
  have hex_pow : ∀ w : Fin P.len → Bool,
      ∃ Q : (Fin k → Bool) → Clopens C,
        (∀ u, (Q u : Set C).Nonempty) ∧
        (∀ u, (Q u : Set C) ⊆ P.pieces w) ∧
        (∀ u, ∀ a ∈ Q u, ∀ b ∈ Q u, dist a b < ε₂) ∧
        Pairwise (Disjoint on Q) ∧
        ⋃ u, (Q u : Set C) = P.pieces w :=
    fun w ↦ exists_pow_two_clopen_partition_of_cover (P.pieces w) (hmw w) (hm_le_pow w) (Ww w)
      (hWne w) (hWdiam w) (hWdisj w) (hWun w)
  choose Q hQne hQsub hQdiam hQdisj hQun using hex_pow
  let pieces' : (Fin (P.len + k) → Bool) → Clopens C :=
    fun v ↦ Q (fun i ↦ v (Fin.castAdd k i)) (fun j ↦ v (Fin.natAdd P.len j))
  let P' : CantorPartition C ε₂ :=
    { len := P.len + k
      pieces := pieces'
      nonempty := fun v ↦ hQne _ _
      disjoint := by
        intro v₁ v₂ hv
        by_cases hpre : (fun i ↦ v₁ (Fin.castAdd k i)) = (fun i ↦ v₂ (Fin.castAdd k i))
        · have hsuf : (fun j ↦ v₁ (Fin.natAdd P.len j)) ≠
              (fun j ↦ v₂ (Fin.natAdd P.len j)) := by
            intro hs
            apply hv
            ext ⟨i, hi⟩
            rcases lt_or_ge i P.len with hlt | hge
            · simpa using congrFun hpre ⟨i, hlt⟩
            · have hj : i - P.len < k := by omega
              simpa [Nat.add_sub_cancel' hge] using congrFun hs ⟨i - P.len, hj⟩
          have hdisj := hQdisj (fun i ↦ v₁ (Fin.castAdd k i)) hsuf
          simpa only [onFun, pieces', hpre] using hdisj
        · have hdisj := P.disjoint hpre
          exact hdisj.mono (hQsub _ _) (hQsub _ _)
      iUnion_eq := by
        rw [← P.iUnion_eq]
        ext z
        simp only [pieces', mem_iUnion]
        constructor
        · rintro ⟨v, hz⟩
          exact ⟨fun i ↦ v (Fin.castAdd k i), hQsub _ _ hz⟩
        · rintro ⟨w, hz⟩
          rw [← hQun w] at hz
          obtain ⟨u, hu⟩ := mem_iUnion.mp hz
          let v : Fin (P.len + k) → Bool := Fin.addCases w u
          refine ⟨v, ?_⟩
          have hvw : (fun i ↦ v (Fin.castAdd k i)) = w := by ext i; simp [v]
          have hvu : (fun j ↦ v (Fin.natAdd P.len j)) = u := by ext j; simp [v]
          rwa [hvw, hvu]
      diam_lt := fun v a ha b hb ↦ hQdiam _ _ a ha b hb }
  have hlt : P.len < P'.len := Nat.lt_add_of_pos_right hk_pos
  refine ⟨P', hlt, fun v z hz ↦ ?_⟩
  have hcast : (fun i ↦ v (Fin.castAdd k i)) = (fun i ↦ v (Fin.castLE hlt.le i)) := by
    ext i
    rfl
  rw [← hcast]
  exact hQsub _ _ hz

private noncomputable def brouwerNext {C : Type*} [MetricSpace C] [CompactSpace C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] (n : ℕ)
    (P : CantorPartition C (1 / ((n : ℝ) + 1))) :
    CantorPartition C (1 / (((n + 1 : ℕ) : ℝ) + 1)) :=
  (CantorPartition.exists_refine (by positivity : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1)) P).choose

private lemma brouwerNext_len_lt {C : Type*} [MetricSpace C] [CompactSpace C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] (n : ℕ)
    (P : CantorPartition C (1 / ((n : ℝ) + 1))) :
    P.len < (brouwerNext n P).len :=
  (CantorPartition.exists_refine (by positivity : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))
    P).choose_spec.1

private lemma brouwerNext_nest {C : Type*} [MetricSpace C] [CompactSpace C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] (n : ℕ)
    (P : CantorPartition C (1 / ((n : ℝ) + 1)))
    (v : Fin (brouwerNext n P).len → Bool) :
    (brouwerNext n P).pieces v ≤
      P.pieces (fun i ↦ v (Fin.castLE (brouwerNext_len_lt n P).le i)) :=
  (CantorPartition.exists_refine (by positivity : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1))
    P).choose_spec.2 v

private noncomputable def brouwerStep {C : Type*} [MetricSpace C] [CompactSpace C] [Nonempty C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] :
    (n : ℕ) → CantorPartition C (1 / ((n : ℝ) + 1)) :=
  Nat.rec CantorPartition.exists_init.choose (fun n P ↦ brouwerNext n P)

private theorem nonempty_homeomorph_nat_bool_of_metric {C : Type*} [MetricSpace C] [Nonempty C]
    [CompactSpace C] [TotallyDisconnectedSpace C] [PerfectSpace C] :
    Nonempty (C ≃ₜ (ℕ → Bool)) := by
  let P : (n : ℕ) → CantorPartition C (1 / ((n : ℝ) + 1)) := brouwerStep
  have hlen_succ : ∀ n : ℕ, (P n).len < (P (n + 1)).len :=
    fun n ↦ brouwerNext_len_lt n (P n)
  have hlen_mono : Monotone (fun n ↦ (P n).len) :=
    monotone_nat_of_le_succ fun n ↦ (hlen_succ n).le
  have hlen_ge : ∀ n : ℕ, n + 1 ≤ (P n).len := by
    intro n
    induction n with
    | zero => exact CantorPartition.exists_init.choose_spec
    | succ n ih => have := hlen_succ n; omega
  have hnest : ∀ n (v : Fin (P (n + 1)).len → Bool),
      (P (n + 1)).pieces v ≤
        (P n).pieces (fun i ↦ v (Fin.castLE (hlen_mono (Nat.le_succ n)) i)) :=
    fun n v ↦ brouwerNext_nest n (P n) v
  have hnest_le : ∀ {m n : ℕ} (hmn : m ≤ n) (v : Fin (P n).len → Bool),
      (P n).pieces v ≤ (P m).pieces (fun i ↦ v (Fin.castLE (hlen_mono hmn) i)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro v; rfl
    | succ k hk ih =>
      intro v
      exact (hnest k v).trans (ih _)
  let restr : (α : ℕ → Bool) → (n : ℕ) → (Fin (P n).len → Bool) := fun α n i ↦ α i.val
  have hex_unique : ∀ α : ℕ → Bool, ∃! x : C, ∀ n, x ∈ (P n).pieces (restr α n) := by
    intro α
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ ((P n).pieces (restr α n) : Set C))
      (fun n ↦ hnest n (restr α (n + 1)))
      (fun n ↦ (P n).nonempty (restr α n))
      ((P 0).pieces (restr α 0)).isClosed.isCompact
      (fun n ↦ ((P n).pieces (restr α n)).isClosed)
    refine ⟨x, mem_iInter.mp hx, fun y hy ↦ ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    have hlt := (P n).diam_lt (restr α n) y (hy n) x (mem_iInter.mp hx n)
    linarith
  let φ : (ℕ → Bool) → C := fun α ↦ (hex_unique α).choose
  have hφ_mem : ∀ α n, φ α ∈ (P n).pieces (restr α n) :=
    fun α n ↦ (hex_unique α).choose_spec.1 n
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro α
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [(PiNat.isOpen_cylinder (E := fun _ : ℕ ↦ Bool) α (P n).len).mem_nhds
      (PiNat.self_mem_cylinder α (P n).len)] with β hβ
    have hrestr : restr β n = restr α n := by
      ext i
      exact PiNat.mem_cylinder_iff.mp hβ i.val i.isLt
    have hlt := (P n).diam_lt (restr α n) (φ β) (hrestr ▸ hφ_mem β n) (φ α) (hφ_mem α n)
    linarith
  have hφ_inj : Injective φ := by
    intro α β hαβ
    by_contra hne
    have hdiff : ∃ m : ℕ, α m ≠ β m := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨m, hm⟩ := hdiff
    have hm_lt : m < (P m).len := lt_of_lt_of_le (Nat.lt_succ_self m) (hlen_ge m)
    have hrestr_ne : restr α m ≠ restr β m := by
      intro heq
      exact hm (congrFun heq ⟨m, hm_lt⟩)
    have hdisj := (P m).disjoint hrestr_ne
    dsimp only [onFun] at hdisj
    rw [← Clopens.coe_disjoint] at hdisj
    exact disjoint_left.mp hdisj (hφ_mem α m) (hαβ ▸ hφ_mem β m)
  have hφ_surj : Surjective φ := by
    intro x
    have huniq : ∀ n, ∃! w : Fin (P n).len → Bool, x ∈ (P n).pieces w := by
      intro n
      have hcov : x ∈ ⋃ w, ((P n).pieces w : Set C) := by
        rw [(P n).iUnion_eq]
        trivial
      obtain ⟨w, hw⟩ := mem_iUnion.mp hcov
      refine ⟨w, hw, fun w' hw' ↦ ?_⟩
      by_contra hne
      have hdisj := (P n).disjoint hne
      dsimp only [onFun] at hdisj
      rw [← Clopens.coe_disjoint] at hdisj
      exact disjoint_left.mp hdisj hw' hw
    let wn : (n : ℕ) → (Fin (P n).len → Bool) := fun n ↦ (huniq n).choose
    have hwn_mem : ∀ n, x ∈ (P n).pieces (wn n) := fun n ↦ (huniq n).choose_spec.1
    have hwn_compat : ∀ {m n : ℕ} (hmn : m ≤ n),
        (fun i ↦ wn n (Fin.castLE (hlen_mono hmn) i)) = wn m := by
      intro m n hmn
      exact (huniq m).choose_spec.2 _ (hnest_le hmn (wn n) (hwn_mem n))
    let α : ℕ → Bool := fun k ↦ wn k ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hlen_ge k)⟩
    have hα_eq : ∀ n, restr α n = wn n := by
      intro n
      ext ⟨i, hi⟩
      have h1 := congrFun (hwn_compat (le_max_left n i)) ⟨i, hi⟩
      have hiN : i < (P i).len := lt_of_lt_of_le (Nat.lt_succ_self i) (hlen_ge i)
      have h2 := congrFun (hwn_compat (le_max_right n i)) ⟨i, hiN⟩
      dsimp only [restr, α] at h1 h2 ⊢
      exact h2.symm.trans h1
    refine ⟨α, ((hex_unique α).choose_spec.2 x fun n ↦ ?_).symm⟩
    rw [hα_eq n]
    exact hwn_mem n
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    hφ_cont).symm⟩

/-- **Brouwer's Cantor Set Uniqueness Theorem**: every Cantor space is homeomorphic to `{0, 1}^ℕ`.
-/
theorem IsCantorSpace.nonempty_homeomorph_nat_bool (C : Type*) [TopologicalSpace C]
    [IsCantorSpace C] : Nonempty (C ≃ₜ (ℕ → Bool)) := by
  let _ : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  exact nonempty_homeomorph_nat_bool_of_metric

/-- **Brouwer's Cantor Set Uniqueness Theorem**: any two Cantor spaces are homeomorphic. -/
theorem IsCantorSpace.nonempty_homeomorph (C₁ C₂ : Type*) [TopologicalSpace C₁] [IsCantorSpace C₁]
    [TopologicalSpace C₂] [IsCantorSpace C₂] : Nonempty (C₁ ≃ₜ C₂) := by
  obtain ⟨e₁⟩ := IsCantorSpace.nonempty_homeomorph_nat_bool C₁
  obtain ⟨e₂⟩ := IsCantorSpace.nonempty_homeomorph_nat_bool C₂
  exact ⟨e₁.trans e₂.symm⟩

end BrouwerTheorem

/-! ### Locally Cantor spaces and local-field instances -/

section LocalCantorSpace

/-- A topological space $X$ is a *locally Cantor space* if it is second countable, Hausdorff, and
every point admits an open neighborhood whose subspace topology makes it a Cantor space. -/
class IsLocalCantorSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- A locally Cantor space is second countable. -/
  toSecondCountableTopology : SecondCountableTopology X
  /-- A locally Cantor space is Hausdorff. -/
  toT2Space : T2Space X
  /-- Every point admits an open neighborhood whose subspace is a Cantor space. -/
  exists_isOpen_isCantorSpace : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCantorSpace U

namespace IsLocalCantorSpace
attribute [scoped instance] toSecondCountableTopology toT2Space
end IsLocalCantorSpace

open scoped IsLocalCantorSpace

/-- Definitional characterization of `IsLocalCantorSpace`. -/
theorem isLocalCantorSpace_def (X : Type*) [TopologicalSpace X] :
    IsLocalCantorSpace X =
      (SecondCountableTopology X ∧ T2Space X ∧
        ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCantorSpace U) :=
  propext
    ⟨fun h ↦ ⟨h.toSecondCountableTopology, h.toT2Space, h.exists_isOpen_isCantorSpace⟩,
     fun ⟨h1, h2, h3⟩ ↦
      { toSecondCountableTopology := h1
        toT2Space := h2
        exists_isOpen_isCantorSpace := h3 }⟩

/-- Unfolding equivalence for `IsLocalCantorSpace`. -/
@[grind =]
theorem isLocalCantorSpace_iff (X : Type*) [TopologicalSpace X] :
    IsLocalCantorSpace X ↔
      SecondCountableTopology X ∧ T2Space X ∧
        ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCantorSpace U :=
  (isLocalCantorSpace_def X).to_iff

/-- Every Cantor space is a locally Cantor space. -/
instance (priority := 100) IsCantorSpace.toIsLocalCantorSpace {C : Type*} [TopologicalSpace C]
    [IsCantorSpace C] : IsLocalCantorSpace C where
  toSecondCountableTopology := inferInstance
  toT2Space := inferInstance
  exists_isOpen_isCantorSpace x :=
    ⟨Set.univ, isOpen_univ, mem_univ x, IsCantorSpace.of_homeomorph (Homeomorph.Set.univ C).symm⟩

private lemma perfectSpace_of_nontriviallyNormedField (K : Type*) [NontriviallyNormedField K] :
    PerfectSpace K := by
  refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨a, ha0, haε⟩ := NormedField.exists_norm_lt K hε
  refine ⟨x + a, ⟨hball ?_, trivial⟩, ?_⟩
  · simpa [Metric.mem_ball, dist_eq_norm] using haε
  · intro h
    have ha : a = 0 := by simpa using h
    rw [ha, norm_zero] at ha0
    exact lt_irrefl 0 ha0

/-- Every closed ball of positive radius in a proper ultrametric nontrivially normed field is a
Cantor space. -/
theorem IsUltrametricDist.isCantorSpace_closedBall (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [ProperSpace K] (x : K) {r : ℝ} (hr : 0 < r) :
    IsCantorSpace (Metric.closedBall x r) := by
  have : PerfectSpace K := perfectSpace_of_nontriviallyNormedField K
  have hopen : IsOpen (Metric.closedBall x r) :=
    _root_.IsUltrametricDist.isOpen_closedBall x hr.ne'
  refine
    { toNonempty := ⟨⟨x, Metric.mem_closedBall_self hr.le⟩⟩
      toCompactSpace := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
      toTotallyDisconnectedSpace := inferInstance
      toMetrizableSpace := inferInstance
      toPerfectSpace := perfectSpace_subtype_of_preperfect hopen.preperfect }

end LocalCantorSpace

namespace PadicInt

/-- For every prime $p$, the ring of $p$-adic integers $\mathbb{Z}_p$ is a Cantor space. -/
instance instIsCantorSpace {p : ℕ} [Fact p.Prime] : IsCantorSpace ℤ_[p] where
  toNonempty := inferInstance
  toCompactSpace := inferInstance
  toTotallyDisconnectedSpace := inferInstance
  toMetrizableSpace := inferInstance
  toPerfectSpace := by
    refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨k, hk⟩ := _root_.PadicInt.exists_pow_neg_lt p hε
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpk0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k hp0
    refine ⟨x + (p : ℤ_[p]) ^ k, ⟨hball ?_, trivial⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, _root_.PadicInt.norm_p_pow]
      exact hk
    · intro h
      exact hpk0 (by simpa using h)

end PadicInt

namespace IsNonarchimedeanLocalField

/-- Every closed valuative ball of positive radius in a non-archimedean local field $K$ is a
Cantor space. -/
theorem isCantorSpace_closedBall {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [_root_.IsNonarchimedeanLocalField K] (x : K) {γ : ValuativeRel.ValueGroupWithZero K}
    (hγ : γ ≠ 0) :
    IsCantorSpace {y : K | ValuativeRel.valuation K (y - x) ≤ γ} := by
  obtain ⟨a, rfl⟩ := ValuativeRel.valuation_surjective γ
  have ha0 : a ≠ 0 := by simpa using hγ
  let _ := TauCeti.normalizedNontriviallyNormedField K
  have hwk : @WeaklyLocallyCompactSpace K (TauCeti.normalizedNormedFieldTopology K) := by
    rw [TauCeti.normalizedNormedField_topology_eq]
    infer_instance
  have hprop : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hultra : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hball_eq :
      {y : K | ValuativeRel.valuation K (y - x) ≤ ValuativeRel.valuation K a} =
        Metric.closedBall x ‖a‖ := by
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
      TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff (y - x) a).symm
  have hc : @IsCantorSpace (Metric.closedBall x ‖a‖)
      (@instTopologicalSpaceSubtype K (· ∈ Metric.closedBall x ‖a‖)
        (TauCeti.normalizedNormedFieldTopology K)) :=
    IsUltrametricDist.isCantorSpace_closedBall K x hr
  rw [TauCeti.normalizedNormedField_topology_eq, ← hball_eq] at hc
  exact hc

/-- Every non-archimedean local field $K$ (including $\mathbb{Q}_p$) is a locally Cantor space. -/
instance instIsLocalCantorSpace {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [_root_.IsNonarchimedeanLocalField K] : IsLocalCantorSpace K where
  toSecondCountableTopology := inferInstance
  toT2Space := inferInstance
  exists_isOpen_isCantorSpace x := by
    let _ := TauCeti.normalizedNontriviallyNormedField K
    have hwk : @WeaklyLocallyCompactSpace K (TauCeti.normalizedNormedFieldTopology K) := by
      rw [TauCeti.normalizedNormedField_topology_eq]
      infer_instance
    have hprop : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    have hultra : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
    have hopen : @IsOpen K (TauCeti.normalizedNormedFieldTopology K) (Metric.closedBall x 1) :=
      _root_.IsUltrametricDist.isOpen_closedBall x one_ne_zero
    have hc : @IsCantorSpace (Metric.closedBall x 1)
        (@instTopologicalSpaceSubtype K (· ∈ Metric.closedBall x 1)
          (TauCeti.normalizedNormedFieldTopology K)) :=
      IsUltrametricDist.isCantorSpace_closedBall K x one_pos
    rw [TauCeti.normalizedNormedField_topology_eq] at hopen hc
    exact ⟨Metric.closedBall x 1, hopen, Metric.mem_closedBall_self zero_le_one, hc⟩

end IsNonarchimedeanLocalField

namespace Padic

/-- For every prime $p$, the field $\mathbb{Q}_p$ of $p$-adic numbers is a locally Cantor space. -/
instance instIsLocalCantorSpace {p : ℕ} [Fact p.Prime] : IsLocalCantorSpace ℚ_[p] :=
  inferInstance

end Padic

end PaperLib
