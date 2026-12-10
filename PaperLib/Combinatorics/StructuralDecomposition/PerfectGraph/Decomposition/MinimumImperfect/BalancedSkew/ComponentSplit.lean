/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.BalancedSkew.AdjoinedVertexBerge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.BalancedSkew.TwoOutsideComponent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Replication.VertexBlowup
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Splitting a component by clique number

Let `G` be a minimum imperfect graph with a balanced skew partition `(A, B)`. Let `B₁` be an
anticomponent of `B` and `P` a component of `A`, and write `s = ω(B₁)` and `t = ω(A ∪ B)`. This file
finds `C ⊆ P` with `ω(C ∪ B₁) = s` and `ω((P \ C) ∪ (B \ B₁)) ≤ t − s`. The proof adds a new vertex
adjacent to `B₁`, takes a smaller induced subgraph, which is Berge and so perfect, and blows up
vertices into cliques. This is the main step in the proof that a minimum imperfect graph has no
balanced skew partition.

## Main results

* `exists_subset_cliqueNum_split`: the split of `P`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Cliques of the blown-up graph `K'` have size at most `ω(A ∪ B)`. -/
private theorem cliqueNum_le_of_kappa {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B B₁ P : Set V} (hPA : P ⊆ A)
    {W' : Type*} [Finite W'] {K' : SimpleGraph W'} {Z : Set W'} {κ : V → W'}
    (hκinj : ∀ u ∈ B ∪ P, ∀ v ∈ B ∪ P, κ u = κ v → u = v)
    (hκnotZ : ∀ u ∈ B ∪ P, κ u ∉ Z)
    (hcover : ∀ x : W', x ∈ Z ∨ ∃ u ∈ B ∪ P, κ u = x)
    (hZcard : Z.ncard = (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum)
    (hst : (G.induce B₁).cliqueNum ≤ (G.induce (A ∪ B)).cliqueNum)
    (hκadj : ∀ u ∈ B ∪ P, ∀ v ∈ B ∪ P, (K'.Adj (κ u) (κ v) ↔ G.Adj u v))
    (hZκ : ∀ w ∈ Z, ∀ u ∈ B ∪ P, (K'.Adj w (κ u) ↔ u ∈ B₁)) :
    K'.cliqueNum ≤ (G.induce (A ∪ B)).cliqueNum := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W'
  classical
  have hBPsub : B ∪ P ⊆ A ∪ B := by
    intro u hu
    rcases hu with h | h
    · exact Or.inr h
    · exact Or.inl (hPA h)
  obtain ⟨Kf, hKf⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := K')
  rw [← hKf.2]
  have hLmem : ∀ u : V, u ∈ Finset.univ.filter (fun u => u ∈ B ∪ P ∧ κ u ∈ Kf) ↔
      (u ∈ B ∪ P ∧ κ u ∈ Kf) := by
    intro u; simp
  set L : Finset V := Finset.univ.filter (fun u => u ∈ B ∪ P ∧ κ u ∈ Kf) with hLdef
  have hLinj : Set.InjOn κ (↑L : Set V) := by
    intro u hu v hv huv
    exact hκinj u ((hLmem u).mp hu).1 v ((hLmem v).mp hv).1 huv
  have hLclique : G.IsClique (↑L : Set V) := by
    intro u hu v hv huv
    have hu' := (hLmem u).mp hu
    have hv' := (hLmem v).mp hv
    exact (hκadj u hu'.1 v hv'.1).mp
      (hKf.1 (Finset.mem_coe.mpr hu'.2) (Finset.mem_coe.mpr hv'.2)
        (fun h => huv (hκinj u hu'.1 v hv'.1 h)))
  have hsplit : Kf.filter (fun x => x ∉ Z) = L.image κ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hxK, hxZ⟩
      rcases hcover x with h | ⟨u, hu, rfl⟩
      · exact absurd h hxZ
      · exact ⟨u, (hLmem u).mpr ⟨hu, hxK⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨((hLmem u).mp hu).2, hκnotZ u ((hLmem u).mp hu).1⟩
  have hcard1 : (Kf.filter (fun x => x ∉ Z)).card = L.card := by
    rw [hsplit, Finset.card_image_of_injOn hLinj]
  have hcard2 : (Kf.filter (fun x => x ∈ Z)).card + (Kf.filter (fun x => x ∉ Z)).card
      = Kf.card := Finset.card_filter_add_card_filter_not _
  have hZbound : (Kf.filter (fun x => x ∈ Z)).card ≤ Z.ncard := by
    rw [Set.ncard_eq_toFinset_card' Z]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_filter] at hx
    simpa using hx.2
  by_cases hZmeet : ∃ w ∈ Kf, w ∈ Z
  · obtain ⟨w, hwK, hwZ⟩ := hZmeet
    have hLB₁ : (↑L : Set V) ⊆ B₁ := by
      intro u hu
      have hu' := (hLmem u).mp hu
      refine (hZκ w hwZ u hu'.1).mp (hKf.1 (Finset.mem_coe.mpr hwK)
        (Finset.mem_coe.mpr hu'.2) ?_)
      intro h
      exact (hκnotZ u hu'.1) (h ▸ hwZ)
    have hLs : L.card ≤ (G.induce B₁).cliqueNum :=
      card_le_cliqueNum_induce G hLB₁ hLclique
    omega
  · push Not at hZmeet
    have hempty : Kf.filter (fun x => x ∈ Z) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hZmeet x
    have hLt : L.card ≤ (G.induce (A ∪ B)).cliqueNum :=
      card_le_cliqueNum_induce G
        (fun u hu => hBPsub ((hLmem u).mp hu).1) hLclique
    rw [hempty, Finset.card_empty] at hcard2
    omega

/-- If a subset `U ⊆ B ∪ P` receives colours from `T` under `c ∘ κ`, then `ω(U) ≤ |T|`. -/
private theorem cliqueNum_le_card_of_color_subset {V : Type*} [Finite V]
    {G : SimpleGraph V} {B P U : Set V} {W' : Type*} {K' : SimpleGraph W'}
    {κ : V → W'} {α : Type*} (c : K'.Coloring α) {T : Finset α}
    (hκadj : ∀ u ∈ B ∪ P, ∀ v ∈ B ∪ P, (K'.Adj (κ u) (κ v) ↔ G.Adj u v))
    (hUBP : U ⊆ B ∪ P) (hUT : ∀ v ∈ U, c (κ v) ∈ T) :
    (G.induce U).cliqueNum ≤ T.card := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨K, hKsub, hKcl, hKcard⟩ := exists_clique_card_eq_cliqueNum G U
  rw [← hKcard]
  have hinj : Set.InjOn (fun u => c (κ u)) (↑K : Set V) := by
    intro u hu v hv huv
    by_contra hne
    exact c.valid ((hκadj u (hUBP (hKsub hu)) v (hUBP (hKsub hv))).mpr (hKcl hu hv hne)) huv
  calc K.card = (K.image (fun u => c (κ u))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := by
        refine Finset.card_le_card ?_
        intro γ hγ
        simp only [Finset.mem_image] at hγ
        obtain ⟨u, hu, rfl⟩ := hγ
        exact hUT u (hKsub (by simpa using hu))

private theorem split_of_kappa {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B B₁ P : Set V}
    (hPA : P ⊆ A) (hB₁B : B₁ ⊆ B)
    (hcompl : G.IsCompleteBetween B₁ (B \ B₁))
    {W' : Type*} [Finite W'] {K' : SimpleGraph W'}
    {Z : Set W'} {κ : V → W'}
    (hκinj : ∀ u ∈ B ∪ P, ∀ v ∈ B ∪ P, κ u = κ v → u = v)
    (hκnotZ : ∀ u ∈ B ∪ P, κ u ∉ Z)
    (hcover : ∀ x : W', x ∈ Z ∨ ∃ u ∈ B ∪ P, κ u = x)
    (hZcard : Z.ncard = (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum)
    (hst : (G.induce B₁).cliqueNum ≤ (G.induce (A ∪ B)).cliqueNum)
    (hZclique : K'.IsClique Z)
    (hκadj : ∀ u ∈ B ∪ P, ∀ v ∈ B ∪ P, (K'.Adj (κ u) (κ v) ↔ G.Adj u v))
    (hZκ : ∀ w ∈ Z, ∀ u ∈ B ∪ P, (K'.Adj w (κ u) ↔ u ∈ B₁))
    (hperf : K'.IsPerfect) :
    ∃ C : Set V, C ⊆ P ∧
      (G.induce (C ∪ B₁)).cliqueNum = (G.induce B₁).cliqueNum ∧
      (G.induce ((P \ C) ∪ (B \ B₁))).cliqueNum ≤
        (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W'
  classical
  have hωK' : K'.cliqueNum ≤ (G.induce (A ∪ B)).cliqueNum :=
    cliqueNum_le_of_kappa hPA hκinj hκnotZ hcover hZcard hst hκadj hZκ
  obtain ⟨c⟩ : K'.Colorable (G.induce (A ∪ B)).cliqueNum :=
    SimpleGraph.Colorable.mono hωK' (colorable_cliqueNum_of_isPerfect K' hperf)
  have hZFcard : Z.toFinset.card = Z.ncard := (Set.ncard_eq_toFinset_card' Z).symm
  have hcinjZ : Set.InjOn c (↑Z.toFinset : Set W') := by
    intro a ha b hb hab
    by_contra hne
    exact c.valid (hZclique (by simpa using ha) (by simpa using hb) hne) hab
  set cZ : Finset (Fin (G.induce (A ∪ B)).cliqueNum) := Z.toFinset.image c with hcZdef
  have hcZcard : cZ.card = Z.ncard := by
    rw [hcZdef, Finset.card_image_of_injOn hcinjZ, hZFcard]
  set S : Finset (Fin (G.induce (A ∪ B)).cliqueNum) := Finset.univ \ cZ with hSdef
  have hSiff : ∀ γ, γ ∈ S ↔ γ ∉ cZ := by intro γ; simp [hSdef]
  have hScard : S.card = (G.induce B₁).cliqueNum := by
    rw [hSdef, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcZcard, hZcard]
    omega
  have hB₁S : ∀ u ∈ B₁, c (κ u) ∈ S := by
    intro u hu
    rw [hSiff, hcZdef]
    simp only [Finset.mem_image]
    rintro ⟨w, hw, hcw⟩
    have hwZ : w ∈ Z := by simpa using hw
    exact c.valid ((hZκ w hwZ u (Or.inl (hB₁B hu))).mpr hu) hcw
  have hSonB₁ : ∀ γ ∈ S, ∃ u ∈ B₁, c (κ u) = γ := by
    obtain ⟨K₀, hK₀B₁, hK₀cl, hK₀card⟩ := exists_clique_card_eq_cliqueNum G B₁
    have hinj : Set.InjOn (fun u => c (κ u)) (↑K₀ : Set V) := by
      intro u hu v hv huv
      by_contra hne
      exact c.valid ((hκadj u (Or.inl (hB₁B (hK₀B₁ hu))) v
        (Or.inl (hB₁B (hK₀B₁ hv)))).mpr (hK₀cl hu hv hne)) huv
    have himg : K₀.image (fun u => c (κ u)) ⊆ S := by
      intro γ hγ
      simp only [Finset.mem_image] at hγ
      obtain ⟨u, hu, rfl⟩ := hγ
      exact hB₁S u (hK₀B₁ (by simpa using hu))
    have hcard : (K₀.image (fun u => c (κ u))).card = S.card := by
      rw [Finset.card_image_of_injOn hinj, hK₀card, hScard]
    have heq : K₀.image (fun u => c (κ u)) = S :=
      Finset.eq_of_subset_of_card_le himg (le_of_eq hcard.symm)
    intro γ hγ
    rw [← heq] at hγ
    simp only [Finset.mem_image] at hγ
    obtain ⟨u, hu, huγ⟩ := hγ
    exact ⟨u, hK₀B₁ (by simpa using hu), huγ⟩
  have hBnotB₁ : ∀ v ∈ B \ B₁, c (κ v) ∉ S := by
    intro v hv hcv
    obtain ⟨u, huB₁, hu⟩ := hSonB₁ _ hcv
    exact c.valid ((hκadj u (Or.inl (hB₁B huB₁)) v (Or.inl hv.1)).mpr (hcompl huB₁ hv)) hu
  refine ⟨{v | v ∈ P ∧ c (κ v) ∈ S}, fun v hv => hv.1, ?_, ?_⟩
  · refine le_antisymm ?_ (cliqueNum_induce_mono G Set.subset_union_right)
    rw [← hScard]
    refine cliqueNum_le_card_of_color_subset c hκadj ?_ ?_
    · rintro v (hv | hv)
      · exact Or.inr hv.1
      · exact Or.inl (hB₁B hv)
    · rintro v (hv | hv)
      · exact hv.2
      · exact hB₁S v hv
  · rw [← hZcard, ← hcZcard]
    refine cliqueNum_le_card_of_color_subset c hκadj ?_ ?_
    · rintro v (hv | hv)
      · exact Or.inr hv.1
      · exact Or.inl hv.1
    · rintro v (hv | hv)
      · by_contra hc
        exact hv.2 ⟨hv.1, (hSiff _).mpr hc⟩
      · by_contra hc
        exact hBnotB₁ v hv ((hSiff _).mpr hc)

/-- Adding one vertex to `B ∪ P` yields strictly fewer vertices than `G` because `A \ P` has at
least two vertices. -/
private theorem card_adjoin_subset_lt {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : MinimumImperfect G) {A B P : Set V}
    (hskew : IsSkewPartition G A B) (hP : IsComponent G A P) :
    Nat.card ↥(Sum.inl '' (B ∪ P) ∪ ({Sum.inr ()} : Set (V ⊕ Unit))) < Nat.card V := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hABuniv, hABdisj, hAnotconn, hBnotanti⟩ := hskew
  set W : Set (V ⊕ Unit) := Sum.inl '' (B ∪ P) ∪ {Sum.inr ()} with hWdef
  have hWncard : W.ncard = (B ∪ P).ncard + 1 := by
    rw [hWdef, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton]
    rw [Set.disjoint_left]
    rintro x ⟨u, -, rfl⟩ hx
    exact Sum.inl_ne_inr hx
  have hUniv : (Set.univ : Set V) = (B ∪ P) ∪ (A \ P) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_sdiff, true_iff]
    rcases (hABuniv ▸ Set.mem_univ x : x ∈ A ∪ B) with h | h
    · by_cases hxP : x ∈ P
      · exact Or.inl (Or.inr hxP)
      · exact Or.inr ⟨h, hxP⟩
    · exact Or.inl (Or.inl h)
  have hcardV : Fintype.card V = (B ∪ P).ncard + (A \ P).ncard := by
    have h1 : (Set.univ : Set V).ncard = Fintype.card V := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [← h1, hUniv, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
    rw [Set.disjoint_left]
    rintro x (hx | hx) ⟨hxA, hxP⟩
    · exact (Set.disjoint_left.mp hABdisj hxA) hx
    · exact hxP hx
  have htwo : 2 ≤ (A \ P).ncard := by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_two_mem_sdiff hG ⟨hABuniv, hABdisj, hAnotconn, hBnotanti⟩ hP
    have hsub : ({a, b} : Set V) ⊆ A \ P := by
      rintro x (rfl | rfl)
      · exact ha
      · exact hb
    calc 2 = ({a, b} : Set V).ncard := (Set.ncard_pair hab).symm
      _ ≤ (A \ P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

/-- Let `G` be minimum imperfect with a balanced skew partition `(A, B)`, let `B₁` be an
anticomponent of `B`, and let `P` be a component of `A`. Write `s = ω(B₁)` and `t = ω(A ∪ B)`. Then
there is `C ⊆ P` with `ω(C ∪ B₁) = s` and `ω((P \ C) ∪ (B \ B₁)) ≤ t − s`. -/
theorem exists_subset_cliqueNum_split {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : MinimumImperfect G) {A B : Set V}
    (hAB : IsBalancedSkewPartition G A B) {B₁ : Set V}
    (hB₁ : IsAnticomponent G B B₁) {P : Set V} (hP : IsComponent G A P) :
    ∃ C : Set V, C ⊆ P ∧
      (G.induce (C ∪ B₁)).cliqueNum = (G.induce B₁).cliqueNum ∧
      (G.induce ((P \ C) ∪ (B \ B₁))).cliqueNum ≤
        (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hskew, hbal⟩ := hAB
  obtain ⟨hABuniv, hABdisj, hAnotconn, hBnotanti⟩ := hskew
  have hPA : P ⊆ A := hP.1
  have hB₁B : B₁ ⊆ B := hB₁.1
  have hcompl : G.IsCompleteBetween B₁ (B \ B₁) := complete_sdiff_of_isAnticomponent G hB₁
  have hst : (G.induce B₁).cliqueNum < (G.induce (A ∪ B)).cliqueNum :=
    lt_of_lt_of_le (cliqueNum_lt_of_isAnticomponent G hB₁ hBnotanti)
      (cliqueNum_induce_mono G Set.subset_union_right)
  have hBergeG' : IsBerge (adjoinVertex G B₁) :=
    berge_adjoinVertex (minimumImperfect_berge hG) hABuniv hbal hB₁
  set W : Set (V ⊕ Unit) := Sum.inl '' (B ∪ P) ∪ {Sum.inr ()} with hWdef
  have hWmem : ∀ u : V, u ∈ B ∪ P → (Sum.inl u : V ⊕ Unit) ∈ W := fun u h => Or.inl ⟨u, h, rfl⟩
  have hcardW : Nat.card ↥W < Nat.card V :=
    card_adjoin_subset_lt hG ⟨hABuniv, hABdisj, hAnotconn, hBnotanti⟩ hP
  have hHperf : ((adjoinVertex G B₁).induce W).IsPerfect :=
    isPerfect_of_berge_of_card_lt hG _ (hBergeG'.induce W) hcardW
  obtain ⟨W', hFin, hDec, K', Z, ζ, hζinj, hζdisj, hζcover, hZcard, hZclique,
    hζadj, hZadj, hζperf⟩ :=
    exists_blowup ((adjoinVertex G B₁).induce W)
      (⟨Sum.inr (), Or.inr rfl⟩ : ↥W)
      (show 1 ≤ (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum by omega)
  let : Fintype W' := hFin
  let : DecidableEq W' := hDec
  obtain ⟨z₀, hz₀⟩ : Z.Nonempty := (Set.ncard_pos (Set.toFinite Z)).mp (by omega)
  have hne : ∀ (u : V) (h : u ∈ B ∪ P),
      (⟨Sum.inl u, hWmem u h⟩ : ↥W) ≠ (⟨Sum.inr (), Or.inr rfl⟩ : ↥W) :=
    fun u h hh => Sum.inl_ne_inr (congrArg Subtype.val hh)
  set κ : V → W' := fun u =>
    if h : u ∈ B ∪ P then ζ ⟨⟨Sum.inl u, hWmem u h⟩, hne u h⟩ else z₀ with hκdef
  have hκval : ∀ (u : V) (h : u ∈ B ∪ P),
      κ u = ζ ⟨⟨Sum.inl u, hWmem u h⟩, hne u h⟩ := by
    intro u h
    rw [hκdef]
    exact dite_eq_left h
  refine split_of_kappa (G := G) (A := A) (B := B) (B₁ := B₁) (P := P)
    hPA hB₁B hcompl (K' := K') (Z := Z) (κ := κ) ?_ ?_ ?_ hZcard (le_of_lt hst)
    hZclique ?_ ?_ (hζperf hHperf)
  · intro u hu v hv huv
    rw [hκval u hu, hκval v hv] at huv
    exact Sum.inl_injective (congrArg Subtype.val (congrArg Subtype.val (hζinj huv)))
  · intro u hu
    rw [hκval u hu]
    exact Set.disjoint_left.mp hζdisj ⟨_, rfl⟩
  · intro x
    rcases (hζcover ▸ Set.mem_univ x : x ∈ Set.range ζ ∪ Z) with ⟨a, rfl⟩ | hxZ
    · refine Or.inr ?_
      obtain ⟨u, hu, hval⟩ : ∃ u : V, u ∈ B ∪ P ∧ (a : ↥W).1 = Sum.inl u := by
        obtain ⟨⟨y, hyW⟩, hyne⟩ := a
        rcases y with y | uu
        · rcases hyW with ⟨u, hu, heq⟩ | hs
          · exact ⟨y, (Sum.inl_injective heq) ▸ hu, rfl⟩
          · exact absurd hs (by simp)
        · exact absurd (Subtype.ext (by cases uu; rfl)) hyne
      refine ⟨u, hu, ?_⟩
      rw [hκval u hu]
      congr 1
      exact Subtype.ext (Subtype.ext hval.symm)
    · exact Or.inl hxZ
  · intro u hu v hv
    rw [hκval u hu, hκval v hv]
    exact hζadj _ _
  · intro w hw u hu
    rw [hκval u hu]
    exact hZadj w hw _

end PaperLib.PerfectGraph
