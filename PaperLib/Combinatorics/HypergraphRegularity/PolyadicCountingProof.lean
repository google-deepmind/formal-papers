module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicCountingTools

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Proof of the Dense Hypergraph Counting Lemma

Completes the (under standard Lean axioms) induction on uniformity `k ≥ 2` for the
Nagle–Rödl–Schacht
/ Gowers dense
hypergraph counting lemma (`dense_hypergraph_counting_proof`), using the shadow, clique-restriction,
and doubled-pattern constructions glued along an edge `e` together with the sampling and telescoping
tools from `PolyadicCountingTools`.
-/

public section

open Finset

namespace TauCeti

namespace HypergraphComplex

open PolyadicCounting

/-! ### Shadow, clique restriction, and doubled pattern constructions (`k → k + 1`) -/

section InductiveConstructions

private lemma filter_powersetCard_eq_coveredSets {k m : ℕ} (F : UniformHypergraph k (Fin m))
    (j : ℕ) :
    ((univ : Finset (Fin m)).powersetCard j).filter (fun S ↦ ∃ e ∈ F.edges, S ⊆ e) =
      coveredSets F j := by
  ext S
  simp [mem_coveredSets]

private def shadow {k m : ℕ} (F : UniformHypergraph (k + 1) (Fin m)) :
    UniformHypergraph k (Fin m) where
  edges := coveredSets F k
  edge_card _ hS := (mem_coveredSets.mp hS).1

private lemma coveredSets_shadow {k m : ℕ} (F : UniformHypergraph (k + 1) (Fin m))
    {j : ℕ} (hj : j ≤ k) :
    coveredSets (shadow F) j = coveredSets F j := by
  ext S
  simp only [mem_coveredSets, shadow]
  constructor
  · rintro ⟨hSj, T, ⟨-, e, heF, hTe⟩, hST⟩
    exact ⟨hSj, e, heF, hST.trans hTe⟩
  · rintro ⟨hSj, e, heF, hSe⟩
    have hnot : ¬ e ⊆ S := fun hsub ↦ by
      have hle := card_le_card hsub
      rw [F.edge_card e heF, hSj] at hle
      omega
    obtain ⟨x, hxe, hxS⟩ := not_subset.mp hnot
    refine ⟨hSj, e.erase x, ⟨?_, e, heF, erase_subset x e⟩, ?_⟩
    · rw [card_erase_of_mem hxe, F.edge_card e heF]; omega
    · exact subset_erase.mpr ⟨hSe, hxS⟩

private lemma expectedPartiteCopies_shadow {k m n : ℕ} (hk : 2 ≤ k)
    (F : UniformHypergraph (k + 1) (Fin m)) (d : ℕ → ℝ) :
    expectedPartiteCopies (shadow F) n d (fun _ ↦ d k) =
      (n : ℝ) ^ m * ∏ j ∈ Icc 2 k, (d j) ^ #(coveredSets F j) := by
  rw [expectedPartiteCopies_def, prod_const]
  simp_rw [filter_powersetCard_eq_coveredSets]
  have hIcc : Icc 2 k = insert k (Icc 2 (k - 1)) := by
    ext j; simp only [mem_insert, mem_Icc]; omega
  have hk_notMem : k ∉ Icc 2 (k - 1) := by simp only [mem_Icc]; omega
  rw [hIcc, prod_insert hk_notMem]
  have hprod_eq : ∏ j ∈ Icc 2 (k - 1), (d j) ^ #(coveredSets (shadow F) j) =
      ∏ j ∈ Icc 2 (k - 1), (d j) ^ #(coveredSets F j) :=
    prod_congr rfl fun j hj ↦ by
      rw [coveredSets_shadow F ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))]
  have hed : (shadow F).edges = coveredSets F k := rfl
  rw [hprod_eq, hed]
  ring

private def truncateComplex {k : ℕ} {V : Type*} (J : HypergraphComplex (k + 1) V) :
    HypergraphComplex k V where
  faces j hj := J.faces j (hj.trans (Nat.le_succ k))
  face_card j hj := J.face_card j (hj.trans (Nat.le_succ k))
  down_closed j hj s hs t hts htk :=
    J.down_closed j (hj.trans (Nat.le_succ k)) s hs t hts (htk.trans (Nat.le_succ k))
  empty_mem := J.empty_mem

private lemma isPartiteComplex_truncateComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex (k + 1) V} {P : Fin m → Finset V} (hpart : J.IsPartiteComplex P) :
    (truncateComplex J).IsPartiteComplex P := by
  rcases isPartiteComplex_iff.mp hpart with ⟨hdisj, hfaces, h1⟩
  exact isPartiteComplex_iff.mpr
    ⟨hdisj, fun j hj ↦ hfaces j (hj.trans (Nat.le_succ k)), fun _ ↦ h1 (by omega)⟩

private lemma isPartitePolyadicRegular_truncateComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex (k + 1) V} {P : Fin m → Finset V}
    {S : Finset (Fin m)} {hS : #S ≤ k} {δ d : ℝ} {r : ℕ}
    (hreg : J.IsPartitePolyadicRegular P S (hS.trans (Nat.le_succ k)) δ d r) :
    (truncateComplex J).IsPartitePolyadicRegular P S hS δ d r := by
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  have hK : (truncateComplex J).partiteSupportedCliques P S hS =
      J.partiteSupportedCliques P S (hS.trans (Nat.le_succ k)) := by
    ext M; simp [truncateComplex]
  rw [hK]; exact hreg

private lemma canonicalPartiteCopies_truncateComplex_shadow {k m : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex (k + 1) V) (P : Fin m → Finset V)
    (F : UniformHypergraph (k + 1) (Fin m)) :
    (truncateComplex J).canonicalPartiteCopies P (shadow F) = partialCopies J P F ∅ := by
  ext v
  simp [mem_canonicalPartiteCopies, mem_partialCopies, truncateComplex, shadow]

private def restrictComplex {k : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex (k + 1) V) (P_e : Fin (k + 1) → Finset V) :
    HypergraphComplex k V where
  faces j hj := (J.faces j (hj.trans (Nat.le_succ k))).filter fun f ↦ f ⊆ univ.biUnion P_e
  face_card j _ s hs := J.face_card j _ s (mem_filter.mp hs).1
  down_closed j _ s hs t hts htk :=
    mem_filter.mpr ⟨J.down_closed j _ s (mem_filter.mp hs).1 t hts (htk.trans (Nat.le_succ k)),
      hts.trans (mem_filter.mp hs).2⟩
  empty_mem := mem_filter.mpr ⟨J.empty_mem, empty_subset _⟩

private lemma isPartiteComplex_restrictComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex (k + 1) V} {P : Fin m → Finset V} (hpart : J.IsPartiteComplex P)
    {e : Finset (Fin m)} (σ : Fin (k + 1) ≃ {i : Fin m // i ∈ e}) :
    (restrictComplex J (fun a ↦ P (σ a).val)).IsPartiteComplex (fun a ↦ P (σ a).val) := by
  rcases isPartiteComplex_iff.mp hpart with ⟨hdisj, hfaces, h1⟩
  set P_e : Fin (k + 1) → Finset V := fun a ↦ P (σ a).val
  have hinj : Function.Injective (fun a ↦ (σ a).val) :=
    Subtype.val_injective.comp σ.injective
  refine isPartiteComplex_iff.mpr ⟨fun a b hab ↦ hdisj (hinj.ne hab), fun j hj f hf ↦ ?_,
    fun _ ↦ ?_⟩
  · rcases mem_filter.mp hf with ⟨hfJ, hfU⟩
    exact ⟨hfU, fun a ↦ (hfaces j (hj.trans (Nat.le_succ k)) f hfJ).2 (σ a).val⟩
  · ext f
    simp only [restrictComplex, mem_filter, h1 (by omega : 1 ≤ k + 1), mem_powersetCard]
    have hUsub : univ.biUnion P_e ⊆ univ.biUnion P :=
      biUnion_subset.mpr fun a _ ↦ subset_biUnion_of_mem P (mem_univ (σ a).val)
    exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub.trans hUsub, hc⟩, hsub⟩⟩

private lemma isPartitePolyadicRegular_restrictComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex (k + 1) V} {P : Fin m → Finset V}
    {e : Finset (Fin m)} (σ : Fin (k + 1) ≃ {i : Fin m // i ∈ e})
    {S : Finset (Fin (k + 1))} {hS : #S ≤ k} {δ d : ℝ} {r : ℕ}
    (hreg : J.IsPartitePolyadicRegular P (S.image fun a ↦ (σ a).val)
      (by
        have hinj : Function.Injective (fun a ↦ (σ a).val) := Subtype.val_injective.comp σ.injective
        rw [card_image_of_injective S hinj]
        exact hS.trans (Nat.le_succ k)) δ d r) :
    (restrictComplex J (fun a ↦ P (σ a).val)).IsPartitePolyadicRegular (fun a ↦ P (σ a).val)
      S hS δ d r := by
  set P_e : Fin (k + 1) → Finset V := fun a ↦ P (σ a).val
  set S' : Finset (Fin m) := S.image fun a ↦ (σ a).val
  have hinj : Function.Injective (fun a ↦ (σ a).val) := Subtype.val_injective.comp σ.injective
  have hScard : #S' = #S := card_image_of_injective S hinj
  have hbiU_eq : S.biUnion P_e = S'.biUnion P := by
    ext v; simp [P_e, S']
  have hcliques_eq : ∀ G : Finset (Finset V), partiteCliques P_e S G = partiteCliques P S' G := by
    intro G
    ext M
    simp only [mem_partiteCliques, hbiU_eq, hScard, S', mem_image]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    exact ⟨fun h i ⟨a, ha, hEq⟩ ↦ hEq ▸ h a ha, fun h a ha ↦ h (σ a).val ⟨a, ha, rfl⟩⟩
  have hS'le : #S' ≤ k + 1 := hScard ▸ hS.trans (Nat.le_succ k)
  have hK_eq : (restrictComplex J P_e).partiteSupportedCliques P_e S hS =
      J.partiteSupportedCliques P S' hS'le := by
    ext M
    simp only [mem_partiteSupportedCliques, hbiU_eq, hScard]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i hi ↦ ?_, fun g hg ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun a ha ↦ ?_, fun g hg ↦ ?_⟩⟩
    · rcases mem_image.mp hi with ⟨a, ha, rfl⟩; exact h2 a ha
    · have hg' : g ∈ (restrictComplex J P_e).faces (#S - 1) ((Nat.sub_le #S 1).trans hS) := h3 hg
      exact (mem_filter.mp hg').1
    · exact h2 (σ a).val (mem_image_of_mem _ ha)
    · have hgJ : g ∈ J.faces (#S - 1) ((Nat.sub_le #S 1).trans (hS.trans (Nat.le_succ k))) := h3 hg
      have hgsub : g ⊆ univ.biUnion P_e :=
        (mem_powersetCard.mp hg).1.trans
          ((mem_powersetCard.mp h1).1.trans (by
            rw [← hbiU_eq]; exact biUnion_subset_biUnion_of_subset_left P_e (subset_univ S)))
      exact mem_filter.mpr ⟨hgJ, hgsub⟩
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Q hQ hpos hge
  have hQ' : ∀ s, Q s ⊆ J.faces (#S' - 1) ((Nat.sub_le #S' 1).trans hS'le) := fun s f hf ↦ by
    have hf' := (mem_filter.mp (hQ s hf)).1
    rwa [faces_eq_of_eq J (by rw [hScard] : #S' - 1 = #S - 1)]
  have hU_eq : (univ.biUnion fun s ↦ partiteCliques P_e S (Q s)) =
      (univ.biUnion fun s ↦ partiteCliques P S' (Q s)) :=
    biUnion_congr rfl fun s _ ↦ hcliques_eq (Q s)
  have hI_eq : (restrictComplex J P_e).faces #S hS ∩
        (univ.biUnion fun s ↦ partiteCliques P_e S (Q s)) =
      J.faces #S' hS'le ∩ (univ.biUnion fun s ↦ partiteCliques P S' (Q s)) := by
    rw [hU_eq]
    ext M
    simp only [mem_inter, restrictComplex, mem_filter]
    refine ⟨fun ⟨⟨hMJ, _⟩, hMU⟩ ↦ ⟨by rwa [faces_eq_of_eq J hScard], hMU⟩,
      fun ⟨hMJ, hMU⟩ ↦ ⟨⟨by rwa [faces_eq_of_eq J hScard.symm], ?_⟩, hMU⟩⟩
    rcases mem_biUnion.mp hMU with ⟨s, _, hs⟩
    exact (mem_powersetCard.mp (mem_partiteCliques.mp hs).1).1.trans
      (by rw [← hbiU_eq]; exact biUnion_subset_biUnion_of_subset_left P_e (subset_univ S))
  rw [hI_eq, hU_eq]
  rw [hU_eq] at hpos hge
  rw [hK_eq] at hge
  exact hreg Q hQ' hpos hge

private lemma card_canonicalPartiteCopies_restrictComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex (k + 1) V) (P : Fin m → Finset V) (hpart : J.IsPartiteComplex P)
    {e : Finset (Fin m)} (he : #e = k + 1) (σ : Fin (k + 1) ≃ {i : Fin m // i ∈ e}) :
    #((restrictComplex J (fun a ↦ P (σ a).val)).canonicalPartiteCopies (fun a ↦ P (σ a).val)
        (UniformHypergraph.complete k (Fin (k + 1)))) =
      #(J.partiteSupportedCliques P e he.le) := by
  have hdisj := (isPartiteComplex_iff.mp hpart).1
  set P_e : Fin (k + 1) → Finset V := fun a ↦ P (σ a).val
  have hdisj_e : Pairwise fun a b ↦ Disjoint (P_e a) (P_e b) :=
    fun a b hab ↦ hdisj ((Subtype.val_injective.comp σ.injective).ne hab)
  have hEq : J.partiteSupportedCliques P e he.le =
      ((restrictComplex J P_e).canonicalPartiteCopies P_e
        (UniformHypergraph.complete k (Fin (k + 1)))).image (fun w ↦ univ.image w) := by
    ext M
    simp only [mem_partiteSupportedCliques, mem_image, mem_canonicalPartiteCopies,
      UniformHypergraph.mem_edges_complete]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨u, hu, rfl⟩ := (mem_transversal_iff_exists_insideBox hdisj).mp ⟨h1, h2⟩
      let w : Fin (k + 1) → V := fun a ↦ u (σ a)
      have hw_img : univ.image w = univ.image u := by
        ext v
        simp only [mem_image, mem_univ, true_and, w]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨x, hx⟩ ↦ ⟨σ.symm x, by simpa using hx⟩⟩
      refine ⟨w, ⟨fun a ↦ mem_insideBox.mp hu (σ a), fun T hTk ↦ ?_⟩, hw_img⟩
      have hwinj : Function.Injective w :=
        (insideBox_injective hdisj hu).comp σ.injective
      have hTimg_sub : T.image w ⊆ univ.image u := by
        rw [← hw_img]; exact image_subset_image (subset_univ T)
      have hTcard : #(T.image w) = #e - 1 := by
        rw [card_image_of_injective T hwinj, hTk, he]; omega
      have hTJ : T.image w ∈ J.faces (#e - 1) ((Nat.sub_le #e 1).trans he.le) :=
        h3 (mem_powersetCard.mpr ⟨hTimg_sub, hTcard⟩)
      refine mem_filter.mpr ⟨?_, fun v hv ↦ ?_⟩
      · rwa [faces_eq_of_eq J (by omega : k = #e - 1)]
      · rcases mem_image.mp hv with ⟨a, _, rfl⟩
        exact mem_biUnion.mpr ⟨a, mem_univ a, mem_insideBox.mp hu (σ a)⟩
    · rintro ⟨w, ⟨hwP, hwE⟩, rfl⟩
      let u : {i : Fin m // i ∈ e} → V := fun x ↦ w (σ.symm x)
      have hu_box : u ∈ insideBox P e := mem_insideBox.mpr fun x ↦ by
        simpa [u, P_e] using hwP (σ.symm x)
      have hw_img : univ.image w = univ.image u := by
        ext v
        simp only [mem_image, mem_univ, true_and, u]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, by simpa using ha⟩, fun ⟨x, hx⟩ ↦ ⟨σ.symm x, hx⟩⟩
      have htr := (mem_transversal_iff_exists_insideBox hdisj).mpr ⟨u, hu_box, hw_img⟩
      refine ⟨htr.1, htr.2, fun g hg ↦ ?_⟩
      rcases mem_powersetCard.mp hg with ⟨hgsub, hgcard⟩
      have hwinj : Function.Injective w := fun a b hab ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_e hne) (hwP a) (hab ▸ hwP b)
      let T : Finset (Fin (k + 1)) := univ.filter fun a ↦ w a ∈ g
      have hTimg : T.image w = g := by
        ext v
        simp only [T, mem_image, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha, fun hv ↦ ?_⟩
        rcases mem_image.mp (hgsub hv) with ⟨a, _, rfl⟩
        exact ⟨a, hv, rfl⟩
      have hTcard : #T = k := by
        rw [← card_image_of_injective T hwinj, hTimg, hgcard, he]; omega
      have hTJ := (mem_filter.mp (hwE T hTcard)).1
      rw [← hTimg, faces_eq_of_eq J (by omega : #e - 1 = k)]
      exact hTJ
  rw [hEq, card_image_of_injOn]
  intro w₁ hw₁ w₂ hw₂ hEq'
  dsimp only at hEq'
  have hw₁' := (mem_canonicalPartiteCopies.mp (mem_coe.mp hw₁)).1
  have hw₂' := (mem_canonicalPartiteCopies.mp (mem_coe.mp hw₂)).1
  ext a
  have hmem : w₁ a ∈ univ.image w₂ := hEq' ▸ mem_image_of_mem w₁ (mem_univ a)
  rcases mem_image.mp hmem with ⟨b, _, hb⟩
  have hab : a = b := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj_e hne) (hw₁' a) (hb ▸ hw₂' b)
  exact hab ▸ hb.symm

private lemma expectedPartiteCopies_complete_clique {k m n : ℕ} (hk : 2 ≤ k)
    (F : UniformHypergraph (k + 1) (Fin m)) {e : Finset (Fin m)} (he : e ∈ F.edges) (d : ℕ → ℝ) :
    expectedPartiteCopies (UniformHypergraph.complete k (Fin (k + 1))) n d (fun _ ↦ d k) =
      (n : ℝ) ^ (k + 1) * ∏ j ∈ Icc 2 k, (d j) ^ #((coveredSets F j).filter (· ⊆ e)) := by
  have hcov_comp : ∀ j ≤ k,
      #(((univ : Finset (Fin (k + 1))).powersetCard j).filter fun S ↦
          ∃ T ∈ (UniformHypergraph.complete k (Fin (k + 1))).edges, S ⊆ T) =
        #((coveredSets F j).filter (· ⊆ e)) := by
    intro j hj
    have hL : ((univ : Finset (Fin (k + 1))).powersetCard j).filter (fun S ↦
          ∃ T ∈ (UniformHypergraph.complete k (Fin (k + 1))).edges, S ⊆ T) =
        (univ : Finset (Fin (k + 1))).powersetCard j := by
      refine filter_true_of_mem fun S hS ↦ ?_
      have hSj : #S = j := (mem_powersetCard.mp hS).2
      have hne : (univ \ S).Nonempty := by
        rw [← card_pos, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hSj]; omega
      obtain ⟨x, hx⟩ := hne
      refine ⟨univ.erase x, UniformHypergraph.mem_edges_complete.mpr ?_,
        subset_erase.mpr ⟨subset_univ S, (mem_sdiff.mp hx).2⟩⟩
      rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]; omega
    have hR : (coveredSets F j).filter (· ⊆ e) = e.powersetCard j := by
      ext S
      simp only [mem_coveredSets, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨hSj, _⟩, hSe⟩ ↦ ⟨hSe, hSj⟩, fun ⟨hSe, hSj⟩ ↦ ⟨⟨hSj, e, he, hSe⟩, hSe⟩⟩
    rw [hL, hR, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, F.edge_card e he]
  rw [expectedPartiteCopies_def, prod_const, UniformHypergraph.card_edges_complete,
    Fintype.card_fin]
  have hIcc : Icc 2 k = insert k (Icc 2 (k - 1)) := by
    ext j; simp only [mem_insert, mem_Icc]; omega
  have hk_notMem : k ∉ Icc 2 (k - 1) := by simp only [mem_Icc]; omega
  rw [hIcc, prod_insert hk_notMem]
  have hk_card : #((coveredSets F k).filter (· ⊆ e)) = (k + 1).choose k := by
    have hR : (coveredSets F k).filter (· ⊆ e) = e.powersetCard k := by
      ext S
      simp only [mem_coveredSets, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨hSk, _⟩, hSe⟩ ↦ ⟨hSe, hSk⟩, fun ⟨hSe, hSk⟩ ↦ ⟨⟨hSk, e, he, hSe⟩, hSe⟩⟩
    rw [hR, card_powersetCard, F.edge_card e he]
  rw [hk_card, prod_congr rfl fun j hj ↦ by
    rw [hcov_comp j ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))]]
  ring

/-! #### Doubled pattern and complex glued along an edge `e` -/

private abbrev DblIdx {m : ℕ} (e : Finset (Fin m)) :=
  {i : Fin m // i ∈ e} ⊕ ({i : Fin m // i ∉ e} ⊕ {i : Fin m // i ∉ e})

private noncomputable def dblN {m : ℕ} (e : Finset (Fin m)) : ℕ :=
  Fintype.card (DblIdx e)

private lemma dblN_eq {m : ℕ} (e : Finset (Fin m)) :
    dblN e = #e + 2 * (m - #e) := by
  dsimp only [dblN, DblIdx]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype_compl,
    Fintype.card_coe, Fintype.card_fin]
  omega

private noncomputable def dblEquiv {m : ℕ} (e : Finset (Fin m)) : Fin (dblN e) ≃ DblIdx e :=
  (Fintype.equivFin (DblIdx e)).symm

private def dblProj {m : ℕ} {e : Finset (Fin m)} : DblIdx e → Fin m
  | Sum.inl x => x.val
  | Sum.inr (Sum.inl x) => x.val
  | Sum.inr (Sum.inr x) => x.val

private def dblTag {m : ℕ} {e : Finset (Fin m)} : DblIdx e → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr _) => true

private lemma dblProj_tag_injective {m : ℕ} (e : Finset (Fin m)) :
    Function.Injective fun a : Fin (dblN e) ↦ (dblProj (dblEquiv e a), dblTag (dblEquiv e a)) := by
  intro a b h
  apply (dblEquiv e).injective
  simp only [Prod.mk.injEq] at h
  rcases h1 : dblEquiv e a with x | (x | x) <;> rcases h2 : dblEquiv e b with y | (y | y) <;>
    simp only [h1, h2, dblProj, dblTag, Bool.false_eq_true, Bool.true_eq_false, and_false] at h
  · exact congrArg Sum.inl (Subtype.ext h.1)
  · exact absurd (h.1 ▸ x.property) y.property
  · exact absurd (h.1.symm ▸ y.property) x.property
  · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Subtype.ext h.1)
  · exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Subtype.ext h.1)

private noncomputable def dblEmb₁ {m : ℕ} (e : Finset (Fin m)) : Fin m ↪ Fin (dblN e) where
  toFun i := (dblEquiv e).symm (if hi : i ∈ e then Sum.inl ⟨i, hi⟩ else Sum.inr (Sum.inl ⟨i, hi⟩))
  inj' i j h := by
    have h' := (dblEquiv e).symm.injective h
    have hp := congrArg dblProj h'
    split_ifs at hp <;> simpa [dblProj] using hp

private noncomputable def dblEmb₂ {m : ℕ} (e : Finset (Fin m)) : Fin m ↪ Fin (dblN e) where
  toFun i := (dblEquiv e).symm (if hi : i ∈ e then Sum.inl ⟨i, hi⟩ else Sum.inr (Sum.inr ⟨i, hi⟩))
  inj' i j h := by
    have h' := (dblEquiv e).symm.injective h
    have hp := congrArg dblProj h'
    split_ifs at hp <;> simpa [dblProj] using hp

private lemma dblEmb₁_apply {m : ℕ} (e : Finset (Fin m)) (i : Fin m) :
    dblEmb₁ e i = (dblEquiv e).symm
      (if hi : i ∈ e then Sum.inl ⟨i, hi⟩ else Sum.inr (Sum.inl ⟨i, hi⟩)) := rfl

private lemma dblEmb₂_apply {m : ℕ} (e : Finset (Fin m)) (i : Fin m) :
    dblEmb₂ e i = (dblEquiv e).symm
      (if hi : i ∈ e then Sum.inl ⟨i, hi⟩ else Sum.inr (Sum.inr ⟨i, hi⟩)) := rfl

private lemma dblProj_emb₁ {m : ℕ} (e : Finset (Fin m)) (i : Fin m) :
    dblProj (dblEquiv e (dblEmb₁ e i)) = i := by
  rw [dblEmb₁_apply, Equiv.apply_symm_apply]
  split_ifs <;> rfl

private lemma dblProj_emb₂ {m : ℕ} (e : Finset (Fin m)) (i : Fin m) :
    dblProj (dblEquiv e (dblEmb₂ e i)) = i := by
  rw [dblEmb₂_apply, Equiv.apply_symm_apply]
  split_ifs <;> rfl

private lemma dblEmb₁_eq_dblEmb₂_iff {m : ℕ} (e : Finset (Fin m)) (i j : Fin m) :
    dblEmb₁ e i = dblEmb₂ e j ↔ i = j ∧ i ∈ e := by
  constructor
  · intro h
    have hij : i = j := by
      have hp := congrArg (fun a ↦ dblProj (dblEquiv e a)) h
      rwa [dblProj_emb₁, dblProj_emb₂] at hp
    subst hij
    refine ⟨rfl, ?_⟩
    by_contra hi
    rw [dblEmb₁_apply, dblEmb₂_apply] at h
    have h' := (dblEquiv e).symm.injective h
    simp [hi] at h'
  · rintro ⟨rfl, hi⟩
    rw [dblEmb₁_apply, dblEmb₂_apply]
    simp [hi]

private noncomputable def doublePattern {k m : ℕ} (F : UniformHypergraph (k + 1) (Fin m))
    (e : Finset (Fin m)) : UniformHypergraph k (Fin (dblN e)) where
  edges := (shadow F).edges.image (Finset.map (dblEmb₁ e)) ∪
    (shadow F).edges.image (Finset.map (dblEmb₂ e))
  edge_card S' hS' := by
    rcases mem_union.mp hS' with h1 | h2
    · rcases mem_image.mp h1 with ⟨S, hS, rfl⟩
      rw [card_map]; exact (shadow F).edge_card S hS
    · rcases mem_image.mp h2 with ⟨S, hS, rfl⟩
      rw [card_map]; exact (shadow F).edge_card S hS

private lemma dblProj_image_of_cov {k m : ℕ} {F : UniformHypergraph (k + 1) (Fin m)}
    {e : Finset (Fin m)} {S' : Finset (Fin (dblN e))}
    (hcov : ∃ T' ∈ (doublePattern F e).edges, S' ⊆ T') :
    Set.InjOn (fun a ↦ dblProj (dblEquiv e a)) (S' : Set (Fin (dblN e))) ∧
      ∃ e' ∈ F.edges, S'.image (fun a ↦ dblProj (dblEquiv e a)) ⊆ e' := by
  rcases hcov with ⟨T', hT', hS'T⟩
  have hstep : ∀ (emb : Fin m ↪ Fin (dblN e)),
      (∀ i, dblProj (dblEquiv e (emb i)) = i) →
      ∀ T ∈ (shadow F).edges, S' ⊆ T.map emb →
        Set.InjOn (fun a ↦ dblProj (dblEquiv e a)) (S' : Set (Fin (dblN e))) ∧
          ∃ e' ∈ F.edges, S'.image (fun a ↦ dblProj (dblEquiv e a)) ⊆ e' := by
    intro emb hemb T hT hsub
    refine ⟨fun a ha b hb hEq ↦ ?_, ?_⟩
    · rcases mem_map.mp (hsub (mem_coe.mp ha)) with ⟨i, _, rfl⟩
      rcases mem_map.mp (hsub (mem_coe.mp hb)) with ⟨j, _, rfl⟩
      have hij : i = j := by simpa [hemb] using hEq
      rw [hij]
    · rcases (mem_coveredSets.mp hT).2 with ⟨e', he'F, hTe'⟩
      refine ⟨e', he'F, fun i hi ↦ ?_⟩
      rcases mem_image.mp hi with ⟨a, ha, rfl⟩
      rcases mem_map.mp (hsub ha) with ⟨b, hb, rfl⟩
      rw [hemb]; exact hTe' hb
  rcases mem_union.mp hT' with h1 | h2
  · rcases mem_image.mp h1 with ⟨T, hT, rfl⟩
    exact hstep (dblEmb₁ e) (dblProj_emb₁ e) T hT hS'T
  · rcases mem_image.mp h2 with ⟨T, hT, rfl⟩
    exact hstep (dblEmb₂ e) (dblProj_emb₂ e) T hT hS'T

private lemma card_coveredSets_doublePattern {k m : ℕ} (F : UniformHypergraph (k + 1) (Fin m))
    (e : Finset (Fin m)) {j : ℕ} (hj : j ≤ k) :
    #(coveredSets (doublePattern F e) j) =
      #((coveredSets F j).filter (· ⊆ e)) + 2 * #((coveredSets F j).filter (fun S ↦ ¬ S ⊆ e)) := by
  set I₁ := (coveredSets F j).image (Finset.map (dblEmb₁ e))
  set I₂ := (coveredSets F j).image (Finset.map (dblEmb₂ e))
  have hEq : coveredSets (doublePattern F e) j = I₁ ∪ I₂ := by
    ext S'
    simp only [mem_coveredSets, doublePattern, mem_union, mem_image, I₁, I₂]
    have hbranch : ∀ (emb : Fin m ↪ Fin (dblN e)), (∀ i, dblProj (dblEquiv e (emb i)) = i) →
        ∀ {T : Finset (Fin m)}, T ∈ coveredSets F k → S' ⊆ T.map emb → #S' = j →
          ∃ S, (#S = j ∧ ∃ e' ∈ F.edges, S ⊆ e') ∧ S.map emb = S' := by
      intro emb hemb T hT hS'T hS'j
      have hS_sub : S'.image (fun a ↦ dblProj (dblEquiv e a)) ⊆ T := fun i hi ↦ by
        rcases mem_image.mp hi with ⟨a, ha, rfl⟩
        rcases mem_map.mp (hS'T ha) with ⟨b, hbT, rfl⟩
        rwa [hemb]
      have hmap : (S'.image (fun a ↦ dblProj (dblEquiv e a))).map emb = S' := by
        ext a
        simp only [mem_map, mem_image]
        exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hEq⟩ ↦ by
            rcases mem_map.mp (hS'T hb) with ⟨c, _, rfl⟩; rw [hemb] at hEq; exact hEq ▸ hb,
          fun ha ↦ by
            rcases mem_map.mp (hS'T ha) with ⟨c, _, rfl⟩
            exact ⟨c, ⟨emb c, ha, hemb c⟩, rfl⟩⟩
      refine ⟨S'.image (fun a ↦ dblProj (dblEquiv e a)), ⟨?_, ?_⟩, hmap⟩
      · have hcm := congrArg Finset.card hmap
        rwa [card_map, hS'j] at hcm
      · rcases (mem_coveredSets.mp hT).2 with ⟨e', he'F, hTe'⟩
        exact ⟨e', he'F, hS_sub.trans hTe'⟩
    constructor
    · rintro ⟨hS'j, T', (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩), hS'T⟩
      · exact Or.inl (hbranch (dblEmb₁ e) (dblProj_emb₁ e) hT hS'T hS'j)
      · exact Or.inr (hbranch (dblEmb₂ e) (dblProj_emb₂ e) hT hS'T hS'j)
    · rintro (⟨S, ⟨hSj, e', he'F, hSe'⟩, rfl⟩ | ⟨S, ⟨hSj, e', he'F, hSe'⟩, rfl⟩)
      · have hSsh : S ∈ coveredSets (shadow F) j := by
          rw [coveredSets_shadow F hj]
          exact mem_coveredSets.mpr ⟨hSj, e', he'F, hSe'⟩
        rcases (mem_coveredSets.mp hSsh).2 with ⟨T, hT, hST⟩
        exact ⟨by rw [card_map, hSj], T.map (dblEmb₁ e), Or.inl ⟨T, hT, rfl⟩,
          map_subset_map.mpr hST⟩
      · have hSsh : S ∈ coveredSets (shadow F) j := by
          rw [coveredSets_shadow F hj]
          exact mem_coveredSets.mpr ⟨hSj, e', he'F, hSe'⟩
        rcases (mem_coveredSets.mp hSsh).2 with ⟨T, hT, hST⟩
        exact ⟨by rw [card_map, hSj], T.map (dblEmb₂ e), Or.inr ⟨T, hT, rfl⟩,
          map_subset_map.mpr hST⟩
  have hI1_card : #I₁ = #(coveredSets F j) :=
    card_image_of_injective _ (map_injective (dblEmb₁ e))
  have hI2_card : #I₂ = #(coveredSets F j) :=
    card_image_of_injective _ (map_injective (dblEmb₂ e))
  have hinter : I₁ ∩ I₂ = ((coveredSets F j).filter (· ⊆ e)).image (Finset.map (dblEmb₁ e)) := by
    ext S'
    simp only [I₁, I₂, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨S₁, hS₁, rfl⟩, ⟨S₂, _, hEq'⟩⟩
      refine ⟨S₁, ⟨hS₁, fun i hi ↦ ?_⟩, rfl⟩
      have hmem : dblEmb₁ e i ∈ S₂.map (dblEmb₂ e) := hEq' ▸ mem_map_of_mem _ hi
      rcases mem_map.mp hmem with ⟨j, _, hjeq⟩
      exact ((dblEmb₁_eq_dblEmb₂_iff e i j).mp hjeq.symm).2
    · rintro ⟨S, ⟨hS, hSe⟩, rfl⟩
      refine ⟨⟨S, hS, rfl⟩, ⟨S, hS, ?_⟩⟩
      ext a
      simp only [mem_map]
      exact ⟨fun ⟨i, hi, hEq'⟩ ↦ ⟨i, hi,
          ((dblEmb₁_eq_dblEmb₂_iff e i i).mpr ⟨rfl, hSe hi⟩).trans hEq'⟩,
        fun ⟨i, hi, hEq'⟩ ↦ ⟨i, hi,
          ((dblEmb₁_eq_dblEmb₂_iff e i i).mpr ⟨rfl, hSe hi⟩).symm.trans hEq'⟩⟩
  have hinter_card : #(I₁ ∩ I₂) = #((coveredSets F j).filter (· ⊆ e)) := by
    rw [hinter, card_image_of_injective _ (map_injective (dblEmb₁ e))]
  have hsplit := card_filter_add_card_filter_not (s := coveredSets F j) (p := (· ⊆ e))
  have hcu := card_union_add_card_inter I₁ I₂
  rw [hEq]
  omega

private lemma expectedPartiteCopies_doublePattern {k m n : ℕ} (hk : 2 ≤ k)
    (F : UniformHypergraph (k + 1) (Fin m)) {e : Finset (Fin m)} (he : e ∈ F.edges) (d : ℕ → ℝ) :
    let q_e : ℝ := ∏ j ∈ Icc 2 k, (d j) ^ #((coveredSets F j).filter (fun S ↦ ¬ S ⊆ e))
    let K_exp : ℝ :=
      expectedPartiteCopies (UniformHypergraph.complete k (Fin (k + 1))) n d (fun _ ↦ d k)
    expectedPartiteCopies (shadow F) n d (fun _ ↦ d k) =
        q_e * (n : ℝ) ^ (m - (k + 1)) * K_exp ∧
      expectedPartiteCopies (doublePattern F e) n d (fun _ ↦ d k) =
        q_e ^ 2 * ((n : ℝ) ^ (m - (k + 1))) ^ 2 * K_exp := by
  intro q_e K_exp
  have hcarde : #e = k + 1 := F.edge_card e he
  have hkm : k + 1 ≤ m := by
    have := card_le_univ e
    rw [hcarde, Fintype.card_fin] at this
    exact this
  have hK_eq : K_exp = (n : ℝ) ^ (k + 1) *
      ∏ j ∈ Icc 2 k, (d j) ^ #((coveredSets F j).filter (· ⊆ e)) :=
    expectedPartiteCopies_complete_clique hk F he d
  have hIcc : Icc 2 k = insert k (Icc 2 (k - 1)) := by
    ext j; simp only [mem_insert, mem_Icc]; omega
  have hk_notMem : k ∉ Icc 2 (k - 1) := by simp only [mem_Icc]; omega
  constructor
  · rw [expectedPartiteCopies_shadow hk F d, hK_eq]
    have hprod_d : ∏ j ∈ Icc 2 k, (d j) ^ #(coveredSets F j) =
        q_e * ∏ j ∈ Icc 2 k, (d j) ^ #((coveredSets F j).filter (· ⊆ e)) := by
      dsimp only [q_e]
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [← pow_add]
      congr 1
      have hsp := card_filter_add_card_filter_not (s := coveredSets F j) (p := (· ⊆ e))
      omega
    have hpow_n : (n : ℝ) ^ m = (n : ℝ) ^ (m - (k + 1)) * (n : ℝ) ^ (k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hprod_d, hpow_n]; ring
  · have hed_dbl : #(doublePattern F e).edges = #(coveredSets (doublePattern F e) k) := by
      congr 1
      ext S'
      simp only [mem_coveredSets]
      refine ⟨fun hS' ↦ ⟨(doublePattern F e).edge_card S' hS', S', hS', Subset.rfl⟩,
        fun ⟨hS'k, T', hT', hsub⟩ ↦ ?_⟩
      rwa [eq_of_subset_of_card_le hsub (by rw [(doublePattern F e).edge_card T' hT', hS'k])]
    rw [expectedPartiteCopies_def, prod_const]
    simp_rw [filter_powersetCard_eq_coveredSets]
    rw [hed_dbl]
    have hprod_full : (∏ j ∈ Icc 2 (k - 1), (d j) ^ #(coveredSets (doublePattern F e) j)) *
        (d k) ^ #(coveredSets (doublePattern F e) k) =
        ∏ j ∈ Icc 2 k, (d j) ^ #(coveredSets (doublePattern F e) j) := by
      rw [hIcc, prod_insert hk_notMem, mul_comm]
    rw [mul_assoc, hprod_full, hK_eq]
    have hprod_d : ∏ j ∈ Icc 2 k, (d j) ^ #(coveredSets (doublePattern F e) j) =
        q_e ^ 2 * ∏ j ∈ Icc 2 k, (d j) ^ #((coveredSets F j).filter (· ⊆ e)) := by
      dsimp only [q_e]
      rw [← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun j hj ↦ ?_
      rw [← pow_mul, ← pow_add, card_coveredSets_doublePattern F e (mem_Icc.mp hj).2]
      congr 1; ring
    have hpow_n : (n : ℝ) ^ dblN e = ((n : ℝ) ^ (m - (k + 1))) ^ 2 * (n : ℝ) ^ (k + 1) := by
      rw [dblN_eq, hcarde, pow_add, ← pow_mul, mul_comm 2 (m - (k + 1)), mul_comm]
    rw [hprod_d, hpow_n]; ring

private noncomputable def doubleParts {m : ℕ} {V : Type*} [DecidableEq V]
    (P : Fin m → Finset V) (e : Finset (Fin m)) : Fin (dblN e) → Finset (V × Bool) :=
  fun a ↦ (P (dblProj (dblEquiv e a))).image fun v ↦ (v, dblTag (dblEquiv e a))

private lemma card_doubleParts {m n : ℕ} {V : Type*} [DecidableEq V]
    (P : Fin m → Finset V) (hP : ∀ i, #(P i) = n) (e : Finset (Fin m)) (a : Fin (dblN e)) :
    #(doubleParts P e a) = n := by
  dsimp only [doubleParts]
  rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hP]

private noncomputable def doubleComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex (k + 1) V) (P : Fin m → Finset V) (e : Finset (Fin m)) :
    HypergraphComplex k (V × Bool) where
  faces j hj :=
    ((univ.biUnion (doubleParts P e)).powersetCard j).filter fun f ↦
      (∀ a : Fin (dblN e), #(f ∩ doubleParts P e a) ≤ 1) ∧
      #(f.image Prod.fst) = j ∧
      f.image Prod.fst ∈ J.faces j (hj.trans (Nat.le_succ k))
  face_card _ _ _ hf := (mem_powersetCard.mp (mem_filter.mp hf).1).2
  down_closed j hj s hs t hts htk := by
    rcases mem_filter.mp hs with ⟨hsp, hcross, hinj_c, hsJ⟩
    have hinj_s : Set.InjOn Prod.fst (s : Set (V × Bool)) :=
      Finset.card_image_iff.mp (hinj_c.trans (mem_powersetCard.mp hsp).2.symm)
    have hcard_t : #(t.image Prod.fst) = #t :=
      card_image_of_injOn (hinj_s.mono (mod_cast hts))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hts.trans (mem_powersetCard.mp hsp).1, rfl⟩,
      fun a ↦ (card_le_card (inter_subset_inter_right hts)).trans (hcross a), hcard_t, ?_⟩
    have hdown := J.down_closed j (hj.trans (Nat.le_succ k)) (s.image Prod.fst) hsJ
      (t.image Prod.fst) (image_subset_image hts) (hcard_t.le.trans (htk.trans (Nat.le_succ k)))
    rwa [faces_eq_of_eq J hcard_t.symm]
  empty_mem := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩,
    fun _ ↦ by simp, by simp, by simp⟩

private lemma isPartiteComplex_doubleComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex (k + 1) V} {P : Fin m → Finset V} (hpart : J.IsPartiteComplex P)
    (e : Finset (Fin m)) :
    (doubleComplex J P e).IsPartiteComplex (doubleParts P e) := by
  rcases isPartiteComplex_iff.mp hpart with ⟨hdisj, _, h1⟩
  refine isPartiteComplex_iff.mpr ⟨fun a b hab ↦ ?_, fun _ _ f hf ↦ ?_, fun _ ↦ ?_⟩
  · refine disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases mem_image.mp hp1 with ⟨v₁, hv₁, rfl⟩
    rcases mem_image.mp hp2 with ⟨v₂, hv₂, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    have hproj : dblProj (dblEquiv e a) = dblProj (dblEquiv e b) := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hv₁ (hEq.1 ▸ hv₂)
    exact hab (dblProj_tag_injective e (Prod.ext hproj hEq.2.symm))
  · rcases mem_filter.mp hf with ⟨hfp, hcross, -⟩
    exact ⟨(mem_powersetCard.mp hfp).1, hcross⟩
  · ext f
    simp only [doubleComplex, mem_filter, and_iff_left_iff_imp]
    intro hf
    rcases card_eq_one.mp (mem_powersetCard.mp hf).2 with ⟨⟨v, b⟩, rfl⟩
    have hvb : (v, b) ∈ univ.biUnion (doubleParts P e) :=
      (mem_powersetCard.mp hf).1 (mem_singleton_self _)
    rcases mem_biUnion.mp hvb with ⟨a, _, ha⟩
    rcases mem_image.mp ha with ⟨v', hv', hEq⟩
    have hvP : v ∈ univ.biUnion P := by
      have : v' = v := congrArg Prod.fst hEq
      exact this ▸ mem_biUnion.mpr ⟨dblProj (dblEquiv e a), mem_univ _, hv'⟩
    refine ⟨fun _ ↦ (card_le_card inter_subset_left).trans (card_singleton _).le, by simp, ?_⟩
    rw [image_singleton, h1 (by omega : 1 ≤ k + 1)]
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hvP, card_singleton v⟩

private lemma isPartitePolyadicRegular_doubleComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex (k + 1) V} {P : Fin m → Finset V} (hpart : J.IsPartiteComplex P)
    (F : UniformHypergraph (k + 1) (Fin m)) (e : Finset (Fin m))
    {S' : Finset (Fin (dblN e))} {hS' : #S' ≤ k}
    (hcov : ∃ T' ∈ (doublePattern F e).edges, S' ⊆ T')
    {δ d : ℝ} {r : ℕ}
    (hreg : J.IsPartitePolyadicRegular P (S'.image fun a ↦ dblProj (dblEquiv e a))
      ((card_image_le).trans (hS'.trans (Nat.le_succ k))) δ d r) :
    (doubleComplex J P e).IsPartitePolyadicRegular (doubleParts P e) S' hS' δ d r := by
  classical
  rcases isPartiteComplex_iff.mp hpart with ⟨hdisj, hfaces, _⟩
  have hdisj_dbl := (isPartiteComplex_iff.mp (isPartiteComplex_doubleComplex hpart e)).1
  set P' := doubleParts P e
  set J' := doubleComplex J P e
  set proj : Fin (dblN e) → Fin m := fun a ↦ dblProj (dblEquiv e a)
  set S : Finset (Fin m) := S'.image proj
  have hproj_inj : Set.InjOn proj (S' : Set (Fin (dblN e))) := (dblProj_image_of_cov hcov).1
  have hScard : #S = #S' := card_image_of_injOn hproj_inj
  have hfst_inj : Set.InjOn Prod.fst ((S'.biUnion P') : Set (V × Bool)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_biUnion.mp (mem_coe.mp hp₁) with ⟨a₁, ha₁, hp₁'⟩
    rcases mem_biUnion.mp (mem_coe.mp hp₂) with ⟨a₂, ha₂, hp₂'⟩
    rcases mem_image.mp hp₁' with ⟨v₁, hv₁, rfl⟩
    rcases mem_image.mp hp₂' with ⟨v₂, hv₂, rfl⟩
    dsimp only at hEq
    have hpj : proj a₁ = proj a₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hv₁ (hEq ▸ hv₂)
    have ha12 : a₁ = a₂ := hproj_inj ha₁ ha₂ hpj
    exact Prod.ext hEq (by rw [ha12])
  have hbiU_img : (S'.biUnion P').image Prod.fst = S.biUnion P := by
    ext v
    simp only [mem_image, mem_biUnion, P', doubleParts, S, proj]
    constructor
    · rintro ⟨_, ⟨a, ha, v', hv', rfl⟩, rfl⟩
      exact ⟨dblProj (dblEquiv e a), ⟨a, ha, rfl⟩, hv'⟩
    · rintro ⟨i, ⟨a, ha, rfl⟩, hv⟩
      exact ⟨(v, dblTag (dblEquiv e a)), ⟨a, ha, v, hv, rfl⟩, rfl⟩
  have hlift : ∀ M ∈ (S.biUnion P).powersetCard #S,
      ∃! M', M' ∈ (S'.biUnion P').powersetCard #S' ∧ M'.image Prod.fst = M := by
    intro M hM
    let M' := (S'.biUnion P').filter fun p ↦ p.1 ∈ M
    have hM'sub : M' ⊆ S'.biUnion P' := filter_subset _ _
    have hM'img : M'.image Prod.fst = M := by
      ext v
      simp only [M', mem_image, mem_filter]
      refine ⟨fun ⟨p, ⟨_, hpM⟩, hEq⟩ ↦ hEq ▸ hpM, fun hvM ↦ ?_⟩
      have hvU : v ∈ (S'.biUnion P').image Prod.fst := hbiU_img ▸ (mem_powersetCard.mp hM).1 hvM
      rcases mem_image.mp hvU with ⟨p, hpU, rfl⟩
      exact ⟨p, ⟨hpU, hvM⟩, rfl⟩
    have hM'card : #M' = #S' := by
      rw [← card_image_of_injOn (hfst_inj.mono (mod_cast hM'sub)), hM'img,
        (mem_powersetCard.mp hM).2, hScard]
    refine ⟨M', ⟨mem_powersetCard.mpr ⟨hM'sub, hM'card⟩, hM'img⟩, fun N' ⟨hN', hN'img⟩ ↦ ?_⟩
    have hN'sub : N' ⊆ M' := fun p hp ↦
      mem_filter.mpr ⟨(mem_powersetCard.mp hN').1 hp, hN'img ▸ mem_image_of_mem Prod.fst hp⟩
    exact eq_of_subset_of_card_le hN'sub (by rw [(mem_powersetCard.mp hN').2, hM'card])
  have hcross_iff : ∀ M' : Finset (V × Bool), M' ⊆ S'.biUnion P' →
      ((∀ a ∈ S', #(M' ∩ P' a) = 1) ↔ (∀ i ∈ S, #(M'.image Prod.fst ∩ P i) = 1)) := by
    intro M' hM'sub
    have hpart_img : ∀ a ∈ S', (M' ∩ P' a).image Prod.fst = M'.image Prod.fst ∩ P (proj a) := by
      intro a ha
      ext v
      simp only [mem_image, mem_inter]
      constructor
      · rintro ⟨p, ⟨hpM', hpa⟩, rfl⟩
        rcases mem_image.mp hpa with ⟨v', hv', hEq⟩
        exact ⟨⟨p, hpM', rfl⟩, by rw [← congrArg Prod.fst hEq]; exact hv'⟩
      · rintro ⟨⟨p, hpM', rfl⟩, hvP⟩
        have hpU : p ∈ S'.biUnion P' := hM'sub hpM'
        have hpa : p ∈ P' a := by
          rcases mem_biUnion.mp hpU with ⟨a', ha', hpa'⟩
          rcases mem_image.mp hpa' with ⟨v', hv', rfl⟩
          have hpj : proj a' = proj a := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hv' hvP
          have haeq : a' = a := hproj_inj ha' ha hpj
          exact haeq ▸ hpa'
        exact ⟨p, ⟨hpM', hpa⟩, rfl⟩
    have hcard_eq : ∀ a ∈ S', #(M' ∩ P' a) = #(M'.image Prod.fst ∩ P (proj a)) := fun a ha ↦ by
      rw [← hpart_img a ha,
        card_image_of_injOn (hfst_inj.mono (mod_cast inter_subset_left.trans hM'sub))]
    exact ⟨fun h i hi ↦ by
        rcases mem_image.mp hi with ⟨a, ha, rfl⟩
        rw [← hcard_eq a ha]; exact h a ha,
      fun h a ha ↦ by
        rw [hcard_eq a ha]; exact h (proj a) (mem_image_of_mem proj ha)⟩
  have hcliques_img : ∀ G' : Finset (Finset (V × Bool)),
      (partiteCliques P' S' G').image (Finset.image Prod.fst) =
        partiteCliques P S ((G'.filter (· ⊆ S'.biUnion P')).image (Finset.image Prod.fst)) := by
    intro G'
    set G := (G'.filter (· ⊆ S'.biUnion P')).image (Finset.image Prod.fst)
    ext M
    simp only [mem_image, mem_partiteCliques]
    constructor
    · rintro ⟨M', ⟨hM'p, hM'cross, hM'sub⟩, rfl⟩
      have hM'U : M' ⊆ S'.biUnion P' := (mem_powersetCard.mp hM'p).1
      have hM'card : #(M'.image Prod.fst) = #S := by
        rw [card_image_of_injOn (hfst_inj.mono (mod_cast hM'U)),
          (mem_powersetCard.mp hM'p).2, hScard]
      refine ⟨mem_powersetCard.mpr ⟨(image_subset_image hM'U).trans_eq hbiU_img, hM'card⟩,
        (hcross_iff M' hM'U).mp hM'cross, fun g hg ↦ ?_⟩
      rcases mem_powersetCard.mp hg with ⟨hgsub, hgcard⟩
      let g' := M'.filter fun p ↦ p.1 ∈ g
      have hg'sub : g' ⊆ M' := filter_subset _ _
      have hg'img : g'.image Prod.fst = g := by
        ext v
        simp only [g', mem_image, mem_filter]
        refine ⟨fun ⟨p, ⟨_, hp⟩, hEq⟩ ↦ hEq ▸ hp, fun hv ↦ ?_⟩
        rcases mem_image.mp (hgsub hv) with ⟨p, hpM', rfl⟩
        exact ⟨p, ⟨hpM', hv⟩, rfl⟩
      have hg'card : #g' = #S' - 1 := by
        rw [← card_image_of_injOn (hfst_inj.mono (mod_cast hg'sub.trans hM'U)),
          hg'img, hgcard, hScard]
      exact mem_image.mpr ⟨g', mem_filter.mpr ⟨hM'sub (mem_powersetCard.mpr ⟨hg'sub, hg'card⟩),
        hg'sub.trans hM'U⟩, hg'img⟩
    · rintro ⟨hMp, hMcross, hMsub⟩
      obtain ⟨M', ⟨hM'p, hM'img⟩, _⟩ := hlift M hMp
      have hM'U : M' ⊆ S'.biUnion P' := (mem_powersetCard.mp hM'p).1
      refine ⟨M', ⟨hM'p, (hcross_iff M' hM'U).mpr (hM'img ▸ hMcross), fun g' hg' ↦ ?_⟩, hM'img⟩
      rcases mem_powersetCard.mp hg' with ⟨hg'sub, hg'card⟩
      have hg_mem : g'.image Prod.fst ∈ M.powersetCard (#S - 1) := by
        refine mem_powersetCard.mpr ⟨hM'img ▸ image_subset_image hg'sub, ?_⟩
        rw [card_image_of_injOn (hfst_inj.mono (mod_cast hg'sub.trans hM'U)), hg'card, hScard]
      rcases mem_image.mp (hMsub hg_mem) with ⟨g'', hg''fil, hg''img⟩
      rcases mem_filter.mp hg''fil with ⟨hg''G', hg''U⟩
      have hg'eq : g' = g'' := by
        ext p
        constructor
        · intro hp
          have hmem : p.1 ∈ g''.image Prod.fst := hg''img.symm ▸ mem_image_of_mem Prod.fst hp
          rcases mem_image.mp hmem with ⟨q, hq, hpq⟩
          exact (hfst_inj (hg'sub.trans hM'U hp) (hg''U hq) hpq.symm) ▸ hq
        · intro hp
          have hmem : p.1 ∈ g'.image Prod.fst := hg''img ▸ mem_image_of_mem Prod.fst hp
          rcases mem_image.mp hmem with ⟨q, hq, hpq⟩
          exact (hfst_inj (hg''U hp) (hg'sub.trans hM'U hq) hpq.symm) ▸ hq
      exact hg'eq ▸ hg''G'
  have hinj_cliques : Set.InjOn (Finset.image Prod.fst)
      ((S'.biUnion P').powersetCard #S' : Set (Finset (V × Bool))) := by
    intro M₁ hM₁ M₂ hM₂ hEq
    have hM₁p := mem_coe.mp hM₁
    have hM₂p := mem_coe.mp hM₂
    have hM₁U : M₁ ⊆ S'.biUnion P' := (mem_powersetCard.mp hM₁p).1
    have hMp : M₁.image Prod.fst ∈ (S.biUnion P).powersetCard #S := by
      refine mem_powersetCard.mpr ⟨(image_subset_image hM₁U).trans_eq hbiU_img, ?_⟩
      rw [card_image_of_injOn (hfst_inj.mono (mod_cast hM₁U)), (mem_powersetCard.mp hM₁p).2, hScard]
    obtain ⟨_, _, huniq⟩ := hlift (M₁.image Prod.fst) hMp
    exact (huniq M₁ ⟨hM₁p, rfl⟩).trans (huniq M₂ ⟨hM₂p, hEq.symm⟩).symm
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Q' hQ' hpos hge
  let Q : Fin r → Finset (Finset V) :=
    fun s ↦ ((Q' s).filter (· ⊆ S'.biUnion P')).image (Finset.image Prod.fst)
  have hQ : ∀ s, Q s ⊆ J.faces (#S - 1) ((Nat.sub_le #S 1).trans
      ((card_image_le).trans (hS'.trans (Nat.le_succ k)))) := by
    intro s f hf
    rcases mem_image.mp hf with ⟨f', hf'fil, rfl⟩
    have hf'J := hQ' s (mem_filter.mp hf'fil).1
    have hfJ := (mem_filter.mp hf'J).2.2.2
    rwa [faces_eq_of_eq J (by rw [hScard] : #S - 1 = #S' - 1)]
  set U' := univ.biUnion fun s : Fin r ↦ partiteCliques P' S' (Q' s)
  set U := univ.biUnion fun s : Fin r ↦ partiteCliques P S (Q s)
  have hU'_sub : U' ⊆ (S'.biUnion P').powersetCard #S' :=
    biUnion_subset.mpr fun s _ _ hM ↦ (mem_partiteCliques.mp hM).1
  have hU_img : U'.image (Finset.image Prod.fst) = U := by
    ext M
    simp only [U', U, mem_image, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨M', ⟨s, hs⟩, rfl⟩
      exact ⟨s, (hcliques_img (Q' s)) ▸ mem_image_of_mem _ hs⟩
    · rintro ⟨s, hs⟩
      rw [← hcliques_img (Q' s)] at hs
      rcases mem_image.mp hs with ⟨M', hM', rfl⟩
      exact ⟨M', ⟨s, hM'⟩, rfl⟩
  have hU_card : #U' = #U := by
    rw [← hU_img, card_image_of_injOn (hinj_cliques.mono (mod_cast hU'_sub))]
  have hK_img : (J'.partiteSupportedCliques P' S' hS').image (Finset.image Prod.fst) =
      J.partiteSupportedCliques P S ((card_image_le).trans (hS'.trans (Nat.le_succ k))) := by
    have h1 := hcliques_img (J'.faces (#S' - 1) ((Nat.sub_le #S' 1).trans hS'))
    rw [show partiteCliques P' S' (J'.faces (#S' - 1) ((Nat.sub_le #S' 1).trans hS')) =
      J'.partiteSupportedCliques P' S' hS' by ext M; simp] at h1
    rw [h1]
    ext M
    simp only [mem_partiteCliques, mem_partiteSupportedCliques]
    refine and_congr_right fun hMp ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
    · rcases mem_image.mp (h hg) with ⟨g', hg'fil, rfl⟩
      have hg'J := (mem_filter.mp (mem_filter.mp hg'fil).1).2.2.2
      rwa [faces_eq_of_eq J (by rw [hScard] : #S - 1 = #S' - 1)]
    · have hgJ := h hg
      have hgM : g ⊆ M := (mem_powersetCard.mp hg).1
      have hgU : g ⊆ S.biUnion P := hgM.trans (mem_powersetCard.mp hMp).1
      let g' := (S'.biUnion P').filter fun p ↦ p.1 ∈ g
      have hg'U : g' ⊆ S'.biUnion P' := filter_subset _ _
      have hg'img : g'.image Prod.fst = g := by
        ext v
        simp only [g', mem_image, mem_filter]
        refine ⟨fun ⟨p, ⟨_, hp⟩, hEq⟩ ↦ hEq ▸ hp, fun hv ↦ ?_⟩
        rcases mem_image.mp (hbiU_img.symm ▸ hgU hv) with ⟨p, hpU, rfl⟩
        exact ⟨p, ⟨hpU, hv⟩, rfl⟩
      have hg'card : #g' = #S' - 1 := by
        rw [← card_image_of_injOn (hfst_inj.mono (mod_cast hg'U)), hg'img,
          (mem_powersetCard.mp hg).2, hScard]
      refine mem_image.mpr ⟨g', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨
        hg'U.trans (biUnion_subset_biUnion_of_subset_left P' (subset_univ S')), hg'card⟩,
        fun a ↦ ?_, by rw [hg'img, (mem_powersetCard.mp hg).2, hScard],
        by rw [hg'img, faces_eq_of_eq J (by rw [hScard] : #S' - 1 = #S - 1)]; exact hgJ⟩,
        hg'U⟩, hg'img⟩
      by_cases ha : a ∈ S'
      · have hpart_le := (hfaces (#S - 1) ((Nat.sub_le #S 1).trans
          ((card_image_le).trans (hS'.trans (Nat.le_succ k)))) g hgJ).2 (proj a)
        have himg_sub : (g' ∩ P' a).image Prod.fst ⊆ g ∩ P (proj a) := by
          intro v hv
          rcases mem_image.mp hv with ⟨p, hp, rfl⟩
          rcases mem_inter.mp hp with ⟨hpg', hpa⟩
          rcases mem_image.mp hpa with ⟨v', hv', rfl⟩
          exact mem_inter.mpr ⟨(mem_filter.mp hpg').2, hv'⟩
        rw [← card_image_of_injOn (hfst_inj.mono (mod_cast inter_subset_left.trans hg'U))]
        exact (card_le_card himg_sub).trans hpart_le
      · have hemp : g' ∩ P' a = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
          rcases mem_inter.mp hp with ⟨hpg', hpa⟩
          rcases mem_biUnion.mp (hg'U hpg') with ⟨a', ha', hpa'⟩
          have hne : a' ≠ a := by rintro rfl; exact ha ha'
          exact Finset.disjoint_left.mp (hdisj_dbl hne) hpa' hpa
        rw [hemp, card_empty]; omega
  have hK_card : #(J'.partiteSupportedCliques P' S' hS') =
      #(J.partiteSupportedCliques P S ((card_image_le).trans (hS'.trans (Nat.le_succ k)))) := by
    rw [← hK_img, card_image_of_injOn (hinj_cliques.mono (mod_cast fun _ hM ↦
      (mem_partiteSupportedCliques.mp hM).1))]
  have hI_img : (J'.faces #S' hS' ∩ U').image (Finset.image Prod.fst) =
      J.faces #S ((card_image_le).trans (hS'.trans (Nat.le_succ k))) ∩ U := by
    ext M
    simp only [mem_image, mem_inter]
    constructor
    · rintro ⟨M', ⟨hM'J, hM'U⟩, rfl⟩
      have hMJ := (mem_filter.mp hM'J).2.2.2
      exact ⟨by rwa [faces_eq_of_eq J hScard], hU_img ▸ mem_image_of_mem _ hM'U⟩
    · rintro ⟨hMJ, hMU⟩
      rcases mem_image.mp (hU_img.symm ▸ hMU) with ⟨M', hM'U, rfl⟩
      have hM'p : M' ∈ (S'.biUnion P').powersetCard #S' := hU'_sub hM'U
      have hM'U_sub : M' ⊆ S'.biUnion P' := (mem_powersetCard.mp hM'p).1
      have hM'card : #(M'.image Prod.fst) = #S' := by
        rw [card_image_of_injOn (hfst_inj.mono (mod_cast hM'U_sub)), (mem_powersetCard.mp hM'p).2]
      refine ⟨M', ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨
        hM'U_sub.trans (biUnion_subset_biUnion_of_subset_left P' (subset_univ S')),
        (mem_powersetCard.mp hM'p).2⟩, fun a ↦ ?_, hM'card,
        by rwa [faces_eq_of_eq J hScard.symm]⟩, hM'U⟩, rfl⟩
      by_cases ha : a ∈ S'
      · rcases mem_biUnion.mp hM'U with ⟨s, _, hs⟩
        exact ((mem_partiteCliques.mp hs).2.1 a ha).le
      · have hemp : M' ∩ P' a = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
          rcases mem_inter.mp hp with ⟨hpM', hpa⟩
          rcases mem_biUnion.mp (hM'U_sub hpM') with ⟨a', ha', hpa'⟩
          have hne : a' ≠ a := by rintro rfl; exact ha ha'
          exact Finset.disjoint_left.mp (hdisj_dbl hne) hpa' hpa
        rw [hemp, card_empty]; omega
  have hI_card : #(J'.faces #S' hS' ∩ U') =
      #(J.faces #S ((card_image_le).trans (hS'.trans (Nat.le_succ k))) ∩ U) := by
    rw [← hI_img,
      card_image_of_injOn (hinj_cliques.mono (mod_cast inter_subset_right.trans hU'_sub))]
  change |(#(J'.faces #S' hS' ∩ U') : ℝ) / (#U' : ℝ) - d| ≤ δ
  rw [hI_card, hU_card]
  exact hreg Q hQ (hU_card ▸ hpos) (by rwa [← hK_card, ← hU_card])

private lemma card_canonicalPartiteCopies_doubleComplex {k m : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex (k + 1) V) (P : Fin m → Finset V) (hpart : J.IsPartiteComplex P)
    (F : UniformHypergraph (k + 1) (Fin m)) (e : Finset (Fin m)) :
    #((doubleComplex J P e).canonicalPartiteCopies (doubleParts P e) (doublePattern F e)) =
      ∑ h₁ ∈ outsideBox P e, ∑ h₂ ∈ outsideBox P e,
        #(fiberSet J P F ∅ e h₁ ∩ fiberSet J P F ∅ e h₂) := by
  have hdisj := (isPartiteComplex_iff.mp hpart).1
  have hinter_eq : ∀ h₁ ∈ outsideBox P e, ∀ h₂ ∈ outsideBox P e,
      #(fiberSet J P F ∅ e h₁ ∩ fiberSet J P F ∅ e h₂) =
        #((insideBox P e).filter fun u ↦
          combine e h₁ u ∈ partialCopies J P F ∅ ∧ combine e h₂ u ∈ partialCopies J P F ∅) := by
    intro h₁ _ h₂ _
    have hset : fiberSet J P F ∅ e h₁ ∩ fiberSet J P F ∅ e h₂ =
        ((insideBox P e).filter fun u ↦
          combine e h₁ u ∈ partialCopies J P F ∅ ∧ combine e h₂ u ∈ partialCopies J P F ∅).image
            (fun u ↦ univ.image u) := by
      ext M
      simp only [mem_fiberSet, mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨u₁, hu₁, h1, rfl⟩, ⟨u₂, hu₂, h2, hEq⟩⟩
        have hu12 : u₁ = u₂ := injOn_image_insideBox hdisj e hu₁ hu₂ hEq.symm
        exact ⟨u₁, ⟨hu₁, h1, hu12 ▸ h2⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
        exact ⟨⟨u, hu, h1, rfl⟩, ⟨u, hu, h2, rfl⟩⟩
    rw [hset, card_image_of_injOn ((injOn_image_insideBox hdisj e).mono
      (mod_cast filter_subset _ _))]
  rw [sum_congr rfl fun h₁ hh₁ ↦ sum_congr rfl fun h₂ hh₂ ↦ hinter_eq h₁ hh₁ h₂ hh₂]
  have hprod : ∑ h₁ ∈ outsideBox P e, ∑ h₂ ∈ outsideBox P e,
        #((insideBox P e).filter fun u ↦
          combine e h₁ u ∈ partialCopies J P F ∅ ∧ combine e h₂ u ∈ partialCopies J P F ∅) =
      #((outsideBox P e ×ˢ outsideBox P e ×ˢ insideBox P e).filter fun p ↦
        combine e p.1 p.2.2 ∈ partialCopies J P F ∅ ∧
        combine e p.2.1 p.2.2 ∈ partialCopies J P F ∅) := by
    simp only [card_filter, sum_product]
  rw [hprod]
  let fwd : (Fin (dblN e) → V × Bool) →
      ({i : Fin m // i ∉ e} → V) × ({i : Fin m // i ∉ e} → V) × ({i : Fin m // i ∈ e} → V) :=
    fun w ↦
      (fun x ↦ (w ((dblEquiv e).symm (Sum.inr (Sum.inl x)))).1,
       fun x ↦ (w ((dblEquiv e).symm (Sum.inr (Sum.inr x)))).1,
       fun x ↦ (w ((dblEquiv e).symm (Sum.inl x))).1)
  let bwd : ({i : Fin m // i ∉ e} → V) × ({i : Fin m // i ∉ e} → V) × ({i : Fin m // i ∈ e} → V) →
      Fin (dblN e) → V × Bool :=
    fun p a ↦ match dblEquiv e a with
      | Sum.inl x => (p.2.2 x, false)
      | Sum.inr (Sum.inl x) => (p.1 x, false)
      | Sum.inr (Sum.inr x) => (p.2.1 x, true)
  have hdisj_dbl := (isPartiteComplex_iff.mp (isPartiteComplex_doubleComplex hpart e)).1
  have hfst_emb₁ : ∀ (w : Fin (dblN e) → V × Bool) (S : Finset (Fin m)),
      ((S.map (dblEmb₁ e)).image w).image Prod.fst =
        S.image (combine e (fwd w).1 (fwd w).2.2) := by
    intro w S
    ext v
    simp only [mem_image, mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      by_cases hie : i ∈ e
      · rw [combine_of_mem hie, dblEmb₁_apply]; simp [hie, fwd]
      · rw [combine_of_notMem hie, dblEmb₁_apply]; simp [hie, fwd]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨w (dblEmb₁ e i), ⟨dblEmb₁ e i, ⟨i, hi, rfl⟩, rfl⟩, ?_⟩
      by_cases hie : i ∈ e
      · rw [combine_of_mem hie, dblEmb₁_apply]; simp [hie, fwd]
      · rw [combine_of_notMem hie, dblEmb₁_apply]; simp [hie, fwd]
  have hfst_emb₂ : ∀ (w : Fin (dblN e) → V × Bool) (S : Finset (Fin m)),
      ((S.map (dblEmb₂ e)).image w).image Prod.fst =
        S.image (combine e (fwd w).2.1 (fwd w).2.2) := by
    intro w S
    ext v
    simp only [mem_image, mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      by_cases hie : i ∈ e
      · rw [combine_of_mem hie, dblEmb₂_apply]; simp [hie, fwd]
      · rw [combine_of_notMem hie, dblEmb₂_apply]; simp [hie, fwd]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨w (dblEmb₂ e i), ⟨dblEmb₂ e i, ⟨i, hi, rfl⟩, rfl⟩, ?_⟩
      by_cases hie : i ∈ e
      · rw [combine_of_mem hie, dblEmb₂_apply]; simp [hie, fwd]
      · rw [combine_of_notMem hie, dblEmb₂_apply]; simp [hie, fwd]
  refine card_nbij' fwd bwd ?_ ?_ ?_ ?_
  · intro w hw
    rcases mem_canonicalPartiteCopies.mp hw with ⟨hwP, hwE⟩
    have hmem_v : ∀ a : Fin (dblN e), (w a).1 ∈ P (dblProj (dblEquiv e a)) ∧
        (w a).2 = dblTag (dblEquiv e a) := fun a ↦ by
      rcases mem_image.mp (hwP a) with ⟨v, hv, hEq⟩
      exact ⟨by rw [← hEq]; exact hv, by rw [← hEq]⟩
    have hh₁ : (fwd w).1 ∈ outsideBox P e := mem_outsideBox.mpr fun x ↦ by
      have h := (hmem_v ((dblEquiv e).symm (Sum.inr (Sum.inl x)))).1
      simpa [fwd, dblProj] using h
    have hh₂ : (fwd w).2.1 ∈ outsideBox P e := mem_outsideBox.mpr fun x ↦ by
      have h := (hmem_v ((dblEquiv e).symm (Sum.inr (Sum.inr x)))).1
      simpa [fwd, dblProj] using h
    have hu : (fwd w).2.2 ∈ insideBox P e := mem_insideBox.mpr fun x ↦ by
      have h := (hmem_v ((dblEquiv e).symm (Sum.inl x))).1
      simpa [fwd, dblProj] using h
    have hbox1 : ∀ i, combine e (fwd w).1 (fwd w).2.2 i ∈ P i := fun i ↦ by
      by_cases hi : i ∈ e
      · rw [combine_of_mem hi]; exact mem_insideBox.mp hu ⟨i, hi⟩
      · rw [combine_of_notMem hi]; exact mem_outsideBox.mp hh₁ ⟨i, hi⟩
    have hbox2 : ∀ i, combine e (fwd w).2.1 (fwd w).2.2 i ∈ P i := fun i ↦ by
      by_cases hi : i ∈ e
      · rw [combine_of_mem hi]; exact mem_insideBox.mp hu ⟨i, hi⟩
      · rw [combine_of_notMem hi]; exact mem_outsideBox.mp hh₂ ⟨i, hi⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hh₁, mem_product.mpr ⟨hh₂, hu⟩⟩,
      mem_partialCopies.mpr ⟨hbox1, fun S hS ↦ ?_, fun _ h ↦ (notMem_empty _ h).elim⟩,
      mem_partialCopies.mpr ⟨hbox2, fun S hS ↦ ?_, fun _ h ↦ (notMem_empty _ h).elim⟩⟩
    · have hS' : S.map (dblEmb₁ e) ∈ (doublePattern F e).edges :=
        mem_union_left _ (mem_image_of_mem _ hS)
      have hJ := (mem_filter.mp (hwE _ hS')).2.2.2
      rwa [hfst_emb₁] at hJ
    · have hS' : S.map (dblEmb₂ e) ∈ (doublePattern F e).edges :=
        mem_union_right _ (mem_image_of_mem _ hS)
      have hJ := (mem_filter.mp (hwE _ hS')).2.2.2
      rwa [hfst_emb₂] at hJ
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpbox, hp1, hp2⟩
    rcases mem_product.mp hpbox with ⟨hh₁, hpbox'⟩
    rcases mem_product.mp hpbox' with ⟨hh₂, hu⟩
    have hfwdbwd : fwd (bwd p) = p := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext x; simp [fwd, bwd]
      · ext x; simp [fwd, bwd]
      · ext x; simp [fwd, bwd]
    have hbwdP : ∀ a, bwd p a ∈ doubleParts P e a := fun a ↦ by
      dsimp only [bwd, doubleParts]
      rcases h : dblEquiv e a with x | (x | x) <;>
        simp only [dblProj, dblTag]
      · exact mem_image_of_mem _ (mem_insideBox.mp hu x)
      · exact mem_image_of_mem _ (mem_outsideBox.mp hh₁ x)
      · exact mem_image_of_mem _ (mem_outsideBox.mp hh₂ x)
    have hwinj : Function.Injective (bwd p) := fun a b hab ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_dbl hne) (hbwdP a) (hab ▸ hbwdP b)
    have hcomb1_inj : Function.Injective (combine e p.1 p.2.2) := fun i j hEq ↦ by
      by_contra hne
      have hpi := (mem_partialCopies.mp hp1).1 i
      have hpj := (mem_partialCopies.mp hp1).1 j
      exact Finset.disjoint_left.mp (hdisj hne) hpi (hEq ▸ hpj)
    have hcomb2_inj : Function.Injective (combine e p.2.1 p.2.2) := fun i j hEq ↦ by
      by_contra hne
      have hpi := (mem_partialCopies.mp hp2).1 i
      have hpj := (mem_partialCopies.mp hp2).1 j
      exact Finset.disjoint_left.mp (hdisj hne) hpi (hEq ▸ hpj)
    refine mem_canonicalPartiteCopies.mpr ⟨hbwdP, fun T' hT' ↦ ?_⟩
    have hT'sub : T'.image (bwd p) ⊆ univ.biUnion (doubleParts P e) := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨a, _, rfl⟩
      exact mem_biUnion.mpr ⟨a, mem_univ a, hbwdP a⟩
    have hT'cross : ∀ a : Fin (dblN e), #(T'.image (bwd p) ∩ doubleParts P e a) ≤ 1 := fun a ↦
      (card_le_card (t := {bwd p a}) fun v hv ↦ by
        rcases mem_image.mp (mem_inter.mp hv).1 with ⟨b, _, rfl⟩
        by_cases hba : b = a
        · subst hba; exact mem_singleton_self _
        · exact absurd (mem_inter.mp hv).2
            (Finset.disjoint_left.mp (hdisj_dbl hba) (hbwdP b))).trans (card_singleton _).le
    rcases mem_union.mp hT' with h1 | h2
    · rcases mem_image.mp h1 with ⟨S, hS, rfl⟩
      have hSk : #S = k := (shadow F).edge_card S hS
      have hfst : ((S.map (dblEmb₁ e)).image (bwd p)).image Prod.fst =
          S.image (combine e p.1 p.2.2) := by
        rw [hfst_emb₁, hfwdbwd]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT'sub, by
        rw [card_image_of_injective _ hwinj, card_map, hSk]⟩, hT'cross,
        by rw [hfst, card_image_of_injective S hcomb1_inj, hSk],
        by rw [hfst]; exact (mem_partialCopies.mp hp1).2.1 S hS⟩
    · rcases mem_image.mp h2 with ⟨S, hS, rfl⟩
      have hSk : #S = k := (shadow F).edge_card S hS
      have hfst : ((S.map (dblEmb₂ e)).image (bwd p)).image Prod.fst =
          S.image (combine e p.2.1 p.2.2) := by
        rw [hfst_emb₂, hfwdbwd]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT'sub, by
        rw [card_image_of_injective _ hwinj, card_map, hSk]⟩, hT'cross,
        by rw [hfst, card_image_of_injective S hcomb2_inj, hSk],
        by rw [hfst]; exact (mem_partialCopies.mp hp2).2.1 S hS⟩
  · intro w hw
    have hwP := (mem_canonicalPartiteCopies.mp hw).1
    ext a
    · dsimp only [bwd, fwd]
      rcases h : dblEquiv e a with x | (x | x) <;>
        simp [← h, Equiv.symm_apply_apply]
    · rcases mem_image.mp (hwP a) with ⟨v, _, hEq⟩
      dsimp only [bwd]
      rcases h : dblEquiv e a with x | (x | x) <;>
        simp [← hEq, h, dblTag]
  · intro p _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext x; simp [fwd, bwd]
    · ext x; simp [fwd, bwd]
    · ext x; simp [fwd, bwd]

end InductiveConstructions

/-! ### Main inductive proof of the dense hypergraph counting lemma -/

section MainCountingProof

private lemma dense_hypergraph_counting_succ.{u} {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ {m : ℕ} (F : UniformHypergraph k (Fin m)) {ε dk : ℝ},
      0 < ε → 0 < dk → dk ≤ 1 →
      ∃ δk : ℝ, 0 < δk ∧
        ∀ d : ℕ → ℝ, (∀ j ∈ Icc 2 (k - 1), 0 < d j ∧ d j ≤ 1) →
          ∃ (δ : ℝ) (r n₀ : ℕ), 0 < δ ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
            ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P : Fin m → Finset V)
              (J : HypergraphComplex k V) (dke : Finset (Fin m) → ℝ),
              n₀ ≤ n → (∀ i, #(P i) = n) → J.IsPartiteComplex P →
              (∀ j (hj : j ∈ Icc 2 (k - 1)) (S : Finset (Fin m)) (hSj : #S = j),
                (∃ e ∈ F.edges, S ⊆ e) →
                J.IsPartitePolyadicRegular P S
                  (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) δ (d j) 1) →
              (∀ e (he : e ∈ F.edges), dk ≤ dke e ∧ dke e ≤ 1 ∧
                J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk (dke e) r) →
              |(#(J.canonicalPartiteCopies P F) : ℝ) - expectedPartiteCopies F n d dke| ≤
                ε * expectedPartiteCopies F n d dke)
    {m : ℕ} (F : UniformHypergraph (k + 1) (Fin m))
    {ε dk : ℝ} (hε : 0 < ε) (hdk : 0 < dk) (_hdk1 : dk ≤ 1) :
    ∃ δk : ℝ, 0 < δk ∧
      ∀ d : ℕ → ℝ, (∀ j ∈ Icc 2 (k + 1 - 1), 0 < d j ∧ d j ≤ 1) →
        ∃ (δ : ℝ) (r n₀ : ℕ), 0 < δ ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P : Fin m → Finset V)
            (J : HypergraphComplex (k + 1) V) (dke : Finset (Fin m) → ℝ),
            n₀ ≤ n → (∀ i, #(P i) = n) → J.IsPartiteComplex P →
            (∀ j (hj : j ∈ Icc 2 (k + 1 - 1)) (S : Finset (Fin m)) (hSj : #S = j),
              (∃ e ∈ F.edges, S ⊆ e) →
              J.IsPartitePolyadicRegular P S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le (k + 1) 1))) δ (d j) 1) →
            (∀ e (he : e ∈ F.edges), dk ≤ dke e ∧ dke e ≤ 1 ∧
              J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk (dke e) r) →
            |(#(J.canonicalPartiteCopies P F) : ℝ) - expectedPartiteCopies F n d dke| ≤
              ε * expectedPartiteCopies F n d dke := by
  classical
  by_cases hFe : F.edges = ∅
  · refine ⟨1, zero_lt_one, fun d _ ↦ ⟨1, 1, 1, zero_lt_one, le_rfl, le_rfl,
      fun V _ n P J dke _ hP _ _ _ ↦ ?_⟩⟩
    have hcopies : J.canonicalPartiteCopies P F = Fintype.piFinset P := by
      ext v; simp [hFe]
    rw [hcopies, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i, prod_const, card_univ,
      Fintype.card_fin, expectedPartiteCopies_def, hFe]
    simp only [notMem_empty, false_and, exists_false, filter_false, card_empty, pow_zero,
      prod_const_one, mul_one, prod_empty, Nat.cast_pow, sub_self, abs_zero]
    positivity
  · have hFne : F.edges.Nonempty := ne_empty_iff_nonempty.mp hFe
    have hqpos : 0 < #F.edges := card_pos.mpr hFne
    let ε₀ : ℝ := min ε 1
    have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
    let η : ℝ := ε₀ * dk ^ #F.edges / (2 * (#F.edges : ℝ))
    have hη : 0 < η := by positivity
    let δk : ℝ := η ^ 2 / 64
    have hδk : 0 < δk := by positivity
    refine ⟨δk, hδk, fun d hd ↦ ?_⟩
    have hd_low : ∀ j ∈ Icc 2 (k - 1), 0 < d j ∧ d j ≤ 1 := fun j hj ↦
      hd j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by omega)⟩)
    have hd_k : 0 < d k ∧ d k ≤ 1 := hd k (mem_Icc.mpr ⟨hk, by omega⟩)
    -- 1. Shadow IH
    obtain ⟨δk_sh, hδk_sh, hsh_all⟩ :=
      ih (shadow F) (by positivity : (0 : ℝ) < ε₀ / 2) hd_k.1 hd_k.2
    obtain ⟨δ_sh, r_sh, n₀_sh, hδ_sh, _, hn₀_sh, hsh_main⟩ := hsh_all d hd_low
    let δ_sh' : ℝ := min δ_sh (δk_sh ^ 2 / ((2 ^ r_sh : ℕ) : ℝ))
    have hδ_sh' : 0 < δ_sh' := lt_min hδ_sh (by positivity)
    -- 2. Complete k-clique IH
    obtain ⟨δk_cl, hδk_cl, hcl_all⟩ := ih (UniformHypergraph.complete k (Fin (k + 1)))
      (by norm_num : (0 : ℝ) < 1 / 2) hd_k.1 hd_k.2
    obtain ⟨δ_cl, r_cl, n₀_cl, hδ_cl, _, hn₀_cl, hcl_main⟩ := hcl_all d hd_low
    let δ_cl' : ℝ := min δ_cl (δk_cl ^ 2 / ((2 ^ r_cl : ℕ) : ℝ))
    have hδ_cl' : 0 < δ_cl' := lt_min hδ_cl (by positivity)
    -- 3. Doubled pattern IH for each edge `e ∈ F.edges`
    have hdbl_spec : ∀ e : Finset (Fin m), ∃ (δe : ℝ) (n₀e : ℕ), 0 < δe ∧ 1 ≤ n₀e ∧
        ∃ (δke : ℝ) (re : ℕ), 0 < δke ∧ δe ≤ δke ^ 2 / ((2 ^ re : ℕ) : ℝ) ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P' : Fin (dblN e) → Finset V)
            (J' : HypergraphComplex k V),
            n₀e ≤ n → (∀ a, #(P' a) = n) → J'.IsPartiteComplex P' →
            (∀ j (hj : j ∈ Icc 2 (k - 1)) (S : Finset (Fin (dblN e))) (hSj : #S = j),
              (∃ T ∈ (doublePattern F e).edges, S ⊆ T) →
              J'.IsPartitePolyadicRegular P' S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) δe (d j) 1) →
            (∀ T (hT : T ∈ (doublePattern F e).edges),
              J'.IsPartitePolyadicRegular P' T ((doublePattern F e).edge_card T hT).le
                δke (d k) re) →
            |(#(J'.canonicalPartiteCopies P' (doublePattern F e)) : ℝ) -
                expectedPartiteCopies (doublePattern F e) n d (fun _ ↦ d k)| ≤
              1 * expectedPartiteCopies (doublePattern F e) n d (fun _ ↦ d k) := by
      intro e
      obtain ⟨δke, hδke, hall⟩ := ih (doublePattern F e) zero_lt_one hd_k.1 hd_k.2
      obtain ⟨δe0, re, n₀e, hδe0, _, hn₀e, hmain⟩ := hall d hd_low
      let δe : ℝ := min δe0 (δke ^ 2 / ((2 ^ re : ℕ) : ℝ))
      refine ⟨δe, n₀e, lt_min hδe0 (by positivity), hn₀e, δke, re, hδke, min_le_right _ _,
        fun V _ n P' J' hn hP' hpart' hlow' htop' ↦ ?_⟩
      exact hmain V n P' J' (fun _ ↦ d k) hn hP' hpart'
        (fun j hj S hSj hcov ↦ isPartitePolyadicRegular_mono_delta (min_le_left _ _)
          (hlow' j hj S hSj hcov))
        (fun T hT ↦ ⟨le_rfl, hd_k.2, htop' T hT⟩)
    let δ_dbl : Finset (Fin m) → ℝ := fun e ↦ (hdbl_spec e).choose
    let n₀_dbl : Finset (Fin m) → ℕ := fun e ↦ (hdbl_spec e).choose_spec.choose
    let q_edge : Finset (Fin m) → ℝ := fun e ↦
      ∏ j ∈ Icc 2 k, (d j) ^ #((coveredSets F j).filter (fun S ↦ ¬ S ⊆ e))
    have hq_pos : ∀ e, 0 < q_edge e := fun e ↦
      prod_pos fun j hj ↦ pow_pos (hd j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by
        have := (mem_Icc.mp hj).2; omega⟩)).1 _
    let r_edge : Finset (Fin m) → ℕ := fun e ↦ max 1 (Nat.floor (η / (8 * q_edge e)))
    let δ : ℝ := min (min δ_sh' δ_cl') (F.edges.inf' hFne δ_dbl)
    let r : ℕ := F.edges.sup' hFne r_edge
    let n₀ : ℕ := max (max n₀_sh n₀_cl) (F.edges.sup' hFne n₀_dbl)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ_sh' hδ_cl')
      ((lt_inf'_iff hFne).mpr fun e _ ↦ (hdbl_spec e).choose_spec.choose_spec.1)
    have hr_ge1 : 1 ≤ r := by
      obtain ⟨e₀, he₀⟩ := hFne
      exact (le_max_left 1 _).trans (le_sup' r_edge he₀)
    have hn₀_ge1 : 1 ≤ n₀ := hn₀_sh.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨δ, r, n₀, hδ_pos, hr_ge1, hn₀_ge1, fun V _ n P J dke hn hP hpart hlow htop ↦ ?_⟩
    have hdisj := (isPartiteComplex_iff.mp hpart).1
    -- Apply shadow IH
    set Exp₀ : ℝ := expectedPartiteCopies (shadow F) n d (fun _ ↦ d k)
    have hExp₀_pos : 0 < Exp₀ := by
      dsimp only [Exp₀]
      rw [expectedPartiteCopies_shadow hk F d]
      exact mul_pos (pow_pos (Nat.cast_pos.mpr (hn₀_ge1.trans hn)) _)
        (prod_pos fun j hj ↦ pow_pos (hd j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by
          have := (mem_Icc.mp hj).2; omega⟩)).1 _)
    have hδ_le_sh : δ ≤ δ_sh' := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_cl : δ ≤ δ_cl' := (min_le_left _ _).trans (min_le_right _ _)
    have hsh_res : |(#(partialCopies J P F ∅) : ℝ) - Exp₀| ≤ (ε₀ / 2) * Exp₀ := by
      rw [← canonicalPartiteCopies_truncateComplex_shadow J P F]
      refine hsh_main V n P (truncateComplex J) (fun _ ↦ d k)
        (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hP
        (isPartiteComplex_truncateComplex hpart) ?_ ?_
      · intro j hj S hSj ⟨T, hT, hST⟩
        rcases (mem_coveredSets.mp hT).2 with ⟨e, heF, hTe⟩
        have hreg := hlow j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
          (mem_Icc.mp hj).2.trans (by omega)⟩) S hSj ⟨e, heF, hST.trans hTe⟩
        exact isPartitePolyadicRegular_truncateComplex
          (isPartitePolyadicRegular_mono_delta (hδ_le_sh.trans (min_le_left _ _)) hreg)
      · intro T hT
        refine ⟨le_rfl, hd_k.2, ?_⟩
        rcases (mem_coveredSets.mp hT).2 with ⟨e, heF, hTe⟩
        have hTk : #T = k := (shadow F).edge_card T hT
        have hreg := hlow k (mem_Icc.mpr ⟨hk, by omega⟩) T hTk ⟨e, heF, hTe⟩
        have hbound : ((2 ^ r_sh : ℕ) : ℝ) * δ ≤ δk_sh * δk_sh := by
          have h1 : δ ≤ δk_sh ^ 2 / ((2 ^ r_sh : ℕ) : ℝ) := hδ_le_sh.trans (min_le_right _ _)
          have h2 : (0 : ℝ) < ((2 ^ r_sh : ℕ) : ℝ) := by positivity
          have h3 := (le_div_iff₀ h2).mp h1
          linarith [sq δk_sh]
        exact isPartitePolyadicRegular_truncateComplex
          (isPartitePolyadicRegular_of_one hδ_pos.le hδk_sh hd_k.1.le hd_k.2 hbound hreg)
    -- Single-edge telescoping step via sampling + Bonferroni
    have hstep : ∀ E ⊆ F.edges, ∀ e ∈ F.edges, e ∉ E →
        |(#(partialCopies J P F (insert e E)) : ℝ) - dke e * (#(partialCopies J P F E) : ℝ)| ≤
          η * Exp₀ := by
      intro E hE e heF heE
      have hcarde : #e = k + 1 := F.edge_card e heF
      -- Bounds on `#K_e` from complete clique IH
      let σ : Fin (k + 1) ≃ {i : Fin m // i ∈ e} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcarde])).symm
      set K_exp : ℝ :=
        expectedPartiteCopies (UniformHypergraph.complete k (Fin (k + 1))) n d (fun _ ↦ d k)
      have hK_exp_pos : 0 < K_exp := by
        dsimp only [K_exp]
        rw [expectedPartiteCopies_complete_clique hk F heF d]
        exact mul_pos (pow_pos (Nat.cast_pos.mpr (hn₀_ge1.trans hn)) _)
          (prod_pos fun j hj ↦ pow_pos (hd j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by
            have := (mem_Icc.mp hj).2; omega⟩)).1 _)
      have hcl_res : |(#(J.partiteSupportedCliques P e hcarde.le) : ℝ) - K_exp| ≤
          (1 / 2) * K_exp := by
        rw [← card_canonicalPartiteCopies_restrictComplex J P hpart hcarde σ]
        refine hcl_main V n (fun a ↦ P (σ a).val) (restrictComplex J (fun a ↦ P (σ a).val))
          (fun _ ↦ d k) (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
          (fun a ↦ hP (σ a).val) (isPartiteComplex_restrictComplex hpart σ) ?_ ?_
        · intro j hj S hSj _
          have hinj : Function.Injective (fun a ↦ (σ a).val) :=
            Subtype.val_injective.comp σ.injective
          have hS'card : #(S.image fun a ↦ (σ a).val) = j := by
            rw [card_image_of_injective S hinj, hSj]
          have hS'sub : (S.image fun a ↦ (σ a).val) ⊆ e := fun i hi ↦ by
            rcases mem_image.mp hi with ⟨a, _, rfl⟩; exact (σ a).property
          have hreg := hlow j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
            (mem_Icc.mp hj).2.trans (by omega)⟩) _ hS'card ⟨e, heF, hS'sub⟩
          exact isPartitePolyadicRegular_restrictComplex σ
            (isPartitePolyadicRegular_mono_delta (hδ_le_cl.trans (min_le_left _ _)) hreg)
        · intro T hT
          refine ⟨le_rfl, hd_k.2, ?_⟩
          have hinj : Function.Injective (fun a ↦ (σ a).val) :=
            Subtype.val_injective.comp σ.injective
          have hT'card : #(T.image fun a ↦ (σ a).val) = k := by
            rw [card_image_of_injective T hinj, UniformHypergraph.mem_edges_complete.mp hT]
          have hT'sub : (T.image fun a ↦ (σ a).val) ⊆ e := fun i hi ↦ by
            rcases mem_image.mp hi with ⟨a, _, rfl⟩; exact (σ a).property
          have hreg := hlow k (mem_Icc.mpr ⟨hk, by omega⟩) _ hT'card ⟨e, heF, hT'sub⟩
          have hbound : ((2 ^ r_cl : ℕ) : ℝ) * δ ≤ δk_cl * δk_cl := by
            have h1 : δ ≤ δk_cl ^ 2 / ((2 ^ r_cl : ℕ) : ℝ) := hδ_le_cl.trans (min_le_right _ _)
            have h2 : (0 : ℝ) < ((2 ^ r_cl : ℕ) : ℝ) := by positivity
            have h3 := (le_div_iff₀ h2).mp h1
            linarith [sq δk_cl]
          exact isPartitePolyadicRegular_restrictComplex σ
            (isPartitePolyadicRegular_of_one hδ_pos.le hδk_cl hd_k.1.le hd_k.2 hbound hreg)
      set K : ℝ := (#(J.partiteSupportedCliques P e hcarde.le) : ℝ)
      have hK_lo : (1 / 2) * K_exp ≤ K := by linarith [(abs_le.mp hcl_res).1]
      have hK_hi : K ≤ 2 * K_exp := by linarith [(abs_le.mp hcl_res).2]
      have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_lo
      -- Bounds on pairwise overlap from doubled pattern IH
      obtain ⟨_, _, δke, re, hδke, hδe_bound, hdbl_main⟩ :=
        (hdbl_spec e).choose_spec.choose_spec
      have hδ_le_e : δ ≤ δ_dbl e := (min_le_right _ _).trans (inf'_le δ_dbl heF)
      have hn₀_le_e : n₀_dbl e ≤ n := ((le_sup' n₀_dbl heF).trans (le_max_right _ _)).trans hn
      have hdbl_res :
          |(#((doubleComplex J P e).canonicalPartiteCopies (doubleParts P e)
              (doublePattern F e)) : ℝ) -
            expectedPartiteCopies (doublePattern F e) n d (fun _ ↦ d k)| ≤
          1 * expectedPartiteCopies (doublePattern F e) n d (fun _ ↦ d k) := by
        refine hdbl_main (V × Bool) n (doubleParts P e) (doubleComplex J P e) hn₀_le_e
          (card_doubleParts P hP e) (isPartiteComplex_doubleComplex hpart e) ?_ ?_
        · intro j hj S' hS'j hcov
          obtain ⟨hinjS', hScov⟩ := dblProj_image_of_cov hcov
          have hSproj : #(S'.image fun a ↦ dblProj (dblEquiv e a)) = j := by
            rw [card_image_of_injOn hinjS', hS'j]
          have hreg := hlow j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
            (mem_Icc.mp hj).2.trans (by omega)⟩) _ hSproj hScov
          exact isPartitePolyadicRegular_doubleComplex hpart F e hcov
            (isPartitePolyadicRegular_mono_delta hδ_le_e hreg)
        · intro T' hT'
          have hcov : ∃ T ∈ (doublePattern F e).edges, T' ⊆ T := ⟨T', hT', Subset.rfl⟩
          obtain ⟨hinjT', hTcov⟩ := dblProj_image_of_cov hcov
          have hTproj : #(T'.image fun a ↦ dblProj (dblEquiv e a)) = k := by
            rw [card_image_of_injOn hinjT', (doublePattern F e).edge_card T' hT']
          have hreg := hlow k (mem_Icc.mpr ⟨hk, by omega⟩) _ hTproj hTcov
          have hbound : ((2 ^ re : ℕ) : ℝ) * δ ≤ δke * δke := by
            have h1 : δ ≤ δke ^ 2 / ((2 ^ re : ℕ) : ℝ) := hδ_le_e.trans hδe_bound
            have h2 : (0 : ℝ) < ((2 ^ re : ℕ) : ℝ) := by positivity
            have h3 := (le_div_iff₀ h2).mp h1
            linarith [sq δke]
          exact isPartitePolyadicRegular_doubleComplex hpart F e hcov
            (isPartitePolyadicRegular_of_one hδ_pos.le hδke hd_k.1.le hd_k.2 hbound hreg)
      obtain ⟨hExp₀_fac, hDbl_fac⟩ := expectedPartiteCopies_doublePattern hk F heF d
      have hover_empty : ∑ h₁ ∈ outsideBox P e, ∑ h₂ ∈ outsideBox P e,
          (#(fiberSet J P F ∅ e h₁ ∩ fiberSet J P F ∅ e h₂) : ℝ) ≤
            4 * (q_edge e) ^ 2 * (#(outsideBox P e) : ℝ) ^ 2 * K := by
        have hle2 : (#((doubleComplex J P e).canonicalPartiteCopies (doubleParts P e)
            (doublePattern F e)) : ℝ) ≤
            2 * expectedPartiteCopies (doublePattern F e) n d (fun _ ↦ d k) := by
          linarith [(abs_le.mp hdbl_res).2]
        rw [card_canonicalPartiteCopies_doubleComplex J P hpart F e, Nat.cast_sum] at hle2
        simp_rw [Nat.cast_sum] at hle2
        rw [hDbl_fac] at hle2
        have hbox_card : (#(outsideBox P e) : ℝ) = (n : ℝ) ^ (m - (k + 1)) := by
          rw [card_outsideBox P hP e, hcarde, Nat.cast_pow]
        rw [hbox_card]
        calc ∑ h₁ ∈ outsideBox P e, ∑ h₂ ∈ outsideBox P e,
              (#(fiberSet J P F ∅ e h₁ ∩ fiberSet J P F ∅ e h₂) : ℝ)
            ≤ 2 * (q_edge e ^ 2 * ((n : ℝ) ^ (m - (k + 1))) ^ 2 * K_exp) := hle2
          _ ≤ 2 * (q_edge e ^ 2 * ((n : ℝ) ^ (m - (k + 1))) ^ 2 * (2 * K)) := by
              have : K_exp ≤ 2 * K := by linarith
              gcongr
          _ = 4 * (q_edge e) ^ 2 * ((n : ℝ) ^ (m - (k + 1))) ^ 2 * K := by ring
      have hover : ∑ h₁ ∈ outsideBox P e, ∑ h₂ ∈ outsideBox P e,
          (#(fiberSet J P F E e h₁ ∩ fiberSet J P F E e h₂) : ℝ) ≤
            4 * (q_edge e) ^ 2 * (#(outsideBox P e) : ℝ) ^ 2 * K := by
        refine (sum_le_sum fun h₁ _ ↦ sum_le_sum fun h₂ _ ↦ ?_).trans hover_empty
        exact Nat.cast_le.mpr (card_le_card (inter_subset_inter
          (fiberSet_subset_empty J P F E e h₁) (fiberSet_subset_empty J P F E e h₂)))
      -- Contradiction if discrepancy exceeds `η * Exp₀`
      by_contra hbig
      push Not at hbig
      rw [card_partialCopies_insert_eq_sum_inter_fiberSet J P F E e hdisj,
        card_partialCopies_eq_sum_fiberSet J P F E e hdisj,
        Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib] at hbig
      have hbox_card : (#(outsideBox P e) : ℝ) = (n : ℝ) ^ (m - (k + 1)) := by
        rw [card_outsideBox P hP e, hcarde, Nat.cast_pow]
      have hbox_pos : 0 < #(outsideBox P e) := by
        rw [card_outsideBox P hP e]
        exact pow_pos (hn₀_ge1.trans hn) _
      have hdisc_gt : (η / 2) * q_edge e * (#(outsideBox P e) : ℝ) * K <
          |∑ h ∈ outsideBox P e, ((#(J.faces (k + 1) le_rfl ∩ fiberSet J P F E e h) : ℝ) -
            dke e * (#(fiberSet J P F E e h) : ℝ))| := by
        have hle_exp : (η / 2) * q_edge e * (#(outsideBox P e) : ℝ) * K ≤ η * Exp₀ := by
          dsimp only [Exp₀]
          rw [hExp₀_fac, hbox_card]
          have hqnn : 0 ≤ q_edge e := (hq_pos e).le
          have hnnn : 0 ≤ (n : ℝ) ^ (m - (k + 1)) := by positivity
          calc (η / 2) * q_edge e * (n : ℝ) ^ (m - (k + 1)) * K
              ≤ (η / 2) * q_edge e * (n : ℝ) ^ (m - (k + 1)) * (2 * K_exp) := by gcongr
            _ = η * (q_edge e * (n : ℝ) ^ (m - (k + 1)) * K_exp) := by ring
        exact hle_exp.trans_lt hbig
      obtain ⟨hdk_le, hdke1, hreg_top⟩ := htop e heF
      obtain ⟨t, keep, ht_mem, hsample⟩ := exists_tuple_sampling_discrepancy
        (outsideBox P e) hbox_pos (J.faces (k + 1) le_rfl) (hdk.le.trans hdk_le) hdke1
        (fun h ↦ fiberSet J P F E e h) hη (hq_pos e) hK_pos hdisc_gt hover
      let Q : Fin (r_edge e) → Finset (Finset V) :=
        fun s ↦ if keep s then slicePolyad J P F E e (t s) else ∅
      have hQ_sub : ∀ s, Q s ⊆ J.faces (#e - 1) ((Nat.sub_le #e 1).trans hcarde.le) := fun s ↦ by
        dsimp only [Q]
        split_ifs
        · rw [faces_eq_of_eq J (by rw [hcarde] : #e - 1 = k + 1 - 1)]
          exact slicePolyad_subset J P F E e (t s)
        · exact empty_subset _
      have hU_eq : (univ.biUnion fun s : Fin (r_edge e) ↦ partiteCliques P e (Q s)) =
          (univ.biUnion fun s : Fin (r_edge e) ↦
            if keep s then fiberSet J P F E e (t s) else ∅) := by
        refine biUnion_congr rfl fun s _ ↦ ?_
        dsimp only [Q]
        split_ifs
        · exact (fiberSet_eq_partiteCliques (by omega) J P F E e hE heF heE hdisj
            (ht_mem s)).symm
        · exact partiteCliques_empty
      have hreg_re :=
        isPartitePolyadicRegular_mono_r (le_max_left 1 _) (le_sup' r_edge heF) hreg_top
      have hdisc_le := isPartitePolyadicRegular_discrepancy hδk.le (hdk.le.trans hdk_le) hdke1
        hreg_re Q hQ_sub
      have hface : J.faces #e hcarde.le = J.faces (k + 1) le_rfl := faces_eq_of_eq J hcarde
      rw [hface, hU_eq] at hdisc_le
      exact not_lt_of_ge hdisc_le hsample
    -- Close telescoping over `F.edges`
    have htel := telescoping_partialCopies J P F dke Exp₀ ε₀ η
      (fun e he ↦ ⟨hdk.le.trans (htop e he).1, (htop e he).2.1⟩) hsh_res hstep F.edges Subset.rfl
    have hexp_full : expectedPartiteCopies F n d dke = Exp₀ * ∏ e ∈ F.edges, dke e := by
      dsimp only [Exp₀]
      rw [expectedPartiteCopies_def, expectedPartiteCopies_shadow hk F d, Nat.add_sub_cancel]
      simp_rw [filter_powersetCard_eq_coveredSets]
    rw [partialCopies_full J P F hpart, ← hexp_full] at htel
    have hprod_ge : dk ^ #F.edges ≤ ∏ e ∈ F.edges, dke e := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ ↦ hdk.le) (fun e he ↦ (htop e he).1)
    have hqR : (0 : ℝ) < (#F.edges : ℝ) := Nat.cast_pos.mpr hqpos
    have hcoeff : (ε₀ / 2) * (∏ e ∈ F.edges, dke e) + (#F.edges : ℝ) * η ≤
        ε * ∏ e ∈ F.edges, dke e := by
      have hmul : (#F.edges : ℝ) * η = (ε₀ / 2) * dk ^ #F.edges := by
        dsimp only [η]; field_simp [hqR.ne']
      rw [hmul]
      have h1 : (ε₀ / 2) * (∏ e ∈ F.edges, dke e) + (ε₀ / 2) * dk ^ #F.edges ≤
          ε₀ * ∏ e ∈ F.edges, dke e := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_left ε 1)
        (prod_nonneg fun e he ↦ hdk.le.trans (htop e he).1))
    exact htel.trans <| by
      rw [hexp_full, show ε * (Exp₀ * ∏ e ∈ F.edges, dke e) =
        (ε * ∏ e ∈ F.edges, dke e) * Exp₀ by ring]
      exact mul_le_mul_of_nonneg_right hcoeff hExp₀_pos.le

/-- Pure-proof under standard Lean axioms of the Nagle–Rödl–Schacht / Gowers dense `k`-uniform
hypergraph counting
lemma by induction on uniformity `k ≥ 2`. -/
theorem dense_hypergraph_counting_proof.{u} {k m : ℕ} (hk : 2 ≤ k)
    (F : UniformHypergraph k (Fin m))
    {ε dk : ℝ} (hε : 0 < ε) (hdk : 0 < dk) (hdk1 : dk ≤ 1) :
    ∃ δk : ℝ, 0 < δk ∧
      ∀ d : ℕ → ℝ, (∀ j ∈ Icc 2 (k - 1), 0 < d j ∧ d j ≤ 1) →
        ∃ (δ : ℝ) (r n₀ : ℕ), 0 < δ ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P : Fin m → Finset V)
            (J : HypergraphComplex k V) (dke : Finset (Fin m) → ℝ),
            n₀ ≤ n → (∀ i, #(P i) = n) → J.IsPartiteComplex P →
            (∀ j (hj : j ∈ Icc 2 (k - 1)) (S : Finset (Fin m)) (hSj : #S = j),
              (∃ e ∈ F.edges, S ⊆ e) →
              J.IsPartitePolyadicRegular P S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) δ (d j) 1) →
            (∀ e (he : e ∈ F.edges), dk ≤ dke e ∧ dke e ≤ 1 ∧
              J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk (dke e) r) →
            |(#(J.canonicalPartiteCopies P F) : ℝ) - expectedPartiteCopies F n d dke| ≤
              ε * expectedPartiteCopies F n d dke := by
  induction k, hk using Nat.le_induction generalizing m ε dk with
  | base => exact dense_hypergraph_counting_two.{u} F hε hdk hdk1
  | succ k hk ih =>
      exact dense_hypergraph_counting_succ.{u} hk ih F hε hdk hdk1

end MainCountingProof

end HypergraphComplex

end TauCeti
