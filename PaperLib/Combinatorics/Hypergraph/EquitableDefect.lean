module

public import PaperLib.Combinatorics.Hypergraph.Kneser

import PaperLib.Combinatorics.Hypergraph.SimplicialTucker
import Mathlib.FieldTheory.Finite.Basic

/-!
# Abyazi Sani–Alishahi Equitable Defect Bound and Alon–Frankl–Lovász Formula

This module proves the Abyazi Sani–Alishahi equitable colorability defect lower bound on general
Kneser chromatic numbers (`Hypergraph.equitableColorabilityDefect_le_mul_chromaticNum`,
`Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber`), deduces Kříž's classical
colorability defect bound (`Hypergraph.ceil_colorabilityDefect_div_le_chromaticNumber`), establishes
the exact Alon–Frankl–Lovász chromatic formula for general Kneser hypergraphs of complete uniform
hypergraphs (`Hypergraph.chromaticNumber_kneserHypergraph_completeUniform`), and constructs the
`7`-vertex graph `SimpleGraph.twoUniversalSevenGraph` witnessing strict separation between `cd^3`
and `ecd^3` (`SimpleGraph.twoUniversalSevenGraph_cd_lt_ecd_separation`).

For prime `p`, the Abyazi Sani–Alishahi inequality is proved via Meunier's discrete `ℤ_p`-Tucker
lemma (`ZMod.exists_chain_of_equivariant_labeling`) using an equivariant labeling on
`ZMod.SignedPoset p n` that combines equitable fiber trimming with a minimum-hyperedge Kneser
coloring witness; composite `r ≥ 2` then follows by strong induction and Alon–Frankl–Lovász
multiplicative defect composition (`Hypergraph.equitableColorabilityDefect_mul_le`).

## Main declarations

- `Hypergraph.equitableColorabilityDefect_le_mul_chromaticNum_of_prime`,
  `Hypergraph.equitableColorabilityDefect_le_mul_chromaticNum`,
  `Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNum`,
  `Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber`,
  `Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_finite`: Abyazi
  Sani–Alishahi equitable colorability defect lower bounds on `χ(KG^r(H))` (2018).
- `Hypergraph.colorabilityDefect_le_mul_chromaticNum`,
  `Hypergraph.ceil_colorabilityDefect_div_le_chromaticNum`,
  `Hypergraph.ceil_colorabilityDefect_div_le_chromaticNumber`,
  `Hypergraph.ceil_colorabilityDefect_div_le_chromaticNumber_of_finite`: Kříž's classical
  colorability defect lower bounds on `χ(KG^r(H))` (1992).
- `Hypergraph.chromaticNumber_kneserHypergraph_completeUniform`,
  `Hypergraph.chromaticNum_kneserHypergraph_completeUniform`: Alon–Frankl–Lovász exact chromatic
  number formula for `KG^r(K_n^(k))` (1986).
- `SimpleGraph.twoUniversalSevenGraph`, `SimpleGraph.twoUniversalSevenGraph_def`,
  `SimpleGraph.twoUniversalSevenGraph_adj`,
  `SimpleGraph.instDecidableRelTwoUniversalSevenGraphAdj`,
  `SimpleGraph.colorabilityDefect_twoUniversalSevenGraph_three`,
  `SimpleGraph.equitableColorabilityDefect_twoUniversalSevenGraph_three`,
  `SimpleGraph.chromaticNumber_kneserHypergraph_twoUniversalSevenGraph_three`,
  `SimpleGraph.chromaticNum_kneserHypergraph_twoUniversalSevenGraph_three`,
  `SimpleGraph.twoUniversalSevenGraph_cd_lt_ecd_separation`: `7`-vertex strict separation between
  `cd^3` (`0`) and `ecd^3` (`2`).

## References

* Saeed Shaebani, *Concerning Two Conjectures of Frick and Jafari*, arXiv:2206.00836 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Function Hypergraph

namespace Hypergraph

/-! ### 1. Abyazi Sani–Alishahi Theorem for Prime `p` via Meunier's `ℤ_p`-Tucker Lemma -/

section PrimeEquitableDefect

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun j := (j.val : ZMod p)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv a := ZMod.natCast_zmod_val a

private noncomputable def firstSign {p n : ℕ} (X : ZMod.SignedPoset p n) : ZMod p :=
  let supp := Finset.univ.filter (fun k : Fin n ↦ (X.val k).isSome)
  let hne : supp.Nonempty := let ⟨k, hk⟩ :=
      X.property; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  (X.val (supp.min' hne)).get (Finset.mem_filter.mp (Finset.min'_mem supp hne)).2

private lemma firstSign_signedPosetShift {p n : ℕ} (g : ZMod p) (X : ZMod.SignedPoset p n) :
    firstSign (ZMod.signedPosetShift g X) = g + firstSign X := by
  let suppX := Finset.univ.filter (fun k : Fin n ↦ (X.val k).isSome)
  have hneX : suppX.Nonempty :=
    let ⟨k, hk⟩ := X.property; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hsupp_eq : Finset.univ.filter
      (fun k : Fin n ↦ ((ZMod.signedPosetShift g X).val k).isSome) = suppX := by
    ext k; simp [suppX]
  let k₀ : Fin n := suppX.min' hneX
  have hk₀_some : (X.val k₀).isSome := (Finset.mem_filter.mp (Finset.min'_mem suppX hneX)).2
  have hmin_eq : (Finset.univ.filter
      (fun k : Fin n ↦ ((ZMod.signedPosetShift g X).val k).isSome)).min'
        (hsupp_eq.symm ▸ hneX) = k₀ := by congr 1
  have hval : (ZMod.signedPosetShift g X).val k₀ = some (g + (X.val k₀).get hk₀_some) := by
    rw [ZMod.coe_signedPosetShift, ZMod.signedShift_apply]
    conv_lhs => rw [← Option.some_get hk₀_some]
    rfl
  apply Option.some.inj
  change some (firstSign (ZMod.signedPosetShift g X)) = some (g + (X.val k₀).get hk₀_some)
  rw [firstSign, Option.some_get, hmin_eq, hval]

variable {V : Type*}

private noncomputable def signedFiber {p n : ℕ} (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) (i : ZMod p) : Finset V := by
  classical exact (Finset.univ.filter (fun k : Fin n ↦ X.val k = some i)).map emb

private lemma mem_signedFiber_iff {p n : ℕ} (emb : Fin n ↪ V) (X : ZMod.SignedPoset p n)
    (i : ZMod p) (v : V) :
    v ∈ signedFiber emb X i ↔ ∃ k : Fin n, X.val k = some i ∧ emb k = v := by
  classical simp [signedFiber]

private lemma disjoint_signedFiber {p n : ℕ} (emb : Fin n ↪ V) (X : ZMod.SignedPoset p n)
    {i j : ZMod p} (hij : i ≠ j) : Disjoint (signedFiber emb X i) (signedFiber emb X j) := by
  classical
  refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
  obtain ⟨k₁, hk₁, rfl⟩ := (mem_signedFiber_iff emb X i v).mp hvi
  obtain ⟨k₂, hk₂, heq⟩ := (mem_signedFiber_iff emb X j (emb k₁)).mp hvj
  cases emb.injective heq; exact hij (Option.some.inj (hk₁.symm.trans hk₂))

private lemma signedFiber_subset_of_signedLe {p n : ℕ} (emb : Fin n ↪ V)
    {X Y : ZMod.SignedPoset p n} (hXY : ZMod.SignedLe X.val Y.val) (i : ZMod p) :
    signedFiber emb X i ⊆ signedFiber emb Y i := fun v hv ↦ by
  obtain ⟨k, hk, rfl⟩ := (mem_signedFiber_iff emb X i v).mp hv
  exact (mem_signedFiber_iff emb Y i (emb k)).mpr ⟨k, ZMod.signedLe_iff.mp hXY k i hk, rfl⟩

private lemma eq_of_signedLe_of_card_signedFiber_eq {p n : ℕ} (emb : Fin n ↪ V)
    {X Y : ZMod.SignedPoset p n} (hXY : ZMod.SignedLe X.val Y.val)
    (hcard : ∀ i : ZMod p, (signedFiber emb X i).card = (signedFiber emb Y i).card) :
    X = Y := by
  have hfib : ∀ i : ZMod p, signedFiber emb X i = signedFiber emb Y i := fun i ↦
    Finset.eq_of_subset_of_card_le (signedFiber_subset_of_signedLe emb hXY i) (hcard i).ge
  ext1; funext k
  cases hx : X.val k with
  | none =>
    cases hy : Y.val k with
    | none => rfl
    | some b =>
      have hmem : emb k ∈ signedFiber emb X b :=
        hfib b ▸ (mem_signedFiber_iff emb Y b (emb k)).mpr ⟨k, hy, rfl⟩
      obtain ⟨k', hk', heq⟩ := (mem_signedFiber_iff emb X b (emb k)).mp hmem
      cases emb.injective heq; rw [hx] at hk'; cases hk'
  | some a => exact (ZMod.signedLe_iff.mp hXY k a hx).symm

private lemma signedFiber_signedPosetShift {p n : ℕ} (emb : Fin n ↪ V) (g : ZMod p)
    (X : ZMod.SignedPoset p n) (j : ZMod p) :
    signedFiber emb (ZMod.signedPosetShift g X) j = signedFiber emb X (j - g) := by
  ext v
  simp only [mem_signedFiber_iff, ZMod.coe_signedPosetShift, ZMod.signedShift_apply,
    Option.map_eq_some_iff]
  exact ⟨fun ⟨k, ⟨a, hka, hga⟩, hvk⟩ ↦ ⟨k, eq_sub_of_add_eq' hga ▸ hka, hvk⟩,
    fun ⟨k, hk, hvk⟩ ↦ ⟨k, ⟨j - g, hk, add_sub_cancel _ _⟩, hvk⟩⟩

private lemma signedFiber_signedPosetShift_add {p n : ℕ} (emb : Fin n ↪ V) (g : ZMod p)
    (X : ZMod.SignedPoset p n) (i : ZMod p) :
    signedFiber emb (ZMod.signedPosetShift g X) (g + i) = signedFiber emb X i := by
  rw [signedFiber_signedPosetShift, add_sub_cancel_left]

private lemma unique_signedFiber_of_subset {p n : ℕ} (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) {e : Set V} (hne : e.Nonempty) {i₁ i₂ : ZMod p}
    (h₁ : e ⊆ (signedFiber emb X i₁ : Set V)) (h₂ : e ⊆ (signedFiber emb X i₂ : Set V)) :
    i₁ = i₂ := by
  by_contra hne_i; obtain ⟨v, hve⟩ := hne
  exact Finset.disjoint_left.mp (disjoint_signedFiber emb X hne_i) (h₁ hve) (h₂ hve)

private noncomputable def edgeSign {p n : ℕ} (emb : Fin n ↪ V) (e : Set V)
    (X : ZMod.SignedPoset p n) : ZMod p := by
  classical exact if h : ∃ i : ZMod p, e ⊆ (signedFiber emb X i : Set V) then h.choose else 0

private lemma subset_signedFiber_edgeSign {p n : ℕ} (emb : Fin n ↪ V) {e : Set V}
    {X : ZMod.SignedPoset p n} (hex : ∃ i : ZMod p, e ⊆ (signedFiber emb X i : Set V)) :
    e ⊆ (signedFiber emb X (edgeSign emb e X) : Set V) := by
  classical rw [edgeSign, dite_eq_left hex]; exact hex.choose_spec

private lemma edgeSign_signedPosetShift {p n : ℕ} (emb : Fin n ↪ V) (g : ZMod p) {e : Set V}
    (hne : e.Nonempty) {X : ZMod.SignedPoset p n}
    (hex : ∃ i : ZMod p, e ⊆ (signedFiber emb X i : Set V)) :
    edgeSign emb e (ZMod.signedPosetShift g X) = g + edgeSign emb e X := by
  have hsub2 : e ⊆
      (signedFiber emb (ZMod.signedPosetShift g X) (g + edgeSign emb e X) : Set V) := by
    rw [signedFiber_signedPosetShift_add]; exact subset_signedFiber_edgeSign emb hex
  exact unique_signedFiber_of_subset emb _ hne (subset_signedFiber_edgeSign emb ⟨_, hsub2⟩) hsub2

private noncomputable def signedMu {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) : ℕ :=
  (Finset.univ.image (fun i : ZMod p ↦ (signedFiber emb X i).card)).min'
    (Finset.univ_nonempty.image _)

private lemma signedMu_le_card {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) (i : ZMod p) :
    signedMu emb X ≤ (signedFiber emb X i).card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private noncomputable def signedBigB {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) : Finset (ZMod p) :=
  Finset.univ.filter (fun i : ZMod p ↦ signedMu emb X + 1 ≤ (signedFiber emb X i).card)

private lemma card_signedBigB_lt {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) : (signedBigB emb X).card < p := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image (fun i : ZMod p ↦ (signedFiber emb X i).card))
    (Finset.univ_nonempty.image _))
  have hi₀' : (signedFiber emb X i₀).card = signedMu emb X := hi₀
  have hnot : i₀ ∉ signedBigB emb X := by
    simp only [signedBigB, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  exact (Finset.card_lt_card ⟨Finset.subset_univ _,
    fun h ↦ hnot (h (Finset.mem_univ i₀))⟩).trans_eq (by rw [Finset.card_univ, ZMod.card])

private noncomputable def signedEEq {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) : ℕ :=
  ∑ i : ZMod p, min ((signedFiber emb X i).card) (signedMu emb X + 1)

private lemma signedEEq_eq_mul_add_card {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) :
    signedEEq emb X = p * signedMu emb X + (signedBigB emb X).card := by
  have hterm : ∀ i : ZMod p, min ((signedFiber emb X i).card) (signedMu emb X + 1) =
      signedMu emb X + if i ∈ signedBigB emb X then 1 else 0 := fun i ↦ by
    have hle := signedMu_le_card emb X i
    by_cases hi : i ∈ signedBigB emb X <;> simp only [hi, ↓reduceIte] <;>
      simp only [signedBigB, Finset.mem_filter, Finset.mem_univ, true_and] at hi <;> omega
  simp [signedEEq, hterm, Finset.sum_add_distrib, ZMod.card]

private lemma one_le_signedEEq {p n : ℕ} [NeZero p] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) : 1 ≤ signedEEq emb X := by
  obtain ⟨k₀, hk₀⟩ := X.property
  let i₀ : ZMod p := (X.val k₀).get hk₀
  have hpos : 1 ≤ (signedFiber emb X i₀).card := Finset.card_pos.mpr
    ⟨emb k₀, (mem_signedFiber_iff emb X i₀ (emb k₀)).mpr ⟨k₀, (Option.some_get hk₀).symm, rfl⟩⟩
  rw [signedEEq]
  exact (show 1 ≤ min ((signedFiber emb X i₀).card) (signedMu emb X + 1) by omega).trans
    (Finset.single_le_sum (f := fun i : ZMod p ↦
      min ((signedFiber emb X i).card) (signedMu emb X + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

private lemma signedMu_signedPosetShift {p n : ℕ} [NeZero p] (emb : Fin n ↪ V) (g : ZMod p)
    (X : ZMod.SignedPoset p n) :
    signedMu emb (ZMod.signedPosetShift g X) = signedMu emb X := by
  have himg : Finset.univ.image
        (fun j : ZMod p ↦ (signedFiber emb (ZMod.signedPosetShift g X) j).card) =
      Finset.univ.image (fun i : ZMod p ↦ (signedFiber emb X i).card) := by
    ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j - g, by rwa [signedFiber_signedPosetShift] at hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨g + i, by rwa [signedFiber_signedPosetShift_add]⟩⟩
  simp only [signedMu, himg]

private lemma signedBigB_signedPosetShift {p n : ℕ} [NeZero p] (emb : Fin n ↪ V) (g : ZMod p)
    (X : ZMod.SignedPoset p n) :
    signedBigB emb (ZMod.signedPosetShift g X) =
      (signedBigB emb X).map ⟨(g + ·), add_right_injective g⟩ := by
  ext j; simp only [signedBigB, signedMu_signedPosetShift, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun hj ↦ ⟨j - g, by rwa [signedFiber_signedPosetShift] at hj, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩; rwa [signedFiber_signedPosetShift_add]

private lemma signedEEq_signedPosetShift {p n : ℕ} [NeZero p] (emb : Fin n ↪ V) (g : ZMod p)
    (X : ZMod.SignedPoset p n) :
    signedEEq emb (ZMod.signedPosetShift g X) = signedEEq emb X := by
  rw [signedEEq_eq_mul_add_card, signedEEq_eq_mul_add_card, signedMu_signedPosetShift,
    signedBigB_signedPosetShift, Finset.card_map]

private lemma signedEEq_add_defect_le {H : Hypergraph V} {p n : ℕ} [NeZero p] (hp : 1 ≤ p)
    (hV : V(H).Finite) (emb : Fin n ↪ V) (hemb : ∀ k : Fin n, emb k ∈ V(H))
    (X : ZMod.SignedPoset p n)
    (hindep : ∀ e ∈ E(H), ∀ i : ZMod p, ¬ e ⊆ (signedFiber emb X i : Set V)) :
    signedEEq emb X + H.equitableColorabilityDefect p ≤ V(H).ncard := by
  classical
  choose Y hY_sub hY_card using fun i : ZMod p ↦ Finset.exists_subset_card_eq
    (Nat.min_le_left ((signedFiber emb X i).card) (signedMu emb X + 1))
  have hY_disj : Pairwise fun i₁ i₂ : ZMod p ↦ Disjoint (Y i₁) (Y i₂) := fun i₁ i₂ hne_i ↦
    (disjoint_signedFiber emb X hne_i).mono (hY_sub i₁) (hY_sub i₂)
  let U : Set V := ((Finset.univ.biUnion Y : Finset V) : Set V)
  have hUV : U ⊆ V(H) := fun v hv ↦ by
    obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    obtain ⟨k, -, rfl⟩ := (mem_signedFiber_iff emb X i v).mp (hY_sub i hvi)
    exact hemb k
  have hU_card : U.ncard = signedEEq emb X := by
    rw [Set.ncard_coe_finset, Finset.card_biUnion (fun i₁ _ i₂ _ hne_i ↦ hY_disj hne_i)]
    exact Finset.sum_congr rfl fun i _ ↦ hY_card i
  have heq_ind : (H.induce U).EquitablyColorable p := by
    rw [equitablyColorable_iff_exists_partition (hV.subset Set.inter_subset_left) hp]
    let P : Fin p → Set V := fun j ↦ (Y (finEquivZMod p j) : Set V)
    refine ⟨P, fun j₁ j₂ hjne ↦ Finset.disjoint_coe.mpr
      (hY_disj ((finEquivZMod p).injective.ne hjne)), ?_, ?_, fun e he j hsub ↦ hindep e
        (mem_induce_edgeSet_iff.mp he).1 _ (hsub.trans (Finset.coe_subset.mpr (hY_sub _)))⟩
    · ext v; simp only [Set.mem_iUnion, P, Finset.mem_coe, induce_vertexSet, Set.mem_inter_iff]
      refine ⟨fun ⟨j, hvj⟩ ↦ ?_, fun ⟨_, hvU⟩ ↦ ?_⟩
      · have hvU : v ∈ U := Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨finEquivZMod p j, Finset.mem_univ _, hvj⟩)
        exact ⟨hUV hvU, hvU⟩
      · obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hvU)
        exact ⟨(finEquivZMod p).symm i, by simpa using hvi⟩
    · intro j₁ j₂
      have hc (j : Fin p) : (P j).ncard =
          min ((signedFiber emb X (finEquivZMod p j)).card) (signedMu emb X + 1) := by
        rw [Set.ncard_coe_finset, hY_card]
      have := signedMu_le_card emb X (finEquivZMod p j₁)
      have := signedMu_le_card emb X (finEquivZMod p j₂)
      rw [hc j₁, hc j₂, abs_le]; omega
  have heq_del : (H.deleteVertices (V(H) \ U)).EquitablyColorable p := by
    rwa [deleteVertices_sdiff_eq_induce]
  have := equitableColorabilityDefect_le_ncard_of_equitablyColorable
    (Set.sdiff_subset : V(H) \ U ⊆ V(H)) heq_del
  have := Set.ncard_sdiff' hUV hV; have := Set.ncard_le_ncard hUV hV; omega

private noncomputable def caseOneSign {p n : ℕ} [Fact p.Prime] (emb : Fin n ↪ V)
    (X : ZMod.SignedPoset p n) : ZMod p :=
  if (signedBigB emb X).card = 0 then firstSign X
  else ((signedBigB emb X).card : ZMod p)⁻¹ * ∑ i ∈ signedBigB emb X, i

private lemma caseOneSign_signedPosetShift {p n : ℕ} [Fact p.Prime] (emb : Fin n ↪ V)
    (g : ZMod p) (X : ZMod.SignedPoset p n) :
    caseOneSign emb (ZMod.signedPosetShift g X) = g + caseOneSign emb X := by
  rw [caseOneSign, caseOneSign, signedBigB_signedPosetShift, Finset.card_map]
  by_cases h0 : (signedBigB emb X).card = 0
  · simp [h0, firstSign_signedPosetShift]
  · simp only [h0, ↓reduceIte, Finset.sum_map, Function.Embedding.coeFn_mk]
    have hr_ne : ((signedBigB emb X).card : ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff _ _).not.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (card_signedBigB_lt emb X))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hr_ne]

private lemma caseOneSign_eq_of_signedLe_of_signedEEq_eq {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ V) {X Y : ZMod.SignedPoset p n} (hXY : ZMod.SignedLe X.val Y.val)
    (heq : signedEEq emb X = signedEEq emb Y) :
    caseOneSign emb X = caseOneSign emb Y := by
  have hp : p.Prime := Fact.out
  have hlin : p * signedMu emb X + (signedBigB emb X).card =
      p * signedMu emb Y + (signedBigB emb Y).card := by
    rw [← signedEEq_eq_mul_add_card, ← signedEEq_eq_mul_add_card, heq]
  have hmu_eq : signedMu emb X = signedMu emb Y := by
    have hd := congrArg (· / p) hlin
    rwa [Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt (card_signedBigB_lt emb X),
      Nat.div_eq_of_lt (card_signedBigB_lt emb Y), add_zero, add_zero] at hd
  rw [hmu_eq] at hlin
  have hcardB_eq : (signedBigB emb X).card = (signedBigB emb Y).card := Nat.add_left_cancel hlin
  by_cases h0 : (signedBigB emb X).card = 0
  · have h0Y : (signedBigB emb Y).card = 0 := hcardB_eq.symm.trans h0
    have hfib_eq : ∀ (Z : ZMod.SignedPoset p n), (signedBigB emb Z).card = 0 →
        ∀ i : ZMod p, (signedFiber emb Z i).card = signedMu emb Z := fun Z hZ i ↦ by
      have hle := signedMu_le_card emb Z i
      have hnot : i ∉ signedBigB emb Z := by rw [Finset.card_eq_zero.mp hZ]; simp
      simp only [signedBigB, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
    exact congrArg (caseOneSign emb) (eq_of_signedLe_of_card_signedFiber_eq emb hXY
      (fun i ↦ (hfib_eq X h0 i).trans (hmu_eq.trans (hfib_eq Y h0Y i).symm)))
  · have h0Y : (signedBigB emb Y).card ≠ 0 := hcardB_eq ▸ h0
    have hsubB : signedBigB emb X ⊆ signedBigB emb Y := fun i hi ↦ by
      simp only [signedBigB, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hmu_eq ▸ hi).trans (Finset.card_le_card (signedFiber_subset_of_signedLe emb hXY i))
    have hB_eq : signedBigB emb X = signedBigB emb Y :=
      Finset.eq_of_subset_of_card_le hsubB hcardB_eq.ge
    rw [caseOneSign, caseOneSign, ite_eq_right h0, ite_eq_right h0Y, hB_eq]

/-- **Abyazi Sani–Alishahi equitable colorability defect theorem for prime `p` (2018).** For every
hypergraph `H` with finite vertex set `V(H)`, nonempty hyperedges, and prime `p`,
`H.equitableColorabilityDefect p ≤ (p - 1) * (H.kneserHypergraph p).chromaticNum`. -/
theorem equitableColorabilityDefect_le_mul_chromaticNum_of_prime {H : Hypergraph V} {p : ℕ}
    (hp : p.Prime) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.equitableColorabilityDefect p ≤ (p - 1) * (H.kneserHypergraph p).chromaticNum := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hEH : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let d := H.equitableColorabilityDefect p; let t := (H.kneserHypergraph p).chromaticNum
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · change d ≤ (p - 1) * t; omega
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · have htriv : H = trivialOn V(H) :=
      Hypergraph.ext rfl ((chromaticNum_kneserHypergraph_eq_zero_iff hp.two_le hEH).mp ht0)
    have heqH : H.EquitablyColorable p := htriv ▸ trivialOn_equitablyColorable hV hp.pos
    simp [heqH.equitableColorabilityDefect_eq_zero]
  by_contra hlt_d; push Not at hlt_d; change (p - 1) * t < d at hlt_d
  let n := V(H).ncard
  have hd_le_n : d ≤ n := by
    have h1 := equitableColorabilityDefect_le_order hne p; rwa [order_def] at h1
  let eqvV : Fin n ≃ ↥hV.toFinset :=
    (finCongr (Set.ncard_eq_toFinset_card V(H) hV)).trans hV.toFinset.equivFin.symm
  let emb : Fin n ↪ V := eqvV.toEmbedding.trans (Function.Embedding.subtype _)
  have hemb_mem (k : Fin n) : emb k ∈ V(H) := hV.mem_toFinset.mp (eqvV k).property
  let mE := hEH.toFinset.card; let ψ : Fin mE ≃ ↥hEH.toFinset := hEH.toFinset.equivFin.symm
  have hψ_mem (idx : Fin mE) : ((ψ idx).val : Set V) ∈ E(H) := hEH.mem_toFinset.mp (ψ idx).property
  let badIdx (X : ZMod.SignedPoset p n) : Finset (Fin mE) :=
    Finset.univ.filter fun idx ↦ ∃ i : ZMod p, ((ψ idx).val : Set V) ⊆ (signedFiber emb X i : Set V)
  have hbadIdx_shift (g : ZMod p) (X : ZMod.SignedPoset p n) :
      badIdx (ZMod.signedPosetShift g X) = badIdx X := by
    ext idx; simp only [badIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j - g, by rwa [signedFiber_signedPosetShift] at hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨g + i, by rwa [signedFiber_signedPosetShift_add]⟩⟩
  have hindep_of_not_bad (X : ZMod.SignedPoset p n) (hnb : ¬ (badIdx X).Nonempty)
      (e : Set V) (he : e ∈ E(H)) (i : ZMod p) :
      ¬ e ⊆ (signedFiber emb X i : Set V) := fun hsub ↦ by
    let idx : Fin mE := ψ.symm ⟨e, hEH.mem_toFinset.mpr he⟩
    have hψ_eq : ((ψ idx).val : Set V) = e := congrArg Subtype.val (ψ.apply_symm_apply _)
    exact hnb ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, i, hψ_eq ▸ hsub⟩⟩
  obtain ⟨colK, hcolK⟩ := colorable_kneserHypergraph_chromaticNum hp.two_le hEH
  let M := (n - d) + t
  let α : Fin M → ℕ := fun j ↦
    match finSumFinEquiv.symm j with | Sum.inl _ => 1 | Sum.inr _ => p - 1
  have hα_lt (j : Fin M) : α j ≤ p - 1 := by
    dsimp only [α]; split <;> [exact Nat.le_sub_one_of_lt hp.one_lt; exact le_rfl]
  have hsum : ∑ j : Fin M, α j < n := by
    have h1 : ∑ j : Fin M, α j = (n - d) + (p - 1) * t := by
      rw [← Equiv.sum_comp finSumFinEquiv α, Fintype.sum_sum_type]; simp [α, mul_comm t (p - 1)]
    omega
  let lam (X : ZMod.SignedPoset p n) : ZMod p × Fin M :=
    if hb : (badIdx X).Nonempty then
      let idxStar := (badIdx X).min' hb
      (edgeSign emb (ψ idxStar).val X,
        finSumFinEquiv (Sum.inr (colK ⟨(ψ idxStar).val, hψ_mem idxStar⟩)))
    else
      have := one_le_signedEEq emb X
      have := signedEEq_add_defect_le hp.pos hV emb hemb_mem X (hindep_of_not_bad X hb)
      (caseOneSign emb X, finSumFinEquiv (Sum.inl ⟨signedEEq emb X - 1, by omega⟩))
  have hlam_equiv (g : ZMod p) (X : ZMod.SignedPoset p n) :
      lam (ZMod.signedPosetShift g X) = (g + (lam X).1, (lam X).2) := by
    have hb_iff : (badIdx (ZMod.signedPosetShift g X)).Nonempty ↔ (badIdx X).Nonempty := by
      rw [hbadIdx_shift]
    by_cases hb : (badIdx X).Nonempty
    · have hb' : (badIdx (ZMod.signedPosetShift g X)).Nonempty := hb_iff.mpr hb
      have hmin_eq : (badIdx (ZMod.signedPosetShift g X)).min' hb' = (badIdx X).min' hb := by
        congr 1; exact hbadIdx_shift g X
      simp only [lam, hb, hb', ↓reduceDIte, hmin_eq]
      exact Prod.ext (edgeSign_signedPosetShift emb g (hne _ (hψ_mem _))
        (Finset.mem_filter.mp (Finset.min'_mem (badIdx X) hb)).2) rfl
    · have hb' : ¬ (badIdx (ZMod.signedPosetShift g X)).Nonempty := fun h ↦ hb (hb_iff.mp h)
      simp only [lam, hb, hb', ↓reduceDIte]
      exact Prod.ext (caseOneSign_signedPosetShift emb g X)
        (congrArg (finSumFinEquiv ∘ Sum.inl) (Fin.ext (by simp [signedEEq_signedPosetShift])))
  obtain ⟨j₀, x, hchain, hj₀, hinj⟩ :=
    ZMod.exists_chain_of_equivariant_labeling α hα_lt hsum lam hlam_equiv
  rcases hsym : finSumFinEquiv.symm j₀ with m | γ
  · have hα1 : α j₀ = 1 := by simp [α, hsym]
    have hj₀_eq : j₀ = finSumFinEquiv (Sum.inl m) :=
      (finSumFinEquiv.apply_symm_apply j₀).symm.trans (congrArg finSumFinEquiv hsym)
    let a₀ : Fin (α j₀ + 1) := ⟨0, by omega⟩; let a₁ : Fin (α j₀ + 1) := ⟨1, by omega⟩
    have ha_ne : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
    have hnb (a : Fin (α j₀ + 1)) : ¬ (badIdx (x a)).Nonempty := fun hb ↦ by
      have h2 := hj₀ a; simp only [lam, hb, ↓reduceDIte, hj₀_eq] at h2
      cases finSumFinEquiv.injective h2
    have heEq_val (a : Fin (α j₀ + 1)) : signedEEq emb (x a) = m.val + 1 := by
      have h2 := hj₀ a; simp only [lam, hnb a, ↓reduceDIte, hj₀_eq] at h2
      have hm_eq : (⟨signedEEq emb (x a) - 1, _⟩ : Fin (n - d)) = m :=
        Sum.inl.inj (finSumFinEquiv.injective h2)
      have := one_le_signedEEq emb (x a); have hval := congrArg Fin.val hm_eq
      dsimp only at hval; omega
    have hs0 : (lam (x a₀)).1 = caseOneSign emb (x a₀) := by simp [lam, hnb a₀]
    have hs1 : (lam (x a₁)).1 = caseOneSign emb (x a₁) := by simp [lam, hnb a₁]
    exact ha_ne (hinj (hs0.trans ((caseOneSign_eq_of_signedLe_of_signedEEq_eq emb
      (hchain a₀ a₁ (by simp [a₀, a₁])) ((heEq_val a₀).trans (heEq_val a₁).symm)).trans hs1.symm)))
  · have hαp : α j₀ + 1 = p := by
      have : α j₀ = p - 1 := by simp [α, hsym]
      have := hp.two_le; omega
    have hj₀_eq : j₀ = finSumFinEquiv (Sum.inr γ) :=
      (finSumFinEquiv.apply_symm_apply j₀).symm.trans (congrArg finSumFinEquiv hsym)
    have hb_all (a : Fin (α j₀ + 1)) : (badIdx (x a)).Nonempty := by
      by_contra hnb; have h2 := hj₀ a; simp only [lam, hnb, ↓reduceDIte, hj₀_eq] at h2
      cases finSumFinEquiv.injective h2
    let idxA (a : Fin (α j₀ + 1)) : Fin mE := (badIdx (x a)).min' (hb_all a)
    let eA (a : Fin (α j₀ + 1)) : Set V := (ψ (idxA a)).val
    have heA_mem (a : Fin (α j₀ + 1)) : eA a ∈ E(H) := hψ_mem (idxA a)
    have hcol_eq (a : Fin (α j₀ + 1)) : colK ⟨eA a, heA_mem a⟩ = γ := by
      have h2 := hj₀ a; simp only [lam, hb_all a, ↓reduceDIte, hj₀_eq] at h2
      exact Sum.inr.inj (finSumFinEquiv.injective h2)
    let top : Fin (α j₀ + 1) := ⟨α j₀, Nat.lt_succ_self _⟩
    have heA_sub_top (a : Fin (α j₀ + 1)) :
        eA a ⊆ (signedFiber emb (x top) (lam (x a)).1 : Set V) := by
      have h1 : (lam (x a)).1 = edgeSign emb (eA a) (x a) := by simp [lam, hb_all a, eA, idxA]
      have hsub_a : eA a ⊆ (signedFiber emb (x a) (lam (x a)).1 : Set V) :=
        h1 ▸ subset_signedFiber_edgeSign emb
          (Finset.mem_filter.mp (Finset.min'_mem (badIdx (x a)) (hb_all a))).2
      exact hsub_a.trans (Finset.coe_subset.mpr (signedFiber_subset_of_signedLe emb
        (hchain a top (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ a.isLt))) _))
    have hdisj_eA {a₁ a₂ : Fin (α j₀ + 1)} (hne_a : a₁ ≠ a₂) : Disjoint (eA a₁) (eA a₂) :=
      (Finset.disjoint_coe.mpr
        (disjoint_signedFiber emb (x top) (hinj.ne hne_a))).mono (heA_sub_top _) (heA_sub_top _)
    have hinj_eA : Function.Injective eA := fun a₁ a₂ heq_e ↦ by
      by_contra hne_a; have hd := hdisj_eA hne_a; rw [← heq_e] at hd
      exact (hne (eA a₁) (heA_mem a₁)).ne_empty (disjoint_self.mp hd)
    let F : Set (Set V) := Set.range eA
    have hF_card : F.ncard = p := by
      rw [Set.ncard_range_of_injective hinj_eA, Nat.card_eq_fintype_card, Fintype.card_fin, hαp]
    have hF_mem : F ∈ E(H.kneserHypergraph p) :=
      mem_kneserHypergraph_edgeSet_iff.mpr ⟨by rintro _ ⟨a, rfl⟩; exact heA_mem a,
        Set.finite_range eA, hF_card,
        by rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩ hne_s; exact hdisj_eA (fun h ↦ hne_s (congrArg eA h))⟩
    obtain ⟨u, ⟨a₁, hu⟩, v, ⟨a₂, hv⟩, hne_col⟩ := hcolK F hF_mem
    have hu_eq : u = ⟨eA a₁, heA_mem a₁⟩ := Subtype.ext hu.symm
    have hv_eq : v = ⟨eA a₂, heA_mem a₂⟩ := Subtype.ext hv.symm
    exact hne_col ((hu_eq ▸ hcol_eq a₁).trans (hv_eq ▸ hcol_eq a₂).symm)

end PrimeEquitableDefect

/-! ### 2. Abyazi Sani–Alishahi Theorem for All `r ≥ 2` and Kříž's Lower Bound -/

section EquitableAndClassicalDefectBounds

private lemma ceil_div_sub_one_le_iff {d r k : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ k ↔ d ≤ (r - 1) * k := by
  have hrpos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  rw [Nat.ceil_le, div_le_iff₀ hrpos]
  have hcast : (((r - 1) * k : ℕ) : ℚ) = (k : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rw [← hcast, Nat.cast_le]

/-- **Abyazi Sani–Alishahi equitable colorability defect theorem (2018), multiplicative form.**
For every hypergraph `H` with finite vertex set `V(H)`, nonempty hyperedges, and `2 ≤ r`,
`H.equitableColorabilityDefect r ≤ (r - 1) * (H.kneserHypergraph r).chromaticNum`. -/
theorem equitableColorabilityDefect_le_mul_chromaticNum {V : Type*} {H : Hypergraph V}
    {r : ℕ} (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.equitableColorabilityDefect r ≤ (r - 1) * (H.kneserHypergraph r).chromaticNum := by
  induction r using Nat.strong_induction_on generalizing H with
  | ind r ih =>
    by_cases hrp : r.Prime
    · exact equitableColorabilityDefect_le_mul_chromaticNum_of_prime hrp hV hne
    · let p := r.minFac
      let q := r / p
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ r := Nat.minFac_dvd r
      have hmul : p * q = r := Nat.mul_div_cancel' hdvd
      have hp_lt : p < r := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd)
        (fun h ↦ hrp (h ▸ hp_prime))
      have hq_lt : q < r := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      have hq_ne1 : q ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hmul; exact hp_lt.ne hmul
      have hq2 : 2 ≤ q := by omega
      have hcomp := equitableColorabilityDefect_mul_le hp_prime.two_le hq2 hV hne
        (fun K _ hVK hneK ↦ ih p hp_lt hp_prime.two_le hVK hneK)
        (fun K _ hVK hneK ↦ ih q hq_lt hq2 hVK hneK)
      rwa [hmul] at hcomp

/-- **Abyazi Sani–Alishahi equitable colorability defect theorem (2018), `ℕ` ceiling form.** For
every hypergraph `H` with finite `V(H)`, nonempty hyperedges, and `2 ≤ r`,
`⌈ecd^r(H) / (r - 1)⌉₊ ≤ (H.kneserHypergraph r).chromaticNum`. -/
theorem ceil_equitableColorabilityDefect_div_le_chromaticNum {V : Type*} {H : Hypergraph V}
    {r : ℕ} (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    ⌈(H.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      (H.kneserHypergraph r).chromaticNum :=
  (ceil_div_sub_one_le_iff hr).mpr (equitableColorabilityDefect_le_mul_chromaticNum hr hV hne)

/-- **Abyazi Sani–Alishahi equitable colorability defect theorem (2018), `ℕ∞` chromatic form.** For
every hypergraph `H` with finite `V(H)`, nonempty hyperedges, and `2 ≤ r`,
`(⌈ecd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ (H.kneserHypergraph r).chromaticNumber`. -/
theorem ceil_equitableColorabilityDefect_div_le_chromaticNumber {V : Type*} {H : Hypergraph V}
    {r : ℕ} (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (⌈(H.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber := by
  rw [← cast_chromaticNum_kneserHypergraph hr (H.finite_edgeSet_of_finite_vertexSet hV),
    Nat.cast_le]
  exact ceil_equitableColorabilityDefect_div_le_chromaticNum hr hV hne

/-- **Abyazi Sani–Alishahi equitable colorability defect theorem on `[Finite V]`.** For every
hypergraph `H` on a finite type `V` with nonempty hyperedges and `2 ≤ r`,
`(⌈ecd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ (H.kneserHypergraph r).chromaticNumber`. -/
theorem ceil_equitableColorabilityDefect_div_le_chromaticNumber_of_finite
    {V : Type*} [Finite V] {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (hne : H.HasNonemptyEdges) :
    (⌈(H.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber :=
  ceil_equitableColorabilityDefect_div_le_chromaticNumber hr (Set.toFinite _) hne

/-- **Kříž's colorability-defect lower bound (1992), multiplicative form.** For every hypergraph `H`
with finite `V(H)`, nonempty hyperedges, and `2 ≤ r`,
`H.colorabilityDefect r ≤ (r - 1) * (H.kneserHypergraph r).chromaticNum`. -/
theorem colorabilityDefect_le_mul_chromaticNum {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.colorabilityDefect r ≤ (r - 1) * (H.kneserHypergraph r).chromaticNum :=
  (colorabilityDefect_le_equitableColorabilityDefect hne r).trans
    (equitableColorabilityDefect_le_mul_chromaticNum hr hV hne)

/-- **Kříž's colorability-defect lower bound (1992), `ℕ` ceiling form.** For every hypergraph `H`
with finite `V(H)`, nonempty hyperedges, and `2 ≤ r`,
`⌈cd^r(H) / (r - 1)⌉₊ ≤ (H.kneserHypergraph r).chromaticNum`. -/
theorem ceil_colorabilityDefect_div_le_chromaticNum {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ (H.kneserHypergraph r).chromaticNum :=
  (ceil_div_sub_one_le_iff hr).mpr (colorabilityDefect_le_mul_chromaticNum hr hV hne)

/-- **Kříž's colorability-defect lower bound (1992), `ℕ∞` chromatic form.** For every hypergraph `H`
with finite `V(H)`, nonempty hyperedges, and `2 ≤ r`,
`(⌈cd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ (H.kneserHypergraph r).chromaticNumber`. -/
theorem ceil_colorabilityDefect_div_le_chromaticNumber {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber := by
  rw [← cast_chromaticNum_kneserHypergraph hr (H.finite_edgeSet_of_finite_vertexSet hV),
    Nat.cast_le]
  exact ceil_colorabilityDefect_div_le_chromaticNum hr hV hne

/-- **Kříž's colorability-defect lower bound on `[Finite V]`.** For every hypergraph `H` on a finite
type `V` with nonempty hyperedges and `2 ≤ r`,
`(⌈cd^r(H) / (r - 1)⌉₊ : ℕ∞) ≤ (H.kneserHypergraph r).chromaticNumber`. -/
theorem ceil_colorabilityDefect_div_le_chromaticNumber_of_finite
    {V : Type*} [Finite V] {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (hne : H.HasNonemptyEdges) :
    (⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber :=
  ceil_colorabilityDefect_div_le_chromaticNumber hr (Set.toFinite _) hne

end EquitableAndClassicalDefectBounds

/-! ### 3. Alon–Frankl–Lovász Formula for Complete Uniform Hypergraphs -/

section AlonFranklLovasz

/-- **Alon–Frankl–Lovász theorem for complete uniform hypergraphs (1986), `ℕ∞` chromatic form.**
For every finite type `V` and integers `2 ≤ r`, `1 ≤ k`, and `r * (k - 1) + 1 ≤ Fintype.card V`,
`((completeUniform V k).kneserHypergraph r).chromaticNumber =
  (⌈(Fintype.card V - r * (k - 1)) / (r - 1)⌉₊ : ℕ∞)`. -/
theorem chromaticNumber_kneserHypergraph_completeUniform {V : Type*} [Fintype V] {r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ Fintype.card V) :
    ((completeUniform V k).kneserHypergraph r).chromaticNumber =
      (⌈((Fintype.card V - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  classical
  let n := Fintype.card V
  let t := ⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊
  apply le_antisymm
  · suffices hcol : ((completeUniform V k).kneserHypergraph r).Colorable t from
      hcol.chromaticNumber_le
    have ht_pos : 1 ≤ t := by
      by_contra hlt; have ht0 : t = 0 := by omega
      have h0 : n - r * (k - 1) ≤ (r - 1) * 0 := (ceil_div_sub_one_le_iff hr).mp ht0.le
      change r * (k - 1) + 1 ≤ n at hn; omega
    have hceil_add : n ≤ (r - 1) * t + r * (k - 1) :=
      Nat.le_add_of_sub_le ((ceil_div_sub_one_le_iff hr).mp le_rfl)
    have hn_bound : n ≤ (t - 1) * (r - 1) + (r * k - 1) := by
      obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le' hr
      obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨t₀, ht₀⟩ : ∃ t₀, t = t₀ + 1 := ⟨t - 1, by omega⟩
      have h4 : (r₀ + 2) * (k₀ + 1) - 1 = (r₀ + 1) + (r₀ + 2) * k₀ := by
        have : (r₀ + 2) * (k₀ + 1) = (r₀ + 1) + (r₀ + 2) * k₀ + 1 := by ring
        omega
      rw [ht₀, show r₀ + 2 - 1 = r₀ + 1 by omega, show k₀ + 1 - 1 = k₀ by omega] at hceil_add
      rw [ht₀, show t₀ + 1 - 1 = t₀ by omega, show r₀ + 2 - 1 = r₀ + 1 by omega, h4]
      nlinarith
    let eqv : V ≃ Fin n := Fintype.equivFin V
    let blk (x : Fin n) : Fin t := ⟨min (x.val / (r - 1)) (t - 1), by omega⟩
    let col (e : V((completeUniform V k).kneserHypergraph r)) : Fin t :=
      let he_fin : e.val.Finite := (mem_completeUniform_edgeSet_iff.mp e.property).1
      let he_ne : he_fin.toFinset.Nonempty := he_fin.toFinset_nonempty.mpr
        ((Set.ncard_pos he_fin).mp
            (by rw [(mem_completeUniform_edgeSet_iff.mp e.property).2]; omega))
      (he_fin.toFinset.image (fun v ↦ blk (eqv v))).min' (he_ne.image _)
    rw [colorable_iff]
    refine ⟨col, fun F hF ↦ ?_⟩
    obtain ⟨hFE, hFfin, hFcard, hFdisj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hF
    by_contra hmono; push Not at hmono
    obtain ⟨e₀, he₀F⟩ := (Set.ncard_pos hFfin).mp (by omega)
    let j : Fin t := col ⟨e₀, hFE he₀F⟩
    have hcol_eq : ∀ b : ↥F, col ⟨b.val, hFE b.property⟩ = j := fun b ↦
      hmono ⟨b.val, hFE b.property⟩ b.property ⟨e₀, hFE he₀F⟩ he₀F
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt j.isLt) with hj_lt | hj_eq
    · have hex_v : ∀ b : ↥F, ∃ v ∈ b.val, (eqv v).val / (r - 1) = j.val := fun b ↦ by
        let hb_fin : b.val.Finite := (mem_completeUniform_edgeSet_iff.mp (hFE b.property)).1
        have hb_ne : hb_fin.toFinset.Nonempty := hb_fin.toFinset_nonempty.mpr
          ((Set.ncard_pos hb_fin).mp
            (by rw [(mem_completeUniform_edgeSet_iff.mp (hFE b.property)).2]; omega))
        have hmem_min : j ∈ hb_fin.toFinset.image (fun v ↦ blk (eqv v)) := by
          rw [← hcol_eq b]; exact Finset.min'_mem _ (hb_ne.image _)
        obtain ⟨v, hv_mem, hv_blk⟩ := Finset.mem_image.mp hmem_min
        have hmin_val : min ((eqv v).val / (r - 1)) (t - 1) = j.val := congrArg Fin.val hv_blk
        exact ⟨v, hb_fin.mem_toFinset.mp hv_mem, by omega⟩
      choose vB hvB_mem hvB_div using hex_v
      let ξ : ↥F → Fin (r - 1) := fun b ↦ ⟨(eqv (vB b)).val % (r - 1), Nat.mod_lt _ (by omega)⟩
      have hξ_inj : Function.Injective ξ := fun b₁ b₂ hEq ↦ by
        have hmod : (eqv (vB b₁)).val % (r - 1) = (eqv (vB b₂)).val % (r - 1) :=
          congrArg Fin.val hEq
        have hval_eq : (eqv (vB b₁)).val = (eqv (vB b₂)).val := by
          have hd1 := Nat.div_add_mod (eqv (vB b₁)).val (r - 1)
          have hd2 := Nat.div_add_mod (eqv (vB b₂)).val (r - 1)
          rw [hvB_div b₁, hmod, ← hvB_div b₂] at hd1
          exact hd1.symm.trans hd2
        have hv_eq : vB b₁ = vB b₂ := eqv.injective (Fin.ext hval_eq)
        by_contra hbne
        exact Set.disjoint_left.mp (hFdisj b₁.property b₂.property (fun h ↦ hbne (Subtype.ext h)))
          (hvB_mem b₁) (hv_eq ▸ hvB_mem b₂)
      let _ : Fintype ↥F := hFfin.fintype
      have hle := Fintype.card_le_of_injective ξ hξ_inj
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFcard, Fintype.card_fin] at hle
      omega
    · have hall_tail : ∀ e ∈ F, ∀ v ∈ e, (t - 1) * (r - 1) ≤ (eqv v).val := fun e heF v hve ↦ by
        let he_fin : e.Finite := (mem_completeUniform_edgeSet_iff.mp (hFE heF)).1
        have hj_le : j ≤ blk (eqv v) := by
          rw [← hcol_eq ⟨e, heF⟩]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (he_fin.mem_toFinset.mpr hve))
        have hval_le : j.val ≤ min ((eqv v).val / (r - 1)) (t - 1) := Fin.le_iff_val_le_val.mp hj_le
        exact (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
      let Afin : Finset (Fin n) :=
        hFfin.toFinset.biUnion fun e ↦ ((Set.toFinite e).toFinset).image eqv
      have hdisj_fin : (hFfin.toFinset : Set (Set V)).Pairwise
          (Disjoint on fun e ↦ ((Set.toFinite e).toFinset).image eqv) := by
        intro e₁ he₁ e₂ he₂ hne_e; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨v₂, hv₂, hvEq⟩ := Finset.mem_image.mp hx₂; cases eqv.injective hvEq
        exact Set.disjoint_left.mp (hFdisj (hFfin.mem_toFinset.mp he₁)
          (hFfin.mem_toFinset.mp he₂) hne_e)
          ((Set.toFinite e₁).mem_toFinset.mp hv₁) ((Set.toFinite e₂).mem_toFinset.mp hv₂)
      have hcard_each (e : Set V) (he : e ∈ hFfin.toFinset) :
          (((Set.toFinite e).toFinset).image eqv).card = k := by
        rw [Finset.card_image_of_injective _ eqv.injective,
          ← Set.ncard_eq_toFinset_card e (Set.toFinite e)]
        exact (mem_completeUniform_edgeSet_iff.mp (hFE (hFfin.mem_toFinset.mp he))).2
      have hcard_Afin : Afin.card = r * k := by
        rw [Finset.card_biUnion hdisj_fin, Finset.sum_congr rfl hcard_each, Finset.sum_const,
          ← Set.ncard_eq_toFinset_card F hFfin, hFcard, smul_eq_mul]
      have hAfin_tail (x : Fin n) (hx : x ∈ Afin) : (t - 1) * (r - 1) ≤ x.val := by
        obtain ⟨e, heF_fin, hx_img⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hx_img
        exact hall_tail e (hFfin.mem_toFinset.mp heF_fin) v
          ((Set.toFinite e).mem_toFinset.mp hv_mem)
      let η : ↥Afin → Fin (r * k - 1) := fun x ↦
        ⟨x.val.val - (t - 1) * (r - 1),
          by have := hAfin_tail x.val x.property; have := x.val.isLt; omega⟩
      have hη_inj : Function.Injective η := fun x₁ x₂ hEq ↦ by
        have hsub : x₁.val.val - (t - 1) * (r - 1) = x₂.val.val - (t - 1) * (r - 1) :=
          congrArg Fin.val hEq
        have := hAfin_tail x₁.val x₁.property; have := hAfin_tail x₂.val x₂.property
        exact Subtype.ext (Fin.ext (by omega))
      have hle := Fintype.card_le_of_injective η hη_inj
      rw [Fintype.card_coe, hcard_Afin, Fintype.card_fin] at hle
      have := Nat.mul_pos (by omega : 0 < r) hk; omega
  · have hlo := ceil_colorabilityDefect_div_le_chromaticNumber (H := completeUniform V k)
      hr (Set.toFinite _) (hasNonemptyEdges_completeUniform V hk)
    rwa [colorabilityDefect_completeUniform hk (by omega)] at hlo

/-- **Alon–Frankl–Lovász theorem for complete uniform hypergraphs (1986), `ℕ` chromatic form.**
For every finite type `V` and integers `2 ≤ r`, `1 ≤ k`, and `r * (k - 1) + 1 ≤ Fintype.card V`,
`((completeUniform V k).kneserHypergraph r).chromaticNum =
  ⌈(Fintype.card V - r * (k - 1)) / (r - 1)⌉₊`. -/
theorem chromaticNum_kneserHypergraph_completeUniform {V : Type*} [Fintype V] {r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ Fintype.card V) :
    ((completeUniform V k).kneserHypergraph r).chromaticNum =
      ⌈((Fintype.card V - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  rw [← Nat.cast_inj (R := ℕ∞), cast_chromaticNum_kneserHypergraph hr (Set.toFinite _),
    chromaticNumber_kneserHypergraph_completeUniform hr hk hn]

end AlonFranklLovasz

end Hypergraph

/-! ### 4. Strict Separation Between `cd^3` and `ecd^3` on Seven Vertices -/

namespace SimpleGraph

section StrictSeparation

/-- The `7`-vertex simple graph on `Fin 7` in which vertices `0` and `1` are universal and
`{2, 3, 4, 5, 6}` is an independent set. -/
def twoUniversalSevenGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.twoUniversalSevenGraph`. -/
theorem twoUniversalSevenGraph_def :
    twoUniversalSevenGraph.Adj = fun u v : Fin 7 ↦ u ≠ v ∧ (u.val < 2 ∨ v.val < 2) := rfl

@[simp, grind =]
theorem twoUniversalSevenGraph_adj {u v : Fin 7} :
    twoUniversalSevenGraph.Adj u v ↔ u ≠ v ∧ (u.val < 2 ∨ v.val < 2) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.twoUniversalSevenGraph`. -/
instance instDecidableRelTwoUniversalSevenGraphAdj : DecidableRel twoUniversalSevenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)))

/-- `twoUniversalSevenGraph.toHypergraph` is `3`-colorable via `{0}, {1}, {2, 3, 4, 5, 6}` and
therefore has classical `3`-colorability defect `0`. -/
theorem colorabilityDefect_twoUniversalSevenGraph_three :
    (twoUniversalSevenGraph.toHypergraph).colorabilityDefect 3 = 0 := by
  apply Hypergraph.Colorable.colorabilityDefect_eq_zero
  rw [colorable_toHypergraph_iff]
  let c : Fin 7 → Fin 3 := fun u ↦ if u.val = 0 then 0 else if u.val = 1 then 1 else 2
  have hvalid : ∀ u v : Fin 7, twoUniversalSevenGraph.Adj u v → c u ≠ c v := by decide
  exact ⟨Coloring.mk c fun hadj ↦ hvalid _ _ hadj⟩

/-- `twoUniversalSevenGraph.toHypergraph` has equitable `3`-colorability defect `2`. -/
theorem equitableColorabilityDefect_twoUniversalSevenGraph_three :
    (twoUniversalSevenGraph.toHypergraph).equitableColorabilityDefect 3 = 2 := by
  let H := twoUniversalSevenGraph.toHypergraph
  apply le_antisymm
  · let S : Set (Fin 7) := ({0, 1} : Set (Fin 7))
    have hScard : S.ncard = 2 := Set.ncard_pair (by decide)
    have hmemS : ∀ z : Fin 7, z.val < 2 → z ∈ S := fun z hz ↦ by
      rcases (show z.val = 0 ∨ z.val = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    have htriv : H.deleteVertices S = Hypergraph.trivialOn (Set.univ \ S) := by
      ext x
      · simp [H]
      · simp only [H, Hypergraph.mem_deleteVertices_edgeSet_iff, mem_toHypergraph_edgeSet_iff,
          Hypergraph.trivialOn_edgeSet, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨u, v, hadj, rfl⟩ hdisj
        rcases (twoUniversalSevenGraph_adj.mp hadj).2 with hu2 | hv2
        · exact Set.disjoint_left.mp hdisj (Set.mem_insert u {v}) (hmemS u hu2)
        · exact Set.disjoint_left.mp hdisj
            (Set.mem_insert_of_mem u (Set.mem_singleton v)) (hmemS v hv2)
    have heq : (H.deleteVertices S).EquitablyColorable 3 := by
      rw [htriv]; exact Hypergraph.trivialOn_equitablyColorable (Set.toFinite _) (by decide)
    exact hScard ▸ Hypergraph.equitableColorabilityDefect_le_ncard_of_equitablyColorable
      (by simp) heq
  · obtain ⟨S, _, hScard, heq⟩ := Hypergraph.exists_subset_ncard_eq_equitableColorabilityDefect
      (hasNonemptyEdges_toHypergraph twoUniversalSevenGraph) 3
    change 2 ≤ H.equitableColorabilityDefect 3; rw [← hScard]; by_contra hlt
    let H' := H.deleteVertices S
    have hVH'_compl : V(H') = Sᶜ := by ext x; simp [H', H]
    have hsum : S.ncard + V(H').ncard = 7 := by
      rw [hVH'_compl, Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hnot_sub : ¬ ({0, 1} : Set (Fin 7)) ⊆ S := fun hsub ↦ by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [Set.ncard_pair (by decide)] at hle; omega
    obtain ⟨u₀, hu₀_pair, hu₀S⟩ := Set.not_subset.mp hnot_sub
    have hu₀_lt : u₀.val < 2 := by
      rcases hu₀_pair with rfl | h1
      · decide
      · rw [Set.mem_singleton_iff] at h1; subst h1; decide
    have hu₀V : u₀ ∈ V(H') := by rw [hVH'_compl]; exact hu₀S
    obtain ⟨c, hprop, hbal⟩ := Hypergraph.equitablyColorable_iff.mp heq
    let i₀ : Fin 3 := c ⟨u₀, hu₀V⟩
    have hfib_ge : 2 ≤ {v : V(H') | c v = i₀}.ncard := by
      have := Hypergraph.ncard_div_le_ncard_fiber_of_equitable (Set.toFinite V(H')) hbal i₀; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ :=
      (Set.one_lt_ncard (Set.toFinite {v : V(H') | c v = i₀})).mp (by omega)
    obtain ⟨w, hw_col, hw_ne_u⟩ : ∃ w : V(H'), c w = i₀ ∧ w.val ≠ u₀ :=
      if h1 : w₁.val = u₀ then ⟨w₂, hw₂, fun h2 ↦ hwne (Subtype.ext (h1.trans h2.symm))⟩
      else ⟨w₁, hw₁, h1⟩
    have hadj : twoUniversalSevenGraph.Adj u₀ w.val :=
      twoUniversalSevenGraph_adj.mpr ⟨hw_ne_u.symm, Or.inl hu₀_lt⟩
    have hw_notS : w.val ∉ S := (Set.ext_iff.mp hVH'_compl w.val).mp w.property
    have he_mem : ({u₀, w.val} : Set (Fin 7)) ∈ E(H') := by
      rw [Hypergraph.mem_deleteVertices_edgeSet_iff, mem_toHypergraph_edgeSet_iff]
      refine ⟨⟨u₀, w.val, hadj, rfl⟩, Set.disjoint_left.mpr fun z hz hzS ↦ ?_⟩
      rcases hz with rfl | hzw
      · exact hu₀S hzS
      · rw [Set.mem_singleton_iff] at hzw; exact hw_notS (hzw ▸ hzS)
    obtain ⟨x, hxe, y, hye, hxy_col⟩ := hprop _ he_mem
    have hc_mem (z : V(H')) (hz : z.val ∈ ({u₀, w.val} : Set (Fin 7))) : c z = i₀ := by
      rcases hz with hzu | hzw
      · exact (congrArg c (Subtype.ext hzu) : c z = c ⟨u₀, hu₀V⟩)
      · rw [Set.mem_singleton_iff] at hzw; exact (congrArg c (Subtype.ext hzw)).trans hw_col
    exact hxy_col ((hc_mem x hxe).trans (hc_mem y hye).symm)

/-- The `3`-uniform Kneser hypergraph of `twoUniversalSevenGraph.toHypergraph` has extended
chromatic number `1` since every edge meets `{0, 1}` and no three edges are pairwise disjoint. -/
theorem chromaticNumber_kneserHypergraph_twoUniversalSevenGraph_three :
    ((twoUniversalSevenGraph.toHypergraph).kneserHypergraph 3).chromaticNumber = 1 := by
  rw [Hypergraph.chromaticNumber_kneserHypergraph_eq_one_iff]
  refine ⟨⟨{0, 1}, mem_toHypergraph_edgeSet_iff.mpr ⟨0, 1, by decide, rfl⟩⟩, ?_⟩
  intro F hFE hFfin hFcard hFdisj
  have hex_pt : ∀ b : ↥F, ∃ x ∈ b.val, x.val < 2 := fun b ↦ by
    obtain ⟨u, v, hadj, hpair⟩ := mem_toHypergraph_edgeSet_iff.mp (hFE b.property)
    rcases (twoUniversalSevenGraph_adj.mp hadj).2 with hu | hv
    · exact ⟨u, hpair ▸ Set.mem_insert u {v}, hu⟩
    · exact ⟨v, hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton v), hv⟩
  choose pt hpt_mem hpt_lt using hex_pt
  let φ : ↥F → Fin 2 := fun b ↦ ⟨(pt b).val, hpt_lt b⟩
  have hφ_inj : Function.Injective φ := fun b₁ b₂ hEq ↦ by
    have hval : (pt b₁).val = (pt b₂).val := congrArg (Fin.val : Fin 2 → ℕ) hEq
    have hpt_eq : pt b₁ = pt b₂ := Fin.ext hval
    by_contra hbne
    exact Set.disjoint_left.mp (hFdisj b₁.property b₂.property (fun h ↦ hbne (Subtype.ext h)))
      (hpt_mem b₁) (hpt_eq ▸ hpt_mem b₂)
  let _ : Fintype ↥F := hFfin.fintype
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFcard, Fintype.card_fin] at hle
  omega

/-- Natural-number Kneser chromatic evaluation for `twoUniversalSevenGraph.toHypergraph` at
`r = 3`. -/
theorem chromaticNum_kneserHypergraph_twoUniversalSevenGraph_three :
    ((twoUniversalSevenGraph.toHypergraph).kneserHypergraph 3).chromaticNum = 1 := by
  rw [← Nat.cast_eq_one (R := ℕ∞),
    Hypergraph.cast_chromaticNum_kneserHypergraph (by decide) (Set.toFinite _),
    chromaticNumber_kneserHypergraph_twoUniversalSevenGraph_three]

/-- **Strict separation between classical and equitable `3`-colorability defects.** For
`H_G := twoUniversalSevenGraph.toHypergraph`, we have `cd^3(H_G) = 0 < 2 = ecd^3(H_G)` and
`χ(KG^3(H_G)) = 1 = ⌈ecd^3(H_G) / (3 - 1)⌉₊ > 0 = ⌈cd^3(H_G) / (3 - 1)⌉₊`, showing that the
Abyazi Sani–Alishahi bound is strictly sharper than Kříž's bound. -/
theorem twoUniversalSevenGraph_cd_lt_ecd_separation :
    (twoUniversalSevenGraph.toHypergraph).colorabilityDefect 3 = 0 ∧
    (twoUniversalSevenGraph.toHypergraph).equitableColorabilityDefect 3 = 2 ∧
    (twoUniversalSevenGraph.toHypergraph).colorabilityDefect 3 <
      (twoUniversalSevenGraph.toHypergraph).equitableColorabilityDefect 3 ∧
    ((twoUniversalSevenGraph.toHypergraph).kneserHypergraph 3).chromaticNumber = 1 ∧
    ⌈((twoUniversalSevenGraph.toHypergraph).colorabilityDefect 3 : ℚ) / ((3 : ℚ) - 1)⌉₊ = 0 ∧
    ⌈((twoUniversalSevenGraph.toHypergraph).equitableColorabilityDefect 3 : ℚ) /
        ((3 : ℚ) - 1)⌉₊ = 1 ∧
    (⌈((twoUniversalSevenGraph.toHypergraph).colorabilityDefect 3 : ℚ) /
        ((3 : ℚ) - 1)⌉₊ : ℕ∞) <
      ((twoUniversalSevenGraph.toHypergraph).kneserHypergraph 3).chromaticNumber := by
  rw [colorabilityDefect_twoUniversalSevenGraph_three,
    equitableColorabilityDefect_twoUniversalSevenGraph_three,
    chromaticNumber_kneserHypergraph_twoUniversalSevenGraph_three]
  refine ⟨rfl, rfl, by decide, rfl, ?_, ?_, ?_⟩ <;> norm_num

end StrictSeparation

end SimpleGraph
