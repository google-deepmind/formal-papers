/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.Oriented

/-!
# Colorings of Oriented Hypergraphs: Strong, `d`-Proper, and Strong Edge Colorings

This module develops three standard coloring notions and their extended chromatic numbers in `ℕ∞`
for oriented hypergraphs `OrientedHypergraph V`:

1. **Strong vertex coloring** (`OrientedHypergraph.IsStrongColoring`,
   `OrientedHypergraph.StrongColorable`, `OrientedHypergraph.strongChromNum`): every hyperedge
   has pairwise distinct vertex colors, with order characterization, finiteness, positivity,
   surjective minimal realization, uniform lower bound `c ≤ χ`, and exact values on hyperflowers
   and complete multipartite hypergraphs.
2. **`d`-proper vertex coloring** (`OrientedHypergraph.IsDProperColoring`,
   `OrientedHypergraph.DProperColorable`, `OrientedHypergraph.dProperChromNum`): every hyperedge
   meets every color class in a finite set of size at most `d`, recovering strong colorings at
   `d = 1`, satisfying defect monotonicity, `c ≤ d * χ_d`, and optimal `(c / d)`-colorability on
   hyperflowers when `d ∣ c`.
3. **Strong edge coloring** (`OrientedHypergraph.IsStrongEdgeColoring`,
   `OrientedHypergraph.StrongEdgeColorable`, `OrientedHypergraph.strongEdgeChromNum`): distinct
   hyperedges sharing a color are disjoint, yielding the degree bound `deg Γ v ≤ χ'(Γ)` and exact
   value `χ'(H^c_{p,k}) = p` for `1 ≤ k < c` and `1 ≤ p`.
4. **Fano plane and concrete `[Nontrivial]` separation witnesses**: exact `2`-proper chromatic
   number `χ_2(F_7) = 3` on `OrientedHypergraph.fanoPlane`, plus explicit separations across
   `d`-proper vs. strong colorings (`hyperflower 4 2 1`) and strong edge colorings.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `OrientedHypergraph.IsStrongColoring`, `OrientedHypergraph.StrongColorable`,
  `OrientedHypergraph.strongChromNum`: strong vertex colorings, `k`-colorability, and strong
  chromatic number in `ℕ∞`.
* `OrientedHypergraph.IsDProperColoring`, `OrientedHypergraph.DProperColorable`,
  `OrientedHypergraph.dProperChromNum`: `d`-proper vertex colorings, `k`-colorability, and
  `d`-proper chromatic number in `ℕ∞`.
* `OrientedHypergraph.IsStrongEdgeColoring`, `OrientedHypergraph.StrongEdgeColorable`,
  `OrientedHypergraph.strongEdgeChromNum`: strong edge colorings, `k`-edge-colorability, and
  strong edge chromatic number in `ℕ∞`.
* `OrientedHypergraph.fanoLine`, `OrientedHypergraph.fanoPlane`: lines and all-input `3`-uniform
  oriented hypergraph of the `7`-point Fano plane.

## Main results

* `OrientedHypergraph.strongChromNum_le_iff_strongColorable`,
  `OrientedHypergraph.strongChromNum_le_card`,
  `OrientedHypergraph.strongChromNum_ne_top_of_finite`,
  `OrientedHypergraph.strongChromNum_pos_of_nonempty`,
  `OrientedHypergraph.exists_isStrongColoring_fin_strongChromNum`,
  `OrientedHypergraph.IsUniform.cast_le_strongChromNum`,
  `OrientedHypergraph.IsUniform.le_strongChromNum`: basic theory and uniform lower bounds for
  strong chromatic numbers.
* `OrientedHypergraph.isDProperColoring_one_iff_isStrongColoring`,
  `OrientedHypergraph.dProperChromNum_one_eq_strongChromNum`,
  `OrientedHypergraph.IsDProperColoring.mono_defect`,
  `OrientedHypergraph.dProperChromNum_le_iff_dProperColorable`,
  `OrientedHypergraph.dProperChromNum_antitone_defect`,
  `OrientedHypergraph.dProperChromNum_ne_top_of_finite`,
  `OrientedHypergraph.dProperChromNum_pos_of_nonempty`,
  `OrientedHypergraph.exists_isDProperColoring_fin_dProperChromNum`,
  `OrientedHypergraph.IsUniform.cast_le_dProperChromNum_mul`,
  `OrientedHypergraph.IsUniform.le_dProperChromNum_mul`: basic theory, `d = 1` equivalence,
  monotonicity, and uniform lower bounds for `d`-proper colorings.
* `OrientedHypergraph.strongEdgeChromNum_le_iff`,
  `OrientedHypergraph.strongEdgeChromNum_ne_top_of_fintype`,
  `OrientedHypergraph.strongEdgeChromNum_pos_of_edges_nonempty`,
  `OrientedHypergraph.exists_isStrongEdgeColoring_fin_strongEdgeChromNum`,
  `OrientedHypergraph.degree_le_strongEdgeChromNum`: strong edge chromatic number bounds and
  degree inequality.
* `OrientedHypergraph.hyperflower_strongChromNum`,
  `OrientedHypergraph.completePartiteUniform_strongColorable`,
  `OrientedHypergraph.completeEquipartiteUniform_strongColorable`,
  `OrientedHypergraph.completePartiteUniform_strongChromNum`,
  `OrientedHypergraph.completeEquipartiteUniform_strongChromNum`,
  `OrientedHypergraph.hyperflower_dProperColorable_div`,
  `OrientedHypergraph.hyperflower_dProperChromNum`,
  `OrientedHypergraph.hyperflower_strongEdgeChromNum`: exact chromatic invariants on hyperflowers
  and complete multipartite hypergraphs.
* `OrientedHypergraph.fanoPlane_dProperChromNum`,
  `OrientedHypergraph.exists_isDProper_not_isStrong_witness`,
  `OrientedHypergraph.exists_strongEdge_separation_witnesses`: `2`-proper chromatic number of the
  Fano plane and `[Nontrivial]` coloring hierarchy separation witnesses.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.
* Lies Beers, Raffaella Mulas, *Coloring outside the lines: Spectral bounds for generalized
  hypergraph colorings*, arXiv:2506.17659 (2026) (source licensed under CC BY 4.0).

## Tags

oriented hypergraph, strong coloring, d-proper coloring, strong edge coloring, Fano plane
-/

public section

open scoped Finset

namespace OrientedHypergraph

section Helpers

private lemma sInf_natCast_eq_natCast_sInf {S : Set ℕ} (hne : S.Nonempty) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) = ((sInf S : ℕ) : ℕ∞) := by
  rw [sInf_image, ← ENat.natCast_sInf hne]

private lemma sInf_natCast_ne_top_iff {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≠ ⊤ ↔ S.Nonempty := by
  refine ⟨fun hne ↦ ?_, fun ⟨k, hk⟩ ↦
    ((sInf_le (Set.mem_image_of_mem Nat.cast hk)).trans_lt (ENat.natCast_lt_top k)).ne⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, sInf_empty] at hne
  exact hne rfl

private lemma sInf_natCast_le_iff {S : Set ℕ} (hmono : ∀ ⦃a b⦄, a ≤ b → a ∈ S → b ∈ S)
    {k : ℕ} : sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≤ k ↔ k ∈ S := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ sInf_le (Set.mem_image_of_mem Nat.cast hk)⟩
  have hne : S.Nonempty := sInf_natCast_ne_top_iff.mp (hle.trans_lt (ENat.natCast_lt_top k)).ne
  rw [sInf_natCast_eq_natCast_sInf hne, Nat.cast_le] at hle
  exact hmono hle (Nat.sInf_mem hne)

private lemma sInf_natCast_toNat_mem {S : Set ℕ}
    (hne : sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≠ ⊤) :
    (sInf ((Nat.cast : ℕ → ℕ∞) '' S)).toNat ∈ S := by
  have hS := sInf_natCast_ne_top_iff.mp hne
  rw [sInf_natCast_eq_natCast_sInf hS, ENat.toNat_natCast]
  exact Nat.sInf_mem hS

private lemma sInf_natCast_pos_of_zero_notMem {S : Set ℕ} (h0 : 0 ∉ S) :
    0 < sInf ((Nat.cast : ℕ → ℕ∞) '' S) := by
  rw [pos_iff_ne_zero]; intro heq
  have hle : sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≤ ((0 : ℕ) : ℕ∞) := heq.le
  have hne : S.Nonempty := sInf_natCast_ne_top_iff.mp (hle.trans_lt (ENat.natCast_lt_top 0)).ne
  rw [sInf_natCast_eq_natCast_sInf hne, Nat.cast_le, Nat.le_zero] at hle
  exact h0 (hle ▸ Nat.sInf_mem hne)

private lemma fin_ne_equiv_pred {m : ℕ} (i₀ : Fin (m + 1)) :
    Nonempty ({i : Fin (m + 1) // i ≠ i₀} ≃ Fin m) := by
  classical
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega

private lemma exists_surjective_fin_recolor {V : Type*} {P : ∀ k : ℕ, (V → Fin k) → Prop}
    (hdrop : ∀ {m : ℕ} (c : V → Fin (m + 1)), P (m + 1) c →
      ∀ (i₀ : Fin (m + 1)) (f : {i : Fin (m + 1) // i ≠ i₀} → Fin m),
        Function.Injective f → (∀ v, c v ≠ i₀) → ∃ c' : V → Fin m, P m c')
    (k : ℕ) (hk : ∃ c : V → Fin k, P k c)
    (hmin : ∀ m < k, ¬ ∃ c : V → Fin m, P m c) :
    ∃ c : V → Fin k, P k c ∧ Function.Surjective c := by
  obtain ⟨c, hc⟩ := hk
  refine ⟨c, hc, fun i₀ ↦ ?_⟩
  by_contra hmiss; push Not at hmiss
  rcases k with _ | m
  · exact Fin.elim0 i₀
  · obtain ⟨f⟩ := fin_ne_equiv_pred i₀
    obtain ⟨c', hc'⟩ := hdrop c hc i₀ f f.injective hmiss
    exact hmin m (Nat.lt_succ_self m) ⟨c', hc'⟩

end Helpers

/-! ### 1. Strong vertex coloring -/

section StrongColoring

variable {V α β : Type*}

/-- A vertex map `c : V → α` is a *strong coloring* of `Γ` if distinct vertices in the same
hyperedge receive distinct colors. -/
@[expose]
def IsStrongColoring (Γ : OrientedHypergraph V) (c : V → α) : Prop :=
  ∀ e ∈ Γ.edges, e.Pairwise (fun u v ↦ c u ≠ c v)

/-- Definitional unfolding of `OrientedHypergraph.IsStrongColoring`. -/
lemma isStrongColoring_def (Γ : OrientedHypergraph V) (c : V → α) :
    Γ.IsStrongColoring c ↔ ∀ e ∈ Γ.edges, e.Pairwise (fun u v ↦ c u ≠ c v) := Iff.rfl

/-- Characterization of `OrientedHypergraph.IsStrongColoring`. -/
@[simp, grind =]
theorem isStrongColoring_iff {Γ : OrientedHypergraph V} {c : V → α} :
    Γ.IsStrongColoring c ↔ ∀ e ∈ Γ.edges, e.Pairwise (fun u v ↦ c u ≠ c v) := Iff.rfl

/-- A vertex map `c : V → α` is a strong coloring of `Γ` if and only if `c` is injective on
every hyperedge of `Γ`. -/
theorem isStrongColoring_iff_injOn {Γ : OrientedHypergraph V} {c : V → α} :
    Γ.IsStrongColoring c ↔ ∀ e ∈ Γ.edges, Set.InjOn c e :=
  ⟨fun h e he u hu v hv heq ↦ by by_contra hne; exact h e he hu hv hne heq,
    fun h e he u hu v hv hne heq ↦ hne (h e he hu hv heq)⟩

/-- Every vertex map is a strong coloring of the empty oriented hypergraph `⊥`. -/
theorem bot_isStrongColoring (c : V → α) : (⊥ : OrientedHypergraph V).IsStrongColoring c := by simp

/-- Post-composing a strong coloring with an injective map yields a strong coloring. -/
theorem IsStrongColoring.comp_of_injective {Γ : OrientedHypergraph V} {c : V → α}
    (hc : Γ.IsStrongColoring c) {f : α → β} (hf : Function.Injective f) :
    Γ.IsStrongColoring (f ∘ c) := fun e he _ hu _ hv hne heq ↦ hc e he hu hv hne (hf heq)

/-- Orientation reversal preserves strong vertex colorings. -/
theorem negOrient_isStrongColoring_iff (Γ : OrientedHypergraph V) (c : V → α) :
    Γ.negOrient.IsStrongColoring c ↔ Γ.IsStrongColoring c := by simp

/-- Passage to the underlying all-output hypergraph preserves strong vertex colorings. -/
theorem underlying_isStrongColoring_iff (Γ : OrientedHypergraph V) (c : V → α) :
    Γ.underlying.IsStrongColoring c ↔ Γ.IsStrongColoring c := by simp

/-- `Γ` is *strongly `k`-colorable* if it admits a strong coloring into `Fin k`. -/
@[expose]
def StrongColorable (Γ : OrientedHypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, Γ.IsStrongColoring c

/-- Definitional unfolding of `OrientedHypergraph.StrongColorable`. -/
lemma strongColorable_def (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.StrongColorable k ↔ ∃ c : V → Fin k, Γ.IsStrongColoring c := Iff.rfl

/-- Characterization of `OrientedHypergraph.StrongColorable`. -/
@[grind =]
theorem strongColorable_iff (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.StrongColorable k ↔ ∃ c : V → Fin k, Γ.IsStrongColoring c := Iff.rfl

/-- Strong `k`-colorability is monotone in `k`. -/
theorem StrongColorable.mono {Γ : OrientedHypergraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : Γ.StrongColorable k₁) : Γ.StrongColorable k₂ :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- An oriented hypergraph is strongly `0`-colorable if and only if its vertex type is empty. -/
@[simp]
theorem strongColorable_zero_iff (Γ : OrientedHypergraph V) : Γ.StrongColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩, fun _ ↦ ⟨isEmptyElim, fun _ _ u _ ↦ isEmptyElim u⟩⟩

/-- Orientation reversal preserves strong `k`-colorability. -/
theorem negOrient_strongColorable_iff (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.negOrient.StrongColorable k ↔ Γ.StrongColorable k := by simp [strongColorable_iff]

/-- Passage to the underlying all-output hypergraph preserves strong `k`-colorability. -/
theorem underlying_strongColorable_iff (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.underlying.StrongColorable k ↔ Γ.StrongColorable k := by simp [strongColorable_iff]

/-- Every oriented hypergraph on a `Fintype` vertex type `V` is strongly
`(Fintype.card V)`-colorable. -/
theorem strongColorable_card [Fintype V] (Γ : OrientedHypergraph V) :
    Γ.StrongColorable (Fintype.card V) :=
  ⟨Fintype.equivFin V, fun _ _ _ _ _ _ hne heq ↦ hne ((Fintype.equivFin V).injective heq)⟩

/-- The *strong chromatic number* `Γ.strongChromNum : ℕ∞` of `Γ`. -/
@[expose]
noncomputable def strongChromNum (Γ : OrientedHypergraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | Γ.StrongColorable k})

/-- Definitional unfolding of `OrientedHypergraph.strongChromNum`. -/
lemma strongChromNum_def (Γ : OrientedHypergraph V) :
    Γ.strongChromNum = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | Γ.StrongColorable k}) := rfl

/-- Strong `k`-colorability gives `Γ.strongChromNum ≤ k`. -/
theorem StrongColorable.strongChromNum_le {Γ : OrientedHypergraph V} {k : ℕ}
    (h : Γ.StrongColorable k) : Γ.strongChromNum ≤ k :=
  sInf_le (Set.mem_image_of_mem Nat.cast h)

/-- `Γ.strongChromNum ≠ ⊤` if and only if `Γ` is strongly `k`-colorable for some `k : ℕ`. -/
theorem strongChromNum_ne_top_iff_exists (Γ : OrientedHypergraph V) :
    Γ.strongChromNum ≠ ⊤ ↔ ∃ k : ℕ, Γ.StrongColorable k := sInf_natCast_ne_top_iff

/-- For `k : ℕ`, `Γ.strongChromNum ≤ k` if and only if `Γ.StrongColorable k`. -/
theorem strongChromNum_le_iff_strongColorable (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.strongChromNum ≤ k ↔ Γ.StrongColorable k :=
  sInf_natCast_le_iff fun _ _ hle h ↦ StrongColorable.mono hle h

/-- On a `Fintype` vertex type `V`, `Γ.strongChromNum ≤ Fintype.card V`. -/
theorem strongChromNum_le_card [Fintype V] (Γ : OrientedHypergraph V) :
    Γ.strongChromNum ≤ Fintype.card V := Γ.strongColorable_card.strongChromNum_le

/-- On a `Finite` vertex type `V`, `Γ.strongChromNum ≠ ⊤`. -/
theorem strongChromNum_ne_top_of_finite [Finite V] (Γ : OrientedHypergraph V) :
    Γ.strongChromNum ≠ ⊤ := by
  classical let _ := Fintype.ofFinite V
  exact (Γ.strongChromNum_le_card.trans_lt (ENat.natCast_lt_top _)).ne

/-- When `V` is nonempty, `0 < Γ.strongChromNum`. -/
theorem strongChromNum_pos_of_nonempty [Nonempty V] (Γ : OrientedHypergraph V) :
    0 < Γ.strongChromNum := sInf_natCast_pos_of_zero_notMem (by simp [not_isEmpty_of_nonempty])

/-- Orientation reversal preserves the strong chromatic number. -/
theorem negOrient_strongChromNum (Γ : OrientedHypergraph V) :
    Γ.negOrient.strongChromNum = Γ.strongChromNum := by
  simp [strongChromNum_def, negOrient_strongColorable_iff]

/-- Passage to the underlying all-output hypergraph preserves the strong chromatic number. -/
theorem underlying_strongChromNum (Γ : OrientedHypergraph V) :
    Γ.underlying.strongChromNum = Γ.strongChromNum := by
  simp [strongChromNum_def, underlying_strongColorable_iff]

/-- Whenever `Γ.strongChromNum ≠ ⊤`, there exists a surjective strong coloring of `Γ` with
`Γ.strongChromNum.toNat` colors. -/
theorem exists_isStrongColoring_fin_strongChromNum {Γ : OrientedHypergraph V}
    (hfin : Γ.strongChromNum ≠ ⊤) :
    ∃ c : V → Fin Γ.strongChromNum.toNat, Γ.IsStrongColoring c ∧ Function.Surjective c := by
  have hk : Γ.StrongColorable Γ.strongChromNum.toNat := sInf_natCast_toNat_mem hfin
  refine exists_surjective_fin_recolor (P := fun _ c ↦ Γ.IsStrongColoring c)
    (fun c hc _ f hfinj hmiss ↦ ⟨fun v ↦ f ⟨c v, hmiss v⟩, fun e he u hu v hv hne heq ↦
      hc e he hu hv hne (Subtype.ext_iff.mp (hfinj heq))⟩) _ hk fun m hm hcm ↦ ?_
  have hle : Γ.strongChromNum ≤ m := StrongColorable.strongChromNum_le hcm
  rw [← ENat.natCast_toNat hfin, Nat.cast_le] at hle
  exact Nat.not_lt_of_ge hle hm

/-- In `ℕ∞`, any nonempty `c`-uniform oriented hypergraph satisfies
`(c : ℕ∞) ≤ Γ.strongChromNum`. -/
theorem IsUniform.cast_le_strongChromNum {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUniform c)
    (hne : Γ.edges.Nonempty) : (c : ℕ∞) ≤ Γ.strongChromNum := by
  simp only [strongChromNum_def, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Nat.cast_le]
  rintro k ⟨col, hcol⟩; obtain ⟨e, he⟩ := hne
  have hinj : Set.InjOn col e := isStrongColoring_iff_injOn.mp hcol e he
  have hle : (col '' e).ncard ≤ k :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
  rwa [hinj.ncard_image, hu.ncard_eq he] at hle

/-- In `ℕ`, any nonempty `c`-uniform oriented hypergraph with `Γ.strongChromNum ≠ ⊤` satisfies
`c ≤ Γ.strongChromNum.toNat`. -/
theorem IsUniform.le_strongChromNum {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUniform c)
    (hne : Γ.edges.Nonempty) (hfin : Γ.strongChromNum ≠ ⊤) : c ≤ Γ.strongChromNum.toNat := by
  have hle := hu.cast_le_strongChromNum hne
  rwa [← ENat.natCast_toNat hfin, Nat.cast_le] at hle

end StrongColoring

/-! ### 2. `d`-proper vertex coloring -/

section DProperColoring

variable {V α β : Type*}

/-- A vertex map `c : V → α` is a *`d`-proper coloring* of `Γ` if every hyperedge `e ∈ Γ.edges`
meets every color class in a finite set of cardinality at most `d`. -/
@[expose]
def IsDProperColoring (Γ : OrientedHypergraph V) (d : ℕ) (c : V → α) : Prop :=
  ∀ e ∈ Γ.edges, ∀ a : α, (e ∩ c ⁻¹' {a}).Finite ∧ (e ∩ c ⁻¹' {a}).ncard ≤ d

/-- Definitional unfolding of `OrientedHypergraph.IsDProperColoring`. -/
lemma isDProperColoring_def (Γ : OrientedHypergraph V) (d : ℕ) (c : V → α) :
    Γ.IsDProperColoring d c ↔
      ∀ e ∈ Γ.edges, ∀ a : α, (e ∩ c ⁻¹' {a}).Finite ∧ (e ∩ c ⁻¹' {a}).ncard ≤ d := Iff.rfl

/-- Characterization of `OrientedHypergraph.IsDProperColoring`. -/
@[simp, grind =]
theorem isDProperColoring_iff {Γ : OrientedHypergraph V} {d : ℕ} {c : V → α} :
    Γ.IsDProperColoring d c ↔
      ∀ e ∈ Γ.edges, ∀ a : α, (e ∩ c ⁻¹' {a}).Finite ∧ (e ∩ c ⁻¹' {a}).ncard ≤ d := Iff.rfl

/-- On a `Finite` vertex type, `d`-properness reduces to color-class intersection cardinality bounds
at most `d`. -/
theorem isDProperColoring_iff_ncard_le [Finite V] {Γ : OrientedHypergraph V} {d : ℕ}
    {c : V → α} :
    Γ.IsDProperColoring d c ↔ ∀ e ∈ Γ.edges, ∀ a : α, (e ∩ c ⁻¹' {a}).ncard ≤ d := by
  simp [Set.toFinite]

/-- Every vertex map is a `d`-proper coloring of the empty oriented hypergraph `⊥`. -/
theorem bot_isDProperColoring (d : ℕ) (c : V → α) :
    (⊥ : OrientedHypergraph V).IsDProperColoring d c := by simp

/-- Relaxing the multiplicity bound (`d₁ ≤ d₂`) preserves `d`-proper colorings. -/
theorem IsDProperColoring.mono_defect {Γ : OrientedHypergraph V} {d₁ d₂ : ℕ} {c : V → α}
    (hd : d₁ ≤ d₂) (hc : Γ.IsDProperColoring d₁ c) : Γ.IsDProperColoring d₂ c :=
  fun e he a ↦ ⟨(hc e he a).1, (hc e he a).2.trans hd⟩

/-- Post-composing a `d`-proper coloring with an injective map yields a `d`-proper coloring. -/
theorem IsDProperColoring.comp_of_injective {Γ : OrientedHypergraph V} {d : ℕ} {c : V → α}
    (hc : Γ.IsDProperColoring d c) {f : α → β} (hf : Function.Injective f) :
    Γ.IsDProperColoring d (f ∘ c) := by
  intro e he b
  by_cases hb : ∃ a : α, f a = b
  · obtain ⟨a, rfl⟩ := hb
    have hpre : (f ∘ c) ⁻¹' {f a} = c ⁻¹' {a} := by ext v; simp [hf.eq_iff]
    rw [hpre]; exact hc e he a
  · have hpre : (f ∘ c) ⁻¹' {b} = ∅ := by
      ext v; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      exact fun hfa ↦ hb ⟨c v, hfa⟩
    rw [hpre, Set.inter_empty]; exact ⟨Set.finite_empty, by simp⟩

/-- A vertex coloring is `1`-proper if and only if it is a strong coloring. -/
theorem isDProperColoring_one_iff_isStrongColoring (Γ : OrientedHypergraph V) (c : V → α) :
    Γ.IsDProperColoring 1 c ↔ Γ.IsStrongColoring c := by
  refine ⟨fun hc e he u hu v hv hne heq ↦ ?_, fun hs e he a ↦ ?_⟩
  · have hsub : ({u, v} : Set V) ⊆ e ∩ c ⁻¹' {c u} := fun x hx ↦
      hx.elim (fun h ↦ ⟨h ▸ hu, h ▸ rfl⟩) (fun h ↦ ⟨h ▸ hv, h ▸ heq.symm⟩)
    have hle := Set.ncard_le_ncard hsub (hc e he (c u)).1
    rw [Set.ncard_pair hne] at hle
    have := (hc e he (c u)).2; omega
  · have hsub : (e ∩ c ⁻¹' {a}).Subsingleton := fun u hu v hv ↦ by
      by_contra hne; exact hs e he hu.1 hv.1 hne (hu.2.symm ▸ hv.2.symm ▸ rfl)
    have hfin := Set.Subsingleton.finite hsub
    exact ⟨hfin, (Set.ncard_le_one hfin).mpr fun _ hx _ hy ↦ hsub hx hy⟩

/-- Orientation reversal preserves `d`-proper vertex colorings. -/
theorem negOrient_isDProperColoring_iff (Γ : OrientedHypergraph V) (d : ℕ) (c : V → α) :
    Γ.negOrient.IsDProperColoring d c ↔ Γ.IsDProperColoring d c := by simp

/-- Passage to the underlying all-output hypergraph preserves `d`-proper vertex colorings. -/
theorem underlying_isDProperColoring_iff (Γ : OrientedHypergraph V) (d : ℕ) (c : V → α) :
    Γ.underlying.IsDProperColoring d c ↔ Γ.IsDProperColoring d c := by simp

/-- `Γ` is *`d`-properly `k`-colorable* if it admits a `d`-proper coloring into `Fin k`. -/
@[expose]
def DProperColorable (Γ : OrientedHypergraph V) (d k : ℕ) : Prop :=
  ∃ c : V → Fin k, Γ.IsDProperColoring d c

/-- Definitional unfolding of `OrientedHypergraph.DProperColorable`. -/
lemma dProperColorable_def (Γ : OrientedHypergraph V) (d k : ℕ) :
    Γ.DProperColorable d k ↔ ∃ c : V → Fin k, Γ.IsDProperColoring d c := Iff.rfl

/-- Characterization of `OrientedHypergraph.DProperColorable`. -/
@[grind =]
theorem dProperColorable_iff (Γ : OrientedHypergraph V) (d k : ℕ) :
    Γ.DProperColorable d k ↔ ∃ c : V → Fin k, Γ.IsDProperColoring d c := Iff.rfl

/-- `1`-proper `k`-colorability is equivalent to strong `k`-colorability. -/
theorem dProperColorable_one_iff_strongColorable (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.DProperColorable 1 k ↔ Γ.StrongColorable k := by
  simp only [dProperColorable_def, strongColorable_def, isDProperColoring_one_iff_isStrongColoring]

/-- `d`-proper `k`-colorability is monotone in `k`. -/
theorem DProperColorable.mono {Γ : OrientedHypergraph V} {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : Γ.DProperColorable d k₁) : Γ.DProperColorable d k₂ :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- `d`-proper `k`-colorability is monotone in the defect bound `d`. -/
theorem DProperColorable.mono_defect {Γ : OrientedHypergraph V} {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂)
    (h : Γ.DProperColorable d₁ k) : Γ.DProperColorable d₂ k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.mono_defect hd⟩

/-- An oriented hypergraph is `d`-properly `0`-colorable if and only if its vertex type is empty. -/
@[simp]
theorem dProperColorable_zero_iff (Γ : OrientedHypergraph V) (d : ℕ) :
    Γ.DProperColorable d 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩, fun _ ↦ ⟨isEmptyElim, fun _ _ a ↦ Fin.elim0 a⟩⟩

/-- Every oriented hypergraph on a `Fintype` vertex type `V` is `d`-properly
`(Fintype.card V)`-colorable whenever `1 ≤ d`. -/
theorem dProperColorable_card [Fintype V] (Γ : OrientedHypergraph V) {d : ℕ} (hd : 1 ≤ d) :
    Γ.DProperColorable d (Fintype.card V) :=
  ((dProperColorable_one_iff_strongColorable Γ _).mpr Γ.strongColorable_card).mono_defect hd

/-- The *`d`-proper chromatic number* `Γ.dProperChromNum d : ℕ∞` of `Γ`. -/
@[expose]
noncomputable def dProperChromNum (Γ : OrientedHypergraph V) (d : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | Γ.DProperColorable d k})

/-- Definitional unfolding of `OrientedHypergraph.dProperChromNum`. -/
lemma dProperChromNum_def (Γ : OrientedHypergraph V) (d : ℕ) :
    Γ.dProperChromNum d = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | Γ.DProperColorable d k}) := rfl

/-- The `1`-proper chromatic number equals the strong chromatic number. -/
theorem dProperChromNum_one_eq_strongChromNum (Γ : OrientedHypergraph V) :
    Γ.dProperChromNum 1 = Γ.strongChromNum := by
  simp only [dProperChromNum_def, strongChromNum_def, dProperColorable_one_iff_strongColorable]

/-- `d`-proper `k`-colorability gives `Γ.dProperChromNum d ≤ k`. -/
theorem DProperColorable.dProperChromNum_le {Γ : OrientedHypergraph V} {d k : ℕ}
    (h : Γ.DProperColorable d k) : Γ.dProperChromNum d ≤ k :=
  sInf_le (Set.mem_image_of_mem Nat.cast h)

/-- `Γ.dProperChromNum d ≤ k` if and only if `Γ.DProperColorable d k`. -/
theorem dProperChromNum_le_iff_dProperColorable (Γ : OrientedHypergraph V) (d k : ℕ) :
    Γ.dProperChromNum d ≤ k ↔ Γ.DProperColorable d k :=
  sInf_natCast_le_iff fun _ _ hle h ↦ DProperColorable.mono hle h

/-- `Γ.dProperChromNum d` is antitone in `d`. -/
theorem dProperChromNum_antitone_defect (Γ : OrientedHypergraph V) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    Γ.dProperChromNum d₂ ≤ Γ.dProperChromNum d₁ := by
  simp only [dProperChromNum_def, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact fun _ hk ↦ (hk.mono_defect hd).dProperChromNum_le

/-- On a `Finite` vertex type `V`, `Γ.dProperChromNum d ≠ ⊤` whenever `1 ≤ d`. -/
theorem dProperChromNum_ne_top_of_finite [Finite V] (Γ : OrientedHypergraph V) {d : ℕ}
    (hd : 1 ≤ d) : Γ.dProperChromNum d ≠ ⊤ := by
  classical let _ := Fintype.ofFinite V
  exact ((Γ.dProperColorable_card hd).dProperChromNum_le.trans_lt (ENat.natCast_lt_top _)).ne

/-- When `V` is nonempty, `0 < Γ.dProperChromNum d`. -/
theorem dProperChromNum_pos_of_nonempty [Nonempty V] (Γ : OrientedHypergraph V) (d : ℕ) :
    0 < Γ.dProperChromNum d := sInf_natCast_pos_of_zero_notMem (by simp [not_isEmpty_of_nonempty])

/-- Whenever `Γ.dProperChromNum d ≠ ⊤`, there exists a surjective `d`-proper coloring of `Γ` with
`(Γ.dProperChromNum d).toNat` colors. -/
theorem exists_isDProperColoring_fin_dProperChromNum_of_ne_top {Γ : OrientedHypergraph V}
    {d : ℕ} (hfin : Γ.dProperChromNum d ≠ ⊤) :
    ∃ c : V → Fin (Γ.dProperChromNum d).toNat,
      Γ.IsDProperColoring d c ∧ Function.Surjective c := by
  have hk : Γ.DProperColorable d (Γ.dProperChromNum d).toNat := sInf_natCast_toNat_mem hfin
  refine exists_surjective_fin_recolor (P := fun _ c ↦ Γ.IsDProperColoring d c)
    (fun c hc i₀ f hfinj hmiss ↦ ⟨fun v ↦ f ⟨c v, hmiss v⟩, fun e he b ↦ ?_⟩)
    _ hk fun m hm hcm ↦ ?_
  · by_cases hb : ∃ a : {i // i ≠ i₀}, f a = b
    · obtain ⟨a, rfl⟩ := hb
      have hpre : (fun v ↦ f ⟨c v, hmiss v⟩) ⁻¹' {f a} = c ⁻¹' {a.val} := by
        ext v; simp [hfinj.eq_iff, Subtype.ext_iff]
      rw [hpre]; exact hc e he a.val
    · have hpre : (fun v ↦ f ⟨c v, hmiss v⟩) ⁻¹' {b} = ∅ := by
        ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        exact fun hfa ↦ hb ⟨⟨c v, hmiss v⟩, hfa⟩
      rw [hpre, Set.inter_empty]; exact ⟨Set.finite_empty, by simp⟩
  · have hle : Γ.dProperChromNum d ≤ m := DProperColorable.dProperChromNum_le hcm
    rw [← ENat.natCast_toNat hfin, Nat.cast_le] at hle
    exact Nat.not_lt_of_ge hle hm

/-- On a `Finite` vertex type `V` with `1 ≤ d`, there exists a surjective `d`-proper coloring of
`Γ` with `(Γ.dProperChromNum d).toNat` colors. -/
theorem exists_isDProperColoring_fin_dProperChromNum [Finite V] (Γ : OrientedHypergraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : V → Fin (Γ.dProperChromNum d).toNat,
      Γ.IsDProperColoring d c ∧ Function.Surjective c :=
  exists_isDProperColoring_fin_dProperChromNum_of_ne_top (Γ.dProperChromNum_ne_top_of_finite hd)

private lemma ncard_le_mul_of_dProperColoring {V : Type*} {Γ : OrientedHypergraph V}
    {d k : ℕ} {e : Set V} (hef : e.Finite) (he : e ∈ Γ.edges) {col : V → Fin k}
    (hcol : Γ.IsDProperColoring d col) : e.ncard ≤ d * k := by
  classical
  let Efin : Finset V := hef.toFinset
  have hcover : Efin = Finset.univ.biUnion fun i : Fin k ↦ Efin.filter fun v ↦ col v = i := by
    ext v; simp [Efin]
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun i : Fin k ↦ Efin.filter fun v ↦ col v = i := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij (((Finset.mem_filter.mp hvi).2).symm.trans (Finset.mem_filter.mp hvj).2)
  have hterm : ∀ i : Fin k, #(Efin.filter fun v ↦ col v = i) ≤ d := fun i ↦ by
    have hcoe : ((Efin.filter fun v ↦ col v = i : Finset V) : Set V) = e ∩ col ⁻¹' {i} := by
      ext v; simp [Efin, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, hcoe]; exact (hcol e he i).2
  calc e.ncard = #Efin := Set.ncard_eq_toFinset_card e hef
    _ = ∑ i : Fin k, #(Efin.filter fun v ↦ col v = i) := by
          nth_rw 1 [hcover]; exact Finset.card_biUnion hdisj
    _ ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = d * k := by simp [Finset.sum_const, mul_comm]

/-- In `ℕ∞`, any nonempty `c`-uniform oriented hypergraph satisfies
`(c : ℕ∞) ≤ (d : ℕ∞) * Γ.dProperChromNum d` for `1 ≤ d`. -/
theorem IsUniform.cast_le_dProperChromNum_mul {Γ : OrientedHypergraph V} {c d : ℕ}
    (hd : 1 ≤ d) (hu : Γ.IsUniform c) (hne : Γ.edges.Nonempty) :
    (c : ℕ∞) ≤ (d : ℕ∞) * Γ.dProperChromNum d := by
  by_cases hfin : Γ.dProperChromNum d = ⊤
  · have hd0 : (d : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfin, ENat.mul_top hd0]; exact le_top
  · obtain ⟨col, hcol⟩ := sInf_natCast_toNat_mem (S := {k : ℕ | Γ.DProperColorable d k}) hfin
    obtain ⟨e, he⟩ := hne
    have hnat : c ≤ d * (Γ.dProperChromNum d).toNat :=
      (hu.ncard_eq he) ▸ ncard_le_mul_of_dProperColoring (hu.finite_of_mem he) he hcol
    rw [← ENat.natCast_toNat hfin]
    exact_mod_cast hnat

/-- In `ℕ`, any nonempty `c`-uniform oriented hypergraph with `Γ.dProperChromNum d ≠ ⊤` satisfies
`c ≤ d * (Γ.dProperChromNum d).toNat` for `1 ≤ d`. -/
theorem IsUniform.le_dProperChromNum_mul {Γ : OrientedHypergraph V} {c d : ℕ}
    (hd : 1 ≤ d) (hu : Γ.IsUniform c) (hne : Γ.edges.Nonempty)
    (hfin : Γ.dProperChromNum d ≠ ⊤) : c ≤ d * (Γ.dProperChromNum d).toNat := by
  have hle := hu.cast_le_dProperChromNum_mul hd hne
  rw [← ENat.natCast_toNat hfin] at hle
  exact_mod_cast hle

end DProperColoring

/-! ### 3. Strong edge coloring -/

section StrongEdgeColoring

variable {V α β : Type*}

/-- A map `c' : Set V → α` is a *strong edge coloring* of `Γ` if distinct edges in `Γ.edges`
receiving the same color are disjoint. -/
@[expose]
def IsStrongEdgeColoring (Γ : OrientedHypergraph V) (c' : Set V → α) : Prop :=
  ∀ e₁ ∈ Γ.edges, ∀ e₂ ∈ Γ.edges, c' e₁ = c' e₂ → e₁ ≠ e₂ → Disjoint e₁ e₂

/-- Definitional unfolding of `OrientedHypergraph.IsStrongEdgeColoring`. -/
lemma isStrongEdgeColoring_def (Γ : OrientedHypergraph V) (c' : Set V → α) :
    Γ.IsStrongEdgeColoring c' ↔
      ∀ e₁ ∈ Γ.edges, ∀ e₂ ∈ Γ.edges, c' e₁ = c' e₂ → e₁ ≠ e₂ → Disjoint e₁ e₂ := Iff.rfl

/-- Characterization of `OrientedHypergraph.IsStrongEdgeColoring`. -/
@[simp, grind =]
theorem isStrongEdgeColoring_iff {Γ : OrientedHypergraph V} {c' : Set V → α} :
    Γ.IsStrongEdgeColoring c' ↔
      ∀ e₁ ∈ Γ.edges, ∀ e₂ ∈ Γ.edges, c' e₁ = c' e₂ → e₁ ≠ e₂ → Disjoint e₁ e₂ := Iff.rfl

/-- Every edge map is a strong edge coloring of the empty oriented hypergraph `⊥`. -/
theorem bot_isStrongEdgeColoring (c' : Set V → α) :
    (⊥ : OrientedHypergraph V).IsStrongEdgeColoring c' := by simp

/-- Post-composing a strong edge coloring with an injective map yields a strong edge coloring. -/
theorem IsStrongEdgeColoring.comp_of_injective {Γ : OrientedHypergraph V} {c' : Set V → α}
    (hc : Γ.IsStrongEdgeColoring c') {f : α → β} (hf : Function.Injective f) :
    Γ.IsStrongEdgeColoring (f ∘ c') := fun e₁ he₁ e₂ he₂ heq hne ↦
  hc e₁ he₁ e₂ he₂ (hf heq) hne

/-- Orientation reversal preserves strong edge colorings. -/
theorem negOrient_isStrongEdgeColoring_iff (Γ : OrientedHypergraph V) (c' : Set V → α) :
    Γ.negOrient.IsStrongEdgeColoring c' ↔ Γ.IsStrongEdgeColoring c' := by simp

/-- Passage to the underlying all-output hypergraph preserves strong edge colorings. -/
theorem underlying_isStrongEdgeColoring_iff (Γ : OrientedHypergraph V) (c' : Set V → α) :
    Γ.underlying.IsStrongEdgeColoring c' ↔ Γ.IsStrongEdgeColoring c' := by simp

/-- `Γ` is *strongly `k`-edge-colorable* if it admits a strong edge coloring into `Fin k`. -/
@[expose]
def StrongEdgeColorable (Γ : OrientedHypergraph V) (k : ℕ) : Prop :=
  ∃ c' : Set V → Fin k, Γ.IsStrongEdgeColoring c'

/-- Definitional unfolding of `OrientedHypergraph.StrongEdgeColorable`. -/
lemma strongEdgeColorable_def (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.StrongEdgeColorable k ↔ ∃ c' : Set V → Fin k, Γ.IsStrongEdgeColoring c' := Iff.rfl

/-- Characterization of `OrientedHypergraph.StrongEdgeColorable`. -/
@[grind =]
theorem strongEdgeColorable_iff (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.StrongEdgeColorable k ↔ ∃ c' : Set V → Fin k, Γ.IsStrongEdgeColoring c' := Iff.rfl

/-- Strong `k`-edge-colorability is monotone in `k`. -/
theorem StrongEdgeColorable.mono {Γ : OrientedHypergraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : Γ.StrongEdgeColorable k₁) : Γ.StrongEdgeColorable k₂ :=
  let ⟨c', hc⟩ := h; ⟨Fin.castLE hle ∘ c', hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- No oriented hypergraph is strongly `0`-edge-colorable. -/
@[simp]
theorem not_strongEdgeColorable_zero (Γ : OrientedHypergraph V) : ¬ Γ.StrongEdgeColorable 0 := by
  rintro ⟨c', -⟩; exact Fin.elim0 (c' ∅)

/-- On a `Fintype` vertex type `V`, `Γ` is strongly `(max 1 #Γ.edgeFinset)`-edge-colorable. -/
theorem strongEdgeColorable_of_fintype [Fintype V] (Γ : OrientedHypergraph V) :
    Γ.StrongEdgeColorable (max 1 #Γ.edgeFinset) := by
  classical
  let eFin : Γ.edgeFinset ≃ Fin #Γ.edgeFinset := Γ.edgeFinset.equivFin
  let c' : Set V → Fin (max 1 #Γ.edgeFinset) := fun e ↦
    if h : e ∈ Γ.edges
    then Fin.castLE (le_max_right 1 _)
      (eFin ⟨(Set.toFinite e).toFinset, mem_edgeFinset.mpr (by simpa using h)⟩)
    else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩
  refine ⟨c', fun e₁ he₁ e₂ he₂ heq hne ↦ ?_⟩
  dsimp only [c'] at heq
  simp only [he₁, ↓reduceDIte, he₂] at heq
  have hinj := eFin.injective (Fin.castLE_injective (le_max_right 1 _) heq)
  have hfeq : (Set.toFinite e₁).toFinset = (Set.toFinite e₂).toFinset := Subtype.ext_iff.mp hinj
  have hset : e₁ = e₂ := by
    have := congrArg (fun x : Finset V ↦ (x : Set V)) hfeq
    simpa [Set.Finite.coe_toFinset] using this
  exact absurd hset hne

/-- The *strong edge chromatic number* `Γ.strongEdgeChromNum : ℕ∞` of `Γ`. -/
@[expose]
noncomputable def strongEdgeChromNum (Γ : OrientedHypergraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | Γ.StrongEdgeColorable k})

/-- Definitional unfolding of `OrientedHypergraph.strongEdgeChromNum`. -/
lemma strongEdgeChromNum_def (Γ : OrientedHypergraph V) :
    Γ.strongEdgeChromNum = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | Γ.StrongEdgeColorable k}) :=
  rfl

/-- Strong `k`-edge-colorability gives `Γ.strongEdgeChromNum ≤ k`. -/
theorem StrongEdgeColorable.strongEdgeChromNum_le {Γ : OrientedHypergraph V} {k : ℕ}
    (h : Γ.StrongEdgeColorable k) : Γ.strongEdgeChromNum ≤ k :=
  sInf_le (Set.mem_image_of_mem Nat.cast h)

/-- `Γ.strongEdgeChromNum ≤ k` if and only if `Γ.StrongEdgeColorable k`. -/
theorem strongEdgeChromNum_le_iff (Γ : OrientedHypergraph V) (k : ℕ) :
    Γ.strongEdgeChromNum ≤ k ↔ Γ.StrongEdgeColorable k :=
  sInf_natCast_le_iff fun _ _ hle h ↦ StrongEdgeColorable.mono hle h

/-- On a `Finite` vertex type `V`, `Γ.strongEdgeChromNum ≠ ⊤`. -/
theorem strongEdgeChromNum_ne_top_of_fintype [Finite V] (Γ : OrientedHypergraph V) :
    Γ.strongEdgeChromNum ≠ ⊤ := by
  classical let _ := Fintype.ofFinite V
  exact (Γ.strongEdgeColorable_of_fintype.strongEdgeChromNum_le.trans_lt
    (ENat.natCast_lt_top _)).ne

/-- Every oriented hypergraph satisfies `0 < Γ.strongEdgeChromNum`. -/
theorem strongEdgeChromNum_pos (Γ : OrientedHypergraph V) : 0 < Γ.strongEdgeChromNum :=
  sInf_natCast_pos_of_zero_notMem (by simp)

/-- When `Γ.edges.Nonempty`, `0 < Γ.strongEdgeChromNum`. -/
theorem strongEdgeChromNum_pos_of_edges_nonempty {Γ : OrientedHypergraph V}
    (hne : Γ.edges.Nonempty) : 0 < Γ.strongEdgeChromNum := by
  rw [pos_iff_ne_zero]; intro h0
  have hle : Γ.strongEdgeChromNum ≤ (0 : ℕ) := by simpa using h0.le
  obtain ⟨c', -⟩ := (Γ.strongEdgeChromNum_le_iff 0).mp hle
  obtain ⟨e, -⟩ := hne
  exact Fin.elim0 (c' e)

private lemma exists_surjective_active_edge {V : Type*} {Γ : OrientedHypergraph V}
    (hne : Γ.edges.Nonempty) (hfin : Γ.strongEdgeChromNum ≠ ⊤)
    (k : ℕ) (hk : Γ.strongEdgeChromNum.toNat = k) :
    ∃ c' : Set V → Fin k, Γ.IsStrongEdgeColoring c' ∧ ∀ i : Fin k, ∃ e ∈ Γ.edges, c' e = i := by
  have hcol : Γ.StrongEdgeColorable k :=
    hk ▸ sInf_natCast_toNat_mem (S := {k : ℕ | Γ.StrongEdgeColorable k}) hfin
  obtain ⟨c', hc'⟩ := hcol
  refine ⟨c', hc', fun i₀ ↦ ?_⟩
  by_contra hmiss; push Not at hmiss
  rcases k with _ | _ | m'
  · exact Fin.elim0 i₀
  · obtain ⟨e, he⟩ := hne
    exact hmiss e he (Fin.ext (by omega))
  · obtain ⟨f⟩ := fin_ne_equiv_pred i₀
    let c'' : Set V → Fin (m' + 1) := fun e ↦ if h : c' e ≠ i₀ then f ⟨c' e, h⟩ else 0
    have hc'' : Γ.IsStrongEdgeColoring c'' := fun e₁ he₁ e₂ he₂ heq hne_e ↦ by
      dsimp only [c''] at heq
      split_ifs at heq with h1 h2
      · exact hc' e₁ he₁ e₂ he₂ (Subtype.ext_iff.mp (f.injective heq)) hne_e
      · exact absurd (hmiss e₂ he₂) h2
      · exact absurd (hmiss e₁ he₁) h1
      · exact absurd (hmiss e₁ he₁) h1
    have hle : Γ.strongEdgeChromNum ≤ ((m' + 1 : ℕ) : ℕ∞) :=
      StrongEdgeColorable.strongEdgeChromNum_le ⟨c'', hc''⟩
    rw [← ENat.natCast_toNat hfin, hk, Nat.cast_le] at hle; omega

/-- Whenever `Γ.edges.Nonempty` and `Γ.strongEdgeChromNum ≠ ⊤`, there exists a strong edge
coloring of `Γ` with `Γ.strongEdgeChromNum.toNat` colors that is surjective on `Γ.edges`. -/
theorem exists_isStrongEdgeColoring_fin_strongEdgeChromNum {Γ : OrientedHypergraph V}
    (hne : Γ.edges.Nonempty) (hfin : Γ.strongEdgeChromNum ≠ ⊤) :
    ∃ c' : Set V → Fin Γ.strongEdgeChromNum.toNat,
      Γ.IsStrongEdgeColoring c' ∧
      ∀ i : Fin Γ.strongEdgeChromNum.toNat, ∃ e ∈ Γ.edges, c' e = i :=
  exists_surjective_active_edge hne hfin _ rfl

/-- On a `Finite` vertex type `V`, every vertex degree is at most `Γ.strongEdgeChromNum.toNat`. -/
theorem degree_le_strongEdgeChromNum [Finite V] (Γ : OrientedHypergraph V) (v : V) :
    Γ.degree v ≤ Γ.strongEdgeChromNum.toNat := by
  classical
  let _ := Fintype.ofFinite V
  have hfin : Γ.strongEdgeChromNum ≠ ⊤ := Γ.strongEdgeChromNum_ne_top_of_fintype
  obtain ⟨c', hc'⟩ := (Γ.strongEdgeChromNum_le_iff Γ.strongEdgeChromNum.toNat).mp
    (by rw [ENat.natCast_toNat hfin])
  rw [← Γ.card_incEdgeFinset v]
  have hinj : Function.Injective fun e : Γ.incEdgeFinset v ↦ c' (e.val : Set V) := by
    intro e₁ e₂ heq; by_contra hne
    obtain ⟨he₁E, hv₁⟩ := mem_incEdgeFinset.mp e₁.property
    obtain ⟨he₂E, hv₂⟩ := mem_incEdgeFinset.mp e₂.property
    have hdisj := hc' (e₁.val : Set V) he₁E (e₂.val : Set V) he₂E heq
      (fun h ↦ hne (Subtype.ext (Finset.coe_inj.mp h)))
    exact Set.disjoint_left.mp hdisj hv₁ hv₂
  have hcard := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_coe, Fintype.card_fin] at hcard

end StrongEdgeColoring

/-! ### 4. Standard families: hyperflowers and complete multipartite hypergraphs -/

section Families

/-- For `k ≤ c` and `1 ≤ p`, `hyperflower c p k` has strong chromatic number `c`. -/
theorem hyperflower_strongChromNum {c p k : ℕ} (hkc : k ≤ c) (hp : 1 ≤ p) :
    (hyperflower c p k).strongChromNum = c := by
  have hne : (hyperflower c p k).edges.Nonempty :=
    ⟨(hyperflowerEdgeFinset c p k ⟨0, hp⟩ : Set _), ⟨⟨0, hp⟩, rfl⟩⟩
  refine le_antisymm ?_ ((hyperflower_isUniform p hkc).cast_le_strongChromNum hne)
  rw [strongChromNum_le_iff_strongColorable]
  let col : Fin k ⊕ (Fin p × Fin (c - k)) → Fin c :=
    Sum.elim (fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkc⟩) (fun x ↦ ⟨k + x.2.val, by omega⟩)
  refine ⟨col, fun e he u hu v hv hne_uv heq ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (hyperflower_edges c p k).symm ▸ he
  rcases u with iu | ⟨ju, mu⟩ <;> rcases v with iv | ⟨jv, mv⟩
  · have hval : iu.val = iv.val := congrArg (Fin.val (n := c)) heq
    exact hne_uv (congrArg Sum.inl (Fin.ext hval))
  · have hval : iu.val = k + mv.val := congrArg (Fin.val (n := c)) heq; omega
  · have hval : k + mu.val = iv.val := congrArg (Fin.val (n := c)) heq; omega
  · have hju : ju = j := (mem_hyperflowerEdgeFinset_inr c p k j ju mu).mp (Finset.mem_coe.mp hu)
    have hjv : jv = j := (mem_hyperflowerEdgeFinset_inr c p k j jv mv).mp (Finset.mem_coe.mp hv)
    have hval : k + mu.val = k + mv.val := congrArg (Fin.val (n := c)) heq
    have hmuv : mu = mv := Fin.ext (by omega)
    rw [hju, hjv, hmuv] at hne_uv
    exact hne_uv rfl

/-- Every complete `k`-partite `c`-uniform hypergraph is strongly `k`-colorable. -/
theorem completePartiteUniform_strongColorable (c : ℕ) {k : ℕ} (s : Fin k → ℕ) :
    (completePartiteUniform c s).StrongColorable k :=
  ⟨Sigma.fst, fun _ he _ hu _ hv hne heq ↦
    hne ((mem_completePartiteUniform_edges_iff.mp he).2 hu hv heq)⟩

/-- Every complete equipartite `k`-partite `c`-uniform hypergraph is strongly `k`-colorable. -/
theorem completeEquipartiteUniform_strongColorable (c s k : ℕ) :
    (completeEquipartiteUniform c s k).StrongColorable k :=
  completePartiteUniform_strongColorable c _

private lemma exists_edge_containing_two_completePartite {c k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    ∃ e ∈ (completePartiteUniform c s).edges,
      (⟨i₁, ⟨0, hs i₁⟩⟩ : Σ i : Fin k, Fin (s i)) ∈ e ∧
      (⟨i₂, ⟨0, hs i₂⟩⟩ : Σ i : Fin k, Fin (s i)) ∈ e := by
  classical
  have hcard : c - 2 ≤ #((Finset.univ : Finset (Fin k)) \ {i₁, i₂}) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hi₁T : i₁ ∉ T := fun h ↦ by have hs1 := hTsub h; simp at hs1
  have hi₂T : i₂ ∉ T := fun h ↦ by have hs1 := hTsub h; simp at hs1
  let I : Finset (Fin k) := insert i₁ (insert i₂ T)
  have hIcard : #I = c := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hi₁T]), Finset.card_insert_of_notMem hi₂T,
      hTcard]
    omega
  let g : Fin k → Σ i : Fin k, Fin (s i) := fun i ↦ ⟨i, ⟨0, hs i⟩⟩
  have hginj : Function.Injective g := fun _ _ h ↦ congrArg Sigma.fst h
  refine ⟨(I.image g : Set _), ?_,
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i₁, by simp [I], rfl⟩),
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i₂, by simp [I], rfl⟩)⟩
  rw [mem_completePartiteUniform_edges_iff]
  refine ⟨by rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hginj, hIcard],
    fun x hx y hy hfst ↦ ?_⟩
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact congrArg g hfst

/-- When `2 ≤ c ≤ k` and every part is nonempty,
`(completePartiteUniform c s).strongChromNum = k`. -/
theorem completePartiteUniform_strongChromNum {c k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) :
    (completePartiteUniform c s).strongChromNum = k := by
  refine le_antisymm (completePartiteUniform_strongColorable c s).strongChromNum_le ?_
  simp only [strongChromNum_def, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Nat.cast_le]
  rintro m ⟨col, hcol⟩
  have hinj : Function.Injective fun i : Fin k ↦ col ⟨i, ⟨0, hs i⟩⟩ := fun i₁ i₂ heq ↦ by
    by_contra hne
    obtain ⟨e, he, hu, hv⟩ := exists_edge_containing_two_completePartite hc hck hs hne
    exact hcol e he hu hv (fun h ↦ hne (congrArg Sigma.fst h)) heq
  simpa using Fintype.card_le_of_injective _ hinj

/-- When `2 ≤ c ≤ k` and `1 ≤ s`, `(completeEquipartiteUniform c s k).strongChromNum = k`. -/
theorem completeEquipartiteUniform_strongChromNum {c s k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    (hs : 1 ≤ s) : (completeEquipartiteUniform c s k).strongChromNum = k :=
  completePartiteUniform_strongChromNum hc hck fun _ ↦ hs

private lemma card_filter_hyperflower_mod {c d p k : ℕ} (hd : 1 ≤ d) (hmul : c / d * d = c)
    (hkc : k ≤ c) (j : Fin p) (a : Fin (c / d)) :
    let col : Fin k ⊕ (Fin p × Fin (c - k)) → Fin (c / d) := Sum.elim
      (fun i ↦ ⟨i.val / d,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact lt_of_lt_of_le i.isLt hkc)⟩)
      (fun x ↦ ⟨(k + x.2.val) / d, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; omega)⟩)
    ((hyperflowerEdgeFinset c p k j : Set _) ∩ col ⁻¹' {a}).ncard = d := by
  intro col
  let F : Finset (Fin k ⊕ (Fin p × Fin (c - k))) :=
    (hyperflowerEdgeFinset c p k j).filter fun v ↦ col v = a
  have hcoe : (F : Set _) = (hyperflowerEdgeFinset c p k j : Set _) ∩ col ⁻¹' {a} := by
    ext v; simp [F]
  rw [← hcoe, Set.ncard_coe_finset]
  let slot : Fin k ⊕ (Fin p × Fin (c - k)) → ℕ := Sum.elim Fin.val (fun x ↦ k + x.2.val)
  let g : Fin d → Fin k ⊕ (Fin p × Fin (c - k)) := fun r ↦
    if h : a.val * d + r.val < k then Sum.inl ⟨a.val * d + r.val, h⟩
    else Sum.inr (j, ⟨a.val * d + r.val - k, by
      have ha : a.val * d + d ≤ c := by
        simpa [Nat.succ_mul] using (Nat.mul_le_mul_right d a.isLt).trans_eq hmul
      have hr : r.val < d := r.isLt; omega⟩)
  have hgslot : ∀ r : Fin d, slot (g r) = a.val * d + r.val := fun r ↦ by
    dsimp only [g]; split_ifs with h <;> simp [slot]; omega
  have hginj : Function.Injective g := fun r₁ r₂ heq ↦ Fin.ext (by
    have h1 := congrArg slot heq; rw [hgslot r₁, hgslot r₂] at h1; omega)
  have hdiv : ∀ r : Fin d, (a.val * d + r.val) / d = a.val := fun r ↦ by
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
  symm; rw [← Fintype.card_fin d, ← Finset.card_univ]
  refine Finset.card_bij (fun r _ ↦ g r) (fun r _ ↦ ?_) (fun _ _ _ _ h ↦ hginj h) (fun v hv ↦ ?_)
  · dsimp only [F, g]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨mem_hyperflowerEdgeFinset_inl _ _ _ _ _, Fin.ext (hdiv r)⟩
    · refine Finset.mem_filter.mpr
        ⟨(mem_hyperflowerEdgeFinset_inr _ _ _ _ _ _).mpr rfl, Fin.ext ?_⟩
      dsimp only [col, Sum.elim_inr]
      have hadd : k + (a.val * d + r.val - k) = a.val * d + r.val := by omega
      rw [hadd, hdiv r]
  · obtain ⟨hve, hcolv⟩ := Finset.mem_filter.mp hv
    rcases v with i | ⟨j', m⟩
    · have hidiv : i.val / d = a.val := Fin.val_eq_of_eq hcolv
      let r : Fin d := ⟨i.val % d, Nat.mod_lt _ hd⟩
      refine ⟨r, Finset.mem_univ _, ?_⟩
      have heq_t : a.val * d + r.val = i.val := by
        dsimp only [r]; rw [← hidiv, mul_comm, Nat.div_add_mod]
      dsimp only [g]; split_ifs with hlt
      · exact congrArg Sum.inl (Fin.ext heq_t)
      · exact absurd (heq_t ▸ i.isLt) hlt
    · have hj' : j' = j := (mem_hyperflowerEdgeFinset_inr _ _ _ _ _ _).mp hve
      rcases hj' with rfl
      have hmdiv : (k + m.val) / d = a.val := Fin.val_eq_of_eq hcolv
      let r : Fin d := ⟨(k + m.val) % d, Nat.mod_lt _ hd⟩
      refine ⟨r, Finset.mem_univ _, ?_⟩
      have heq_t : a.val * d + r.val = k + m.val := by
        dsimp only [r]; rw [← hmdiv, mul_comm, Nat.div_add_mod]
      dsimp only [g]; split_ifs with hlt
      · omega
      · exact congrArg (fun m' ↦ Sum.inr (j', m'))
          (Fin.ext (show a.val * d + r.val - k = m.val by omega))

/-- When `1 ≤ d`, `d ∣ c`, and `k ≤ c`, `hyperflower c p k` admits a `d`-proper `(c / d)`-coloring
in which every petal meets every color class in exactly `d` vertices. -/
theorem hyperflower_dProperColorable_div {c d : ℕ} (hd : 1 ≤ d) (hdc : d ∣ c) (p : ℕ)
    {k : ℕ} (hkc : k ≤ c) :
    ∃ col : Fin k ⊕ (Fin p × Fin (c - k)) → Fin (c / d),
      (hyperflower c p k).IsDProperColoring d col ∧
      ∀ (j : Fin p) (a : Fin (c / d)),
        ((hyperflowerEdgeFinset c p k j : Set _) ∩ col ⁻¹' {a}).ncard = d := by
  have hmul : c / d * d = c := Nat.div_mul_cancel hdc
  let col : Fin k ⊕ (Fin p × Fin (c - k)) → Fin (c / d) := Sum.elim
    (fun i ↦ ⟨i.val / d,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact lt_of_lt_of_le i.isLt hkc)⟩)
    (fun x ↦ ⟨(k + x.2.val) / d, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; omega)⟩)
  have hcount : ∀ (j : Fin p) (a : Fin (c / d)),
      ((hyperflowerEdgeFinset c p k j : Set _) ∩ col ⁻¹' {a}).ncard = d :=
    fun j a ↦ card_filter_hyperflower_mod hd hmul hkc j a
  refine ⟨col, ?_, hcount⟩
  intro e he a
  obtain ⟨j, rfl⟩ := (hyperflower_edges c p k).symm ▸ he
  exact ⟨((hyperflowerEdgeFinset c p k j).finite_toSet).inter_of_left _, (hcount j a).le⟩

/-- When `1 ≤ d`, `d ∣ c`, `k ≤ c`, and `1 ≤ p`, `(hyperflower c p k).dProperChromNum d = c / d`. -/
theorem hyperflower_dProperChromNum {c d p k : ℕ} (hd : 1 ≤ d) (hdc : d ∣ c) (hkc : k ≤ c)
    (hp : 1 ≤ p) : (hyperflower c p k).dProperChromNum d = c / d := by
  obtain ⟨col, hcol, -⟩ := hyperflower_dProperColorable_div hd hdc p hkc
  refine le_antisymm (DProperColorable.dProperChromNum_le ⟨col, hcol⟩) ?_
  have hne : (hyperflower c p k).edges.Nonempty :=
    ⟨(hyperflowerEdgeFinset c p k ⟨0, hp⟩ : Set _), ⟨⟨0, hp⟩, rfl⟩⟩
  have hle := (hyperflower_isUniform p hkc).cast_le_dProperChromNum_mul hd hne
  have hfin : (hyperflower c p k).dProperChromNum d ≠ ⊤ :=
    (hyperflower c p k).dProperChromNum_ne_top_of_finite hd
  rw [← ENat.natCast_toNat hfin] at hle
  have hnat : c ≤ d * ((hyperflower c p k).dProperChromNum d).toNat := by exact_mod_cast hle
  have hdiv : c / d ≤ ((hyperflower c p k).dProperChromNum d).toNat := by
    rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
  calc ((c / d : ℕ) : ℕ∞) ≤ (((hyperflower c p k).dProperChromNum d).toNat : ℕ∞) :=
        Nat.cast_le.mpr hdiv
    _ = (hyperflower c p k).dProperChromNum d := ENat.natCast_toNat hfin

/-- When `1 ≤ k < c` and `1 ≤ p`, `hyperflower c p k` has strong edge chromatic number `p`. -/
theorem hyperflower_strongEdgeChromNum {c p k : ℕ} (hk : 1 ≤ k) (hkc : k < c) (hp : 1 ≤ p) :
    (hyperflower c p k).strongEdgeChromNum = p := by
  classical
  have hdeg := (hyperflower c p k).degree_le_strongEdgeChromNum (Sum.inl ⟨0, hk⟩)
  rw [degree_hyperflower_inl p hkc ⟨0, hk⟩] at hdeg
  have hfin : (hyperflower c p k).strongEdgeChromNum ≠ ⊤ :=
    (hyperflower c p k).strongEdgeChromNum_ne_top_of_fintype
  have hge : (p : ℕ∞) ≤ (hyperflower c p k).strongEdgeChromNum := by
    rw [← ENat.natCast_toNat hfin, Nat.cast_le]; exact hdeg
  let c' : Set (Fin k ⊕ (Fin p × Fin (c - k))) → Fin p := fun e ↦
    if h : ∃ j : Fin p, (hyperflowerEdgeFinset c p k j : Set _) = e then h.choose else ⟨0, hp⟩
  have hc' : (hyperflower c p k).IsStrongEdgeColoring c' := fun e₁ he₁ e₂ he₂ heq hne ↦ by
    obtain ⟨j₁, rfl⟩ := (hyperflower_edges c p k).symm ▸ he₁
    obtain ⟨j₂, rfl⟩ := (hyperflower_edges c p k).symm ▸ he₂
    have h1 : ∃ j : Fin p, (hyperflowerEdgeFinset c p k j : Set (Fin k ⊕ (Fin p × Fin (c - k)))) =
        (hyperflowerEdgeFinset c p k j₁ : Set _) := ⟨j₁, rfl⟩
    have h2 : ∃ j : Fin p, (hyperflowerEdgeFinset c p k j : Set (Fin k ⊕ (Fin p × Fin (c - k)))) =
        (hyperflowerEdgeFinset c p k j₂ : Set _) := ⟨j₂, rfl⟩
    dsimp only [c'] at heq
    simp only [h1, ↓reduceDIte, h2] at heq
    have hj1 := hyperflowerEdgeFinset_injective p hkc h1.choose_spec
    have hj2 := hyperflowerEdgeFinset_injective p hkc h2.choose_spec
    exact absurd (congrArg (fun j : Fin p ↦
      (hyperflowerEdgeFinset c p k j : Set (Fin k ⊕ (Fin p × Fin (c - k)))))
      (hj1.symm.trans (heq.trans hj2))) hne
  exact le_antisymm (StrongEdgeColorable.strongEdgeChromNum_le ⟨c', hc'⟩) hge

end Families

/-! ### 5. Concrete `[Nontrivial]` separation witnesses -/

section Witnesses

/-- The `j`-th line of the Fano plane on `Fin 7`. -/
@[expose]
def fanoLine (j : Fin 7) : Finset (Fin 7) :=
  match j with
  | 0 => {0, 1, 2} | 1 => {0, 3, 4} | 2 => {0, 5, 6} | 3 => {1, 3, 5}
  | 4 => {1, 4, 6} | 5 => {2, 3, 6} | 6 => {2, 4, 5}

private lemma fanoLine_injective : Function.Injective fanoLine := by
  intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h (by decide)

/-- The `7`-point `3`-uniform all-input Fano plane hypergraph on `Fin 7`. -/
@[expose]
noncomputable def fanoPlane : OrientedHypergraph (Fin 7) :=
  allInputOfEdgeSet (Set.range fun j : Fin 7 ↦ (fanoLine j : Set (Fin 7)))

/-- `fanoPlane` is unoriented (all-input). -/
theorem fanoPlane_isUnoriented : fanoPlane.IsUnoriented :=
  (allInputOfEdgeSet_isAllInput _).isUnoriented

/-- `fanoPlane` is `3`-uniform. -/
theorem fanoPlane_isUniform : fanoPlane.IsUniform 3 := by
  rw [isUniform_iff]; rintro _ ⟨j, rfl⟩
  refine ⟨(fanoLine j).finite_toSet, ?_⟩
  have hcard : ∀ i : Fin 7, #(fanoLine i) = 3 := by decide
  rw [Set.ncard_coe_finset, hcard j]

/-- Every vertex of `fanoPlane` has degree `3`. -/
theorem fanoPlane_degree (v : Fin 7) : fanoPlane.degree v = 3 := by
  rw [← fanoPlane.card_incEdgeFinset v]
  have hinc : fanoPlane.incEdgeFinset v =
      (Finset.univ.filter fun j : Fin 7 ↦ v ∈ fanoLine j).image fanoLine := by
    ext s
    simp only [mem_incEdgeFinset, fanoPlane, allInputOfEdgeSet_edges, Set.mem_range,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨j, hj⟩, hvs⟩ ↦ ⟨j, Finset.coe_injective hj ▸ hvs, Finset.coe_injective hj⟩,
      fun ⟨j, hvj, hj⟩ ↦ ⟨⟨j, congrArg (fun x : Finset (Fin 7) ↦ (x : Set (Fin 7))) hj⟩,
        hj ▸ hvj⟩⟩
  have hdeg : ∀ u : Fin 7, #(Finset.univ.filter fun j : Fin 7 ↦ u ∈ fanoLine j) = 3 := by decide
  rw [hinc, Finset.card_image_of_injective _ fanoLine_injective, hdeg v]

private lemma ne_all_eq_of_dProper {c : Fin 7 → Fin 2} (hc : fanoPlane.IsDProperColoring 2 c)
    (j x y z : Fin 7)
    (h : x ∈ fanoLine j ∧ y ∈ fanoLine j ∧ z ∈ fanoLine j ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ¬ (c x = c y ∧ c y = c z) := by
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := h
  rintro ⟨h1, h2⟩
  have hsub : ({x, y, z} : Set (Fin 7)) ⊆ (fanoLine j : Set (Fin 7)) ∩ c ⁻¹' {c x} := fun w hw ↦ by
    rcases hw with rfl | rfl | rfl
    · exact ⟨Finset.mem_coe.mpr hx, rfl⟩
    · exact ⟨Finset.mem_coe.mpr hy, h1.symm⟩
    · exact ⟨Finset.mem_coe.mpr hz, (h1.trans h2).symm⟩
  have h3 : ({x, y, z} : Set (Fin 7)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  have hedge : (fanoLine j : Set (Fin 7)) ∈ fanoPlane.edges := ⟨j, rfl⟩
  have hle := Set.ncard_le_ncard hsub (hc _ hedge (c x)).1
  have := (hc _ hedge (c x)).2; omega

private lemma fano_fin2_no_col (c : Fin 7 → Fin 2)
    (h012 : ¬ (c 0 = c 1 ∧ c 1 = c 2)) (h034 : ¬ (c 0 = c 3 ∧ c 3 = c 4))
    (h056 : ¬ (c 0 = c 5 ∧ c 5 = c 6)) (h135 : ¬ (c 1 = c 3 ∧ c 3 = c 5))
    (h146 : ¬ (c 1 = c 4 ∧ c 4 = c 6)) (h236 : ¬ (c 2 = c 3 ∧ c 3 = c 6))
    (h245 : ¬ (c 2 = c 4 ∧ c 4 = c 5)) : False := by
  have hb : ∀ i : Fin 7, (c i).val < 2 := fun i ↦ (c i).isLt
  have k012 : ¬ ((c 0).val = (c 1).val ∧ (c 1).val = (c 2).val) :=
    fun ⟨a, b⟩ ↦ h012 ⟨Fin.ext a, Fin.ext b⟩
  have k034 : ¬ ((c 0).val = (c 3).val ∧ (c 3).val = (c 4).val) :=
    fun ⟨a, b⟩ ↦ h034 ⟨Fin.ext a, Fin.ext b⟩
  have k056 : ¬ ((c 0).val = (c 5).val ∧ (c 5).val = (c 6).val) :=
    fun ⟨a, b⟩ ↦ h056 ⟨Fin.ext a, Fin.ext b⟩
  have k135 : ¬ ((c 1).val = (c 3).val ∧ (c 3).val = (c 5).val) :=
    fun ⟨a, b⟩ ↦ h135 ⟨Fin.ext a, Fin.ext b⟩
  have k146 : ¬ ((c 1).val = (c 4).val ∧ (c 4).val = (c 6).val) :=
    fun ⟨a, b⟩ ↦ h146 ⟨Fin.ext a, Fin.ext b⟩
  have k236 : ¬ ((c 2).val = (c 3).val ∧ (c 3).val = (c 6).val) :=
    fun ⟨a, b⟩ ↦ h236 ⟨Fin.ext a, Fin.ext b⟩
  have k245 : ¬ ((c 2).val = (c 4).val ∧ (c 4).val = (c 5).val) :=
    fun ⟨a, b⟩ ↦ h245 ⟨Fin.ext a, Fin.ext b⟩
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6
  omega

/-- `fanoPlane` has `2`-proper chromatic number `3`. -/
theorem fanoPlane_dProperChromNum : fanoPlane.dProperChromNum 2 = 3 := by
  have hcol : fanoPlane.DProperColorable 2 3 := by
    let c : Fin 7 → Fin 3 := fun i ↦ if i.val < 2 then 0 else if i.val < 5 then 1 else 2
    refine ⟨c, ?_⟩
    rw [isDProperColoring_iff_ncard_le]
    rintro _ ⟨j, rfl⟩ a
    have hcoe : ((fanoLine j : Set (Fin 7)) ∩ c ⁻¹' {a}) =
        ((fanoLine j).filter fun v ↦ c v = a : Finset (Fin 7)) := by ext v; simp
    have hdec : ∀ i : Fin 7, ∀ b : Fin 3, #((fanoLine i).filter fun v ↦ c v = b) ≤ 2 := by
      decide
    rw [hcoe, Set.ncard_coe_finset]; exact hdec j a
  refine le_antisymm hcol.dProperChromNum_le ?_
  by_contra hlt
  have hle2 : fanoPlane.dProperChromNum 2 ≤ ((2 : ℕ) : ℕ∞) := Order.le_of_lt_succ (not_le.mp hlt)
  obtain ⟨c, hc⟩ := (fanoPlane.dProperChromNum_le_iff_dProperColorable 2 2).mp hle2
  exact fano_fin2_no_col c
    (ne_all_eq_of_dProper hc 0 0 1 2 (by decide))
    (ne_all_eq_of_dProper hc 1 0 3 4 (by decide))
    (ne_all_eq_of_dProper hc 2 0 5 6 (by decide))
    (ne_all_eq_of_dProper hc 3 1 3 5 (by decide))
    (ne_all_eq_of_dProper hc 4 1 4 6 (by decide))
    (ne_all_eq_of_dProper hc 5 2 3 6 (by decide))
    (ne_all_eq_of_dProper hc 6 2 4 5 (by decide))

/-- `[Nontrivial]` separation witness between `d`-proper and strong vertex colorings on
`hyperflower 4 2 1`. -/
theorem exists_isDProper_not_isStrong_witness :
    (hyperflower 4 2 1).dProperChromNum 2 = 2 ∧ (hyperflower 4 2 1).strongChromNum = 4 ∧
      ∃ col : Fin 1 ⊕ (Fin 2 × Fin 3) → Fin 2,
        (hyperflower 4 2 1).IsDProperColoring 2 col ∧
        ¬ (hyperflower 4 2 1).IsStrongColoring col := by
  have hd := hyperflower_dProperChromNum (c := 4) (d := 2) (p := 2) (k := 1)
    (by decide) (by decide) (by decide) (by decide)
  have hs := hyperflower_strongChromNum (c := 4) (p := 2) (k := 1) (by decide) (by decide)
  obtain ⟨col, hcol, -⟩ :=
    hyperflower_dProperColorable_div (c := 4) (d := 2) (by decide) (by decide) 2 (k := 1)
      (by decide)
  refine ⟨hd, hs, col, hcol, fun hstr ↦ ?_⟩
  have hle : (hyperflower 4 2 1).strongChromNum ≤ ((2 : ℕ) : ℕ∞) :=
    StrongColorable.strongChromNum_le ⟨col, hstr⟩
  rw [hs] at hle; exact absurd (Nat.cast_le.mp hle) (by decide)

/-- `[Nontrivial]` separation witnesses for strong edge colorings versus vertex strong colorings and
between disjoint and intersecting edge families. -/
theorem exists_strongEdge_separation_witnesses :
    ((hyperflower 3 4 1).strongChromNum = 3 ∧ (hyperflower 3 4 1).strongEdgeChromNum = 4) ∧
      ((hyperflower 4 2 1).strongEdgeChromNum = 2 ∧ (hyperflower 4 2 1).strongChromNum = 4) ∧
      ((hyperflower 3 2 0).strongEdgeChromNum = 1 ∧
        (hyperflower 3 2 1).strongEdgeChromNum = 2) := by
  refine ⟨⟨hyperflower_strongChromNum (by decide) (by decide),
      hyperflower_strongEdgeChromNum (by decide) (by decide) (by decide)⟩,
    ⟨hyperflower_strongEdgeChromNum (by decide) (by decide) (by decide),
      hyperflower_strongChromNum (by decide) (by decide)⟩, ?_,
    hyperflower_strongEdgeChromNum (by decide) (by decide) (by decide)⟩
  refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (hyperflower 3 2 0).strongEdgeChromNum_pos)
  rw [← Nat.cast_one (R := ℕ∞), strongEdgeChromNum_le_iff]
  refine ⟨fun _ ↦ 0, fun e₁ he₁ e₂ he₂ _ hne ↦ ?_⟩
  obtain ⟨j₁, rfl⟩ := (hyperflower_edges 3 2 0).symm ▸ he₁
  obtain ⟨j₂, rfl⟩ := (hyperflower_edges 3 2 0).symm ▸ he₂
  have hjne : j₁ ≠ j₂ := fun h ↦
    hne (congrArg (fun j : Fin 2 ↦
      (hyperflowerEdgeFinset 3 2 0 j : Set (Fin 0 ⊕ (Fin 2 × Fin 3)))) h)
  rw [Set.disjoint_left]
  rintro (i | ⟨j, m⟩) h1 h2
  · exact Fin.elim0 i
  · have hj1 := (mem_hyperflowerEdgeFinset_inr 3 2 0 j₁ j m).mp (Finset.mem_coe.mp h1)
    have hj2 := (mem_hyperflowerEdgeFinset_inr 3 2 0 j₂ j m).mp (Finset.mem_coe.mp h2)
    exact hjne (hj1.symm.trans hj2)

end Witnesses

end OrientedHypergraph
