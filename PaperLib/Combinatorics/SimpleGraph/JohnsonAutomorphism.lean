module

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric

import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Automorphism Group of Johnson Graphs

This module proves the Ramras--Donovan (2011) / Ganesan (2018) classification of graph
automorphisms of finite Johnson graphs `SimpleGraph.johnsonGraph V k`:

1. **Self-complementation for `|V| = 2k`**: `SimpleGraph.johnsonGraphComplIsoSelf` packages set
   complementation `s ↦ sᶜ` as an automorphism of `johnsonGraph V k` whenever
   `Fintype.card V = 2 * k`.
2. **Star and co-star cliques**: `SimpleGraph.johnsonStarClique` (sets containing a fixed
   `(k - 1)`-subset) and `SimpleGraph.johnsonCoStarClique` (sets contained in a fixed
   `(k + 1)`-subset), their clique proofs and exact cardinalities, intersection laws, and
   `SimpleGraph.johnsonGraph_clique_subset_star_or_coStar` showing every clique of size at least
   `3` in `johnsonGraph V k` lies in a star or co-star clique.
3. **Ramras--Donovan classification and injectivity**:
   `SimpleGraph.johnsonGraph_aut_eq_iso_of_two_mul_ne` proves that for `1 ≤ k < Fintype.card V`
   with `Fintype.card V ≠ 2 * k`, every automorphism of `johnsonGraph V k` equals
   `johnsonGraphIso π k` for some permutation `π : Equiv.Perm V`;
   `SimpleGraph.johnsonGraph_aut_classification` includes the `Fintype.card V = 2 * k`
   complementation coset; and `SimpleGraph.johnsonGraphIso_injective` proves uniqueness of `π`.
4. **Concrete `[Nontrivial]` witnesses**: `johnsonGraphComplIsoSelf` on `Fin 4` (`k = 2`) is
   not induced by any vertex permutation, whereas every automorphism of `johnsonGraph (Fin 5) 2`
   is induced by a permutation of `Fin 5`.

## Main declarations

- `SimpleGraph.johnsonGraphComplIsoSelf`, `SimpleGraph.johnsonGraphComplIsoSelf_apply_val`,
  `SimpleGraph.johnsonGraphComplIsoSelf_symm_eq`
- `SimpleGraph.johnsonStarClique`, `SimpleGraph.johnsonStarClique_def`,
  `SimpleGraph.mem_johnsonStarClique`, `SimpleGraph.johnsonCoStarClique`,
  `SimpleGraph.johnsonCoStarClique_def`, `SimpleGraph.mem_johnsonCoStarClique`,
  `SimpleGraph.isClique_johnsonStarClique`, `SimpleGraph.isClique_johnsonCoStarClique`,
  `SimpleGraph.ncard_johnsonStarClique`, `SimpleGraph.ncard_johnsonCoStarClique`,
  `SimpleGraph.johnsonGraph_clique_subset_star_or_coStar`
- `SimpleGraph.johnsonGraphIso_injective`, `SimpleGraph.johnsonGraph_aut_eq_iso_of_two_mul_ne`,
  `SimpleGraph.johnsonGraph_aut_classification`
- `SimpleGraph.exists_johnsonGraph_aut_fin_four_two_not_induced`,
  `SimpleGraph.johnsonGraph_aut_fin_five_two`

## References

* Yuanming Luo, *Almost Every Graph Is Reconstructible from Its Token Graphs*, arXiv:2608.22094
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Self-Complementation Automorphism for `|V| = 2k` -/

section SelfCompl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `Fintype.card V = 2 * k`, set complementation `s ↦ sᶜ` defines a graph automorphism of
`johnsonGraph V k`. -/
def johnsonGraphComplIsoSelf {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    johnsonGraph V k ≃g johnsonGraph V k where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]; omega⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv s := Subtype.ext (compl_compl s.val)
  map_rel_iff' {s t} := by
    change (s.valᶜ ∩ t.valᶜ).card + 1 = k ↔ (s.val ∩ t.val).card + 1 = k
    have hcomp : s.valᶜ ∩ t.valᶜ = (s.val ∪ t.val)ᶜ := (Finset.compl_union s.val t.val).symm
    have hcard_c : (s.valᶜ ∩ t.valᶜ).card = Fintype.card V - (s.val ∪ t.val).card := by
      rw [hcomp, Finset.card_compl]
    have hcard_ui := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hcard_ui
    have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
    omega

/-- Value characterization of `SimpleGraph.johnsonGraphComplIsoSelf`. -/
@[simp, grind =]
theorem johnsonGraphComplIsoSelf_apply_val {k : ℕ} (hcard : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    (johnsonGraphComplIsoSelf hcard s).val = s.valᶜ := rfl

/-- `SimpleGraph.johnsonGraphComplIsoSelf` is an involution. -/
@[simp]
theorem johnsonGraphComplIsoSelf_symm_eq {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    (johnsonGraphComplIsoSelf hcard).symm = johnsonGraphComplIsoSelf hcard := rfl

end SelfCompl

/-! ### 2. Star and Co-Star Cliques in Johnson Graphs -/

section Cliques

variable {V : Type*}

/-- The star clique in `johnsonGraph V k` centered at a `(k - 1)`-subset `I`: all `k`-subsets of
`V` containing `I.1`. -/
def johnsonStarClique (V : Type*) (k : ℕ)
    (I : {I : Finset V // I.card = k - 1}) : Set {s : Finset V // s.card = k} :=
  {s | I.val ⊆ s.val}

/-- Definitional unfolding of `SimpleGraph.johnsonStarClique`. -/
theorem johnsonStarClique_def (V : Type*) (k : ℕ)
    (I : {I : Finset V // I.card = k - 1}) :
    johnsonStarClique V k I = {s | I.val ⊆ s.val} := rfl

/-- Membership characterization for `SimpleGraph.johnsonStarClique`. -/
@[simp, grind =]
theorem mem_johnsonStarClique {k : ℕ}
    {I : {I : Finset V // I.card = k - 1}} {s : {s : Finset V // s.card = k}} :
    s ∈ johnsonStarClique V k I ↔ I.val ⊆ s.val := Iff.rfl

/-- The co-star clique in `johnsonGraph V k` inside a `(k + 1)`-subset `U`: all `k`-subsets of
`U.1`. -/
def johnsonCoStarClique (V : Type*) (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) : Set {s : Finset V // s.card = k} :=
  {s | s.val ⊆ U.val}

/-- Definitional unfolding of `SimpleGraph.johnsonCoStarClique`. -/
theorem johnsonCoStarClique_def (V : Type*) (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) :
    johnsonCoStarClique V k U = {s | s.val ⊆ U.val} := rfl

/-- Membership characterization for `SimpleGraph.johnsonCoStarClique`. -/
@[simp, grind =]
theorem mem_johnsonCoStarClique {k : ℕ}
    {U : {U : Finset V // U.card = k + 1}} {s : {s : Finset V // s.card = k}} :
    s ∈ johnsonCoStarClique V k U ↔ s.val ⊆ U.val := Iff.rfl

/-- Every `johnsonStarClique V k I` is a clique in `johnsonGraph V k`. -/
theorem isClique_johnsonStarClique [DecidableEq V] {k : ℕ}
    (I : {I : Finset V // I.card = k - 1}) :
    (johnsonGraph V k).IsClique (johnsonStarClique V k I) := by
  intro s hs t ht hne
  rw [johnsonGraph_adj]
  have hsub : I.val ⊆ s.val ∩ t.val := Finset.subset_inter hs ht
  have hge : k - 1 ≤ (s.val ∩ t.val).card := I.property ▸ Finset.card_le_card hsub
  have hss : s.val ∩ t.val ⊂ s.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne <| Subtype.ext <|
      Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
          (by rw [s.property, t.property])⟩
  have hlt : (s.val ∩ t.val).card < k := (Finset.card_lt_card hss).trans_eq s.property
  omega

/-- Every `johnsonCoStarClique V k U` is a clique in `johnsonGraph V k`. -/
theorem isClique_johnsonCoStarClique [DecidableEq V] {k : ℕ}
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonGraph V k).IsClique (johnsonCoStarClique V k U) := by
  intro s hs t ht hne
  rw [johnsonGraph_adj_iff_card_union]
  have hsub : s.val ∪ t.val ⊆ U.val := Finset.union_subset hs ht
  have hle : (s.val ∪ t.val).card ≤ k + 1 := U.property ▸ Finset.card_le_card hsub
  have hss : s.val ⊂ s.val ∪ t.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun heq ↦ hne <| Subtype.ext <|
      (Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans heq.symm.subset) (by rw [s.property, t.property])).symm⟩
  have hlt : k < (s.val ∪ t.val).card := s.property.symm.trans_lt (Finset.card_lt_card hss)
  omega

/-- When `V` is finite and `1 ≤ k`, the star clique `johnsonStarClique V k I` has cardinality
`Fintype.card V - (k - 1)`. -/
theorem ncard_johnsonStarClique [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (I : {I : Finset V // I.card = k - 1}) :
    (johnsonStarClique V k I).ncard = Fintype.card V - (k - 1) := by
  classical
  let e : {s : {s : Finset V // s.card = k} // s ∈ johnsonStarClique V k I} ≃
      {x : V // x ∉ I.val} :=
    { toFun := fun ⟨s, hs⟩ ↦ by
        have hsdiff : (s.val \ I.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, s.property, I.property]; omega
        let h1 := Finset.card_eq_one.mp hsdiff
        exact ⟨h1.choose, by
          have hx : h1.choose ∈ ({h1.choose} : Finset V) := Finset.mem_singleton_self _
          rw [← h1.choose_spec] at hx
          exact (Finset.mem_sdiff.mp hx).2⟩
      invFun := fun x ↦ ⟨⟨insert x.val I.val, by
        rw [Finset.card_insert_of_notMem x.property, I.property]; omega⟩, Finset.subset_insert
            x.val I.val⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hsdiff : (s.val \ I.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, s.property, I.property]; omega
        have hx := (Finset.card_eq_one.mp hsdiff).choose_spec
        calc insert (Finset.card_eq_one.mp hsdiff).choose I.val
            = ({(Finset.card_eq_one.mp hsdiff).choose} : Finset V) ∪ I.val :=
              (Finset.singleton_union _ _).symm
          _ = s.val \ I.val ∪ I.val := by rw [← hx]
          _ = s.val := Finset.sdiff_union_of_subset hs
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have heq : insert x I.val \ I.val = {x} := by ext z; simp [hx]
        have hsdiff : (insert x I.val \ I.val).card = 1 := by rw [heq, Finset.card_singleton]
        have h1 := (Finset.card_eq_one.mp hsdiff).choose_spec
        exact Finset.singleton_injective (h1.symm.trans heq) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card]
  have hc : Fintype.card {x : V // x ∉ I.val} = #(I.valᶜ) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.val, Finset.mem_compl.mpr x.property⟩
        invFun := fun x ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hc, Finset.card_compl, I.property]

private lemma finite_johnsonCoStarClique (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonCoStarClique V k U).Finite := by
  classical
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.coe_injective.injOn
  refine (U.val.powersetCard k).finite_toSet.subset ?_
  rintro _ ⟨s, hs, rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨hs, s.property⟩

/-- The co-star clique `johnsonCoStarClique V k U` has cardinality `k + 1`. -/
theorem ncard_johnsonCoStarClique (k : ℕ)
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonCoStarClique V k U).ncard = k + 1 := by
  classical
  let e : {s : {s : Finset V // s.card = k} // s ∈ johnsonCoStarClique V k U} ≃
      {x : V // x ∈ U.val} :=
    { toFun := fun ⟨s, hs⟩ ↦ by
        have hsdiff : (U.val \ s.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, U.property, s.property]; omega
        let h1 := Finset.card_eq_one.mp hsdiff
        exact ⟨h1.choose, by
          have hx : h1.choose ∈ ({h1.choose} : Finset V) := Finset.mem_singleton_self _
          rw [← h1.choose_spec] at hx
          exact (Finset.mem_sdiff.mp hx).1⟩
      invFun := fun x ↦ ⟨⟨U.val.erase x.val, by
        rw [Finset.card_erase_of_mem x.property, U.property]; omega⟩, Finset.erase_subset x.val
            U.val⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hsdiff : (U.val \ s.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs, U.property, s.property]; omega
        have hx := (Finset.card_eq_one.mp hsdiff).choose_spec
        ext z
        simp only [Finset.mem_erase]
        constructor
        · intro ⟨hzne, hzU⟩
          by_contra hzs
          have hz_sdiff : z ∈ U.val \ s.val := Finset.mem_sdiff.mpr ⟨hzU, hzs⟩
          rw [hx, Finset.mem_singleton] at hz_sdiff
          exact hzne hz_sdiff
        · intro hzs
          refine ⟨fun hzeq ↦ ?_, hs hzs⟩
          have hmem : (Finset.card_eq_one.mp hsdiff).choose ∈
              ({(Finset.card_eq_one.mp hsdiff).choose} : Finset V) := Finset.mem_singleton_self _
          rw [← hx] at hmem
          exact (Finset.mem_sdiff.mp hmem).2 (hzeq ▸ hzs)
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have heq : U.val \ U.val.erase x = {x} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hzU, hz⟩; by_contra hne; exact hz ⟨hne, hzU⟩
          · rintro rfl; exact ⟨hx, fun h ↦ h.1 rfl⟩
        have hsdiff : (U.val \ U.val.erase x).card = 1 := by rw [heq, Finset.card_singleton]
        exact Finset.singleton_injective
          ((Finset.card_eq_one.mp hsdiff).choose_spec.symm.trans heq) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      U.property]

private lemma star_or_coStar_of_adj_pair [DecidableEq V] {k : ℕ}
    {A B X : {s : Finset V // s.card = k}} (hab : (johnsonGraph V k).Adj A B)
    (hxa : X = A ∨ (johnsonGraph V k).Adj A X) (hxb : X = B ∨ (johnsonGraph V k).Adj B X) :
    (A.val ∩ B.val ⊆ X.val) ∨ (X.val ⊆ A.val ∪ B.val) := by
  by_cases hI : A.val ∩ B.val ⊆ X.val
  · exact Or.inl hI
  · refine Or.inr ?_
    obtain ⟨z, hzI, hzX⟩ := Finset.not_subset.mp hI
    have hzA : z ∈ A.val := (Finset.mem_inter.mp hzI).1
    have hzB : z ∈ B.val := (Finset.mem_inter.mp hzI).2
    have hneA : X ≠ A := fun h ↦ hzX (h ▸ hzA)
    have hneB : X ≠ B := fun h ↦ hzX (h ▸ hzB)
    have hadjA : (johnsonGraph V k).Adj A X := hxa.resolve_left hneA
    have hadjB : (johnsonGraph V k).Adj B X := hxb.resolve_left hneB
    have hAX : A.val ∩ X.val ⊆ A.val.erase z := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hzw ↦ hzX (hzw ▸ (Finset.mem_inter.mp hw).2),
        (Finset.mem_inter.mp hw).1⟩
    have hBX : B.val ∩ X.val ⊆ B.val.erase z := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hzw ↦ hzX (hzw ▸ (Finset.mem_inter.mp hw).2),
        (Finset.mem_inter.mp hw).1⟩
    have hcA : (A.val ∩ X.val).card = (A.val.erase z).card := by
      rw [Finset.card_erase_of_mem hzA, A.property]
      have h1 := (johnsonGraph_adj k A X).mp hadjA
      omega
    have hcB : (B.val ∩ X.val).card = (B.val.erase z).card := by
      rw [Finset.card_erase_of_mem hzB, B.property]
      have h1 := (johnsonGraph_adj k B X).mp hadjB
      omega
    have heqA : A.val ∩ X.val = A.val.erase z := Finset.eq_of_subset_of_card_le hAX hcA.ge
    have heqB : B.val ∩ X.val = B.val.erase z := Finset.eq_of_subset_of_card_le hBX hcB.ge
    have hsub : (A.val ∪ B.val).erase z ⊆ X.val := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_union] at hw
      rcases hw.2 with hwA | hwB
      · exact (Finset.mem_inter.mp (heqA ▸ Finset.mem_erase.mpr ⟨hw.1, hwA⟩)).2
      · exact (Finset.mem_inter.mp (heqB ▸ Finset.mem_erase.mpr ⟨hw.1, hwB⟩)).2
    have hUcard : (A.val ∪ B.val).card = k + 1 :=
      (johnsonGraph_adj_iff_card_union k A B).mp hab
    have hzU : z ∈ A.val ∪ B.val := Finset.mem_union_left B.val hzA
    have heqU : (A.val ∪ B.val).erase z = X.val :=
      Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_erase_of_mem hzU, hUcard, X.property]; omega)
    rw [← heqU]
    exact Finset.erase_subset z (A.val ∪ B.val)

private lemma not_both_star_and_coStar_of_ne [DecidableEq V] {k : ℕ}
    {A B D : {s : Finset V // s.card = k}} (hab : (johnsonGraph V k).Adj A B)
    (hda : D ≠ A) (hdb : D ≠ B) :
    ¬ (A.val ∩ B.val ⊆ D.val ∧ D.val ⊆ A.val ∪ B.val) := by
  rintro ⟨hI, hU⟩
  have hIU : A.val ∩ B.val ⊆ A.val ∪ B.val :=
      Finset.inter_subset_left.trans Finset.subset_union_left
  have hUcard : (A.val ∪ B.val).card = k + 1 := (johnsonGraph_adj_iff_card_union k A B).mp hab
  have hIcard : (A.val ∩ B.val).card = k - 1 := by
    have := (johnsonGraph_adj k A B).mp hab; omega
  have hD_sdiff : (D.val \ (A.val ∩ B.val)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hI, D.property, hIcard]
    have h1 := (johnsonGraph_adj k A B).mp hab
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hD_sdiff
  have hw_mem : w ∈ D.val \ (A.val ∩ B.val) := hw ▸ Finset.mem_singleton_self w
  have hwU : w ∈ A.val ∪ B.val := hU (Finset.mem_sdiff.mp hw_mem).1
  have hD_eq : D.val = insert w (A.val ∩ B.val) := by
    have : D.val = D.val \ (A.val ∩ B.val) ∪ (A.val ∩ B.val) :=
        (Finset.sdiff_union_of_subset hI).symm
    rw [this, hw, Finset.singleton_union]
  have hA_sdiff : (A.val \ (A.val ∩ B.val)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, A.property, hIcard]
    have h1 := (johnsonGraph_adj k A B).mp hab
    omega
  have hB_sdiff : (B.val \ (A.val ∩ B.val)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, B.property, hIcard]
    have h1 := (johnsonGraph_adj k A B).mp hab
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA_sdiff
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB_sdiff
  have hA_eq : A.val = insert a (A.val ∩ B.val) := calc
    A.val = A.val \ (A.val ∩ B.val) ∪ (A.val ∩ B.val) :=
      (Finset.sdiff_union_of_subset Finset.inter_subset_left).symm
    _ = {a} ∪ (A.val ∩ B.val) := by rw [ha]
    _ = insert a (A.val ∩ B.val) := Finset.singleton_union a _
  have hB_eq : B.val = insert b (A.val ∩ B.val) := calc
    B.val = B.val \ (A.val ∩ B.val) ∪ (A.val ∩ B.val) :=
      (Finset.sdiff_union_of_subset Finset.inter_subset_right).symm
    _ = {b} ∪ (A.val ∩ B.val) := by rw [hb]
    _ = insert b (A.val ∩ B.val) := Finset.singleton_union b _
  rcases Finset.mem_union.mp hwU with hwA | hwB
  · have hwa : w ∈ A.val \ (A.val ∩ B.val) :=
      Finset.mem_sdiff.mpr ⟨hwA, (Finset.mem_sdiff.mp hw_mem).2⟩
    rw [ha, Finset.mem_singleton] at hwa
    exact hda (Subtype.ext (by rw [hD_eq, hwa]; exact hA_eq.symm))
  · have hwb : w ∈ B.val \ (A.val ∩ B.val) :=
      Finset.mem_sdiff.mpr ⟨hwB, (Finset.mem_sdiff.mp hw_mem).2⟩
    rw [hb, Finset.mem_singleton] at hwb
    exact hdb (Subtype.ext (by rw [hD_eq, hwb]; exact hB_eq.symm))

private lemma card_inter_lt_of_star_and_coStar_witness [DecidableEq V] {k : ℕ}
    {A B D X : {s : Finset V // s.card = k}} (hab : (johnsonGraph V k).Adj A B)
    (hID : A.val ∩ B.val ⊆ D.val) (hnUD : ¬ D.val ⊆ A.val ∪ B.val)
    (hUX : X.val ⊆ A.val ∪ B.val) (hnIX : ¬ A.val ∩ B.val ⊆ X.val) :
    ¬ (johnsonGraph V k).Adj D X := by
  obtain ⟨d, hdD, hdU⟩ := Finset.not_subset.mp hnUD
  obtain ⟨z, hzI, hzX⟩ := Finset.not_subset.mp hnIX
  have hk2 : 2 ≤ k := by
    have hpos : 0 < (A.val ∩ B.val).card := Finset.card_pos.mpr ⟨z, hzI⟩
    have := (johnsonGraph_adj k A B).mp hab
    omega
  have hDI_card : (D.val \ (A.val ∩ B.val)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hID, D.property,
      show (A.val ∩ B.val).card = k - 1 by have := (johnsonGraph_adj k A B).mp hab; omega]
    omega
  have hd_mem : d ∈ D.val \ (A.val ∩ B.val) :=
    Finset.mem_sdiff.mpr ⟨hdD, fun h ↦ hdU (Finset.inter_subset_left.trans
      Finset.subset_union_left h)⟩
  have hD_sdiff_eq : D.val \ (A.val ∩ B.val) = {d} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hDI_card
    have hwd : d = w := Finset.mem_singleton.mp (hw ▸ hd_mem)
    exact hwd ▸ hw
  have hD_eq : D.val = insert d (A.val ∩ B.val) := by
    have : D.val = D.val \ (A.val ∩ B.val) ∪ (A.val ∩ B.val) :=
        (Finset.sdiff_union_of_subset hID).symm
    rw [this, hD_sdiff_eq, Finset.singleton_union]
  have hsub : D.val ∩ X.val ⊆ (A.val ∩ B.val).erase z := by
    intro w hw
    rw [Finset.mem_inter, hD_eq, Finset.mem_insert] at hw
    rw [Finset.mem_erase]
    refine ⟨fun hzw ↦ hzX (hzw ▸ hw.2), ?_⟩
    rcases hw.1 with rfl | hwI
    · exact (hdU (hUX hw.2)).elim
    · exact hwI
  have hle : (D.val ∩ X.val).card ≤ k - 2 := by
    calc (D.val ∩ X.val).card ≤ ((A.val ∩ B.val).erase z).card := Finset.card_le_card hsub
      _ = (A.val ∩ B.val).card - 1 := Finset.card_erase_of_mem hzI
      _ = k - 2 := by have := (johnsonGraph_adj k A B).mp hab; omega
  intro h
  rw [johnsonGraph_adj] at h
  omega

/-- **Johnson clique classification**: any clique of cardinality at least `3` in `johnsonGraph V k`
is contained either in a star clique `johnsonStarClique V k I` or in a co-star clique
`johnsonCoStarClique V k U`. -/
theorem johnsonGraph_clique_subset_star_or_coStar [DecidableEq V] {k : ℕ}
    {C : Set {s : Finset V // s.card = k}} (hC : (johnsonGraph V k).IsClique C)
    (h3 : ∃ A ∈ C, ∃ B ∈ C, ∃ D ∈ C, A ≠ B ∧ A ≠ D ∧ B ≠ D) :
    (∃ I : {I : Finset V // I.card = k - 1}, C ⊆ johnsonStarClique V k I) ∨
      (∃ U : {U : Finset V // U.card = k + 1}, C ⊆ johnsonCoStarClique V k U) := by
  obtain ⟨A, hA, B, hB, D, hD, hab_ne, had_ne, hbd_ne⟩ := h3
  have hab : (johnsonGraph V k).Adj A B := hC hA hB hab_ne
  have hI_card : (A.val ∩ B.val).card = k - 1 := by
    have := (johnsonGraph_adj k A B).mp hab; omega
  have hU_card : (A.val ∪ B.val).card = k + 1 := (johnsonGraph_adj_iff_card_union k A B).mp hab
  have hD_cases := star_or_coStar_of_adj_pair hab
    (if h : D = A then Or.inl h else Or.inr (hC hA hD (Ne.symm h)))
    (if h : D = B then Or.inl h else Or.inr (hC hB hD (Ne.symm h)))
  have hnb := not_both_star_and_coStar_of_ne hab had_ne.symm hbd_ne.symm
  rcases hD_cases with hID | hUD
  · refine Or.inl ⟨⟨A.val ∩ B.val, hI_card⟩, fun X hX ↦ ?_⟩
    rw [mem_johnsonStarClique]
    rcases star_or_coStar_of_adj_pair hab
        (if h : X = A then Or.inl h else Or.inr (hC hA hX (Ne.symm h)))
        (if h : X = B then Or.inl h else Or.inr (hC hB hX (Ne.symm h))) with hIX | hUX
    · exact hIX
    · by_contra hnIX
      have hneXD : D ≠ X := fun heq ↦ hnIX (heq ▸ hID)
      exact card_inter_lt_of_star_and_coStar_witness hab hID (fun h ↦ hnb ⟨hID, h⟩) hUX hnIX
        (hC hD hX hneXD)
  · refine Or.inr ⟨⟨A.val ∪ B.val, hU_card⟩, fun X hX ↦ ?_⟩
    rw [mem_johnsonCoStarClique]
    rcases star_or_coStar_of_adj_pair hab
        (if h : X = A then Or.inl h else Or.inr (hC hA hX (Ne.symm h)))
        (if h : X = B then Or.inl h else Or.inr (hC hB hX (Ne.symm h))) with hIX | hUX
    · by_contra hnUX
      have hnID : ¬ A.val ∩ B.val ⊆ D.val := fun h ↦ hnb ⟨h, hUD⟩
      have hneXD : X ≠ D := fun heq ↦ hnUX (heq ▸ hUD)
      exact card_inter_lt_of_star_and_coStar_witness hab hIX hnUX hUD hnID (hC hX hD hneXD)
    · exact hUX

private lemma starClique_inter_ncard_eq_one_iff [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card V) (I₁ I₂ : {I : Finset V // I.card = k - 1}) :
    (johnsonStarClique V k I₁ ∩ johnsonStarClique V k I₂).ncard = 1 ↔
      (johnsonGraph V (k - 1)).Adj I₁ I₂ := by
  constructor
  · intro hcard
    obtain ⟨s, hs⟩ :=
      (Set.ncard_pos (Set.toFinite (johnsonStarClique V k I₁ ∩ johnsonStarClique V k I₂))).mp
        (hcard ▸ Nat.zero_lt_one)
    have hs1 : I₁.val ⊆ s.val := hs.1
    have hs2 : I₂.val ⊆ s.val := hs.2
    have hsub : I₁.val ∪ I₂.val ⊆ s.val := Finset.union_subset hs1 hs2
    have hle : (I₁.val ∪ I₂.val).card ≤ k := (Finset.card_le_card hsub).trans_eq s.property
    have hne : I₁ ≠ I₂ := by
      rintro rfl
      rw [Set.inter_self, ncard_johnsonStarClique (by omega) I₁] at hcard
      omega
    have hlt : k - 1 < (I₁.val ∪ I₂.val).card := by
      have hss : I₁.val ⊂ I₁.val ∪ I₂.val := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq ↦ hne <| Subtype.ext <|
          (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans heq.symm.subset)
            (by rw [I₁.property, I₂.property])).symm⟩
      simpa [I₁.property] using Finset.card_lt_card hss
    have heq : (I₁.val ∪ I₂.val).card = k := by omega
    rw [johnsonGraph_adj_iff_card_union]
    omega
  · intro hadj
    have hU : (I₁.val ∪ I₂.val).card = k := by
      have := (johnsonGraph_adj_iff_card_union (k - 1) I₁ I₂).mp hadj
      omega
    let s₀ : {s : Finset V // s.card = k} := ⟨I₁.val ∪ I₂.val, hU⟩
    have hinter : johnsonStarClique V k I₁ ∩ johnsonStarClique V k I₂ = {s₀} := by
      ext s
      simp only [Set.mem_inter_iff, mem_johnsonStarClique, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2)
          (by rw [hU, s.property])).symm
      · rintro rfl
        exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    rw [hinter, Set.ncard_singleton]

private lemma starClique_inter_coStarClique_ncard_ne_one {k : ℕ}
    (hk : 1 ≤ k) (I : {I : Finset V // I.card = k - 1})
    (U : {U : Finset V // U.card = k + 1}) :
    (johnsonStarClique V k I ∩ johnsonCoStarClique V k U).ncard ≠ 1 := by
  classical
  by_cases hsub : I.val ⊆ U.val
  · have hdiff : (U.val \ I.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, U.property, I.property]; omega
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hdiff
    have haU : a ∈ U.val := (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self a {b})).1
    have haI : a ∉ I.val := (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self a {b})).2
    have hbU : b ∈ U.val :=
      (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hbI : b ∉ I.val :=
      (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    let s₁ : {s : Finset V // s.card = k} :=
      ⟨insert a I.val, by rw [Finset.card_insert_of_notMem haI, I.property]; omega⟩
    let s₂ : {s : Finset V // s.card = k} :=
      ⟨insert b I.val, by rw [Finset.card_insert_of_notMem hbI, I.property]; omega⟩
    have hne : s₁ ≠ s₂ := fun h ↦ by
      have ha1 : a ∈ s₁.val := Finset.mem_insert_self a I.val
      rw [h] at ha1
      rcases Finset.mem_insert.mp ha1 with rfl | haI'
      · exact hab rfl
      · exact haI haI'
    have hs1 : s₁ ∈ johnsonStarClique V k I ∩ johnsonCoStarClique V k U :=
      ⟨Finset.subset_insert a I.val, Finset.insert_subset haU hsub⟩
    have hs2 : s₂ ∈ johnsonStarClique V k I ∩ johnsonCoStarClique V k U :=
      ⟨Finset.subset_insert b I.val, Finset.insert_subset hbU hsub⟩
    have hsub2 : ({s₁, s₂} : Set {s : Finset V // s.card = k}) ⊆
        johnsonStarClique V k I ∩ johnsonCoStarClique V k U := by
      rintro x (rfl | rfl) <;> assumption
    have hge2 : 2 ≤ (johnsonStarClique V k I ∩ johnsonCoStarClique V k U).ncard := by
      calc 2 = ({s₁, s₂} : Set {s : Finset V // s.card = k}).ncard := Set.ncard_pair hne |>.symm
        _ ≤ _ :=
          Set.ncard_le_ncard hsub2 ((finite_johnsonCoStarClique k U).subset Set.inter_subset_right)
    omega
  · have hempty : johnsonStarClique V k I ∩ johnsonCoStarClique V k U = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, mem_johnsonStarClique, mem_johnsonCoStarClique,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hsub (h1.trans h2)
    rw [hempty, Set.ncard_empty]
    omega

private lemma not_starClique_subset_coStarClique [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (I : {I : Finset V // I.card = k - 1}) (U : {U : Finset V // U.card = k + 1}) :
    ¬ (johnsonStarClique V k I ⊆ johnsonCoStarClique V k U) := by
  classical
  intro hsub
  have hcomp : 3 ≤ (I.valᶜ).card := by rw [Finset.card_compl, I.property]; omega
  obtain ⟨T, hTsub, hTcard⟩ := (I.valᶜ).exists_subset_card_eq hcomp
  have hdisj : Disjoint T I.val := Finset.disjoint_left.mpr fun x hxT hxI ↦
    Finset.mem_compl.mp (hTsub hxT) hxI
  have hTU : T ⊆ U.val := by
    intro x hxT
    have hxI : x ∉ I.val := Finset.disjoint_left.mp hdisj hxT
    let s : {s : Finset V // s.card = k} :=
      ⟨insert x I.val, by rw [Finset.card_insert_of_notMem hxI, I.property]; omega⟩
    have hs : s ∈ johnsonStarClique V k I := Finset.subset_insert x I.val
    exact (hsub hs) (Finset.mem_insert_self x I.val)
  have hIU : I.val ⊆ U.val := by
    obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hxI : x ∉ I.val := Finset.disjoint_left.mp hdisj hxT
    let s : {s : Finset V // s.card = k} :=
      ⟨insert x I.val, by rw [Finset.card_insert_of_notMem hxI, I.property]; omega⟩
    have hs : s ∈ johnsonStarClique V k I := Finset.subset_insert x I.val
    exact (Finset.subset_insert x I.val).trans (hsub hs)
  have hle := Finset.card_le_card (Finset.union_subset hTU hIU)
  rw [Finset.card_union_of_disjoint hdisj, hTcard, I.property, U.property] at hle
  omega

private lemma not_coStarClique_subset_starClique {k : ℕ} (hk : 2 ≤ k)
    (U : {U : Finset V // U.card = k + 1}) (I : {I : Finset V // I.card = k - 1}) :
    ¬ (johnsonCoStarClique V k U ⊆ johnsonStarClique V k I) := by
  classical
  intro hsub
  obtain ⟨T, hTU, hTcard⟩ :=
      U.val.exists_subset_card_eq (by rw [U.property]; omega : 3 ≤ U.val.card)
  have hIT : ∀ x ∈ T, I.val ⊆ U.val.erase x := fun x hxT ↦ by
    have hxU : x ∈ U.val := hTU hxT
    let s : {s : Finset V // s.card = k} :=
      ⟨U.val.erase x, by rw [Finset.card_erase_of_mem hxU, U.property]; omega⟩
    have hs : s ∈ johnsonCoStarClique V k U := Finset.erase_subset x U.val
    exact hsub hs
  have hsub' : I.val ⊆ U.val \ T := fun y hyI ↦ Finset.mem_sdiff.mpr
    ⟨Finset.erase_subset _ _ (hIT _ (Finset.card_pos.mp (by omega : 0 < T.card)).choose_spec hyI),
      fun hyT ↦ (Finset.mem_erase.mp (hIT y hyT hyI)).1 rfl⟩
  have hle := Finset.card_le_card hsub'
  rw [Finset.card_sdiff_of_subset hTU, U.property, hTcard, I.property] at hle
  omega

private lemma starClique_eq_starClique_of_subset {k : ℕ}
    (I₁ I₂ : {I : Finset V // I.card = k - 1})
    (h : johnsonStarClique V k I₁ ⊆ johnsonStarClique V k I₂)
    (h2 : ∃ s₁ ∈ johnsonStarClique V k I₁, ∃ s₂ ∈ johnsonStarClique V k I₁, s₁ ≠ s₂) :
    I₁ = I₂ := by
  classical
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := h2
  have hI1 : I₁.val ⊆ s₁.val ∩ s₂.val := Finset.subset_inter hs₁ hs₂
  have hI2 : I₂.val ⊆ s₁.val ∩ s₂.val := Finset.subset_inter (h hs₁) (h hs₂)
  have hss : s₁.val ∩ s₂.val ⊂ s₁.val := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne <| Subtype.ext <|
      Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
          (by rw [s₁.property, s₂.property])⟩
  have hlt : (s₁.val ∩ s₂.val).card < k := (Finset.card_lt_card hss).trans_eq s₁.property
  have heq1 : I₁.val = s₁.val ∩ s₂.val :=
    Finset.eq_of_subset_of_card_le hI1 (by rw [I₁.property]; omega)
  have heq2 : I₂.val = s₁.val ∩ s₂.val :=
    Finset.eq_of_subset_of_card_le hI2 (by rw [I₂.property]; omega)
  exact Subtype.ext (heq1.trans heq2.symm)

private lemma exists_pair_mem_starClique [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card V) (I : {I : Finset V // I.card = k - 1}) :
    ∃ s₁ ∈ johnsonStarClique V k I, ∃ s₂ ∈ johnsonStarClique V k I, s₁ ≠ s₂ := by
  classical
  have h2 : 2 ≤ (johnsonStarClique V k I).ncard := by
    rw [ncard_johnsonStarClique hk]; omega
  exact (Set.one_lt_ncard (Set.toFinite (johnsonStarClique V k I))).mp (by omega)

private lemma exists_three_mem_starClique [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V) (I : {I : Finset V // I.card = k - 1}) :
    ∃ A ∈ johnsonStarClique V k I, ∃ B ∈ johnsonStarClique V k I,
      ∃ D ∈ johnsonStarClique V k I, A ≠ B ∧ A ≠ D ∧ B ≠ D := by
  classical
  have h3 : 3 ≤ (I.valᶜ).card := by rw [Finset.card_compl, I.property]; omega
  obtain ⟨T, hTc, hT3⟩ := (I.valᶜ).exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
  have ha : a ∉ I.val := Finset.mem_compl.mp (hTc (Finset.mem_insert_self a _))
  have hb : b ∉ I.val :=
    Finset.mem_compl.mp (hTc (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)))
  have hc : c ∉ I.val := Finset.mem_compl.mp
    (hTc (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))))
  refine ⟨⟨insert a I.val, by rw [Finset.card_insert_of_notMem ha, I.property]; omega⟩,
    Finset.subset_insert _ _,
    ⟨insert b I.val, by rw [Finset.card_insert_of_notMem hb, I.property]; omega⟩,
    Finset.subset_insert _ _,
    ⟨insert c I.val, by rw [Finset.card_insert_of_notMem hc, I.property]; omega⟩,
    Finset.subset_insert _ _, ?_, ?_, ?_⟩
  · intro h; exact hab (by
      have ha' : a ∈ insert b I.val :=
        (congrArg (fun t : {s : Finset V // s.card = k} ↦ a ∈ t.val) h).mp
          (Finset.mem_insert_self a I.val)
      rcases Finset.mem_insert.mp ha' with rfl | haI
      · rfl
      · exact (ha haI).elim)
  · intro h; exact hac (by
      have ha' : a ∈ insert c I.val :=
        (congrArg (fun t : {s : Finset V // s.card = k} ↦ a ∈ t.val) h).mp
          (Finset.mem_insert_self a I.val)
      rcases Finset.mem_insert.mp ha' with rfl | haI
      · rfl
      · exact (ha haI).elim)
  · intro h; exact hbc (by
      have hb' : b ∈ insert c I.val :=
        (congrArg (fun t : {s : Finset V // s.card = k} ↦ b ∈ t.val) h).mp
          (Finset.mem_insert_self b I.val)
      rcases Finset.mem_insert.mp hb' with rfl | hbI
      · rfl
      · exact (hb hbI).elim)

private lemma image_starClique_eq_star_or_coStar [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (α : johnsonGraph V k ≃g johnsonGraph V k) (I : {I : Finset V // I.card = k - 1}) :
    (∃ I' : {I : Finset V // I.card = k - 1},
      α '' johnsonStarClique V k I = johnsonStarClique V k I') ∨
      (∃ U' : {U : Finset V // U.card = k + 1},
        α '' johnsonStarClique V k I = johnsonCoStarClique V k U') := by
  have hclq : (johnsonGraph V k).IsClique (α '' johnsonStarClique V k I) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    exact α.map_rel_iff.mpr (isClique_johnsonStarClique I hs ht (fun h ↦ hne (congrArg α h)))
  obtain ⟨A, hA, B, hB, D, hD, hab, had, hbd⟩ := exists_three_mem_starClique hk hkn I
  have h3 : ∃ A' ∈ α '' johnsonStarClique V k I, ∃ B' ∈ α '' johnsonStarClique V k I,
      ∃ D' ∈ α '' johnsonStarClique V k I, A' ≠ B' ∧ A' ≠ D' ∧ B' ≠ D' :=
    ⟨α A, ⟨A, hA, rfl⟩, α B, ⟨B, hB, rfl⟩, α D, ⟨D, hD, rfl⟩,
      fun h ↦ hab (α.injective h), fun h ↦ had (α.injective h), fun h ↦ hbd (α.injective h)⟩
  rcases johnsonGraph_clique_subset_star_or_coStar hclq h3 with ⟨I', hsub⟩ | ⟨U', hsub⟩
  · refine Or.inl ⟨I', Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)⟩
    rw [Set.ncard_image_of_injective _ α.injective, ncard_johnsonStarClique (by omega),
      ncard_johnsonStarClique (by omega)]
  · have hle : (α '' johnsonStarClique V k I).ncard ≤ (johnsonCoStarClique V k U').ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ α.injective, ncard_johnsonStarClique (by omega),
      ncard_johnsonCoStarClique] at hle
    have heq_nc : (johnsonCoStarClique V k U').ncard ≤ (α '' johnsonStarClique V k I).ncard := by
      rw [Set.ncard_image_of_injective _ α.injective, ncard_johnsonStarClique (by omega),
        ncard_johnsonCoStarClique]
      omega
    exact Or.inr ⟨U', Set.eq_of_subset_of_ncard_le hsub heq_nc (Set.toFinite _)⟩

private lemma compl_image_coStarClique [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k) (U : {U : Finset V // U.card = k + 1}) :
    (johnsonGraphComplIsoSelf hcard) '' johnsonCoStarClique V k U =
      johnsonStarClique V k ⟨U.valᶜ, by rw [Finset.card_compl, U.property]; omega⟩ := by
  ext s
  simp only [Set.mem_image, mem_johnsonCoStarClique, mem_johnsonStarClique]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact Finset.compl_subset_compl.mpr ht
  · intro hs
    refine ⟨johnsonGraphComplIsoSelf hcard s, ?_, ?_⟩
    · simp only [johnsonGraphComplIsoSelf_apply_val]
      calc s.valᶜ ⊆ U.valᶜᶜ := Finset.compl_subset_compl.mpr hs
        _ = U.val := compl_compl U.val
    · ext x; simp

end Cliques

/-! ### 3. Ramras--Donovan Classification and Injectivity -/

section Classification

private lemma johnsonGraph_aut_one {V : Type*} [DecidableEq V]
    (α : johnsonGraph V 1 ≃g johnsonGraph V 1) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π 1 := by
  let single (v : V) : {s : Finset V // s.card = 1} := ⟨{v}, Finset.card_singleton v⟩
  let f (v : V) : V := (Finset.card_eq_one.mp (α (single v)).property).choose
  let g (v : V) : V := (Finset.card_eq_one.mp (α.symm (single v)).property).choose
  have hf (v : V) : (α (single v)).val = {f v} :=
    (Finset.card_eq_one.mp (α (single v)).property).choose_spec
  have hg (v : V) : (α.symm (single v)).val = {g v} :=
    (Finset.card_eq_one.mp (α.symm (single v)).property).choose_spec
  let π : Equiv.Perm V :=
    { toFun := f
      invFun := g
      left_inv := fun v ↦ by
        have h1 : α (single v) = single (f v) := Subtype.ext (hf v)
        have h2 : single v = α.symm (single (f v)) := by
          rw [← h1, RelIso.symm_apply_apply]
        exact Finset.singleton_injective ((congrArg Subtype.val h2).trans (hg (f v))).symm
      right_inv := fun v ↦ by
        have h1 : α.symm (single v) = single (g v) := Subtype.ext (hg v)
        have h2 : single v = α (single (g v)) := by
          rw [← h1, RelIso.apply_symm_apply]
        exact Finset.singleton_injective ((congrArg Subtype.val h2).trans (hf (g v))).symm }
  refine ⟨π, ?_⟩
  ext s x
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.property
  have hs : s = single v := Subtype.ext hv
  rw [hs, hf v, johnsonGraphIso_apply_val]
  simp [single, π]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Uniqueness of induced permutation**: for `1 ≤ k < Fintype.card V`, the map
`π ↦ johnsonGraphIso π k` from `Equiv.Perm V` to `johnsonGraph V k ≃g johnsonGraph V k` is
injective. -/
theorem johnsonGraphIso_injective {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    Function.Injective (fun π : Equiv.Perm V ↦ johnsonGraphIso π k) := by
  intro π₁ π₂ heq
  ext v
  by_contra hne
  have hle : k - 1 ≤ ((Finset.univ.erase v).erase (π₂⁻¹ (π₁ v))).card := by
    have h1 : (Finset.univ.erase v).card = Fintype.card V - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ v)
    by_cases he : π₂⁻¹ (π₁ v) ∈ Finset.univ.erase v
    · rw [Finset.card_erase_of_mem he, h1]; omega
    · rw [Finset.erase_eq_of_notMem he, h1]; omega
  obtain ⟨R, hRsub, hRcard⟩ := ((Finset.univ.erase v).erase (π₂⁻¹ (π₁ v))).exists_subset_card_eq hle
  have hvR : v ∉ R := fun hv ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hRsub hv)).2).1 rfl
  let s : {s : Finset V // s.card = k} :=
    ⟨insert v R, by rw [Finset.card_insert_of_notMem hvR, hRcard]; omega⟩
  have h12 : (johnsonGraphIso π₁ k s).val = (johnsonGraphIso π₂ k s).val :=
    congrArg (fun f : johnsonGraph V k ≃g johnsonGraph V k ↦ (f s).val) heq
  have hv1 : π₁ v ∈ (johnsonGraphIso π₁ k s).val := by
    rw [johnsonGraphIso_apply_val, Finset.mem_map]
    exact ⟨v, Finset.mem_insert_self v R, rfl⟩
  rw [h12, johnsonGraphIso_apply_val, Finset.mem_map] at hv1
  obtain ⟨w, hw, hw_eq⟩ := hv1
  rcases Finset.mem_insert.mp hw with rfl | hwR
  · exact hne (by simpa using hw_eq.symm)
  · have hw_ne : w ≠ π₂⁻¹ (π₁ v) := (Finset.mem_erase.mp (hRsub hwR)).1
    apply hw_ne
    apply π₂.injective
    rw [Equiv.Perm.inv_def, π₂.apply_symm_apply]
    exact hw_eq

private lemma johnsonGraph_aut_of_all_star {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ Fintype.card V)
    (ih : ∀ β : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1),
      ∃ π : Equiv.Perm V, β = johnsonGraphIso π (k - 1))
    (α : johnsonGraph V k ≃g johnsonGraph V k)
    (hstar : ∀ I : {I : Finset V // I.card = k - 1},
      ∃ I' : {I : Finset V // I.card = k - 1},
        α '' johnsonStarClique V k I = johnsonStarClique V k I')
    (hstar_inv : ∀ I' : {I : Finset V // I.card = k - 1},
      ∃ I : {I : Finset V // I.card = k - 1},
        α.symm '' johnsonStarClique V k I' = johnsonStarClique V k I) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π k := by
  let f : {I : Finset V // I.card = k - 1} → {I : Finset V // I.card = k - 1} :=
    fun I ↦ (hstar I).choose
  let g : {I : Finset V // I.card = k - 1} → {I : Finset V // I.card = k - 1} :=
    fun I' ↦ (hstar_inv I').choose
  have hf_spec : ∀ I, α '' johnsonStarClique V k I = johnsonStarClique V k (f I) :=
    fun I ↦ (hstar I).choose_spec
  have hg_spec : ∀ I', α.symm '' johnsonStarClique V k I' = johnsonStarClique V k (g I') :=
    fun I' ↦ (hstar_inv I').choose_spec
  have hgf : ∀ I, g (f I) = I := fun I ↦ by
    have heq : johnsonStarClique V k (g (f I)) = johnsonStarClique V k I := by
      rw [← hg_spec, ← hf_spec, Set.image_image]
      simp
    exact (starClique_eq_starClique_of_subset _ _ heq.subset
      (exists_pair_mem_starClique (by omega) (by omega) _))
  have hfg : ∀ I', f (g I') = I' := fun I' ↦ by
    have heq : johnsonStarClique V k (f (g I')) = johnsonStarClique V k I' := by
      rw [← hf_spec, ← hg_spec, Set.image_image]
      simp
    exact (starClique_eq_starClique_of_subset _ _ heq.subset
      (exists_pair_mem_starClique (by omega) (by omega) _))
  let β : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1) :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_rel_iff' := fun {I₁ I₂} ↦ by
        change (johnsonGraph V (k - 1)).Adj (f I₁) (f I₂) ↔ (johnsonGraph V (k - 1)).Adj I₁ I₂
        rw [← starClique_inter_ncard_eq_one_iff hk (by omega),
          ← starClique_inter_ncard_eq_one_iff hk (by omega),
          ← hf_spec I₁, ← hf_spec I₂, ← Set.image_inter α.injective,
          Set.ncard_image_of_injective _ α.injective] }
  obtain ⟨π, hπ⟩ := ih β
  refine ⟨π, ?_⟩
  ext s
  suffices hsub : s.val.map π.toEmbedding ⊆ (α s).val by
    have heq := Finset.eq_of_subset_of_card_le hsub (by simp [s.property, (α s).property])
    exact (Finset.ext_iff.mp heq.symm) _
  intro y hy
  rw [Finset.mem_map] at hy
  obtain ⟨x, hxs, rfl⟩ := hy
  have hge2 : 2 ≤ s.val.card := by rw [s.property]; exact hk
  obtain ⟨a, has, b, hbs, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.val.card)
  let c := if x = a then b else a
  have hcs : c ∈ s.val := by dsimp [c]; split_ifs <;> assumption
  have hcx : c ≠ x := by
    dsimp [c]
    split_ifs with h
    · exact fun hb ↦ hab (hb.trans h).symm
    · exact Ne.symm h
  let I : {I : Finset V // I.card = k - 1} :=
    ⟨s.val.erase c, by rw [Finset.card_erase_of_mem hcs, s.property]⟩
  have hxI : x ∈ I.val := Finset.mem_erase.mpr ⟨hcx.symm, hxs⟩
  have hsI : s ∈ johnsonStarClique V k I := Finset.erase_subset c s.val
  have hasI : α s ∈ johnsonStarClique V k (f I) := by
    rw [← hf_spec I]; exact ⟨s, hsI, rfl⟩
  have hfI : (f I).val = I.val.map π.toEmbedding := by
    have := congrArg (fun φ : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1) ↦ (φ I).val) hπ
    simpa [β, johnsonGraphIso_apply_val] using this
  rw [mem_johnsonStarClique, hfI] at hasI
  exact hasI (Finset.mem_map_of_mem _ hxI)

private lemma johnsonGraph_aut_two_mul_lt {k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < Fintype.card V)
    (ih : ∀ β : johnsonGraph V (k - 1) ≃g johnsonGraph V (k - 1),
      ∃ π : Equiv.Perm V, β = johnsonGraphIso π (k - 1))
    (α : johnsonGraph V k ≃g johnsonGraph V k) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π k := by
  have hstar : ∀ (γ : johnsonGraph V k ≃g johnsonGraph V k)
      (I : {I : Finset V // I.card = k - 1}),
      ∃ I' : {I : Finset V // I.card = k - 1},
        γ '' johnsonStarClique V k I = johnsonStarClique V k I' := fun γ I ↦ by
    rcases image_starClique_eq_star_or_coStar hk hkn.le γ I with ⟨I', hI'⟩ | ⟨U', hU'⟩
    · exact ⟨I', hI'⟩
    · have hcard := congrArg Set.ncard hU'
      rw [Set.ncard_image_of_injective _ γ.injective, ncard_johnsonStarClique (by omega),
        ncard_johnsonCoStarClique] at hcard
      omega
  exact johnsonGraph_aut_of_all_star hk hkn.le ih α (hstar α) (hstar α.symm)

private lemma walk_star_of_star {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card V = 2 * k) (α : johnsonGraph V k ≃g johnsonGraph V k)
    {I J : {I : Finset V // I.card = k - 1}} (w : (johnsonGraph V (k - 1)).Walk I J)
    (hI : ∃ I', α '' johnsonStarClique V k I = johnsonStarClique V k I') :
    ∃ J', α '' johnsonStarClique V k J = johnsonStarClique V k J' := by
  induction w with
  | nil => exact hI
  | @cons A B C hab _ ih =>
    apply ih
    obtain ⟨A', hA'⟩ := hI
    rcases image_starClique_eq_star_or_coStar hk hcard.ge α B with ⟨B', hB'⟩ | ⟨U', hU'⟩
    · exact ⟨B', hB'⟩
    · exfalso
      have hnc1 : (johnsonStarClique V k A ∩ johnsonStarClique V k B).ncard = 1 :=
        (starClique_inter_ncard_eq_one_iff hk (by omega) A B).mpr hab
      have hnc2 : (johnsonStarClique V k A' ∩ johnsonCoStarClique V k U').ncard = 1 := by
        rw [← hA', ← hU', ← Set.image_inter α.injective,
          Set.ncard_image_of_injective _ α.injective, hnc1]
      exact starClique_inter_coStarClique_ncard_ne_one (by omega) A' U' hnc2

private lemma johnsonGraph_aut_le_half_aux :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ Fintype.card V → ∀ α : johnsonGraph V k ≃g johnsonGraph V k,
      (∃ π : Equiv.Perm V, α = johnsonGraphIso π k) ∨
        (∃ h : Fintype.card V = 2 * k, ∃ π : Equiv.Perm V,
          α = (johnsonGraphIso π k).trans (johnsonGraphComplIsoSelf h))
  | 0, hk, _, _ => by omega
  | 1, _, _, α => Or.inl (johnsonGraph_aut_one α)
  | k + 2, _, hkn, α => by
    have ih : ∀ β : johnsonGraph V (k + 1) ≃g johnsonGraph V (k + 1),
        ∃ π : Equiv.Perm V, β = johnsonGraphIso π (k + 1) := fun β ↦ by
      rcases johnsonGraph_aut_le_half_aux (k + 1) (by omega) (by omega) β with
        h | ⟨hbad, _⟩
      · exact h
      · omega
    rcases lt_or_eq_of_le hkn with hlt | heq
    · exact Or.inl (johnsonGraph_aut_two_mul_lt (by omega) hlt ih α)
    · have hconn : (johnsonGraph V (k + 1)).Connected :=
        connected_johnsonGraph (by omega : k + 1 ≤ Fintype.card V)
      have hI0_le : k + 1 ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      obtain ⟨I0_set, -, hI0_card⟩ := (Finset.univ : Finset V).exists_subset_card_eq hI0_le
      let I0 : {I : Finset V // I.card = k + 1} := ⟨I0_set, hI0_card⟩
      have hstar_of_seed : ∀ (γ : johnsonGraph V (k + 2) ≃g johnsonGraph V (k + 2)),
          (∃ I0', γ '' johnsonStarClique V (k + 2) I0 = johnsonStarClique V (k + 2) I0') →
          (∃ π : Equiv.Perm V, γ = johnsonGraphIso π (k + 2)) := fun γ h0 ↦ by
        have hst : ∀ I, ∃ I', γ '' johnsonStarClique V (k + 2) I = johnsonStarClique V (k + 2) I' :=
          fun I ↦ walk_star_of_star (by omega) heq.symm γ
            (preconnected_johnsonGraph V (k + 1) I0 I).some h0
        have hst_inv : ∀ I',
            ∃ I, γ.symm '' johnsonStarClique V (k + 2) I' = johnsonStarClique V (k + 2) I :=
          fun I' ↦ by
            obtain ⟨I0', hI0'⟩ := h0
            have h0_inv : γ.symm '' johnsonStarClique V (k + 2) I0' =
                johnsonStarClique V (k + 2) I0 := by
              rw [← hI0', Set.image_image]
              simp
            exact walk_star_of_star (by omega) heq.symm γ.symm
              (preconnected_johnsonGraph V (k + 1) I0' I').some ⟨I0, h0_inv⟩
        exact johnsonGraph_aut_of_all_star (by omega) hkn ih γ hst hst_inv
      rcases image_starClique_eq_star_or_coStar (by omega) hkn α I0 with hstar0 | ⟨U0', hco0⟩
      · exact Or.inl (hstar_of_seed α hstar0)
      · refine Or.inr ⟨heq.symm, ?_⟩
        let β : johnsonGraph V (k + 2) ≃g johnsonGraph V (k + 2) :=
          α.trans (johnsonGraphComplIsoSelf heq.symm)
        have hβ0 : β '' johnsonStarClique V (k + 2) I0 =
            johnsonStarClique V (k + 2)
              ⟨U0'.valᶜ, by rw [Finset.card_compl, U0'.property, heq.symm]; omega⟩ := by
          have hcomp : β '' johnsonStarClique V (k + 2) I0 =
              (johnsonGraphComplIsoSelf heq.symm) '' (α '' johnsonStarClique V (k + 2) I0) := by
            ext t
            constructor
            · rintro ⟨s, hs, rfl⟩; exact ⟨α s, ⟨s, hs, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
          rw [hcomp, hco0, compl_image_coStarClique]
        obtain ⟨π, hπ⟩ := hstar_of_seed β ⟨_, hβ0⟩
        refine ⟨π, ?_⟩
        ext s x
        have hβs : (β s).val = (johnsonGraphIso π (k + 2) s).val :=
          congrArg (fun φ : johnsonGraph V (k + 2) ≃g johnsonGraph V (k + 2) ↦ (φ s).val) hπ
        have hcompl : (α s).val = ((β s).val)ᶜ := by
          have h1 : (β s).val = (α s).valᶜ := rfl
          rw [h1, compl_compl]
        rw [RelIso.trans_apply, johnsonGraphComplIsoSelf_apply_val, hcompl, hβs]

/-- **Ramras--Donovan Theorem (non-half case)**: for `1 ≤ k < Fintype.card V` with
`Fintype.card V ≠ 2 * k`, every automorphism of `johnsonGraph V k` is induced by a vertex
permutation `π : Equiv.Perm V`. -/
theorem johnsonGraph_aut_eq_iso_of_two_mul_ne {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V)
    (hne : Fintype.card V ≠ 2 * k) (α : johnsonGraph V k ≃g johnsonGraph V k) :
    ∃ π : Equiv.Perm V, α = johnsonGraphIso π k := by
  by_cases hle : 2 * k ≤ Fintype.card V
  · rcases johnsonGraph_aut_le_half_aux k hk hle α with h | ⟨hbad, _⟩
    · exact h
    · exact (hne hbad).elim
  · let k' := Fintype.card V - k
    have hk' : 1 ≤ k' := by omega
    have h2k' : 2 * k' ≤ Fintype.card V := by omega
    have hk_le : k ≤ Fintype.card V := hkn.le
    let c := johnsonGraphComplIso hk_le
    let β : johnsonGraph V k' ≃g johnsonGraph V k' := (c.symm.trans α).trans c
    have hne' : Fintype.card V ≠ 2 * k' := by omega
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm V, β = johnsonGraphIso π k' := by
      rcases johnsonGraph_aut_le_half_aux k' hk' h2k' β with h | ⟨hbad, _⟩
      · exact h
      · exact (hne' hbad).elim
    refine ⟨π, ?_⟩
    ext s x
    have hβ : (β (c s)).val = (johnsonGraphIso π k' (c s)).val :=
      congrArg (fun φ : johnsonGraph V k' ≃g johnsonGraph V k' ↦ (φ (c s)).val) hπ
    have hlhs : (β (c s)).val = (α s).valᶜ := by
      dsimp [β]
      simp [c]
    have hrhs : (johnsonGraphIso π k' (c s)).val = (s.val.map π.toEmbedding)ᶜ := by
      rw [johnsonGraphIso_apply_val, johnsonGraphComplIso_apply_val]
      ext y
      simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩ hmem
        obtain ⟨b, hb, hba⟩ := hmem
        exact ha (π.injective hba ▸ hb)
      · intro hnot
        refine ⟨π.symm y, fun hmem ↦ hnot ⟨π.symm y, hmem, by simp⟩, by simp⟩
    have heq : (α s).val = s.val.map π.toEmbedding := by
      have hc : (α s).valᶜ = (s.val.map π.toEmbedding)ᶜ := hlhs.symm.trans (hβ.trans hrhs)
      exact compl_injective hc
    rw [heq, johnsonGraphIso_apply_val]

/-- **Ramras--Donovan Classification Theorem**: for `1 ≤ k < Fintype.card V`, every automorphism
of `johnsonGraph V k` is either `johnsonGraphIso π k` for some `π : Equiv.Perm V`, or
`Fintype.card V = 2 * k` and the automorphism equals `johnsonGraphIso π k` followed by
complementation `johnsonGraphComplIsoSelf`. -/
theorem johnsonGraph_aut_classification {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V)
    (α : johnsonGraph V k ≃g johnsonGraph V k) :
    (∃ π : Equiv.Perm V, α = johnsonGraphIso π k) ∨
      (∃ h : Fintype.card V = 2 * k, ∃ π : Equiv.Perm V,
        α = (johnsonGraphIso π k).trans (johnsonGraphComplIsoSelf h)) := by
  by_cases hne : Fintype.card V = 2 * k
  · exact johnsonGraph_aut_le_half_aux k hk hne.ge α
  · exact Or.inl (johnsonGraph_aut_eq_iso_of_two_mul_ne hk hkn hne α)

end Classification

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: complementation on `johnsonGraph (Fin 4) 2` is not induced
by any permutation of `Fin 4`. -/
theorem exists_johnsonGraph_aut_fin_four_two_not_induced :
    ∃ α : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2,
      ∀ π : Equiv.Perm (Fin 4), α ≠ johnsonGraphIso π 2 := by
  have hcard : Fintype.card (Fin 4) = 2 * 2 := by decide
  refine ⟨johnsonGraphComplIsoSelf hcard, fun π heq ↦ ?_⟩
  let s₁ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let s₂ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 2}, by decide⟩
  let s₃ : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 3}, by decide⟩
  have h1 := congrArg (fun φ : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦ (φ s₁).val) heq
  have h2 := congrArg (fun φ : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦ (φ s₂).val) heq
  have h3 := congrArg (fun φ : johnsonGraph (Fin 4) 2 ≃g johnsonGraph (Fin 4) 2 ↦ (φ s₃).val) heq
  have h0_1 : π 0 ∈ (johnsonGraphComplIsoSelf hcard s₁).val := by
    rw [h1, johnsonGraphIso_apply_val]; exact Finset.mem_map_of_mem _ (by decide)
  have h0_2 : π 0 ∈ (johnsonGraphComplIsoSelf hcard s₂).val := by
    rw [h2, johnsonGraphIso_apply_val]; exact Finset.mem_map_of_mem _ (by decide)
  have h0_3 : π 0 ∈ (johnsonGraphComplIsoSelf hcard s₃).val := by
    rw [h3, johnsonGraphIso_apply_val]; exact Finset.mem_map_of_mem _ (by decide)
  have h0123 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h0123 (π 0) with h | h | h | h <;>
    simp [h, s₁, s₂, s₃] at h0_1 h0_2 h0_3

/-- Negative-exception `[Nontrivial]` witness: every automorphism of `johnsonGraph (Fin 5) 2` is
induced by a permutation of `Fin 5`. -/
theorem johnsonGraph_aut_fin_five_two
    (α : johnsonGraph (Fin 5) 2 ≃g johnsonGraph (Fin 5) 2) :
    ∃ π : Equiv.Perm (Fin 5), α = johnsonGraphIso π 2 :=
  johnsonGraph_aut_eq_iso_of_two_mul_ne (by decide) (by decide) (by decide) α

end Witnesses

end SimpleGraph
