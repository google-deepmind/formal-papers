module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

/-!
# Simplicial Collapse Helpers for Order Precomplexes and Join Cones

For a preordered vertex type `ι` and a subset `P : Set ι`, this module defines the order
precomplex `PreAbstractSimplicialComplex.orderPrecomplex P` (whose faces are nonempty chains in `P`)
and the join cone `PreAbstractSimplicialComplex.joinCone c L` adjoining a cone vertex `c` to every
face of `L`, and establishes the collapse preservation lemmas needed for the Davis complex `D_Γ`
and its link collapses.

## Main declarations

* `PreAbstractSimplicialComplex.orderPrecomplex`: pre-simplicial order complex on a subset `P`.
* `PreAbstractSimplicialComplex.orderPrecomplex_eq_map`: identification with the subtype order
  complex mapped along `Subtype.val`.
* `PreAbstractSimplicialComplex.joinCone`: precomplex adjoining cone apex `c` to `L`.
* `PreAbstractSimplicialComplex.collapsesTo_sup_joinCone`,
  `PreAbstractSimplicialComplex.collapsesTo_sup_joinCone_point`: collapsing `X ⊔ joinCone c L`
  along a collapse of `L` to a vertex.
* `PreAbstractSimplicialComplex.collapsesTo_deletion_dominated_set`: batch removal of a finite
  set of vertices each dominated by a fixed vertex `d`.
-/

public section

open Set TauCeti

namespace PreAbstractSimplicialComplex

section OrderPrecomplex

variable {ι : Type*} [Preorder ι]

/-- Pre-simplicial order complex on a subset `P : Set ι`: nonempty finite chains contained in
`P`. -/
@[expose] def orderPrecomplex (P : Set ι) : PreAbstractSimplicialComplex ι where
  faces := {C | C.Nonempty ∧ IsChain (· ≤ ·) (C : Set ι) ∧ ∀ σ ∈ C, σ ∈ P}
  isRelLowerSet_faces := fun {_} hC ↦ ⟨hC.1, fun _ hsub hne ↦
    ⟨hne, hC.2.1.mono (Finset.coe_subset.mpr hsub), fun σ hσ ↦ hC.2.2 σ (hsub hσ)⟩⟩

/-- Definitional unfolding of `orderPrecomplex`. -/
theorem orderPrecomplex_def (P : Set ι) :
    orderPrecomplex P =
      ⟨{C | C.Nonempty ∧ IsChain (· ≤ ·) (C : Set ι) ∧ ∀ σ ∈ C, σ ∈ P},
        fun {_} hC ↦ ⟨hC.1, fun _ hsub hne ↦
          ⟨hne, hC.2.1.mono (Finset.coe_subset.mpr hsub), fun σ hσ ↦ hC.2.2 σ (hsub hσ)⟩⟩⟩ :=
  rfl

/-- Membership characterization for `orderPrecomplex`. -/
@[simp]
theorem mem_orderPrecomplex_iff {P : Set ι} {C : Finset ι} :
    C ∈ orderPrecomplex P ↔ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set ι) ∧ ∀ σ ∈ C, σ ∈ P :=
  Iff.rfl

/-- `orderPrecomplex P` is the image of `(AbstractSimplicialComplex.orderComplex P)` under
`Subtype.val`. -/
theorem orderPrecomplex_eq_map [DecidableEq ι] (P : Set ι) :
    (AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex.map Subtype.val =
      orderPrecomplex P := by
  classical
  refine SetLike.ext fun C ↦ ?_
  simp only [mem_map_iff, mem_orderPrecomplex_iff]
  constructor
  · rintro ⟨D, hD, rfl⟩
    change D ∈ AbstractSimplicialComplex.orderComplex P at hD
    rw [AbstractSimplicialComplex.mem_orderComplex_iff] at hD
    refine ⟨hD.1.image _, fun x hx y hy _ ↦ ?_,
      fun σ hσ ↦ by rcases Finset.mem_image.mp hσ with ⟨x, _, rfl⟩; exact x.property⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact hD.2.total ha hb
  · rintro ⟨hCne, hCch, hCP⟩
    refine ⟨C.attach.image (fun σ ↦ ⟨σ.val, hCP σ.val σ.property⟩), ?_, ?_⟩
    · change _ ∈ AbstractSimplicialComplex.orderComplex P
      rw [AbstractSimplicialComplex.mem_orderComplex_iff]
      refine ⟨?_, ?_⟩
      · rcases hCne with ⟨σ, hσ⟩
        exact ⟨⟨σ, hCP σ hσ⟩, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩⟩
      · intro x hx y hy _
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact hCch.total (by exact_mod_cast ha) (by exact_mod_cast hb)
    · ext σ
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Subtype.mk.injEq, exists_prop, exists_eq_right, exists_eq_right_right]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hCP σ h, h⟩⟩

end OrderPrecomplex

section JoinCone

variable {ι : Type*} [DecidableEq ι]

/-- Pre-simplicial join cone of a vertex `c` over a precomplex `L`: faces are `{c}` and all
nonempty faces obtained by inserting `c` into (or taking) a face of `L`. -/
@[expose] def joinCone (c : ι) (L : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex ι where
  faces := {τ | τ.Nonempty ∧ (τ = {c} ∨ τ.erase c ∈ L)}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hne ↦ ⟨hne, ?_⟩⟩
    by_cases hcτ : c ∈ τ
    · by_cases hτc : τ = {c}
      · exact Or.inl hτc
      · right
        have hne_er : (τ.erase c).Nonempty := by
          obtain ⟨y, hy⟩ := hne
          by_cases hyc : y = c
          · subst y
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty] at hem
            apply hτc
            ext z; exact ⟨fun hz ↦ by
              by_cases hzc : z = c
              · simp [hzc]
              · have := Finset.mem_erase.mpr ⟨hzc, hz⟩; rw [hem] at this; simp at this,
              fun hz ↦ (Finset.mem_singleton.mp hz) ▸ hcτ⟩
          · exact ⟨y, Finset.mem_erase.mpr ⟨hyc, hy⟩⟩
        rcases hσ.2 with rfl | hL
        · exfalso; apply hτc; ext z
          exact ⟨fun hz ↦ hτσ hz, fun hz ↦ (Finset.mem_singleton.mp hz) ▸ hcτ⟩
        · exact (L.isRelLowerSet_faces hL).2 (Finset.erase_subset_erase c hτσ) hne_er
    · right
      rw [Finset.erase_eq_of_notMem hcτ]
      rcases hσ.2 with rfl | hL
      · exfalso
        obtain ⟨y, hy⟩ := hne
        exact hcτ ((Finset.mem_singleton.mp (hτσ hy)) ▸ hy)
      · exact (L.isRelLowerSet_faces hL).2 (Finset.subset_erase.mpr ⟨hτσ, hcτ⟩) hne

/-- Membership characterization for `joinCone`. -/
@[simp]
theorem mem_joinCone_iff {c : ι} {L : PreAbstractSimplicialComplex ι} {τ : Finset ι} :
    τ ∈ joinCone c L ↔ τ.Nonempty ∧ (τ = {c} ∨ τ.erase c ∈ L) := Iff.rfl

private lemma collapsesTo_sup_joinCone_step {c : ι}
    {X A B : PreAbstractSimplicialComplex ι} (hcX : ∀ σ ∈ X, c ∉ σ)
    (hcA : ∀ σ ∈ A, c ∉ σ) (hAX : A ≤ X) (hAB : ElementaryCollapsesTo A B) :
    ElementaryCollapsesTo (X ⊔ joinCone c A) (X ⊔ joinCone c B) := by
  obtain ⟨τ, σ, hfree, _, hB⟩ := hAB.exists_pair
  have hcτ : c ∉ τ := hcA τ hfree.lower_mem
  have hcσ : c ∉ σ := hcA σ hfree.upper_mem
  have hssub : insert c τ ⊂ insert c σ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert c hfree.lower_ssubset_upper.subset, fun heq ↦
        hfree.lower_ssubset_upper.ne (by
          have h := congrArg (fun s ↦ s.erase c) heq
          simpa [Finset.erase_insert hcτ, Finset.erase_insert hcσ] using h)⟩
  have hfree' : (X ⊔ joinCone c A).IsFreePair (insert c τ) (insert c σ) := by
    refine ⟨?_, ?_, hssub, ?_⟩
    · exact Or.inr ⟨Finset.insert_nonempty _ _, Or.inr
        (by simpa [Finset.erase_insert hcτ] using hfree.lower_mem)⟩
    · exact Or.inr ⟨Finset.insert_nonempty _ _, Or.inr
        (by simpa [Finset.erase_insert hcσ] using hfree.upper_mem)⟩
    · intro ω hω hsub
      have hcω : c ∈ ω := hsub (Finset.mem_insert_self c τ)
      change ω ∈ X ∨ ω ∈ joinCone c A at hω
      rcases hω with hX | hJ
      · exact absurd hcω (hcX ω hX)
      · rcases hJ.2 with rfl | hAer
        · exfalso
          obtain ⟨y, hy⟩ := (A.isRelLowerSet_faces hfree.lower_mem).1
          exact hcτ ((Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem hy))) ▸ hy)
        · have hsub_er : τ ⊆ ω.erase c := fun y hy ↦
            Finset.mem_erase.mpr ⟨fun hyc ↦ hcτ (hyc ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
          rcases hfree.eq_lower_or_eq_upper hAer hsub_er with heq | heq
          · left; rw [← Finset.insert_erase hcω, heq]
          · right; rw [← Finset.insert_erase hcω, heq]
  refine ElementaryCollapsesTo.of_isFreePair hfree' (SetLike.ext fun ω ↦ ?_)
  rw [mem_deletion]
  change ω ∈ X ∨ ω ∈ joinCone c B ↔ (ω ∈ X ∨ ω ∈ joinCone c A) ∧ ¬insert c τ ⊆ ω
  simp only [mem_joinCone_iff]
  constructor
  · rintro (hX | ⟨hωne, rfl | hBer⟩)
    · exact ⟨Or.inl hX, fun hsub ↦ hcX ω hX (hsub (Finset.mem_insert_self c τ))⟩
    · refine ⟨Or.inr ⟨hωne, Or.inl rfl⟩, fun hsub ↦ ?_⟩
      obtain ⟨y, hy⟩ := (A.isRelLowerSet_faces hfree.lower_mem).1
      exact hcτ ((Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem hy))) ▸ hy)
    · obtain ⟨hAer, hneτ, hneσ⟩ := (hB (ω.erase c)).mp hBer
      refine ⟨Or.inr ⟨hωne, Or.inr hAer⟩, fun hsub ↦ hneτ (Finset.Subset.antisymm ?_ ?_)⟩
      · have hsub_er : τ ⊆ ω.erase c := fun y hy ↦
          Finset.mem_erase.mpr ⟨fun hyc ↦ hcτ (hyc ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
        rcases hfree.eq_lower_or_eq_upper hAer hsub_er with heq | heq
        · exact heq.subset
        · exact absurd heq hneσ
      · exact fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun hyc ↦ hcτ (hyc ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨hω | hJ, hnot⟩
    · exact Or.inl hω
    · rcases hJ.2 with rfl | hAer
      · exact Or.inr ⟨hJ.1, Or.inl rfl⟩
      · by_cases hcω : c ∈ ω
        · refine Or.inr ⟨hJ.1, Or.inr ((hB (ω.erase c)).mpr ⟨hAer, ?_, ?_⟩)⟩
          · rintro rfl
            exact hnot fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hcω)
              fun hyτ ↦ Finset.erase_subset c ω hyτ
          · rintro heq
            exact hnot fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hcω)
              fun hyτ ↦ Finset.erase_subset c ω (heq ▸ hfree.lower_ssubset_upper.subset hyτ)
        · rw [Finset.erase_eq_of_notMem hcω] at hAer
          exact Or.inl (hAX hAer)

/-- Lifting a simplicial collapse `A ⇝ B` through `X ⊔ joinCone c ·`. -/
theorem collapsesTo_sup_joinCone {c : ι} {X A B : PreAbstractSimplicialComplex ι}
    (hcX : ∀ σ ∈ X, c ∉ σ) (hcA : ∀ σ ∈ A, c ∉ σ) (hAX : A ≤ X) (hAB : CollapsesTo A B) :
    CollapsesTo (X ⊔ joinCone c A) (X ⊔ joinCone c B) := by
  refine (hAB.property_of_elementaryCollapsesTo (p := fun P ↦
    CollapsesTo (X ⊔ joinCone c A) (X ⊔ joinCone c P) ∧ P ≤ A)
    (fun ⦃P Q⦄ hPQ ⟨hAP, hPA⟩ ↦ ?_) ⟨CollapsesTo.refl _, le_rfl⟩).1
  exact ⟨hAP.tail (collapsesTo_sup_joinCone_step hcX (fun σ hσ ↦ hcA σ (hPA hσ)) (hPA.trans hAX)
    hPQ), hPQ.le.trans hPA⟩

/-- Collapsing `X ⊔ joinCone c L` onto `X` when `L` collapses to a vertex `v` (`c ≠ v`). -/
theorem collapsesTo_sup_joinCone_point {c v : ι} {X L : PreAbstractSimplicialComplex ι}
    (hcX : ∀ σ ∈ X, c ∉ σ) (hcL : ∀ σ ∈ L, c ∉ σ) (hLX : L ≤ X)
    (hLv : CollapsesTo L (point v)) :
    CollapsesTo (X ⊔ joinCone c L) X := by
  have hvL : ({v} : Finset ι) ∈ L := point_le_iff.mp hLv.le
  have hcv : c ≠ v := fun h ↦ hcL {v} hvL (h ▸ Finset.mem_singleton_self v)
  have hfree : (X ⊔ joinCone c (point v)).IsFreePair {c} {c, v} := by
    refine ⟨Or.inr ⟨Finset.singleton_nonempty c, Or.inl rfl⟩,
      Or.inr ⟨Finset.insert_nonempty c {v}, Or.inr ?_⟩, ?_, ?_⟩
    · simp [mem_point, Finset.erase_insert (Finset.notMem_singleton.mpr hcv)]
    · rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr (by simp))]
      exact ⟨v, by simp, Finset.notMem_singleton.mpr hcv.symm⟩
    · intro ω hω hsub
      rcases hω with hX | hJ
      · exact absurd (Finset.singleton_subset_iff.mp hsub) (hcX ω hX)
      · rcases hJ.2 with rfl | hpt
        · exact Or.inl rfl
        · rw [mem_point] at hpt
          right; rw [← Finset.insert_erase (Finset.singleton_subset_iff.mp hsub), hpt]
  have hdel : X = deletion (X ⊔ joinCone c (point v)) {c} := by
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_deletion]
    change ω ∈ X ↔ (ω ∈ X ∨ ω ∈ joinCone c (point v)) ∧ ¬ {c} ⊆ ω
    refine ⟨fun hX ↦ ⟨Or.inl hX, fun hsub ↦ hcX ω hX (Finset.singleton_subset_iff.mp hsub)⟩, ?_⟩
    rintro ⟨hX | ⟨_, rfl | hpt⟩, hnot⟩
    · exact hX
    · exact absurd Subset.rfl hnot
    · rw [mem_point] at hpt
      have hcω : c ∉ ω := fun h ↦ hnot (Finset.singleton_subset_iff.mpr h)
      rw [Finset.erase_eq_of_notMem hcω] at hpt
      exact hLX (hpt ▸ hvL)
  exact (collapsesTo_sup_joinCone hcX hcL hLX hLv).tail
    (ElementaryCollapsesTo.of_isFreePair hfree hdel)

/-- Batch-removing a finite set `D` of vertices each dominated by `d ∉ D`. -/
theorem collapsesTo_deletion_dominated_set (d : ι) :
    ∀ (n : ℕ) (D : Finset ι) (X : PreAbstractSimplicialComplex ι), D.card ≤ n →
      d ∉ D → {σ : Finset ι | σ ∈ X}.Finite →
      (∀ w ∈ D, ∀ σ ∈ X, w ∈ σ → insert d σ ∈ X) →
      CollapsesTo X
        ⟨{σ | σ ∈ X ∧ ∀ w ∈ D, w ∉ σ}, fun {_} hσ ↦
          ⟨(X.isRelLowerSet_faces hσ.1).1, fun _ hsub hne ↦
            ⟨(X.isRelLowerSet_faces hσ.1).2 hsub hne, fun w hw hmem ↦ hσ.2 w hw (hsub hmem)⟩⟩⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D X hDn hdD hfin hdom
    by_cases hD : D = ∅
    · subst hD
      convert CollapsesTo.refl X
      exact SetLike.ext fun σ ↦ by simp only [Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true]; rfl
    · obtain ⟨w, hwD⟩ := Finset.ne_empty_iff_nonempty.mp hD
      have hwd : d ≠ w := fun h ↦ hdD (h ▸ hwD)
      have hstep : CollapsesTo X (deletion X {w}) :=
        collapsesTo_deletion_vertex_of_dominated hwd (hfin.subset fun _ h ↦ h.1) (hdom w hwD)
      have hsub := ih (D.erase w).card (by have := Finset.card_erase_lt_of_mem hwD; omega)
        (D.erase w) (deletion X {w}) le_rfl (fun h ↦ hdD (Finset.erase_subset _ _ h))
        (hfin.subset (fun _ h ↦ (mem_deletion.mp h).1))
        (fun u hu σ hσ huσ ↦ by
          rw [mem_deletion] at hσ ⊢
          refine ⟨hdom u (Finset.erase_subset _ _ hu) σ hσ.1 huσ, fun hsub ↦ hσ.2 ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hxσ
          · exact absurd (Finset.mem_singleton.mp hx) hwd
          · exact hxσ)
      refine hstep.trans ?_
      convert hsub using 2
      ext σ
      simp only [Set.mem_ofPred_eq, mem_deletion, Finset.singleton_subset_iff, Finset.mem_erase,
        and_imp]
      exact ⟨fun ⟨hX, h⟩ ↦ ⟨⟨hX, h w hwD⟩, fun u _ hu ↦ h u hu⟩,
        fun ⟨⟨hX, hwσ⟩, h⟩ ↦ ⟨hX, fun u hu ↦
          if huv : u = w then huv ▸ hwσ else h u huv hu⟩⟩

end JoinCone

end PreAbstractSimplicialComplex
