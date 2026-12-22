module

public import PaperLib.Combinatorics.Digraph.LocalSemicomplete.Chordal
public import PaperLib.Combinatorics.Digraph.WeaklyQuasiTransitive.Decomposition

import Mathlib.Tactic.FinCases

/-!
# Chordality of Weakly Quasi-Transitive and Extended Semicomplete Digraphs

This module establishes the forbidden-subdigraph characterization of chordal finite loopless
weakly quasi-transitive digraphs (`Digraph.IsWeaklyQuasiTransitive`), together with its
specializations to quasi-transitive and extended semicomplete digraphs and the recovery of
Golumbic's characterization of chordal graphs:

1. **Substitution di-simpliciality and chordal-substitution obstruction**:
   `Digraph.IsDiSimplicial.subst_of_forall_symm_complete` proves that if `j` is di-simplicial in
   `D`, `x` is di-simplicial in `H j`, and every neighbor `i ≠ j` joined to `j`
   by a symmetric arc in `D` has complete fiber `H i` (modulo loops), then `⟨j, x⟩` is
   di-simplicial in `D.subst H`; `Digraph.IsDiSimplicial.subst_of_forall_subsingleton` and
   `Digraph.IsDiSimplicial.subst_of_isOriented` are immediate corollaries. Conversely,
   `Digraph.symmPart_isDiSimplicial_of_subst_isChordal_symmPart` shows that if
   `(D.subst H).symmPart` is chordal and `H i` has two vertices not joined by a symmetric arc,
   then `i` is di-simplicial in `D.symmPart`.
2. **Single-fiber avoidance**:
   `Digraph.IsWeaklyQuasiTransitive.exists_isDiSimplicial_not_symmPart_adj` shows that in any
   finite nonempty loopless weakly quasi-transitive chordal digraph `D`, every vertex `s₀` that is
   di-simplicial in `D.symmPart` admits a di-simplicial vertex `v` of `D` not joined to `s₀` by a
   symmetric arc.
3. **Chordality characterizations**:
   `Digraph.IsWeaklyQuasiTransitive.exists_isDiSimplicial` and
   `Digraph.IsWeaklyQuasiTransitive.isChordal_iff` prove that a finite loopless weakly
   quasi-transitive digraph `D` is chordal if and only if `D.symmPart` is chordal and `D` is
   free of the four Meister–Telle forbidden semicomplete subdigraphs. Specializing yields
   `Digraph.IsQuasiTransitive.isChordal_iff` and `Digraph.IsExtendedSemicomplete.isChordal_iff`.
4. **Symmetric digraphs and Golumbic's theorem**:
   `Digraph.not_isSymmetric_forbiddenSemA`, `Digraph.not_isSymmetric_forbiddenSemB`,
   `Digraph.not_isSymmetric_forbiddenSemC`, and `Digraph.not_isSymmetric_cycTournamentFinThree`
   verify non-symmetry of the four forbidden subdigraphs, and
   `Digraph.simpleGraph_isChordal_iff_no_induced_cycle_four_le_of_wqt` recovers Golumbic's
   induced-cycle characterization of chordal simple graphs from the weakly quasi-transitive
   characterization.
5. **Finite sharpness and separation witnesses**:
   `Digraph.isChordal_wqtStrictFinFive`, `Digraph.subst_diSimplicial_sharpness_witnesses`, and
   `Digraph.exists_wqt_chordal_and_non_chordal_witnesses`.

## Main declarations

- `Digraph.IsDiSimplicial.subst_of_forall_symm_complete`,
  `Digraph.IsDiSimplicial.subst_of_forall_subsingleton`,
  `Digraph.IsDiSimplicial.subst_of_isOriented`,
  `Digraph.symmPart_isDiSimplicial_of_subst_isChordal_symmPart`
- `Digraph.IsWeaklyQuasiTransitive.exists_isDiSimplicial_not_symmPart_adj`
- `Digraph.IsWeaklyQuasiTransitive.exists_isDiSimplicial`,
  `Digraph.IsWeaklyQuasiTransitive.isChordal_iff`,
  `Digraph.IsQuasiTransitive.isChordal_iff`,
  `Digraph.IsExtendedSemicomplete.isChordal_iff`
- `Digraph.not_isSymmetric_forbiddenSemA`, `Digraph.not_isSymmetric_forbiddenSemB`,
  `Digraph.not_isSymmetric_forbiddenSemC`, `Digraph.not_isSymmetric_cycTournamentFinThree`,
  `Digraph.simpleGraph_isChordal_iff_no_induced_cycle_four_le_of_wqt`
- `Digraph.isChordal_wqtStrictFinFive`, `Digraph.subst_diSimplicial_sharpness_witnesses`,
  `Digraph.exists_wqt_chordal_and_non_chordal_witnesses`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation
open scoped Digraph

namespace Digraph

/-! ### 1. Substitution Di-Simpliciality and Chordal-Substitution Obstruction -/

section SubstitutionDiSimplicial

/-- Sharp substitution preservation of di-simpliciality: if `j` is di-simplicial in `D`, `x` is
di-simplicial in `H j`, and every neighbor `i ≠ j` joined to `j` by a symmetric arc of `D` has
complete fiber `H i` (modulo loops), then `⟨j, x⟩` is di-simplicial in `D.subst H`. -/
theorem IsDiSimplicial.subst_of_forall_symm_complete {I : Type*} {W : I → Type*}
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)}
    {j : I} (hj : D.IsDiSimplicial j) {x : W j} (hx : (H j).IsDiSimplicial x)
    (hsymm : ∀ ⦃i : I⦄, i ≠ j → D.symmPart.Adj i j →
      ∀ ⦃a b : W i⦄, a ≠ b → (H i).Adj a b) :
    (D.subst H).IsDiSimplicial ⟨j, x⟩ := by
  rw [isDiSimplicial_iff]
  rintro ⟨i, a⟩ ⟨k, b⟩ h1 h2 hne
  by_cases hij : i = j <;> by_cases hkj : k = j
  · subst hij; subst hkj
    rw [subst_adj_same] at h1 h2 ⊢
    exact hx h1 h2 fun h ↦ hne (congrArg (Sigma.mk _) h)
  · subst hij
    rw [subst_adj_of_ne D H (Ne.symm hkj)] at h2 ⊢
    exact h2
  · subst hkj
    rw [subst_adj_of_ne D H hij] at h1 ⊢
    exact h1
  · rw [subst_adj_of_ne D H hij] at h1
    rw [subst_adj_of_ne D H (Ne.symm hkj)] at h2
    by_cases hik : i = k
    · subst hik
      rw [subst_adj_same]
      exact hsymm hij ((symmPart_adj D i j).mpr ⟨h1, h2⟩)
        fun h ↦ hne (congrArg (Sigma.mk i) h)
    · rw [subst_adj_of_ne D H hik]
      exact hj h1 h2 hik

/-- Substitution preservation of di-simpliciality when every symmetric neighbor `i ≠ j` of `j` in
`D` receives a subsingleton fiber `W i`. -/
theorem IsDiSimplicial.subst_of_forall_subsingleton {I : Type*} {W : I → Type*}
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)}
    {j : I} (hj : D.IsDiSimplicial j) {x : W j} (hx : (H j).IsDiSimplicial x)
    (hsymm : ∀ ⦃i : I⦄, i ≠ j → D.symmPart.Adj i j → Subsingleton (W i)) :
    (D.subst H).IsDiSimplicial ⟨j, x⟩ :=
  hj.subst_of_forall_symm_complete hx fun _ hij hsymm_ij _ _ hab ↦
    (hab ((hsymm hij hsymm_ij).elim _ _)).elim

/-- Substitution preservation of di-simpliciality when the outer digraph `D` is oriented. -/
theorem IsDiSimplicial.subst_of_isOriented {I : Type*} {W : I → Type*}
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)} (hor : D.IsOriented)
    {j : I} (hj : D.IsDiSimplicial j) {x : W j} (hx : (H j).IsDiSimplicial x) :
    (D.subst H).IsDiSimplicial ⟨j, x⟩ :=
  hj.subst_of_forall_symm_complete hx fun _ _ hsymm_ij ↦
    (hor hsymm_ij.1 hsymm_ij.2).elim

/-- Chordal-substitution obstruction: if `(D.subst H).symmPart` is chordal, all fibers are
nonempty, and `H i` contains two distinct vertices not joined by a symmetric arc, then `i` is
di-simplicial in `D.symmPart`. -/
theorem symmPart_isDiSimplicial_of_subst_isChordal_symmPart {I : Type*} {W : I → Type*}
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)} (hch : (D.subst H).symmPart.IsChordal)
    (hne : ∀ k : I, Nonempty (W k)) {i : I}
    (hnon : ∃ a b : W i, a ≠ b ∧ ¬ (H i).symmPart.Adj a b) :
    D.symmPart.IsDiSimplicial i := by
  rw [isDiSimplicial_iff]
  intro u w hui hiw huw
  by_contra hnuw
  obtain ⟨a, b, hab, hnab⟩ := hnon
  obtain ⟨xu⟩ := hne u
  obtain ⟨xw⟩ := hne w
  have hui_ne : u ≠ i := fun h ↦ hnuw (h ▸ hiw)
  have hwi_ne : w ≠ i := fun h ↦ hnuw (h ▸ hui)
  let p₁ : Σ k, W k := ⟨i, a⟩
  let p₂ : Σ k, W k := ⟨u, xu⟩
  let p₃ : Σ k, W k := ⟨i, b⟩
  let p₄ : Σ k, W k := ⟨w, xw⟩
  let S : Set (Σ k, W k) := {p₁, p₂, p₃, p₄}
  have hp₁₂ : (D.subst H).symmPart.Adj p₁ p₂ := by
    rw [symmPart_adj, subst_adj_of_ne D H hui_ne.symm, subst_adj_of_ne D H hui_ne]
    exact ⟨((symmPart_adj D u i).mp hui).2, ((symmPart_adj D u i).mp hui).1⟩
  have hp₂₁ : (D.subst H).symmPart.Adj p₂ p₁ := ⟨hp₁₂.2, hp₁₂.1⟩
  have hp₂₃ : (D.subst H).symmPart.Adj p₂ p₃ := by
    rw [symmPart_adj, subst_adj_of_ne D H hui_ne, subst_adj_of_ne D H hui_ne.symm]
    exact ((symmPart_adj D u i).mp hui)
  have hp₃₂ : (D.subst H).symmPart.Adj p₃ p₂ := ⟨hp₂₃.2, hp₂₃.1⟩
  have hp₃₄ : (D.subst H).symmPart.Adj p₃ p₄ := by
    rw [symmPart_adj, subst_adj_of_ne D H hwi_ne.symm, subst_adj_of_ne D H hwi_ne]
    exact ((symmPart_adj D i w).mp hiw)
  have hp₄₃ : (D.subst H).symmPart.Adj p₄ p₃ := ⟨hp₃₄.2, hp₃₄.1⟩
  have hp₄₁ : (D.subst H).symmPart.Adj p₄ p₁ := by
    rw [symmPart_adj, subst_adj_of_ne D H hwi_ne, subst_adj_of_ne D H hwi_ne.symm]
    exact ⟨((symmPart_adj D i w).mp hiw).2, ((symmPart_adj D i w).mp hiw).1⟩
  have hp₁₄ : (D.subst H).symmPart.Adj p₁ p₄ := ⟨hp₄₁.2, hp₄₁.1⟩
  have hnp₁₃ : ¬ (D.subst H).symmPart.Adj p₁ p₃ := by
    rw [symmPart_adj, subst_adj_same, subst_adj_same]
    exact hnab
  have hnp₃₁ : ¬ (D.subst H).symmPart.Adj p₃ p₁ := by
    rw [symmPart_adj, subst_adj_same, subst_adj_same]
    exact fun h ↦ hnab ⟨h.2, h.1⟩
  have hnp₂₄ : ¬ (D.subst H).symmPart.Adj p₂ p₄ := by
    rw [symmPart_adj, subst_adj_of_ne D H huw, subst_adj_of_ne D H huw.symm]
    exact hnuw
  have hne₁₃ : p₁ ≠ p₃ := fun h ↦ hab (eq_of_heq (Sigma.ext_iff.mp h).2)
  have hne₂₄ : p₂ ≠ p₄ := fun h ↦ huw (congrArg Sigma.fst h)
  have hnc : ¬ ((D.subst H).symmPart.induce S).IsChordal := by
    let _ : Nonempty S := ⟨⟨p₁, by simp [S]⟩⟩
    apply not_isChordal_of_forall_not_isDiSimplicial
    rintro ⟨v, hv⟩ hvs
    rw [isDiSimplicial_iff] at hvs
    simp only [induce_adj] at hvs
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hnp₂₄ (hvs (u := ⟨p₂, by simp [S]⟩) (w := ⟨p₄, by simp [S]⟩)
        hp₂₁ hp₁₄ (by simpa [Subtype.ext_iff] using hne₂₄))
    · exact hnp₁₃ (hvs (u := ⟨p₁, by simp [S]⟩) (w := ⟨p₃, by simp [S]⟩)
        hp₁₂ hp₂₃ (by simpa [Subtype.ext_iff] using hne₁₃))
    · exact hnp₂₄ (hvs (u := ⟨p₂, by simp [S]⟩) (w := ⟨p₄, by simp [S]⟩)
        hp₂₃ hp₃₄ (by simpa [Subtype.ext_iff] using hne₂₄))
    · exact hnp₃₁ (hvs (u := ⟨p₃, by simp [S]⟩) (w := ⟨p₁, by simp [S]⟩)
        hp₃₄ hp₄₁ (by simpa [Subtype.ext_iff] using hne₁₃.symm))
  exact hnc (hch.induce S)

end SubstitutionDiSimplicial

/-! ### 2. Single-Fiber Avoidance Lemma -/

section Avoidance

/-- In a nonempty loopless weakly quasi-transitive chordal digraph `D`, any vertex `s₀` that is
di-simplicial in `D.symmPart` admits a di-simplicial vertex `v` of `D` not joined to `s₀` by a
symmetric arc. -/
theorem IsWeaklyQuasiTransitive.exists_isDiSimplicial_not_symmPart_adj {V : Type*} [Nonempty V]
    {D : Digraph V} (hL : D.IsLoopless) (hwqt : D.IsWeaklyQuasiTransitive) (hch : D.IsChordal)
    {s₀ : V} (hs₀ : D.symmPart.IsDiSimplicial s₀) :
    ∃ v : V, D.IsDiSimplicial v ∧ ¬ D.symmPart.Adj s₀ v := by
  by_contra hno
  push Not at hno
  have hns₀ : ¬ D.IsDiSimplicial s₀ := fun h ↦ hL.not_adj_self s₀ (hno s₀ h).1
  rw [isDiSimplicial_iff] at hns₀
  push Not at hns₀
  obtain ⟨a, b, has₀, hs₀b, hab, hnab⟩ := hns₀
  obtain ⟨x, hx⟩ := hch.exists_isDiSimplicial
  have hsx := (symmPart_adj D s₀ x).mp (hno x hx)
  have ha_ne : a ≠ s₀ := hL.ne_of_adj has₀
  have hb_ne : b ≠ s₀ := (hL.ne_of_adj hs₀b).symm
  have hx_ne : x ≠ s₀ := hL.ne_of_adj hsx.2
  by_cases hsa : D.Adj s₀ a <;> by_cases hsb : D.Adj b s₀
  · exact hnab ((hs₀ ((symmPart_adj D a s₀).mpr ⟨has₀, hsa⟩)
      ((symmPart_adj D s₀ b).mpr ⟨hs₀b, hsb⟩) hab).1)
  · rcases eq_or_ne x a with rfl | hxa
    · have hasync : D.AreAsyncNeighbors s₀ x b := by
        rw [areAsyncNeighbors_iff_adj]
        exact ⟨ha_ne.symm, hb_ne.symm, .inl has₀, .inr hs₀b,
          .inl fun hiff ↦ hsb (hiff.mp has₀)⟩
      rcases ((toSimpleGraphInclusive_adj D x b).mp (hwqt hasync)).2 with hxb | hbx
      · exact hnab hxb
      · exact hsb (hx hbx hsx.2 hb_ne)
    · have hax := (hs₀ ((symmPart_adj D a s₀).mpr ⟨has₀, hsa⟩)
        ((symmPart_adj D s₀ x).mpr hsx) hxa.symm).1
      by_cases hxb : D.Adj x b
      · exact hnab (hx hax hxb hab)
      · have hasync : D.AreAsyncNeighbors s₀ x b := by
          rw [areAsyncNeighbors_iff_adj]
          exact ⟨hx_ne.symm, hb_ne.symm, .inl hsx.2, .inr hs₀b,
            .inl fun hiff ↦ hsb (hiff.mp hsx.2)⟩
        have hbx : D.Adj b x :=
          (((toSimpleGraphInclusive_adj D x b).mp (hwqt hasync)).2).resolve_left hxb
        exact hsb (hx hbx hsx.2 hb_ne)
  · rcases eq_or_ne x b with rfl | hxb
    · have hasync : D.AreAsyncNeighbors s₀ a x := by
        rw [areAsyncNeighbors_iff_adj]
        exact ⟨ha_ne.symm, hb_ne.symm, .inl has₀, .inr hs₀b,
          .inr fun hiff ↦ hsa (hiff.mpr hs₀b)⟩
      rcases ((toSimpleGraphInclusive_adj D a x).mp (hwqt hasync)).2 with hax | hxa
      · exact hnab hax
      · exact hsa (hx hsx.1 hxa ha_ne.symm)
    · have hxb' := (hs₀ ((symmPart_adj D x s₀).mpr hsx.symm)
        ((symmPart_adj D s₀ b).mpr ⟨hs₀b, hsb⟩) hxb).1
      by_cases hax : D.Adj a x
      · exact hnab (hx hax hxb' hab)
      · have hasync : D.AreAsyncNeighbors s₀ a x := by
          rw [areAsyncNeighbors_iff_adj]
          exact ⟨ha_ne.symm, hx_ne.symm, .inl has₀, .inr hsx.1,
            .inr fun hiff ↦ hsa (hiff.mpr hsx.1)⟩
        have hxa : D.Adj x a :=
          (((toSimpleGraphInclusive_adj D a x).mp (hwqt hasync)).2).resolve_left hax
        exact hsa (hx hsx.1 hxa ha_ne.symm)
  · have hasync : D.AreAsyncNeighbors s₀ a b := by
      rw [areAsyncNeighbors_iff_adj]
      exact ⟨ha_ne.symm, hb_ne.symm, .inl has₀, .inr hs₀b,
        .inl fun hiff ↦ hsb (hiff.mp has₀)⟩
    have hba : D.Adj b a :=
      (((toSimpleGraphInclusive_adj D a b).mp (hwqt hasync)).2).resolve_left hnab
    have hnc : ¬ (D.induce ({s₀, a, b} : Set V)).IsChordal := by
      let _ : Nonempty ↥({s₀, a, b} : Set V) := ⟨⟨s₀, by simp⟩⟩
      apply not_isChordal_of_forall_not_isDiSimplicial
      rintro ⟨v, hv⟩ hvs
      rw [isDiSimplicial_iff] at hvs
      simp only [induce_adj] at hvs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact hnab (hvs (u := ⟨a, by simp⟩) (w := ⟨b, by simp⟩) has₀ hs₀b
          (by simpa [Subtype.ext_iff] using hab))
      · exact hsb (hvs (u := ⟨b, by simp⟩) (w := ⟨s₀, by simp⟩) hba has₀
          (by simpa [Subtype.ext_iff] using hb_ne))
      · exact hsa (hvs (u := ⟨s₀, by simp⟩) (w := ⟨a, by simp⟩) hs₀b hba
          (by simpa [Subtype.ext_iff] using ha_ne.symm))
    exact hnc (hch.induce _)

end Avoidance

/-! ### 3. Main Chordality Characterizations -/

section MainCharacterizations
universe u

private lemma isDiSimplicial_of_iso_subst {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {w : W} (hw : E.IsDiSimplicial w) : D.IsDiSimplicial (φ.symm w) :=
  (φ.isDiSimplicial_iff (φ.symm w)).mp (by simpa using hw)

private lemma isLoopless_of_embedding {V W : Type*} {D : Digraph V} {E : Digraph W}
    (f : D.Embedding E) (hEL : E.IsLoopless) : D.IsLoopless :=
  fun v hv ↦ hEL.not_adj_self (f v) (f.map_rel_iff.mpr hv)

/-- Every finite nonempty loopless weakly quasi-transitive digraph whose symmetric part is chordal
and which is free of the four Meister–Telle forbidden semicomplete subdigraphs possesses a
di-simplicial vertex. -/
theorem IsWeaklyQuasiTransitive.exists_isDiSimplicial {V : Type u} [Finite V] [Nonempty V]
    {D : Digraph V} (hL : D.IsLoopless) (hwqt : D.IsWeaklyQuasiTransitive)
    (hS : D.symmPart.IsChordal) (hfree : D.IsForbiddenSemicompleteFree) :
    ∃ v : V, D.IsDiSimplicial v := by
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [Nonempty W] (E : Digraph W),
      Fintype.card W = n → E.IsLoopless → E.IsWeaklyQuasiTransitive →
      E.symmPart.IsChordal → E.IsForbiddenSemicompleteFree → ∃ v : W, E.IsDiSimplicial v from
    h (Fintype.card V) D rfl hL hwqt hS hfree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ E hcard hEL hEwqt hES hEfree
    have chordal_of_card_lt : ∀ {U : Type u} [Fintype U] (F : Digraph U),
        Fintype.card U < n → F.IsLoopless → F.IsWeaklyQuasiTransitive →
        F.symmPart.IsChordal → F.IsForbiddenSemicompleteFree → F.IsChordal := by
      intro U _ F hU_lt hFL hFwqt hFS hFfree A hAne
      let _ : Fintype A := Fintype.ofFinite A
      have : Nonempty A := hAne.to_subtype
      exact ih _ (lt_of_le_of_lt (Fintype.card_subtype_le _) hU_lt) (F.induce A) rfl
        (hFL.induce A) (hFwqt.induce A) (symmPart_induce F A ▸ hFS.induce A)
        (hFfree.induce A)
    by_cases hsemi : E.IsSemicomplete
    · exact ((hsemi.isChordal_iff).mpr ⟨hES, hEfree⟩).exists_isDiSimplicial
    · by_cases hqt : E.IsQuasiTransitive
      · by_cases hsc : E.IsStronglyConnected
        · have hnt : Nontrivial W := by
            rw [← not_subsingleton_iff_nontrivial]
            intro hss
            exact hsemi ⟨hEL, fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
          obtain ⟨m, U, _, S, H, hm2, hSL, _, hSsem, hHinfo, hsymmU, ⟨φ⟩⟩ :=
            hqt.exists_subst_of_isStronglyConnected hsc
          have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
          let f : ∀ i : Fin m, U i := fun i ↦ (hHinfo i).1.some
          have hsubL : (S.subst H).IsLoopless := φ.isLoopless_iff.mp hEL
          have hHL : ∀ i, (H i).IsLoopless := (subst_isLoopless S H).mp hsubL
          let gE : S.Embedding E := (hSL.sectionEmbedding hHL f).trans φ.symm.toRelEmbedding
          have hS_ch : S.IsChordal :=
            (hSsem.isChordal_iff).mpr ⟨gE.symmPart.isChordal hES,
              gE.isForbiddenSemicompleteFree hEfree⟩
          obtain ⟨j, hj⟩ := hS_ch.exists_isDiSimplicial
          have : Nonempty (U j) := (hHinfo j).1
          let fj : (H j).Embedding E := (S.fiberEmbedding H j).trans φ.symm.toRelEmbedding
          obtain ⟨x, hx⟩ := ih _ (hcard ▸ (hHinfo j).2.2.2) (H j) rfl
            (isLoopless_of_embedding fj hEL) (fj.isWeaklyQuasiTransitive hEwqt)
            (fj.symmPart.isChordal hES) (fj.isForbiddenSemicompleteFree hEfree)
          have hds := hj.subst_of_forall_subsingleton hx
            fun i hij hsymm_ij ↦ hsymmU i j hij ((symmPart_adj S i j).mp hsymm_ij).1
              ((symmPart_adj S i j).mp hsymm_ij).2
          exact ⟨φ.symm ⟨j, x⟩, isDiSimplicial_of_iso_subst φ hds⟩
        · obtain ⟨m, U, _, T, H, hm2, hT, hHinfo, ⟨φ⟩⟩ :=
            hqt.exists_subst_of_not_isStronglyConnected hsc
          have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
          obtain ⟨j, hj⟩ := hT.isChordal.exists_isDiSimplicial
          have : Nonempty (U j) := (hHinfo j).1
          let fj : (H j).Embedding E := (T.fiberEmbedding H j).trans φ.symm.toRelEmbedding
          obtain ⟨x, hx⟩ := ih _ (hcard ▸ (hHinfo j).2.2.2) (H j) rfl
            (isLoopless_of_embedding fj hEL) (fj.isWeaklyQuasiTransitive hEwqt)
            (fj.symmPart.isChordal hES) (fj.isForbiddenSemicompleteFree hEfree)
          exact ⟨φ.symm ⟨j, x⟩,
            isDiSimplicial_of_iso_subst φ (hj.subst_of_isOriented hT.isOriented hx)⟩
      · by_cases hsymm : E.IsSymmetric
        · exact (symmPart_of_isSymmetric hsymm ▸ hES).exists_isDiSimplicial
        · obtain ⟨M, hM⟩ := hEwqt.exists_isNontrivialModule hqt hsymm
          obtain ⟨s₀, hs₀⟩ := hM.nonempty
          let u₀ : ↥(insert s₀ Mᶜ) := ⟨s₀, Set.mem_insert s₀ Mᶜ⟩
          let D' := E.induce (insert s₀ Mᶜ)
          let H : ∀ u : ↥(insert s₀ Mᶜ), Digraph ↥(moduleFiber M s₀ u) :=
            fun u ↦ E.induce (moduleFiber M s₀ u)
          let φ := E.moduleContractIso hM.1 hs₀
          let _ : Fintype ↥(insert s₀ Mᶜ) := Fintype.ofFinite _
          let _ : ∀ u : ↥(insert s₀ Mᶜ), Fintype ↥(moduleFiber M s₀ u) :=
            fun _ ↦ Fintype.ofFinite _
          have hD'_ch : D'.IsChordal :=
            chordal_of_card_lt D' (hcard ▸ card_quotient_lt_of_isNontrivialModule hM s₀)
              (hEL.induce _) (hEwqt.induce _) (symmPart_induce E _ ▸ hES.induce _)
              (hEfree.induce _)
          have hH_ch : ∀ u, (H u).IsChordal := fun u ↦
            chordal_of_card_lt (H u) (hcard ▸ card_moduleFiber_lt_of_isNontrivialModule hM s₀ u)
              (hEL.induce _) (hEwqt.induce _) (symmPart_induce E _ ▸ hES.induce _)
              (hEfree.induce _)
          have hneH : ∀ u : ↥(insert s₀ Mᶜ), Nonempty ↥(moduleFiber M s₀ u) := fun u ↦ by
            by_cases hu : u.val = s₀
            · exact ⟨⟨s₀, (moduleFiber_eq_of_eq hu).symm ▸ hs₀⟩⟩
            · exact ⟨⟨u.val, (moduleFiber_of_ne hu).symm ▸ Set.mem_singleton u.val⟩⟩
          have hsub_ne : ∀ u : ↥(insert s₀ Mᶜ), u ≠ u₀ → Subsingleton ↥(moduleFiber M s₀ u) := by
            intro u hu
            have hu_ne : u.val ≠ s₀ := fun h ↦ hu (Subtype.ext h)
            rw [moduleFiber_of_ne hu_ne]
            infer_instance
          have : Nonempty ↥(insert s₀ Mᶜ) := ⟨u₀⟩
          by_cases hall : ∀ ⦃a b : ↥(moduleFiber M s₀ u₀)⦄, a ≠ b → (H u₀).Adj a b
          · obtain ⟨j, hj⟩ := hD'_ch.exists_isDiSimplicial
            have : Nonempty ↥(moduleFiber M s₀ j) := hneH j
            obtain ⟨x, hx⟩ := (hH_ch j).exists_isDiSimplicial
            have hds := hj.subst_of_forall_symm_complete hx
              fun i _ _ a b hab ↦ by
                by_cases hi : i = u₀
                · subst hi; exact hall hab
                · exact (hab ((hsub_ne i hi).elim a b)).elim
            exact ⟨φ.symm ⟨j, x⟩, isDiSimplicial_of_iso_subst φ hds⟩
          · push Not at hall
            obtain ⟨a, b, hab, hnab⟩ := hall
            have hsub_symm_ch : (D'.subst H).symmPart.IsChordal :=
              (φ.symmPart.isChordal_iff).mp hES
            have hu₀_symm : D'.symmPart.IsDiSimplicial u₀ :=
              symmPart_isDiSimplicial_of_subst_isChordal_symmPart hsub_symm_ch hneH
                ⟨a, b, hab, fun h ↦ hnab h.1⟩
            obtain ⟨j, hj, hnadj⟩ :=
              (hEwqt.induce _).exists_isDiSimplicial_not_symmPart_adj (hEL.induce _) hD'_ch
                hu₀_symm
            have : Nonempty ↥(moduleFiber M s₀ j) := hneH j
            obtain ⟨x, hx⟩ := (hH_ch j).exists_isDiSimplicial
            have hds := hj.subst_of_forall_subsingleton hx
              fun i _ hij ↦ hsub_ne i fun hiu ↦ hnadj (hiu ▸ hij)
            exact ⟨φ.symm ⟨j, x⟩, isDiSimplicial_of_iso_subst φ hds⟩

/-- **Chordality characterization for finite loopless weakly quasi-transitive digraphs**:
`D` is chordal if and only if its symmetric part `D.symmPart` is chordal and `D` is free of the
four Meister–Telle forbidden semicomplete subdigraphs. -/
theorem IsWeaklyQuasiTransitive.isChordal_iff {V : Type*} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hwqt : D.IsWeaklyQuasiTransitive) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ D.IsForbiddenSemicompleteFree := by
  refine ⟨fun hD ↦ ⟨hD.isChordal_symmPart, hD.isForbiddenSemicompleteFree⟩,
    fun ⟨hS, hfree⟩ A hAne ↦ ?_⟩
  have : Nonempty A := hAne.to_subtype
  exact (hwqt.induce A).exists_isDiSimplicial (hL.induce A) (symmPart_induce D A ▸ hS.induce A)
    (hfree.induce A)

/-- **Chordality characterization for finite loopless quasi-transitive digraphs**: `D` is chordal
if and only if `D.symmPart` is chordal and `D` is forbidden-semicomplete-free. -/
theorem IsQuasiTransitive.isChordal_iff {V : Type*} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hqt : D.IsQuasiTransitive) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ D.IsForbiddenSemicompleteFree :=
  hqt.isWeaklyQuasiTransitive.isChordal_iff hL

/-- **Chordality characterization for finite extended semicomplete digraphs**: `D` is chordal
if and only if `D.symmPart` is chordal and `D` is forbidden-semicomplete-free. -/
theorem IsExtendedSemicomplete.isChordal_iff {V : Type*} [Finite V] {D : Digraph V}
    (hext : D.IsExtendedSemicomplete) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ D.IsForbiddenSemicompleteFree :=
  hext.isWeaklyQuasiTransitive.isChordal_iff hext.isLoopless

end MainCharacterizations

/-! ### 4. Symmetric Digraphs and Golumbic Chordal Graph Recovery -/

section GolumbicRecovery

/-- `forbiddenSemA` is not symmetric. -/
theorem not_isSymmetric_forbiddenSemA : ¬ forbiddenSemA.IsSymmetric :=
  fun h ↦ absurd (h (by decide : forbiddenSemA.Adj 0 1)) (by decide)

/-- `forbiddenSemB` is not symmetric. -/
theorem not_isSymmetric_forbiddenSemB : ¬ forbiddenSemB.IsSymmetric :=
  fun h ↦ absurd (h (by decide : forbiddenSemB.Adj 0 1)) (by decide)

/-- `forbiddenSemC` is not symmetric. -/
theorem not_isSymmetric_forbiddenSemC : ¬ forbiddenSemC.IsSymmetric :=
  fun h ↦ absurd (h (by decide : forbiddenSemC.Adj 0 1)) (by decide)

/-- `cycTournamentFinThree` is not symmetric. -/
theorem not_isSymmetric_cycTournamentFinThree : ¬ cycTournamentFinThree.IsSymmetric :=
  fun h ↦ absurd (h (by decide : cycTournamentFinThree.Adj 0 1)) (by decide)

/-- Recovery of Golumbic's induced-cycle characterization of chordal finite simple graphs from the
weakly quasi-transitive chordality characterization applied to `G.toDigraph`. -/
theorem simpleGraph_isChordal_iff_no_induced_cycle_four_le_of_wqt {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.IsChordal ↔ ∀ m : ℕ, 4 ≤ m → IsEmpty (SimpleGraph.cycleGraph m ↪g G) := by
  rw [← isChordal_toDigraph_iff G,
    G.isSymmetric_toDigraph.isWeaklyQuasiTransitive.isChordal_iff G.isLoopless_toDigraph,
    and_iff_left G.isSymmetric_toDigraph.isForbiddenSemicompleteFree,
    symmPart_of_isSymmetric G.isSymmetric_toDigraph,
    isChordal_iff_forall_isEmpty_cycleGraph_embedding_of_isSymmetric G.isSymmetric_toDigraph,
    G.toSimpleGraphInclusive_toDigraph]

end GolumbicRecovery

/-! ### 5. Finite Sharpness and Separation Witnesses -/

section Witnesses

/-- `wqtStrictFinFive` is chordal (witnessed by the identity perfect elimination ordering). -/
theorem isChordal_wqtStrictFinFive : wqtStrictFinFive.IsChordal :=
  IsPerfectElimination.isChordal (σ := Equiv.refl (Fin 5))
    (by rw [isPerfectElimination_iff]; decide)

/-- Sharpness witnesses for `IsDiSimplicial.subst_of_forall_symm_complete`:
1. On `Fin 3`, substituting `T₂` (semicomplete oriented, not symmetric-complete) and `K₁` into `K₂`
   leaves `⟨1, 0⟩` non-di-simplicial even though `1` is di-simplicial in `K₂` and `0` is
   di-simplicial in `K₁`.
2. On `Fin 4`, substituting an edgeless `2`-vertex fiber at a di-simplicial neighbor `0` of `1`
   into `{0 ↔ 1, 0 → 2, 1 → 2}` yields a loopless weakly quasi-transitive chordal digraph in
   which `⟨1, 0⟩` is still not di-simplicial. -/
theorem subst_diSimplicial_sharpness_witnesses :
    (∃ (W₁ : Fin 2 → Type) (D₁ : Digraph (Fin 2)) (H₁ : ∀ i, Digraph (W₁ i)) (x₁ : W₁ 1),
      D₁.IsLoopless ∧ D₁.IsSemicomplete ∧ (∀ i, (H₁ i).IsSemicomplete) ∧
        D₁.IsDiSimplicial 1 ∧ (H₁ 1).IsDiSimplicial x₁ ∧
        ¬ (D₁.subst H₁).IsDiSimplicial ⟨1, x₁⟩) ∧
    (∃ (W₂ : Fin 3 → Type) (D₂ : Digraph (Fin 3)) (H₂ : ∀ i, Digraph (W₂ i)) (x₂ : W₂ 1),
      (D₂.subst H₂).IsLoopless ∧ (D₂.subst H₂).IsWeaklyQuasiTransitive ∧
        (D₂.subst H₂).IsChordal ∧ D₂.IsDiSimplicial 1 ∧ (H₂ 1).IsDiSimplicial x₂ ∧
        ¬ (D₂.subst H₂).IsDiSimplicial ⟨1, x₂⟩) := by
  refine ⟨?_, ?_⟩
  · let W₁ : Fin 2 → Type := fun i ↦ match i with | 0 => Fin 2 | 1 => Fin 1
    let D₁ : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
    let H₁ : ∀ i : Fin 2, Digraph (W₁ i) := fun i ↦ match i with
      | 0 => ofLinearOrder (inferInstance : LinearOrder (Fin 2))
      | 1 => ⊥
    have hD₁L : D₁.IsLoopless := SimpleGraph.isLoopless_toDigraph _
    have hD₁S : D₁.IsSemicomplete := ⟨hD₁L, fun u v huv ↦ .inl huv⟩
    have hH₁S : ∀ i, (H₁ i).IsSemicomplete := fun i ↦ by
      fin_cases i
      · exact (isTournament_ofLinearOrder _).isSemicomplete
      · exact ⟨isLoopless_bot, fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
    have hD₁ds : D₁.IsDiSimplicial 1 := by
      rw [isDiSimplicial_iff]
      intro u w _ _ huw
      fin_cases u <;> fin_cases w <;> simp_all [D₁]
    have hH₁ds : (H₁ 1).IsDiSimplicial (0 : Fin 1) := isDiSimplicial_bot 0
    have hn : ¬ (D₁.subst H₁).IsDiSimplicial ⟨1, (0 : Fin 1)⟩ := by
      intro hds
      have h1 : (D₁.subst H₁).Adj ⟨0, (1 : Fin 2)⟩ ⟨1, (0 : Fin 1)⟩ :=
        (subst_adj_of_ne D₁ H₁ (by decide)).mpr (by simp [D₁])
      have h2 : (D₁.subst H₁).Adj ⟨1, (0 : Fin 1)⟩ ⟨0, (0 : Fin 2)⟩ :=
        (subst_adj_of_ne D₁ H₁ (by decide)).mpr (by simp [D₁])
      have hne : (⟨0, (1 : Fin 2)⟩ : Σ i, W₁ i) ≠ ⟨0, (0 : Fin 2)⟩ := by
        intro heq; exact absurd (eq_of_heq (Sigma.ext_iff.mp heq).2) (by decide)
      have h10 := hds h1 h2 hne
      rw [subst_adj_same] at h10
      change (ofLinearOrder (inferInstance : LinearOrder (Fin 2))).Adj 1 0 at h10
      rw [ofLinearOrder_adj] at h10
      exact absurd h10 (by decide)
    exact ⟨W₁, D₁, H₁, (0 : Fin 1), hD₁L, hD₁S, hH₁S, hD₁ds, hH₁ds, hn⟩
  · let W₂ : Fin 3 → Type := fun i ↦ match i with | 0 => Fin 2 | 1 => Fin 1 | 2 => Fin 1
    let D₂ : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 0), (0, 2), (1, 2)}
    let H₂ : ∀ i : Fin 3, Digraph (W₂ i) := fun _ ↦ ⊥
    have hD₂_adj : ∀ u v : Fin 3, D₂.Adj u v ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
      intro u v
      simp only [D₂, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    let _ : DecidableRel D₂.Adj := fun u v ↦ decidable_of_iff' _ (hD₂_adj u v)
    have hsubL : (D₂.subst H₂).IsLoopless :=
      (subst_isLoopless D₂ H₂).mpr fun i ↦ by fin_cases i <;> exact isLoopless_bot
    have hD₂S : D₂.IsSemicomplete := by decide
    have hsubWQT : (D₂.subst H₂).IsWeaklyQuasiTransitive :=
      subst_isWeaklyQuasiTransitive hD₂S.isWeaklyQuasiTransitive
        fun _ ↦ isWeaklyQuasiTransitive_bot
    let σ : Fin 4 ≃ Σ i, W₂ i :=
      { toFun := ![⟨0, (0 : Fin 2)⟩, ⟨0, (1 : Fin 2)⟩, ⟨1, (0 : Fin 1)⟩, ⟨2, (0 : Fin 1)⟩]
        invFun := fun p ↦ match p with
          | ⟨0, ⟨0, _⟩⟩ => 0
          | ⟨0, ⟨1, _⟩⟩ => 1
          | ⟨1, ⟨0, _⟩⟩ => 2
          | ⟨2, ⟨0, _⟩⟩ => 3
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> fin_cases x <;> rfl }
    have hsub_adj : ∀ p q : Σ i, W₂ i, (D₂.subst H₂).Adj p q ↔ p.1 ≠ q.1 ∧ D₂.Adj p.1 q.1 := by
      intro p q
      rw [subst_adj]
      refine ⟨?_, fun h ↦ .inr h⟩
      rintro (⟨h, hadj⟩ | h)
      · exact False.elim hadj
      · exact h
    have hsubCh : (D₂.subst H₂).IsChordal := by
      refine IsPerfectElimination.isChordal (σ := σ) ?_
      rw [isPerfectElimination_iff]
      simp only [hsub_adj, hD₂_adj]
      decide
    have hD₂ds : D₂.IsDiSimplicial 1 := by decide
    have hH₂ds : (H₂ 1).IsDiSimplicial (0 : Fin 1) := isDiSimplicial_bot 0
    have hn : ¬ (D₂.subst H₂).IsDiSimplicial ⟨1, (0 : Fin 1)⟩ := by
      intro hds
      have h1 : (D₂.subst H₂).Adj ⟨0, (0 : Fin 2)⟩ ⟨1, (0 : Fin 1)⟩ :=
        (subst_adj_of_ne D₂ H₂ (by decide)).mpr (by decide)
      have h2 : (D₂.subst H₂).Adj ⟨1, (0 : Fin 1)⟩ ⟨0, (1 : Fin 2)⟩ :=
        (subst_adj_of_ne D₂ H₂ (by decide)).mpr (by decide)
      have hne : (⟨0, (0 : Fin 2)⟩ : Σ i, W₂ i) ≠ ⟨0, (1 : Fin 2)⟩ := by
        intro heq; exact absurd (eq_of_heq (Sigma.ext_iff.mp heq).2) (by decide)
      have h01 := hds h1 h2 hne
      rw [subst_adj_same] at h01
      exact h01
    exact ⟨W₂, D₂, H₂, (0 : Fin 1), hsubL, hsubWQT, hsubCh, hD₂ds, hH₂ds, hn⟩

/-- Positive and negative chordality witnesses for non-semicomplete weakly quasi-transitive
digraphs:
1. `wqtStrictFinFive` is loopless, weakly quasi-transitive, and chordal, while failing to be
   quasi-transitive, symmetric, extended semicomplete, or locally semicomplete.
2. `(SimpleGraph.cycleGraph 4).toDigraph` is loopless, weakly quasi-transitive, non-semicomplete,
   and forbidden-semicomplete-free, yet its symmetric part fails to be chordal and it is not
   chordal.
3. On `Fin 4`, adding an isolated vertex to `cycTournamentFinThree` yields a loopless, weakly
   quasi-transitive, non-semicomplete digraph whose symmetric part is chordal, yet which is not
   forbidden-semicomplete-free and not chordal. -/
theorem exists_wqt_chordal_and_non_chordal_witnesses :
    (wqtStrictFinFive.IsLoopless ∧ wqtStrictFinFive.IsWeaklyQuasiTransitive ∧
      wqtStrictFinFive.IsChordal ∧ ¬ wqtStrictFinFive.IsQuasiTransitive ∧
      ¬ wqtStrictFinFive.IsSymmetric ∧ ¬ wqtStrictFinFive.IsExtendedSemicomplete ∧
      ¬ wqtStrictFinFive.IsLocallySemicomplete) ∧
    ((SimpleGraph.cycleGraph 4).toDigraph.IsLoopless ∧
      (SimpleGraph.cycleGraph 4).toDigraph.IsWeaklyQuasiTransitive ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsSemicomplete ∧
      (SimpleGraph.cycleGraph 4).toDigraph.IsForbiddenSemicompleteFree ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.symmPart.IsChordal ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsChordal) ∧
    (∃ E : Digraph (Fin 4), E.IsLoopless ∧ E.IsWeaklyQuasiTransitive ∧
      ¬ E.IsSemicomplete ∧ E.symmPart.IsChordal ∧
      ¬ E.IsForbiddenSemicompleteFree ∧ ¬ E.IsChordal) := by
  have hw := exists_wqt_hierarchy_witnesses.1
  have hc4_ns : ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsSemicomplete := by
    intro h
    rcases h.adj_or_adj (by decide : (0 : Fin 4) ≠ 2) with h02 | h20
    · rw [SimpleGraph.toDigraph_adj, SimpleGraph.cycleGraph_adj] at h02
      exact absurd h02 (by decide)
    · rw [SimpleGraph.toDigraph_adj, SimpleGraph.cycleGraph_adj] at h20
      exact absurd h20 (by decide)
  have hc4_nc : ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsChordal := by
    intro hc
    have hgc : (SimpleGraph.cycleGraph 4).IsChordal := (isChordal_toDigraph_iff _).mp hc
    exact ((SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hgc)
      4 le_rfl).false (RelEmbedding.refl _)
  have hc4_sc : ¬ (SimpleGraph.cycleGraph 4).toDigraph.symmPart.IsChordal := by
    rwa [symmPart_of_isSymmetric (SimpleGraph.cycleGraph 4).isSymmetric_toDigraph]
  refine ⟨⟨hw.1, hw.2.1, isChordal_wqtStrictFinFive, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2⟩,
    ⟨(SimpleGraph.cycleGraph 4).isLoopless_toDigraph,
      (SimpleGraph.cycleGraph 4).isSymmetric_toDigraph.isWeaklyQuasiTransitive,
      hc4_ns, (SimpleGraph.cycleGraph 4).isSymmetric_toDigraph.isForbiddenSemicompleteFree,
      hc4_sc, hc4_nc⟩, ?_⟩
  let E : Digraph (Fin 4) := ofArcSet {(0, 1), (1, 2), (2, 0)}
  have hE_adj : ∀ u v : Fin 4, E.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := fun u v ↦ by
    simp only [E, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  let _ : DecidableRel E.Adj := fun u v ↦ decidable_of_iff' _ (hE_adj u v)
  have hEL : E.IsLoopless := by decide
  have hEWQT : E.IsWeaklyQuasiTransitive := by decide
  have hEns : ¬ E.IsSemicomplete := by decide
  have hEor : E.IsOriented := by
    rw [isOriented_iff]
    intro u v huv hvu
    rw [hE_adj] at huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  have hES : E.symmPart.IsChordal := symmPart_of_isOriented hEor ▸ isChordal_bot
  let emb : cycTournamentFinThree.Embedding E :=
    { toFun := Fin.castSucc
      inj' := Fin.castSucc_injective 3
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }
  have hEnfree : ¬ E.IsForbiddenSemicompleteFree :=
    fun h ↦ h.2.2.2.false emb
  have hEnc : ¬ E.IsChordal := fun hch ↦ hEnfree hch.isForbiddenSemicompleteFree
  exact ⟨E, hEL, hEWQT, hEns, hES, hEnfree, hEnc⟩

end Witnesses

end Digraph
