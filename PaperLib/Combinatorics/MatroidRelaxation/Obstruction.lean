module

public import PaperLib.Combinatorics.MatroidRelaxation.BinaryTernaryObstruction
public import PaperLib.Meta.Megatheorem

/-!
# Mayhew–Oporowski–Oxley–Whittle Excluded-Minor Theorem (`IsBinaryOrTernary`)

Formalizes Theorem 1.1 of Mayhew–Oporowski–Oxley–Whittle (2011) as the canonical `megatheorem`
`Matroid.mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction` on top of the canonical obstruction
matroids in `PaperLib.Combinatorics.MatroidRelaxation.BinaryTernaryObstruction`, derives
`@[megatheorem_corollary]` even-ground-size specializations, and proves unconditional base-case
and hypothesis-sharpness theorems under standard Lean axioms.

## Main declarations

- **Mayhew–Oporowski–Oxley–Whittle & corollaries**:
  `IsIso.isExcludedMinorOf_isBinaryOrTernary_iff`,
  `mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction`,
  `ncard_ground_eq_eight_or_twelve_of_isExcludedMinor_even`,
  `isIso_ag32PrimeMatroid_of_isExcludedMinor_ncard_eq_eight`,
  `isIso_t12PrimeMatroid_of_isExcludedMinor_ncard_eq_twelve`,
  `isIso_ag32Prime_or_t12Prime_of_isExcludedMinor_even`.
- **Unconditional base cases & sharpness witnesses (standard Lean axioms)**:
  `isExcludedMinorOf_isBinaryOrTernary_unif_two_five`,
  `isExcludedMinorOf_isBinaryOrTernary_unif_three_five`,
  `isIso_unif_two_five_or_three_five_of_ncard_eq_five_not_isBinaryOrTernary`,
  `isBinaryTernaryObstruction_of_ncard_eq_five_not_isBinaryOrTernary`,
  `not_isExcludedMinorOf_isBinaryOrTernary_unif_two_four`,
  `not_isExcludedMinorOf_isBinaryOrTernary_fanoMatroid`,
  `not_isExcludedMinorOf_isBinaryOrTernary_unif_two_six`, `not_even_ncard_ground_unif_two_five`.

## References

* Suyoung Choi, Mathieu Vallée, *Complement minimally non-totally unimodular matrices*,
  arXiv:2608.08334 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function

namespace Matroid

/-! ### 1. Mayhew–Oporowski–Oxley–Whittle Theorem and Universe-Polymorphic Transfer -/

section MayhewOporowskiOxleyWhittle

universe u v

private lemma iso_exists_strict_minor_isIso {α : Type u} {β : Type v}
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) {M' : Matroid α}
    (hM'M : M' ≤m M) (hM'ne : M' ≠ M) :
    ∃ N' : Matroid β, N' ≤m N ∧ N' ≠ N ∧ M'.IsIso N' := by
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hM'M.exists_eq_contract_delete_disjoint
  let eC := e.contract hC
  have hD' : D ⊆ (M ／ C).E := by rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  refine ⟨N ／ e.image C ＼ eC.image D, contract_delete_isMinor _ _ _, fun hEq ↦ ?_,
    ⟨eC.delete hD'⟩⟩
  have hneCD : C.Nonempty ∨ D.Nonempty := by
    by_contra h; push Not at h; exact hM'ne (by rw [h.1, h.2, contract_empty, delete_empty])
  rcases hneCD with ⟨c, hc⟩ | ⟨d, hd⟩
  · have hyN' : (e.toEquiv ⟨c, hC hc⟩ : β) ∈ (N ／ e.image C ＼ eC.image D).E :=
      hEq.symm ▸ (e.toEquiv ⟨c, hC hc⟩).property
    exact hyN'.1.2 ⟨e.toEquiv ⟨c, hC hc⟩, ⟨⟨c, hC hc⟩, hc, rfl⟩, rfl⟩
  · have hyC : (eC.toEquiv ⟨d, hD' hd⟩ : β) ∈ (N ／ e.image C).E :=
      (eC.toEquiv ⟨d, hD' hd⟩).property
    have hyN : (eC.toEquiv ⟨d, hD' hd⟩ : β) ∈ N.E :=
      ((contract_ground N (e.image C)).subset hyC).1
    have hyN' : (eC.toEquiv ⟨d, hD' hd⟩ : β) ∈ (N ／ e.image C ＼ eC.image D).E :=
      hEq.symm ▸ hyN
    exact hyN'.2 ⟨eC.toEquiv ⟨d, hD' hd⟩, ⟨⟨d, hD' hd⟩, hd, rfl⟩, rfl⟩

/-- Being an excluded minor for `IsBinaryOrTernary` is invariant under matroid isomorphisms across
arbitrary universes. -/
theorem IsIso.isExcludedMinorOf_isBinaryOrTernary_iff {α : Type u} {β : Type v}
    {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    IsExcludedMinorOf (fun {_} K ↦ K.IsBinaryOrTernary) M ↔
      IsExcludedMinorOf (fun {_} K ↦ K.IsBinaryOrTernary) N := by
  obtain ⟨e⟩ := h
  refine ⟨fun ⟨hnM, hminM⟩ ↦ ⟨fun hN ↦ hnM (e.isBinaryOrTernary_iff.mpr hN),
      fun N' hN'N hN'ne ↦ ?_⟩,
    fun ⟨hnN, hminN⟩ ↦ ⟨fun hM ↦ hnN (e.isBinaryOrTernary_iff.mp hM),
      fun M' hM'M hM'ne ↦ ?_⟩⟩
  · obtain ⟨M', hM'M, hM'ne, hIso⟩ := iso_exists_strict_minor_isIso e.symm hN'N hN'ne
    exact hIso.isBinaryOrTernary_iff.mpr (hminM hM'M hM'ne)
  · obtain ⟨N', hN'N, hN'ne, hIso⟩ := iso_exists_strict_minor_isIso e hM'M hM'ne
    exact hIso.isBinaryOrTernary_iff.mpr (hminN hN'N hN'ne)

/-- **Mayhew–Oporowski–Oxley–Whittle Theorem (2011, Theorem 1.1)**: every finite excluded minor
`M` for the class of binary-or-ternary matroids is isomorphic to one of the eight canonical
obstruction matroids ($U_{2,5}$, $U_{3,5}$, $U_{2,4} \oplus F_7$, $U_{2,4} \oplus F_7^*$,
$U_{2,4} \oplus_2 F_7$, $U_{2,4} \oplus_2 F_7^*$, $\mathrm{AG}(3,2)'$, $T_{12}'$).

Citation: D. Mayhew, B. Oporowski, J. Oxley, and G. Whittle, *The excluded minors for the class of
matroids that are binary or ternary*, *European J. Combin.* **32** (2011), no. 6, 891–930,
Theorem 1.1. -/
megatheorem mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction
    {α : Type u} {M : Matroid α} [M.Finite]
    (hEx : IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) M) :
    M.IsBinaryTernaryObstruction

/-- Under Mayhew–Oporowski–Oxley–Whittle (2011), every finite even-ground-size excluded minor for
`IsBinaryOrTernary` has ground cardinality `8` or `12`. -/
@[megatheorem_corollary]
theorem ncard_ground_eq_eight_or_twelve_of_isExcludedMinor_even
    {α : Type u} {M : Matroid α} [M.Finite]
    (hEx : IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) M) (heven : Even M.E.ncard) :
    M.E.ncard = 8 ∨ M.E.ncard = 12 :=
  (mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction
    hEx).ncard_ground_eq_eight_or_twelve_of_even heven

/-- Under Mayhew–Oporowski–Oxley–Whittle (2011), every finite excluded minor for
`IsBinaryOrTernary` on `8` elements is isomorphic to $\mathrm{AG}(3, 2)'$. -/
@[megatheorem_corollary]
theorem isIso_ag32PrimeMatroid_of_isExcludedMinor_ncard_eq_eight
    {α : Type u} {M : Matroid α} [M.Finite]
    (hEx : IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) M) (h8 : M.E.ncard = 8) :
    M.IsIso ag32PrimeMatroid :=
  (mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction
    hEx).isIso_ag32PrimeMatroid_of_ncard_eq_eight h8

/-- Under Mayhew–Oporowski–Oxley–Whittle (2011), every finite excluded minor for
`IsBinaryOrTernary` on `12` elements is isomorphic to $T_{12}'$. -/
@[megatheorem_corollary]
theorem isIso_t12PrimeMatroid_of_isExcludedMinor_ncard_eq_twelve
    {α : Type u} {M : Matroid α} [M.Finite]
    (hEx : IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) M) (h12 : M.E.ncard = 12) :
    M.IsIso t12PrimeMatroid :=
  (mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction
    hEx).isIso_t12PrimeMatroid_of_ncard_eq_twelve h12

/-- Under Mayhew–Oporowski–Oxley–Whittle (2011), every finite even-ground-size excluded minor for
`IsBinaryOrTernary` is isomorphic to $\mathrm{AG}(3, 2)'$ or $T_{12}'$. -/
@[megatheorem_corollary]
theorem isIso_ag32Prime_or_t12Prime_of_isExcludedMinor_even
    {α : Type u} {M : Matroid α} [M.Finite]
    (hEx : IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) M) (heven : Even M.E.ncard) :
    M.IsIso ag32PrimeMatroid ∨ M.IsIso t12PrimeMatroid :=
  (mayhewOporowskiOxleyWhittle_isBinaryTernaryObstruction
    hEx).isIso_ag32Prime_or_t12Prime_of_even heven

end MayhewOporowskiOxleyWhittle

/-! ### 2. Unconditional Base Cases, Sharpness Counterexamples, and Witnesses -/

section BaseCasesAndSharpness

private lemma isBinary_unif_one_four : (unif 1 4).IsBinary := by
  let v : Fin 4 → Fin 1 → ZMod 2 := fun _ _ ↦ 1
  refine IsRepresentableOver.of_vectorMatroid (v := v) (ext_indep rfl fun I _ ↦ ?_)
  rw [unif_ground, unif_indep_iff, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  refine ⟨fun hI ↦ ?_, fun hli ↦ by_contra fun hgt ↦ ?_⟩
  · have hsub := encard_le_one_iff_subsingleton.mp hI
    have := Set.toFinite I; have := Fintype.ofFinite I
    refine Fintype.linearIndependent_iff.mpr fun c hsum x₀ ↦ ?_
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ absurd (Subtype.ext (hsub x.property x₀.property)) hx)
      (fun h ↦ absurd (Finset.mem_univ x₀) h)] at hsum
    simpa [v] using congr_fun hsum 0
  · obtain ⟨a, b, ha, hb, hab⟩ := one_lt_encard_iff.mp (lt_of_not_ge hgt)
    let x₁ : I := ⟨a, ha⟩; let x₂ : I := ⟨b, hb⟩
    have hxne : x₁ ≠ x₂ := fun h ↦ hab (congr_arg Subtype.val h)
    have hsum : ∑ x ∈ ({x₁, x₂} : Finset I), (1 : ZMod 2) • v x.val = 0 := by
      rw [Finset.sum_pair hxne]; ext; exact (by decide : (1 : ZMod 2) + 1 = 0)
    exact one_ne_zero (linearIndependent_iff'.mp hli {x₁, x₂} (fun _ ↦ 1) hsum x₁ (by simp))

private lemma exists_one_elem_minor_of_isStrictMinor' {α : Type*} {M N : Matroid α}
    (hN : N <m M) : ∃ e ∈ M.E, N ≤m M ／ {e} ∨ N ≤m M ＼ {e} := by
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hN.isMinor.exists_eq_contract_delete_disjoint
  have hne : C.Nonempty ∨ D.Nonempty := by
    by_contra h; push Not at h; exact hN.ne (by rw [h.1, h.2, contract_empty, delete_empty])
  rcases hne with ⟨c, hc⟩ | ⟨d, hd⟩
  · refine ⟨c, hC hc, Or.inl ?_⟩
    rw [show M ／ C ＼ D = (M ／ {c}) ／ (C \ {c}) ＼ D by
      rw [contract_contract, singleton_union, insert_sdiff_singleton, insert_eq_of_mem hc]]
    exact contract_delete_isMinor _ _ _
  · refine ⟨d, hD hd, Or.inr ?_⟩
    rw [show M ／ C ＼ D = (M ＼ {d}) ／ C ＼ (D \ {d}) by
      rw [← contract_delete_comm _ (hCD.mono_right (singleton_subset_iff.mpr hd)), delete_delete,
        singleton_union, insert_sdiff_singleton, insert_eq_of_mem hd]]
    exact contract_delete_isMinor _ _ _

/-- **Base Case ($U_{2, 5}$)**: unconditionally under standard Lean axioms, `unif 2 5` is an
excluded minor for `Matroid.IsBinaryOrTernary`. -/
theorem isExcludedMinorOf_isBinaryOrTernary_unif_two_five :
    IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) (unif 2 5) := by
  refine ⟨not_isBinaryOrTernary_unif_two_five, fun M' hM' hne ↦ ?_⟩
  obtain ⟨e, _, hc | hd⟩ :=
    exists_one_elem_minor_of_isStrictMinor' (isStrictMinor_iff_isMinor_ne.mpr ⟨hM', hne⟩)
  · exact ((unifContractElemIso 1 4 e).isBinaryOrTernary_iff.mpr
      isBinary_unif_one_four.isBinaryOrTernary).minor hc
  · exact ((unifDeleteElemIso 2 4 e).isBinaryOrTernary_iff.mpr
      isTernary_unif_two_four.isBinaryOrTernary).minor hd

/-- **Base Case ($U_{3, 5}$)**: unconditionally under standard Lean axioms, `unif 3 5` is an
excluded minor for `Matroid.IsBinaryOrTernary`. -/
theorem isExcludedMinorOf_isBinaryOrTernary_unif_three_five :
    IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) (unif 3 5) := by
  refine ⟨not_isBinaryOrTernary_unif_three_five, fun M' hM' hne ↦ ?_⟩
  have : M'.Finite := ⟨(unif 3 5).ground_finite.subset hM'.subset⟩
  obtain ⟨C, D, _, _, hCD, rfl⟩ := hM'.exists_eq_contract_delete_disjoint
  have hM'dual : (unif 3 5 ／ C ＼ D)✶ ≤m unif 2 5 := by
    rw [dual_delete, dual_contract, ← contract_delete_comm _ hCD.symm,
      ← unif_two_five_dual_eq, dual_dual]
    exact contract_delete_isMinor _ _ _
  have hne' : (unif 3 5 ／ C ＼ D)✶ ≠ unif 2 5 := fun hEq ↦
    hne (by rw [← (unif 3 5 ／ C ＼ D).dual_dual, hEq, unif_two_five_dual_eq])
  exact isBinaryOrTernary_dual_iff.mp
    (isExcludedMinorOf_isBinaryOrTernary_unif_two_five.2 hM'dual hne')

private lemma isTernary_of_isSeparator_singleton {α : Type*} (M : Matroid α) (e : α)
    (hsep : M.IsSeparator {e}) (hdel : (M ＼ {e}).IsIso (unif 2 4)) : M.IsTernary := by
  classical
  have h1 : (M ↾ {e}).IsTernary := by
    by_cases he : M.Indep {e}
    · have hEq : M ↾ {e} = freeOn {e} := ext_indep (by rw [restrict_ground_eq, freeOn_ground])
        fun I hI ↦ by
          rw [restrict_ground_eq] at hI
          rw [restrict_indep_iff, freeOn_indep_iff]
          rcases subset_singleton_iff_eq.mp hI with rfl | rfl <;>
            simp [M.empty_indep, he, hI]
      exact hEq ▸ isTernary_freeOn {e}
    · refine IsRepresentableOver.of_vectorMatroid (v := fun _ ↦ (0 : Fin 1 → ZMod 3))
        (ext_indep rfl fun I hI ↦ ?_)
      rw [restrict_ground_eq] at hI
      rw [restrict_indep_iff, vectorMatroid_indep_iff, restrict_ground_eq, and_iff_left hI,
        and_iff_right hI]
      rcases subset_singleton_iff_eq.mp hI with rfl | rfl
      · exact ⟨fun _ ↦ linearIndependent_empty_type, fun _ ↦ M.empty_indep⟩
      · exact iff_of_false he fun hli ↦ one_ne_zero (linearIndependent_iff'.mp hli
          {⟨e, mem_singleton e⟩} (fun _ ↦ 1) (by simp) ⟨e, mem_singleton e⟩ (by simp))
  rw [delete_eq_restrict] at hdel; rw [hsep.eq_disjointSum]
  exact h1.disjointSum disjoint_sdiff_right (hdel.isTernary_iff.mpr isTernary_unif_two_four)

private lemma isTernary_of_parallel_deleteElem {α : Type*} {M : Matroid α} {e t : α}
    (hpar : M.Parallel e t) (hne : e ≠ t) (hdel : (M ＼ {e}).IsTernary) : M.IsTernary := by
  classical
  rw [isTernary_iff, isRepresentableOver_def] at hdel
  obtain ⟨v₀, hv₀⟩ := hdel
  let f : α → α := fun x ↦ if x = e then t else x
  rw [isTernary_iff]
  refine IsRepresentableOver.of_vectorMatroid (v := v₀ ∘ f) (ext_indep rfl fun I hIE ↦ ?_)
  rw [vectorMatroid_indep_iff, and_iff_right hIE]
  by_cases heI : e ∈ I
  · by_cases htI : t ∈ I
    · refine iff_of_false (fun hI ↦ ((parallel_iff_isCircuit_of_ne hne).mp hpar).not_indep
        (hI.subset (pair_subset heI htI))) fun hli ↦ hne ?_
      have hEq : (⟨e, heI⟩ : I) = ⟨t, htI⟩ := hli.injective (congr_arg v₀ (by simp [f]))
      exact congr_arg Subtype.val hEq
    · have hInj : Set.InjOn f I := fun x hx y hy hxy ↦ by
        by_cases hxe : x = e <;> by_cases hye : y = e
        · exact hxe.trans hye.symm
        · simp only [f, hxe, ↓reduceIte, hye] at hxy; exact absurd (hxy ▸ hy) htI
        · simp only [f, hxe, ↓reduceIte, hye] at hxy; exact absurd (hxy.symm ▸ hx) htI
        · simpa [f, hxe, hye] using hxy
      let eIJ : I ≃ (f '' I : Set α) := Equiv.Set.imageOfInjOn f I hInj
      have hfI_sub : f '' I ⊆ (M ＼ {e}).E := by
        rintro _ ⟨x, hxI, rfl⟩; by_cases hxe : x = e
        · simp [f, hxe, delete_ground, hpar.mem_ground_right, hne.symm]
        · simp [f, hxe, delete_ground, hIE hxI]
      have hcomp : (fun x : I ↦ (v₀ ∘ f) x.val) = (fun y : (f '' I : Set α) ↦ v₀ y.val) ∘ eIJ := rfl
      rw [hcomp, linearIndependent_equiv eIJ]
      have hv₀_ind : (M ＼ {e}).Indep (f '' I) ↔
          LinearIndependent (ZMod 3) (fun y : (f '' I : Set α) ↦ v₀ y.val) := by
        conv_lhs => rw [hv₀, vectorMatroid_indep_iff, and_iff_right hfI_sub]
      have hdisj : Disjoint (f '' I) {e} := disjoint_singleton_right.mpr fun ⟨x, _, hfx⟩ ↦ by
        by_cases hxe : x = e <;> simp [f, hxe, hne.symm] at hfx
      rw [← hv₀_ind, delete_indep_iff, and_iff_left hdisj]
      let K := I \ {e}
      have hI_eq : I = insert e K := by ext x; by_cases hx : x = e <;> simp [K, hx, heI]
      have hfI_eq : f '' I = insert t K := by
        ext y; refine ⟨fun ⟨x, hxI, hxy⟩ ↦ ?_, ?_⟩
        · by_cases hxe : x = e
          · left; subst hxe; simpa [f] using hxy.symm
          · right; simp only [f, hxe, ↓reduceIte] at hxy; subst hxy; exact ⟨hxI, hxe⟩
        · rintro (rfl | ⟨hyI, hye⟩)
          · exact ⟨e, heI, by simp [f]⟩
          · exact ⟨y, hyI, by simp [f, show y ≠ e from hye]⟩
      have hcl : e ∈ M.closure K ↔ t ∈ M.closure K :=
        ⟨fun h ↦ M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h)
            (hpar.closure_eq ▸ M.mem_closure_self t hpar.mem_ground_right),
         fun h ↦ M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h)
            (hpar.closure_eq.symm ▸ M.mem_closure_self e hpar.mem_ground_left)⟩
      conv_lhs => rw [hI_eq]
      conv_rhs => rw [hfI_eq]
      rw [insert_indep_iff, insert_indep_iff, mem_sdiff, mem_sdiff, hcl]
      simp [K, hpar.mem_ground_left, hpar.mem_ground_right, htI]
  · have hIsub : I ⊆ (M ＼ {e}).E := by rw [delete_ground]; exact subset_sdiff_singleton hIE heI
    have hv₀_ind : (M ＼ {e}).Indep I ↔
        LinearIndependent (ZMod 3) (fun x : I ↦ v₀ x.val) := by
      conv_lhs => rw [hv₀, vectorMatroid_indep_iff, and_iff_right hIsub]
    have hveq : (fun x : I ↦ (v₀ ∘ f) x.val) = (fun x : I ↦ v₀ x.val) := funext fun x ↦ by
      dsimp only [Function.comp_apply, f]
      split_ifs with hx
      · exact absurd (hx ▸ x.property) heI
      · rfl
    rw [hveq, ← hv₀_ind, delete_indep_iff, and_iff_left (disjoint_singleton_right.mpr heI)]

private lemma deleteElem_unif_two_four_indep_iff {α : Type*} {M : Matroid α} [M.Finite]
    {e : α} (isoDel : (M ＼ {e}).Iso (unif 2 4)) {J : Set α} (hJE : J ⊆ M.E \ {e}) :
    M.Indep J ↔ J.ncard ≤ 2 := by
  have hJfin : J.Finite := (M.ground_finite.subset sdiff_subset).subset hJE
  have h1 : (M ＼ {e}).Indep J ↔ M.Indep J := by
    rw [delete_eq_restrict, restrict_indep_iff, and_iff_left hJE]
  rw [← h1, ← isoDel.indep_image_iff (by simpa using hJE), unif_indep_iff]
  have himg : (isoDel.image J).encard = J.encard := by
    rw [Iso.image_def, Subtype.val_injective.encard_image, isoDel.toEquiv.injective.encard_image,
      ← Subtype.val_injective.encard_image, Subtype.image_preimage_coe, delete_ground,
      inter_eq_self_of_subset_right hJE]
  rw [himg, ← hJfin.cast_ncard_eq]; exact Nat.cast_le

private lemma isIso_unif_two_five_of_deleteElem_isIso {α : Type*} {M : Matroid α} [M.Finite]
    (h5 : M.E.ncard = 5) (hn : ¬ M.IsBinaryOrTernary) {e : α} (he : e ∈ M.E)
    (hdel : (M ＼ {e}).IsIso (unif 2 4)) : M.IsIso (unif 2 5) := by
  classical
  have hnc : ¬ M.IsColoop e := fun hc ↦
    hn (isTernary_of_isSeparator_singleton M e hc.isSeparator_singleton hdel).isBinaryOrTernary
  have hnl : ¬ M.IsLoop e := fun hl ↦
    hn (isTernary_of_isSeparator_singleton M e hl.isSeparator_singleton hdel).isBinaryOrTernary
  have he_nl : M.IsNonloop e := (not_isLoop_iff he).mp hnl
  obtain ⟨isoDel⟩ := hdel
  have hrk : M.rank = 2 := by
    rw [← deleteElem_rank_eq_of_not_isColoop hnc, isoDel.rank_eq, unif_rank_eq]; decide
  have hdel_ind : ∀ {J : Set α}, J ⊆ M.E \ {e} → (M.Indep J ↔ J.ncard ≤ 2) :=
    fun hJE ↦ deleteElem_unif_two_four_indep_iff isoDel hJE
  by_cases hpar : ∃ t ∈ M.E \ {e}, ¬ M.Indep {e, t}
  · obtain ⟨t, ht, hnot⟩ := hpar
    have ht_nl : M.IsNonloop t := by
      rw [← indep_singleton]; exact (hdel_ind (singleton_subset_iff.mpr ht)).mpr (by simp)
    have hpar_et : M.Parallel e t :=
      ⟨he_nl, ht_nl, (he_nl.closure_eq_closure_iff_eq_or_dep ht_nl).mpr (Or.inr hnot)⟩
    exact False.elim (hn (isTernary_of_parallel_deleteElem hpar_et (Ne.symm ht.2)
      (isoDel.isTernary_iff.mpr isTernary_unif_two_four)).isBinaryOrTernary)
  · push Not at hpar
    have : Finite M.E := M.ground_finite.to_subtype
    let eFin : M.E ≃ Fin 5 := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, h5])
    let g : M.E ≃ (unif 2 5).E :=
      { toFun := fun x ↦ ⟨eFin x, mem_univ _⟩, invFun := fun y ↦ eFin.symm y.val
        left_inv := eFin.symm_apply_apply
        right_inv := fun y ↦ Subtype.ext (eFin.apply_symm_apply y.val) }
    refine ⟨Iso.ofForallIndep g fun I ↦ ?_⟩
    have hIfin : (Subtype.val '' I).Finite :=
      M.ground_finite.subset (Subtype.coe_image_subset M.E I)
    have himg : (Subtype.val '' (g '' I)).encard = (Subtype.val '' I).encard := by
      rw [Subtype.val_injective.encard_image, g.injective.encard_image,
        Subtype.val_injective.encard_image]
    rw [unif_indep_iff, himg, ← hIfin.cast_ncard_eq, Nat.cast_le]
    refine ⟨fun hI ↦ (hI.rk_eq_ncard ▸ M.rk_le_rank _).trans_eq hrk, fun h2 ↦ ?_⟩
    by_cases heI : e ∈ Subtype.val '' I
    · have hs1 : (Subtype.val '' I \ {e}).ncard ≤ 1 := by
        have := ncard_sdiff_singleton_add_one heI hIfin; omega
      rcases (Subtype.val '' I \ {e}).eq_empty_or_nonempty with hsemp | ⟨z, hz⟩
      · have hEq : Subtype.val '' I = {e} := Subset.antisymm
          (fun x hx ↦ by_contra fun hxe ↦ notMem_empty x (hsemp ▸ ⟨hx, hxe⟩))
          (singleton_subset_iff.mpr heI)
        rw [hEq]; exact he_nl.indep
      · have hsub : (Subtype.val '' I \ {e}).Subsingleton :=
          (ncard_le_one (hIfin.subset sdiff_subset)).mp hs1
        have hEq : Subtype.val '' I = {e, z} := Subset.antisymm
          (fun x hx ↦ by_cases (fun h : x = e ↦ Or.inl h) fun h ↦ Or.inr (hsub ⟨hx, h⟩ hz))
          (pair_subset heI hz.1)
        rw [hEq]; exact hpar z ⟨Subtype.coe_image_subset M.E I hz.1, hz.2⟩
    · exact (hdel_ind (subset_sdiff_singleton (Subtype.coe_image_subset M.E I) heI)).mpr h2

/-- **Cardinality-`5` Base Case ($U_{2, 5}$ or $U_{3, 5}$)**: unconditionally under standard Lean
axioms, every finite `5`-element matroid that is neither binary nor ternary is isomorphic to
$U_{2, 5}$ or $U_{3, 5}$. -/
theorem isIso_unif_two_five_or_three_five_of_ncard_eq_five_not_isBinaryOrTernary {α : Type*}
    {M : Matroid α} [M.Finite] (h5 : M.E.ncard = 5) (hn : ¬ M.IsBinaryOrTernary) :
    M.IsIso (unif 2 5) ∨ M.IsIso (unif 3 5) := by
  have hnb : ¬ M.IsBinary := fun hb ↦ hn hb.isBinaryOrTernary
  rw [isBinary_iff_not_hasIsoMinor_unif_two_four, not_not, hasIsoMinor_def] at hnb
  obtain ⟨M', hM'M, hM'iso⟩ := hnb
  have hM'4 : M'.E.ncard = 4 := by
    obtain ⟨e⟩ := hM'iso
    have h1 := e.ncard_image Subset.rfl
    rw [e.image_ground, unif_ground, ncard_univ, Nat.card_fin] at h1
    exact h1.symm
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hM'M.exists_eq_contract_delete_disjoint
  have hCDsub : C ∪ D ⊆ M.E := union_subset hC hD
  have hEeq : (M ／ C ＼ D).E = M.E \ (C ∪ D) := by rw [delete_ground, contract_ground, sdiff_sdiff]
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hCDsub M.ground_finite
  rw [← hEeq, hM'4, h5] at hsum
  obtain ⟨e, heCD⟩ := ncard_eq_one.mp (show (C ∪ D).ncard = 1 by omega)
  have he : e ∈ M.E := hCDsub (heCD ▸ mem_singleton e)
  rcases (mem_union e C D).mp (heCD ▸ mem_singleton e) with heC | heD
  · have hCeq : C = {e} := Subset.antisymm (fun x hx ↦ heCD ▸ mem_union_left D hx)
      (singleton_subset_iff.mpr heC)
    have hDeq : D = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hCD.notMem_of_mem_left heC ((mem_singleton_iff.mp (heCD ▸ mem_union_right C hx)) ▸ hx)
    rw [hCeq, hDeq, delete_empty] at hM'iso
    obtain ⟨eM'⟩ := hM'iso
    have hdel : (M✶ ＼ {e}).IsIso (unif 2 4) :=
      ((by rw [← dual_contract]; exact ⟨eM'.dual⟩ : (M✶ ＼ {e}).IsIso (unif 2 4)✶).trans
        unif_two_four_dual_isIso)
    have hnd : ¬ M✶.IsBinaryOrTernary := fun hd ↦ hn (isBinaryOrTernary_dual_iff.mp hd)
    obtain ⟨e25⟩ := isIso_unif_two_five_of_deleteElem_isIso (by rw [dual_ground, h5]) hnd
      (by rwa [dual_ground]) hdel
    exact Or.inr ⟨by
      have h' := e25.dual; rw [dual_dual, unif_two_five_dual_eq] at h'; exact h'⟩
  · have hDeq : D = {e} := Subset.antisymm (fun x hx ↦ heCD ▸ mem_union_right C hx)
      (singleton_subset_iff.mpr heD)
    have hCeq : C = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hCD.notMem_of_mem_right heD ((mem_singleton_iff.mp (heCD ▸ mem_union_left D hx)) ▸ hx)
    rw [hCeq, hDeq, contract_empty] at hM'iso
    exact Or.inl (isIso_unif_two_five_of_deleteElem_isIso h5 hn he hM'iso)

/-- **Cardinality-`5` Base Case (`IsBinaryTernaryObstruction`)**: unconditionally under standard
Lean axioms, every finite `5`-element matroid that is neither binary nor ternary satisfies
`Matroid.IsBinaryTernaryObstruction`. -/
theorem isBinaryTernaryObstruction_of_ncard_eq_five_not_isBinaryOrTernary {α : Type*}
    {M : Matroid α} [M.Finite] (h5 : M.E.ncard = 5) (hn : ¬ M.IsBinaryOrTernary) :
    M.IsBinaryTernaryObstruction :=
  (isIso_unif_two_five_or_three_five_of_ncard_eq_five_not_isBinaryOrTernary h5 hn).elim
    Or.inl (fun h ↦ Or.inr (Or.inl h))

/-- **Sharpness (Non-Membership Required for $U_{2,4}$)**: `unif 2 4` is ternary and hence is not an
excluded minor for `IsBinaryOrTernary` (nor a `IsBinaryTernaryObstruction`). -/
theorem not_isExcludedMinorOf_isBinaryOrTernary_unif_two_four :
    ¬ IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) (unif 2 4) := fun h ↦
  h.1 isTernary_unif_two_four.isBinaryOrTernary

/-- **Sharpness (Non-Membership Required for $F_7$)**: `fanoMatroid` is binary and hence is not an
excluded minor for `IsBinaryOrTernary` (nor a `IsBinaryTernaryObstruction`). -/
theorem not_isExcludedMinorOf_isBinaryOrTernary_fanoMatroid :
    ¬ IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) fanoMatroid := fun h ↦
  h.1 isBinary_fanoMatroid.isBinaryOrTernary

/-- **Sharpness (Minimality Required)**: `unif 2 6` is finite and non-binary-or-ternary, yet has
`unif 2 5` as a strict non-binary-or-ternary minor and hence fails both `IsExcludedMinorOf` and
`IsBinaryTernaryObstruction`. -/
theorem not_isExcludedMinorOf_isBinaryOrTernary_unif_two_six :
    ¬ (unif 2 6).IsBinaryOrTernary ∧
      ¬ IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) (unif 2 6) ∧
      ¬ (unif 2 6).IsBinaryTernaryObstruction := by
  have h5min : (unif 2 6 ＼ {(0 : Fin 6)}).IsIso (unif 2 5) := ⟨unifDeleteElemIso 2 5 0⟩
  have h5not : ¬ (unif 2 6 ＼ {(0 : Fin 6)}).IsBinaryOrTernary :=
    h5min.isBinaryOrTernary_iff.not.mpr not_isBinaryOrTernary_unif_two_five
  have h6not : ¬ (unif 2 6).IsBinaryOrTernary := fun h ↦ h5not (h.delete {(0 : Fin 6)})
  have h6ne : (unif 2 6 ＼ {(0 : Fin 6)}) ≠ unif 2 6 := fun hEq ↦ by
    have h0 := congr_arg Matroid.E hEq
    have : (0 : Fin 6) ∈ (unif 2 6 ＼ {(0 : Fin 6)}).E := by rw [h0, unif_ground]; exact mem_univ 0
    exact this.2 rfl
  have h6min : (unif 2 6 ＼ {(0 : Fin 6)}) ≤m unif 2 6 := by
    simpa using contract_delete_isMinor (unif 2 6) ∅ {(0 : Fin 6)}
  refine ⟨h6not, fun hEx ↦ h5not (hEx.2 h6min h6ne), fun hObs ↦ ?_⟩
  have hmem := hObs.ncard_ground_mem
  rw [unif_ground, ncard_univ, Nat.card_fin] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

/-- **Sharpness (Even Cardinality Required in Corollaries)**: `unif 2 5` is a finite excluded minor
for `IsBinaryOrTernary` whose ground-set cardinality `5` is odd and not in `{8, 12}`. -/
theorem not_even_ncard_ground_unif_two_five :
    IsExcludedMinorOf (fun {_} N ↦ N.IsBinaryOrTernary) (unif 2 5) ∧
      ¬ Even (unif 2 5).E.ncard ∧
      ((unif 2 5).E.ncard ≠ 8 ∧ (unif 2 5).E.ncard ≠ 12) := by
  refine ⟨isExcludedMinorOf_isBinaryOrTernary_unif_two_five, ?_, ?_⟩
  · rw [unif_two_five_ncard_ground]; rintro ⟨k, hk⟩; omega
  · rw [unif_two_five_ncard_ground]; decide

end BaseCasesAndSharpness

end Matroid
