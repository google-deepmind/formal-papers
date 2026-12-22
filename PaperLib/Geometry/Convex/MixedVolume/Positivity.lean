module

public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial

/-!
# Positivity Criterion for Minkowski Mixed Volumes and Rado's Transversal Theorem

Establishes Rado's linear-independent transversal theorem for families of subsets (and subspaces)
of a finite-dimensional vector space over an arbitrary field `K`, and deduces Schneider's
necessary and sufficient positivity criterion for Minkowski mixed volumes on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `LinearAlgebra.exists_linearIndependent_mem_of_forall_card_le_finrank_iSup_span`: **Rado's
  linear-independent transversal theorem** for a finite family of subsets `S : ι → Set V` in a
  finite-dimensional vector space `V` over a field `K`.
- `LinearAlgebra.exists_linearIndependent_mem_of_forall_card_le_finrank_iSup`: **Rado's
  linear-independent transversal theorem for subspaces** `W : ι → Submodule K V`.
- `Convex.vectorSpan_add_eq_sup`, `Convex.vectorSpan_finset_sum_eq_iSup`: direction-subspace
  decomposition of finite Minkowski sums of nonempty sets.
- `Convex.mixedVolume_segment_basisFun`, `Convex.mixedVolume_segment_pos_of_linearIndependent`:
  evaluation of the mixed volume of `n` standard basis segments and strict positivity for linearly
  independent segments in `EuclideanSpace ℝ (Fin n)`.
- `Convex.mixedVolume_pos_iff`: **Schneider's mixed-volume positivity theorem** — for nonempty
  compact convex sets `K : Fin n → Set (EuclideanSpace ℝ (Fin n))`, `0 < mixedVolume K` if and
  only if `I.card ≤ Module.finrank ℝ (vectorSpan ℝ (∑ i ∈ I, K i))` for every `I : Finset (Fin n)`.
- `Convex.mixedVolume_eq_zero_of_finrank_lt_card`,
  `Convex.mixedVolume_eq_zero_of_repeated_gt_finrank`: vanishing criteria when some subset sum
  (or repeated body) has dimension strictly smaller than its multiplicity.
- Concrete `[Nontrivial]` positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `Convex.mixedVolume_pos_orthogonal_segments_fin_two`,
  `Convex.mixedVolume_eq_zero_parallel_segments_fin_two`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Rado's linear-independent transversal theorem -/

namespace LinearAlgebra

private lemma finrank_map_mkQ_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Submodule K V) :
    finrank K (W.map U.mkQ) + finrank K U = finrank K (U ⊔ W : Submodule K V) := by
  have h1 : finrank K (W.map U.mkQ) + finrank K (U ⊓ W : Submodule K V) = finrank K W := by
    let f : W →ₗ[K] V ⧸ U := U.mkQ.comp W.subtype
    have hrange : LinearMap.range f = W.map U.mkQ := by
      ext y; simp [f, Submodule.mem_map]
    have hker : finrank K (LinearMap.ker f) = finrank K (U ⊓ W : Submodule K V) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun x ↦ ⟨x.val.val, by
            have hx := x.property
            simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
            exact ⟨hx, x.val.property⟩⟩
          invFun := fun y ↦ ⟨⟨y.val, y.property.2⟩, by
            simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact y.property.1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hrn := f.finrank_range_add_finrank_ker
    rw [hrange, hker] at hrn
    exact hrn
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

private lemma linearIndependent_of_split_quotient {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] (U : Submodule K V) (J : Finset ι) (v : ι → V)
    (hJ_mem : ∀ i ∈ J, v i ∈ U)
    (hJ_li : LinearIndependent K (fun i : {i // i ∈ J} ↦ v i.val))
    (hJc_li : LinearIndependent K (fun i : {i // i ∉ J} ↦ U.mkQ (v i.val))) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i his
  have hq : ∑ j ∈ s.filter (· ∉ J), c j • U.mkQ (v j) = 0 := by
    have h0 := congrArg U.mkQ hsum
    rw [map_sum, map_zero, ← Finset.sum_filter_add_sum_filter_not s (· ∈ J)] at h0
    have hzero : ∑ j ∈ s.filter (· ∈ J), U.mkQ (c j • v j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [map_smul, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).mpr (hJ_mem j (Finset.mem_filter.mp hj).2), smul_zero]
    rw [hzero, zero_add] at h0
    simpa only [map_smul] using h0
  have hc_out : ∀ j ∈ s, j ∉ J → c j = 0 := by
    intro j hjs hjJ
    let t : Finset {x // x ∉ J} := (s.filter (fun x ↦ x ∉ J)).attach.image fun x ↦
      ⟨x.val, ((Finset.mem_filter (s := s) (p := fun y ↦ y ∉ J)).mp x.property).2⟩
    have hsum_t : ∑ x ∈ t, c x.val • U.mkQ (v x.val) = 0 := by
      rw [← hq]
      refine Finset.sum_bij (fun x _ ↦ x.val)
        (fun x hx ↦ by
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
          have : y.val = x.val := congrArg Subtype.val hy
          exact this ▸ y.property)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hmem_t : (⟨j, hjJ⟩ : {x // x ∉ J}) ∈ t :=
      Finset.mem_image.mpr
        ⟨⟨j, Finset.mem_filter.mpr ⟨hjs, hjJ⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact (linearIndependent_iff'.mp hJc_li) t (fun x ↦ c x.val) hsum_t ⟨j, hjJ⟩ hmem_t
  by_cases hiJ : i ∈ J
  · have hsum_in : ∑ j ∈ s.filter (· ∈ J), c j • v j = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ J)] at hsum
      have hzero : ∑ j ∈ s.filter (· ∉ J), c j • v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hc_out j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2, zero_smul]
      rwa [hzero, add_zero] at hsum
    let t : Finset {x // x ∈ J} := (s.filter (fun x ↦ x ∈ J)).attach.image fun x ↦
      ⟨x.val, ((Finset.mem_filter (s := s) (p := fun y ↦ y ∈ J)).mp x.property).2⟩
    have hsum_t : ∑ x ∈ t, c x.val • v x.val = 0 := by
      rw [← hsum_in]
      refine Finset.sum_bij (fun x _ ↦ x.val)
        (fun x hx ↦ by
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
          have : y.val = x.val := congrArg Subtype.val hy
          exact this ▸ y.property)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hmem_t : (⟨i, hiJ⟩ : {x // x ∈ J}) ∈ t :=
      Finset.mem_image.mpr
        ⟨⟨i, Finset.mem_filter.mpr ⟨his, hiJ⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact (linearIndependent_iff'.mp hJ_li) t (fun x ↦ c x.val) hsum_t ⟨i, hiJ⟩ hmem_t
  · exact hc_out i his hiJ

private lemma rado_transversal_nat (m : ℕ) :
    ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (S : Fin m → Set V),
      (∀ I : Finset (Fin m), I.card ≤ finrank K ↥(⨆ i ∈ I, Submodule.span K (S i))) →
      ∃ v : Fin m → V, (∀ i, v i ∈ S i) ∧ LinearIndependent K v := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K V _ _ _ _ S hRado
    rcases m with _ | m'
    · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, linearIndependent_empty_type⟩
    by_cases htight : ∃ J : Finset (Fin (m' + 1)), J.Nonempty ∧ J ≠ Finset.univ ∧
        J.card = finrank K ↥(⨆ i ∈ J, Submodule.span K (S i))
    · obtain ⟨J, hJ_ne, hJ_ne_univ, hJ_eq⟩ := htight
      have hJ_lt : J.card < m' + 1 := by
        have hlt : J.card < (Finset.univ : Finset (Fin (m' + 1))).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJ_ne_univ)
        simpa using hlt
      let eJ : Fin J.card ≃ {i : Fin (m' + 1) // i ∈ J} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
      have hRadoJ : ∀ I : Finset (Fin J.card),
          I.card ≤ finrank K ↥(⨆ k ∈ I, Submodule.span K (S (eJ k).val)) := fun I ↦ by
        let I' : Finset (Fin (m' + 1)) := I.image fun k ↦ (eJ k).val
        have hcard : I'.card = I.card :=
          Finset.card_image_of_injective I fun a b hab ↦ eJ.injective (Subtype.ext hab)
        have hsup : (⨆ k ∈ I, Submodule.span K (S (eJ k).val)) =
            ⨆ i ∈ I', Submodule.span K (S i) := by
          apply le_antisymm
          · exact iSup₂_le fun k hk ↦
              le_iSup₂_of_le (eJ k).val (Finset.mem_image_of_mem _ hk) le_rfl
          · exact iSup₂_le fun i hi ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
              exact le_iSup₂_of_le k hk le_rfl
        rw [hsup, ← hcard]
        exact hRado I'
      obtain ⟨vJ, hvJ_mem, hvJ_li⟩ := ih J.card hJ_lt (fun k ↦ S (eJ k).val) hRadoJ
      let U : Submodule K V := ⨆ i ∈ J, Submodule.span K (S i)
      let Jc : Finset (Fin (m' + 1)) := Finset.univ \ J
      have hJc_lt : Jc.card < m' + 1 := by
        have hcard : Jc.card = m' + 1 - J.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
            Fintype.card_fin]
        have hpos : 0 < J.card := hJ_ne.card_pos
        omega
      let eJc : Fin Jc.card ≃ {i : Fin (m' + 1) // i ∉ J} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype]
          congr 1; ext i; simp [Jc])).symm
      have hRadoJc : ∀ I : Finset (Fin Jc.card),
          I.card ≤ finrank K ↥(⨆ k ∈ I, Submodule.span K (U.mkQ '' S (eJc k).val)) := fun I ↦ by
        let I' : Finset (Fin (m' + 1)) := I.image fun k ↦ (eJc k).val
        have hcard : I'.card = I.card :=
          Finset.card_image_of_injective I fun a b hab ↦ eJc.injective (Subtype.ext hab)
        have hdisj : Disjoint J I' := Finset.disjoint_right.mpr fun i hi ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
          exact (eJc k).property
        let W : Submodule K V := ⨆ i ∈ I', Submodule.span K (S i)
        have hmap : (⨆ k ∈ I, Submodule.span K (U.mkQ '' S (eJc k).val)) = W.map U.mkQ := by
          simp_rw [← Submodule.map_span]
          rw [Submodule.map_iSup]
          apply le_antisymm
          · exact iSup₂_le fun k hk ↦
              le_iSup_of_le (eJc k).val (by
                rw [Submodule.map_iSup]
                exact le_iSup_of_le (Finset.mem_image_of_mem _ hk) le_rfl)
          · refine iSup_le fun i ↦ ?_
            rw [Submodule.map_iSup]
            exact iSup_le fun hi ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
              exact le_iSup₂_of_le k hk le_rfl
        have hUW : (U ⊔ W : Submodule K V) = ⨆ i ∈ J ∪ I', Submodule.span K (S i) := by
          apply le_antisymm
          · exact sup_le
              (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl)
              (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl)
          · exact iSup₂_le fun i hi ↦ by
              rcases Finset.mem_union.mp hi with hi | hi
              · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
              · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
        have hfr := finrank_map_mkQ_eq U W
        rw [hUW] at hfr
        have hU_eq : finrank K U = J.card := hJ_eq.symm
        have hR := hRado (J ∪ I')
        rw [Finset.card_union_of_disjoint hdisj, hcard] at hR
        rw [hmap]; omega
      obtain ⟨wJc, hwJc_mem, hwJc_li⟩ :=
        ih Jc.card hJc_lt (fun k ↦ U.mkQ '' S (eJc k).val) hRadoJc
      choose uJc huJc_mem huJc_eq using hwJc_mem
      let v : Fin (m' + 1) → V := fun i ↦
        if hi : i ∈ J then vJ (eJ.symm ⟨i, hi⟩) else uJc (eJc.symm ⟨i, hi⟩)
      refine ⟨v, fun i ↦ ?_, linearIndependent_of_split_quotient U J v ?_ ?_ ?_⟩
      · by_cases hi : i ∈ J
        · simp only [v, hi, dite_true]
          have h := hvJ_mem (eJ.symm ⟨i, hi⟩)
          simpa using h
        · simp only [v, hi, dite_false]
          have h := huJc_mem (eJc.symm ⟨i, hi⟩)
          simpa using h
      · intro i hi
        simp only [v, hi, dite_true]
        have hle : Submodule.span K (S i) ≤ U := le_iSup₂_of_le i hi le_rfl
        refine hle (Submodule.subset_span ?_)
        have h := hvJ_mem (eJ.symm ⟨i, hi⟩)
        simpa using h
      · have hcomp : (fun x : {i // i ∈ J} ↦ v x.val) = vJ ∘ eJ.symm :=
          funext fun x ↦ by simp [v, x.property]
        rw [hcomp]
        exact hvJ_li.comp eJ.symm eJ.symm.injective
      · have hcomp : (fun x : {i // i ∉ J} ↦ U.mkQ (v x.val)) = wJc ∘ eJc.symm :=
          funext fun x ↦ by
            simp only [v, x.property, dite_false, Function.comp_apply]
            exact huJc_eq (eJc.symm x)
        rw [hcomp]
        exact hwJc_li.comp eJc.symm eJc.symm.injective
    · push Not at htight
      have hex_v0 : ∃ v₀ ∈ S 0, v₀ ≠ 0 := by
        have h1 := hRado {0}
        simpa using h1
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hex_v0
      let U : Submodule K V := K ∙ v₀
      have hU_rank : finrank K U = 1 := finrank_span_singleton hv₀_ne
      have hRado' : ∀ I : Finset (Fin m'),
          I.card ≤ finrank K ↥(⨆ k ∈ I, Submodule.span K (U.mkQ '' S k.succ)) := fun I ↦ by
        by_cases hI : I.Nonempty
        · let I' : Finset (Fin (m' + 1)) := I.image Fin.succ
          have hI'_ne : I'.Nonempty := hI.image _
          have hI'_ne_univ : I' ≠ Finset.univ := fun h ↦ by
            have h0 : (0 : Fin (m' + 1)) ∈ I' := h ▸ Finset.mem_univ 0
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h0
            exact Fin.succ_ne_zero k hk
          have hcard : I'.card = I.card := Finset.card_image_of_injective I (Fin.succ_injective _)
          let W : Submodule K V := ⨆ i ∈ I', Submodule.span K (S i)
          have hstrict : I'.card < finrank K W :=
            lt_of_le_of_ne (hRado I') (htight I' hI'_ne hI'_ne_univ)
          have hmap : (⨆ k ∈ I, Submodule.span K (U.mkQ '' S k.succ)) = W.map U.mkQ := by
            simp_rw [← Submodule.map_span]
            rw [Submodule.map_iSup]
            apply le_antisymm
            · exact iSup₂_le fun k hk ↦
                le_iSup_of_le k.succ (by
                  rw [Submodule.map_iSup]
                  exact le_iSup_of_le (Finset.mem_image_of_mem _ hk) le_rfl)
            · refine iSup_le fun i ↦ ?_
              rw [Submodule.map_iSup]
              exact iSup_le fun hi ↦ by
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
                exact le_iSup₂_of_le k hk le_rfl
          have hfr := finrank_map_mkQ_eq U W
          have hle : finrank K W ≤ finrank K (U ⊔ W : Submodule K V) :=
            Submodule.finrank_mono le_sup_right
          rw [hmap]; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty]
          exact Nat.zero_le _
      obtain ⟨w, hw_mem, hw_li⟩ :=
        ih m' (Nat.lt_succ_self m') (fun k ↦ U.mkQ '' S k.succ) hRado'
      choose u hu_mem hu_eq using hw_mem
      let v : Fin (m' + 1) → V := Fin.cons v₀ u
      refine ⟨v, fun i ↦ Fin.cases hv₀_mem hu_mem i,
        linearIndependent_of_split_quotient U {0} v ?_ ?_ ?_⟩
      · intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact Submodule.subset_span (Set.mem_singleton v₀)
      · rw [linearIndependent_iff']
        intro s c hsum x hx
        have hx0 : x.val = 0 := Finset.mem_singleton.mp x.property
        have hs : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y _ ↦
          Subtype.ext ((Finset.mem_singleton.mp y.property).trans hx0.symm)⟩
        rw [hs, Finset.sum_singleton, hx0] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right hv₀_ne
      · let e : {i : Fin (m' + 1) // i ∉ ({0} : Finset (Fin (m' + 1)))} ≃ Fin m' :=
          { toFun := fun x ↦ x.val.pred (by simpa using x.property)
            invFun := fun k ↦ ⟨k.succ, by simp⟩
            left_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.val (by simpa using x.property))
            right_inv := fun k ↦ Fin.pred_succ k }
        have hcomp : (fun x : {i : Fin (m' + 1) // i ∉ ({0} : Finset (Fin (m' + 1)))} ↦
            U.mkQ (v x.val)) = w ∘ e := funext fun x ↦ by
          have hne : x.val ≠ 0 := by simpa using x.property
          obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne
          have he : e x = k := by simp [e, hk]
          simp only [Function.comp_apply, he, hk, v, Fin.cons_succ]
          exact hu_eq k
        rw [hcomp]
        exact hw_li.comp e e.injective

/-- **Rado's linear-independent transversal theorem** for subsets: given a finite family of subsets
`S : ι → Set V` in a finite-dimensional `K`-vector space `V`, if every subfamily `I : Finset ι`
satisfies `I.card ≤ Module.finrank K ↥(⨆ i ∈ I, Submodule.span K (S i))`, then there exists a
linearly independent transversal `v : ι → V` with `v i ∈ S i` for all `i`. -/
theorem exists_linearIndependent_mem_of_forall_card_le_finrank_iSup_span
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Finite ι] (S : ι → Set V)
    (hRado : ∀ I : Finset ι, I.card ≤ finrank K ↥(⨆ i ∈ I, Submodule.span K (S i))) :
    ∃ v : ι → V, (∀ i, v i ∈ S i) ∧ LinearIndependent K v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hRado' : ∀ I : Finset (Fin (Fintype.card ι)),
      I.card ≤ finrank K ↥(⨆ k ∈ I, Submodule.span K (S (e k))) := fun I ↦ by
    have hcard : (I.image e).card = I.card := Finset.card_image_of_injective I e.injective
    have hsup : (⨆ k ∈ I, Submodule.span K (S (e k))) =
        ⨆ i ∈ I.image e, Submodule.span K (S i) := by
      apply le_antisymm
      · exact iSup₂_le fun k hk ↦ le_iSup₂_of_le (e k) (Finset.mem_image_of_mem _ hk) le_rfl
      · exact iSup₂_le fun i hi ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
          exact le_iSup₂_of_le k hk le_rfl
    rw [hsup, ← hcard]
    exact hRado (I.image e)
  obtain ⟨v, hv_mem, hv_li⟩ := rado_transversal_nat (Fintype.card ι) (S ∘ e) hRado'
  refine ⟨v ∘ e.symm, fun i ↦ ?_, hv_li.comp e.symm e.symm.injective⟩
  simpa using hv_mem (e.symm i)

/-- **Rado's linear-independent transversal theorem for subspaces**: given a finite family of
subspaces `W : ι → Submodule K V` in a finite-dimensional `K`-vector space `V`, if every subfamily
`I : Finset ι` satisfies `I.card ≤ Module.finrank K ↥(⨆ i ∈ I, W i)`, then there exists a linearly
independent transversal `v : ι → V` with `v i ∈ W i` for all `i`. -/
theorem exists_linearIndependent_mem_of_forall_card_le_finrank_iSup
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Finite ι] (W : ι → Submodule K V)
    (hRado : ∀ I : Finset ι, I.card ≤ finrank K ↥(⨆ i ∈ I, W i)) :
    ∃ v : ι → V, (∀ i, v i ∈ W i) ∧ LinearIndependent K v :=
  exists_linearIndependent_mem_of_forall_card_le_finrank_iSup_span
    (fun i ↦ (W i : Set V)) (fun I ↦ by
      have hsup : (⨆ i ∈ I, Submodule.span K (W i : Set V)) = ⨆ i ∈ I, W i := by
        simp_rw [Submodule.span_eq]
      rw [hsup]
      exact hRado I)

end LinearAlgebra

/-! ### Direction subspaces of Minkowski sums and mixed volume of segments -/

namespace Convex

/-- For nonempty subsets `A, B` of a `K`-vector space, the vector span of the Minkowski sum
`A + B` equals the supremum of their vector spans. -/
theorem vectorSpan_add_eq_sup {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    vectorSpan K (A + B) = vectorSpan K A ⊔ vectorSpan K B := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Set.mem_add.mp hy
    change (a₁ + b₁) - (a₂ + b₂) ∈ (vectorSpan K A ⊔ vectorSpan K B : Submodule K V)
    rw [show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by abel]
    exact Submodule.add_mem_sup (vsub_mem_vectorSpan K ha₁ ha₂) (vsub_mem_vectorSpan K hb₁ hb₂)
  · refine sup_le ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      change a₁ -ᵥ a₂ ∈ (vectorSpan K (A + B) : Submodule K V)
      have h : (a₁ + b₀) -ᵥ (a₂ + b₀) = a₁ -ᵥ a₂ := by
        change (a₁ + b₀) - (a₂ + b₀) = a₁ - a₂; abel
      rw [← h]
      exact vsub_mem_vectorSpan K (Set.add_mem_add ha₁ hb₀) (Set.add_mem_add ha₂ hb₀)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      change b₁ -ᵥ b₂ ∈ (vectorSpan K (A + B) : Submodule K V)
      have h : (a₀ + b₁) -ᵥ (a₀ + b₂) = b₁ -ᵥ b₂ := by
        change (a₀ + b₁) - (a₀ + b₂) = b₁ - b₂; abel
      rw [← h]
      exact vsub_mem_vectorSpan K (Set.add_mem_add ha₀ hb₁) (Set.add_mem_add ha₀ hb₂)

/-- The vector span of a finite Minkowski sum of nonempty sets equals the supremum of their
vector spans. -/
theorem vectorSpan_finset_sum_eq_iSup {K V ι : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (I : Finset ι) (S : ι → Set V) (hS : ∀ i ∈ I, (S i).Nonempty) :
    vectorSpan K (∑ i ∈ I, S i) = ⨆ i ∈ I, vectorSpan K (S i) := by
  classical
  have hsum_ne : ∀ t : Finset ι, (∀ i ∈ t, (S i).Nonempty) → (∑ i ∈ t, S i).Nonempty := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => exact ⟨0, Set.mem_singleton 0⟩
    | insert b u hb ihu =>
      rw [Finset.sum_insert hb]
      exact (ht b (Finset.mem_insert_self b u)).add
        (ihu fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change vectorSpan K ({0} : Set V) = ⨆ i ∈ (∅ : Finset ι), vectorSpan K (S i)
    simp [vectorSpan_singleton]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha,
      vectorSpan_add_eq_sup (hS a (Finset.mem_insert_self a t))
        (hsum_ne t fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi), Finset.iSup_insert]

private lemma isCompact_segment_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private lemma mem_segment_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v x : E) : x ∈ segment ℝ (0 : E) v ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, t • v = x := by
  rw [segment_eq_image]; simp [Set.mem_image]

private lemma finset_sum_segment_basisFun {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∑ i : Fin n, lam i • segment ℝ (0 : EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 (lam i)} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let e : Fin n → E := fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ i
  have hsum_mem : ∀ (s : Finset (Fin n)) (x : E),
      x ∈ ∑ i ∈ s, lam i • segment ℝ (0 : E) (e i) ↔
        ∃ t : Fin n → ℝ, (∀ i ∈ s, t i ∈ Set.Icc 0 (lam i)) ∧ x = ∑ i ∈ s, t i • e i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x; rw [Finset.sum_empty]
      change x ∈ ({0} : Set E) ↔ _
      simp only [Set.mem_singleton_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.sum_empty, true_and, exists_const]
    | insert a u ha ih =>
      intro x; rw [Finset.sum_insert ha, Set.mem_add]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hy
        obtain ⟨r, hr, rfl⟩ := (mem_segment_zero_iff _ _).mp hw
        obtain ⟨t, ht, rfl⟩ := (ih z).mp hz
        refine ⟨Function.update t a (lam a * r), fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with hia | hiu
          · subst hia; rw [Function.update_self]
            exact ⟨mul_nonneg (hlam i) hr.1,
              (mul_le_mul_of_nonneg_left hr.2 (hlam i)).trans_eq (mul_one _)⟩
          · have hne : i ≠ a := fun h ↦ ha (h ▸ hiu)
            rw [Function.update_of_ne hne]
            exact ht i hiu
        · rw [Finset.sum_insert ha, Function.update_self, smul_smul]
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            rw [Function.update_of_ne hne]
      · rintro ⟨t, ht, rfl⟩
        rw [Finset.sum_insert ha]
        have hta := ht a (Finset.mem_insert_self a u)
        refine ⟨t a • e a, ?_, ∑ i ∈ u, t i • e i,
          (ih _).mpr ⟨t, fun i hi ↦ ht i (Finset.mem_insert_of_mem hi), rfl⟩, rfl⟩
        by_cases hla : lam a = 0
        · have ht0 : t a = 0 := le_antisymm (hla ▸ hta.2) hta.1
          rw [ht0, hla, zero_smul]
          exact ⟨0, left_mem_segment ℝ 0 (e a), by simp⟩
        · have hla_pos : 0 < lam a := lt_of_le_of_ne (hlam a) (Ne.symm hla)
          refine ⟨(t a / lam a) • e a,
            (mem_segment_zero_iff _ _).mpr ⟨t a / lam a,
              ⟨div_nonneg hta.1 hla_pos.le, (div_le_one hla_pos).mpr hta.2⟩, rfl⟩, ?_⟩
          dsimp only
          rw [smul_smul, mul_div_cancel₀ _ hla]
  ext x
  rw [hsum_mem Finset.univ x]
  simp only [Finset.mem_univ, forall_true_left, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    have hcoord : (∑ j : Fin n, t j • e j) i = t i := by
      have h1 : ⟪e i, ∑ j : Fin n, t j • e j⟫ = (∑ j : Fin n, t j • e j) i :=
        EuclideanSpace.basisFun_inner (ι := Fin n) (𝕜 := ℝ) (∑ j : Fin n, t j • e j) i
      rw [inner_sum] at h1
      have h2 : ∑ j : Fin n, ⟪e i, t j • e j⟫ = t i := by
        rw [Finset.sum_eq_single i]
        · rw [real_inner_smul_right,
            (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i i]
          simp
        · intro j _ hji
          rw [real_inner_smul_right,
            (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j]
          simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact h1.symm.trans h2
    rw [hcoord]; exact ht i
  · intro hx
    refine ⟨fun i ↦ x i, hx, ?_⟩
    symm
    have hrep := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' x
    simpa only [e, EuclideanSpace.basisFun_inner] using hrep

private lemma volumeReal_box_eq_prod {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    volume.real {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 (lam i)} =
      ∏ i : Fin n, lam i := by
  rw [Measure.real]
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 (lam i)} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin n ↦ Set.Icc 0 (lam i)) := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.toLp_symm_apply]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n)).measure_preimage_equiv]
  change (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))
    (Set.univ.pi fun i : Fin n ↦ Set.Icc 0 (lam i))).toReal = ∏ i : Fin n, lam i
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc, sub_zero]
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hlam i)

/-- The mixed volume of the `n` standard basis unit segments `[0, e_0], ..., [0, e_{n-1}]` in
`EuclideanSpace ℝ (Fin n)` equals `(n! : ℝ)⁻¹`. -/
theorem mixedVolume_segment_basisFun (n : ℕ) :
    mixedVolume (fun i : Fin n ↦
      segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      (Nat.factorial n : ℝ)⁻¹ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let e : Fin n → E := fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ i
  have hvol_I : ∀ I : Finset (Fin n),
      volume.real (∑ i ∈ I, segment ℝ (0 : E) (e i)) = if I = Finset.univ then 1 else 0 := by
    intro I
    let lam : Fin n → ℝ := fun i ↦ if i ∈ I then 1 else 0
    have hlam : ∀ i, 0 ≤ lam i := fun i ↦ by dsimp only [lam]; split_ifs <;> norm_num
    have hsum_eq : ∑ i ∈ I, segment ℝ (0 : E) (e i) =
        ∑ i : Fin n, lam i • segment ℝ (0 : E) (e i) := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [lam, hi]
      · intro i _ hi
        simp only [lam, hi, ite_false]
        exact zero_smul_set ⟨0, left_mem_segment ℝ 0 (e i)⟩
    rw [hsum_eq, finset_sum_segment_basisFun lam hlam, volumeReal_box_eq_prod lam hlam]
    by_cases hI : I = Finset.univ
    · subst hI; simp [lam]
    · simp only [hI, ite_false]
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ I := by
        by_contra h; push Not at h
        exact hI (Finset.eq_univ_iff_forall.mpr h)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [lam, hj])
  rw [mixedVolume_def]
  have hsum : (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) *
      volume.real (∑ i ∈ I, segment ℝ (0 : E) (e i))) = 1 := by
    rw [Finset.sum_congr rfl fun I _ ↦ by rw [hvol_I I]]
    have h1 : (∑ I : Finset (Fin n),
        (-1 : ℝ) ^ (n - I.card) * if I = Finset.univ then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ (n - (Finset.univ : Finset (Fin n)).card) *
          if (Finset.univ : Finset (Fin n)) = Finset.univ then (1 : ℝ) else 0 :=
      Finset.sum_eq_single Finset.univ (fun I _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [h1]
    simp
  rw [hsum, mul_one]

/-- For any linearly independent `n`-tuple `v : Fin n → EuclideanSpace ℝ (Fin n)`, the mixed
volume of the segments `[0, v 0], ..., [0, v (n - 1)]` is strictly positive. -/
theorem mixedVolume_segment_pos_of_linearIndependent {n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hv : LinearIndependent ℝ v) :
    0 < mixedVolume (fun i : Fin n ↦ segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (v i)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let bStd : Basis (Fin n) ℝ E := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let bV : Basis (Fin n) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' v hv
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let T : E ≃ₗ[ℝ] E := bStd.equiv bV (Equiv.refl (Fin n))
  have hT_apply : ∀ i : Fin n, T (EuclideanSpace.basisFun (Fin n) ℝ i) = v i := fun i ↦ by
    change bStd.equiv bV (Equiv.refl (Fin n)) (bStd i) = v i
    rw [Basis.equiv_apply, Equiv.refl_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
  have himg : ∀ i : Fin n,
      (T.toLinearMap '' segment ℝ (0 : E) (EuclideanSpace.basisFun (Fin n) ℝ i)) =
        segment ℝ (0 : E) (v i) := fun i ↦ by
    rw [← T.toLinearMap.coe_toAffineMap, image_segment, LinearMap.coe_toAffineMap, map_zero]
    exact congrArg (segment ℝ (0 : E)) (hT_apply i)
  have hmv := mixedVolume_image_linearMap T.toLinearMap
    (fun i : Fin n ↦ segment ℝ (0 : E) (EuclideanSpace.basisFun (Fin n) ℝ i))
  simp_rw [himg] at hmv
  rw [hmv, mixedVolume_segment_basisFun]
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  exact mul_pos (abs_pos.mpr hdet_ne) (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))

/-! ### Upper bound on volume of partially scaled Minkowski sums -/

private lemma volumeReal_subspace_box_bound {n : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {R : ℝ} (hR : 0 ≤ R) {t : ℝ} (ht : 1 ≤ t) :
    volume.real {x : EuclideanSpace ℝ (Fin n) |
      ‖U.starProjection x‖ ≤ t * R ∧ ‖Uᗮ.starProjection x‖ ≤ R} ≤
      (2 * R) ^ n * t ^ (finrank ℝ U) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let d : ℕ := finrank ℝ U
  let d' : ℕ := finrank ℝ Uᗮ
  have hdd' : d + d' = n := by
    have h := Submodule.finrank_add_finrank_orthogonal U
    rwa [finrank_euclideanSpace_fin] at h
  let bU : OrthonormalBasis (Fin d) ℝ U := stdOrthonormalBasis ℝ U
  let bUperp : OrthonormalBasis (Fin d') ℝ Uᗮ := stdOrthonormalBasis ℝ Uᗮ
  let v : Fin d ⊕ Fin d' → E := Sum.elim (fun i ↦ (bU i : E)) (fun j ↦ (bUperp j : E))
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simp only [v, Sum.elim_inl, Sum.inl.injEq]
      exact (orthonormal_iff_ite.mp bU.orthonormal) i i'
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
      exact (bUperp j').property (bU i).val (bU i).property
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
      rw [real_inner_comm]
      exact (bUperp j).property (bU i').val (bU i').property
    · simp only [v, Sum.elim_inr, Sum.inr.injEq]
      exact (orthonormal_iff_ite.mp bUperp.orthonormal) j j'
  have hcard : Fintype.card (Fin d ⊕ Fin d') = finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin, hdd']
  let bE : OrthonormalBasis (Fin d ⊕ Fin d') ℝ E :=
    (basisOfLinearIndependentOfCardEqFinrank' v hon.linearIndependent hcard).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hon)
  have hbE_coe : ∀ s : Fin d ⊕ Fin d', bE s = v s := fun s ↦ by
    simp [bE]
  let eEquiv : Fin d ⊕ Fin d' ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdd'])
  let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (bE.reindex eEquiv).repr
  let rad : Fin d ⊕ Fin d' → ℝ := Sum.elim (fun _ ↦ t * R) (fun _ ↦ R)
  let box : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ k : Fin n, y k ∈ Set.Icc (-(rad (eEquiv.symm k))) (rad (eEquiv.symm k))}
  have hsub : {x : E | ‖U.starProjection x‖ ≤ t * R ∧ ‖Uᗮ.starProjection x‖ ≤ R} ⊆ Φ ⁻¹' box := by
    intro x ⟨hxU, hxUp⟩ k
    simp only [Set.mem_Icc]
    have hcoord : (Φ x) k = ⟪bE (eEquiv.symm k), x⟫ := by
      simp [Φ, OrthonormalBasis.repr_apply_apply]
    rw [hcoord]
    cases hsum : eEquiv.symm k with
    | inl i =>
      simp only [rad, Sum.elim_inl]
      rw [hbE_coe]
      change -(t * R) ≤ ⟪(bU i : E), x⟫ ∧ ⟪(bU i : E), x⟫ ≤ t * R
      have hproj : ⟪(bU i : E), x⟫ = ⟪(bU i : E), U.starProjection x⟫ := by
        have hsub_mem := U.sub_starProjection_mem_orthogonal x
        have h0 : ⟪(bU i : E), x - U.starProjection x⟫ = 0 := hsub_mem (bU i).val (bU i).property
        rw [inner_sub_right] at h0; linarith
      rw [hproj]
      have hcs := abs_real_inner_le_norm (bU i : E) (U.starProjection x)
      have hnorm1 : ‖(bU i : E)‖ = 1 := bU.orthonormal.1 i
      rw [hnorm1, one_mul] at hcs
      exact abs_le.mp (hcs.trans hxU)
    | inr j =>
      simp only [rad, Sum.elim_inr]
      rw [hbE_coe]
      change -R ≤ ⟪(bUperp j : E), x⟫ ∧ ⟪(bUperp j : E), x⟫ ≤ R
      have hproj : ⟪(bUperp j : E), x⟫ = ⟪(bUperp j : E), Uᗮ.starProjection x⟫ := by
        have hsub_mem := Uᗮ.sub_starProjection_mem_orthogonal x
        have h0 : ⟪(bUperp j : E), x - Uᗮ.starProjection x⟫ = 0 :=
          hsub_mem (bUperp j).val (bUperp j).property
        rw [inner_sub_right] at h0; linarith
      rw [hproj]
      have hcs := abs_real_inner_le_norm (bUperp j : E) (Uᗮ.starProjection x)
      have hnorm1 : ‖(bUperp j : E)‖ = 1 := bUperp.orthonormal.1 j
      rw [hnorm1, one_mul] at hcs
      exact abs_le.mp (hcs.trans hxUp)
  have hbox_vol : volume box = ENNReal.ofReal ((2 * R) ^ n * t ^ d) := by
    have hpre : box = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun k : Fin n ↦ Set.Icc (-(rad (eEquiv.symm k))) (rad (eEquiv.symm k))) := by
      ext y
      simp only [box, mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
        MeasurableEquiv.toLp_symm_apply]
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin n)).measure_preimage_equiv]
    change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have hrad_nn : ∀ s : Fin d ⊕ Fin d', 0 ≤ rad s := by
      rintro (i | j)
      · simp only [rad, Sum.elim_inl]; nlinarith
      · simp only [rad, Sum.elim_inr]; exact hR
    have hprod_eq : ∏ k : Fin n,
        ENNReal.ofReal (rad (eEquiv.symm k) - -(rad (eEquiv.symm k))) =
        ENNReal.ofReal ((2 * R) ^ n * t ^ d) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ by linarith [hrad_nn (eEquiv.symm k)]]
      congr 1
      have heq := Fintype.prod_equiv eEquiv.symm
        (fun k : Fin n ↦ rad (eEquiv.symm k) - -(rad (eEquiv.symm k)))
        (fun s : Fin d ⊕ Fin d' ↦ rad s - -(rad s))
        (fun _ ↦ rfl)
      rw [heq, Fintype.prod_sum_type]
      simp only [rad, Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show t * R + t * R = (2 * R) * t by ring, show R + R = 2 * R by ring,
        mul_pow, mul_assoc, mul_comm (t ^ d), ← mul_assoc, ← pow_add, hdd']
    simpa [Real.volume_Icc] using hprod_eq
  have hpre_vol : volume (Φ ⁻¹' box) = ENNReal.ofReal ((2 * R) ^ n * t ^ d) := by
    have h1 := Φ.measurePreserving.measure_preimage_equiv
      (f := Φ.toHomeomorph.toMeasurableEquiv) box
    simpa [hbox_vol] using h1
  have hle : volume {x : E | ‖U.starProjection x‖ ≤ t * R ∧ ‖Uᗮ.starProjection x‖ ≤ R} ≤
      ENNReal.ofReal ((2 * R) ^ n * t ^ d) :=
    (measure_mono hsub).trans_eq hpre_vol
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### Schneider's mixed-volume positivity theorem -/

private lemma finset_sum_subset_box_of_mem_subspace {n : ℕ}
    (I : Finset (Fin n)) (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hKU : ∀ i ∈ I, (K i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (U : Set _))
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hKR : ∀ i, ∀ x ∈ (K i : Set (EuclideanSpace ℝ (Fin n))), ‖x‖ ≤ R)
    {t : ℝ} (ht : 1 ≤ t) :
    ((∑ i : Fin n, (if i ∈ I then t else 1) • K i : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) ⊆
      {x | ‖U.starProjection x‖ ≤ t * ((n : ℝ) * R) ∧
        ‖Uᗮ.starProjection x‖ ≤ (n : ℝ) * R} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hmem_sum : ∀ (s : Finset (Fin n)) (x : E),
      x ∈ ∑ i ∈ s, ((if i ∈ I then t else 1) • (K i : Set E)) →
        ∃ y : Fin n → E, (∀ i ∈ s, y i ∈ (K i : Set E)) ∧
          x = ∑ i ∈ s, (if i ∈ I then t else 1) • y i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx; rw [Finset.sum_empty] at hx
      exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _),
        (Set.mem_singleton_iff.mp hx).trans (Finset.sum_empty.symm)⟩
    | insert a u ha ih =>
      intro x hx; rw [Finset.sum_insert ha, Set.mem_add] at hx
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz₁
      obtain ⟨y, hy, rfl⟩ := ih z₂ hz₂
      refine ⟨Function.update y a w, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with hia | hiu
        · subst hia; simpa using hw
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hiu)
          rw [Function.update_of_ne hne]; exact hy i hiu
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          rw [Function.update_of_ne hne]
  intro x hx
  rw [coe_finset_sum_convexBody] at hx
  have hx' : x ∈ ∑ i : Fin n, ((if i ∈ I then t else 1) • (K i : Set E)) := by
    simpa only [ConvexBody.coe_smul] using hx
  obtain ⟨y, hy, rfl⟩ := hmem_sum Finset.univ x hx'
  have hproj_norm : ∀ (S : Submodule ℝ E) (z : E), ‖S.starProjection z‖ ≤ ‖z‖ := fun S z ↦
    S.norm_starProjection_apply_le z
  constructor
  · calc ‖U.starProjection (∑ i : Fin n, (if i ∈ I then t else 1) • y i)‖
        ≤ ‖∑ i : Fin n, (if i ∈ I then t else 1) • y i‖ := hproj_norm U _
      _ ≤ ∑ i : Fin n, ‖(if i ∈ I then t else 1) • y i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, t * R := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul]
          by_cases hi : i ∈ I
          · simp only [hi, ite_true, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
            exact mul_le_mul_of_nonneg_left (hKR i (y i) (hy i (Finset.mem_univ i))) (by linarith)
          · simp only [hi, ite_false, norm_one, one_mul]
            exact (hKR i (y i) (hy i (Finset.mem_univ i))).trans (by nlinarith)
      _ = t * ((n : ℝ) * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · rw [map_sum]
    calc ‖∑ i : Fin n, Uᗮ.starProjection ((if i ∈ I then t else 1) • y i)‖
        ≤ ∑ i : Fin n, ‖Uᗮ.starProjection ((if i ∈ I then t else 1) • y i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : i ∈ I
          · have hmemU : (if i ∈ I then t else 1) • y i ∈ U :=
              U.smul_mem _ (hKU i hi (hy i (Finset.mem_univ i)))
            have h0 : Uᗮ.starProjection ((if i ∈ I then t else 1) • y i) = 0 := by
              rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
              exact hmemU
            rw [h0, norm_zero]; exact hR_nn
          · simp only [hi, ite_false, one_smul]
            exact (hproj_norm Uᗮ (y i)).trans (hKR i (y i) (hy i (Finset.mem_univ i)))
      _ = (n : ℝ) * R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Schneider's mixed-volume positivity theorem**: for nonempty compact convex sets
`K : Fin n → Set (EuclideanSpace ℝ (Fin n))`, the mixed volume `mixedVolume K` is strictly positive
if and only if every subfamily `I : Finset (Fin n)` satisfies
`I.card ≤ Module.finrank ℝ (vectorSpan ℝ (∑ i ∈ I, K i))`. -/
theorem mixedVolume_pos_iff {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (K i).Nonempty) (hcomp : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i)) :
    0 < mixedVolume K ↔
      ∀ I : Finset (Fin n), I.card ≤ finrank ℝ (vectorSpan ℝ (∑ i ∈ I, K i)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let KB : Fin n → ConvexBody E := fun i ↦ ⟨K i, hconv i, hcomp i, hne i⟩
  constructor
  · intro hpos
    by_contra hnot; push Not at hnot
    obtain ⟨I, hI_lt⟩ := hnot
    have hne' : ∀ i : Fin n, ∃ x, x ∈ K i := hne
    choose x₀ hx₀ using hne'
    let K' : Fin n → ConvexBody E := fun i ↦ ConvexBody.singleton (-x₀ i) + KB i
    have hK'_coe : ∀ i, (K' i : Set E) = (-x₀ i) +ᵥ K i := fun i ↦
      coe_singleton_add_convexBody (-x₀ i) (KB i)
    have hmv_eq : mixedVolume (fun i ↦ (K' i : Set E)) = mixedVolume K := by
      simp_rw [hK'_coe]; exact mixedVolume_vadd _ _
    let U : Submodule ℝ E := vectorSpan ℝ (∑ i ∈ I, K i)
    have hKU : ∀ i ∈ I, (K' i : Set E) ⊆ (U : Set E) := fun i hi x hx ↦ by
      rw [hK'_coe, Set.mem_vadd_set] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hdiff : (-x₀ i) +ᵥ y = y -ᵥ x₀ i := by
        change -x₀ i + y = y - x₀ i; abel
      rw [hdiff]
      have hsup : vectorSpan ℝ (K i) ≤ U := by
        rw [show U = ⨆ j ∈ I, vectorSpan ℝ (K j) from
          vectorSpan_finset_sum_eq_iSup I K (fun j _ ↦ hne j)]
        exact le_iSup₂_of_le i hi le_rfl
      exact hsup (vsub_mem_vectorSpan ℝ hy (hx₀ i))
    have hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ∀ x ∈ (K' i : Set E), ‖x‖ ≤ R := by
      have hex : ∀ i : Fin n, ∃ r : ℝ, ∀ x ∈ (K' i : Set E), ‖x‖ ≤ r := fun i ↦ by
        obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
          (K' i).isCompact.isBounded
        exact ⟨r, fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hr hx⟩
      choose r hr using hex
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
        have hcard_pos : 0 < I.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hI_lt
        obtain ⟨i₀, _⟩ := Finset.card_pos.mp hcard_pos
        exact ⟨i₀, Finset.mem_univ i₀⟩
      refine ⟨max 0 (Finset.univ.sup' hne_univ r), le_max_left _ _, fun i x hx ↦ ?_⟩
      exact (hr i x hx).trans ((Finset.le_sup' r (Finset.mem_univ i)).trans (le_max_right _ _))
    obtain ⟨R, hR_nn, hKR⟩ := hbdd
    have hbound : ∀ t : ℝ, 1 ≤ t →
        t ^ I.card * mixedVolume K ≤ (2 * ((n : ℝ) * R)) ^ n * t ^ (finrank ℝ U) := by
      intro t ht
      let lam : Fin n → ℝ := fun i ↦ if i ∈ I then t else 1
      have hlam : ∀ i, 0 ≤ lam i := fun i ↦ by dsimp only [lam]; split_ifs <;> linarith
      have hpoly := volumeReal_sum_smul_eq_sum_mixedVolume K' hlam
      have hterm_le : (∏ a : Fin n, lam a) * mixedVolume (fun a ↦ (K' a : Set E)) ≤
          volume.real ((∑ j : Fin n, lam j • K' j : ConvexBody E) : Set E) := by
        rw [hpoly]
        exact Finset.single_le_sum (f := fun f : Fin n → Fin n ↦
            (∏ a : Fin n, lam (f a)) * mixedVolume (fun a ↦ (K' (f a) : Set E)))
          (fun f _ ↦ mul_nonneg (Finset.prod_nonneg fun a _ ↦ hlam (f a))
            (mixedVolume_nonneg fun a ↦ K' (f a)))
          (Finset.mem_univ id)
      have hprod : ∏ a : Fin n, lam a = t ^ I.card := by
        calc ∏ a : Fin n, (if a ∈ I then t else 1)
            = ∏ _a ∈ I, t := by
              rw [← Finset.prod_subset (Finset.subset_univ I) fun a _ ha ↦ by simp [ha]]
              exact Finset.prod_congr rfl fun a ha ↦ by simp [ha]
          _ = t ^ I.card := Finset.prod_const t
      rw [hprod, hmv_eq] at hterm_le
      have hvol_le : volume.real ((∑ j : Fin n, lam j • K' j : ConvexBody E) : Set E) ≤
          (2 * ((n : ℝ) * R)) ^ n * t ^ (finrank ℝ U) := by
        have hsub := finset_sum_subset_box_of_mem_subspace I K' U hKU hR_nn hKR ht
        have hbox := volumeReal_subspace_box_bound U (mul_nonneg (Nat.cast_nonneg n) hR_nn) ht
        have hfin : volume {x : E | ‖U.starProjection x‖ ≤ t * ((n : ℝ) * R) ∧
            ‖Uᗮ.starProjection x‖ ≤ (n : ℝ) * R} ≠ ∞ := by
          have hball : {x : E | ‖U.starProjection x‖ ≤ t * ((n : ℝ) * R) ∧
              ‖Uᗮ.starProjection x‖ ≤ (n : ℝ) * R} ⊆
              Metric.closedBall (0 : E) (t * ((n : ℝ) * R) + (n : ℝ) * R) := by
            intro x ⟨h1, h2⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            have hdecomp : x = U.starProjection x + Uᗮ.starProjection x := by
              have h := Submodule.starProjection_add_starProjection_orthogonal (K := U) x
              exact h.symm
            calc ‖x‖ = ‖U.starProjection x + Uᗮ.starProjection x‖ := by rw [← hdecomp]
              _ ≤ ‖U.starProjection x‖ + ‖Uᗮ.starProjection x‖ := norm_add_le _ _
              _ ≤ t * ((n : ℝ) * R) + (n : ℝ) * R := add_le_add h1 h2
          exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
        have hmono : volume.real ((∑ j : Fin n, lam j • K' j : ConvexBody E) : Set E) ≤
            volume.real {x : E | ‖U.starProjection x‖ ≤ t * ((n : ℝ) * R) ∧
              ‖Uᗮ.starProjection x‖ ≤ (n : ℝ) * R} := by
          rw [Measure.real, Measure.real]
          exact ENNReal.toReal_mono hfin (measure_mono hsub)
        exact hmono.trans hbox
      exact hterm_le.trans hvol_le
    let C : ℝ := (2 * ((n : ℝ) * R)) ^ n
    let t : ℝ := max 1 ((C + 1) / mixedVolume K)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hbd := hbound t ht1
    have hpow_le : t ^ (finrank ℝ U) * t ≤ t ^ I.card := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ ht1 (Nat.succ_le_of_lt hI_lt)
    have hlt_lhs : C * t ^ (finrank ℝ U) < t ^ I.card * mixedVolume K := by
      have h1 : C < t * mixedVolume K := by
        have ht2 : (C + 1) / mixedVolume K ≤ t := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right ht2 hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
      calc C * t ^ (finrank ℝ U)
          < (t * mixedVolume K) * t ^ (finrank ℝ U) :=
            mul_lt_mul_of_pos_right h1 (pow_pos ht_pos _)
        _ = (t ^ (finrank ℝ U) * t) * mixedVolume K := by ring
        _ ≤ t ^ I.card * mixedVolume K := mul_le_mul_of_nonneg_right hpow_le hpos.le
    linarith
  · intro hRado
    have hRado_span : ∀ I : Finset (Fin n),
        I.card ≤ finrank ℝ ↥(⨆ i ∈ I, Submodule.span ℝ (K i -ᵥ K i)) := fun I ↦ by
      have h := hRado I
      rwa [vectorSpan_finset_sum_eq_iSup I K (fun i _ ↦ hne i)] at h
    obtain ⟨v, hv_mem, hv_li⟩ :=
      LinearAlgebra.exists_linearIndependent_mem_of_forall_card_le_finrank_iSup_span
        (fun i ↦ K i -ᵥ K i) hRado_span
    choose x hx y hy hxy using hv_mem
    let segB : Fin n → ConvexBody E := fun i ↦
      ⟨segment ℝ (0 : E) (v i), convex_segment 0 (v i), isCompact_segment_real 0 (v i),
        ⟨0, left_mem_segment ℝ 0 (v i)⟩⟩
    let Ktr : Fin n → ConvexBody E := fun i ↦ ConvexBody.singleton (-y i) + KB i
    have hle : ∀ i, segB i ≤ Ktr i := fun i z hz ↦ by
      change z ∈ (Ktr i : Set E)
      rw [coe_singleton_add_convexBody]
      have h0 : (0 : E) ∈ (-y i) +ᵥ K i := ⟨y i, hy i, neg_add_cancel _⟩
      have hv_in : v i ∈ (-y i) +ᵥ K i := ⟨x i, hx i, by
        have h1 : x i - y i = v i := hxy i
        change -y i + x i = v i; rw [add_comm, ← sub_eq_add_neg]; exact h1⟩
      exact ((hconv i).vadd (-y i)).segment_subset h0 hv_in hz
    have hmono := mixedVolume_mono_forall segB Ktr hle
    have hmv_tr : mixedVolume (fun i ↦ (Ktr i : Set E)) = mixedVolume K := by
      simp_rw [Ktr, coe_singleton_add_convexBody]; exact mixedVolume_vadd _ _
    rw [hmv_tr] at hmono
    exact (mixedVolume_segment_pos_of_linearIndependent hv_li).trans_le hmono

/-- If some nonempty subfamily `I` of convex bodies has `finrank (vectorSpan (∑ i ∈ I, K i)) <
I.card`, then `mixedVolume K = 0`. -/
theorem mixedVolume_eq_zero_of_finrank_lt_card {n : ℕ}
    (K : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (K i).Nonempty) (hcomp : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i))
    {I : Finset (Fin n)} (hI : finrank ℝ (vectorSpan ℝ (∑ i ∈ I, K i)) < I.card) :
    mixedVolume K = 0 := by
  let KB : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun i ↦ ⟨K i, hconv i, hcomp i, hne i⟩
  have hnn : 0 ≤ mixedVolume K := mixedVolume_nonneg KB
  refine le_antisymm ?_ hnn
  by_contra hgt; push Not at hgt
  exact (not_le_of_gt hI) ((mixedVolume_pos_iff K hne hcomp hconv).mp hgt I)

/-- If a body `A` appears at least `k` times in a tuple `K` of nonempty compact convex sets and
`finrank (vectorSpan ℝ A) < k`, then `mixedVolume K = 0`. -/
theorem mixedVolume_eq_zero_of_repeated_gt_finrank {n : ℕ}
    (K : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ i, (K i).Nonempty) (hcomp : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i))
    {A : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)}
    (hAI : ∀ i ∈ I, K i = A) (hdim : finrank ℝ (vectorSpan ℝ A) < I.card) :
    mixedVolume K = 0 := by
  refine mixedVolume_eq_zero_of_finrank_lt_card K hne hcomp hconv (I := I) ?_
  rw [vectorSpan_finset_sum_eq_iSup I K (fun i _ ↦ hne i)]
  have hle : (⨆ i ∈ I, vectorSpan ℝ (K i)) ≤ vectorSpan ℝ A :=
    iSup₂_le fun i hi ↦ by rw [hAI i hi]
  exact lt_of_le_of_lt (Submodule.finrank_mono hle) hdim

/-! ### Nontrivial positive and negative witnesses -/

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the two orthogonal unit coordinate segments
`[0, e₀]` and `[0, e₁]` have mixed volume `1 / 2 > 0`. -/
theorem mixedVolume_pos_orthogonal_segments_fin_two :
    mixedVolume (fun i : Fin 2 ↦
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 1 / 2 ∧
    0 < mixedVolume (fun i : Fin 2 ↦
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  rw [mixedVolume_segment_basisFun 2]
  norm_num

/-- Negative witness in `EuclideanSpace ℝ (Fin 2)`: two copies of the unit segment `[0, e₀]` have
`finrank (vectorSpan ℝ [0, e₀]) = 1 < 2` and therefore mixed volume `0`. -/
theorem mixedVolume_eq_zero_parallel_segments_fin_two :
    mixedVolume (fun _ : Fin 2 ↦
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let S : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ 0 e₀
  have hne : S.Nonempty := ⟨0, left_mem_segment ℝ 0 e₀⟩
  have hcomp : IsCompact S := isCompact_segment_real 0 e₀
  have hconv : Convex ℝ S := convex_segment 0 e₀
  have hle : vectorSpan ℝ S ≤ ℝ ∙ e₀ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    obtain ⟨t₁, _, rfl⟩ := (mem_segment_zero_iff e₀ x).mp hx
    obtain ⟨t₂, _, rfl⟩ := (mem_segment_zero_iff e₀ y).mp hy
    change t₁ • e₀ - t₂ • e₀ ∈ ℝ ∙ e₀
    rw [← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have hnorm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    simp [h] at hnorm
  have hdim : finrank ℝ (vectorSpan ℝ S) < (Finset.univ : Finset (Fin 2)).card := by
    calc finrank ℝ (vectorSpan ℝ S)
        ≤ finrank ℝ (ℝ ∙ e₀) := Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton he₀_ne
      _ < (Finset.univ : Finset (Fin 2)).card := by simp
  exact mixedVolume_eq_zero_of_repeated_gt_finrank (fun _ : Fin 2 ↦ S)
    (fun _ ↦ hne) (fun _ ↦ hcomp) (fun _ ↦ hconv) (A := S) (I := Finset.univ)
    (fun _ _ ↦ rfl) hdim

end Convex
