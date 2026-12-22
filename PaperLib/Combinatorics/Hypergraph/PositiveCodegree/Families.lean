module

public import PaperLib.Combinatorics.Hypergraph.PositiveCodegree.Basic

/-!
# Generalized Triangles, `Σ_r`, and `5`-Wheel Blowups

This module defines and analyzes the canonical extremal hypergraph families associated with
positive codegree Andrásfai–Erdős–Sós theorems:

1. **The `r`-uniform generalized triangle `T_r` (`genTriangle r`)**:
   - `TauCeti.UniformHypergraph.genTriangle`, `genTriangle_edges_eq`,
     `genTriangle_three_eq_generalizedTriangle`, `embeds_genTriangle_iff`,
     `not_embeds_genTriangle_elim`, `not_embeds_genTriangle_of_isRPartite`, and
     `not_cliqueFree_shadowGraph_genTriangle`.
2. **The cancellative triple family `Σ_r` (`sigmaFamily r`)**:
   - `TauCeti.UniformHypergraph.sigmaFamily`, `sigmaFamily_def`, `genTriangle_mem_sigmaFamily`,
     and `isFree_sigmaFamily_iff`.
3. **The `r`-uniform `5`-wheel `W_5^r` and its blowups `W_5^r[x_1, ..., x_{r-2}, y_1, ..., y_5]`**:
   - `TauCeti.UniformHypergraph.wheelFiveHypergraph`, `wheelFiveHypergraph_edges_eq`,
     `wheelFiveHypergraphBlowup`, `mem_edges_wheelFiveHypergraphBlowup_iff`,
     `card_wheelFiveHypergraphBlowup_verts`.
   - `isFree_sigmaFamily_wheelFiveHypergraphBlowup`,
     `not_embeds_genTriangle_wheelFiveHypergraphBlowup`,
     `not_isRPartite_wheelFiveHypergraphBlowup`,
     `shadow_wheelFiveHypergraphBlowup_balanced_nonempty`,
     `card_coNeighborhood_wheelFiveHypergraphBlowup_balanced`,
     `not_isRPartite_wheelFiveHypergraph`, and `not_embeds_genTriangle_wheelFiveHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.genTriangle`, `sigmaFamily`
- `TauCeti.UniformHypergraph.wheelFiveHypergraph`, `wheelFiveHypergraphBlowup`

## References

* Xizhi Liu, Sijie Ren, Jian Wang, *Positive codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem
  for the generalized triangle*, arXiv:2411.07090 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

section GeneralizedTriangleAndSigma

variable {r : ℕ} {V : Type*}

/-- The **`r`-uniform generalized triangle** `T_r` on `Fin (2 * r - 1)` (`r ≥ 2`), with hyperedges
`{0, ..., r - 2, r - 1}`, `{0, ..., r - 2, r}`, and `{r - 1, r, ..., 2 * r - 2}`. -/
def genTriangle (r : ℕ) : UniformHypergraph r (Fin (2 * r - 1)) where
  edges :=
    if hr : 2 ≤ r then
      let base : Finset (Fin (2 * r - 1)) := univ.filter (fun x ↦ x.val < r - 1)
      { insert ⟨r - 1, by omega⟩ base,
        insert ⟨r, by omega⟩ base,
        univ.filter (fun x : Fin (2 * r - 1) ↦ r - 1 ≤ x.val) }
    else ∅
  edge_card e he := by
    split_ifs at he with hr
    · dsimp only at he
      have hbase_card : #(univ.filter (fun x : Fin (2 * r - 1) ↦ x.val < r - 1)) = r - 1 := by
        refine Eq.trans ?_ (card_range (r - 1))
        refine card_bij (fun x _ ↦ x.val)
          (fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
      have htail_card : #(univ.filter (fun x : Fin (2 * r - 1) ↦ r - 1 ≤ x.val)) = r := by
        refine Eq.trans ?_ (card_range r)
        refine card_bij (fun x _ ↦ x.val - (r - 1))
          (fun x hx ↦ mem_range.mpr (by have := x.isLt; have := (mem_filter.mp hx).2; omega))
          (fun x₁ hx₁ x₂ hx₂ h ↦ Fin.ext (by
            have h1 := (mem_filter.mp hx₁).2
            have h2 := (mem_filter.mp hx₂).2
            omega))
          (fun k hk ↦ ⟨⟨k + (r - 1), by rw [mem_range] at hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [card_insert_of_notMem (by simp), hbase_card]; omega
      · rw [card_insert_of_notMem (by simp), hbase_card]; omega
      · exact htail_card
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `(genTriangle r).edges` when `2 ≤ r`. -/
lemma genTriangle_edges_eq {r : ℕ} (hr : 2 ≤ r) :
    (genTriangle r).edges =
      let base : Finset (Fin (2 * r - 1)) := univ.filter (fun x ↦ x.val < r - 1)
      { insert ⟨r - 1, by omega⟩ base,
        insert ⟨r, by omega⟩ base,
        univ.filter (fun x : Fin (2 * r - 1) ↦ r - 1 ≤ x.val) } := by
  dsimp [genTriangle]
  exact dite_eq_left hr

/-- For `r = 3`, `genTriangle 3` coincides with `generalizedTriangle`. -/
lemma genTriangle_three_eq_generalizedTriangle : genTriangle 3 = generalizedTriangle := by
  ext e
  rw [genTriangle_edges_eq (by decide), generalizedTriangle_edges_def]
  revert e
  decide

/-- Vertex-subset characterization of embeddings of `genTriangle r` (`2 ≤ r`) into `H`. -/
theorem embeds_genTriangle_iff [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (H : UniformHypergraph r V) :
    (genTriangle r).Embeds H ↔
      ∃ (S : Finset V) (x y : V) (T : Finset V),
        #S = r - 1 ∧ #T = r - 2 ∧ x ∉ S ∧ y ∉ S ∧ x ≠ y ∧
          Disjoint S T ∧ x ∉ T ∧ y ∉ T ∧
          insert x S ∈ H.edges ∧ insert y S ∈ H.edges ∧ insert x (insert y T) ∈ H.edges := by
  rw [embeds_iff]
  constructor
  · rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    let base₀ : Finset (Fin (2 * r - 1)) := univ.filter (fun i ↦ i.val < r - 1)
    let tail₀ : Finset (Fin (2 * r - 1)) := univ.filter (fun i ↦ r + 1 ≤ i.val)
    let i_x : Fin (2 * r - 1) := ⟨r - 1, by omega⟩
    let i_y : Fin (2 * r - 1) := ⟨r, by omega⟩
    have hbase₀_card : #base₀ = r - 1 := by
      refine Eq.trans ?_ (card_range (r - 1))
      refine card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
    have htail₀_card : #tail₀ = r - 2 := by
      refine Eq.trans ?_ (card_range (r - 2))
      refine card_bij (fun i _ ↦ i.val - (r + 1))
        (fun i hi ↦ mem_range.mpr (by have := i.isLt; have := (mem_filter.mp hi).2; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
          have h1 := (mem_filter.mp hi₁).2
          have h2 := (mem_filter.mp hi₂).2
          omega))
        (fun k hk ↦ ⟨⟨k + (r + 1), by rw [mem_range] at hk; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    have himg1 : (insert i_x base₀).image f ∈ H.edges :=
      (isHom_iff.mp hhom) _ (by rw [genTriangle_edges_eq hr]; simp [base₀, i_x])
    have himg2 : (insert i_y base₀).image f ∈ H.edges :=
      (isHom_iff.mp hhom) _ (by rw [genTriangle_edges_eq hr]; simp [base₀, i_y])
    have h3_eq : (univ.filter (fun i : Fin (2 * r - 1) ↦ r - 1 ≤ i.val)) =
        insert i_x (insert i_y tail₀) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i_x, i_y, tail₀]
      omega
    have himg3 : (insert i_x (insert i_y tail₀)).image f ∈ H.edges := by
      rw [← h3_eq]
      exact (isHom_iff.mp hhom) _ (by rw [genTriangle_edges_eq hr]; simp)
    refine ⟨base₀.image f, f i_x, f i_y, tail₀.image f,
      (card_image_of_injective _ hinj).trans hbase₀_card,
      (card_image_of_injective _ hinj).trans htail₀_card, ?_, ?_,
      hinj.ne (Fin.ne_of_val_ne (by dsimp [i_x, i_y]; omega)), ?_, ?_, ?_,
      by simpa [image_insert] using himg1,
      by simpa [image_insert] using himg2,
      by simpa [image_insert] using himg3⟩
    · simp only [base₀, mem_image, mem_filter, mem_univ, true_and]
      rintro ⟨i, hi, hEq⟩
      have := Fin.ext_iff.mp (hinj hEq)
      dsimp [i_x] at this
      omega
    · simp only [base₀, mem_image, mem_filter, mem_univ, true_and]
      rintro ⟨i, hi, hEq⟩
      have := Fin.ext_iff.mp (hinj hEq)
      dsimp [i_y] at this
      omega
    · rw [Finset.disjoint_left]
      simp only [base₀, tail₀, mem_image, mem_filter, mem_univ, true_and]
      rintro _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, hEq⟩
      have := Fin.ext_iff.mp (hinj hEq)
      omega
    · simp only [tail₀, mem_image, mem_filter, mem_univ, true_and]
      rintro ⟨i, hi, hEq⟩
      have := Fin.ext_iff.mp (hinj hEq)
      dsimp [i_x] at this
      omega
    · simp only [tail₀, mem_image, mem_filter, mem_univ, true_and]
      rintro ⟨i, hi, hEq⟩
      have := Fin.ext_iff.mp (hinj hEq)
      dsimp [i_y] at this
      omega
  · rintro ⟨S, x, y, T, hS, hT, hxS, hyS, hxy, hST, hxT, hyT, he1, he2, he3⟩
    let eS : Fin (r - 1) ≃ S := (Fin.castOrderIso hS.symm).toEquiv.trans S.equivFin.symm
    let eT : Fin (r - 2) ≃ T := (Fin.castOrderIso hT.symm).toEquiv.trans T.equivFin.symm
    have hS_inj : ∀ a b : Fin (r - 1), (eS a).val = (eS b).val → a = b :=
      fun a b h ↦ eS.injective (Subtype.ext h)
    have hT_inj : ∀ a b : Fin (r - 2), (eT a).val = (eT b).val → a = b :=
      fun a b h ↦ eT.injective (Subtype.ext h)
    let f : Fin (2 * r - 1) → V := fun i ↦
      if h1 : i.val < r - 1 then (eS ⟨i.val, h1⟩).val
      else if h2 : i.val = r - 1 then x
      else if h3 : i.val = r then y
      else (eT ⟨i.val - (r + 1), by omega⟩).val
    have f_lt : ∀ {i : Fin (2 * r - 1)} (h : i.val < r - 1), f i = (eS ⟨i.val, h⟩).val :=
      fun h ↦ dite_eq_left h
    have f_eq1 : ∀ {i : Fin (2 * r - 1)} (h : i.val = r - 1), f i = x :=
      fun h ↦ (dite_eq_right (by omega)).trans (dite_eq_left h)
    have f_eq2 : ∀ {i : Fin (2 * r - 1)} (h : i.val = r), f i = y :=
      fun h ↦ (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (dite_eq_left h))
    have f_gt : ∀ {i : Fin (2 * r - 1)} (h : r < i.val), f i =
        (eT ⟨i.val - (r + 1), by omega⟩).val :=
      fun h ↦ (dite_eq_right (by omega)).trans
        ((dite_eq_right (by omega)).trans (dite_eq_right (by omega)))
    have hf_inj : Function.Injective f := by
      intro i j hij
      rcases lt_or_ge i.val (r - 1) with hi1 | hi1
      · rcases lt_or_ge j.val (r - 1) with hj1 | hj1
        · rw [f_lt hi1, f_lt hj1] at hij
          exact Fin.ext (Fin.mk.inj (hS_inj ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ hij))
        · exfalso
          have hiS : (eS ⟨i.val, hi1⟩).val ∈ S := (eS _).property
          rw [f_lt hi1] at hij
          by_cases hj2 : j.val = r - 1
          · rw [f_eq1 hj2] at hij; exact hxS (hij ▸ hiS)
          · by_cases hj3 : j.val = r
            · rw [f_eq2 hj3] at hij; exact hyS (hij ▸ hiS)
            · have hj4 : r < j.val := by omega
              rw [f_gt hj4] at hij
              exact Finset.disjoint_left.mp hST hiS (hij ▸ (eT _).property)
      · rcases lt_or_ge j.val (r - 1) with hj1 | hj1
        · exfalso
          have hjS : (eS ⟨j.val, hj1⟩).val ∈ S := (eS _).property
          rw [f_lt hj1] at hij
          by_cases hi2 : i.val = r - 1
          · rw [f_eq1 hi2] at hij; exact hxS (hij.symm ▸ hjS)
          · by_cases hi3 : i.val = r
            · rw [f_eq2 hi3] at hij; exact hyS (hij.symm ▸ hjS)
            · have hi4 : r < i.val := by omega
              rw [f_gt hi4] at hij
              exact Finset.disjoint_left.mp hST hjS (hij.symm ▸ (eT _).property)
        · by_cases hi2 : i.val = r - 1 <;> by_cases hj2 : j.val = r - 1
          · exact Fin.ext (hi2.trans hj2.symm)
          · exfalso
            rw [f_eq1 hi2] at hij
            by_cases hj3 : j.val = r
            · rw [f_eq2 hj3] at hij; exact hxy hij
            · have hj4 : r < j.val := by omega
              rw [f_gt hj4] at hij; exact hxT (hij ▸ (eT _).property)
          · exfalso
            rw [f_eq1 hj2] at hij
            by_cases hi3 : i.val = r
            · rw [f_eq2 hi3] at hij; exact hxy hij.symm
            · have hi4 : r < i.val := by omega
              rw [f_gt hi4] at hij; exact hxT (hij.symm ▸ (eT _).property)
          · by_cases hi3 : i.val = r <;> by_cases hj3 : j.val = r
            · exact Fin.ext (hi3.trans hj3.symm)
            · exfalso
              have hj4 : r < j.val := by omega
              rw [f_eq2 hi3, f_gt hj4] at hij
              exact hyT (hij ▸ (eT _).property)
            · exfalso
              have hi4 : r < i.val := by omega
              rw [f_gt hi4, f_eq2 hj3] at hij
              exact hyT (hij.symm ▸ (eT _).property)
            · have hi4 : r < i.val := by omega
              have hj4 : r < j.val := by omega
              rw [f_gt hi4, f_gt hj4] at hij
              have hIdx := Fin.ext_iff.mp (hT_inj _ _ hij)
              dsimp at hIdx
              exact Fin.ext (by omega)
    have hbase_img : (univ.filter (fun i : Fin (2 * r - 1) ↦ i.val < r - 1)).image f = S := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [f_lt hi]
        exact (eS _).property
      · intro hv
        let idx := eS.symm ⟨v, hv⟩
        refine ⟨⟨idx.val, by omega⟩, idx.isLt, ?_⟩
        rw [f_lt idx.isLt]
        exact congrArg Subtype.val (eS.apply_symm_apply ⟨v, hv⟩)
    have htail_img : (univ.filter (fun i : Fin (2 * r - 1) ↦ r - 1 ≤ i.val)).image f =
        insert x (insert y T) := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hi2 : i.val = r - 1
        · exact Or.inl (f_eq1 hi2)
        · by_cases hi3 : i.val = r
          · exact Or.inr (Or.inl (f_eq2 hi3))
          · have hi4 : r < i.val := by omega
            refine Or.inr (Or.inr ?_)
            rw [f_gt hi4]
            exact (eT _).property
      · rintro (rfl | rfl | hvT)
        · exact ⟨⟨r - 1, by omega⟩, by dsimp; omega, f_eq1 rfl⟩
        · exact ⟨⟨r, by omega⟩, by dsimp; omega, f_eq2 rfl⟩
        · let idx := eT.symm ⟨v, hvT⟩
          refine ⟨⟨idx.val + (r + 1), by omega⟩, by dsimp; omega, ?_⟩
          have hi4 : r < (⟨idx.val + (r + 1), by omega⟩ : Fin (2 * r - 1)).val := by dsimp; omega
          rw [f_gt hi4]
          have hsub : (⟨(idx.val + (r + 1)) - (r + 1), by omega⟩ : Fin (r - 2)) = idx :=
            Fin.ext (by dsimp; omega)
          rw [hsub]
          exact congrArg Subtype.val (eT.apply_symm_apply ⟨v, hvT⟩)
    refine ⟨f, isEmbed_iff.mpr ⟨hf_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [genTriangle_edges_eq hr] at he
    dsimp only at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [image_insert, hbase_img, f_eq1 rfl]
      exact he1
    · rw [image_insert, hbase_img, f_eq2 rfl]
      exact he2
    · rw [htail_img]
      exact he3

/-- Elimination principle for `genTriangle r`-freeness (`2 ≤ r`): three edges `insert x S`,
`insert y S`, `C` with `#S = r - 1`, `x ≠ y`, `x, y ∉ S`, `{x, y} ⊆ C`, and `Disjoint C S` cannot
simultaneously belong to `H.edges`. -/
lemma not_embeds_genTriangle_elim [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hfree : ¬ (genTriangle r).Embeds H)
    {S C : Finset V} {x y : V} (hS : #S = r - 1) (hxS : x ∉ S) (hyS : y ∉ S) (hxy : x ≠ y)
    (h1 : insert x S ∈ H.edges) (h2 : insert y S ∈ H.edges) (h3 : C ∈ H.edges)
    (hxC : x ∈ C) (hyC : y ∈ C) (hCS : Disjoint C S) : False := by
  let T := (C.erase x).erase y
  have hy_er : y ∈ C.erase x := mem_erase.mpr ⟨hxy.symm, hyC⟩
  have hT_card : #T = r - 2 := by
    rw [card_erase_of_mem hy_er, card_erase_of_mem hxC, H.edge_card C h3]
    omega
  have hST : Disjoint S T :=
    hCS.symm.mono_right ((erase_subset y (C.erase x)).trans (erase_subset x C))
  have hxT : x ∉ T := fun h ↦ notMem_erase x C ((erase_subset y (C.erase x)) h)
  have hyT : y ∉ T := notMem_erase y (C.erase x)
  have hC_eq : insert x (insert y T) = C := by
    rw [insert_erase hy_er, insert_erase hxC]
  exact hfree ((embeds_genTriangle_iff hr H).mpr
    ⟨S, x, y, T, hS, hT_card, hxS, hyS, hxy, hST, hxT, hyT, h1, h2, hC_eq ▸ h3⟩)

/-- Every `r`-partite `r`-uniform hypergraph (`2 ≤ r`) is `T_r`-free. -/
theorem not_embeds_genTriangle_of_isRPartite [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hpart : H.IsRPartite) : ¬ (genTriangle r).Embeds H := by
  rcases (isRPartite_iff_exists_injOn H).mp hpart with ⟨c, hc⟩
  rw [embeds_genTriangle_iff hr H]
  rintro ⟨S, x, y, T, hS, hT, hxS, hyS, hxy, hST, hxT, hyT, h1, h2, h3⟩
  have himg1 : (insert x S).image c = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn (hc _ h1), H.edge_card _ h1]
    exact (Fintype.card_fin r).symm
  have hcx_not : c x ∉ S.image c := fun h ↦ by
    rcases mem_image.mp h with ⟨s, hsS, hcs⟩
    have hxs : x = s := hc _ h1 (mem_insert_self x S) (mem_insert_of_mem hsS) hcs.symm
    exact hxS (hxs ▸ hsS)
  have hcy_not : c y ∉ S.image c := fun h ↦ by
    rcases mem_image.mp h with ⟨s, hsS, hcs⟩
    have hys : y = s := hc _ h2 (mem_insert_self y S) (mem_insert_of_mem hsS) hcs.symm
    exact hyS (hys ▸ hsS)
  have hcxy_eq : c x = c y := by
    have hcy_mem : c y ∈ (insert x S).image c := himg1 ▸ mem_univ (c y)
    rw [image_insert, mem_insert] at hcy_mem
    exact (hcy_mem.resolve_right hcy_not).symm
  exact hxy (hc _ h3 (mem_insert_self x (insert y T))
    (mem_insert_of_mem (mem_insert_self y T)) hcxy_eq)

/-- For `3 ≤ r`, the `(r - 2)`-th shadow graph of `genTriangle r` contains a `(r + 1)`-clique
(in particular, `generalizedTriangle.shadowGraph` contains `K_4`). -/
theorem not_cliqueFree_shadowGraph_genTriangle {r : ℕ} (hr : 3 ≤ r) :
    ¬ (genTriangle r).shadowGraph.CliqueFree (r + 1) := by
  rw [not_cliqueFree_shadowGraph_iff (genTriangle r) (by omega) (r + 1)]
  let base : Finset (Fin (2 * r - 1)) := univ.filter (fun x ↦ x.val < r - 1)
  let ix : Fin (2 * r - 1) := ⟨r - 1, by omega⟩
  let iy : Fin (2 * r - 1) := ⟨r, by omega⟩
  let tail : Finset (Fin (2 * r - 1)) := univ.filter (fun x ↦ r - 1 ≤ x.val)
  let S : Finset (Fin (2 * r - 1)) := univ.filter (fun x ↦ x.val ≤ r)
  have hScard : #S = r + 1 := by
    refine Eq.trans ?_ (card_range (r + 1))
    refine card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ mem_range.mpr (by have := (mem_filter.mp hx).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk_le⟩, rfl⟩
  refine ⟨S, hScard, fun u hu v hv huv ↦ ?_⟩
  have hu_le : u.val ≤ r := (mem_filter.mp hu).2
  have hv_le : v.val ≤ r := (mem_filter.mp hv).2
  have h_pair_le : ∀ a b : Fin (2 * r - 1), a.val < b.val → b.val ≤ r →
      ∃ E ∈ (genTriangle r).edges, {a, b} ⊆ E := fun a b hab hb ↦ by
    rw [genTriangle_edges_eq (by omega)]
    dsimp only
    by_cases hbr : b.val < r - 1
    · refine ⟨insert ix base, mem_insert_self _ _, insert_subset_iff.mpr
        ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by omega⟩),
         singleton_subset_iff.mpr (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hbr⟩))⟩⟩
    · by_cases hbeq : b.val = r - 1
      · have hbx : b = ix := Fin.ext hbeq
        refine ⟨insert ix base, mem_insert_self _ _, insert_subset_iff.mpr
          ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by omega⟩),
           singleton_subset_iff.mpr (hbx ▸ mem_insert_self ix base)⟩⟩
      · have hbr_eq : b.val = r := by omega
        have hby : b = iy := Fin.ext hbr_eq
        by_cases ha : a.val < r - 1
        · refine ⟨insert iy base, mem_insert_of_mem (mem_insert_self _ _), insert_subset_iff.mpr
            ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ha⟩),
             singleton_subset_iff.mpr (hby ▸ mem_insert_self iy base)⟩⟩
        · refine ⟨tail, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩,
              singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by omega⟩)⟩⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
  · exact h_pair_le u v hlt hv_le
  · obtain ⟨E, hE, hvu⟩ := h_pair_le v u hgt hu_le
    exact ⟨E, hE, Finset.pair_comm v u ▸ hvu⟩

/-- The family `Σ_r` of `3`-edge `r`-uniform hypergraphs `{A, B, C}` satisfying `#(A ∩ B) = r - 1`
and `A ∆ B ⊆ C`. -/
def sigmaFamily (r : ℕ) : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  {G | #G.2.edges = 3 ∧ ∃ A ∈ G.2.edges, ∃ B ∈ G.2.edges, ∃ C ∈ G.2.edges,
    #(A ∩ B) = r - 1 ∧ symmDiff A B ⊆ C}

/-- Definitional unfolding of `sigmaFamily r`. -/
lemma sigmaFamily_def (r : ℕ) :
    sigmaFamily r =
      {G : Σ m : ℕ, UniformHypergraph r (Fin m) |
        #G.2.edges = 3 ∧ ∃ A ∈ G.2.edges, ∃ B ∈ G.2.edges, ∃ C ∈ G.2.edges,
          #(A ∩ B) = r - 1 ∧ symmDiff A B ⊆ C} := rfl

/-- For `2 ≤ r`, the generalized triangle `genTriangle r` belongs to `sigmaFamily r`. -/
theorem genTriangle_mem_sigmaFamily {r : ℕ} (hr : 2 ≤ r) :
    (⟨2 * r - 1, genTriangle r⟩ : Σ m : ℕ, UniformHypergraph r (Fin m)) ∈ sigmaFamily r := by
  let base : Finset (Fin (2 * r - 1)) := univ.filter (fun x ↦ x.val < r - 1)
  let x : Fin (2 * r - 1) := ⟨r - 1, by omega⟩
  let y : Fin (2 * r - 1) := ⟨r, by omega⟩
  let A := insert x base
  let B := insert y base
  let C := univ.filter (fun z : Fin (2 * r - 1) ↦ r - 1 ≤ z.val)
  have hxy : x ≠ y := fun h ↦ by have := Fin.ext_iff.mp h; dsimp [x, y] at this; omega
  have hxB : x ∉ B := fun h ↦ by
    simp only [B, base, x, y, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff] at h
    omega
  have hyA : y ∉ A := fun h ↦ by
    simp only [A, base, x, y, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff] at h
    omega
  have hxC : x ∈ C := mem_filter.mpr ⟨mem_univ _, by dsimp [x]; omega⟩
  have hyC : y ∈ C := mem_filter.mpr ⟨mem_univ _, by dsimp [y]; omega⟩
  have hAC : A ≠ C := fun h ↦ hyA (h ▸ hyC)
  have hBC : B ≠ C := fun h ↦ hxB (h ▸ hxC)
  have hAB : A ≠ B := fun h ↦ hxB (h ▸ mem_insert_self x base)
  have hA_not : A ∉ ({B, C} : Finset (Finset (Fin (2 * r - 1)))) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hAB, hAC⟩
  have hcard3 : #(genTriangle r).edges = 3 := by
    rw [genTriangle_edges_eq hr]
    exact (card_insert_of_notMem hA_not).trans (congrArg (· + 1) (card_pair hBC))
  have hAB_inter : A ∩ B = base := by
    ext z
    simp only [mem_inter, mem_insert, A, B]
    constructor
    · rintro ⟨h1 | hzA, h2 | hzB⟩
      · exact absurd (h1.symm.trans h2) hxy
      · exact hzB
      · exact hzA
      · exact hzA
    · intro hz
      exact ⟨Or.inr hz, Or.inr hz⟩
  have hbase_card : #base = r - 1 := by
    refine Eq.trans ?_ (card_range (r - 1))
    refine card_bij (fun z _ ↦ z.val)
      (fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
  have hsymm : symmDiff A B ⊆ C := by
    intro z hz
    rcases mem_symmDiff.mp hz with ⟨hzA, hzB⟩ | ⟨hzB, hzA⟩
    · rcases mem_insert.mp hzA with rfl | hz_base
      · exact hxC
      · exact absurd (mem_insert_of_mem hz_base) hzB
    · rcases mem_insert.mp hzB with rfl | hz_base
      · exact hyC
      · exact absurd (mem_insert_of_mem hz_base) hzA
  refine ⟨hcard3, A, ?_, B, ?_, C, ?_, hAB_inter ▸ hbase_card, hsymm⟩ <;>
    rw [genTriangle_edges_eq hr] <;> simp [A, B, C, base, x, y]

/-- Characterization of `Σ_r`-freeness (`2 ≤ r`): `H` is `sigmaFamily r`-free iff no three edges
`A, B, C ∈ H.edges` satisfy `#(A ∩ B) = r - 1` and `A ∆ B ⊆ C`. -/
theorem isFree_sigmaFamily_iff [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (H : UniformHypergraph r V) :
    H.IsFree (sigmaFamily r) ↔
      ∀ A ∈ H.edges, ∀ B ∈ H.edges, ∀ C ∈ H.edges, #(A ∩ B) = r - 1 → ¬ symmDiff A B ⊆ C := by
  rw [isFree_iff]
  constructor
  · intro hfree A hA B hB C hC hinter hsymm
    have hAB_ne : A ≠ B := fun h ↦ by
      subst h; rw [inter_self, H.edge_card A hA] at hinter; omega
    have hsymm_card : #(symmDiff A B) = 2 := by
      rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [inter_comm] at h2
      have hA_card := H.edge_card A hA
      have hB_card := H.edge_card B hB
      omega
    obtain ⟨x, y, hxy, hsymm_eq⟩ := card_eq_two.mp hsymm_card
    have hx_symm : x ∈ symmDiff A B := hsymm_eq.symm ▸ mem_insert_self x {y}
    have hy_symm : y ∈ symmDiff A B := hsymm_eq.symm ▸ mem_insert_of_mem (mem_singleton_self y)
    have hAC_ne : A ≠ C := by
      rcases mem_symmDiff.mp hx_symm with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
      · rcases mem_symmDiff.mp hy_symm with ⟨hyA, hyB⟩ | ⟨hyB, hyA⟩
        · have hsub : ({x, y} : Finset V) ⊆ A \ B :=
            insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩,
              singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyA, hyB⟩)⟩
          have hle := card_le_card hsub
          have h1 := card_sdiff_add_card_inter A B
          have hA_card := H.edge_card A hA
          rw [card_pair hxy] at hle
          omega
        · exact fun h ↦ hyA (h ▸ hsymm hy_symm)
      · exact fun h ↦ hxA (h ▸ hsymm hx_symm)
    have hBC_ne : B ≠ C := by
      rcases mem_symmDiff.mp hx_symm with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
      · exact fun h ↦ hxB (h ▸ hsymm hx_symm)
      · rcases mem_symmDiff.mp hy_symm with ⟨hyA, hyB⟩ | ⟨hyB, hyA⟩
        · exact fun h ↦ hyB (h ▸ hsymm hy_symm)
        · have hsub : ({x, y} : Finset V) ⊆ B \ A :=
            insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hxB, hxA⟩,
              singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyB, hyA⟩)⟩
          have hle := card_le_card hsub
          have h2 := card_sdiff_add_card_inter B A
          rw [inter_comm] at h2
          have hB_card := H.edge_card B hB
          rw [card_pair hxy] at hle
          omega
    let U := A ∪ B ∪ C
    have hAU : A ⊆ U := subset_union_left.trans subset_union_left
    have hBU : B ⊆ U := subset_union_right.trans subset_union_left
    have hCU : C ⊆ U := subset_union_right
    have hU_pos : 0 < #U := by
      have hle := card_le_card hAU
      rw [H.edge_card A hA] at hle
      omega
    let φ := U.equivFin
    let ψ : V → Fin #U := fun v ↦ if hv : v ∈ U then φ ⟨v, hv⟩ else ⟨0, hU_pos⟩
    have hψ_inj : Set.InjOn ψ (U : Set V) := fun v₁ hv₁ v₂ hv₂ hEq ↦ by
      simp only [ψ, mem_coe.mp hv₁, mem_coe.mp hv₂, ↓reduceDIte] at hEq
      exact Subtype.ext_iff.mp (φ.injective hEq)
    have h_inj_lift : ∀ E₁ E₂ : Finset V, E₁ ⊆ U → E₂ ⊆ U →
        E₁.image ψ = E₂.image ψ → E₁ = E₂ := fun E₁ E₂ h1 h2 hEq ↦ by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨w, hw, hwz⟩ := mem_image.mp (hEq ▸ mem_image_of_mem ψ hz)
        exact (hψ_inj (h2 hw) (h1 hz) hwz) ▸ hw
      · obtain ⟨w, hw, hwz⟩ := mem_image.mp (hEq.symm ▸ mem_image_of_mem ψ hz)
        exact (hψ_inj (h1 hw) (h2 hz) hwz) ▸ hw
    let F : UniformHypergraph r (Fin #U) :=
      { edges := { A.image ψ, B.image ψ, C.image ψ }
        edge_card := fun e he ↦ by
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · rw [card_image_of_injOn (hψ_inj.mono hAU), H.edge_card A hA]
          · rw [card_image_of_injOn (hψ_inj.mono hBU), H.edge_card B hB]
          · rw [card_image_of_injOn (hψ_inj.mono hCU), H.edge_card C hC] }
    have hF_card : #F.edges = 3 := by
      have hnot : A.image ψ ∉ ({B.image ψ, C.image ψ} : Finset (Finset (Fin #U))) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hAB_ne (h_inj_lift A B hAU hBU h),
               fun h ↦ hAC_ne (h_inj_lift A C hAU hCU h)⟩
      exact (card_insert_of_notMem hnot).trans
        (congrArg (· + 1) (card_pair (fun h ↦ hBC_ne (h_inj_lift B C hBU hCU h))))
    have hF_inter : #(A.image ψ ∩ B.image ψ) = r - 1 := by
      have himg_inter : A.image ψ ∩ B.image ψ = (A ∩ B).image ψ := by
        ext i
        simp only [mem_inter, mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          have hab' : a = b := hψ_inj (hAU ha) (hBU hb) hab.symm
          exact ⟨a, ⟨ha, hab' ▸ hb⟩, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩
      rw [himg_inter, card_image_of_injOn (hψ_inj.mono (inter_subset_left.trans hAU)), hinter]
    have hF_symm : symmDiff (A.image ψ) (B.image ψ) ⊆ C.image ψ := by
      intro i hi
      rcases mem_symmDiff.mp hi with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
      · rcases mem_image.mp hiA with ⟨a, ha, rfl⟩
        have ha_notB : a ∉ B := fun haB ↦ hiB (mem_image_of_mem ψ haB)
        exact mem_image_of_mem ψ (hsymm (mem_symmDiff.mpr (Or.inl ⟨ha, ha_notB⟩)))
      · rcases mem_image.mp hiB with ⟨b, hb, rfl⟩
        have hb_notA : b ∉ A := fun hbA ↦ hiA (mem_image_of_mem ψ hbA)
        exact mem_image_of_mem ψ (hsymm (mem_symmDiff.mpr (Or.inr ⟨hb, hb_notA⟩)))
    have hF_mem : (⟨#U, F⟩ : Σ m : ℕ, UniformHypergraph r (Fin m)) ∈ sigmaFamily r :=
      ⟨hF_card, A.image ψ, by simp [F], B.image ψ, by simp [F], C.image ψ, by simp [F],
        hF_inter, hF_symm⟩
    refine hfree ⟨#U, F⟩ hF_mem (embeds_iff.mpr ⟨fun i ↦ (φ.symm i).val, isEmbed_iff.mpr
      ⟨fun i₁ i₂ h ↦ φ.symm.injective (Subtype.ext h), isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    have hmap_eq : ∀ E : Finset V, E ⊆ U →
        (E.image ψ).image (fun i ↦ (φ.symm i).val) = E := fun E hEU ↦ by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨w, hwE, rfl⟩, rfl⟩
        simp only [ψ, hEU hwE, ↓reduceDIte, φ.symm_apply_apply]
        exact hwE
      · intro hzE
        refine ⟨ψ z, ⟨z, hzE, rfl⟩, ?_⟩
        simp only [ψ, hEU hzE, ↓reduceDIte, φ.symm_apply_apply]
    dsimp [F] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rwa [hmap_eq A hAU]
    · rwa [hmap_eq B hBU]
    · rwa [hmap_eq C hCU]
  · rintro h ⟨m, F⟩ ⟨_, A₀, hA₀, B₀, hB₀, C₀, hC₀, hinter₀, hsymm₀⟩ hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have hhom' := isHom_iff.mp hhom
    have hinter : #((A₀.image f) ∩ (B₀.image f)) = r - 1 := by
      rw [← image_inter _ _ hinj, card_image_of_injective _ hinj, hinter₀]
    have hsymm : symmDiff (A₀.image f) (B₀.image f) ⊆ C₀.image f := by
      rw [← image_symmDiff _ _ hinj]
      exact image_subset_image hsymm₀
    exact h (A₀.image f) (hhom' A₀ hA₀) (B₀.image f) (hhom' B₀ hB₀) (C₀.image f) (hhom' C₀ hC₀)
      hinter hsymm

end GeneralizedTriangleAndSigma

section WheelFiveBlowup

/-- The **$r$-uniform $5$-wheel** `W_5^r` on `Fin (r - 2) ⊕ Fin 5` (`r ≥ 2`), with `5` hyperedges
`{u_1, ..., u_{r-2}, v_j, v_{j+1}}` for `j ∈ Fin 5`. -/
def wheelFiveHypergraph (r : ℕ) : UniformHypergraph r (Fin (r - 2) ⊕ Fin 5) where
  edges :=
    if 2 ≤ r then
      (univ : Finset (Fin 5)).image fun j ↦
        (univ.image Sum.inl) ∪ {Sum.inr j, Sum.inr (j + 1)}
    else ∅
  edge_card e he := by
    split_ifs at he with hr
    · rcases mem_image.mp he with ⟨j, _, rfl⟩
      have hdisj : Disjoint (univ.image Sum.inl : Finset (Fin (r - 2) ⊕ Fin 5))
          {Sum.inr j, Sum.inr (j + 1)} := by
        rw [Finset.disjoint_left]; simp
      have hj_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective, card_fin,
        card_pair (fun h ↦ hj_ne j (Sum.inr.inj h))]
      omega
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `(wheelFiveHypergraph r).edges` when `2 ≤ r`. -/
lemma wheelFiveHypergraph_edges_eq {r : ℕ} (hr : 2 ≤ r) :
    (wheelFiveHypergraph r).edges =
      (univ : Finset (Fin 5)).image fun j ↦
        (univ.image Sum.inl) ∪ {Sum.inr j, Sum.inr (j + 1)} := by
  dsimp [wheelFiveHypergraph]
  exact ite_eq_left hr

/-- The **blowup** `W_5^r[x_1, ..., x_{r-2}, y_1, ..., y_5]` of `W_5^r`, obtained by replacing hub
vertices with parts of sizes `x i` and rim vertices with parts of sizes `y j`. -/
def wheelFiveHypergraphBlowup (r : ℕ) (x : Fin (r - 2) → ℕ) (y : Fin 5 → ℕ) :
    UniformHypergraph r ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) where
  edges :=
    if 2 ≤ r then
      (univ.powersetCard r).filter fun e ↦
        (∀ i : Fin (r - 2), ∃ a : Fin (x i), Sum.inl ⟨i, a⟩ ∈ e) ∧
        (∃ j : Fin 5, (∃ a : Fin (y j), Sum.inr ⟨j, a⟩ ∈ e) ∧
          (∃ b : Fin (y (j + 1)), Sum.inr ⟨j + 1, b⟩ ∈ e))
    else ∅
  edge_card e he := by
    split_ifs at he with hr
    · exact (mem_powersetCard.mp (mem_filter.mp he).1).2
    · exact absurd he (notMem_empty e)

/-- Membership characterization for hyperedges of `wheelFiveHypergraphBlowup r x y`. -/
@[simp, grind =] lemma mem_edges_wheelFiveHypergraphBlowup_iff {r : ℕ}
    {x : Fin (r - 2) → ℕ} {y : Fin 5 → ℕ}
    {e : Finset ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j)))} :
    e ∈ (wheelFiveHypergraphBlowup r x y).edges ↔
      2 ≤ r ∧ #e = r ∧
        (∀ i : Fin (r - 2), ∃ a : Fin (x i), Sum.inl ⟨i, a⟩ ∈ e) ∧
        (∃ j : Fin 5, (∃ a : Fin (y j), Sum.inr ⟨j, a⟩ ∈ e) ∧
          (∃ b : Fin (y (j + 1)), Sum.inr ⟨j + 1, b⟩ ∈ e)) := by
  dsimp [wheelFiveHypergraphBlowup]
  split_ifs with hr
  · simp [hr, mem_powersetCard]
  · simp [hr]

/-- Vertex count of `wheelFiveHypergraphBlowup r x y`. -/
theorem card_wheelFiveHypergraphBlowup_verts (r : ℕ) (x : Fin (r - 2) → ℕ) (y : Fin 5 → ℕ) :
    Fintype.card ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) =
      (∑ i : Fin (r - 2), x i) + (∑ j : Fin 5, y j) := by
  simp [Fintype.card_sum, Fintype.card_sigma]

private lemma sum_inl_congr {α : Type*} {β : α → Type*} {γ : Type*}
    (i : α) {a b : β i} (h : a = b) :
    (Sum.inl ⟨i, a⟩ : (Σ k, β k) ⊕ γ) = Sum.inl ⟨i, b⟩ := by
  subst h
  rfl

private lemma sum_inr_congr {α γ : Type*} {δ : γ → Type*}
    (j : γ) {a b : δ j} (h : a = b) :
    (Sum.inr ⟨j, a⟩ : α ⊕ (Σ k, δ k)) = Sum.inr ⟨j, b⟩ := by
  subst h
  rfl

private lemma wheelFiveHypergraphBlowup_part_unique {r : ℕ} {x : Fin (r - 2) → ℕ} {y : Fin 5 → ℕ}
    {e : Finset ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j)))}
    (he : e ∈ (wheelFiveHypergraphBlowup r x y).edges) :
    (∀ (i : Fin (r - 2)) (a b : Fin (x i)),
      Sum.inl ⟨i, a⟩ ∈ e → Sum.inl ⟨i, b⟩ ∈ e → a = b) ∧
    (∀ (j : Fin 5) (a b : Fin (y j)),
      Sum.inr ⟨j, a⟩ ∈ e → Sum.inr ⟨j, b⟩ ∈ e → a = b) ∧
    (∃ j : Fin 5, (∃ a : Fin (y j), Sum.inr ⟨j, a⟩ ∈ e) ∧
      (∃ b : Fin (y (j + 1)), Sum.inr ⟨j + 1, b⟩ ∈ e) ∧
      ∀ (k : Fin 5) (c : Fin (y k)), Sum.inr ⟨k, c⟩ ∈ e → k = j ∨ k = j + 1) := by
  rcases mem_edges_wheelFiveHypergraphBlowup_iff.mp he with
    ⟨hr, hcard, hhub, j, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩
  choose fx hfx using hhub
  let hubSet : Finset ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) :=
    univ.image fun i ↦ Sum.inl ⟨i, fx i⟩
  let rimSet : Finset ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) :=
    {Sum.inr ⟨j, a₀⟩, Sum.inr ⟨j + 1, b₀⟩}
  have hsub : hubSet ∪ rimSet ⊆ e :=
    union_subset (image_subset_iff.mpr fun i _ ↦ hfx i)
      (insert_subset_iff.mpr ⟨ha₀, singleton_subset_iff.mpr hb₀⟩)
  have hj_succ_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
  have hj_ne : (⟨j, a₀⟩ : Σ k : Fin 5, Fin (y k)) ≠ ⟨j + 1, b₀⟩ := fun h ↦
    absurd (Sigma.mk.inj_iff.mp h).1 (hj_succ_ne j)
  have hcard_un : #(hubSet ∪ rimSet) = r := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      simp only [rimSet, mem_insert, mem_singleton] at h2
      rcases h2 with h | h <;> exact Sum.inl_ne_inr h)]
    rw [card_image_of_injective _ (fun i₁ i₂ h ↦ (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1),
      card_fin, card_pair (fun h ↦ hj_ne (Sum.inr.inj h))]
    omega
  have he_eq : e = hubSet ∪ rimSet :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨fun i a b ha hb ↦ ?_, fun k a b ha hb ↦ ?_, j, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, fun k c hc ↦ ?_⟩
  · rw [he_eq, mem_union] at ha hb
    rcases ha with ha | ha
    · rcases mem_image.mp ha with ⟨i₁, _, h1⟩
      have hi1 : i₁ = i := (Sigma.mk.inj_iff.mp (Sum.inl.inj h1)).1
      rcases hb with hb | hb
      · rcases mem_image.mp hb with ⟨i₂, _, h2⟩
        have hi2 : i₂ = i := (Sigma.mk.inj_iff.mp (Sum.inl.inj h2)).1
        have hfx12 : HEq (fx i₁) (fx i₂) := by rw [hi1, hi2]
        exact eq_of_heq (((Sigma.mk.inj_iff.mp (Sum.inl.inj h1)).2.symm.trans hfx12).trans
          (Sigma.mk.inj_iff.mp (Sum.inl.inj h2)).2)
      · simp only [rimSet, mem_insert, mem_singleton] at hb
        rcases hb with h | h <;> exact absurd h Sum.inl_ne_inr
    · simp only [rimSet, mem_insert, mem_singleton] at ha
      rcases ha with h | h <;> exact absurd h Sum.inl_ne_inr
  · rw [he_eq, mem_union] at ha hb
    rcases ha with ha | ha
    · rcases mem_image.mp ha with ⟨_, _, h⟩; exact absurd h Sum.inl_ne_inr
    · rcases hb with hb | hb
      · rcases mem_image.mp hb with ⟨_, _, h⟩; exact absurd h Sum.inl_ne_inr
      · simp only [rimSet, mem_insert, mem_singleton] at ha hb
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exact eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2.trans
            (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2.symm)
        · exact absurd ((Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1.symm.trans
            (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).1) (hj_succ_ne j)
        · exact absurd ((Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1.symm.trans
            (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).1) (hj_succ_ne j).symm
        · exact eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2.trans
            (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2.symm)
  · rw [he_eq, mem_union] at hc
    rcases hc with hc | hc
    · rcases mem_image.mp hc with ⟨_, _, h⟩; exact absurd h Sum.inl_ne_inr
    · simp only [rimSet, mem_insert, mem_singleton] at hc
      rcases hc with h | h
      · exact Or.inl (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
      · exact Or.inr (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1

/-- Every blowup `wheelFiveHypergraphBlowup r x y` (`2 ≤ r`) is `Σ_r`-free. -/
theorem isFree_sigmaFamily_wheelFiveHypergraphBlowup {r : ℕ} (hr : 2 ≤ r)
    (x : Fin (r - 2) → ℕ) (y : Fin 5 → ℕ) :
    (wheelFiveHypergraphBlowup r x y).IsFree (sigmaFamily r) := by
  let V := (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))
  rw [isFree_sigmaFamily_iff hr]
  intro A hA B hB C hC hinter hsymm
  rcases wheelFiveHypergraphBlowup_part_unique hA with
    ⟨hA_hub, hA_rim, j₁, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, hA_idx⟩
  rcases wheelFiveHypergraphBlowup_part_unique hB with
    ⟨hB_hub, hB_rim, j₂, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, hB_idx⟩
  rcases wheelFiveHypergraphBlowup_part_unique hC with
    ⟨hC_hub, hC_rim, k, _, _, hC_idx⟩
  have hsymm_sub : ∀ w ∈ A ∪ B, w ∉ A ∩ B → w ∈ C := fun w hwU hwI ↦ by
    apply hsymm
    rcases mem_union.mp hwU with hwA | hwB
    · exact mem_symmDiff.mpr (Or.inl ⟨hwA, fun hwB ↦ hwI (mem_inter.mpr ⟨hwA, hwB⟩)⟩)
    · exact mem_symmDiff.mpr (Or.inr ⟨hwB, fun hwA ↦ hwI (mem_inter.mpr ⟨hwA, hwB⟩)⟩)
  by_cases hj : j₁ = j₂
  · subst hj
    rcases mem_edges_wheelFiveHypergraphBlowup_iff.mp hA with ⟨_, _, hAhub_ex, _⟩
    rcases mem_edges_wheelFiveHypergraphBlowup_iff.mp hB with ⟨_, _, hBhub_ex, _⟩
    have hsame_part_mem : ∀ w ∈ A ∪ B, w ∉ A ∩ B →
        ∃ w' ∈ A ∪ B, w' ∉ A ∩ B ∧ w ≠ w' ∧
        ((∃ (i : Fin (r - 2)) (c c' : Fin (x i)), w = Sum.inl ⟨i, c⟩ ∧ w' = Sum.inl ⟨i, c'⟩) ∨
         (∃ (m : Fin 5) (c c' : Fin (y m)), w = Sum.inr ⟨m, c⟩ ∧ w' = Sum.inr ⟨m, c'⟩)) := by
      intro w hwU hwI
      rcases w with ⟨i, c⟩ | ⟨m, c⟩
      · rcases mem_union.mp hwU with hwA | hwB
        · obtain ⟨c', hc'⟩ := hBhub_ex i
          have hne : (Sum.inl ⟨i, c⟩ : V) ≠ Sum.inl ⟨i, c'⟩ := fun h ↦ by
            rw [← h] at hc'; exact hwI (mem_inter.mpr ⟨hwA, hc'⟩)
          have hc'_not : (Sum.inl ⟨i, c'⟩ : V) ∉ A ∩ B := fun h ↦
            hne (sum_inl_congr i (hA_hub i c c' hwA (mem_inter.mp h).1))
          exact ⟨Sum.inl ⟨i, c'⟩, mem_union_right _ hc', hc'_not, hne, Or.inl ⟨i, c, c', rfl, rfl⟩⟩
        · obtain ⟨c', hc'⟩ := hAhub_ex i
          have hne : (Sum.inl ⟨i, c⟩ : V) ≠ Sum.inl ⟨i, c'⟩ := fun h ↦ by
            rw [← h] at hc'; exact hwI (mem_inter.mpr ⟨hc', hwB⟩)
          have hc'_not : (Sum.inl ⟨i, c'⟩ : V) ∉ A ∩ B := fun h ↦
            hne (sum_inl_congr i (hB_hub i c c' hwB (mem_inter.mp h).2))
          exact ⟨Sum.inl ⟨i, c'⟩, mem_union_left _ hc', hc'_not, hne, Or.inl ⟨i, c, c', rfl, rfl⟩⟩
      · have hm_cases : m = j₁ ∨ m = j₁ + 1 := by
          rcases mem_union.mp hwU with hwA | hwB
          · exact hA_idx m c hwA
          · exact hB_idx m c hwB
        rcases hm_cases with hm_eq | hm_eq
        · subst m
          rcases mem_union.mp hwU with hwA | hwB
          · have hne : (Sum.inr ⟨j₁, c⟩ : V) ≠ Sum.inr ⟨j₁, a₂⟩ := fun h ↦ by
              rw [← h] at ha₂; exact hwI (mem_inter.mpr ⟨hwA, ha₂⟩)
            have ha₂_not : (Sum.inr ⟨j₁, a₂⟩ : V) ∉ A ∩ B := fun h ↦
              hne (sum_inr_congr j₁ (hA_rim j₁ c a₂ hwA (mem_inter.mp h).1))
            exact ⟨Sum.inr ⟨j₁, a₂⟩, mem_union_right _ ha₂, ha₂_not, hne,
              Or.inr ⟨j₁, c, a₂, rfl, rfl⟩⟩
          · have hne : (Sum.inr ⟨j₁, c⟩ : V) ≠ Sum.inr ⟨j₁, a₁⟩ := fun h ↦ by
              rw [← h] at ha₁; exact hwI (mem_inter.mpr ⟨ha₁, hwB⟩)
            have ha₁_not : (Sum.inr ⟨j₁, a₁⟩ : V) ∉ A ∩ B := fun h ↦
              hne (sum_inr_congr j₁ (hB_rim j₁ c a₁ hwB (mem_inter.mp h).2))
            exact ⟨Sum.inr ⟨j₁, a₁⟩, mem_union_left _ ha₁, ha₁_not, hne,
              Or.inr ⟨j₁, c, a₁, rfl, rfl⟩⟩
        · subst hm_eq
          rcases mem_union.mp hwU with hwA | hwB
          · have hne : (Sum.inr ⟨j₁ + 1, c⟩ : V) ≠ Sum.inr ⟨j₁ + 1, b₂⟩ := fun h ↦ by
              rw [← h] at hb₂; exact hwI (mem_inter.mpr ⟨hwA, hb₂⟩)
            have hb₂_not : (Sum.inr ⟨j₁ + 1, b₂⟩ : V) ∉ A ∩ B := fun h ↦
              hne (sum_inr_congr (j₁ + 1) (hA_rim (j₁ + 1) c b₂ hwA (mem_inter.mp h).1))
            exact ⟨Sum.inr ⟨j₁ + 1, b₂⟩, mem_union_right _ hb₂, hb₂_not, hne,
              Or.inr ⟨j₁ + 1, c, b₂, rfl, rfl⟩⟩
          · have hne : (Sum.inr ⟨j₁ + 1, c⟩ : V) ≠ Sum.inr ⟨j₁ + 1, b₁⟩ := fun h ↦ by
              rw [← h] at hb₁; exact hwI (mem_inter.mpr ⟨hb₁, hwB⟩)
            have hb₁_not : (Sum.inr ⟨j₁ + 1, b₁⟩ : V) ∉ A ∩ B := fun h ↦
              hne (sum_inr_congr (j₁ + 1) (hB_rim (j₁ + 1) c b₁ hwB (mem_inter.mp h).2))
            exact ⟨Sum.inr ⟨j₁ + 1, b₁⟩, mem_union_left _ hb₁, hb₁_not, hne,
              Or.inr ⟨j₁ + 1, c, b₁, rfl, rfl⟩⟩
    have hex_diff : ∃ w ∈ A ∪ B, w ∉ A ∩ B := by
      by_contra! hall
      have hsub : A ∪ B ⊆ A ∩ B := fun w hw ↦ hall w hw
      have hAB_eq : A = B := subset_antisymm
        (subset_union_left.trans (hsub.trans inter_subset_right))
        (subset_union_right.trans (hsub.trans inter_subset_left))
      subst hAB_eq
      rw [inter_self, (wheelFiveHypergraphBlowup r x y).edge_card A hA] at hinter
      omega
    obtain ⟨w, hwU, hwI⟩ := hex_diff
    obtain ⟨w', hw'U, hw'I, hww', hpart⟩ := hsame_part_mem w hwU hwI
    have hwC := hsymm_sub w hwU hwI
    have hw'C := hsymm_sub w' hw'U hw'I
    rcases hpart with ⟨i, c, c', rfl, rfl⟩ | ⟨m, c, c', rfl, rfl⟩
    · exact hww' (sum_inl_congr i (hC_hub i c c' hwC hw'C))
    · exact hww' (sum_inr_congr m (hC_rim m c c' hwC hw'C))
  · let F_hub := (A ∩ B).filter fun w ↦ ∃ (i : Fin (r - 2)) (c : Fin (x i)), w = Sum.inl ⟨i, c⟩
    let F_rim := (A ∩ B).filter fun w ↦ ∃ (m : Fin 5) (c : Fin (y m)), w = Sum.inr ⟨m, c⟩
    have hrim_inter_le : #F_rim ≤ 1 := by
      rw [card_le_one]
      intro w₁ hw₁ w₂ hw₂
      rcases (mem_filter.mp hw₁).2 with ⟨m₁, c₁, rfl⟩
      rcases (mem_filter.mp hw₂).2 with ⟨m₂, c₂, rfl⟩
      have hm1A := hA_idx m₁ c₁ (mem_inter.mp (mem_filter.mp hw₁).1).1
      have hm1B := hB_idx m₁ c₁ (mem_inter.mp (mem_filter.mp hw₁).1).2
      have hm2A := hA_idx m₂ c₂ (mem_inter.mp (mem_filter.mp hw₂).1).1
      have hm2B := hB_idx m₂ c₂ (mem_inter.mp (mem_filter.mp hw₂).1).2
      have hm_uniq : ∀ j₁' j₂' m₁' m₂' : Fin 5, j₁' ≠ j₂' →
          (m₁' = j₁' ∨ m₁' = j₁' + 1) → (m₁' = j₂' ∨ m₁' = j₂' + 1) →
          (m₂' = j₁' ∨ m₂' = j₁' + 1) → (m₂' = j₂' ∨ m₂' = j₂' + 1) →
          m₁' = m₂' := by decide
      have hm12 : m₁ = m₂ := hm_uniq j₁ j₂ m₁ m₂ hj hm1A hm1B hm2A hm2B
      subst hm12
      rw [hA_rim m₁ c₁ c₂ (mem_inter.mp (mem_filter.mp hw₁).1).1
        (mem_inter.mp (mem_filter.mp hw₂).1).1]
    have hhub_inter_le : #F_hub ≤ r - 2 := by
      refine (card_le_card_of_injOn
        (fun w ↦ match w with | Sum.inl p => p.1.val | Sum.inr _ => 0)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_)).trans (by rw [card_range])
      · rcases (mem_filter.mp (mem_coe.mp hw)).2 with ⟨i, c, rfl⟩
        exact mem_coe.mpr (mem_range.mpr i.isLt)
      · rcases (mem_filter.mp (mem_coe.mp hw₁)).2 with ⟨i₁, c₁, rfl⟩
        rcases (mem_filter.mp (mem_coe.mp hw₂)).2 with ⟨i₂, c₂, rfl⟩
        have hi12 : i₁ = i₂ := Fin.ext hEq
        subst hi12
        rw [hA_hub i₁ c₁ c₂ (mem_inter.mp (mem_filter.mp (mem_coe.mp hw₁)).1).1
          (mem_inter.mp (mem_filter.mp (mem_coe.mp hw₂)).1).1]
    have hpart_split : A ∩ B = F_hub ∪ F_rim := by
      ext w
      rcases w with ⟨i, c⟩ | ⟨m, c⟩ <;> simp [F_hub, F_rim]
    have hinter_le : #(A ∩ B) ≤ #F_hub + #F_rim :=
      (congrArg card hpart_split).trans_le (card_union_le F_hub F_rim)
    have hrim_inter_eq1 : #F_rim = 1 := by omega
    obtain ⟨w_rim, hw_rim⟩ := card_eq_one.mp hrim_inter_eq1
    have hw_rim' := mem_filter.mp (hw_rim.symm ▸ mem_singleton_self w_rim)
    rcases hw_rim'.2 with ⟨m₀, c₀, rfl⟩
    have hm0A := hA_idx m₀ c₀ (mem_inter.mp hw_rim'.1).1
    have hm0B := hB_idx m₀ c₀ (mem_inter.mp hw_rim'.1).2
    have h_not_in_inter : ∀ (m : Fin 5) (c : Fin (y m)), m ≠ m₀ →
        (Sum.inr ⟨m, c⟩ : (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) ∉
          A ∩ B := fun m c hmm₀ hmem ↦ by
      have hmem_f : (Sum.inr ⟨m, c⟩ :
          (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) ∈ ({Sum.inr ⟨m₀, c₀⟩} :
            Finset _) := hw_rim ▸ mem_filter.mpr ⟨hmem, m, c, rfl⟩
      exact hmm₀ (Sigma.mk.inj_iff.mp (Sum.inr.inj (mem_singleton.mp hmem_f))).1
    have hC_two_rim : ∀ j₁' j₂' m₀' k' mA mB : Fin 5, j₁' ≠ j₂' →
        (m₀' = j₁' ∨ m₀' = j₁' + 1) → (m₀' = j₂' ∨ m₀' = j₂' + 1) →
        mA ≠ m₀' → mB ≠ m₀' →
        (mA = j₁' ∨ mA = j₁' + 1) → (mB = j₂' ∨ mB = j₂' + 1) →
        (mA = k' ∨ mA = k' + 1) ∧ (mB = k' ∨ mB = k' + 1) → False := by
      decide
    have hj_succ_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
    have hj_pred_ne : ∀ a : Fin 5, a + 1 ≠ a := by decide
    rcases hm0A with rfl | rfl <;> rcases hm0B with hB0 | hB0
    · exact hj hB0
    · exact hC_two_rim m₀ j₂ m₀ k (m₀ + 1) j₂ hj (Or.inl rfl) (Or.inr hB0)
        (hj_pred_ne m₀) (hB0 ▸ hj_succ_ne j₂)
        (Or.inr rfl) (Or.inl rfl)
        ⟨hC_idx (m₀ + 1) b₁ (hsymm_sub _ (mem_union_left _ hb₁)
          (h_not_in_inter (m₀ + 1) b₁ (hj_pred_ne m₀))),
         hC_idx j₂ a₂ (hsymm_sub _ (mem_union_right _ ha₂)
          (h_not_in_inter j₂ a₂ (hB0 ▸ hj_succ_ne j₂)))⟩
    · exact hC_two_rim j₁ j₂ (j₁ + 1) k j₁ (j₂ + 1) hj (Or.inr rfl) (Or.inl hB0)
        (hj_succ_ne j₁) (hB0 ▸ hj_pred_ne j₂)
        (Or.inl rfl) (Or.inr rfl)
        ⟨hC_idx j₁ a₁ (hsymm_sub _ (mem_union_left _ ha₁)
          (h_not_in_inter j₁ a₁ (hj_succ_ne j₁))),
         hC_idx (j₂ + 1) b₂ (hsymm_sub _ (mem_union_right _ hb₂)
          (h_not_in_inter (j₂ + 1) b₂ (hB0 ▸ hj_pred_ne j₂)))⟩
    · exact hj (add_right_cancel hB0)

/-- Every blowup `wheelFiveHypergraphBlowup r x y` (`2 ≤ r`) is `T_r`-free. -/
theorem not_embeds_genTriangle_wheelFiveHypergraphBlowup {r : ℕ} (hr : 2 ≤ r)
    (x : Fin (r - 2) → ℕ) (y : Fin 5 → ℕ) :
    ¬ (genTriangle r).Embeds (wheelFiveHypergraphBlowup r x y) := by
  have hfree := (isFree_iff.mp (isFree_sigmaFamily_wheelFiveHypergraphBlowup hr x y))
    ⟨2 * r - 1, genTriangle r⟩ (genTriangle_mem_sigmaFamily hr)
  rw [embeds_iff]
  rintro ⟨f, hf⟩
  exact hfree (embeds_iff.mpr ⟨f, hf⟩)

private lemma odd_five_cycle_not_two_colored {α : Type*} {a b : α} (f : Fin 5 → α)
    (htwo : ∀ j : Fin 5, f j = a ∨ f j = b) (hadj : ∀ j : Fin 5, f j ≠ f (j + 1)) : False := by
  have step : ∀ j : Fin 5, (f j = a → f (j + 1) = b) ∧ (f j = b → f (j + 1) = a) := fun j ↦
    ⟨fun hj ↦ (htwo (j + 1)).resolve_left (fun h ↦ hadj j (hj.trans h.symm)),
     fun hj ↦ (htwo (j + 1)).resolve_right (fun h ↦ hadj j (hj.trans h.symm))⟩
  rcases htwo 0 with h0 | h0
  · exact (hadj 4) (((step 3).2 ((step 2).1 ((step 1).2 ((step 0).1 h0)))).trans h0.symm)
  · exact (hadj 4) (((step 3).1 ((step 2).2 ((step 1).1 ((step 0).2 h0)))).trans h0.symm)

/-- When all part sizes `x i` and `y j` are positive (`2 ≤ r`), `wheelFiveHypergraphBlowup r x y`
is not `r`-partite. -/
theorem not_isRPartite_wheelFiveHypergraphBlowup {r : ℕ} (hr : 2 ≤ r)
    {x : Fin (r - 2) → ℕ} {y : Fin 5 → ℕ} (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    ¬ (wheelFiveHypergraphBlowup r x y).IsRPartite := by
  classical
  rw [isRPartite_iff_exists_coloring]
  rintro ⟨c, hc⟩
  let V := (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))
  let u : Fin (r - 2) → V := fun i ↦ Sum.inl ⟨i, ⟨0, hx i⟩⟩
  let v : Fin 5 → V := fun j ↦ Sum.inr ⟨j, ⟨0, hy j⟩⟩
  let E : Fin 5 → Finset V := fun j ↦
    (univ.image u) ∪ {v j, v (j + 1)}
  have hu_inj : Function.Injective u := fun i₁ i₂ h ↦
    (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
  have hv_inj : Function.Injective v := fun j₁ j₂ h ↦
    (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
  have hj_succ_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
  have hE_mem : ∀ j : Fin 5, E j ∈ (wheelFiveHypergraphBlowup r x y).edges := fun j ↦ by
    rw [mem_edges_wheelFiveHypergraphBlowup_iff]
    have hdisj : Disjoint (univ.image u) {v j, v (j + 1)} := by
      rw [Finset.disjoint_left]; simp [u, v]
    refine ⟨hr, ?_, fun i ↦ ⟨⟨0, hx i⟩, mem_union_left _ (mem_image_of_mem u (mem_univ i))⟩,
      j, ⟨⟨0, hy j⟩, mem_union_right _ (mem_insert_self _ _)⟩,
      ⟨⟨0, hy (j + 1)⟩, mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hu_inj, card_fin,
      card_pair (hv_inj.ne (hj_succ_ne j))]
    omega
  have hcv_not_u : ∀ (j : Fin 5) (i : Fin (r - 2)), c (v j) ≠ c (u i) := fun j i hEq ↦ by
    obtain ⟨w, _, hw_uniq⟩ := hc (E j) (hE_mem j) (c (u i))
    have h1 : v j = w := hw_uniq (v j) ⟨mem_union_right _ (mem_insert_self _ _), hEq⟩
    have h2 : u i = w := hw_uniq (u i) ⟨mem_union_left _ (mem_image_of_mem u (mem_univ i)), rfl⟩
    exact Sum.inr_ne_inl (h1.trans h2.symm)
  have hcv_adj_ne : ∀ j : Fin 5, c (v j) ≠ c (v (j + 1)) := fun j hEq ↦ by
    obtain ⟨w, _, hw_uniq⟩ := hc (E j) (hE_mem j) (c (v j))
    have h1 : v j = w := hw_uniq (v j) ⟨mem_union_right _ (mem_insert_self _ _), rfl⟩
    have h2 : v (j + 1) = w :=
      hw_uniq (v (j + 1)) ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hEq.symm⟩
    exact absurd (hv_inj (h1.trans h2.symm)) (hj_succ_ne j)
  let U : Finset (Fin r) := univ.image (fun i ↦ c (u i))
  have hU_card : #U = r - 2 := by
    refine Eq.trans (card_image_of_injOn fun i₁ _ i₂ _ hEq ↦ ?_) (card_fin (r - 2))
    obtain ⟨w, _, hw_uniq⟩ := hc (E 0) (hE_mem 0) (c (u i₁))
    have h1 : u i₁ = w := hw_uniq (u i₁) ⟨mem_union_left _ (mem_image_of_mem u (mem_univ i₁)), rfl⟩
    have h2 : u i₂ = w :=
      hw_uniq (u i₂) ⟨mem_union_left _ (mem_image_of_mem u (mem_univ i₂)), hEq.symm⟩
    exact hu_inj (h1.trans h2.symm)
  have huniv_r : #(univ : Finset (Fin r)) = r := card_fin r
  have hcomp_card : #(univ \ U) = 2 := by
    rw [card_sdiff_of_subset (subset_univ U), huniv_r, hU_card]
    omega
  obtain ⟨α, β, _, hcomp_eq⟩ := card_eq_two.mp hcomp_card
  have hcv_two : ∀ j : Fin 5, c (v j) = α ∨ c (v j) = β := fun j ↦ by
    have hmem : c (v j) ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, fun h ↦ by
      rcases mem_image.mp h with ⟨i, _, hi⟩
      exact hcv_not_u j i hi.symm⟩
    rw [hcomp_eq, mem_insert, mem_singleton] at hmem
    exact hmem
  exact odd_five_cycle_not_two_colored (fun j ↦ c (v j)) hcv_two hcv_adj_ne

/-- For `2 ≤ r` and `0 < m`, the balanced blowup `W_5^r[2m, ..., 2m, m, ..., m]` has nonempty
shadow. -/
theorem shadow_wheelFiveHypergraphBlowup_balanced_nonempty {r : ℕ} (hr : 2 ≤ r)
    {m : ℕ} (hm : 0 < m) :
    (wheelFiveHypergraphBlowup r (fun _ ↦ 2 * m) (fun _ ↦ m)).shadow.Nonempty := by
  let x : Fin (r - 2) → ℕ := fun _ ↦ 2 * m
  let y : Fin 5 → ℕ := fun _ ↦ m
  let H := wheelFiveHypergraphBlowup r x y
  let V := (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))
  let u₀ : Fin (r - 2) → V := fun i ↦ Sum.inl ⟨i, ⟨0, by dsimp [x]; omega⟩⟩
  let v₀ : Fin 5 → V := fun j ↦ Sum.inr ⟨j, ⟨0, hm⟩⟩
  let E₀ : Finset V := (univ.image u₀) ∪ {v₀ 0, v₀ 1}
  have hu₀_inj : Function.Injective u₀ := fun i₁ i₂ h ↦
    (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
  have hv₀_inj : Function.Injective v₀ := fun j₁ j₂ h ↦
    (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
  have hE₀ : E₀ ∈ H.edges := by
    rw [mem_edges_wheelFiveHypergraphBlowup_iff]
    have hdisj : Disjoint (univ.image u₀) {v₀ 0, v₀ 1} := by
      rw [Finset.disjoint_left]; simp [u₀, v₀]
    refine ⟨hr, ?_, fun i ↦ ⟨⟨0, by dsimp [x]; omega⟩,
        mem_union_left _ (mem_image_of_mem u₀ (mem_univ i))⟩,
      0, ⟨⟨0, hm⟩, mem_union_right _ (mem_insert_self _ _)⟩,
      ⟨⟨0, hm⟩, mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hu₀_inj, card_fin,
      card_pair (hv₀_inj.ne (by decide))]
    omega
  exact ⟨E₀.erase (v₀ 0), erase_mem_shadow hE₀ (mem_union_right _ (mem_insert_self _ _))⟩

/-- For `2 ≤ r`, every shadow `(r - 1)`-tuple of `W_5^r[2m, ..., 2m, m, ..., m]` has codegree
neighborhood size `2 * m`. -/
theorem card_coNeighborhood_wheelFiveHypergraphBlowup_balanced {r m : ℕ} (hr : 2 ≤ r)
    {e : Finset ((Σ i : Fin (r - 2), Fin ((fun _ : Fin (r - 2) ↦ 2 * m) i)) ⊕
      (Σ j : Fin 5, Fin ((fun _ : Fin 5 ↦ m) j)))}
    (he : e ∈ (wheelFiveHypergraphBlowup r (fun _ ↦ 2 * m) (fun _ ↦ m)).shadow) :
    #((wheelFiveHypergraphBlowup r (fun _ ↦ 2 * m) (fun _ ↦ m)).coNeighborhood e) = 2 * m := by
  let x : Fin (r - 2) → ℕ := fun _ ↦ 2 * m
  let y : Fin 5 → ℕ := fun _ ↦ m
  let H := wheelFiveHypergraphBlowup r x y
  let V := (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))
  rcases mem_shadow_iff_exists_erase.mp he with ⟨E, hE, w, hwE, rfl⟩
  rcases wheelFiveHypergraphBlowup_part_unique hE with
    ⟨hE_hub, hE_rim, j, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hE_idx⟩
  rcases mem_edges_wheelFiveHypergraphBlowup_iff.mp hE with ⟨_, hEcard, hEhub, _⟩
  have hEcard_er : #(E.erase w) = r - 1 := by rw [card_erase_of_mem hwE, hEcard]
  rcases w with ⟨i₀, c₀⟩ | ⟨m₀, c₀⟩
  · have hco_eq : H.coNeighborhood (E.erase (Sum.inl ⟨i₀, c₀⟩)) =
        univ.image (fun d : Fin (2 * m) ↦ Sum.inl ⟨i₀, d⟩) := by
      ext z
      rw [mem_coNeighborhood_iff, mem_edges_wheelFiveHypergraphBlowup_iff]
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, hcard_ins, hhub_ins, _⟩
        have hz_not : z ∉ E.erase (Sum.inl ⟨i₀, c₀⟩) := fun hz ↦ by
          have := insert_eq_of_mem hz
          rw [this, hEcard_er] at hcard_ins
          omega
        rcases z with ⟨i, d⟩ | ⟨k, d⟩
        · by_cases hii₀ : i = i₀
          · subst hii₀; exact ⟨d, rfl⟩
          · obtain ⟨a, ha⟩ := hEhub i
            have ha_er : Sum.inl ⟨i, a⟩ ∈ E.erase (Sum.inl ⟨i₀, c₀⟩) :=
              mem_erase.mpr ⟨fun h ↦ hii₀ (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1, ha⟩
            rcases wheelFiveHypergraphBlowup_part_unique (by
              rw [mem_edges_wheelFiveHypergraphBlowup_iff]
              exact ⟨hr, hcard_ins, hhub_ins, j,
                ⟨a₀, mem_insert_of_mem (mem_erase.mpr ⟨by simp, ha₀⟩)⟩,
                ⟨b₀, mem_insert_of_mem (mem_erase.mpr ⟨by simp, hb₀⟩)⟩⟩) with
              ⟨h_ins_hub, _⟩
            have hda := h_ins_hub i d a (mem_insert_self _ _) (mem_insert_of_mem ha_er)
            subst hda
            exact absurd ha_er hz_not
        · have ha₀_er : Sum.inr ⟨j, a₀⟩ ∈ E.erase (Sum.inl ⟨i₀, c₀⟩) :=
            mem_erase.mpr ⟨by simp, ha₀⟩
          have hb₀_er : Sum.inr ⟨j + 1, b₀⟩ ∈ E.erase (Sum.inl ⟨i₀, c₀⟩) :=
            mem_erase.mpr ⟨by simp, hb₀⟩
          rcases wheelFiveHypergraphBlowup_part_unique (by
            rw [mem_edges_wheelFiveHypergraphBlowup_iff]
            exact ⟨hr, hcard_ins, hhub_ins, j,
              ⟨a₀, mem_insert_of_mem ha₀_er⟩,
              ⟨b₀, mem_insert_of_mem hb₀_er⟩⟩) with
            ⟨_, h_ins_rim, j', ⟨a', ha'⟩, ⟨b', hb'⟩, h_ins_idx⟩
          have hj_eq : j' = j := by
            have h1 := h_ins_idx j a₀ (mem_insert_of_mem ha₀_er)
            have h2 := h_ins_idx (j + 1) b₀ (mem_insert_of_mem hb₀_er)
            have hdec : ∀ a b : Fin 5, (a = b ∨ a = b + 1) →
                (a + 1 = b ∨ a + 1 = b + 1) → b = a := by decide
            exact hdec j j' h1 h2
          subst hj_eq
          rcases h_ins_idx k d (mem_insert_self _ _) with rfl | rfl
          · have hda := h_ins_rim k d a₀ (mem_insert_self _ _) (mem_insert_of_mem ha₀_er)
            subst hda; exact absurd ha₀_er hz_not
          · have hdb := h_ins_rim (j' + 1) d b₀ (mem_insert_self _ _) (mem_insert_of_mem hb₀_er)
            subst hdb; exact absurd hb₀_er hz_not
      · rintro ⟨d, rfl⟩
        have hz_not : (Sum.inl ⟨i₀, d⟩ : V) ∉ E.erase (Sum.inl ⟨i₀, c₀⟩) := fun h ↦ by
          have hmem := mem_erase.mp h
          have heq_dc : d = c₀ := hE_hub i₀ d c₀ hmem.2 hwE
          exact hmem.1 (congrArg (fun q ↦ (Sum.inl ⟨i₀, q⟩ : V)) heq_dc)
        refine ⟨hr, by rw [card_insert_of_notMem hz_not, hEcard_er]; omega, fun i ↦ ?_,
          j, ⟨a₀, mem_insert_of_mem (mem_erase.mpr ⟨by simp, ha₀⟩)⟩,
          ⟨b₀, mem_insert_of_mem (mem_erase.mpr ⟨by simp, hb₀⟩)⟩⟩
        by_cases hii₀ : i = i₀
        · subst hii₀; exact ⟨d, mem_insert_self _ _⟩
        · obtain ⟨a, ha⟩ := hEhub i
          exact ⟨a, mem_insert_of_mem (mem_erase.mpr
            ⟨fun h ↦ hii₀ (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1, ha⟩)⟩
    rw [hco_eq, card_image_of_injective _ (fun d₁ d₂ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2), card_fin]
  · have hm₀_cases : m₀ = j ∨ m₀ = j + 1 := hE_idx m₀ c₀ hwE
    have hj_succ_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
    have hj_pred_ne : ∀ a : Fin 5, a + 1 ≠ a := by decide
    have hrem_rim : ∃ (k : Fin 5) (c_rem : Fin (y k)),
        Sum.inr ⟨k, c_rem⟩ ∈ E.erase (Sum.inr ⟨m₀, c₀⟩) ∧
        (∀ (m' : Fin 5) (d : Fin (y m')),
          Sum.inr ⟨m', d⟩ ∈ E.erase (Sum.inr ⟨m₀, c₀⟩) → m' = k ∧ d = c_rem) := by
      rcases hm₀_cases with hm0_j | hm0_j1
      · subst m₀
        have hc₀_eq : c₀ = a₀ := hE_rim j c₀ a₀ hwE ha₀
        refine ⟨j + 1, b₀, mem_erase.mpr ⟨fun h ↦
          absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1 (hj_pred_ne j), hb₀⟩,
          fun m' d hm' ↦ ?_⟩
        have hm'E := mem_erase.mp hm'
        rcases hE_idx m' d hm'E.2 with hm'_j | hm'_j1
        · subst m'
          have heq_da : d = a₀ := hE_rim j d a₀ hm'E.2 ha₀
          exact absurd (sum_inr_congr j (heq_da.trans hc₀_eq.symm)) hm'E.1
        · subst hm'_j1
          exact ⟨rfl, hE_rim (j + 1) d b₀ hm'E.2 hb₀⟩
      · subst m₀
        have hc₀_eq : c₀ = b₀ := hE_rim (j + 1) c₀ b₀ hwE hb₀
        refine ⟨j, a₀, mem_erase.mpr ⟨fun h ↦
          absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1 (hj_succ_ne j), ha₀⟩,
          fun m' d hm' ↦ ?_⟩
        have hm'E := mem_erase.mp hm'
        rcases hE_idx m' d hm'E.2 with hm'_j | hm'_j1
        · subst m'
          exact ⟨rfl, hE_rim j d a₀ hm'E.2 ha₀⟩
        · subst hm'_j1
          have heq_db : d = b₀ := hE_rim (j + 1) d b₀ hm'E.2 hb₀
          exact absurd (sum_inr_congr (j + 1) (heq_db.trans hc₀_eq.symm)) hm'E.1
    obtain ⟨k, c_rem, hk_mem, hk_uniq⟩ := hrem_rim
    have hco_eq : H.coNeighborhood (E.erase (Sum.inr ⟨m₀, c₀⟩)) =
        (univ.image (fun d : Fin m ↦ (Sum.inr ⟨k + 1, d⟩ : V))) ∪
        (univ.image (fun d : Fin m ↦ (Sum.inr ⟨k + 4, d⟩ : V))) := by
      ext z
      rw [mem_coNeighborhood_iff, mem_edges_wheelFiveHypergraphBlowup_iff, mem_union]
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, hcard_ins, hhub_ins, j', ⟨a', ha'⟩, ⟨b', hb'⟩⟩
        have hz_not : z ∉ E.erase (Sum.inr ⟨m₀, c₀⟩) := fun hz ↦ by
          rw [insert_eq_of_mem hz, hEcard_er] at hcard_ins
          omega
        rcases z with ⟨i, d⟩ | ⟨m', d⟩
        · obtain ⟨a, ha⟩ := hEhub i
          have ha_er : Sum.inl ⟨i, a⟩ ∈ E.erase (Sum.inr ⟨m₀, c₀⟩) :=
            mem_erase.mpr ⟨by simp, ha⟩
          rcases wheelFiveHypergraphBlowup_part_unique (by
            rw [mem_edges_wheelFiveHypergraphBlowup_iff]
            exact ⟨hr, hcard_ins, hhub_ins, j', ⟨a', ha'⟩, ⟨b', hb'⟩⟩) with ⟨h_ins_hub, _⟩
          have hda := h_ins_hub i d a (mem_insert_self _ _) (mem_insert_of_mem ha_er)
          subst hda
          exact absurd ha_er hz_not
        · rcases mem_insert.mp ha' with ha'_z | ha'_er <;>
            rcases mem_insert.mp hb' with hb'_z | hb'_er
          · have := (Sigma.mk.inj_iff.mp (Sum.inr.inj (ha'_z.trans hb'_z.symm))).1
            exact absurd this (hj_succ_ne j')
          · obtain ⟨hk_eq, rfl⟩ := hk_uniq (j' + 1) b' hb'_er
            have hm'_eq : m' = j' := (Sigma.mk.inj_iff.mp (Sum.inr.inj ha'_z)).1.symm
            subst m'
            have hd_eq : d = a' := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj ha'_z)).2.symm
            subst d
            have hj4 : ∀ idx : Fin 5, idx = (idx + 1) + 4 := by decide
            exact Or.inr ⟨a', congrArg (fun idx ↦ (Sum.inr ⟨idx, a'⟩ : V))
              ((hj4 j').trans (congrArg (· + 4) hk_eq)).symm⟩
          · obtain ⟨hk_eq, rfl⟩ := hk_uniq j' a' ha'_er
            have hm'_eq : m' = j' + 1 := (Sigma.mk.inj_iff.mp (Sum.inr.inj hb'_z)).1.symm
            subst m'
            have hd_eq : d = b' := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hb'_z)).2.symm
            subst d
            exact Or.inl ⟨b', congrArg (fun idx ↦ (Sum.inr ⟨idx, b'⟩ : V))
              (congrArg (· + 1) hk_eq).symm⟩
          · have h1 := (hk_uniq j' a' ha'_er).1
            have h2 := (hk_uniq (j' + 1) b' hb'_er).1
            exact absurd (h1.trans h2.symm) (hj_succ_ne j')
      · have h_ins_ok : ∀ (m' j' : Fin 5) (d : Fin m), m' ≠ k →
            ((m' = j' ∧ k = j' + 1) ∨ (k = j' ∧ m' = j' + 1)) →
            insert (Sum.inr ⟨m', d⟩) (E.erase (Sum.inr ⟨m₀, c₀⟩)) ∈ H.edges :=
          fun m' j' d hm'k hpair ↦ by
          have hz_not : (Sum.inr ⟨m', d⟩ : V) ∉ E.erase (Sum.inr ⟨m₀, c₀⟩) := fun h ↦
            hm'k (hk_uniq m' d h).1
          rw [mem_edges_wheelFiveHypergraphBlowup_iff]
          refine ⟨hr, by rw [card_insert_of_notMem hz_not, hEcard_er]; omega, fun i ↦ ?_, j', ?_⟩
          · obtain ⟨a, ha⟩ := hEhub i
            exact ⟨a, mem_insert_of_mem (mem_erase.mpr ⟨by simp, ha⟩)⟩
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨d, mem_insert_self _ _⟩, ⟨c_rem, mem_insert_of_mem hk_mem⟩⟩
            · exact ⟨⟨c_rem, mem_insert_of_mem hk_mem⟩, ⟨d, mem_insert_self _ _⟩⟩
        have hk4_ne : ∀ a : Fin 5, a + 4 ≠ a := by decide
        have hk4_add : ∀ a : Fin 5, a = a + 4 + 1 := by decide
        rintro (⟨d, rfl⟩ | ⟨d, rfl⟩)
        · exact mem_edges_wheelFiveHypergraphBlowup_iff.mp
            (h_ins_ok (k + 1) k d (hj_pred_ne k) (Or.inr ⟨rfl, rfl⟩))
        · exact mem_edges_wheelFiveHypergraphBlowup_iff.mp
            (h_ins_ok (k + 4) (k + 4) d (hk4_ne k) (Or.inl ⟨rfl, hk4_add k⟩))
    have hdisj : Disjoint
        (univ.image (fun d : Fin m ↦ (Sum.inr ⟨k + 1, d⟩ : V)))
        (univ.image (fun d : Fin m ↦ (Sum.inr ⟨k + 4, d⟩ : V))) := by
      rw [Finset.disjoint_left]
      simp only [mem_image, mem_univ, true_and]
      have hk14 : ∀ a : Fin 5, a + 1 ≠ a + 4 := by decide
      rintro _ ⟨d₁, rfl⟩ ⟨d₂, hEq⟩
      exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hEq)).1 (hk14 k).symm
    rw [hco_eq, card_union_of_disjoint hdisj,
      card_image_of_injective _ (fun d₁ d₂ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2),
      card_image_of_injective _ (fun d₁ d₂ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2),
      card_fin]
    omega

/-- For `2 ≤ r`, the `r`-uniform `5`-wheel `wheelFiveHypergraph r` is not `r`-partite. -/
theorem not_isRPartite_wheelFiveHypergraph {r : ℕ} (hr : 2 ≤ r) :
    ¬ (wheelFiveHypergraph r).IsRPartite := by
  rw [isRPartite_iff_exists_coloring]
  rintro ⟨c, hc⟩
  let E : Fin 5 → Finset (Fin (r - 2) ⊕ Fin 5) := fun j ↦
    (univ.image Sum.inl) ∪ {Sum.inr j, Sum.inr (j + 1)}
  have hE : ∀ j : Fin 5, E j ∈ (wheelFiveHypergraph r).edges := fun j ↦ by
    rw [wheelFiveHypergraph_edges_eq hr]
    exact mem_image_of_mem _ (mem_univ j)
  have hcv_not_u : ∀ (j : Fin 5) (i : Fin (r - 2)), c (Sum.inr j) ≠ c (Sum.inl i) :=
    fun j i hEq ↦ by
      obtain ⟨w, _, hw_uniq⟩ := hc (E j) (hE j) (c (Sum.inl i))
      have h1 : Sum.inr j = w :=
        hw_uniq (Sum.inr j) ⟨mem_union_right _ (mem_insert_self _ _), hEq⟩
      have h2 : Sum.inl i = w :=
        hw_uniq (Sum.inl i) ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i)), rfl⟩
      exact Sum.inr_ne_inl (h1.trans h2.symm)
  have hj_succ_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
  have hcv_adj_ne : ∀ j : Fin 5, c (Sum.inr j) ≠ c (Sum.inr (j + 1)) := fun j hEq ↦ by
    obtain ⟨w, _, hw_uniq⟩ := hc (E j) (hE j) (c (Sum.inr j))
    have h1 : Sum.inr j = w :=
      hw_uniq (Sum.inr j) ⟨mem_union_right _ (mem_insert_self _ _), rfl⟩
    have h2 : Sum.inr (j + 1) = w :=
      hw_uniq (Sum.inr (j + 1))
        ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hEq.symm⟩
    exact absurd (Sum.inr.inj (h1.trans h2.symm)) (hj_succ_ne j)
  let U : Finset (Fin r) := univ.image (fun i ↦ c (Sum.inl i))
  have hU_card : #U = r - 2 := by
    refine Eq.trans (card_image_of_injOn fun i₁ _ i₂ _ hEq ↦ ?_) (card_fin (r - 2))
    obtain ⟨w, _, hw_uniq⟩ := hc (E 0) (hE 0) (c (Sum.inl i₁))
    have h1 : Sum.inl i₁ = w :=
      hw_uniq (Sum.inl i₁) ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i₁)), rfl⟩
    have h2 : Sum.inl i₂ = w :=
      hw_uniq (Sum.inl i₂)
        ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ i₂)), hEq.symm⟩
    exact Sum.inl.inj (h1.trans h2.symm)
  have huniv_r : #(univ : Finset (Fin r)) = r := card_fin r
  have hcomp_card : #(univ \ U) = 2 := by
    rw [card_sdiff_of_subset (subset_univ U), huniv_r, hU_card]
    omega
  obtain ⟨α, β, _, hcomp_eq⟩ := card_eq_two.mp hcomp_card
  have hcv_two : ∀ j : Fin 5, c (Sum.inr j) = α ∨ c (Sum.inr j) = β := fun j ↦ by
    have hmem : c (Sum.inr j) ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, fun h ↦ by
      rcases mem_image.mp h with ⟨i, _, hi⟩
      exact hcv_not_u j i hi.symm⟩
    rw [hcomp_eq, mem_insert, mem_singleton] at hmem
    exact hmem
  exact odd_five_cycle_not_two_colored (fun j ↦ c (Sum.inr j)) hcv_two hcv_adj_ne

/-- For `2 ≤ r`, the `r`-uniform `5`-wheel `wheelFiveHypergraph r` is `T_r`-free. -/
theorem not_embeds_genTriangle_wheelFiveHypergraph {r : ℕ} (hr : 2 ≤ r) :
    ¬ (genTriangle r).Embeds (wheelFiveHypergraph r) := by
  rw [embeds_iff]
  rintro ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
  let x : Fin (r - 2) → ℕ := fun _ ↦ 1
  let y : Fin 5 → ℕ := fun _ ↦ 1
  let g : Fin (r - 2) ⊕ Fin 5 → (Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))
    | Sum.inl i => Sum.inl ⟨i, ⟨0, by dsimp [x]; omega⟩⟩
    | Sum.inr j => Sum.inr ⟨j, ⟨0, by dsimp [y]; omega⟩⟩
  have hg_inj : Function.Injective g := fun a b h ↦ by
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
    · exact congrArg Sum.inl (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
  have hg_hom : (wheelFiveHypergraph r).IsHom (wheelFiveHypergraphBlowup r x y) g := by
    rw [isHom_iff]
    intro e he
    rw [wheelFiveHypergraph_edges_eq hr] at he
    rcases mem_image.mp he with ⟨j, _, rfl⟩
    rw [mem_edges_wheelFiveHypergraphBlowup_iff]
    have hdisj : Disjoint (univ.image Sum.inl : Finset (Fin (r - 2) ⊕ Fin 5))
        {Sum.inr j, Sum.inr (j + 1)} := by
      rw [Finset.disjoint_left]; simp
    have hj_ne : ∀ a : Fin 5, a ≠ a + 1 := by decide
    have hcard_e : #((univ.image Sum.inl : Finset (Fin (r - 2) ⊕ Fin 5)) ∪
        {Sum.inr j, Sum.inr (j + 1)}) = r := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective, card_fin,
        card_pair (fun h ↦ hj_ne j (Sum.inr.inj h))]
      omega
    refine ⟨hr, (card_image_of_injective _ hg_inj).trans hcard_e, fun i ↦
      ⟨⟨0, by dsimp [x]; omega⟩,
        mem_image_of_mem g (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))⟩,
      j, ⟨⟨0, by dsimp [y]; omega⟩, mem_image_of_mem g (mem_union_right _ (mem_insert_self _ _))⟩,
      ⟨⟨0, by dsimp [y]; omega⟩,
        mem_image_of_mem g (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))⟩⟩
  exact not_embeds_genTriangle_wheelFiveHypergraphBlowup hr x y
    (embeds_iff.mpr ⟨g ∘ f, isEmbed_iff.mpr ⟨hg_inj.comp hf_inj, hg_hom.comp hf_hom⟩⟩)

end WheelFiveBlowup

end TauCeti.UniformHypergraph
