module

public import PaperLib.Combinatorics.OrderPolytope.MarkedFacets

import Mathlib.Tactic.Linarith

/-!
# Facet Enumeration for Marked Chain-Order Polytopes

Facet enumeration formulas for marked order polytopes $\mathcal{O}_{P, A}(\lambda)$, marked
chain-order polytopes $\mathcal{CO}_{U_1, U_2}(\lambda)$, and marked chain polytopes
$\mathcal{C}_{P, A}(\lambda)$ associated with finite regular marked posets $(P, A, \lambda)$,
expressed in terms of cover relations and marked star weights, together with concrete witnesses on
the interior-marked five-element chain and the bounded extension of `Order.PosetX`.

## Main declarations

- `Order.faceCount_markedOrderPolytope`: for a finite regular marked poset with nonempty unmarked
  set, the number of facets of `Order.markedOrderPolytope P A lam` equals the number of cover
  relations `p ⋖ r` in `P`.
- `Order.faceCount_markedChainOrderPolytope_insert`: transferring a maximal element `q` of `U₂`
  into `U₁` changes the facet count of `Order.markedChainOrderPolytope` by
  `markedStarWeight P A q`.
- `Order.faceCount_markedChainOrderPolytope`, `Order.faceCount_markedChainPolytope`: exact facet
  count of `Order.markedChainOrderPolytope P A lam U₁ U₂` and `Order.markedChainPolytope P A lam`
  as the facet count of `Order.markedOrderPolytope P A lam` plus the sum of marked star weights on
  `U₂` (respectively on all of `markedStarElements P A`).
- `Order.faceCount_markedChainOrderPolytope_fin_five`,
  `Order.faceCount_markedOrderPolytope_withBotTop_posetX`,
  `Order.faceCount_markedChainPolytope_withBotTop_posetX`: concrete facet counts on `(Fin 5,
  {0, 2, 4}, a ↦ a)` (`4` facets for every admissible decomposition) and `(WithBotTop PosetX,
  {⊥, ⊤}, (0, 1))` (`8` facets for the marked order polytope and `9` facets for the marked chain
  polytope).

## References

* Ghislain Fourier, *On facet gaps of order and chain polytopes*, arXiv:2608.19989 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Facet enumeration and star-weight decomposition -/

section FacetEnumeration

private lemma faceCount_markedChainOrderPolytope_eq_card {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) [Fintype {p : P // p ∉ A}]
    [Nonempty {p : P // p ∉ A}] :
    Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) = Nat.card (MarkedFacetIdx P A U₁ U₂) := by
  have hdim : 1 ≤ Convex.affineDim (markedChainOrderPolytope P A lam U₁ U₂) := by
    rw [affineDim_markedChainOrderPolytope hreg.1 hreg.2.1 hadm]; exact Fintype.card_pos
  have heq : {F : Set ({p : P // p ∉ A} → ℝ) //
      Convex.IsKFace (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) F} ≃
      {F : Set ({p : P // p ∉ A} → ℝ) //
        Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂) F} :=
    Equiv.subtypeEquivRight fun F ↦ by
      rw [← affineDim_markedChainOrderPolytope hreg.1 hreg.2.1 hadm,
        Convex.isFacet_iff_isKFace_sub_one hdim]
  rw [Convex.faceCount_def, Nat.card_congr heq,
    ← Nat.card_congr (markedChainOrderPolytopeFacetEquiv hreg hadm)]

/-- For a finite regular marked poset with nonempty unmarked set, the number of facets of
`Order.markedOrderPolytope P A lam` equals the number of cover relations `p ⋖ r` in `P`. -/
theorem faceCount_markedOrderPolytope {P : Type*} [PartialOrder P] [Finite P]
    {A : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    [Fintype {p : P // p ∉ A}] [Nonempty {p : P // p ∉ A}] :
    Convex.faceCount (markedOrderPolytope P A lam) (Fintype.card {p : P // p ∉ A} - 1) =
      Nat.card {pr : P × P // pr.1 ⋖ pr.2} := by
  rw [← markedChainOrderPolytope_compl_empty,
    faceCount_markedChainOrderPolytope_eq_card hreg (isAdmissibleDecomposition_compl_empty P A)]
  refine Nat.card_congr
    { toFun := fun
        | .zero _ hq => hq.elim
        | .cov p r _ _ h => ⟨(p, r), h⟩
        | .chain _ hq _ _ _ _ _ _ => hq.elim
      invFun := fun ⟨(p, r), h⟩ ↦ .cov p r
        (Set.compl_union_self A ▸ Set.mem_univ p) (Set.compl_union_self A ▸ Set.mem_univ r) h
      left_inv := fun k ↦ by
        cases k with
        | zero _ hq => exact hq.elim
        | cov => rfl
        | chain _ hq => exact hq.elim
      right_inv := fun ⟨(_, _), _⟩ ↦ rfl }

private abbrev CommonFacetIdx (P : Type*) [PartialOrder P] (A U₁ U₂ : Set P)
    (q : {p : P // p ∉ A}) :=
  {u : {p : P // p ∉ A} // u.val ∈ U₂ \ {q.val}} ⊕
    {pr : P × P // pr.1 ∈ U₁ ∪ A ∧ pr.2 ∈ U₁ ∪ A ∧ pr.1 ⋖ pr.2} ⊕
    (Σ u : {u : {p : P // p ∉ A} // u.val ∈ U₂ \ {q.val}},
      {r : P // r ∈ U₁ ∪ A ∧ u.val.val ⋖ r} ×
      {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A u.val ac.1 ac.2})

/-- **Single-Step Facet Count Formula**: transferring a maximal element `q` of `U₂` to `U₁`
decreases the facet count of `Order.markedChainOrderPolytope` by `markedStarWeight P A q`. -/
theorem faceCount_markedChainOrderPolytope_insert {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → q ≤ u → u = q)
    [Fintype {p : P // p ∉ A}] :
    Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) =
      Convex.faceCount (markedChainOrderPolytope P A lam (insert q.val U₁) (U₂ \ {q.val}))
        (Fintype.card {p : P // p ∉ A} - 1) + markedStarWeight P A q := by
  classical
  have : Nonempty {p : P // p ∉ A} := ⟨q⟩
  have hadm' := isAdmissibleDecomposition_insert_sdiff hadm hqmax
  have hr_union : ∀ {r : P}, q.val ⋖ r → r ∈ U₁ ∪ A := fun {r} hqr ↦ by
    by_cases hrA : r ∈ A
    · exact Or.inr hrA
    · refine Or.inl ((hadm.mem_u₁_or_mem_u₂_of_notMem hrA).resolve_right fun hr₂ ↦ ?_)
      exact hqr.ne (congrArg Subtype.val (hqmax ⟨r, hrA⟩ hr₂ hqr.lt.le)).symm
  have hp_marked : ∀ {p : P}, p ∈ insert q.val U₁ ∪ A → p ⋖ q.val → p ∈ A := fun {p} hp hpq ↦ by
    by_contra hpA
    exact hadm.notMem_u₁_of_mem_u₂ (hadm.2.2 hpA hq hpq.lt.le)
      ((hp.resolve_right hpA).resolve_left hpq.ne)
  have hs_sdiff : ∀ {s : {p : P // p ∉ A}}, s.val ⋖ q.val → s.val ∈ U₂ \ {q.val} := fun {s} hsq ↦
    ⟨hadm.2.2 s.property hq hsq.lt.le, hsq.ne⟩
  let e1 : MarkedFacetIdx P A U₁ U₂ ≃
      CommonFacetIdx P A U₁ U₂ q ⊕
        (Unit ⊕ ({r : P // q.val ⋖ r} ×
          {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2})) :=
    { toFun := fun
        | .zero u hu => if huq : u = q then Sum.inr (Sum.inl ())
            else Sum.inl (Sum.inl ⟨u, hu, fun h ↦ huq (Subtype.ext h)⟩)
        | .cov p r hp hr hcov => Sum.inl (Sum.inr (Sum.inl ⟨(p, r), hp, hr, hcov⟩))
        | .chain u hu r hr hqr a C hC =>
            if huq : u = q then Sum.inr (Sum.inr ⟨⟨r, huq ▸ hqr⟩, ⟨(a, C), huq ▸ hC⟩⟩)
            else Sum.inl (Sum.inr (Sum.inr
              ⟨⟨u, hu, fun h ↦ huq (Subtype.ext h)⟩, ⟨r, hr, hqr⟩, ⟨(a, C), hC⟩⟩))
      invFun := fun
        | Sum.inl (Sum.inl ⟨u, hu⟩) => .zero u hu.1
        | Sum.inl (Sum.inr (Sum.inl ⟨pr, hp, hr, hcov⟩)) => .cov pr.1 pr.2 hp hr hcov
        | Sum.inl (Sum.inr (Sum.inr ⟨⟨u, hu⟩, ⟨r, hr, hqr⟩, ⟨⟨a, C⟩, hC⟩⟩)) =>
            .chain u hu.1 r hr hqr a C hC
        | Sum.inr (Sum.inl ()) => .zero q hq
        | Sum.inr (Sum.inr ⟨⟨r, hqr⟩, ⟨⟨a, C⟩, hC⟩⟩) => .chain q hq r (hr_union hqr) hqr a C hC
      left_inv := fun k ↦ by
        cases k with
        | zero u hu => by_cases huq : u = q <;> simp [huq]
        | cov => rfl
        | chain u hu r hr hqr a C hC => by_cases huq : u = q <;> simp [huq]
      right_inv := fun
        | Sum.inl (Sum.inl ⟨_, hu⟩) => by
          dsimp only; split_ifs with h
          · exact absurd (congrArg Subtype.val h) hu.2
          · rfl
        | Sum.inl (Sum.inr (Sum.inl _)) => rfl
        | Sum.inl (Sum.inr (Sum.inr ⟨⟨_, hu⟩, _, _⟩)) => by
          dsimp only; split_ifs with h
          · exact absurd (congrArg Subtype.val h) hu.2
          · rfl
        | Sum.inr (Sum.inl ()) => by simp
        | Sum.inr (Sum.inr _) => by simp }
  let e2 : MarkedFacetIdx P A (insert q.val U₁) (U₂ \ {q.val}) ≃
      CommonFacetIdx P A U₁ U₂ q ⊕
        ({r : P // q.val ⋖ r} ⊕ {a : A // (a : P) ⋖ q.val} ⊕
          (Σ s : {s : {p : P // p ∉ A} // s.val ⋖ q.val},
            {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A s.val ac.1 ac.2})) :=
    { toFun := fun
        | .zero u hu => Sum.inl (Sum.inl ⟨u, hu⟩)
        | .cov p r hp hr hcov =>
            if hpq : p = q.val then Sum.inr (Sum.inl ⟨r, hpq ▸ hcov⟩)
            else if hrq : r = q.val then
              Sum.inr (Sum.inr (Sum.inl ⟨⟨p, hp_marked hp (hrq ▸ hcov)⟩, hrq ▸ hcov⟩))
            else Sum.inl (Sum.inr (Sum.inl ⟨(p, r),
              hp.imp_left (fun h ↦ h.resolve_left hpq),
              hr.imp_left (fun h ↦ h.resolve_left hrq), hcov⟩))
        | .chain u hu r hr hqr a C hC =>
            if hrq : r = q.val then Sum.inr (Sum.inr (Sum.inr ⟨⟨u, hrq ▸ hqr⟩, ⟨(a, C), hC⟩⟩))
            else Sum.inl (Sum.inr (Sum.inr
              ⟨⟨u, hu⟩, ⟨r, hr.imp_left (fun h ↦ h.resolve_left hrq), hqr⟩, ⟨(a, C), hC⟩⟩))
      invFun := fun
        | Sum.inl (Sum.inl ⟨u, hu⟩) => .zero u hu
        | Sum.inl (Sum.inr (Sum.inl ⟨pr, hp, hr, hcov⟩)) =>
            .cov pr.1 pr.2 (hp.imp_left Or.inr) (hr.imp_left Or.inr) hcov
        | Sum.inl (Sum.inr (Sum.inr ⟨⟨u, hu⟩, ⟨r, hr, hqr⟩, ⟨⟨a, C⟩, hC⟩⟩)) =>
            .chain u hu r (hr.imp_left Or.inr) hqr a C hC
        | Sum.inr (Sum.inl ⟨r, hqr⟩) =>
            .cov q.val r (Or.inl (Or.inl rfl)) ((hr_union hqr).imp_left Or.inr) hqr
        | Sum.inr (Sum.inr (Sum.inl ⟨a, haq⟩)) =>
            .cov a.val q.val (Or.inr a.property) (Or.inl (Or.inl rfl)) haq
        | Sum.inr (Sum.inr (Sum.inr ⟨⟨s, hsq⟩, ⟨⟨a, C⟩, hC⟩⟩)) =>
            .chain s (hs_sdiff hsq) q.val (Or.inl (Or.inl rfl)) hsq a C hC
      left_inv := fun k ↦ by
        cases k with
        | zero => rfl
        | cov p r hp hr hcov =>
          by_cases hpq : p = q.val
          · simp [hpq]
          · by_cases hrq : r = q.val <;> simp [hpq, hrq]
        | chain u hu r hr hqr a C hC => by_cases hrq : r = q.val <;> simp [hrq]
      right_inv := fun
        | Sum.inl (Sum.inl _) => rfl
        | Sum.inl (Sum.inr (Sum.inl ⟨pr, hp, hr, _⟩)) => by
          have hpq : pr.1 ≠ q.val := fun h ↦ hp.elim (hadm.notMem_u₁_of_mem_u₂ (h ▸ hq))
            (hadm.u₂_subset_compl (h ▸ hq))
          have hrq : pr.2 ≠ q.val := fun h ↦ hr.elim (hadm.notMem_u₁_of_mem_u₂ (h ▸ hq))
            (hadm.u₂_subset_compl (h ▸ hq))
          simp [hpq, hrq]
        | Sum.inl (Sum.inr (Sum.inr ⟨_, ⟨r, hr, _⟩, _⟩)) => by
          have hrq : r ≠ q.val := fun h ↦ hr.elim (hadm.notMem_u₁_of_mem_u₂ (h ▸ hq))
            (hadm.u₂_subset_compl (h ▸ hq))
          simp [hrq]
        | Sum.inr (Sum.inl _) => by simp
        | Sum.inr (Sum.inr (Sum.inl ⟨a, haq⟩)) => by simp [haq.ne]
        | Sum.inr (Sum.inr (Sum.inr _)) => by simp }
  have : Finite (CommonFacetIdx P A U₁ U₂ q) := inferInstance
  have : Finite {r : P // q.val ⋖ r} := inferInstance
  have : Finite {a : A // (a : P) ⋖ q.val} := inferInstance
  have : Finite {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2} :=
    inferInstance
  have : Fintype {s : {p : P // p ∉ A} // s.val ⋖ q.val} := Fintype.ofFinite _
  have : ∀ s : {s : {p : P // p ∉ A} // s.val ⋖ q.val},
      Finite {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A s.val ac.1 ac.2} :=
    fun _ ↦ inferInstance
  rw [faceCount_markedChainOrderPolytope_eq_card hreg hadm,
    faceCount_markedChainOrderPolytope_eq_card hreg hadm',
    Nat.card_congr e1, Nat.card_congr e2,
    Nat.card_sum (α := CommonFacetIdx P A U₁ U₂ q),
    Nat.card_sum (α := CommonFacetIdx P A U₁ U₂ q),
    Nat.card_sum (α := Unit), Nat.card_sum (α := {r : P // q.val ⋖ r}),
    Nat.card_sum (α := {a : A // (a : P) ⋖ q.val}),
    Nat.card_prod (α := {r : P // q.val ⋖ r})
      (β := {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2})]
  simp only [Nat.card_unique, markedStarWeight_def, ← markedUpperCoverCount_def,
    ← markedSatChainCount_def, Nat.card_sigma, ← finsum_eq_sum_of_fintype]
  have hrec := markedSatChainCount_eq_sum_covBy P A q
  have hc1 := one_le_markedSatChainCount P hreg.1 q
  have hd1 := one_le_markedUpperCoverCount P hreg.1 q
  zify [Nat.cast_sub hc1, Nat.cast_sub hd1] at hrec ⊢
  nlinarith

/-- **Facet Enumeration Formula for Marked Chain-Order Polytopes**: for a finite regular marked
poset `(P, A, lam)` and admissible decomposition `(U₁, U₂)`, the number of facets of
`Order.markedChainOrderPolytope P A lam U₁ U₂` equals the facet count of
`Order.markedOrderPolytope P A lam` plus the sum of `markedStarWeight P A q` over all marked
star elements `q ∈ U₂`. -/
theorem faceCount_markedChainOrderPolytope {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) [Fintype {p : P // p ∉ A}] :
    Convex.faceCount (markedChainOrderPolytope P A lam U₁ U₂)
        (Fintype.card {p : P // p ∉ A} - 1) =
      Convex.faceCount (markedOrderPolytope P A lam)
        (Fintype.card {p : P // p ∉ A} - 1) +
        ∑ q ∈ @Finset.filter _ (fun q ↦ q.val ∈ U₂) (Classical.decPred _)
          (markedStarElements P A), markedStarWeight P A q := by
  classical
  have hbase : ∀ {W₁ W₂ : Set P}, IsAdmissibleDecomposition P A W₁ W₂ → W₂ = ∅ →
      Convex.faceCount (markedChainOrderPolytope P A lam W₁ W₂)
          (Fintype.card {p : P // p ∉ A} - 1) =
        Convex.faceCount (markedOrderPolytope P A lam)
          (Fintype.card {p : P // p ∉ A} - 1) +
          ∑ q ∈ @Finset.filter _ (fun q ↦ q.val ∈ W₂) (Classical.decPred _)
            (markedStarElements P A), markedStarWeight P A q := by
    intro W₁ W₂ hW hW₂
    have hW₁ : W₁ = Aᶜ := by simpa [hW₂] using hW.2.1
    rw [hW₁, hW₂, markedChainOrderPolytope_compl_empty]; simp
  suffices main : ∀ (n : ℕ) (W₁ W₂ : Set P),
      (@Finset.filter _ (fun u : {p : P // p ∉ A} ↦ u.val ∈ W₂) (Classical.decPred _)
        Finset.univ).card = n →
      IsAdmissibleDecomposition P A W₁ W₂ →
      Convex.faceCount (markedChainOrderPolytope P A lam W₁ W₂)
          (Fintype.card {p : P // p ∉ A} - 1) =
        Convex.faceCount (markedOrderPolytope P A lam)
          (Fintype.card {p : P // p ∉ A} - 1) +
          ∑ q ∈ @Finset.filter _ (fun q ↦ q.val ∈ W₂) (Classical.decPred _)
            (markedStarElements P A), markedStarWeight P A q from main _ U₁ U₂ rfl hadm
  intro n; induction n with
  | zero =>
    intro W₁ W₂ hn hW
    exact hbase hW (Set.eq_empty_of_forall_notMem fun p hp ↦ (Finset.card_pos.mpr
      ⟨⟨p, hW.u₂_subset_compl hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩).ne' hn)
  | succ n ih =>
    intro W₁ W₂ hn hW
    let S := @Finset.filter _ (fun u : {p : P // p ∉ A} ↦ u.val ∈ W₂) (Classical.decPred _)
      Finset.univ
    obtain ⟨q, hqS, hqmax'⟩ := S.exists_maximal (Finset.card_pos.mp (hn ▸ Nat.succ_pos n))
    have hq : q.val ∈ W₂ := (Finset.mem_filter.mp hqS).2
    have hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ W₂ → q ≤ u → u = q := fun u hu hqu ↦
      le_antisymm (hqmax' (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hqu) hqu
    have hS' : @Finset.filter _ (fun u : {p : P // p ∉ A} ↦ u.val ∈ W₂ \ {q.val})
        (Classical.decPred _) Finset.univ = S.erase q := by
      ext u; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
        Set.mem_singleton_iff, Finset.mem_erase, ne_eq, Subtype.ext_iff]; tauto
    have hn' : (@Finset.filter _ (fun u : {p : P // p ∉ A} ↦ u.val ∈ W₂ \ {q.val})
        (Classical.decPred _) Finset.univ).card = n := by
      rw [hS', Finset.card_erase_of_mem hqS, hn]; rfl
    rw [faceCount_markedChainOrderPolytope_insert hreg hW hq hqmax,
      ih (insert q.val W₁) (W₂ \ {q.val}) hn' (isAdmissibleDecomposition_insert_sdiff hW hqmax)]
    have hsub : @Finset.filter _ (fun u ↦ u.val ∈ W₂ \ {q.val}) (Classical.decPred _)
          (markedStarElements P A) =
        (@Finset.filter _ (fun u ↦ u.val ∈ W₂) (Classical.decPred _)
          (markedStarElements P A)).erase q := by
      ext u; simp only [Finset.mem_filter, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_erase, ne_eq, Subtype.ext_iff]; tauto
    rw [hsub]
    by_cases hqstar : IsMarkedStarElement P A q
    · have hqmem : q ∈ @Finset.filter _ (fun u ↦ u.val ∈ W₂) (Classical.decPred _)
          (markedStarElements P A) :=
        Finset.mem_filter.mpr ⟨mem_markedStarElements.mpr hqstar, hq⟩
      rw [← Finset.add_sum_erase _ _ hqmem]; ring
    · have hqnot : q ∉ @Finset.filter _ (fun u ↦ u.val ∈ W₂) (Classical.decPred _)
          (markedStarElements P A) :=
        fun h ↦ hqstar (mem_markedStarElements.mp (Finset.mem_filter.mp h).1)
      rw [Finset.erase_eq_of_notMem hqnot, markedStarWeight_eq_zero_iff.mpr hqstar]; ring

/-- For a finite regular marked poset `(P, A, lam)`, the facet count of
`Order.markedChainPolytope P A lam` equals the facet count of `Order.markedOrderPolytope P A lam`
plus the sum of `markedStarWeight P A q` over all marked star elements `q`. -/
theorem faceCount_markedChainPolytope {P : Type*} [PartialOrder P] [Finite P]
    {A : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    [Fintype {p : P // p ∉ A}] :
    Convex.faceCount (markedChainPolytope P A lam) (Fintype.card {p : P // p ∉ A} - 1) =
      Convex.faceCount (markedOrderPolytope P A lam) (Fintype.card {p : P // p ∉ A} - 1) +
        ∑ q ∈ markedStarElements P A, markedStarWeight P A q := by
  rw [← markedChainOrderPolytope_empty_compl,
    faceCount_markedChainOrderPolytope hreg (isAdmissibleDecomposition_empty_compl P A)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun _ ↦ q.property

end FacetEnumeration

/-! ### Concrete facet-count witnesses -/

section ConcreteWitnesses

/-- Concrete facet count on `(Fin 5, {0, 2, 4}, a ↦ a)`: every marked chain-order polytope has
dimension `2` and `4` facets. -/
theorem faceCount_markedChainOrderPolytope_fin_five {U₁ U₂ : Set (Fin 5)}
    (hadm : IsAdmissibleDecomposition (Fin 5) finFiveInteriorMarkedSet U₁ U₂) :
    Convex.faceCount
        (markedChainOrderPolytope (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking U₁ U₂)
        1 = 4 := by
  have : Fintype {p : Fin 5 // p ∉ finFiveInteriorMarkedSet} := Fintype.ofFinite _
  have : Nonempty {p : Fin 5 // p ∉ finFiveInteriorMarkedSet} :=
    ⟨⟨1, by simp [finFiveInteriorMarkedSet_def]⟩⟩
  have hcard : Fintype.card {p : Fin 5 // p ∉ finFiveInteriorMarkedSet} = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr
      (Equiv.subtypeEquivRight (p := (· ∉ finFiveInteriorMarkedSet))
        (q := fun x : Fin 5 ↦ x ∉ ({0, 2, 4} : Set (Fin 5))) fun x ↦ by
          simp only [finFiveInteriorMarkedSet_def]),
      Nat.card_eq_fintype_card]
    decide
  have hdim : Fintype.card {p : Fin 5 // p ∉ finFiveInteriorMarkedSet} - 1 = 1 := by omega
  rw [← hdim, faceCount_markedChainOrderPolytope isRegularMarkedPoset_fin_five hadm,
    markedStarElements_eq_empty_of_linearOrder (Fin 5) finFiveInteriorMarkedSet,
    Finset.filter_empty, Finset.sum_empty, add_zero,
    faceCount_markedOrderPolytope isRegularMarkedPoset_fin_five]
  have hiff : ∀ pr : Fin 5 × Fin 5, pr.1 ⋖ pr.2 ↔
      pr.1 < pr.2 ∧ ∀ z : Fin 5, ¬ (pr.1 < z ∧ z < pr.2) := fun _ ↦ by simp only [CovBy, not_and]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]; decide

private lemma posetX_withBotTop_covBy_card :
    Nat.card {pr : WithBotTop PosetX × WithBotTop PosetX // pr.1 ⋖ pr.2} = 8 := by
  let pairs : Fin 8 → WithBotTop PosetX × WithBotTop PosetX
    | 0 => (⊥, (PosetX.a : WithBotTop PosetX))
    | 1 => (⊥, (PosetX.b : WithBotTop PosetX))
    | 2 => ((PosetX.a : WithBotTop PosetX), (PosetX.c : WithBotTop PosetX))
    | 3 => ((PosetX.b : WithBotTop PosetX), (PosetX.c : WithBotTop PosetX))
    | 4 => ((PosetX.c : WithBotTop PosetX), (PosetX.g : WithBotTop PosetX))
    | 5 => ((PosetX.c : WithBotTop PosetX), (PosetX.h : WithBotTop PosetX))
    | 6 => ((PosetX.g : WithBotTop PosetX), ⊤)
    | 7 => ((PosetX.h : WithBotTop PosetX), ⊤)
  have hpairs_cov : ∀ i : Fin 8, (pairs i).1 ⋖ (pairs i).2 := fun i ↦ by
    fin_cases i <;> refine ⟨by decide, fun z hz1 hz2 ↦ ?_⟩ <;>
      rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨w, rfl⟩ <;>
      first
      | exact absurd hz1 not_lt_bot
      | exact absurd hz2 not_top_lt
      | (rw [WithBotTop.coe_lt_coe] at *
         cases w <;> exact absurd (And.intro hz1 hz2) (by decide))
  have hmem_pairs : ∀ x y : WithBotTop PosetX, x ⋖ y → ∃ i : Fin 8, pairs i = (x, y) := by
    intro x y hxy
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe x with rfl | rfl | ⟨u, rfl⟩
    · rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe y with rfl | rfl | ⟨v, rfl⟩
      · exact False.elim (lt_irrefl _ hxy.lt)
      · exact False.elim (hxy.2 (WithBot.bot_lt_coe (PosetX.a : WithTop PosetX))
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
      · cases v with
        | a => exact ⟨0, rfl⟩
        | b => exact ⟨1, rfl⟩
        | c => exact False.elim (hxy.2 (WithBot.bot_lt_coe _) (WithBotTop.coe_lt_coe.mpr
            (show PosetX.a < PosetX.c by decide)))
        | g => exact False.elim (hxy.2 (WithBot.bot_lt_coe _) (WithBotTop.coe_lt_coe.mpr
            (show PosetX.a < PosetX.g by decide)))
        | h => exact False.elim (hxy.2 (WithBot.bot_lt_coe _) (WithBotTop.coe_lt_coe.mpr
            (show PosetX.a < PosetX.h by decide)))
    · exact False.elim (not_top_lt hxy.lt)
    · rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe y with rfl | rfl | ⟨v, rfl⟩
      · exact False.elim (not_lt_bot hxy.lt)
      · cases u with
        | a => exact False.elim (hxy.2 (WithBotTop.coe_lt_coe.mpr
            (show PosetX.a < PosetX.g by decide)) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
        | b => exact False.elim (hxy.2 (WithBotTop.coe_lt_coe.mpr
            (show PosetX.b < PosetX.g by decide)) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
        | c => exact False.elim (hxy.2 (WithBotTop.coe_lt_coe.mpr
            (show PosetX.c < PosetX.g by decide)) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)))
        | g => exact ⟨6, rfl⟩
        | h => exact ⟨7, rfl⟩
      · have huv : u < v := WithBotTop.coe_lt_coe.mp hxy.lt
        cases u <;> cases v <;> first
          | exact False.elim (absurd huv (by decide))
          | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
          | exact False.elim (hxy.2 (WithBotTop.coe_lt_coe.mpr (show _ < PosetX.c by decide))
              (WithBotTop.coe_lt_coe.mpr (show PosetX.c < _ by decide)))
  classical
  let e : Fin 8 ≃ {pr : WithBotTop PosetX × WithBotTop PosetX // pr.1 ⋖ pr.2} :=
    Equiv.ofBijective (fun i ↦ ⟨pairs i, hpairs_cov i⟩)
      ⟨fun i j h ↦ by
        have h' := congrArg Subtype.val h
        fin_cases i <;> fin_cases j <;> simp [pairs, WithBotTop.coe_inj] at h' ⊢,
       fun ⟨⟨x, y⟩, hxy⟩ ↦ let ⟨i, hi⟩ := hmem_pairs x y hxy; ⟨i, Subtype.ext hi⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private def posetXUnmarkedEquiv :
    PosetX ≃ {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} where
  toFun x := ⟨(x : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet x⟩
  invFun := withBotTopUnmarkedVal
  left_inv _ := WithBotTop.coe_injective (coe_withBotTopUnmarkedVal _)
  right_inv z := Subtype.ext (coe_withBotTopUnmarkedVal z)

/-- Concrete facet count on `(WithBotTop PosetX, {⊥, ⊤}, (0, 1))`: the marked order polytope has
dimension `5` and `8` facets (corresponding to the `8` cover relations of `WithBotTop PosetX`). -/
theorem faceCount_markedOrderPolytope_withBotTop_posetX :
    Convex.faceCount
      (markedOrderPolytope (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
        (withBotTopMarking PosetX)) 4 = 8 := by
  have : Fintype (WithBotTop PosetX) := Fintype.ofEquiv (Option (Option PosetX)) (Equiv.refl _)
  have : Finite (WithBotTop PosetX) := Finite.of_fintype _
  have : Fintype {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} :=
    Fintype.ofEquiv PosetX posetXUnmarkedEquiv
  have : Nonempty {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} :=
    ⟨posetXUnmarkedEquiv PosetX.c⟩
  have hcard : Fintype.card {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} = 5 := by
    rw [← PosetX.card_eq_five]; exact Fintype.card_congr posetXUnmarkedEquiv.symm
  have hdim : Fintype.card {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} - 1 = 4 := by
    omega
  have hreg := (isRegularMarkedPoset_withBotTop_iff PosetX).mpr ⟨PosetX.c⟩
  rw [← hdim, faceCount_markedOrderPolytope hreg, posetX_withBotTop_covBy_card]

/-- Concrete facet count on `(WithBotTop PosetX, {⊥, ⊤}, (0, 1))`: the marked chain polytope has
dimension `5` and `9 = 8 + 1` facets (`8` cover relations plus star weight `1` at `PosetX.c`). -/
theorem faceCount_markedChainPolytope_withBotTop_posetX :
    Convex.faceCount
      (markedChainPolytope (WithBotTop PosetX) (withBotTopMarkedSet PosetX)
        (withBotTopMarking PosetX)) 4 = 9 := by
  have : Fintype (WithBotTop PosetX) := Fintype.ofEquiv (Option (Option PosetX)) (Equiv.refl _)
  have : Finite (WithBotTop PosetX) := Finite.of_fintype _
  have : Fintype {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} :=
    Fintype.ofEquiv PosetX posetXUnmarkedEquiv
  have hcard : Fintype.card {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} = 5 := by
    rw [← PosetX.card_eq_five]; exact Fintype.card_congr posetXUnmarkedEquiv.symm
  have hdim : Fintype.card {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} - 1 = 4 := by
    omega
  have hreg := (isRegularMarkedPoset_withBotTop_iff PosetX).mpr ⟨PosetX.c⟩
  rw [← hdim, faceCount_markedChainPolytope hreg, hdim,
    faceCount_markedOrderPolytope_withBotTop_posetX]
  let qc : {p : WithBotTop PosetX // p ∉ withBotTopMarkedSet PosetX} :=
    ⟨(PosetX.c : WithBotTop PosetX), coe_notMem_withBotTopMarkedSet PosetX.c⟩
  have hstars : markedStarElements (WithBotTop PosetX) (withBotTopMarkedSet PosetX) = {qc} := by
    ext q; simp only [mem_markedStarElements, isMarkedStarElement_withBotTop_posetX_iff,
      Finset.mem_singleton, Subtype.ext_iff, qc]
  rw [hstars, Finset.sum_singleton, markedStarWeight_withBotTop_posetX_c]

end ConcreteWitnesses

end Order
