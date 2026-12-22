module

public import PaperLib.Order.BooleanAlgebra.CardinalInvariants

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Free Product Cardinal Invariants and Jardón's Lower Bound

This module establishes the cardinal invariant theory for binary free products
`BooleanAlgebra.FreeProduct A B` and finite free powers `BooleanAlgebra.FreePower B n` of
infinite Boolean algebras:

1. **Partition upper bounds**: $\mathfrak{a}(A \oplus B) \le \min(\mathfrak{a}(A),
   \mathfrak{a}(B))$ via canonical embeddings of partitions along `FreeProduct.inlHom` and
   `FreeProduct.comm`.
2. **Pseudointersection product formula**: $\mathfrak{p}(A \oplus B) = \min(\mathfrak{p}(A),
   \mathfrak{p}(B))$ proved using compactness of the product Stone space
   `StoneSpectrum A × StoneSpectrum B`, basic rectangle decompositions
   `FreeProduct.exists_fin_rect_eq`, and prime-filter centeredness
   `BooleanAlgebra.IsCenteredFamily.of_mem_filter`.
3. **Splitting product and finite free-power formulas**: $\mathfrak{s}(A \oplus B) =
   \min(\mathfrak{s}(A), \mathfrak{s}(B))$ for infinite atomless Boolean algebras `A` and `B`,
   together with the finite free-power invariance $\mathfrak{s}(B^{\oplus n}) = \mathfrak{s}(B)$
   for `1 ≤ n`.
4. **Jardón's lower bound and Monk Problem 8 constraints**: the lower bound
   $\min(\min(\mathfrak{a}(A), \mathfrak{a}(B)), \max(\mathfrak{p}(A), \mathfrak{p}(B))) \le
   \mathfrak{a}(A \oplus B)$ via Stone-space compactness over disjoint rectangle decompositions,
   and the forced uncountability constraints on any counterexample to Monk's Problem 8.
5. **Examples and sharpness of atomlessness hypotheses**: exact `ℵ₀` evaluations on
   `FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)` confirming Monk's Problem 8 for
   countable atomless algebras, and examples on `FreeProduct (Set ℕ) (Set ℕ)` and
   `FreeProduct (Set ℕ) (FreeBooleanAlgebra ℕ)` demonstrating the necessity of `[IsAtomless]` for
   the splitting product formula.

## Main declarations

- `BooleanAlgebra.partitionNumber_freeProduct_le_left`,
  `BooleanAlgebra.partitionNumber_freeProduct_le_right`,
  `BooleanAlgebra.partitionNumber_freeProduct_le_min`: upper bounds on
  `partitionNumber (FreeProduct A B)`.
- `BooleanAlgebra.pseudointersectionNumber_freeProduct_le_left`,
  `BooleanAlgebra.pseudointersectionNumber_freeProduct_le_right`,
  `BooleanAlgebra.pseudointersectionNumber_freeProduct_eq_min`: upper bounds and exact equality
  for `pseudointersectionNumber (FreeProduct A B)`.
- `BooleanAlgebra.splittingNumber_freeProduct_le_left`,
  `BooleanAlgebra.splittingNumber_freeProduct_le_right`,
  `BooleanAlgebra.splittingNumber_freeProduct_eq_min`,
  `BooleanAlgebra.splittingNumber_freePower_eq`: splitting product formula and finite free-power
  splitting invariance.
- `BooleanAlgebra.min_pseudointersectionNumber_partitionNumber_le_partitionNumber_freeProduct`,
  `BooleanAlgebra.jardon_partitionNumber_freeProduct_lower_bound`: Jardón's lower bound on
  `partitionNumber (FreeProduct A B)`.
- `BooleanAlgebra.max_pseudointersectionNumber_lt_of_partitionNumber_freeProduct_lt`,
  `BooleanAlgebra.monk_freeProduct_counterexample_bounds`: forced cardinal inequalities for any
  counterexample to Monk's Problem 8.
- `BooleanAlgebra.pseudointersectionNumber_freeProduct_freeBooleanAlgebra_nat`,
  `BooleanAlgebra.splittingNumber_freeProduct_freeBooleanAlgebra_nat`,
  `BooleanAlgebra.partitionNumber_freeProduct_freeBooleanAlgebra_nat`,
  `BooleanAlgebra.partitionNumber_freeProduct_freeBooleanAlgebra_nat_eq_min`,
  `BooleanAlgebra.not_isAtomless_freeProduct_set_nat`,
  `BooleanAlgebra.splittingNumber_freeProduct_set_nat_eq_zero`,
  `BooleanAlgebra.splittingNumber_freeProduct_set_nat_freeBooleanAlgebra_nat_ne_min`: countable
  atomless evaluations and examples illustrating the sharpness of `[IsAtomless]`.

## References

* Mario Jardón Santos, *A note on infinite partitions of free products of Boolean algebras*,
  arXiv:2202.13451 (2022) (source licensed under CC BY 4.0).
-/

universe u

open scoped Cardinal

namespace BooleanAlgebra

private lemma mk_sigma_fin_le {α : Type u} (k : α → ℕ) (hinf : ℵ₀ ≤ #α) :
    #(Σ x : α, Fin (k x)) ≤ #α := by
  have hinj : Function.Injective (fun p : (Σ x : α, Fin (k x)) ↦ (p.1, (p.2 : ℕ))) := by
    rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h
    obtain ⟨rfl, hi⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk x₁) (Fin.ext hi)
  calc
    #(Σ x : α, Fin (k x)) ≤ #(α × ℕ) := Cardinal.mk_le_of_injective hinj
    _ = #α * ℵ₀ := by
      simp [Cardinal.mk_prod]
    _ = #α := Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero

private lemma mem_clopensOrderIso_finsetSup_iff {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] {ι : Type*} (s : Finset ι) (f : ι → FreeProduct A B)
    (p : StoneSpectrum A × StoneSpectrum B) :
    p ∈ FreeProduct.clopensOrderIso A B (s.sup f) ↔
      ∃ i ∈ s, p ∈ FreeProduct.clopensOrderIso A B (f i) := by
  rw [map_finset_sup, ← SetLike.mem_coe, TopologicalSpace.Clopens.coe_finset_sup]
  simp only [Set.mem_iUnion, SetLike.mem_coe, Function.comp_def, exists_prop]

private lemma nonempty_clopensOrderIso_of_ne_bot {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] {z : FreeProduct A B} (hz : z ≠ ⊥) :
    (FreeProduct.clopensOrderIso A B z : Set (StoneSpectrum A × StoneSpectrum B)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hbot : FreeProduct.clopensOrderIso A B z = ⊥ := TopologicalSpace.Clopens.ext hemp
  exact hz ((FreeProduct.clopensOrderIso A B).injective (hbot.trans (map_bot _).symm))

/-! ### Free-product upper bounds and pseudointersection equality -/

section FreeProductPartitionAndPseudointersection

variable {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B] [Infinite A] [Infinite B]

/-- For infinite Boolean algebras `A` and `B`,
`partitionNumber (FreeProduct A B) ≤ partitionNumber A`. -/
public theorem partitionNumber_freeProduct_le_left :
    partitionNumber (FreeProduct A B) ≤ partitionNumber A := by
  obtain ⟨P, hP, hPinf, hPcard⟩ := exists_isPartition_card_eq (B := A)
  have hinj : Function.Injective (FreeProduct.inlHom (A := A) (B := B)) :=
    FreeProduct.inlHom_injective
  let Q : Set (FreeProduct A B) := FreeProduct.inlHom '' P
  have hQ : IsPartition Q := by
    rw [isPartition_iff, isDisjointFamily_iff]
    refine ⟨⟨?_, ?_⟩, fun c hc ↦ ?_⟩
    · rintro ⟨a, haP, ha0⟩
      exact hP.1.1 ((hinj (ha0.trans (map_bot FreeProduct.inlHom).symm)) ▸ haP)
    · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
      have hdisj : Disjoint a₁ a₂ := hP.1.2 ha₁ ha₂ fun heq ↦ hne (congrArg _ heq)
      exact disjoint_iff.mpr (by rw [← map_inf, disjoint_iff.mp hdisj, map_bot])
    · obtain ⟨u, v, hu, hv, hle⟩ := FreeProduct.exists_rect_le_of_ne_bot hc
      obtain ⟨a, haP, hau⟩ := hP.2 u hu
      refine ⟨FreeProduct.inlHom a, ⟨a, haP, rfl⟩, fun hdisj ↦ hau (disjoint_iff.mpr ?_)⟩
      have hrect_le : FreeProduct.rect (a ⊓ u) v ≤ FreeProduct.inlHom a ⊓ c := by
        rw [FreeProduct.rect_def, map_inf, inf_assoc, ← FreeProduct.rect_def]
        exact le_inf inf_le_left (inf_le_right.trans hle)
      rw [disjoint_iff.mp hdisj, le_bot_iff, FreeProduct.rect_eq_bot_iff] at hrect_le
      exact hrect_le.resolve_right hv
  have hQinf : Q.Infinite := hPinf.image hinj.injOn
  have hQcard : #Q = #P := Cardinal.mk_image_eq hinj
  exact (partitionNumber_le_of_isPartition hQ hQinf).trans (hQcard.trans hPcard).le

/-- For infinite Boolean algebras `A` and `B`,
`partitionNumber (FreeProduct A B) ≤ partitionNumber B`. -/
public theorem partitionNumber_freeProduct_le_right :
    partitionNumber (FreeProduct A B) ≤ partitionNumber B := by
  rw [(FreeProduct.comm (A := A) (B := B)).partitionNumber_eq]
  exact partitionNumber_freeProduct_le_left

/-- For infinite Boolean algebras `A` and `B`,
`partitionNumber (FreeProduct A B) ≤ min (partitionNumber A) (partitionNumber B)`. -/
public theorem partitionNumber_freeProduct_le_min :
    partitionNumber (FreeProduct A B) ≤ min (partitionNumber A) (partitionNumber B) :=
  le_min partitionNumber_freeProduct_le_left partitionNumber_freeProduct_le_right

/-- For infinite Boolean algebras `A` and `B`,
`pseudointersectionNumber (FreeProduct A B) ≤ pseudointersectionNumber A`. -/
public theorem pseudointersectionNumber_freeProduct_le_left :
    pseudointersectionNumber (FreeProduct A B) ≤ pseudointersectionNumber A := by
  obtain ⟨F, hF, hno, hFcard⟩ := exists_isCenteredFamily_card_eq (B := A)
  have hinj : Function.Injective (FreeProduct.inlHom (A := A) (B := B)) :=
    FreeProduct.inlHom_injective
  let G : Set (FreeProduct A B) := FreeProduct.inlHom '' F
  have hG : IsCenteredFamily G := by
    rw [isCenteredFamily_iff]
    refine ⟨?_, fun K hKG hKn hinf ↦ ?_⟩
    · rintro ⟨a, haF, ha0⟩
      exact hF.1 ((hinj (ha0.trans (map_bot FreeProduct.inlHom).symm)) ▸ haF)
    · classical
      choose pre hpreF hpreEq using fun x : K ↦ hKG x.property
      let K' : Finset A := K.attach.image pre
      have hK'F : (K' : Set A) ⊆ F := by
        intro a ha
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        exact hpreF x
      have hK'n : K'.Nonempty := by
        obtain ⟨x, hx⟩ := hKn
        exact ⟨pre ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach K _, rfl⟩⟩
      have hmap : FreeProduct.inlHom (K'.inf id) = K.inf id := by
        rw [map_finset_inf]
        refine le_antisymm (Finset.le_inf fun x hx ↦ ?_) (Finset.le_inf fun x hx ↦ ?_)
        · have hmem : pre ⟨x, hx⟩ ∈ K' :=
            Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach K _, rfl⟩
          have hle := Finset.inf_le (f := (FreeProduct.inlHom (A := A) (B := B)) ∘ id) hmem
          simpa only [Function.comp_def, id_eq, hpreEq ⟨x, hx⟩] using hle
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
          have hle := Finset.inf_le (f := id) y.property
          simpa only [Function.comp_def, id_eq, hpreEq y] using hle
      rw [← hmap, ← map_bot (FreeProduct.inlHom (A := A) (B := B))] at hinf
      exact hF.2 K' hK'F hK'n (hinj hinf)
  have hGno : ¬ HasPseudointersection G := by
    rintro ⟨c, hc0, hc⟩
    obtain ⟨u, v, hu, hv, hle⟩ := FreeProduct.exists_rect_le_of_ne_bot hc0
    apply hno
    refine ⟨u, hu, fun a ha ↦ ?_⟩
    have hrect : FreeProduct.rect u v ≤ FreeProduct.rect a (⊤ : B) := by
      rw [FreeProduct.rect_top_right]
      exact hle.trans (hc (FreeProduct.inlHom a) ⟨a, ha, rfl⟩)
    rcases FreeProduct.rect_le_rect_iff.mp hrect with rfl | rfl | ⟨hau, -⟩
    · exact False.elim (hu rfl)
    · exact False.elim (hv rfl)
    · exact hau
  have hGcard : #G = #F := Cardinal.mk_image_eq hinj
  exact (pseudointersectionNumber_le_of_isCenteredFamily hG hGno).trans (hGcard.trans hFcard).le

/-- For infinite Boolean algebras `A` and `B`,
`pseudointersectionNumber (FreeProduct A B) ≤ pseudointersectionNumber B`. -/
public theorem pseudointersectionNumber_freeProduct_le_right :
    pseudointersectionNumber (FreeProduct A B) ≤ pseudointersectionNumber B := by
  rw [(FreeProduct.comm (A := A) (B := B)).pseudointersectionNumber_eq]
  exact pseudointersectionNumber_freeProduct_le_left

private lemma hasPseudointersection_freeProduct_of_card_lt {F : Set (FreeProduct A B)}
    (hF : IsCenteredFamily F)
    (hcard : #F < min (pseudointersectionNumber A) (pseudointersectionNumber B)) :
    HasPseudointersection F := by
  have _ : Nontrivial (FreeProduct A B) := FreeProduct.instNontrivial
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨⊤, top_ne_bot, fun _ h ↦ False.elim h⟩
  · have hF_inter :
        (⋂ c : F, (FreeProduct.clopensOrderIso A B c.val :
          Set (StoneSpectrum A × StoneSpectrum B))).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint (Set.univ : Set (StoneSpectrum A × StoneSpectrum B))
          (⋂ c : F, (FreeProduct.clopensOrderIso A B c.val :
            Set (StoneSpectrum A × StoneSpectrum B))) := by
        rw [hemp]; exact disjoint_bot_right
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed
        (fun c : F ↦ (FreeProduct.clopensOrderIso A B c.val :
          Set (StoneSpectrum A × StoneSpectrum B)))
        (fun c ↦ (FreeProduct.clopensOrderIso A B c.val).isClosed) hdisj
      rcases t.eq_empty_or_nonempty with rfl | htne
      · obtain ⟨U₀⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial A)
        obtain ⟨V₀⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial B)
        exact Set.disjoint_left.mp ht (Set.mem_univ (U₀, V₀)) (by simp)
      · classical
        let G : Finset (FreeProduct A B) := t.image Subtype.val
        have hGF : (G : Set (FreeProduct A B)) ⊆ F := by
          intro x hx
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact c.property
        have hGn : G.Nonempty := by
          obtain ⟨c, hc⟩ := htne
          exact ⟨c.val, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
        have hz : G.inf id ≠ ⊥ := hF.2 G hGF hGn
        obtain ⟨p, hp⟩ := nonempty_clopensOrderIso_of_ne_bot hz
        refine Set.disjoint_left.mp ht (Set.mem_univ p) (Set.mem_iInter₂.mpr fun c hc ↦ ?_)
        have hle : G.inf id ≤ c.val := Finset.inf_le (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
        exact (FreeProduct.clopensOrderIso A B).monotone hle hp
    obtain ⟨⟨U₀, V₀⟩, hUV⟩ := hF_inter
    have hrect_mem : ∀ c : F, ∃ a : A, ∃ b : B,
        a ∈ U₀ ∧ b ∈ V₀ ∧ FreeProduct.rect a b ≤ c.val := fun c ↦ by
      obtain ⟨k, a', b', hceq⟩ := FreeProduct.exists_fin_rect_eq c.val
      have hp : (U₀, V₀) ∈ FreeProduct.clopensOrderIso A B c.val := Set.mem_iInter.mp hUV c
      rw [hceq, mem_clopensOrderIso_finsetSup_iff] at hp
      obtain ⟨i, -, hi⟩ := hp
      rw [FreeProduct.clopensOrderIso_rect, TopologicalSpace.Clopens.mem_prod,
        StoneSpectrum.mem_basicClopen, StoneSpectrum.mem_basicClopen] at hi
      refine ⟨a' i, b' i, hi.1, hi.2, ?_⟩
      rw [hceq]
      exact Finset.le_sup (f := fun j ↦ FreeProduct.rect (a' j) (b' j)) (Finset.mem_univ i)
    choose aFn bFn haU hbV hrect_le using hrect_mem
    have hFA : IsCenteredFamily (Set.range aFn) :=
      IsCenteredFamily.of_mem_filter U₀.isPrime.isProper fun x hx ↦ by
        obtain ⟨c, rfl⟩ := hx
        exact StoneSpectrum.mem_toPFilter.mpr (haU c)
    have hFB : IsCenteredFamily (Set.range bFn) :=
      IsCenteredFamily.of_mem_filter V₀.isPrime.isProper fun y hy ↦ by
        obtain ⟨c, rfl⟩ := hy
        exact StoneSpectrum.mem_toPFilter.mpr (hbV c)
    have hFA_card : #(Set.range aFn) < pseudointersectionNumber A :=
      Cardinal.mk_range_le.trans_lt (hcard.trans_le (min_le_left _ _))
    have hFB_card : #(Set.range bFn) < pseudointersectionNumber B :=
      Cardinal.mk_range_le.trans_lt (hcard.trans_le (min_le_right _ _))
    obtain ⟨a₀, ha₀_ne, ha₀_le⟩ := hasPseudointersection_of_card_lt hFA hFA_card
    obtain ⟨b₀, hb₀_ne, hb₀_le⟩ := hasPseudointersection_of_card_lt hFB hFB_card
    refine ⟨FreeProduct.rect a₀ b₀, FreeProduct.rect_ne_bot_iff.mpr ⟨ha₀_ne, hb₀_ne⟩,
      fun c hc ↦ ?_⟩
    have hle1 : FreeProduct.rect a₀ b₀ ≤ FreeProduct.rect (aFn ⟨c, hc⟩) (bFn ⟨c, hc⟩) :=
      FreeProduct.rect_le_rect_iff.mpr (Or.inr (Or.inr
        ⟨ha₀_le _ ⟨⟨c, hc⟩, rfl⟩, hb₀_le _ ⟨⟨c, hc⟩, rfl⟩⟩))
    exact hle1.trans (hrect_le ⟨c, hc⟩)

/-- For infinite Boolean algebras `A` and `B`,
`pseudointersectionNumber (FreeProduct A B) =
  min (pseudointersectionNumber A) (pseudointersectionNumber B)`. -/
public theorem pseudointersectionNumber_freeProduct_eq_min :
    pseudointersectionNumber (FreeProduct A B) =
      min (pseudointersectionNumber A) (pseudointersectionNumber B) := by
  refine le_antisymm
    (le_min pseudointersectionNumber_freeProduct_le_left
      pseudointersectionNumber_freeProduct_le_right)
    ?_
  have _ : Infinite (FreeProduct A B) := FreeProduct.infinite_of_left
  rw [le_pseudointersectionNumber_iff]
  intro F hF hno
  by_contra hlt
  rw [not_le] at hlt
  exact hno (hasPseudointersection_freeProduct_of_card_lt hF hlt)

end FreeProductPartitionAndPseudointersection

/-! ### Splitting product formula and finite free-power splitting invariance -/

section FreeProductAndPowerSplitting

/-- If `A` is atomless and `B` is nontrivial, then
`splittingNumber (FreeProduct A B) ≤ splittingNumber A`. -/
public theorem splittingNumber_freeProduct_le_left {A B : Type u} [BooleanAlgebra A]
    [BooleanAlgebra B] [IsAtomless A] [Nontrivial B] :
    splittingNumber (FreeProduct A B) ≤ splittingNumber A := by
  obtain ⟨S, hS, hScard⟩ := exists_isSplittingFamily_card_eq (B := A)
  have hinj : Function.Injective (FreeProduct.inlHom (A := A) (B := B)) :=
    FreeProduct.inlHom_injective
  let T : Set (FreeProduct A B) := FreeProduct.inlHom '' S
  have hT : IsSplittingFamily T := by
    rw [isSplittingFamily_iff]
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro ⟨a, haS, ha0⟩
      exact hS.1 ((hinj (ha0.trans (map_bot FreeProduct.inlHom).symm)) ▸ haS)
    · obtain ⟨u, v, hu, hv, hle⟩ := FreeProduct.exists_rect_le_of_ne_bot hc
      obtain ⟨y, hyS, huy, huyc⟩ := hS.2 u hu
      refine ⟨FreeProduct.inlHom y, ⟨y, hyS, rfl⟩, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have hbot : FreeProduct.rect (u ⊓ y) v = ⊥ := by
          rw [FreeProduct.rect_def, map_inf, inf_right_comm, ← FreeProduct.rect_def]
          exact le_bot_iff.mp ((inf_le_inf_right _ hle).trans_eq h1)
        rw [FreeProduct.rect_eq_bot_iff] at hbot
        exact hbot.elim huy hv
      · have hbot : FreeProduct.rect (u ⊓ yᶜ) v = ⊥ := by
          rw [FreeProduct.rect_def, map_inf, map_compl', inf_right_comm, ← FreeProduct.rect_def]
          exact le_bot_iff.mp ((inf_le_inf_right _ hle).trans_eq h2)
        rw [FreeProduct.rect_eq_bot_iff] at hbot
        exact hbot.elim huyc hv
  have hTcard : #T = #S := Cardinal.mk_image_eq hinj
  exact (splittingNumber_le_of_isSplittingFamily hT).trans (hTcard.trans hScard).le

/-- If `A` is nontrivial and `B` is atomless, then
`splittingNumber (FreeProduct A B) ≤ splittingNumber B`. -/
public theorem splittingNumber_freeProduct_le_right {A B : Type u} [BooleanAlgebra A]
    [BooleanAlgebra B] [Nontrivial A] [IsAtomless B] :
    splittingNumber (FreeProduct A B) ≤ splittingNumber B := by
  rw [(FreeProduct.comm (A := A) (B := B)).splittingNumber_eq]
  exact splittingNumber_freeProduct_le_left

/-- For infinite atomless Boolean algebras `A` and `B`,
`splittingNumber (FreeProduct A B) = min (splittingNumber A) (splittingNumber B)`. -/
public theorem splittingNumber_freeProduct_eq_min {A B : Type u} [BooleanAlgebra A]
    [BooleanAlgebra B] [Infinite A] [Infinite B] [IsAtomless A] [IsAtomless B] :
    splittingNumber (FreeProduct A B) = min (splittingNumber A) (splittingNumber B) := by
  refine le_antisymm
    (le_min splittingNumber_freeProduct_le_left splittingNumber_freeProduct_le_right)
    ?_
  have _ : Nontrivial (FreeProduct A B) := FreeProduct.instNontrivial
  have _ : IsAtomless (FreeProduct A B) := FreeProduct.isAtomless_of_left
  rw [le_splittingNumber_iff]
  intro S hS
  by_contra hlt
  rw [not_le] at hlt
  have hSinf : S.Infinite := infinite_of_isSplittingFamily hS
  have hSAleph0 : ℵ₀ ≤ #S := Cardinal.aleph0_le_mk_set.mpr hSinf
  have hdecomp : ∀ s : S, ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (a i) (a j)) ∧
      s.val = Finset.univ.sup fun i ↦ FreeProduct.rect (a i) (b i) :=
    fun s ↦ FreeProduct.exists_fin_disjoint_left_rect_eq s.val
  choose k a b hne hdisj hs_eq using hdecomp
  let SA : Set A := Set.range fun p : (Σ s : S, Fin (k s)) ↦ a p.1 p.2
  have hSA_card : #SA < splittingNumber A :=
    (Cardinal.mk_range_le.trans (mk_sigma_fin_le k hSAleph0)).trans_lt
      (hlt.trans_le (min_le_left _ _))
  have hSA_not : ¬ IsSplittingFamily SA := fun hSA ↦
    hSA_card.not_ge (splittingNumber_le_of_isSplittingFamily hSA)
  have hbotA : ⊥ ∉ SA := by
    rintro ⟨⟨s, i⟩, hi⟩
    exact (hne s i).1 hi
  rw [isSplittingFamily_iff] at hSA_not
  push Not at hSA_not
  obtain ⟨u, hu0, hu_ns⟩ := hSA_not hbotA
  have hu_dich : ∀ (s : S) (i : Fin (k s)), u ⊓ a s i = ⊥ ∨ u ≤ a s i := fun s i ↦ by
    by_cases h1 : u ⊓ a s i = ⊥
    · exact Or.inl h1
    · exact Or.inr (sdiff_eq_bot_iff.mp (by
        simpa [sdiff_eq] using hu_ns (a s i) ⟨⟨s, i⟩, rfl⟩ h1))
  let S' : Set S := {s : S | ∃ i : Fin (k s), u ≤ a s i}
  have hi_exists : ∀ s : S', ∃ i : Fin (k s.val), u ≤ a s.val i := fun s ↦ s.property
  choose iFn hiFn using hi_exists
  let SB : Set B := Set.range fun s : S' ↦ b s.val (iFn s)
  have hSB_card : #SB < splittingNumber B :=
    (Cardinal.mk_range_le.trans (Cardinal.mk_set_le S')).trans_lt
      (hlt.trans_le (min_le_right _ _))
  have hSB_not : ¬ IsSplittingFamily SB := fun hSB ↦
    hSB_card.not_ge (splittingNumber_le_of_isSplittingFamily hSB)
  have hbotB : ⊥ ∉ SB := by
    rintro ⟨s, hs⟩
    exact (hne s.val (iFn s)).2 hs
  rw [isSplittingFamily_iff] at hSB_not
  push Not at hSB_not
  obtain ⟨v, hv0, hv_ns⟩ := hSB_not hbotB
  have hv_dich : ∀ s : S', v ⊓ b s.val (iFn s) = ⊥ ∨ v ≤ b s.val (iFn s) := fun s ↦ by
    by_cases h1 : v ⊓ b s.val (iFn s) = ⊥
    · exact Or.inl h1
    · exact Or.inr (sdiff_eq_bot_iff.mp (by
        simpa [sdiff_eq] using hv_ns (b s.val (iFn s)) ⟨s, rfl⟩ h1))
  let c : FreeProduct A B := FreeProduct.rect u v
  have hc0 : c ≠ ⊥ := FreeProduct.rect_ne_bot_iff.mpr ⟨hu0, hv0⟩
  obtain ⟨s, hs, hcs, hcsc⟩ := hS.2 c hc0
  let s₀ : S := ⟨s, hs⟩
  by_cases hs' : s₀ ∈ S'
  · have huniq : ∀ j : Fin (k s₀), j ≠ iFn ⟨s₀, hs'⟩ → u ⊓ a s₀ j = ⊥ := fun j hj ↦ by
      rcases hu_dich s₀ j with hbot | hle
      · exact hbot
      · exfalso
        have hle_bot : u ≤ ⊥ :=
          (le_inf hle (hiFn ⟨s₀, hs'⟩)).trans_eq (disjoint_iff.mp (hdisj s₀ hj))
        exact hu0 (le_bot_iff.mp hle_bot)
    rcases hv_dich ⟨s₀, hs'⟩ with hv_bot | hv_le
    · apply hcs
      change c ⊓ s₀.val = ⊥
      rw [hs_eq s₀, Finset.sup_inf_distrib_left]
      refine le_bot_iff.mp (Finset.sup_le fun j _ ↦ ?_)
      change FreeProduct.rect u v ⊓ FreeProduct.rect (a s₀ j) (b s₀ j) ≤ ⊥
      rw [FreeProduct.rect_inf_rect]
      by_cases hj : j = iFn ⟨s₀, hs'⟩
      · subst hj; rw [hv_bot, FreeProduct.rect_bot_right]
      · rw [huniq j hj, FreeProduct.rect_bot_left]
    · apply hcsc
      have hcle : c ≤ s := by
        calc
          c ≤ FreeProduct.rect (a s₀ (iFn ⟨s₀, hs'⟩)) (b s₀ (iFn ⟨s₀, hs'⟩)) :=
            FreeProduct.rect_le_rect_iff.mpr (Or.inr (Or.inr ⟨hiFn ⟨s₀, hs'⟩, hv_le⟩))
          _ ≤ s₀.val := by
            rw [hs_eq s₀]
            exact Finset.le_sup (f := fun j ↦ FreeProduct.rect (a s₀ j) (b s₀ j))
              (Finset.mem_univ (iFn ⟨s₀, hs'⟩))
      exact (sdiff_eq c s).symm.trans (sdiff_eq_bot_iff.mpr hcle)
  · apply hcs
    change c ⊓ s₀.val = ⊥
    rw [hs_eq s₀, Finset.sup_inf_distrib_left]
    refine le_bot_iff.mp (Finset.sup_le fun j _ ↦ ?_)
    change FreeProduct.rect u v ⊓ FreeProduct.rect (a s₀ j) (b s₀ j) ≤ ⊥
    have huj : u ⊓ a s₀ j = ⊥ :=
      (hu_dich s₀ j).resolve_right fun hle ↦ hs' ⟨j, hle⟩
    rw [FreeProduct.rect_inf_rect, huj, FreeProduct.rect_bot_left]

/-- For every infinite atomless Boolean algebra `B` and every `n ≥ 1`,
`splittingNumber (FreePower B n) = splittingNumber B`. -/
public theorem splittingNumber_freePower_eq {B : Type u} [BooleanAlgebra B] [Infinite B]
    [IsAtomless B] {n : ℕ} (hn : 1 ≤ n) :
    splittingNumber (FreePower B n) = splittingNumber B := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · exact (FreePower.oneOrderIso B).splittingNumber_eq
    · have hm : 0 < m' + 1 := Nat.succ_pos m'
      have _ : Infinite (FreePower B (m' + 1)) := FreePower.instInfinite hm
      have _ : IsAtomless (FreePower B (m' + 1)) := FreePower.isAtomless hm
      rw [(FreePower.succOrderIso B (m' + 1)).splittingNumber_eq,
        splittingNumber_freeProduct_eq_min, ih (Nat.succ_le_succ (Nat.zero_le m')), min_self]

end FreeProductAndPowerSplitting

/-! ### Jardón's lower bound and Monk Problem 8 constraints -/

section JardonLowerBound

variable {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]

private lemma finite_ultrafilter_indices_and_cover {I : Type u} (aI : I → A) (bI : I → B)
    (hne : ∀ α : I, aI α ≠ ⊥ ∧ bI α ≠ ⊥)
    (hrect_disj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (aI α) (bI α)) (FreeProduct.rect (aI β) (bI β)))
    (hcover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (aI α) (bI α)))
    (hcardA : #I < pseudointersectionNumber A) (hcardB : #I < partitionNumber B)
    (U : StoneSpectrum A) :
    ∃ F : Finset I, (∀ α ∈ F, aI α ∈ U) ∧ F.sup bI = ⊤ := by
  classical
  let E : Set I := {α : I | aI α ∈ U}
  let xU : I → A := fun α ↦ if aI α ∈ U then aI α else (aI α)ᶜ
  have hxU : ∀ α : I, xU α ∈ U := fun α ↦ by
    dsimp only [xU]
    split_ifs with h
    · exact h
    · exact U.compl_mem_iff.mpr h
  have hcentered : IsCenteredFamily (Set.range xU) :=
    IsCenteredFamily.of_mem_filter U.isPrime.isProper fun x hx ↦ by
      obtain ⟨α, rfl⟩ := hx
      exact StoneSpectrum.mem_toPFilter.mpr (hxU α)
  obtain ⟨aU, haU_ne, haU_le⟩ := hasPseudointersection_of_card_lt hcentered
    (Cardinal.mk_range_le.trans_lt hcardA)
  have haU_mem : ∀ α ∈ E, aU ≤ aI α := fun α hα ↦ by
    have hle := haU_le (xU α) ⟨α, rfl⟩
    dsimp only [xU] at hle
    split_ifs at hle with hmem
    · exact hle
    · exact False.elim (hmem hα)
  have haU_notMem : ∀ α : I, α ∉ E → Disjoint aU (aI α) := fun α hα ↦ by
    have hle := haU_le (xU α) ⟨α, rfl⟩
    dsimp only [xU] at hle
    split_ifs at hle with hmem
    · exact False.elim (hα hmem)
    · exact le_compl_iff_disjoint_right.mp hle
  have hE_disj : ∀ ⦃α β : I⦄, α ∈ E → β ∈ E → α ≠ β → Disjoint (bI α) (bI β) := by
    intro α β hα hβ hne_ab
    have hna : ¬ Disjoint (aI α) (aI β) := fun hd ↦ by
      have hle : aU ≤ ⊥ := (le_inf (haU_mem α hα) (haU_mem β hβ)).trans_eq (disjoint_iff.mp hd)
      exact haU_ne (le_bot_iff.mp hle)
    exact (FreeProduct.disjoint_rect_iff.mp (hrect_disj hne_ab)).resolve_left hna
  have hDU_part : IsPartition (bI '' E) := by
    rw [isPartition_iff, isDisjointFamily_iff]
    refine ⟨⟨?_, ?_⟩, fun b hb ↦ ?_⟩
    · rintro ⟨α, -, hbot⟩
      exact (hne α).2 hbot
    · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne_b
      exact hE_disj hα hβ fun heq ↦ hne_b (congrArg _ heq)
    · obtain ⟨α, hα⟩ :=
        hcover (FreeProduct.rect aU b) (FreeProduct.rect_ne_bot_iff.mpr ⟨haU_ne, hb⟩)
      rw [FreeProduct.disjoint_rect_iff, not_or] at hα
      have hαE : α ∈ E := by
        by_contra hnot
        exact hα.1 (haU_notMem α hnot)
      exact ⟨bI α, ⟨α, hαE, rfl⟩, fun hd ↦ hα.2 hd.symm⟩
  have hDU_fin : (bI '' E).Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    have hle : partitionNumber B ≤ #(bI '' E) := partitionNumber_le_of_isPartition hDU_part hinf
    have hlt : #(bI '' E) < partitionNumber B :=
      (Cardinal.mk_image_le.trans (Cardinal.mk_set_le E)).trans_lt hcardB
    exact hlt.not_ge hle
  have hE_inj : E.InjOn bI := fun α hα β hβ heq ↦ by
    by_contra hne_ab
    have hd := hE_disj hα hβ hne_ab
    rw [heq, disjoint_self] at hd
    exact (hne β).2 hd
  have hE_fin : E.Finite := hDU_fin.of_finite_image hE_inj
  refine ⟨hE_fin.toFinset, fun α hα ↦ hE_fin.mem_toFinset.mp hα, ?_⟩
  by_contra htop
  have hcne : (hE_fin.toFinset.sup bI)ᶜ ≠ ⊥ := mt compl_eq_bot.mp htop
  obtain ⟨_, ⟨α, hαE, rfl⟩, hdisj⟩ := hDU_part.2 _ hcne
  have hle : bI α ≤ hE_fin.toFinset.sup bI := Finset.le_sup (hE_fin.mem_toFinset.mpr hαE)
  exact hdisj (disjoint_compl_right.mono_left hle)

variable [Infinite A] [Infinite B]

/-- For infinite Boolean algebras `A` and `B`,
`min (pseudointersectionNumber A) (partitionNumber B) ≤ partitionNumber (FreeProduct A B)`. -/
public theorem min_pseudointersectionNumber_partitionNumber_le_partitionNumber_freeProduct :
    min (pseudointersectionNumber A) (partitionNumber B) ≤ partitionNumber (FreeProduct A B) := by
  have _ : Infinite (FreeProduct A B) := FreeProduct.infinite_of_left
  rw [le_partitionNumber_iff]
  intro P hP hPinf
  by_contra hlt
  rw [not_le] at hlt
  have hP_aleph0 : ℵ₀ ≤ #P := Cardinal.aleph0_le_mk_set.mpr hPinf
  have hdecomp : ∀ p : P, ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (a i) (a j)) ∧
      p.val = Finset.univ.sup fun i ↦ FreeProduct.rect (a i) (b i) :=
    fun p ↦ FreeProduct.exists_fin_disjoint_left_rect_eq p.val
  choose k a b hne hdisj hp_eq using hdecomp
  let I := Σ p : P, Fin (k p)
  let aI : I → A := fun α ↦ a α.1 α.2
  let bI : I → B := fun α ↦ b α.1 α.2
  have hI_card : #I ≤ #P := mk_sigma_fin_le k hP_aleph0
  have hI_inf : Infinite I := by
    have hk_pos : ∀ p : P, 0 < k p := fun p ↦ by
      by_contra h0
      have hkz : k p = 0 := Nat.eq_zero_of_not_pos h0
      have hp0 : p.val = ⊥ := by
        rw [hp_eq p]
        exact le_bot_iff.mp (Finset.sup_le fun i _ ↦ by
          have hi : i.val < 0 := hkz ▸ i.isLt
          exact False.elim (Nat.not_lt_zero _ hi))
      exact hP.1.1 (hp0 ▸ p.property)
    let emb : P → I := fun p ↦ ⟨p, ⟨0, hk_pos p⟩⟩
    have hemb : Function.Injective emb := fun p₁ p₂ h ↦ congrArg Sigma.fst h
    have _ : Infinite P := Set.infinite_coe_iff.mpr hPinf
    exact Infinite.of_injective emb hemb
  have hI_hne : ∀ α : I, aI α ≠ ⊥ ∧ bI α ≠ ⊥ := fun α ↦ hne α.1 α.2
  have hI_disj : Pairwise fun α β : I ↦
      Disjoint (FreeProduct.rect (aI α) (bI α)) (FreeProduct.rect (aI β) (bI β)) := by
    rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ hne_idx
    by_cases hp : p₁ = p₂
    · subst hp
      have hi : i₁ ≠ i₂ := fun heq ↦ hne_idx (congrArg (Sigma.mk p₁) heq)
      exact FreeProduct.disjoint_rect_iff.mpr (Or.inl (hdisj p₁ hi))
    · have hp_disj : Disjoint p₁.val p₂.val :=
        hP.1.2 p₁.property p₂.property fun heq ↦ hp (Subtype.ext heq)
      have h1 : FreeProduct.rect (aI ⟨p₁, i₁⟩) (bI ⟨p₁, i₁⟩) ≤ p₁.val := by
        rw [hp_eq p₁]
        exact Finset.le_sup (f := fun i ↦ FreeProduct.rect (a p₁ i) (b p₁ i)) (Finset.mem_univ i₁)
      have h2 : FreeProduct.rect (aI ⟨p₂, i₂⟩) (bI ⟨p₂, i₂⟩) ≤ p₂.val := by
        rw [hp_eq p₂]
        exact Finset.le_sup (f := fun i ↦ FreeProduct.rect (a p₂ i) (b p₂ i)) (Finset.mem_univ i₂)
      exact hp_disj.mono h1 h2
  have hI_cover : ∀ x : FreeProduct A B, x ≠ ⊥ →
      ∃ α : I, ¬ Disjoint x (FreeProduct.rect (aI α) (bI α)) := fun x hx ↦ by
    obtain ⟨p, hpP, hpx⟩ := hP.2 x hx
    by_contra hno
    push Not at hno
    apply hpx
    have hpeq : p = Finset.univ.sup fun i ↦ FreeProduct.rect (a ⟨p, hpP⟩ i) (b ⟨p, hpP⟩ i) :=
      hp_eq ⟨p, hpP⟩
    rw [hpeq, Finset.disjoint_sup_left]
    intro i _
    exact (hno ⟨⟨p, hpP⟩, i⟩).symm
  have hexF : ∀ U : StoneSpectrum A, ∃ F : Finset I, (∀ α ∈ F, aI α ∈ U) ∧ F.sup bI = ⊤ :=
    finite_ultrafilter_indices_and_cover aI bI hI_hne hI_disj hI_cover
      (hI_card.trans_lt (hlt.trans_le (min_le_left _ _)))
      (hI_card.trans_lt (hlt.trans_le (min_le_right _ _)))
  choose FU hFU_mem hFU_top using hexF
  let d : StoneSpectrum A → A := fun U ↦ (FU U).inf aI
  have hd_mem : ∀ U : StoneSpectrum A, U ∈ StoneSpectrum.basicSet (d U) := fun U ↦ by
    change (FU U).inf aI ∈ U
    have hinf_mem : ∀ s : Finset I, (∀ α ∈ s, aI α ∈ U) → s.inf aI ∈ U := by
      intro s hs; classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.inf_empty] using U.top_mem
      | insert α s _ ih =>
        rw [Finset.inf_insert]
        exact U.inf_mem_iff.mpr ⟨hs α (Finset.mem_insert_self α s),
          ih fun β hβ ↦ hs β (Finset.mem_insert_of_mem hβ)⟩
    exact hinf_mem (FU U) (hFU_mem U)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun U : StoneSpectrum A ↦ StoneSpectrum.basicSet (d U))
    (fun U ↦ StoneSpectrum.isOpen_basicSet (d U))
    (fun U _ ↦ Set.mem_iUnion.mpr ⟨U, hd_mem U⟩)
  classical
  let F : Finset I := T.biUnion FU
  obtain ⟨γ, -, hγF⟩ := Set.infinite_univ.exists_notMem_finset F
  have hγ_ne : FreeProduct.rect (aI γ) (bI γ) ≠ ⊥ :=
    FreeProduct.rect_ne_bot_iff.mpr (hI_hne γ)
  obtain ⟨⟨V, W⟩, hVW⟩ := nonempty_clopensOrderIso_of_ne_bot hγ_ne
  obtain ⟨U, hUT, hVU⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ V))
  have hdV : d U ∈ V := StoneSpectrum.mem_basicSet.mp hVU
  have hW_top : (FU U).sup bI ∈ W := by rw [hFU_top U]; exact W.top_mem
  obtain ⟨α, hαFU, hαW⟩ := StoneSpectrum.finsetSup_mem_iff.mp hW_top
  have hαV : aI α ∈ V := V.mem_of_le (Finset.inf_le hαFU) hdV
  have hVWα : (V, W) ∈ FreeProduct.clopensOrderIso A B (FreeProduct.rect (aI α) (bI α)) := by
    rw [FreeProduct.clopensOrderIso_rect, TopologicalSpace.Clopens.mem_prod,
      StoneSpectrum.mem_basicClopen, StoneSpectrum.mem_basicClopen]
    exact ⟨hαV, hαW⟩
  have hα_ne_γ : α ≠ γ := fun heq ↦ hγF (heq ▸ Finset.mem_biUnion.mpr ⟨U, hUT, hαFU⟩)
  have hinf_mem : (V, W) ∈ FreeProduct.clopensOrderIso A B
      (FreeProduct.rect (aI α) (bI α) ⊓ FreeProduct.rect (aI γ) (bI γ)) := by
    rw [map_inf]
    exact ⟨hVWα, hVW⟩
  rw [disjoint_iff.mp (hI_disj hα_ne_γ), map_bot] at hinf_mem
  exact hinf_mem

/-- **Jardón's lower bound**: for infinite Boolean algebras `A` and `B`,
`min (min (partitionNumber A) (partitionNumber B))
  (max (pseudointersectionNumber A) (pseudointersectionNumber B)) ≤
  partitionNumber (FreeProduct A B)`. -/
public theorem jardon_partitionNumber_freeProduct_lower_bound :
    min (min (partitionNumber A) (partitionNumber B))
        (max (pseudointersectionNumber A) (pseudointersectionNumber B)) ≤
      partitionNumber (FreeProduct A B) := by
  have hleft : min (pseudointersectionNumber A) (partitionNumber B) ≤
      partitionNumber (FreeProduct A B) :=
    min_pseudointersectionNumber_partitionNumber_le_partitionNumber_freeProduct
  have hright : min (pseudointersectionNumber B) (partitionNumber A) ≤
      partitionNumber (FreeProduct A B) := by
    rw [(FreeProduct.comm (A := A) (B := B)).partitionNumber_eq]
    exact min_pseudointersectionNumber_partitionNumber_le_partitionNumber_freeProduct
  have hpA : pseudointersectionNumber A ≤ partitionNumber A :=
    pseudointersectionNumber_le_partitionNumber
  have hpB : pseudointersectionNumber B ≤ partitionNumber B :=
    pseudointersectionNumber_le_partitionNumber
  rcases le_total (pseudointersectionNumber A) (pseudointersectionNumber B) with hAB | hBA
  · calc
      min (min (partitionNumber A) (partitionNumber B))
          (max (pseudointersectionNumber A) (pseudointersectionNumber B))
          = min (min (partitionNumber A) (partitionNumber B)) (pseudointersectionNumber B) := by
            rw [max_eq_right hAB]
      _ = min (partitionNumber A) (min (partitionNumber B) (pseudointersectionNumber B)) :=
            min_assoc _ _ _
      _ = min (partitionNumber A) (pseudointersectionNumber B) := by rw [min_eq_right hpB]
      _ = min (pseudointersectionNumber B) (partitionNumber A) := min_comm _ _
      _ ≤ partitionNumber (FreeProduct A B) := hright
  · calc
      min (min (partitionNumber A) (partitionNumber B))
          (max (pseudointersectionNumber A) (pseudointersectionNumber B))
          = min (min (partitionNumber A) (partitionNumber B)) (pseudointersectionNumber A) := by
            rw [max_eq_left hBA]
      _ = min (min (partitionNumber A) (pseudointersectionNumber A)) (partitionNumber B) := by
            rw [min_right_comm]
      _ = min (pseudointersectionNumber A) (partitionNumber B) := by rw [min_eq_right hpA]
      _ ≤ partitionNumber (FreeProduct A B) := hleft

/-- Any counterexample `(A, B)` to Monk's Problem 8 satisfies
`max (pseudointersectionNumber A) (pseudointersectionNumber B) <
  min (partitionNumber A) (partitionNumber B)`. -/
public theorem max_pseudointersectionNumber_lt_of_partitionNumber_freeProduct_lt
    (h : partitionNumber (FreeProduct A B) < min (partitionNumber A) (partitionNumber B)) :
    max (pseudointersectionNumber A) (pseudointersectionNumber B) <
      min (partitionNumber A) (partitionNumber B) := by
  have hlow := jardon_partitionNumber_freeProduct_lower_bound (A := A) (B := B)
  by_contra hge
  rw [not_lt] at hge
  rw [min_eq_left hge] at hlow
  exact h.not_ge hlow

/-- Necessary cardinal bounds for any counterexample `(A, B)` to Monk's Problem 8:
`max (pseudointersectionNumber A) (pseudointersectionNumber B) <
  min (partitionNumber A) (partitionNumber B)`,
`pseudointersectionNumber A < partitionNumber A`,
`pseudointersectionNumber B < partitionNumber B`,
`ℵ₁ ≤ pseudointersectionNumber A`, `ℵ₁ ≤ pseudointersectionNumber B`, and
`ℵ₁ ≤ partitionNumber (FreeProduct A B)`. -/
public theorem monk_freeProduct_counterexample_bounds
    (h : partitionNumber (FreeProduct A B) < min (partitionNumber A) (partitionNumber B)) :
    max (pseudointersectionNumber A) (pseudointersectionNumber B) <
        min (partitionNumber A) (partitionNumber B) ∧
      pseudointersectionNumber A < partitionNumber A ∧
      pseudointersectionNumber B < partitionNumber B ∧
      ℵ₁ ≤ pseudointersectionNumber A ∧
      ℵ₁ ≤ pseudointersectionNumber B ∧
      ℵ₁ ≤ partitionNumber (FreeProduct A B) := by
  have hmax : max (pseudointersectionNumber A) (pseudointersectionNumber B) <
      min (partitionNumber A) (partitionNumber B) :=
    max_pseudointersectionNumber_lt_of_partitionNumber_freeProduct_lt h
  have hpA_lt : pseudointersectionNumber A < partitionNumber A :=
    (le_max_left _ _).trans_lt (hmax.trans_le (min_le_left _ _))
  have hpB_lt : pseudointersectionNumber B < partitionNumber B :=
    (le_max_right _ _).trans_lt (hmax.trans_le (min_le_right _ _))
  have _ : Infinite (FreeProduct A B) := FreeProduct.infinite_of_left
  have hpA1 : ℵ₁ ≤ pseudointersectionNumber A := by
    by_contra hlt
    rw [not_le, Cardinal.lt_aleph_one_iff] at hlt
    have hpA0 : pseudointersectionNumber A = ℵ₀ :=
      le_antisymm hlt aleph0_le_pseudointersectionNumber
    have haA0 : partitionNumber A = ℵ₀ :=
      partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0.mpr hpA0
    have hcontra : min (partitionNumber A) (partitionNumber B) ≤
        partitionNumber (FreeProduct A B) :=
      (min_le_left _ _).trans (haA0.le.trans aleph0_le_partitionNumber)
    exact h.not_ge hcontra
  have hpB1 : ℵ₁ ≤ pseudointersectionNumber B := by
    by_contra hlt
    rw [not_le, Cardinal.lt_aleph_one_iff] at hlt
    have hpB0 : pseudointersectionNumber B = ℵ₀ :=
      le_antisymm hlt aleph0_le_pseudointersectionNumber
    have haB0 : partitionNumber B = ℵ₀ :=
      partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0.mpr hpB0
    have hcontra : min (partitionNumber A) (partitionNumber B) ≤
        partitionNumber (FreeProduct A B) :=
      (min_le_right _ _).trans (haB0.le.trans aleph0_le_partitionNumber)
    exact h.not_ge hcontra
  have hprod1 : ℵ₁ ≤ partitionNumber (FreeProduct A B) := by
    have haA1 : ℵ₁ ≤ partitionNumber A := hpA1.trans hpA_lt.le
    have haB1 : ℵ₁ ≤ partitionNumber B := hpB1.trans hpB_lt.le
    exact (le_min (le_min haA1 haB1) (hpA1.trans (le_max_left _ _))).trans
      jardon_partitionNumber_freeProduct_lower_bound
  exact ⟨hmax, hpA_lt, hpB_lt, hpA1, hpB1, hprod1⟩

end JardonLowerBound

/-! ### Examples and sharpness of atomlessness hypotheses -/

section Examples

/-- `pseudointersectionNumber
  (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀`. -/
public theorem pseudointersectionNumber_freeProduct_freeBooleanAlgebra_nat :
    pseudointersectionNumber (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀ := by
  rw [pseudointersectionNumber_freeProduct_eq_min,
    pseudointersectionNumber_freeBooleanAlgebra_nat, min_self]

/-- `splittingNumber (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀`. -/
public theorem splittingNumber_freeProduct_freeBooleanAlgebra_nat :
    splittingNumber (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀ := by
  rw [splittingNumber_freeProduct_eq_min, splittingNumber_freeBooleanAlgebra_nat, min_self]

/-- `partitionNumber (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀`. -/
public theorem partitionNumber_freeProduct_freeBooleanAlgebra_nat :
    partitionNumber (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀ := by
  have _ : Infinite (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) :=
    FreeProduct.infinite_of_left
  refine le_antisymm ?_ aleph0_le_partitionNumber
  exact partitionNumber_freeProduct_le_min.trans
    (by rw [partitionNumber_freeBooleanAlgebra_nat, min_self])

/-- Monk's Problem 8 equality holds on `FreeBooleanAlgebra ℕ`. -/
public theorem partitionNumber_freeProduct_freeBooleanAlgebra_nat_eq_min :
    partitionNumber (FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)) =
      min (partitionNumber (FreeBooleanAlgebra ℕ)) (partitionNumber (FreeBooleanAlgebra ℕ)) := by
  rw [partitionNumber_freeProduct_freeBooleanAlgebra_nat,
    partitionNumber_freeBooleanAlgebra_nat, min_self]

/-- `FreeProduct (Set ℕ) (Set ℕ)` is not atomless. -/
public theorem not_isAtomless_freeProduct_set_nat :
    ¬ IsAtomless (FreeProduct (Set ℕ) (Set ℕ)) := by
  intro h
  let a₀ : FreeProduct (Set ℕ) (Set ℕ) := FreeProduct.rect ({0} : Set ℕ) ({0} : Set ℕ)
  have ha₀ : ⊥ < a₀ := bot_lt_iff_ne_bot.mpr
    (FreeProduct.rect_ne_bot_iff.mpr
      ⟨(Set.singleton_nonempty 0).ne_empty, (Set.singleton_nonempty 0).ne_empty⟩)
  obtain ⟨c, hc0, hca⟩ := h.exists_lt_lt a₀ ha₀
  obtain ⟨u, v, hu, hv, huc⟩ := FreeProduct.exists_rect_le_of_ne_bot hc0.ne'
  have hua : FreeProduct.rect u v ≤ a₀ := huc.trans hca.le
  rcases FreeProduct.rect_le_rect_iff.mp hua with hu0 | hv0 | ⟨hu_sub, hv_sub⟩
  · exact hu hu0
  · exact hv hv0
  · have hu_eq : u = ({0} : Set ℕ) :=
      Set.Subset.antisymm hu_sub (Set.singleton_subset_iff.mpr <| by
        obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hu
        exact (Set.mem_singleton_iff.mp (hu_sub hx)) ▸ hx)
    have hv_eq : v = ({0} : Set ℕ) :=
      Set.Subset.antisymm hv_sub (Set.singleton_subset_iff.mpr <| by
        obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hv
        exact (Set.mem_singleton_iff.mp (hv_sub hy)) ▸ hy)
    have ha_le_c : a₀ ≤ c := calc
      a₀ = FreeProduct.rect u v := by rw [hu_eq, hv_eq]
      _ ≤ c := huc
    exact hca.not_ge ha_le_c

/-- `splittingNumber (FreeProduct (Set ℕ) (Set ℕ)) = 0`, showing that `[IsAtomless]` cannot be
omitted for free-product splitting numbers. -/
public theorem splittingNumber_freeProduct_set_nat_eq_zero :
    splittingNumber (FreeProduct (Set ℕ) (Set ℕ)) = 0 :=
  splittingNumber_eq_zero_of_not_isAtomless not_isAtomless_freeProduct_set_nat

/-- Dropping `[IsAtomless]` on one factor fails
`splittingNumber (FreeProduct A B) = min (splittingNumber A) (splittingNumber B)`. -/
public theorem splittingNumber_freeProduct_set_nat_freeBooleanAlgebra_nat_ne_min :
    splittingNumber (FreeProduct (Set ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀ ∧
      splittingNumber (FreeProduct (Set ℕ) (FreeBooleanAlgebra ℕ)) ≠
        min (splittingNumber (Set ℕ)) (splittingNumber (FreeBooleanAlgebra ℕ)) := by
  have _ : Nontrivial (FreeProduct (Set ℕ) (FreeBooleanAlgebra ℕ)) :=
    FreeProduct.instNontrivial
  have _ : IsAtomless (FreeProduct (Set ℕ) (FreeBooleanAlgebra ℕ)) :=
    FreeProduct.isAtomless_of_right
  have heq : splittingNumber (FreeProduct (Set ℕ) (FreeBooleanAlgebra ℕ)) = ℵ₀ := by
    refine le_antisymm ?_ aleph0_le_splittingNumber
    exact splittingNumber_freeProduct_le_right.trans_eq splittingNumber_freeBooleanAlgebra_nat
  refine ⟨heq, ?_⟩
  rw [heq, splittingNumber_set_nat_eq_zero, splittingNumber_freeBooleanAlgebra_nat,
    min_eq_left zero_le]
  exact Cardinal.aleph0_ne_zero

end Examples

end BooleanAlgebra
