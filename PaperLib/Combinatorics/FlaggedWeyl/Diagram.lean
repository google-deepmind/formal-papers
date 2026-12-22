module

public import PaperLib.Combinatorics.KeyPolynomial.Kohnert
public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import PaperLib.Combinatorics.Matroid.Positroid.BoundedAffine
public import PaperLib.GroupTheory.Perm.Bruhat

/-!
# Grid Diagrams, Gale Order, Lower Schubert Matroids, and Bounding Polynomials

Combinatorial and algebraic infrastructure for $n \times n$ grid diagrams, componentwise Gale
order, lower Schubert matroids, Rothe and skyline diagrams, and the diagram bounding polynomials
$\mathrm{Min}_D$ and $\mathrm{Max}_D$.

## Main declarations

- **Gale order (`Finset`)**: `Finset.galeLe_iff_card_filter_le_mem`,
  `Finset.instDecidableRelGaleLe`, `Finset.galeLe_empty_iff`, `Finset.empty_galeLe_iff`,
  `Finset.galeLe_singleton_iff`, `Finset.galeLe_image_rev_iff`,
  `Finset.subset_of_isLowerSet_of_galeLe`, `Finset.eq_of_isLowerSet_of_galeLe`,
  `Finset.galeLe_sdiff_of_isLowerSet_of_galeLe`, `Finset.galeLe_sdiff_iff_of_subset`.
- **Lower Schubert matroids (`Matroid`)**: `Matroid.lowerSchubert_exchangeProperty`,
  `Matroid.lowerSchubertMatroid`, `Matroid.lowerSchubertMatroid_ground`,
  `Matroid.lowerSchubertMatroid_isBase_coe_iff`, `Matroid.lowerSchubertMatroid_isBase_self`,
  `Matroid.lowerSchubertMatroid_rank`, `Matroid.basisGenPoly_lowerSchubertMatroid`.
- **Initial prefix and reduced column (`FlaggedWeyl`)**: `FlaggedWeyl.initialPrefixFinset`,
  `FlaggedWeyl.reducedColumn`, `FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset`,
  `FlaggedWeyl.disjoint_initialPrefixFinset_reducedColumn`,
  `FlaggedWeyl.initialPrefixFinset_union_reducedColumn`,
  `FlaggedWeyl.isLowerSet_initialPrefixFinset`,
  `FlaggedWeyl.lt_of_mem_initialPrefixFinset_of_mem_reducedColumn`,
  `FlaggedWeyl.exists_notMem_and_forall_lt_mem_of_mem_reducedColumn`,
  `FlaggedWeyl.initialPrefixFinset_subset_of_galeLe`,
  `FlaggedWeyl.galeLe_sdiff_initialPrefixFinset_iff`,
  `FlaggedWeyl.galeLe_iff_subset_and_galeLe_reducedColumn`.
- **Diagrams (`FlaggedWeyl`)**: `FlaggedWeyl.GridDiagram`, `FlaggedWeyl.GridDiagram.Le`,
  `FlaggedWeyl.galeSubdiagrams`,
  `FlaggedWeyl.gridDiagram_le_iff_forall_isBase_lowerSchubertMatroid`,
  `FlaggedWeyl.rotheDiagram`, `FlaggedWeyl.mem_rotheDiagram_iff_not_hook`,
  `FlaggedWeyl.rotheDiagram_revPerm_apply`, `FlaggedWeyl.galeSubdiagrams_rotheDiagram_revPerm`,
  `FlaggedWeyl.skylineGrid`, `FlaggedWeyl.skylineGrid_anti`,
  `FlaggedWeyl.mem_skylineGrid_iff_mem_keySkylineDiagram`, `FlaggedWeyl.skylineGridSize`,
  `FlaggedWeyl.padComposition`, `FlaggedWeyl.fullSkylineGrid`,
  `FlaggedWeyl.galeSubdiagrams_skylineGrid_of_antitone`,
  `FlaggedWeyl.galeSubdiagrams_fullSkylineGrid_of_antitone`.
- **Monomials, coefficient order, and bounding polynomials**: `FlaggedWeyl.diagramRowWeight`,
  `FlaggedWeyl.diagramMonomial`, `FlaggedWeyl.diagramMonomial_eq_monomial_diagramRowWeight`,
  `MvPolynomial.CoeffLe`, `FlaggedWeyl.minPoly`, `FlaggedWeyl.maxPoly`, `FlaggedWeyl.coeff_minPoly`,
  `FlaggedWeyl.coeff_maxPoly`, `FlaggedWeyl.minPoly_coeffLe_maxPoly`,
  `FlaggedWeyl.maxPoly_isHomogeneous`, `FlaggedWeyl.maxPoly_eq_prod_columnSum`,
  `FlaggedWeyl.map_maxPoly_eq_prod_basisGenPoly`, `FlaggedWeyl.maxPoly_eq_prod_basisGenPoly`.
-/

@[expose] public section

/-! ### Section 1: Gale Order Additions on `Finset` -/

namespace Finset

section GaleOrderAdditions

variable {α : Type*} [LinearOrder α]

/-- Finite threshold-count characterization of `Finset.GaleLe`: it suffices to verify the
lower-threshold inequality at elements of `B`. -/
theorem galeLe_iff_card_filter_le_mem (A B : Finset α) :
    A.GaleLe B ↔ A.card = B.card ∧ ∀ x ∈ B, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card := by
  rw [galeLe_iff_card_filter_le]
  refine and_congr_right fun _ ↦ ⟨fun h x _ ↦ h x, fun h y ↦ ?_⟩
  by_cases hne : (B.filter (· ≤ y)).Nonempty
  · let x := (B.filter (· ≤ y)).max' hne
    have hx_flt : x ∈ B.filter (· ≤ y) := max'_mem _ hne
    obtain ⟨hxB, hxy⟩ := mem_filter.mp hx_flt
    have hB_eq : B.filter (· ≤ y) = B.filter (· ≤ x) := by
      ext z; simp only [mem_filter]
      exact ⟨fun ⟨hzB, hzy⟩ ↦ ⟨hzB, le_max' _ z (mem_filter.mpr ⟨hzB, hzy⟩)⟩,
        fun ⟨hzB, hzx⟩ ↦ ⟨hzB, hzx.trans hxy⟩⟩
    have hA_sub : A.filter (· ≤ x) ⊆ A.filter (· ≤ y) := fun z hz ↦ by
      simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
    rw [hB_eq]; exact (h x hxB).trans (card_le_card hA_sub)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

/-- Computable decidability of `Finset.GaleLe` on any linear order. -/
instance instDecidableRelGaleLe : DecidableRel (Finset.GaleLe (α := α)) := fun A B ↦
  decidable_of_iff
    (A.card = B.card ∧ ∀ x ∈ B, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card)
    (galeLe_iff_card_filter_le_mem A B).symm

@[simp]
theorem galeLe_empty_iff {A : Finset α} : A.GaleLe ∅ ↔ A = ∅ :=
  ⟨fun h ↦ card_eq_zero.mp h.card_eq, fun h ↦ h ▸ GaleLe.refl ∅⟩

@[simp]
theorem empty_galeLe_iff {B : Finset α} : (∅ : Finset α).GaleLe B ↔ B = ∅ :=
  ⟨fun h ↦ card_eq_zero.mp h.card_eq.symm, fun h ↦ h ▸ GaleLe.refl ∅⟩

@[simp]
theorem galeLe_singleton_iff {a b : α} : ({a} : Finset α).GaleLe {b} ↔ a ≤ b := by
  rw [galeLe_iff_card_filter_le_mem]
  simp only [card_singleton, true_and, mem_singleton, forall_eq, filter_singleton, le_refl,
    ↓reduceIte]
  split_ifs with hab <;> simp [hab]

/-- Order-reversal duality for Gale order on `Finset (Fin n)`:
$\mathrm{rev}(D) \le_{\mathrm{Gale}} \mathrm{rev}(C) \iff C \le_{\mathrm{Gale}} D$. -/
theorem galeLe_image_rev_iff {n : ℕ} (C D : Finset (Fin n)) :
    (D.image Fin.rev).GaleLe (C.image Fin.rev) ↔ C.GaleLe D := by
  have hflt : ∀ (S : Finset (Fin n)) (x : Fin n),
      ((S.image Fin.rev).filter (· ≤ x)).card = (S.filter (x.rev ≤ ·)).card := fun S x ↦ by
    rw [filter_image, card_image_of_injective _ Fin.rev_injective]
    congr 1; ext a; simp only [mem_filter]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr h,
        fun h ↦ by simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr h⟩
  rw [galeLe_iff_card_filter_le, galeLe_iff_card_filter_ge,
    card_image_of_injective D Fin.rev_injective, card_image_of_injective C Fin.rev_injective,
    eq_comm]
  refine and_congr_right fun _ ↦ ?_
  simp_rw [hflt]
  exact ⟨fun h y ↦ by simpa only [Fin.rev_rev] using h y.rev, fun h x ↦ h x.rev⟩

/-- If `P ⊆ D` is downward-closed in `α` and `C.GaleLe D`, then `P ⊆ C`. -/
theorem subset_of_isLowerSet_of_galeLe {P C D : Finset α} (hP : IsLowerSet (P : Set α))
    (hPD : P ⊆ D) (hCD : C.GaleLe D) : P ⊆ C := by
  intro x hxP
  have hsub : C.filter (· ≤ x) ⊆ D.filter (· ≤ x) := fun y hy ↦ by
    obtain ⟨_, hyx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hPD (hP hyx hxP), hyx⟩
  have heq : C.filter (· ≤ x) = D.filter (· ≤ x) :=
    eq_of_subset_of_card_le hsub (((galeLe_iff_card_filter_le C D).mp hCD).2 x)
  have hxD : x ∈ D.filter (· ≤ x) := mem_filter.mpr ⟨hPD hxP, le_rfl⟩
  exact (mem_filter.mp (heq ▸ hxD)).1

/-- A downward-closed finset is the unique element below itself in Gale order. -/
theorem eq_of_isLowerSet_of_galeLe {C D : Finset α} (hD : IsLowerSet (D : Set α))
    (hCD : C.GaleLe D) : C = D :=
  (eq_of_subset_of_card_le (subset_of_isLowerSet_of_galeLe hD Subset.rfl hCD) hCD.card_eq.le).symm

/-- Removing a common subset `P ⊆ C, D` preserves and reflects Gale order. -/
theorem galeLe_sdiff_iff_of_subset {P C D : Finset α} (hPC : P ⊆ C) (hPD : P ⊆ D) :
    (C \ P).GaleLe (D \ P) ↔ C.GaleLe D := by
  have hflt : ∀ (S : Finset α) (_ : P ⊆ S) (x : α),
      ((S \ P).filter (· ≤ x)).card + (P.filter (· ≤ x)).card = (S.filter (· ≤ x)).card :=
    fun S hPS x ↦ by
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_left),
        ← filter_union, sdiff_union_of_subset hPS]
  rw [galeLe_iff_card_filter_le, galeLe_iff_card_filter_le,
    card_sdiff_of_subset hPC, card_sdiff_of_subset hPD]
  have hleC : P.card ≤ C.card := card_le_card hPC
  have hleD : P.card ≤ D.card := card_le_card hPD
  constructor <;> rintro ⟨hcard, hle⟩ <;> refine ⟨by omega, fun x ↦ ?_⟩ <;>
    have h1 := hflt C hPC x <;> have h2 := hflt D hPD x <;> have h3 := hle x <;> omega

/-- If `P ⊆ D` is downward-closed and `C.GaleLe D`, then `(C \ P).GaleLe (D \ P)`. -/
theorem galeLe_sdiff_of_isLowerSet_of_galeLe {P C D : Finset α} (hP : IsLowerSet (P : Set α))
    (hPD : P ⊆ D) (hCD : C.GaleLe D) : (C \ P).GaleLe (D \ P) :=
  (galeLe_sdiff_iff_of_subset (subset_of_isLowerSet_of_galeLe hP hPD hCD) hPD).mpr hCD

end GaleOrderAdditions

end Finset

/-! ### Section 2: Lower Schubert Matroids -/

namespace Matroid

section LowerSchubertMatroid

/-- The lower Gale-dominance family `{C : Finset (Fin n) | C.GaleLe D}` satisfies the matroid
basis exchange property, obtained by transporting `PaperLib.Matroid.schubert_exchangeProperty`
through `Fin.rev`. -/
theorem lowerSchubert_exchangeProperty {n : ℕ} (D : Finset (Fin n)) :
    ExchangeProperty fun B : Set (Fin n) ↦
      ∃ Bf : Finset (Fin n), (Bf : Set (Fin n)) = B ∧ Bf.GaleLe D := by
  rintro B₁ B₂ ⟨Bf₁, rfl, h₁⟩ ⟨Bf₂, rfl, h₂⟩ x ⟨hx₁, hx₂⟩
  have hrev₁ := (Finset.galeLe_image_rev_iff Bf₁ D).mpr h₁
  have hrev₂ := (Finset.galeLe_image_rev_iff Bf₂ D).mpr h₂
  have hx_rev : x.rev ∈ (Bf₁.image Fin.rev : Set (Fin n)) \ (Bf₂.image Fin.rev : Set (Fin n)) := by
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem Fin.rev hx₁), fun h ↦ ?_⟩
    obtain ⟨z, hz₂, hz⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
    exact hx₂ (Fin.rev_injective hz ▸ hz₂)
  obtain ⟨y', ⟨hy'₂, hy'₁⟩, Bf', hBf'_eq, hBf'_gale⟩ :=
    PaperLib.Matroid.schubert_exchangeProperty (D.image Fin.rev) (Bf₁.image Fin.rev : Set (Fin n))
      (Bf₂.image Fin.rev : Set (Fin n))
      ⟨Bf₁.image Fin.rev, rfl, hrev₁⟩ ⟨Bf₂.image Fin.rev, rfl, hrev₂⟩ x.rev hx_rev
  let y : Fin n := y'.rev
  have hy₂ : y ∈ (Bf₂ : Set (Fin n)) := by
    obtain ⟨z, hz₂, hz⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy'₂)
    exact (show z = y by dsimp only [y]; rw [← hz, Fin.rev_rev]) ▸ hz₂
  have hy₁ : y ∉ (Bf₁ : Set (Fin n)) := fun h ↦
    hy'₁ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, h, Fin.rev_rev y'⟩))
  refine ⟨y, ⟨hy₂, hy₁⟩, Bf'.image Fin.rev, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_coe, Finset.mem_image, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hBf'_eq ▸ Finset.mem_coe.mpr hw with rfl | ⟨hw₁, hwx⟩
      · exact Or.inl rfl
      · obtain ⟨u, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
        refine Or.inr ⟨by simpa only [Fin.rev_rev] using hu₁, fun hux ↦ hwx ?_⟩
        exact Set.mem_singleton_iff.mpr (by simpa only [Fin.rev_rev] using congrArg Fin.rev hux)
    · rintro (rfl | ⟨hz₁, hzx⟩)
      · exact ⟨y', Finset.mem_coe.mp (hBf'_eq.symm ▸ Set.mem_insert y' _), rfl⟩
      · refine ⟨z.rev, Finset.mem_coe.mp (hBf'_eq.symm ▸ Or.inr
          ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem Fin.rev hz₁),
            fun h ↦ hzx (Fin.rev_injective h)⟩), Fin.rev_rev z⟩
  · rw [← Finset.galeLe_image_rev_iff]
    have hinv : (Bf'.image Fin.rev).image Fin.rev = Bf' := by
      ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        simpa only [Fin.rev_rev] using hu
      · exact fun hz ↦ ⟨z.rev, ⟨z, hz, rfl⟩, Fin.rev_rev z⟩
    rwa [hinv]

/-- The **lower Schubert matroid** on `Fin n` associated to an upper threshold set
`D : Finset (Fin n)`: its ground set is `Set.univ` and its bases are the subsets
`C : Finset (Fin n)` satisfying `C.GaleLe D`. -/
def lowerSchubertMatroid {n : ℕ} (D : Finset (Fin n)) : Matroid (Fin n) :=
  Matroid.ofIsBaseOfFinite (Set.finite_univ : (Set.univ : Set (Fin n)).Finite)
    (fun B ↦ ∃ Bf : Finset (Fin n), (Bf : Set (Fin n)) = B ∧ Bf.GaleLe D)
    ⟨(D : Set (Fin n)), D, rfl, Finset.GaleLe.refl D⟩
    (lowerSchubert_exchangeProperty D)
    (fun _ _ ↦ Set.subset_univ _)

/-- The ground set of `Matroid.lowerSchubertMatroid D` is `Set.univ`. -/
@[simp, grind =]
theorem lowerSchubertMatroid_ground {n : ℕ} (D : Finset (Fin n)) :
    (lowerSchubertMatroid D).E = Set.univ := rfl

/-- A finite set `C : Finset (Fin n)` is a base of `Matroid.lowerSchubertMatroid D` iff
`C.GaleLe D`. -/
@[simp, grind =]
theorem lowerSchubertMatroid_isBase_coe_iff {n : ℕ} (D C : Finset (Fin n)) :
    (lowerSchubertMatroid D).IsBase (C : Set (Fin n)) ↔ C.GaleLe D := by
  change (∃ Bf : Finset (Fin n), (Bf : Set (Fin n)) = (C : Set (Fin n)) ∧ Bf.GaleLe D) ↔
    C.GaleLe D
  exact ⟨fun ⟨Bf, hBf, hD⟩ ↦ Finset.coe_injective hBf ▸ hD, fun hD ↦ ⟨C, rfl, hD⟩⟩

/-- `D` itself is a base of `Matroid.lowerSchubertMatroid D`. -/
theorem lowerSchubertMatroid_isBase_self {n : ℕ} (D : Finset (Fin n)) :
    (lowerSchubertMatroid D).IsBase (D : Set (Fin n)) :=
  (lowerSchubertMatroid_isBase_coe_iff D D).mpr (Finset.GaleLe.refl D)

/-- The rank of `Matroid.lowerSchubertMatroid D` equals `D.card`. -/
@[simp]
theorem lowerSchubertMatroid_rank {n : ℕ} (D : Finset (Fin n)) :
    (lowerSchubertMatroid D).rank = D.card := by
  have hnc := (lowerSchubertMatroid_isBase_self D).ncard_eq_rank
  rw [Set.ncard_coe_finset] at hnc
  exact hnc.symm

/-- Explicit finset-sum formula for the basis-generating polynomial of `lowerSchubertMatroid D`. -/
theorem basisGenPoly_lowerSchubertMatroid {n : ℕ} (R : Type*) [CommSemiring R]
    (D : Finset (Fin n)) :
    (lowerSchubertMatroid D).basisGenPoly R =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe D),
        ∏ i ∈ C, (MvPolynomial.X i : MvPolynomial (Fin n) R) := by
  classical
  have _ : Fintype {B : Set (Fin n) // (lowerSchubertMatroid D).IsBase B} := Fintype.ofFinite _
  rw [basisGenPoly_def, finsum_eq_sum_of_fintype]
  symm
  refine Finset.sum_bij
    (fun C hC ↦ ⟨(C : Set (Fin n)), (lowerSchubertMatroid_isBase_coe_iff D C).mpr
      (Finset.mem_filter.mp hC).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.coe_injective (congrArg Subtype.val h))
    (fun B _ ↦ ?_)
    (fun C _ ↦ ?_)
  · let Cf : Finset (Fin n) := (Set.toFinite B.val).toFinset
    have hCf : (Cf : Set (Fin n)) = B.val := Set.Finite.coe_toFinset _
    exact ⟨Cf, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (lowerSchubertMatroid_isBase_coe_iff D Cf).mp (hCf ▸ B.property)⟩, Subtype.ext hCf⟩
  · rw [finprod_mem_eq_finite_toFinset_prod _ (Finset.finite_toSet C)]
    congr 1; ext x; simp

end LowerSchubertMatroid

end Matroid

/-! ### Section 3: Initial Prefix and Reduced Column -/

namespace FlaggedWeyl

section InitialPrefix

variable {n : ℕ}

/-- The maximal downward-closed initial prefix of a column `S : Finset (Fin n)`:
those `i : Fin n` such that every `k ≤ i` belongs to `S`. -/
def initialPrefixFinset (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ k ≤ i, k ∈ S

theorem initialPrefixFinset_def (S : Finset (Fin n)) :
    initialPrefixFinset S = Finset.univ.filter fun i ↦ ∀ k ≤ i, k ∈ S := rfl

@[simp, grind =]
theorem mem_initialPrefixFinset_iff {S : Finset (Fin n)} {i : Fin n} :
    i ∈ initialPrefixFinset S ↔ ∀ k ≤ i, k ∈ S := by
  simp [initialPrefixFinset]

/-- The reduced column of `S : Finset (Fin n)`: those elements `i ∈ S` strictly above at least one
missing element `k ∉ S`. -/
def reducedColumn (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun i ↦ ∃ k < i, k ∉ S

theorem reducedColumn_def (S : Finset (Fin n)) :
    reducedColumn S = S.filter fun i ↦ ∃ k < i, k ∉ S := rfl

@[simp, grind =]
theorem mem_reducedColumn_iff {S : Finset (Fin n)} {i : Fin n} :
    i ∈ reducedColumn S ↔ i ∈ S ∧ ∃ k < i, k ∉ S := by
  simp [reducedColumn]

/-- The initial prefix of `S` is a subset of `S`. -/
theorem initialPrefixFinset_subset (S : Finset (Fin n)) : initialPrefixFinset S ⊆ S :=
  fun i hi ↦ (mem_initialPrefixFinset_iff.mp hi) i le_rfl

/-- The reduced column of `S` equals `S \ initialPrefixFinset S`. -/
theorem reducedColumn_eq_sdiff_initialPrefixFinset (S : Finset (Fin n)) :
    reducedColumn S = S \ initialPrefixFinset S := by
  ext i
  simp only [mem_reducedColumn_iff, Finset.mem_sdiff, mem_initialPrefixFinset_iff, not_forall]
  exact and_congr_right fun hiS ↦
    ⟨fun ⟨k, hki, hkS⟩ ↦ ⟨k, hki.le, hkS⟩,
      fun ⟨k, hki, hkS⟩ ↦ ⟨k, lt_of_le_of_ne hki (fun h ↦ hkS (h ▸ hiS)), hkS⟩⟩

/-- The initial prefix and reduced column of `S` are disjoint. -/
theorem disjoint_initialPrefixFinset_reducedColumn (S : Finset (Fin n)) :
    Disjoint (initialPrefixFinset S) (reducedColumn S) := by
  rw [reducedColumn_eq_sdiff_initialPrefixFinset]
  exact Finset.disjoint_sdiff

/-- The initial prefix and reduced column of `S` partition `S`. -/
theorem initialPrefixFinset_union_reducedColumn (S : Finset (Fin n)) :
    initialPrefixFinset S ∪ reducedColumn S = S := by
  rw [reducedColumn_eq_sdiff_initialPrefixFinset,
    Finset.union_sdiff_of_subset (initialPrefixFinset_subset S)]

/-- The initial prefix `initialPrefixFinset S` is downward-closed in `Fin n`. -/
theorem isLowerSet_initialPrefixFinset (S : Finset (Fin n)) :
    IsLowerSet (initialPrefixFinset S : Set (Fin n)) := fun _ _ hab hb ↦ by
  rw [Finset.mem_coe, mem_initialPrefixFinset_iff] at hb ⊢
  exact fun k hka ↦ hb k (hka.trans hab)

/-- Every element of `initialPrefixFinset S` is strictly less than every element of
`reducedColumn S`. -/
theorem lt_of_mem_initialPrefixFinset_of_mem_reducedColumn {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ initialPrefixFinset S) (hb : b ∈ reducedColumn S) : a < b := by
  by_contra hle; push Not at hle
  obtain ⟨_, k, hkb, hkS⟩ := mem_reducedColumn_iff.mp hb
  exact hkS ((mem_initialPrefixFinset_iff.mp ha) k (hkb.le.trans hle))

/-- Any element `i ∈ reducedColumn S` lies strictly above the least element `k ∉ S`. -/
theorem exists_notMem_and_forall_lt_mem_of_mem_reducedColumn {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ reducedColumn S) :
    ∃ k < i, k ∉ S ∧ ∀ m < k, m ∈ S := by
  let missing : Finset (Fin n) := Finset.univ.filter fun k ↦ k < i ∧ k ∉ S
  have hne : missing.Nonempty := by
    obtain ⟨_, k, hki, hkS⟩ := mem_reducedColumn_iff.mp hi
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hkS⟩⟩
  let k := missing.min' hne
  obtain ⟨hki, hkS⟩ := (Finset.mem_filter.mp (Finset.min'_mem missing hne)).2
  refine ⟨k, hki, hkS, fun m hmk ↦ ?_⟩
  by_contra hmS
  exact not_le_of_gt hmk (Finset.min'_le missing m
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk.trans hki, hmS⟩))

/-- If `C.GaleLe D`, then `C` contains the initial prefix of `D`. -/
theorem initialPrefixFinset_subset_of_galeLe {C D : Finset (Fin n)} (hCD : C.GaleLe D) :
    initialPrefixFinset D ⊆ C :=
  Finset.subset_of_isLowerSet_of_galeLe (isLowerSet_initialPrefixFinset D)
    (initialPrefixFinset_subset D) hCD

/-- Given `initialPrefixFinset D ⊆ C`, removing `initialPrefixFinset D` from both `C` and `D`
preserves and reflects Gale order. -/
theorem galeLe_sdiff_initialPrefixFinset_iff {C D : Finset (Fin n)}
    (hsub : initialPrefixFinset D ⊆ C) :
    (C \ initialPrefixFinset D).GaleLe (D \ initialPrefixFinset D) ↔ C.GaleLe D :=
  Finset.galeLe_sdiff_iff_of_subset hsub (initialPrefixFinset_subset D)

/-- Full reduction of `C.GaleLe D` to containing `initialPrefixFinset D` together with Gale
dominance on the reduced column. -/
theorem galeLe_iff_subset_and_galeLe_reducedColumn {C D : Finset (Fin n)} :
    C.GaleLe D ↔
      initialPrefixFinset D ⊆ C ∧ (C \ initialPrefixFinset D).GaleLe (reducedColumn D) := by
  rw [reducedColumn_eq_sdiff_initialPrefixFinset]
  exact ⟨fun h ↦ let hsub := initialPrefixFinset_subset_of_galeLe h
      ⟨hsub, (galeLe_sdiff_initialPrefixFinset_iff hsub).mpr h⟩,
    fun ⟨hsub, hg⟩ ↦ (galeLe_sdiff_initialPrefixFinset_iff hsub).mp hg⟩

end InitialPrefix

/-! ### Section 4: Grid Diagrams, Rothe Diagrams, and Skyline Diagrams -/

section GridDiagrams

/-- An $n \times n$ **grid diagram**, represented column-by-column as a family of row subsets
`D j : Finset (Fin n)` for `j : Fin n`. -/
abbrev GridDiagram (n : ℕ) := Fin n → Finset (Fin n)

/-- Componentwise Gale order on $n \times n$ grid diagrams: `C.Le D` iff `(C j).GaleLe (D j)`
for every column `j : Fin n`. -/
def GridDiagram.Le {n : ℕ} (C D : GridDiagram n) : Prop :=
  ∀ j : Fin n, (C j).GaleLe (D j)

theorem GridDiagram.le_iff {n : ℕ} (C D : GridDiagram n) :
    C.Le D ↔ ∀ j : Fin n, (C j).GaleLe (D j) := Iff.rfl

/-- Computable decidability of `GridDiagram.Le`. -/
instance GridDiagram.instDecidableRelLe {n : ℕ} : DecidableRel (GridDiagram.Le (n := n)) :=
  fun C D ↦ inferInstanceAs (Decidable (∀ j : Fin n, (C j).GaleLe (D j)))

@[refl]
theorem GridDiagram.Le.refl {n : ℕ} (D : GridDiagram n) : D.Le D :=
  fun _ ↦ Finset.GaleLe.refl _

@[trans]
theorem GridDiagram.Le.trans {n : ℕ} {C D E : GridDiagram n} (hCD : C.Le D) (hDE : D.Le E) :
    C.Le E :=
  fun j ↦ (hCD j).trans (hDE j)

theorem GridDiagram.Le.antisymm {n : ℕ} {C D : GridDiagram n} (hCD : C.Le D) (hDC : D.Le C) :
    C = D :=
  funext fun j ↦ (hCD j).antisymm (hDC j)

/-- Positive non-vacuity witness for `GridDiagram.Le` on `Fin 2`. -/
theorem gridDiagram_le_finTwo_witness :
    GridDiagram.Le (![({0} : Finset (Fin 2)), ∅] : GridDiagram 2) ![{1}, ∅] := fun j ↦ by
  fin_cases j
  · exact Finset.galeLe_singleton_iff.mpr (by decide)
  · exact Finset.GaleLe.refl ∅

/-- Negative non-tautology witness for `GridDiagram.Le` on `Fin 2`. -/
theorem not_gridDiagram_le_finTwo_witness :
    ¬ GridDiagram.Le (![({1} : Finset (Fin 2)), ∅] : GridDiagram 2) ![{0}, ∅] := fun h ↦
  absurd (Finset.galeLe_singleton_iff.mp (h 0)) (by decide)

/-- The finite set of all grid diagrams lying weakly below `D` in componentwise Gale order. -/
def galeSubdiagrams {n : ℕ} (D : GridDiagram n) : Finset (GridDiagram n) :=
  Finset.univ.filter fun C ↦ C.Le D

theorem galeSubdiagrams_def {n : ℕ} (D : GridDiagram n) :
    galeSubdiagrams D = Finset.univ.filter fun C ↦ C.Le D := rfl

@[simp, grind =]
theorem mem_galeSubdiagrams_iff {n : ℕ} {C D : GridDiagram n} :
    C ∈ galeSubdiagrams D ↔ C.Le D := by
  simp [galeSubdiagrams]

/-- Every diagram lies in its own Gale subdiagram set. -/
theorem self_mem_galeSubdiagrams {n : ℕ} (D : GridDiagram n) : D ∈ galeSubdiagrams D :=
  mem_galeSubdiagrams_iff.mpr (GridDiagram.Le.refl D)

/-- Componentwise Gale dominance `C.Le D` holds iff every column `C j` is a base of the lower
Schubert matroid `Matroid.lowerSchubertMatroid (D j)`. -/
theorem gridDiagram_le_iff_forall_isBase_lowerSchubertMatroid {n : ℕ} (C D : GridDiagram n) :
    C.Le D ↔ ∀ j : Fin n, (Matroid.lowerSchubertMatroid (D j)).IsBase (C j : Set (Fin n)) := by
  simp only [GridDiagram.le_iff, Matroid.lowerSchubertMatroid_isBase_coe_iff]

/-- The **Rothe diagram** of a permutation `w : Equiv.Perm (Fin n)`: column `j` consists of all
rows `i` with `j < w i` and `i < w.symm j`. -/
def rotheDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) : GridDiagram n :=
  fun j ↦ Finset.univ.filter fun i ↦ j < w i ∧ i < w.symm j

theorem rotheDiagram_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rotheDiagram w = fun j ↦ Finset.univ.filter fun i ↦ j < w i ∧ i < w.symm j := rfl

@[simp, grind =]
theorem mem_rotheDiagram_iff {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n} :
    i ∈ rotheDiagram w j ↔ j < w i ∧ i < w.symm j := by
  simp [rotheDiagram]

/-- Hook-removal characterization of the Rothe diagram: cell `(i, j)` lies in `rotheDiagram w` iff
it does not lie weakly right of or weakly below any permutation dot `(k, w k)`. -/
theorem mem_rotheDiagram_iff_not_hook {n : ℕ} {w : Equiv.Perm (Fin n)} {i j : Fin n} :
    i ∈ rotheDiagram w j ↔ ∀ k : Fin n, ¬ (k = i ∧ w k ≤ j) ∧ ¬ (w k = j ∧ k ≤ i) := by
  rw [mem_rotheDiagram_iff]
  refine ⟨fun ⟨hji, hiw⟩ k ↦ ⟨fun ⟨hki, hwk⟩ ↦ not_lt_of_ge hwk (hki ▸ hji),
      fun ⟨hwk, hki⟩ ↦ not_lt_of_ge ((by rw [← hwk, Equiv.symm_apply_apply] : k = w.symm j) ▸ hki)
        hiw⟩,
    fun h ↦ ⟨lt_of_not_ge fun hle ↦ (h i).1 ⟨rfl, hle⟩,
      lt_of_not_ge fun hle ↦ (h (w.symm j)).2 ⟨Equiv.apply_symm_apply w j, hle⟩⟩⟩

private lemma revPerm_symm_apply {n : ℕ} (j : Fin n) :
    (Fin.revPerm : Equiv.Perm (Fin n)).symm j = j.rev := by
  apply (Fin.revPerm : Equiv.Perm (Fin n)).injective
  rw [Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.rev_rev]

/-- Explicit column formula for the Rothe diagram of the longest permutation `Fin.revPerm`:
column `j` consists of all `i < j.rev`. -/
theorem rotheDiagram_revPerm_apply (n : ℕ) (j : Fin n) :
    rotheDiagram (Fin.revPerm : Equiv.Perm (Fin n)) j =
      Finset.univ.filter fun i : Fin n ↦ i < j.rev := by
  ext i
  simp only [mem_rotheDiagram_iff, Fin.revPerm_apply, revPerm_symm_apply, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hrev : j < i.rev ↔ i < j.rev :=
    ⟨fun h ↦ by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr h,
      fun h ↦ by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr h⟩
  exact ⟨And.right, fun h ↦ ⟨hrev.mpr h, h⟩⟩

/-- Every column of `rotheDiagram Fin.revPerm` is downward-closed in `Fin n`. -/
theorem isLowerSet_rotheDiagram_revPerm (n : ℕ) (j : Fin n) :
    IsLowerSet (rotheDiagram (Fin.revPerm : Equiv.Perm (Fin n)) j : Set (Fin n)) :=
  fun _ _ hab hb ↦ by
    rw [Finset.mem_coe, rotheDiagram_revPerm_apply, Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, hab.trans_lt hb.2⟩

/-- `rotheDiagram Fin.revPerm` is the unique diagram below itself in componentwise Gale order. -/
theorem galeSubdiagrams_rotheDiagram_revPerm (n : ℕ) :
    galeSubdiagrams (rotheDiagram (Fin.revPerm : Equiv.Perm (Fin n))) =
      {rotheDiagram Fin.revPerm} := by
  ext C; simp only [mem_galeSubdiagrams_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun j ↦ Finset.eq_of_isLowerSet_of_galeLe
      (isLowerSet_rotheDiagram_revPerm n j) (h j),
    fun h ↦ h ▸ GridDiagram.Le.refl _⟩

/-- The $n \times n$ **skyline grid diagram** of a weak composition `α : Fin n → ℕ`: column `j`
consists of all rows `i` with `j.val < α i`. -/
def skylineGrid {n : ℕ} (α : Fin n → ℕ) : GridDiagram n :=
  fun j ↦ Finset.univ.filter fun i ↦ j.val < α i

theorem skylineGrid_def {n : ℕ} (α : Fin n → ℕ) :
    skylineGrid α = fun j ↦ Finset.univ.filter fun i ↦ j.val < α i := rfl

@[simp, grind =]
theorem mem_skylineGrid_iff {n : ℕ} {α : Fin n → ℕ} {i j : Fin n} :
    i ∈ skylineGrid α j ↔ j.val < α i := by
  simp [skylineGrid]

/-- Columns of `skylineGrid α` are antitone (nested weakly decreasingly from left to right). -/
theorem skylineGrid_anti {n : ℕ} (α : Fin n → ℕ) : Antitone (skylineGrid α) :=
  fun _ _ hle _ hi ↦ mem_skylineGrid_iff.mpr (lt_of_le_of_lt hle (mem_skylineGrid_iff.mp hi))

/-- Exact bridge between `FlaggedWeyl.skylineGrid` and `KeyPolynomial.skylineDiagram`. -/
theorem mem_skylineGrid_iff_mem_keySkylineDiagram {n : ℕ} {α : Fin n → ℕ} {i j : Fin n} :
    i ∈ skylineGrid α j ↔ (i, j.val) ∈ KeyPolynomial.skylineDiagram α := by
  rw [mem_skylineGrid_iff, KeyPolynomial.mem_skylineDiagram_iff]

/-- Every column of `skylineGrid α` is downward-closed when `α` is weakly decreasing. -/
theorem isLowerSet_skylineGrid_of_antitone {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α) (j : Fin n) :
    IsLowerSet (skylineGrid α j : Set (Fin n)) := fun _ _ hab hb ↦ by
  rw [Finset.mem_coe, mem_skylineGrid_iff] at hb ⊢
  exact lt_of_lt_of_le hb (hα hab)

/-- Partition uniqueness for `skylineGrid`: when `α` is antitone, `skylineGrid α` is the unique
diagram below itself in componentwise Gale order. -/
theorem galeSubdiagrams_skylineGrid_of_antitone {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α) :
    galeSubdiagrams (skylineGrid α) = {skylineGrid α} := by
  ext C; simp only [mem_galeSubdiagrams_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun j ↦ Finset.eq_of_isLowerSet_of_galeLe
      (isLowerSet_skylineGrid_of_antitone hα j) (h j),
    fun h ↦ h ▸ GridDiagram.Le.refl _⟩

/-- The square grid size `max n (Finset.univ.sup α)` large enough to host the full un-truncated
skyline diagram of `α : Fin n → ℕ`. -/
def skylineGridSize {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  max n (Finset.univ.sup α)

theorem skylineGridSize_def {n : ℕ} (α : Fin n → ℕ) :
    skylineGridSize α = max n (Finset.univ.sup α) := rfl

/-- The original length `n` is at most `skylineGridSize α`. -/
theorem le_skylineGridSize_left {n : ℕ} (α : Fin n → ℕ) : n ≤ skylineGridSize α :=
  le_max_left _ _

/-- Every entry `α i` is at most `skylineGridSize α`. -/
theorem apply_le_skylineGridSize {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    α i ≤ skylineGridSize α :=
  (Finset.le_sup (f := α) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- Zero-padding of `α : Fin n → ℕ` to length `skylineGridSize α`. -/
def padComposition {n : ℕ} (α : Fin n → ℕ) : Fin (skylineGridSize α) → ℕ :=
  fun i ↦ if h : i.val < n then α ⟨i.val, h⟩ else 0

theorem padComposition_def {n : ℕ} (α : Fin n → ℕ) :
    padComposition α = fun i ↦ if h : i.val < n then α ⟨i.val, h⟩ else 0 := rfl

@[simp]
theorem padComposition_apply_of_lt {n : ℕ} (α : Fin n → ℕ) {i : Fin (skylineGridSize α)}
    (hi : i.val < n) : padComposition α i = α ⟨i.val, hi⟩ := by
  simp [padComposition, hi]

@[simp]
theorem padComposition_apply_of_ge {n : ℕ} (α : Fin n → ℕ) {i : Fin (skylineGridSize α)}
    (hi : n ≤ i.val) : padComposition α i = 0 := by
  simp [padComposition, not_lt_of_ge hi]

/-- Zero-padding preserves antitonicity of weak compositions. -/
theorem antitone_padComposition_of_antitone {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α) :
    Antitone (padComposition α) := fun i j hij ↦ by
  by_cases hj : j.val < n
  · rw [padComposition_apply_of_lt α (lt_of_le_of_lt hij hj), padComposition_apply_of_lt α hj]
    exact hα (Fin.le_def.mpr hij)
  · rw [padComposition_apply_of_ge α (not_lt.mp hj)]; exact Nat.zero_le _

/-- The un-truncated square skyline grid diagram of `α : Fin n → ℕ`, obtained by zero-padding `α`
to `skylineGridSize α`. -/
def fullSkylineGrid {n : ℕ} (α : Fin n → ℕ) : GridDiagram (skylineGridSize α) :=
  skylineGrid (padComposition α)

theorem fullSkylineGrid_def {n : ℕ} (α : Fin n → ℕ) :
    fullSkylineGrid α = skylineGrid (padComposition α) := rfl

@[simp, grind =]
theorem mem_fullSkylineGrid_iff {n : ℕ} {α : Fin n → ℕ} {i j : Fin (skylineGridSize α)} :
    i ∈ fullSkylineGrid α j ↔ ∃ hi : i.val < n, j.val < α ⟨i.val, hi⟩ := by
  rw [fullSkylineGrid_def, mem_skylineGrid_iff]
  by_cases hi : i.val < n
  · simp [hi]
  · simp [padComposition_apply_of_ge α (not_lt.mp hi), hi]

/-- Partition uniqueness for `fullSkylineGrid`: when `α` is antitone, `fullSkylineGrid α` is the
unique diagram below itself in componentwise Gale order. -/
theorem galeSubdiagrams_fullSkylineGrid_of_antitone {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α) :
    galeSubdiagrams (fullSkylineGrid α) = {fullSkylineGrid α} :=
  galeSubdiagrams_skylineGrid_of_antitone (antitone_padComposition_of_antitone hα)

end GridDiagrams

end FlaggedWeyl

/-! ### Section 5: Diagram Row Weights, Monomials, Coefficient Order, and Bounding Polynomials -/

namespace MvPolynomial

section CoeffOrder

variable {σ R : Type*} [CommSemiring R] [PartialOrder R]

/-- Coefficientwise partial order on multivariate polynomials: `f.CoeffLe g` iff
`f.coeff m ≤ g.coeff m` for every exponent vector `m : σ →₀ ℕ`. -/
def CoeffLe (f g : MvPolynomial σ R) : Prop :=
  ∀ m : σ →₀ ℕ, f.coeff m ≤ g.coeff m

theorem coeffLe_def (f g : MvPolynomial σ R) :
    f.CoeffLe g = ∀ m : σ →₀ ℕ, f.coeff m ≤ g.coeff m := rfl

theorem coeffLe_iff {f g : MvPolynomial σ R} :
    f.CoeffLe g ↔ ∀ m : σ →₀ ℕ, f.coeff m ≤ g.coeff m := Iff.rfl

@[refl]
theorem CoeffLe.refl (f : MvPolynomial σ R) : f.CoeffLe f := fun _ ↦ le_rfl

@[trans]
theorem CoeffLe.trans {f g h : MvPolynomial σ R} (hfg : f.CoeffLe g) (hgh : g.CoeffLe h) :
    f.CoeffLe h := fun m ↦ (hfg m).trans (hgh m)

theorem CoeffLe.antisymm {f g : MvPolynomial σ R} (hfg : f.CoeffLe g) (hgf : g.CoeffLe f) :
    f = g :=
  MvPolynomial.ext _ _ fun m ↦ le_antisymm (hfg m) (hgf m)

end CoeffOrder

/-- Positive non-vacuity witness for `MvPolynomial.CoeffLe` on `Fin 2`. -/
theorem coeffLe_finTwo_witness :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).CoeffLe (X 0 + X 1) := fun m ↦ by
  change lcoeff ℤ m (X 0) ≤ lcoeff ℤ m (X 0 + X 1)
  rw [map_add]
  change (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).coeff m ≤ (X 0).coeff m + (X 1).coeff m
  rw [coeff_X, coeff_X]
  split_ifs <;> omega

/-- Negative non-tautology witness for `MvPolynomial.CoeffLe` on `Fin 2`. -/
theorem not_coeffLe_finTwo_witness :
    ¬ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).CoeffLe (X 1) := fun h ↦ by
  have h0 := h (Finsupp.single 0 1)
  rw [coeff_X, coeff_X] at h0
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun heq ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simp at this
  simp [hne] at h0

end MvPolynomial

namespace FlaggedWeyl

section BoundingPolynomials

variable {n : ℕ}

/-- The row-weight exponent vector of a grid diagram `D : GridDiagram n`, recording for each row
`i : Fin n` the number of columns `j` containing `i`. -/
noncomputable def diagramRowWeight (D : GridDiagram n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (Finset.univ.filter fun j : Fin n ↦ i ∈ D j).card

theorem diagramRowWeight_def (D : GridDiagram n) :
    diagramRowWeight D =
      Finsupp.equivFunOnFinite.symm fun i ↦ (Finset.univ.filter fun j : Fin n ↦ i ∈ D j).card :=
  rfl

@[simp, grind =]
theorem diagramRowWeight_apply (D : GridDiagram n) (i : Fin n) :
    diagramRowWeight D i = (Finset.univ.filter fun j : Fin n ↦ i ∈ D j).card := rfl

/-- Decomposition of `diagramRowWeight D` as a columnwise sum of unit basis vectors. -/
theorem diagramRowWeight_eq_sum_single (D : GridDiagram n) :
    diagramRowWeight D = ∑ j : Fin n, ∑ i ∈ D j, Finsupp.single i 1 := by
  ext k
  rw [diagramRowWeight_apply]
  have hsum : (∑ j : Fin n, ∑ i ∈ D j, Finsupp.single i (1 : ℕ)) k =
      ∑ j : Fin n, (∑ i ∈ D j, Finsupp.single i (1 : ℕ)) k :=
    map_sum (FunLike.evalLinearMap ℕ (Fin n →₀ ℕ) k) _ Finset.univ
  rw [hsum]
  have hcol : ∀ j : Fin n,
      (∑ i ∈ D j, Finsupp.single i (1 : ℕ)) k = if k ∈ D j then 1 else 0 := fun j ↦ by
    have hs : (∑ i ∈ D j, Finsupp.single i (1 : ℕ)) k =
        ∑ i ∈ D j, Finsupp.single i (1 : ℕ) k :=
      map_sum (FunLike.evalLinearMap ℕ (Fin n →₀ ℕ) k) _ (D j)
    rw [hs]
    simp_rw [Finsupp.single_apply]
    exact Finset.sum_ite_eq (D j) k (fun _ ↦ (1 : ℕ))
  simp_rw [hcol]
  rw [Finset.sum_boole]
  rfl

/-- Total degree of `diagramRowWeight D` equals the total number of cells `∑ j, (D j).card`. -/
theorem diagramRowWeight_degree (D : GridDiagram n) :
    (diagramRowWeight D).degree = ∑ j : Fin n, (D j).card := by
  rw [diagramRowWeight_eq_sum_single, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sum]; simp [Finsupp.degree_single]

/-- Row weight of the Rothe diagram of the longest permutation `Fin.revPerm`: row `i` contains
`n - 1 - i.val` boxes. -/
theorem diagramRowWeight_rotheDiagram_revPerm_apply (n : ℕ) (i : Fin n) :
    diagramRowWeight (rotheDiagram (Fin.revPerm : Equiv.Perm (Fin n))) i = n - 1 - i.val := by
  rw [diagramRowWeight_apply]
  have hflt : (Finset.univ.filter fun j : Fin n ↦ i ∈ rotheDiagram Fin.revPerm j) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i.rev.val := by
    ext j; simp only [rotheDiagram_revPerm_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ Fin.lt_def.mp (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr h),
      fun h ↦ by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr (Fin.lt_def.mpr h)⟩
  rw [hflt, Fin.card_filter_val_lt, Nat.min_eq_right i.rev.isLt.le, Fin.val_rev]
  omega

/-- Arbitrary-composition row-weight recovery for `fullSkylineGrid α`: every row `i` has weight
`padComposition α i` with zero truncation. -/
theorem diagramRowWeight_fullSkylineGrid (α : Fin n → ℕ) :
    diagramRowWeight (fullSkylineGrid α) = Finsupp.equivFunOnFinite.symm (padComposition α) := by
  ext i
  rw [diagramRowWeight_apply]
  change (Finset.univ.filter fun j : Fin (skylineGridSize α) ↦ i ∈ fullSkylineGrid α j).card =
    padComposition α i
  have hflt : (Finset.univ.filter fun j : Fin (skylineGridSize α) ↦ i ∈ fullSkylineGrid α j) =
      Finset.univ.filter fun j : Fin (skylineGridSize α) ↦ j.val < padComposition α i := by
    ext j; simp only [fullSkylineGrid_def, mem_skylineGrid_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hle : padComposition α i ≤ skylineGridSize α := by
    by_cases hi : i.val < n
    · rw [padComposition_apply_of_lt α hi]; exact apply_le_skylineGridSize α ⟨i.val, hi⟩
    · rw [padComposition_apply_of_ge α (not_lt.mp hi)]; exact Nat.zero_le _
  rw [hflt, Fin.card_filter_val_lt, Nat.min_eq_right hle]

/-- The **diagram monomial** $x^D = \prod_{j} \prod_{i \in D_j} x_i \in \mathbb{Z}[x_0, \dots,
x_{n-1}]$ of a grid diagram `D : GridDiagram n`. -/
noncomputable def diagramMonomial (D : GridDiagram n) : MvPolynomial (Fin n) ℤ :=
  ∏ j : Fin n, ∏ i ∈ D j, MvPolynomial.X i

theorem diagramMonomial_def (D : GridDiagram n) :
    diagramMonomial D = ∏ j : Fin n, ∏ i ∈ D j, MvPolynomial.X i := rfl

private lemma prod_X_eq_monomial_sum_single {R : Type*} [CommSemiring R] (s : Finset (Fin n)) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma prod_monomial_one {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Fin n →₀ ℕ) :
    (∏ j ∈ s, (MvPolynomial.monomial (f j) (1 : R))) = MvPolynomial.monomial (∑ j ∈ s, f j) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

/-- The diagram monomial `diagramMonomial D` equals the single monomial with exponent
`diagramRowWeight D` and coefficient `1`. -/
theorem diagramMonomial_eq_monomial_diagramRowWeight (D : GridDiagram n) :
    diagramMonomial D = MvPolynomial.monomial (diagramRowWeight D) 1 := by
  rw [diagramMonomial_def, diagramRowWeight_eq_sum_single]
  simp_rw [prod_X_eq_monomial_sum_single]
  exact prod_monomial_one Finset.univ _

/-- Part-size-unbounded monomial formula for `fullSkylineGrid α`. -/
theorem diagramMonomial_fullSkylineGrid (α : Fin n → ℕ) :
    diagramMonomial (fullSkylineGrid α) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (padComposition α)) 1 := by
  rw [diagramMonomial_eq_monomial_diagramRowWeight, diagramRowWeight_fullSkylineGrid]

/-- The **lower bounding polynomial** $\mathrm{Min}_D(x) = \sum_{\beta \in \{\mathrm{wt}(C) :
C \le D\}} x^\beta$ of a grid diagram `D : GridDiagram n`. -/
noncomputable def minPoly (D : GridDiagram n) : MvPolynomial (Fin n) ℤ :=
  ∑ m ∈ (galeSubdiagrams D).image diagramRowWeight, MvPolynomial.monomial m 1

theorem minPoly_def (D : GridDiagram n) :
    minPoly D =
      ∑ m ∈ (galeSubdiagrams D).image diagramRowWeight, MvPolynomial.monomial m 1 := rfl

/-- The **upper bounding polynomial** $\mathrm{Max}_D(x) = \sum_{C \le D} x^C$ of a grid diagram
`D : GridDiagram n`. -/
noncomputable def maxPoly (D : GridDiagram n) : MvPolynomial (Fin n) ℤ :=
  ∑ C ∈ galeSubdiagrams D, diagramMonomial C

theorem maxPoly_def (D : GridDiagram n) :
    maxPoly D = ∑ C ∈ galeSubdiagrams D, diagramMonomial C := rfl

/-- Coefficient formula for `minPoly D`: the coefficient of $x^m$ is `1` if some Gale subdiagram
`C ≤ D` has row weight `m`, and `0` otherwise. -/
theorem coeff_minPoly (D : GridDiagram n) (m : Fin n →₀ ℕ) :
    (minPoly D).coeff m =
      if ∃ C : GridDiagram n, C.Le D ∧ diagramRowWeight C = m then 1 else 0 := by
  classical
  rw [minPoly_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_image, mem_galeSubdiagrams_iff]

/-- Every monomial in the support of `minPoly D` has coefficient `1`. -/
theorem coeff_minPoly_eq_one_of_mem_support (D : GridDiagram n) {m : Fin n →₀ ℕ}
    (hm : m ∈ (minPoly D).support) : (minPoly D).coeff m = 1 := by
  rw [MvPolynomial.mem_support_iff, coeff_minPoly] at hm
  rw [coeff_minPoly]
  split_ifs with hex
  · rfl
  · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hex) hm

/-- Coefficient formula for `maxPoly D`: the coefficient of $x^m$ equals the number of Gale
subdiagrams `C ≤ D` having row weight `m`. -/
theorem coeff_maxPoly (D : GridDiagram n) (m : Fin n →₀ ℕ) :
    (maxPoly D).coeff m =
      (((galeSubdiagrams D).filter fun C ↦ diagramRowWeight C = m).card : ℤ) := by
  classical
  rw [maxPoly_def, MvPolynomial.coeff_sum]
  simp_rw [diagramMonomial_eq_monomial_diagramRowWeight, MvPolynomial.coeff_monomial,
    eq_comm (a := m)]
  rw [Finset.sum_boole]

/-- Coefficientwise inequality $\mathrm{Min}_D(x) \le_{\mathrm{coeff}} \mathrm{Max}_D(x)$. -/
theorem minPoly_coeffLe_maxPoly (D : GridDiagram n) : (minPoly D).CoeffLe (maxPoly D) := by
  classical
  intro m
  rw [coeff_minPoly, coeff_maxPoly]
  split_ifs with hex
  · obtain ⟨C, hCD, hwt⟩ := hex
    exact_mod_cast Finset.card_pos.mpr
      ⟨C, Finset.mem_filter.mpr ⟨mem_galeSubdiagrams_iff.mpr hCD, hwt⟩⟩
  · exact Nat.cast_nonneg _

/-- The upper bounding polynomial `maxPoly D` is homogeneous of degree `∑ j, (D j).card`. -/
theorem maxPoly_isHomogeneous (D : GridDiagram n) :
    (maxPoly D).IsHomogeneous (∑ j : Fin n, (D j).card) := by
  rw [maxPoly_def, ← MvPolynomial.mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun C hC ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr ?_
  rw [diagramMonomial_eq_monomial_diagramRowWeight]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [diagramRowWeight_degree]
  exact Finset.sum_congr rfl fun j _ ↦ (mem_galeSubdiagrams_iff.mp hC j).card_eq

/-- Column-sum factorization of `maxPoly D`:
$\mathrm{Max}_D(x) = \prod_{j} \sum_{S \le_{\mathrm{Gale}} D_j} \prod_{i \in S} x_i$. -/
theorem maxPoly_eq_prod_columnSum (D : GridDiagram n) :
    maxPoly D =
      ∏ j : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.GaleLe (D j)),
        ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) := by
  rw [Finset.prod_univ_sum, maxPoly_def]
  have hpi : Fintype.piFinset (fun j : Fin n ↦
      Finset.univ.filter (fun S : Finset (Fin n) ↦ S.GaleLe (D j))) = galeSubdiagrams D := by
    ext C; simp [Fintype.mem_piFinset, GridDiagram.le_iff]
  rw [hpi]; rfl

/-- Base-change factorization of `maxPoly D` over any commutative ring `R`: the image of
`maxPoly D` in `MvPolynomial (Fin n) R` equals the product of the basis-generating polynomials of
the column lower Schubert matroids `Matroid.lowerSchubertMatroid (D j)`. -/
theorem map_maxPoly_eq_prod_basisGenPoly (R : Type*) [CommRing R] (D : GridDiagram n) :
    MvPolynomial.map (Int.castRingHom R) (maxPoly D) =
      ∏ j : Fin n, (Matroid.lowerSchubertMatroid (D j)).basisGenPoly R := by
  rw [maxPoly_eq_prod_columnSum, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Matroid.basisGenPoly_lowerSchubertMatroid, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.map_X (Int.castRingHom R) i

/-- Integral Schubert-matroid factorization of `maxPoly D`:
$\mathrm{Max}_D(x) = \prod_{j} g_{M^{\le}(D_j)}(x)$ in $\mathbb{Z}[x_0, \dots, x_{n-1}]$. -/
theorem maxPoly_eq_prod_basisGenPoly (D : GridDiagram n) :
    maxPoly D = ∏ j : Fin n, (Matroid.lowerSchubertMatroid (D j)).basisGenPoly ℤ := by
  have h := map_maxPoly_eq_prod_basisGenPoly ℤ D
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext fun x ↦ by simp
  rwa [hid, MvPolynomial.map_id] at h

end BoundingPolynomials

end FlaggedWeyl
