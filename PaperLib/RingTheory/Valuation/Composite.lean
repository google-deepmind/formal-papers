module

public import PaperLib.RingTheory.Valuation.ConvexSpectrum
public import PaperLib.RingTheory.Valuation.Place
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Residue-Field Pullbacks, Value-Group Exact Sequences, and Lexicographic Composite Valuations

This module develops composite valuation subrings and cross-sectioned lexicographic composite
valuations over arbitrary fields: (1) `ValuationSubring.refinementOrderIso` between
`{C : ValuationSubring K // C ≤ A}` and `ValuationSubring (IsLocalRing.ResidueField A)` via
`comapResidue` and `mapResidue`, matching `(B.residuePlace.comp A.residuePlace).valuationSubring`;
(2) maximal-ideal characterization, `residueFieldComapResidueEquiv`, localization recovery
`ofPrime_idealOfLE_comapResidue`, overring comparability, and Krull dimension `2` when
`ringKrullDim A = 1` and `ringKrullDim B = 1`; (3) the short exact sequence
`1 → (B.ValueGroup)ˣ → ((A.comapResidue B).ValueGroup)ˣ → (A.ValueGroup)ˣ → 1` via
`valueGroupUnitsEquivConvexSubgroup`; and (4) `Valuation.lexComposite` together with a rank-two
composite valuation witness on `RatFunc ℚ`.

## Main declarations

* `ValuationSubring.comapResidue`, `ValuationSubring.mapResidue`,
  `ValuationSubring.valuationSubring_comp_residuePlace`, `ValuationSubring.refinementOrderIso`.
* `ValuationSubring.mem_maximalIdeal_comapResidue_iff`,
  `ValuationSubring.residueFieldComapResidueEquiv`,
  `ValuationSubring.ofPrime_idealOfLE_comapResidue`,
  `ValuationSubring.le_or_le_of_comapResidue_le`,
  `ValuationSubring.eq_comapResidue_or_eq_or_eq_top_of_le`,
  `ValuationSubring.ringKrullDim_comapResidue_eq_two`.
* `ValuationSubring.unitsMap_mapOfLE_surjective`,
  `ValuationSubring.valueGroupUnitsEquivConvexSubgroup`,
  `ValuationSubring.valueGroupConvexEmbedding`,
  `ValuationSubring.range_valueGroupConvexEmbedding_eq_ker`.
* `Valuation.lexComposite`, `Valuation.valuationSubring_lexComposite`,
  `RatFunc.xAdicTwoAdicCompositeValuation`, `RatFunc.ringKrullDim_xAdicTwoAdicValuationSubring`.
-/

public section

/-! ### 1. Residue-field pullbacks, residue images, and order isomorphism of refinements -/

namespace ValuationSubring

section Refinement

variable {K : Type*} [Field K] (A : ValuationSubring K)

private theorem residue_inv_eq {x : K} (hxA : x ∈ A) (hinvA : x⁻¹ ∈ A) (hx0 : x ≠ 0) :
    IsLocalRing.residue A ⟨x⁻¹, hinvA⟩ = (IsLocalRing.residue A ⟨x, hxA⟩)⁻¹ := by
  have hprod : IsLocalRing.residue A ⟨x, hxA⟩ * IsLocalRing.residue A ⟨x⁻¹, hinvA⟩ = 1 := by
    rw [← map_mul, show (⟨x, hxA⟩ : A) * ⟨x⁻¹, hinvA⟩ = 1 from Subtype.ext (mul_inv_cancel₀ hx0),
      map_one]
  have hres0 : IsLocalRing.residue A ⟨x, hxA⟩ ≠ 0 := fun h ↦ left_ne_zero_of_mul_eq_one hprod h
  exact mul_left_cancel₀ hres0 (hprod.trans (mul_inv_cancel₀ hres0).symm)

/-- The *residue-field pullback* `A ×_{κ(A)} B` of a valuation subring `A ⊆ K` along
`IsLocalRing.residue A : A →+* IsLocalRing.ResidueField A` for `B ⊆ IsLocalRing.ResidueField A`. -/
def comapResidue (B : ValuationSubring (IsLocalRing.ResidueField A)) : ValuationSubring K where
  carrier := {x : K | ∃ hx : x ∈ A, IsLocalRing.residue A ⟨x, hx⟩ ∈ B}
  mul_mem' := fun ⟨hxA, hxB⟩ ⟨hyA, hyB⟩ ↦ ⟨A.mul_mem _ _ hxA hyA, by
    change IsLocalRing.residue A (⟨_, hxA⟩ * ⟨_, hyA⟩) ∈ B
    rw [map_mul]; exact B.mul_mem _ _ hxB hyB⟩
  one_mem' := ⟨A.one_mem, by change IsLocalRing.residue A 1 ∈ B; rw [map_one]; exact B.one_mem⟩
  add_mem' := fun ⟨hxA, hxB⟩ ⟨hyA, hyB⟩ ↦ ⟨A.add_mem _ _ hxA hyA, by
    change IsLocalRing.residue A (⟨_, hxA⟩ + ⟨_, hyA⟩) ∈ B
    rw [map_add]; exact B.add_mem _ _ hxB hyB⟩
  zero_mem' := ⟨A.zero_mem, by change IsLocalRing.residue A 0 ∈ B; rw [map_zero]; exact B.zero_mem⟩
  neg_mem' := fun ⟨hxA, hxB⟩ ↦ ⟨A.neg_mem _ hxA, by
    change IsLocalRing.residue A (-⟨_, hxA⟩) ∈ B; rw [map_neg]; exact B.neg_mem _ hxB⟩
  mem_or_inv_mem' x := by
    by_cases hxA : x ∈ A
    · by_cases hxM : (⟨x, hxA⟩ : A) ∈ IsLocalRing.maximalIdeal A
      · exact Or.inl ⟨hxA, by rw [(IsLocalRing.residue_eq_zero_iff _).mpr hxM]; exact B.zero_mem⟩
      · rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hxM
        push Not at hxM
        exact (B.mem_or_inv_mem (IsLocalRing.residue A ⟨x, hxA⟩)).imp (fun hB ↦ ⟨hxA, hB⟩)
          fun hB ↦ ⟨hxM.2, (residue_inv_eq A hxA hxM.2 hxM.1).symm ▸ hB⟩
    · have hinvA : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
      have hinvM : (⟨x⁻¹, hinvA⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
        rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
        exact Or.inr hxA
      exact Or.inr ⟨hinvA, by rw [(IsLocalRing.residue_eq_zero_iff _).mpr hinvM]; exact B.zero_mem⟩

/-- Definitional carrier identity for `ValuationSubring.comapResidue`. -/
theorem comapResidue_def (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    (A.comapResidue B : Set K) = {x : K | ∃ hx : x ∈ A, IsLocalRing.residue A ⟨x, hx⟩ ∈ B} := by rfl

/-- Membership characterization for `ValuationSubring.comapResidue`. -/
@[simp, grind =]
theorem mem_comapResidue_iff {B : ValuationSubring (IsLocalRing.ResidueField A)} {x : K} :
    x ∈ A.comapResidue B ↔ ∃ hx : x ∈ A, IsLocalRing.residue A ⟨x, hx⟩ ∈ B := Iff.rfl

/-- Every residue-field pullback `A.comapResidue B` is contained in `A`. -/
theorem comapResidue_le (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    A.comapResidue B ≤ A := fun _ hx ↦ hx.1

/-- Pulling back the trivial valuation subring `⊤` of `IsLocalRing.ResidueField A` recovers `A`. -/
@[simp]
theorem comapResidue_top : A.comapResidue ⊤ = A := by ext x; simp

/-- `(B.residuePlace.comp A.residuePlace).valuationSubring` coincides with `A.comapResidue B`. -/
theorem valuationSubring_comp_residuePlace (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    (B.residuePlace.comp A.residuePlace).valuationSubring = A.comapResidue B := by
  ext x; rw [ValuationPlace.mem_valuationSubring_comp_iff, mem_comapResidue_iff]
  have hcoe (hx : x ∈ A.residuePlace.valuationSubring) (hxA : x ∈ A) :
      A.residuePlace.ringHom ⟨x, hx⟩ = IsLocalRing.residue A ⟨x, hxA⟩ :=
    WithTop.coe_injective <| by rw [A.residuePlace.coe_ringHom_apply, A.residuePlace_apply_of_mem]
  constructor
  · rintro ⟨hx, hB⟩; have hxA : x ∈ A := A.valuationSubring_residuePlace ▸ hx
    exact ⟨hxA, hcoe hx hxA ▸ B.valuationSubring_residuePlace ▸ hB⟩
  · rintro ⟨hxA, hB⟩; have hx := A.valuationSubring_residuePlace.symm ▸ hxA
    exact ⟨hx, B.valuationSubring_residuePlace.symm ▸ (hcoe hx hxA).symm ▸ hB⟩

/-- Every valuation subring `C ≤ A` of `K` contains `IsLocalRing.maximalIdeal A`. -/
theorem maximalIdeal_subset_of_le {C : ValuationSubring K} (hCA : C ≤ A) (a : A)
    (ha : a ∈ IsLocalRing.maximalIdeal A) : (a : K) ∈ C := by
  by_contra haC
  have ha0 : (a : K) ≠ 0 := fun h0 ↦ haC (h0 ▸ C.zero_mem)
  have hinvC : (a : K)⁻¹ ∈ C := (C.mem_or_inv_mem (a : K)).resolve_left haC
  exact IsLocalRing.notMem_maximalIdeal.mpr
    (isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hCA hinvC⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩) ha

/-- The *residue image* `C̄_A ⊆ κ(A)` of `C ≤ A` in `IsLocalRing.ResidueField A`. -/
def mapResidue (C : ValuationSubring K) (hCA : C ≤ A) :
    ValuationSubring (IsLocalRing.ResidueField A) where
  carrier := {r | ∃ c : C, IsLocalRing.residue A (C.inclusion A hCA c) = r}
  mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, by rw [map_mul, map_mul, h₁, h₂]⟩
  one_mem' := ⟨1, by rw [map_one, map_one]⟩
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [map_add, map_add, h₁, h₂]⟩
  zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
  neg_mem' := fun ⟨c, hc⟩ ↦ ⟨-c, by rw [map_neg, map_neg, hc]⟩
  mem_or_inv_mem' r := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    rcases C.mem_or_inv_mem (a : K) with haC | hinvC
    · exact Or.inl ⟨⟨a, haC⟩, rfl⟩
    · by_cases haM : a ∈ IsLocalRing.maximalIdeal A
      · exact Or.inl ⟨0, by rw [(IsLocalRing.residue_eq_zero_iff a).mpr haM, map_zero, map_zero]⟩
      · rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at haM
        push Not at haM
        exact Or.inr ⟨⟨(a : K)⁻¹, hinvC⟩, residue_inv_eq A a.property (hCA hinvC) haM.1⟩

/-- Explicit carrier formula for `ValuationSubring.mapResidue`. -/
theorem mapResidue_def (C : ValuationSubring K) (hCA : C ≤ A) :
    (A.mapResidue C hCA : Set (IsLocalRing.ResidueField A)) =
      {r | ∃ a : A, IsLocalRing.residue A a = r ∧ (a : K) ∈ C} := by
  ext r; exact ⟨fun ⟨c, h⟩ ↦ ⟨C.inclusion A hCA c, h, c.property⟩, fun ⟨a, h, haC⟩ ↦ ⟨⟨a, haC⟩, h⟩⟩

/-- Membership characterization for `ValuationSubring.mapResidue`. -/
@[simp, grind =]
theorem mem_mapResidue_iff {C : ValuationSubring K} {hCA : C ≤ A}
    {r : IsLocalRing.ResidueField A} :
    r ∈ A.mapResidue C hCA ↔ ∃ a : A, IsLocalRing.residue A a = r ∧ (a : K) ∈ C :=
  Set.ext_iff.mp (A.mapResidue_def C hCA) r

/-- Projecting `A.comapResidue B` to `IsLocalRing.ResidueField A` recovers `B`. -/
@[simp]
theorem mapResidue_comapResidue (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    A.mapResidue (A.comapResidue B) (A.comapResidue_le B) = B := by
  ext r; rw [mem_mapResidue_iff]
  refine ⟨fun ⟨_, h, _, haB⟩ ↦ h ▸ haB, fun hr ↦ ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r; exact ⟨a, rfl, a.property, hr⟩

/-- Pulling back `A.mapResidue C hCA` along `IsLocalRing.residue A` recovers `C`. -/
@[simp]
theorem comapResidue_mapResidue (C : ValuationSubring K) (hCA : C ≤ A) :
    A.comapResidue (A.mapResidue C hCA) = C := by
  ext x; rw [mem_comapResidue_iff]
  refine ⟨fun ⟨hxA, hmem⟩ ↦ ?_,
    fun hxC ↦ ⟨hCA hxC, (A.mem_mapResidue_iff).mpr ⟨⟨x, hCA hxC⟩, rfl, hxC⟩⟩⟩
  obtain ⟨a, hres, haC⟩ := (A.mem_mapResidue_iff).mp hmem
  have hdiff_max : (⟨x, hxA⟩ - a : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hres.symm
  have hdiff_C : x - (a : K) ∈ C := A.maximalIdeal_subset_of_le hCA (⟨x, hxA⟩ - a) hdiff_max
  simpa only [sub_add_cancel] using C.add_mem _ _ hdiff_C haC

/-- Monotonicity of `A.comapResidue` with respect to inclusion of valuation subrings. -/
theorem comapResidue_mono {B₁ B₂ : ValuationSubring (IsLocalRing.ResidueField A)}
    (h : B₁ ≤ B₂) : A.comapResidue B₁ ≤ A.comapResidue B₂ := fun _ ⟨hxA, hxB⟩ ↦ ⟨hxA, h hxB⟩

/-- Monotonicity of `A.mapResidue` with respect to inclusion of refinements `C₁ ≤ C₂ ≤ A`. -/
theorem mapResidue_mono {C₁ C₂ : ValuationSubring K} {h₁ : C₁ ≤ A} {h₂ : C₂ ≤ A}
    (h : C₁ ≤ C₂) : A.mapResidue C₁ h₁ ≤ A.mapResidue C₂ h₂ :=
  fun _ hr ↦ let ⟨a, hres, haC⟩ := (A.mem_mapResidue_iff).mp hr
    (A.mem_mapResidue_iff).mpr ⟨a, hres, h haC⟩

/-- Canonical order isomorphism between refinements `{C : ValuationSubring K // C ≤ A}` and
valuation subrings `ValuationSubring (IsLocalRing.ResidueField A)` of the residue field. -/
def refinementOrderIso :
    {C : ValuationSubring K // C ≤ A} ≃o ValuationSubring (IsLocalRing.ResidueField A) where
  toFun C := A.mapResidue C.val C.property
  invFun B := ⟨A.comapResidue B, A.comapResidue_le B⟩
  left_inv C := Subtype.ext (A.comapResidue_mapResidue C.val C.property)
  right_inv B := A.mapResidue_comapResidue B
  map_rel_iff' {C₁ C₂} := by
    dsimp only [Equiv.coe_fn_mk]; refine ⟨fun h ↦ ?_, fun h ↦ A.mapResidue_mono h⟩
    have hle := A.comapResidue_mono h
    rwa [A.comapResidue_mapResidue, A.comapResidue_mapResidue] at hle

/-- Evaluation of `ValuationSubring.refinementOrderIso` on a refinement `C ≤ A`. -/
@[simp]
theorem refinementOrderIso_apply (C : {C : ValuationSubring K // C ≤ A}) :
    A.refinementOrderIso C = A.mapResidue C.val C.property := by rfl

/-- Evaluation of the inverse of `ValuationSubring.refinementOrderIso` on `B ⊆ κ(A)`. -/
@[simp]
theorem refinementOrderIso_symm_apply (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    A.refinementOrderIso.symm B = ⟨A.comapResidue B, A.comapResidue_le B⟩ := by rfl

end Refinement

/-! ### 2. Maximal ideals, residue field isomorphism, localization recovery, and dimension two -/

section StructureAndDimension

variable {K : Type*} [Field K] (A : ValuationSubring K)
  (B : ValuationSubring (IsLocalRing.ResidueField A))

/-- An element `c : A.comapResidue B` lies in `IsLocalRing.maximalIdeal (A.comapResidue B)` iff its
`A`-residue lies in `IsLocalRing.maximalIdeal B`. -/
theorem mem_maximalIdeal_comapResidue_iff (c : A.comapResidue B) :
    c ∈ IsLocalRing.maximalIdeal (A.comapResidue B) ↔
      (⟨IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩,
          ((A.mem_comapResidue_iff).mp c.property).2⟩ : B) ∈ IsLocalRing.maximalIdeal B := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  change ((c : K) = 0 ∨ (c : K)⁻¹ ∉ A.comapResidue B) ↔
    (IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩ = 0 ∨
      (IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩)⁻¹ ∉ B)
  by_cases hcM : (⟨(c : K), A.comapResidue_le B c.property⟩ : A) ∈ IsLocalRing.maximalIdeal A
  · have hres0 : IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩ = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hcM
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hcM
    exact iff_of_true (hcM.imp id fun hnotA hmemC ↦ hnotA (A.comapResidue_le B hmemC))
      (Or.inl hres0)
  · have hres0 : IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩ ≠ 0 :=
      fun h0 ↦ hcM ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hcM
    push Not at hcM; obtain ⟨hc0, hinvA⟩ := hcM
    simp only [hc0, hres0, false_or, ← residue_inv_eq A (A.comapResidue_le B c.property) hinvA hc0,
      mem_comapResidue_iff]
    exact ⟨fun hnot hB ↦ hnot ⟨hinvA, hB⟩, fun hnot ⟨_, hB⟩ ↦ hnot hB⟩

/-- Surjective local ring homomorphism `A.comapResidue B →+* B` restricting `residue A`. -/
def comapResidueToSubring : A.comapResidue B →+* B where
  toFun c := ⟨IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩,
    ((A.mem_comapResidue_iff).mp c.property).2⟩
  map_one' := Subtype.ext (map_one (IsLocalRing.residue A))
  map_mul' x y := Subtype.ext (map_mul (IsLocalRing.residue A)
    ⟨(x : K), A.comapResidue_le B x.property⟩ ⟨(y : K), A.comapResidue_le B y.property⟩)
  map_zero' := Subtype.ext (map_zero (IsLocalRing.residue A))
  map_add' x y := Subtype.ext (map_add (IsLocalRing.residue A)
    ⟨(x : K), A.comapResidue_le B x.property⟩ ⟨(y : K), A.comapResidue_le B y.property⟩)

/-- Definitional evaluation formula for `ValuationSubring.comapResidueToSubring`. -/
@[simp, grind =]
theorem coe_comapResidueToSubring_apply (c : A.comapResidue B) :
    (A.comapResidueToSubring B c : IsLocalRing.ResidueField A) =
      IsLocalRing.residue A ⟨(c : K), A.comapResidue_le B c.property⟩ := by rfl

/-- The restriction homomorphism `A.comapResidueToSubring B : A.comapResidue B →+* B` is local. -/
instance isLocalHom_comapResidueToSubring : IsLocalHom (A.comapResidueToSubring B) where
  map_nonunit c hc := by
    rw [← IsLocalRing.notMem_maximalIdeal] at hc ⊢
    exact (A.mem_maximalIdeal_comapResidue_iff B c).not.mpr hc

/-- Surjectivity of `A.comapResidueToSubring B : A.comapResidue B →+* B`. -/
theorem comapResidueToSubring_surjective : Function.Surjective (A.comapResidueToSubring B) :=
  fun b ↦ let ⟨a, ha⟩ := IsLocalRing.residue_surjective (b : IsLocalRing.ResidueField A)
    ⟨⟨(a : K), ⟨a.property, ha.symm ▸ b.property⟩⟩, Subtype.ext ha⟩

/-- Canonical ring isomorphism `κ(A ×_{κ(A)} B) ≃+* κ(B)`. -/
noncomputable def residueFieldComapResidueEquiv :
    IsLocalRing.ResidueField (A.comapResidue B) ≃+* IsLocalRing.ResidueField B :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.map (A.comapResidueToSubring B))
    ⟨RingHom.injective _, fun y ↦ by
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨c, rfl⟩ := A.comapResidueToSubring_surjective B b
      exact ⟨IsLocalRing.residue _ c, IsLocalRing.ResidueField.map_residue _ c⟩⟩

/-- Action of `ValuationSubring.residueFieldComapResidueEquiv` on residue classes. -/
@[simp]
theorem residueFieldComapResidueEquiv_residue (c : A.comapResidue B) :
    A.residueFieldComapResidueEquiv B (IsLocalRing.residue (A.comapResidue B) c) =
      IsLocalRing.residue B (A.comapResidueToSubring B c) := by rfl

/-- The prime ideal `(A.comapResidue B).idealOfLE A (A.comapResidue_le B)` equals
`IsLocalRing.maximalIdeal A ∩ (A.comapResidue B)`. -/
@[simp, grind =]
theorem mem_idealOfLE_comapResidue_iff (c : A.comapResidue B) :
    c ∈ (A.comapResidue B).idealOfLE A (A.comapResidue_le B) ↔
      (⟨(c : K), A.comapResidue_le B c.property⟩ : A) ∈ IsLocalRing.maximalIdeal A := Iff.rfl

/-- Localizing `A.comapResidue B` at `idealOfLE A (A.comapResidue_le B)` recovers `A`. -/
theorem ofPrime_idealOfLE_comapResidue :
    (A.comapResidue B).ofPrime ((A.comapResidue B).idealOfLE A (A.comapResidue_le B)) = A :=
  (A.comapResidue B).ofPrime_idealOfLE A (A.comapResidue_le B)

/-- Every valuation subring `S` of `K` containing `A.comapResidue B` satisfies `S ≤ A ∨ A ≤ S`. -/
theorem le_or_le_of_comapResidue_le {S : ValuationSubring K} (hCS : A.comapResidue B ≤ S) :
    S ≤ A ∨ A ≤ S :=
  ((A.comapResidue B).le_total_ideal).total ⟨S, hCS⟩ ⟨A, A.comapResidue_le B⟩

private theorem ringKrullDim_eq_orderKrullDim_overring {L : Type*} [Field L]
    (R : ValuationSubring L) :
    ringKrullDim R = Order.krullDim (Set.Ici R) := by
  rw [ringKrullDim, ← Order.krullDim_orderDual,
    Order.krullDim_eq_of_orderIso R.primeSpectrumOrderEquiv]

/-- Any valuation subring `R` of Krull dimension `1` is a proper valuation subring (`R ≠ ⊤`). -/
theorem ne_top_of_ringKrullDim_eq_one {L : Type*} [Field L] {R : ValuationSubring L}
    (hR : ringKrullDim R = 1) : R ≠ ⊤ := by
  rintro rfl
  have _ : Subsingleton (Set.Ici (⊤ : ValuationSubring L)) :=
    ⟨fun a b ↦ Subtype.ext ((top_le_iff.mp a.property).trans (top_le_iff.mp b.property).symm)⟩
  rw [ringKrullDim_eq_orderKrullDim_overring, Order.krullDim_eq_zero] at hR
  exact zero_ne_one hR

/-- A proper valuation subring `R ≠ ⊤` satisfying `Ring.KrullDimLE 1 R` has `ringKrullDim R = 1`. -/
theorem ringKrullDim_eq_one_of_krullDimLE_one_of_ne_top {L : Type*} [Field L]
    {R : ValuationSubring L} [Ring.KrullDimLE 1 R] (hR : R ≠ ⊤) :
    ringKrullDim R = 1 := by
  refine le_antisymm (Ring.krullDimLE_iff (n := 1).mp ‹_›) ?_
  rw [ringKrullDim_eq_orderKrullDim_overring, Order.one_le_krullDim_iff]
  exact ⟨⟨R, Set.self_mem_Ici⟩, ⟨⊤, R.le_top⟩,
    lt_of_le_of_ne R.le_top (fun h ↦ hR (congr_arg Subtype.val h))⟩

/-- If `ringKrullDim B = 1`, then `A.comapResidue B < A`. -/
theorem comapResidue_lt_self_of_ringKrullDim_eq_one (hB : ringKrullDim B = 1) :
    A.comapResidue B < A := by
  refine lt_of_le_of_ne (A.comapResidue_le B) fun heq ↦ ne_top_of_ringKrullDim_eq_one hB ?_
  have h := congr_arg (fun C : {C : ValuationSubring K // C ≤ A} ↦ A.refinementOrderIso C)
    (Subtype.ext heq : (⟨A.comapResidue B, A.comapResidue_le B⟩ :
      {C : ValuationSubring K // C ≤ A}) = ⟨A, le_rfl⟩)
  rw [refinementOrderIso_apply, refinementOrderIso_apply, A.mapResidue_comapResidue] at h
  rw [h]; ext r; obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  simp only [mem_mapResidue_iff, mem_top, iff_true]; exact ⟨a, rfl, a.property⟩

/-- When `ringKrullDim A = 1` and `ringKrullDim B = 1`, the valuation overrings of
`A.comapResidue B` in `K` are exhausted by `A.comapResidue B < A < ⊤`. -/
theorem eq_comapResidue_or_eq_or_eq_top_of_le (hA : ringKrullDim A = 1)
    (hB : ringKrullDim B = 1) {S : ValuationSubring K} (hCS : A.comapResidue B ≤ S) :
    S = A.comapResidue B ∨ S = A ∨ S = ⊤ := by
  have _ : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hA.le
  have _ : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hB.le
  rcases A.le_or_le_of_comapResidue_le B hCS with hSA | hAS
  · have hBS : B ≤ A.mapResidue S hSA := by
      rw [← A.mapResidue_comapResidue B]; exact A.mapResidue_mono hCS
    rcases B.eq_self_or_eq_top_of_le hBS with hBeq | hStop
    · exact Or.inl (by rw [← A.comapResidue_mapResidue S hSA, ← hBeq])
    · exact Or.inr (Or.inl (by rw [← A.comapResidue_mapResidue S hSA, hStop, A.comapResidue_top]))
  · exact Or.inr ((A.eq_self_or_eq_top_of_le hAS).imp_left Eq.symm)

private theorem orderKrullDim_eq_two_of_three {α : Type*} [PartialOrder α] (a b c : α)
    (hab : a < b) (hbc : b < c) (hall : ∀ x : α, x = a ∨ x = b ∨ x = c) :
    Order.krullDim α = 2 := by
  refine le_antisymm (iSup_le fun l ↦ WithBot.coe_le_coe.mpr <| Nat.cast_le.mpr ?_) ?_
  · by_contra! hlt
    have h01 : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ := l.strictMono Nat.zero_lt_one
    have h12 : l ⟨1, by omega⟩ < l ⟨2, by omega⟩ := l.strictMono Nat.one_lt_two
    have h23 : l ⟨2, by omega⟩ < l ⟨3, by omega⟩ := l.strictMono (Nat.lt_succ_self 2)
    have hn_le_a {x y : α} (hxy : x < y) : y ≠ a := fun hy ↦ by
      rcases hall x with e | e | e <;> rw [e, hy] at hxy
      exacts [lt_irrefl a hxy, lt_asymm hab hxy, lt_asymm (hab.trans hbc) hxy]
    have hn2b : l ⟨2, by omega⟩ ≠ b := fun h ↦ by
      rcases hall (l ⟨1, by omega⟩) with e | e | e
      · exact hn_le_a h01 e
      all_goals rw [e, h] at h12
      exacts [lt_irrefl b h12, lt_asymm hbc h12]
    have he2 : l ⟨2, by omega⟩ = c :=
      ((hall _).resolve_left (hn_le_a (h01.trans h12))).resolve_left hn2b
    rcases hall (l ⟨3, by omega⟩) with e3 | e3 | e3 <;> rw [he2, e3] at h23
    exacts [lt_asymm (hab.trans hbc) h23, lt_asymm hbc h23, lt_irrefl c h23]
  · change ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim α; rw [Order.le_krullDim_iff]
    exact ⟨⟨2, ![a, b, c], fun i ↦ by fin_cases i; exacts [hab, hbc]⟩, rfl⟩

/-- If `ringKrullDim A = 1` and `ringKrullDim B = 1`, then `ringKrullDim (A.comapResidue B) = 2`. -/
theorem ringKrullDim_comapResidue_eq_two (hA : ringKrullDim A = 1) (hB : ringKrullDim B = 1) :
    ringKrullDim (A.comapResidue B) = 2 := by
  rw [ringKrullDim_eq_orderKrullDim_overring]
  have hA_lt : A < ⊤ := lt_of_le_of_ne A.le_top (ne_top_of_ringKrullDim_eq_one hA)
  refine orderKrullDim_eq_two_of_three
    (⟨A.comapResidue B, Set.self_mem_Ici⟩ : Set.Ici (A.comapResidue B))
    ⟨A, A.comapResidue_le B⟩ ⟨⊤, (A.comapResidue B).le_top⟩
    (A.comapResidue_lt_self_of_ringKrullDim_eq_one B hB) hA_lt fun S ↦ ?_
  rcases A.eq_comapResidue_or_eq_or_eq_top_of_le B hA hB S.property with h1 | h2 | h3
  exacts [Or.inl (Subtype.ext h1), Or.inr (Or.inl (Subtype.ext h2)),
    Or.inr (Or.inr (Subtype.ext h3))]

end StructureAndDimension

/-! ### 3. Canonical short exact sequence of ordered value groups -/

section ValueGroupExactSequence

variable {K : Type*} [Field K] (A : ValuationSubring K)
  (B : ValuationSubring (IsLocalRing.ResidueField A))

/-- Surjectivity of `Units.map (R.mapOfLE S h).toMonoidHom : (R.ValueGroup)ˣ →* (S.ValueGroup)ˣ`. -/
theorem unitsMap_mapOfLE_surjective {R S : ValuationSubring K} (h : R ≤ S) :
    Function.Surjective (Units.map (R.mapOfLE S h).toMonoidHom) := by
  intro γ; obtain ⟨x, hx⟩ := S.valuation_surjective (γ : S.ValueGroup)
  have hx0 : x ≠ 0 := by rintro rfl; exact γ.ne_zero (by simpa using hx.symm)
  refine ⟨Units.mk0 (R.valuation x) (R.valuation.ne_zero_iff.mpr hx0), ?_⟩
  ext; change R.mapOfLE S h (R.valuation x) = γ; rw [R.mapOfLE_valuation_apply, hx]

private noncomputable def unitToConvexSubgroup (u : Aˣ) :
    (A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B) :=
  ⟨Units.mk0 ((A.comapResidue B).valuation ((u : A) : K))
      ((A.comapResidue B).valuation.ne_zero_iff.mpr (fun h0 ↦ u.ne_zero (Subtype.ext h0))), by
    rw [ValuationSubring.mem_convexSubgroupOfLE_iff, Units.val_mk0,
      ValuationSubring.mapOfLE_valuation_apply]; exact A.valuation_unit u⟩

private theorem unitToConvexSubgroup_le_iff (u₁ u₂ : Aˣ) :
    unitToConvexSubgroup A B u₁ ≤ unitToConvexSubgroup A B u₂ ↔
      B.valuation (IsLocalRing.residue A (u₁ : A)) ≤
        B.valuation (IsLocalRing.residue A (u₂ : A)) := by
  change (A.comapResidue B).valuation ((u₁ : A) : K) ≤
    (A.comapResidue B).valuation ((u₂ : A) : K) ↔ _
  have hu₂0 : ((u₂ : A) : K) ≠ 0 := fun h0 ↦ u₂.ne_zero (Subtype.ext h0)
  have hres₂0 : IsLocalRing.residue A (u₂ : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (u₂ : A)).mpr u₂.isUnit
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr ((A.comapResidue B).valuation.ne_zero_iff.mpr hu₂0)),
    ← map_div₀, ValuationSubring.valuation_le_one_iff,
    ← div_le_one₀ (pos_iff_ne_zero.mpr (B.valuation.ne_zero_iff.mpr hres₂0)),
    ← map_div₀, ValuationSubring.valuation_le_one_iff, mem_comapResidue_iff]
  have hinv : (((u₂⁻¹ : Aˣ) : A) : K) = ((u₂ : A) : K)⁻¹ :=
    mul_left_cancel₀ hu₂0
      ((congr_arg (fun x : A ↦ (x : K)) u₂.mul_inv).trans (mul_inv_cancel₀ hu₂0).symm)
  have hdiv_eq : ((u₁ : A) : K) / ((u₂ : A) : K) = (((u₁ * u₂⁻¹ : Aˣ) : A) : K) := by
    rw [div_eq_mul_inv, Units.val_mul, MulMemClass.coe_mul, hinv]
  have hdivA : ((u₁ : A) : K) / ((u₂ : A) : K) ∈ A := hdiv_eq ▸ ((u₁ * u₂⁻¹ : Aˣ) : A).property
  have hres_div : IsLocalRing.residue A ⟨((u₁ : A) : K) / ((u₂ : A) : K), hdivA⟩ =
      IsLocalRing.residue A (u₁ : A) / IsLocalRing.residue A (u₂ : A) := by
    rw [show (⟨((u₁ : A) : K) / ((u₂ : A) : K), hdivA⟩ : A) = (u₁ * u₂⁻¹ : Aˣ) from
      Subtype.ext hdiv_eq, Units.val_mul, map_mul, div_eq_mul_inv]
    congr 1; apply mul_left_cancel₀ hres₂0
    rw [← map_mul, u₂.mul_inv, map_one, mul_inv_cancel₀ hres₂0]
  exact ⟨fun ⟨_, hB⟩ ↦ hres_div ▸ hB, fun hB ↦ ⟨hdivA, hres_div.symm ▸ hB⟩⟩

private theorem exists_unit_valuation_residue_eq (δ : (B.ValueGroup)ˣ) :
    ∃ u : Aˣ, Units.mk0 (B.valuation (IsLocalRing.residue A (u : A)))
      (B.valuation.ne_zero_iff.mpr
        ((IsLocalRing.residue_ne_zero_iff_isUnit (u : A)).mpr u.isUnit)) = δ := by
  obtain ⟨r, hr⟩ := B.valuation_surjective (δ : B.ValueGroup)
  have hr0 : r ≠ 0 := by rintro rfl; exact δ.ne_zero (by simpa using hr.symm)
  obtain ⟨uK, huK⟩ := A.surjective_unitGroupToResidueFieldUnits (Units.mk0 r hr0)
  refine ⟨A.unitGroupMulEquiv uK, Units.ext ?_⟩
  have hres : IsLocalRing.residue A (A.unitGroupMulEquiv uK : A) = r := by
    change Ideal.Quotient.mk _ (A.unitGroupMulEquiv uK : A) =
      (Units.mk0 r hr0 : IsLocalRing.ResidueField A)
    rw [← A.coe_unitGroupToResidueFieldUnits_apply, huK]
  rw [Units.val_mk0, hres, hr]

private theorem unitToConvexSubgroup_surjective :
    Function.Surjective (unitToConvexSubgroup A B) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨x, hx⟩ := (A.comapResidue B).valuation_surjective (γ : (A.comapResidue B).ValueGroup)
  have hx0 : x ≠ 0 := by rintro rfl; exact γ.ne_zero (by simpa using hx.symm)
  have hAx : A.valuation x = 1 := by
    rw [← (A.comapResidue B).mapOfLE_valuation_apply A (A.comapResidue_le B), hx]
    exact ((A.comapResidue B).mem_convexSubgroupOfLE_iff).mp hγ
  have huK : Units.mk0 x hx0 ∈ A.unitGroup := (A.mem_unitGroup_iff _).mpr hAx
  refine ⟨A.unitGroupMulEquiv ⟨Units.mk0 x hx0, huK⟩, ?_⟩; ext
  change (A.comapResidue B).valuation ((A.unitGroupMulEquiv ⟨Units.mk0 x hx0, huK⟩ : A) : K) = γ
  rw [A.coe_unitGroupMulEquiv_apply, Units.val_mk0, hx]

private theorem unitToConvexSubgroup_choose_eq (u : Aˣ) (δ : (B.ValueGroup)ˣ)
    (hδ : B.valuation (IsLocalRing.residue A (u : A)) = (δ : B.ValueGroup)) :
    unitToConvexSubgroup A B (exists_unit_valuation_residue_eq A B δ).choose =
      unitToConvexSubgroup A B u := by
  have hspec := congr_arg Units.val (exists_unit_valuation_residue_eq A B δ).choose_spec
  rw [Units.val_mk0] at hspec
  exact le_antisymm
    ((unitToConvexSubgroup_le_iff A B _ u).mpr (hspec.trans hδ.symm).le)
    ((unitToConvexSubgroup_le_iff A B u _).mpr (hδ.trans hspec.symm).le)

/-- Canonical order-preserving multiplicative isomorphism `ι_{A, B} : Γ_B^× ≃*o H_{C, A}`
from `(B.ValueGroup)ˣ` onto `(A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B)`,
sending `v_B(res_A(u))` to `v_C(u)` for every `u ∈ Aˣ`. -/
noncomputable def valueGroupUnitsEquivConvexSubgroup :
    (B.ValueGroup)ˣ ≃*o (A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B) := by
  let f : (B.ValueGroup)ˣ →* (A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B) :=
    { toFun := fun δ ↦ unitToConvexSubgroup A B (exists_unit_valuation_residue_eq A B δ).choose
      map_one' := by
        rw [unitToConvexSubgroup_choose_eq A B 1 1 (by simp)]
        ext; change (A.comapResidue B).valuation (1 : K) = 1; simp
      map_mul' := fun δ₁ δ₂ ↦ by
        obtain ⟨u₁, rfl⟩ := exists_unit_valuation_residue_eq A B δ₁
        obtain ⟨u₂, rfl⟩ := exists_unit_valuation_residue_eq A B δ₂
        rw [unitToConvexSubgroup_choose_eq A B u₁ _ (Units.val_mk0 _).symm,
          unitToConvexSubgroup_choose_eq A B u₂ _ (Units.val_mk0 _).symm,
          unitToConvexSubgroup_choose_eq A B (u₁ * u₂) _
            (by rw [Units.val_mul, map_mul, map_mul, Units.val_mul, Units.val_mk0, Units.val_mk0])]
        ext
        change (A.comapResidue B).valuation (((u₁ * u₂ : Aˣ) : A) : K) =
          (A.comapResidue B).valuation ((u₁ : A) : K) * (A.comapResidue B).valuation ((u₂ : A) : K)
        rw [Units.val_mul, MulMemClass.coe_mul, map_mul] }
  have hf_le : ∀ {δ₁ δ₂ : (B.ValueGroup)ˣ}, f δ₁ ≤ f δ₂ ↔ δ₁ ≤ δ₂ := fun {δ₁ δ₂} ↦ by
    obtain ⟨u₁, rfl⟩ := exists_unit_valuation_residue_eq A B δ₁
    obtain ⟨u₂, rfl⟩ := exists_unit_valuation_residue_eq A B δ₂
    change unitToConvexSubgroup A B _ ≤ unitToConvexSubgroup A B _ ↔ _
    rw [unitToConvexSubgroup_choose_eq A B u₁ _ (Units.val_mk0 _).symm,
      unitToConvexSubgroup_choose_eq A B u₂ _ (Units.val_mk0 _).symm,
      unitToConvexSubgroup_le_iff A B, ← Units.val_le_val, Units.val_mk0, Units.val_mk0]
  refine { MulEquiv.ofBijective f ⟨fun a b h ↦ le_antisymm (hf_le.mp h.le) (hf_le.mp h.ge), ?_⟩ with
    map_le_map_iff' := hf_le }
  intro ξ; obtain ⟨u, rfl⟩ := unitToConvexSubgroup_surjective A B ξ
  exact ⟨Units.mk0 (B.valuation (IsLocalRing.residue A (u : A)))
    (B.valuation.ne_zero_iff.mpr ((IsLocalRing.residue_ne_zero_iff_isUnit (u : A)).mpr u.isUnit)),
    unitToConvexSubgroup_choose_eq A B u _ (Units.val_mk0 _).symm⟩

/-- Evaluation of `A.valueGroupUnitsEquivConvexSubgroup B` on the `B`-value of `res_A(u)`. -/
@[simp]
theorem valueGroupUnitsEquivConvexSubgroup_apply_unit (u : Aˣ) :
    ((A.valueGroupUnitsEquivConvexSubgroup B
        (Units.mk0 (B.valuation (IsLocalRing.residue A (u : A)))
          (B.valuation.ne_zero_iff.mpr
            ((IsLocalRing.residue_ne_zero_iff_isUnit (u : A)).mpr u.isUnit))) :
        ((A.comapResidue B).ValueGroup)ˣ) : (A.comapResidue B).ValueGroup) =
      (A.comapResidue B).valuation ((u : A) : K) := by
  have heq : A.valueGroupUnitsEquivConvexSubgroup B
      (Units.mk0 (B.valuation (IsLocalRing.residue A (u : A)))
        (B.valuation.ne_zero_iff.mpr
          ((IsLocalRing.residue_ne_zero_iff_isUnit (u : A)).mpr u.isUnit))) =
      unitToConvexSubgroup A B u :=
    unitToConvexSubgroup_choose_eq A B u _ (Units.val_mk0 _).symm
  rw [heq]; rfl

/-- Canonical order-preserving group embedding
`(B.ValueGroup)ˣ →*o ((A.comapResidue B).ValueGroup)ˣ` into the composite value group. -/
noncomputable def valueGroupConvexEmbedding :
    (B.ValueGroup)ˣ →*o ((A.comapResidue B).ValueGroup)ˣ where
  toFun δ := (A.valueGroupUnitsEquivConvexSubgroup B δ : ((A.comapResidue B).ValueGroup)ˣ)
  map_one' := by simp
  map_mul' _ _ := by simp
  monotone' _ _ h := (OrderHomClass.mono (A.valueGroupUnitsEquivConvexSubgroup B)) h

/-- Evaluation of `A.valueGroupConvexEmbedding B` on a unit `δ : (B.ValueGroup)ˣ`. -/
@[simp]
theorem valueGroupConvexEmbedding_apply (δ : (B.ValueGroup)ˣ) :
    A.valueGroupConvexEmbedding B δ =
      (A.valueGroupUnitsEquivConvexSubgroup B δ : ((A.comapResidue B).ValueGroup)ˣ) := by rfl

/-- Left exactness: `A.valueGroupConvexEmbedding B` is injective. -/
theorem valueGroupConvexEmbedding_injective :
    Function.Injective (A.valueGroupConvexEmbedding B) :=
  Subtype.val_injective.comp (A.valueGroupUnitsEquivConvexSubgroup B).injective

/-- Middle exactness of the value-group short exact sequence:
`range (A.valueGroupConvexEmbedding B) = ker (Units.map ((A.comapResidue B).mapOfLE A _))`. -/
theorem range_valueGroupConvexEmbedding_eq_ker :
    (A.valueGroupConvexEmbedding B).toMonoidHom.range =
      (Units.map ((A.comapResidue B).mapOfLE A (A.comapResidue_le B)).toMonoidHom).ker := by
  ext γ; rw [MonoidHom.mem_range, MonoidHom.mem_ker, Units.ext_iff]
  change (∃ δ : (B.ValueGroup)ˣ, (A.valueGroupUnitsEquivConvexSubgroup B δ :
    ((A.comapResidue B).ValueGroup)ˣ) = γ) ↔
    (A.comapResidue B).mapOfLE A (A.comapResidue_le B) γ = 1
  rw [← (A.comapResidue B).mem_convexSubgroupOfLE_iff]
  exact ⟨fun ⟨δ, h⟩ ↦ h ▸ (A.valueGroupUnitsEquivConvexSubgroup B δ).property,
    fun hγ ↦ ⟨(A.valueGroupUnitsEquivConvexSubgroup B).symm ⟨γ, hγ⟩, by simp⟩⟩

end ValueGroupExactSequence

end ValuationSubring

/-! ### 4. Cross-sectioned lexicographic composite valuations -/

namespace Valuation

section LexComposite

variable {K Γ₀ Δ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Δ₀]

private theorem lexComposite_norm_val (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ) {x : K} (hx : x ≠ 0) :
    v (x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ)) = 1 := by
  rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hs]
  exact mul_inv_cancel₀ (v.ne_zero_iff.mpr hx)

/-- For `x ≠ 0` and a section `s` of `v`, `x * (s (v x))⁻¹` belongs to `v.valuationSubring`. -/
theorem lexComposite_norm_mem (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ) {x : K} (hx : x ≠ 0) :
    x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ) ∈ v.valuationSubring :=
  (lexComposite_norm_val v s hs hx).le

/-- For `x ≠ 0` and a section `s` of `v`, the residue of `x * (s (v x))⁻¹` is nonzero. -/
theorem lexComposite_norm_residue_ne_zero (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ) {x : K} (hx : x ≠ 0) :
    IsLocalRing.residue v.valuationSubring
      ⟨x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ),
        v.lexComposite_norm_mem s hs hx⟩ ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  have hinv_mem : (x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ))⁻¹ ∈
      v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, lexComposite_norm_val v s hs hx, inv_one]
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨_, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ (mul_ne_zero hx (Units.ne_zero _)))⟩

private noncomputable def lexCompositeUnit (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) {x : K} (hx : x ≠ 0) :
    Lex (Γ₀ˣ × Δ₀ˣ) :=
  toLex (Units.mk0 (v x) (v.ne_zero_iff.mpr hx),
    Units.mk0 (w (IsLocalRing.residue v.valuationSubring
      ⟨x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ),
        v.lexComposite_norm_mem s hs hx⟩))
      (w.ne_zero_iff.mpr (v.lexComposite_norm_residue_ne_zero s hs hx)))

private noncomputable def lexCompositeFun (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) (x : K) :
    WithZero (Lex (Γ₀ˣ × Δ₀ˣ)) := by
  classical exact if hx : x = 0 then 0 else (lexCompositeUnit v s hs w hx : _)

private theorem lexCompositeFun_zero (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    lexCompositeFun v s hs w 0 = 0 := by classical exact dite_eq_left_of_eq_true (eq_true rfl)

private theorem lexCompositeFun_of_ne_zero (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) {x : K} (hx : x ≠ 0) :
    lexCompositeFun v s hs w x = (lexCompositeUnit v s hs w hx : _) := by
  classical exact dite_eq_right_of_eq_false (eq_false hx)

private theorem lexCompositeFun_one (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    lexCompositeFun v s hs w 1 = 1 := by
  rw [lexCompositeFun_of_ne_zero v s hs w one_ne_zero, ← WithZero.coe_one, WithZero.coe_inj]
  change toLex _ = toLex (1, 1); rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have h1 : Units.mk0 (v 1) (v.ne_zero_iff.mpr one_ne_zero) = 1 := by ext; simp
  refine ⟨h1, Units.ext ?_⟩; rw [Units.val_mk0, Units.val_one]
  have hsub : (⟨(1 : K) * ((s (Units.mk0 (v 1) (v.ne_zero_iff.mpr one_ne_zero)))⁻¹ : Kˣ),
      v.lexComposite_norm_mem s hs one_ne_zero⟩ : v.valuationSubring) = 1 := by
    ext; change (1 : K) * ((s (Units.mk0 (v 1) (v.ne_zero_iff.mpr one_ne_zero)))⁻¹ : Kˣ) = 1
    rw [h1, map_one, inv_one, Units.val_one, mul_one]
  rw [hsub, map_one, map_one]

private theorem lexCompositeFun_mul (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) (x y : K) :
    lexCompositeFun v s hs w (x * y) =
      lexCompositeFun v s hs w x * lexCompositeFun v s hs w y := by
  rcases eq_or_ne x 0 with rfl | hx; · rw [zero_mul, lexCompositeFun_zero, zero_mul]
  rcases eq_or_ne y 0 with rfl | hy; · rw [mul_zero, lexCompositeFun_zero, mul_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [lexCompositeFun_of_ne_zero v s hs w hxy, lexCompositeFun_of_ne_zero v s hs w hx,
    lexCompositeFun_of_ne_zero v s hs w hy, ← WithZero.coe_mul, WithZero.coe_inj]
  change toLex _ = toLex _ * toLex _
  rw [← toLex_mul, EmbeddingLike.apply_eq_iff_eq, Prod.mul_def, Prod.mk.injEq]
  have hγ : Units.mk0 (v (x * y)) (v.ne_zero_iff.mpr hxy) =
      Units.mk0 (v x) (v.ne_zero_iff.mpr hx) * Units.mk0 (v y) (v.ne_zero_iff.mpr hy) :=
    Units.ext (v.map_mul x y)
  refine ⟨hγ, Units.ext ?_⟩
  rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, ← map_mul, ← map_mul]
  congr 2; ext; simp only [MulMemClass.coe_mul]; rw [hγ, map_mul, mul_inv_rev, Units.val_mul]; ring

private theorem lexCompositeFun_add_le_of_le (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x + y ≠ 0) (hle : v x ≤ v y) :
    lexCompositeFun v s hs w (x + y) ≤
      max (lexCompositeFun v s hs w x) (lexCompositeFun v s hs w y) := by
  rw [lexCompositeFun_of_ne_zero v s hs w hxy, lexCompositeFun_of_ne_zero v s hs w hx,
    lexCompositeFun_of_ne_zero v s hs w hy]
  set γx := Units.mk0 (v x) (v.ne_zero_iff.mpr hx); set γy := Units.mk0 (v y) (v.ne_zero_iff.mpr hy)
  set γxy := Units.mk0 (v (x + y)) (v.ne_zero_iff.mpr hxy)
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hvxy : v (x + y) = v y := by rw [add_comm, v.map_add_eq_of_lt_left hlt]
    have hγxy : γxy = γy := Units.ext hvxy
    refine le_trans (WithZero.coe_le_coe.mpr (le_of_eq ?_)) (le_max_right _ _)
    change toLex (γxy, _) = toLex (γy, _)
    rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    refine ⟨hγxy, Units.ext ?_⟩; rw [Units.val_mk0, Units.val_mk0]; congr 1
    have hx_lt : v (x * ((s γy)⁻¹ : Kˣ)) < 1 := by
      rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hs γy, ← div_eq_mul_inv]
      exact (div_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hy))).mpr hlt
    have hx_max : (⟨x * ((s γy)⁻¹ : Kˣ), hx_lt.le⟩ : v.valuationSubring) ∈
        IsLocalRing.maximalIdeal v.valuationSubring := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
      exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).mp hx_lt
    have hadd_sub :
        (⟨(x + y) * ((s γxy)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hxy⟩ : v.valuationSubring) =
          ⟨x * ((s γy)⁻¹ : Kˣ), hx_lt.le⟩ +
            ⟨y * ((s γy)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hy⟩ := by
      ext; simp only [AddMemClass.coe_add, hγxy, add_mul]
    rw [hadd_sub, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr hx_max, zero_add]
  · rcases lt_or_eq_of_le ((v.map_add x y).trans (max_le heq.le le_rfl)) with hvlt | hveq
    · refine le_trans (WithZero.coe_le_coe.mpr ?_) (le_max_right _ _)
      change toLex (γxy, _) ≤ toLex (γy, _)
      exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Units.val_lt_val.mp hvlt)))
    · have hγxy : γxy = γy := Units.ext hveq; have hγx : γx = γy := Units.ext heq
      have hadd_sub :
          (⟨(x + y) * ((s γxy)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hxy⟩ : v.valuationSubring) =
            ⟨x * ((s γx)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hx⟩ +
              ⟨y * ((s γy)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hy⟩ := by
        ext; simp only [AddMemClass.coe_add, hγxy, hγx, add_mul]
      have hw_le := w.map_add
        (IsLocalRing.residue _ ⟨x * ((s γx)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hx⟩)
        (IsLocalRing.residue _ ⟨y * ((s γy)⁻¹ : Kˣ), v.lexComposite_norm_mem s hs hy⟩)
      rw [← map_add, ← hadd_sub] at hw_le
      rcases le_max_iff.mp hw_le with hwx | hwy
      · refine le_trans (WithZero.coe_le_coe.mpr ?_) (le_max_left _ _)
        change toLex (γxy, _) ≤ toLex (γx, _)
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hγxy.trans hγx.symm, Units.val_le_val.mp hwx⟩)
      · refine le_trans (WithZero.coe_le_coe.mpr ?_) (le_max_right _ _)
        change toLex (γxy, _) ≤ toLex (γy, _)
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hγxy, Units.val_le_val.mp hwy⟩)

/-- The *lexicographic composite valuation* `v ∘_s w : K → WithZero (Lex (Γ₀ˣ × Δ₀ˣ))`
constructed from `v : Valuation K Γ₀`, a multiplicative section `s : Γ₀ˣ →* Kˣ` satisfying
`∀ γ, v (s γ) = γ`, and `w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀`. -/
noncomputable def lexComposite (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    Valuation K (WithZero (Lex (Γ₀ˣ × Δ₀ˣ))) where
  toFun := lexCompositeFun v s hs w
  map_zero' := lexCompositeFun_zero v s hs w
  map_one' := lexCompositeFun_one v s hs w
  map_mul' := lexCompositeFun_mul v s hs w
  map_add_le_max' x y := by
    rcases eq_or_ne x 0 with rfl | hx; · rw [zero_add]; exact le_max_right _ _
    rcases eq_or_ne y 0 with rfl | hy; · rw [add_zero]; exact le_max_left _ _
    rcases eq_or_ne (x + y) 0 with hxy0 | hxy; · rw [hxy0, lexCompositeFun_zero]; exact zero_le
    rcases le_total (v x) (v y) with hle | hle
    · exact lexCompositeFun_add_le_of_le v s hs w hx hy hxy hle
    · rw [add_comm, max_comm]
      exact lexCompositeFun_add_le_of_le v s hs w hy hx (by rwa [add_comm]) hle

/-- Pointwise piecewise formula for `Valuation.lexComposite`. -/
theorem lexComposite_def (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ) (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) (x : K) :
    v.lexComposite s hs w x = by
      classical exact if hx : x = 0 then 0 else ((toLex (Units.mk0 (v x) (v.ne_zero_iff.mpr hx),
        Units.mk0 (w (IsLocalRing.residue v.valuationSubring
          ⟨x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ),
            v.lexComposite_norm_mem s hs hx⟩))
          (w.ne_zero_iff.mpr (v.lexComposite_norm_residue_ne_zero s hs hx))) :
        Lex (Γ₀ˣ × Δ₀ˣ)) : WithZero (Lex (Γ₀ˣ × Δ₀ˣ))) := by rfl

/-- Evaluation of `Valuation.lexComposite` at `0`. -/
@[simp, grind =]
theorem lexComposite_zero (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ) (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    v.lexComposite s hs w 0 = 0 := (v.lexComposite s hs w).map_zero

/-- Explicit evaluation of `Valuation.lexComposite` on a nonzero field element `x ≠ 0`. -/
theorem lexComposite_apply_of_ne_zero (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) {x : K} (hx : x ≠ 0) :
    v.lexComposite s hs w x = ((toLex (Units.mk0 (v x) (v.ne_zero_iff.mpr hx),
      Units.mk0 (w (IsLocalRing.residue v.valuationSubring
        ⟨x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ),
          v.lexComposite_norm_mem s hs hx⟩))
        (w.ne_zero_iff.mpr (v.lexComposite_norm_residue_ne_zero s hs hx))) :
      Lex (Γ₀ˣ × Δ₀ˣ)) : WithZero (Lex (Γ₀ˣ × Δ₀ˣ))) :=
  lexCompositeFun_of_ne_zero v s hs w hx

/-- On any section value `s γ` (`γ : Γ₀ˣ`), `v.lexComposite s hs w` evaluates to `toLex (γ, 1)`. -/
@[simp, grind =]
theorem lexComposite_section_apply (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) (γ : Γ₀ˣ) :
    v.lexComposite s hs w (s γ : K) =
      ((toLex (γ, (1 : Δ₀ˣ)) : Lex (Γ₀ˣ × Δ₀ˣ)) : WithZero (Lex (Γ₀ˣ × Δ₀ˣ))) := by
  rw [v.lexComposite_apply_of_ne_zero s hs w (s γ).ne_zero, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have hγ : Units.mk0 (v (s γ : K)) (v.ne_zero_iff.mpr (s γ).ne_zero) = γ := Units.ext (hs γ)
  refine ⟨hγ, Units.ext ?_⟩; rw [Units.val_mk0, Units.val_one]
  have hsub :
      (⟨(s γ : K) * ((s (Units.mk0 (v (s γ : K)) (v.ne_zero_iff.mpr (s γ).ne_zero)))⁻¹ : Kˣ),
          v.lexComposite_norm_mem s hs (s γ).ne_zero⟩ : v.valuationSubring) = 1 := by
    ext
    change (s γ : K) * ((s (Units.mk0 (v (s γ : K)) (v.ne_zero_iff.mpr (s γ).ne_zero)))⁻¹ : Kˣ) = 1
    rw [hγ]; exact Units.mul_inv (s γ)
  rw [hsub, map_one, map_one]

/-- The valuation subring of `v.lexComposite s hs w` equals
`v.valuationSubring.comapResidue w.valuationSubring`, independently of the section `s`. -/
@[simp]
theorem valuationSubring_lexComposite (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    (v.lexComposite s hs w).valuationSubring =
      v.valuationSubring.comapResidue w.valuationSubring := by
  ext x; rw [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comapResidue_iff]
  by_cases hx : x = 0
  · subst hx; simp only [lexComposite_zero, zero_le, true_iff]
    exact ⟨v.valuationSubring.zero_mem,
      by change IsLocalRing.residue _ 0 ∈ _; rw [map_zero]; exact w.valuationSubring.zero_mem⟩
  · rw [v.lexComposite_apply_of_ne_zero s hs w hx,
      ← (WithZero.coe_one : ((1 : Lex (Γ₀ˣ × Δ₀ˣ)) : WithZero (Lex (Γ₀ˣ × Δ₀ˣ))) = 1),
      WithZero.coe_le_coe]
    change toLex _ ≤ toLex (1, 1) ↔ _; rw [Prod.Lex.toLex_le_toLex]
    have hnorm_eq (hγ1 : Units.mk0 (v x) (v.ne_zero_iff.mpr hx) = 1)
        (hxmem : x ∈ v.valuationSubring) :
        (⟨x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ),
            v.lexComposite_norm_mem s hs hx⟩ : v.valuationSubring) = ⟨x, hxmem⟩ := by
      ext; change x * ((s (Units.mk0 (v x) (v.ne_zero_iff.mpr hx)))⁻¹ : Kˣ) = x
      rw [hγ1, map_one, inv_one, Units.val_one, mul_one]
    constructor
    · rintro (hlt | ⟨hγ1, hle⟩)
      · have hvlt : v x < 1 := Units.val_lt_val.mpr hlt
        have hxmax : (⟨x, hvlt.le⟩ : v.valuationSubring) ∈
            IsLocalRing.maximalIdeal v.valuationSubring := by
          rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
          exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).mp hvlt
        exact ⟨hvlt.le, by
          rw [(IsLocalRing.residue_eq_zero_iff _).mpr hxmax]; exact w.valuationSubring.zero_mem⟩
      · have hveq : v x = 1 := congr_arg Units.val hγ1
        exact ⟨hveq.le, (Valuation.mem_valuationSubring_iff _ _).mpr
          (hnorm_eq hγ1 hveq.le ▸ Units.val_le_val.mpr hle)⟩
    · rintro ⟨hxmem, hwmem⟩
      rw [Valuation.mem_valuationSubring_iff] at hxmem hwmem
      rcases lt_or_eq_of_le hxmem with hvlt | hveq
      · exact Or.inl (Units.val_lt_val.mp hvlt)
      · have hγ1 : Units.mk0 (v x) (v.ne_zero_iff.mpr hx) = 1 := Units.ext hveq
        refine Or.inr ⟨hγ1, Units.val_le_val.mp ?_⟩
        rw [Units.val_mk0, Units.val_one, hnorm_eq hγ1 hxmem]; exact hwmem

end LexComposite

end Valuation

/-! ### 5. Rank-two composite valuation witness on `RatFunc ℚ` -/

namespace RatFunc

open IsDedekindDomain Polynomial WithZero

/-- Height-one prime ideal `Ideal.span {2}` of `ℤ`. -/
def twoPrime : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (by decide : (2 : ℤ) ≠ 0)

/-- The `X`-adic valuation on `RatFunc ℚ` with value group `ℤᵐ⁰`. -/
noncomputable def xAdicValuation : Valuation (RatFunc ℚ) ℤᵐ⁰ :=
  (Polynomial.idealX ℚ).valuation (RatFunc ℚ)

/-- Definitional unfolding of `RatFunc.xAdicValuation`. -/
theorem xAdicValuation_def : xAdicValuation = (Polynomial.idealX ℚ).valuation (RatFunc ℚ) := by rfl

/-- Multiplicative cross-section `(ℤᵐ⁰)ˣ →* (RatFunc ℚ)ˣ` sending `exp (-n)` to `X^n`. -/
noncomputable def xAdicSection : (ℤᵐ⁰)ˣ →* (RatFunc ℚ)ˣ where
  toFun γ := (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ (-WithZero.log (γ : ℤᵐ⁰))
  map_one' := by simp
  map_mul' γ₁ γ₂ := by rw [Units.val_mul, WithZero.log_mul γ₁.ne_zero γ₂.ne_zero, neg_add, zpow_add]

/-- Definitional formula for `RatFunc.xAdicSection`. -/
theorem xAdicSection_def (γ : (ℤᵐ⁰)ˣ) :
    (xAdicSection γ : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ (-WithZero.log (γ : ℤᵐ⁰)) := by
  change (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^
    (-WithZero.log (γ : ℤᵐ⁰)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) = _
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Right-inverse property `xAdicValuation (xAdicSection γ) = γ` for every `γ : (ℤᵐ⁰)ˣ`. -/
@[simp]
theorem xAdicSection_spec (γ : (ℤᵐ⁰)ˣ) : xAdicValuation (xAdicSection γ : RatFunc ℚ) = γ := by
  rw [xAdicSection_def, xAdicValuation_def, map_zpow₀, Polynomial.valuation_X_eq_neg_one,
    ← WithZero.exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one, WithZero.exp_log γ.ne_zero]

private noncomputable def ratToXAdicSubring : ℚ →+* xAdicValuation.valuationSubring :=
  ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C).codRestrict
    xAdicValuation.valuationSubring.toSubring fun _ ↦
      (Valuation.mem_valuationSubring_iff _ _).mpr ((Polynomial.idealX ℚ).valuation_le_one _)

private noncomputable def ratToXAdicResidue :
    ℚ →+* IsLocalRing.ResidueField xAdicValuation.valuationSubring :=
  (IsLocalRing.residue _).comp ratToXAdicSubring

private theorem residue_algebraMap_eq_ratToXAdicResidue (p : ℚ[X]) :
    IsLocalRing.residue xAdicValuation.valuationSubring
      ⟨algebraMap ℚ[X] (RatFunc ℚ) p,
        (Valuation.mem_valuationSubring_iff _ _).mpr ((Polynomial.idealX ℚ).valuation_le_one p)⟩ =
      ratToXAdicResidue (p.coeff 0) := by
  rw [← sub_eq_zero]
  change IsLocalRing.residue _ _ - IsLocalRing.residue _ (ratToXAdicSubring (p.coeff 0)) = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff,
    ← xAdicValuation.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
  change (Polynomial.idealX ℚ).valuation (RatFunc ℚ)
    (algebraMap ℚ[X] (RatFunc ℚ) p - algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (p.coeff 0))) < 1
  rw [← map_sub]; exact ((Polynomial.idealX ℚ).valuation_lt_one_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr Polynomial.X_dvd_sub_C)

/-- Canonical ring isomorphism `κ(𝒪_{v_X}) ≃+* ℚ` via evaluation at `X = 0`. -/
noncomputable def xAdicResidueFieldEquiv :
    IsLocalRing.ResidueField xAdicValuation.valuationSubring ≃+* ℚ :=
  (RingEquiv.ofBijective ratToXAdicResidue
    ⟨RingHom.injective ratToXAdicResidue, fun r ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      obtain ⟨n, d, hnd⟩ := (Polynomial.idealX ℚ).exists_primeCompl_mul_eq_of_integer
        (x : RatFunc ℚ) ((Valuation.mem_valuationSubring_iff _ _).mp x.property)
      have hmem (q : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) q ∈ xAdicValuation.valuationSubring :=
        (Valuation.mem_valuationSubring_iff _ _).mpr ((Polynomial.idealX ℚ).valuation_le_one q)
      have hres_mul := congr_arg (IsLocalRing.residue _)
        (Subtype.ext hnd : x * ⟨algebraMap ℚ[X] (RatFunc ℚ) (d : ℚ[X]), hmem d⟩ =
          ⟨algebraMap ℚ[X] (RatFunc ℚ) n, hmem n⟩)
      rw [map_mul, residue_algebraMap_eq_ratToXAdicResidue,
        residue_algebraMap_eq_ratToXAdicResidue] at hres_mul
      have hd0 : (d : ℚ[X]).coeff 0 ≠ 0 := fun hc0 ↦
        d.property (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr hc0))
      refine ⟨n.coeff 0 / (d : ℚ[X]).coeff 0, ?_⟩; rw [map_div₀]
      exact (eq_div_of_mul_eq ((map_ne_zero_iff _ (RingHom.injective _)).mpr hd0) hres_mul).symm⟩
  ).symm

/-- The `2`-adic valuation transported to `IsLocalRing.ResidueField xAdicValuation.valuationSubring`
along `xAdicResidueFieldEquiv`. -/
noncomputable def xAdicResidueTwoAdicValuation :
    Valuation (IsLocalRing.ResidueField xAdicValuation.valuationSubring) ℤᵐ⁰ :=
  (twoPrime.valuation ℚ).comap xAdicResidueFieldEquiv.toRingHom

/-- The rank-two lexicographic composite valuation on `RatFunc ℚ` obtained by composing the
`X`-adic valuation (with section `X^n`) and the `2`-adic valuation on `ℚ`. -/
noncomputable def xAdicTwoAdicCompositeValuation :
    Valuation (RatFunc ℚ) (WithZero (Lex ((ℤᵐ⁰)ˣ × (ℤᵐ⁰)ˣ))) :=
  xAdicValuation.lexComposite xAdicSection xAdicSection_spec xAdicResidueTwoAdicValuation

/-- Composite valuation subring of `RatFunc ℚ` associated to `xAdicTwoAdicCompositeValuation`. -/
noncomputable def xAdicTwoAdicValuationSubring : ValuationSubring (RatFunc ℚ) :=
  Valuation.valuationSubring
    (K := RatFunc ℚ) (Γ := WithZero (Lex ((ℤᵐ⁰)ˣ × (ℤᵐ⁰)ˣ))) xAdicTwoAdicCompositeValuation

private theorem ringKrullDim_valuationSubring_heightOneSpectrum
    {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    (v : HeightOneSpectrum R) : ringKrullDim (v.valuation L).valuationSubring = 1 := by
  have heq := v.valuationSubringAtPrime_eq_valuationSubring (K := L)
  have hne : v.valuationSubringAtPrime L ≠ ⊤ := by
    rw [heq, ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]; exact inferInstance
  exact heq ▸ ValuationSubring.ringKrullDim_eq_one_of_krullDimLE_one_of_ne_top hne

/-- The composite valuation subring `RatFunc.xAdicTwoAdicValuationSubring` of `RatFunc ℚ`
composing the `X`-adic valuation (section `X^n`) and `2`-adic valuation has Krull dimension `2`. -/
theorem ringKrullDim_xAdicTwoAdicValuationSubring :
    ringKrullDim xAdicTwoAdicValuationSubring = 2 := by
  have hsub : xAdicTwoAdicValuationSubring =
      xAdicValuation.valuationSubring.comapResidue
        xAdicResidueTwoAdicValuation.valuationSubring :=
    Valuation.valuationSubring_lexComposite
      xAdicValuation xAdicSection xAdicSection_spec xAdicResidueTwoAdicValuation
  rw [hsub]; refine ValuationSubring.ringKrullDim_comapResidue_eq_two _ _
    (ringKrullDim_valuationSubring_heightOneSpectrum (Polynomial.idealX ℚ)) ?_
  have hcomap : xAdicResidueTwoAdicValuation.valuationSubring =
      (twoPrime.valuation ℚ).valuationSubring.comap xAdicResidueFieldEquiv.toRingHom := rfl
  let hequiv : (xAdicResidueTwoAdicValuation.valuationSubring : Type _) ≃+*
      (twoPrime.valuation ℚ).valuationSubring :=
    { toFun := fun x ↦ ⟨xAdicResidueFieldEquiv x.val, by
        have hx : x.val ∈ (twoPrime.valuation ℚ).valuationSubring.comap
            xAdicResidueFieldEquiv.toRingHom := hcomap ▸ x.property
        exact ValuationSubring.mem_comap.mp hx⟩
      invFun := fun y ↦ ⟨xAdicResidueFieldEquiv.symm y.val, by
        rw [hcomap, ValuationSubring.mem_comap]
        change xAdicResidueFieldEquiv (xAdicResidueFieldEquiv.symm y.val) ∈ _
        rw [xAdicResidueFieldEquiv.apply_symm_apply]; exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (xAdicResidueFieldEquiv.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (xAdicResidueFieldEquiv.apply_symm_apply y.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul xAdicResidueFieldEquiv x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add xAdicResidueFieldEquiv x.val y.val) }
  rw [RingEquiv.ringKrullDim hequiv]
  exact ringKrullDim_valuationSubring_heightOneSpectrum twoPrime

end RatFunc
