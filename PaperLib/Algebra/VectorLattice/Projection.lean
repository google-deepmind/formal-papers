module

public import PaperLib.Algebra.VectorLattice.Completeness

/-!
# Lateral Completeness, Universal Completeness, and the Projection Property

Reusable Riesz-space theory of lateral completeness, universal completeness, the projection
property, and order-dense majorization built on `PaperLib.Algebra.VectorLattice.Completeness`,
proved unconditionally under standard Lean axioms:

1. **Lateral and universal completeness**: `PaperLib.VectorLattice.IsLaterallyComplete`,
   `PaperLib.VectorLattice.isLaterallyComplete_iff_indexed`,
   `PaperLib.VectorLattice.IsBoundedlyLaterallyComplete`,
   `PaperLib.VectorLattice.IsUniversallyComplete`, product stability, and transfer to bands.
2. **Projection property and band characterizations**:
   `PaperLib.VectorLattice.HasProjectionProperty`,
   `PaperLib.VectorLattice.isProjectionBand_iff_forall_isLUB_Icc_nonneg`,
   `PaperLib.VectorLattice.isProjectionBand_iff_exists_compl_isOrderIdeal`,
   `PaperLib.VectorLattice.IsDedekindComplete.hasProjectionProperty`, and product stability.
3. **Veksler–Geiler and Aliprantis–Burkinshaw theorems**:
   `PaperLib.VectorLattice.IsLaterallyComplete.hasPrincipalProjectionProperty` (every Archimedean
   laterally complete real vector lattice has the principal projection property) and
   `PaperLib.VectorLattice.IsOrderDense.majorizes_of_isLaterallyComplete` (Aliprantis–Burkinshaw
   Theorem 7.15: any order-dense laterally complete Riesz subspace of an Archimedean real vector
   lattice majorizes it).
4. **Non-vacuity and separation witnesses**: positive witnesses on `ℝ`, `ℝ × ℝ`, and `ι → ℝ`, and
   the separation witness `c₀₀ = ℕ →₀ ℝ` (boundedly laterally complete, hence Dedekind complete,
   yet not laterally complete).

## Main definitions

- `PaperLib.VectorLattice.IsLaterallyComplete`: every nonempty pairwise disjoint set of nonnegative
  elements has a supremum.
- `PaperLib.VectorLattice.IsBoundedlyLaterallyComplete`: every nonempty bounded-above pairwise
  disjoint set of nonnegative elements has a supremum.
- `PaperLib.VectorLattice.IsUniversallyComplete`: both Dedekind complete and laterally complete.
- `PaperLib.VectorLattice.HasProjectionProperty`: every band is a projection band.

## Main results

- `PaperLib.VectorLattice.IsLaterallyComplete.lub_of_indexed`,
  `PaperLib.VectorLattice.isLaterallyComplete_iff_indexed`,
  `PaperLib.VectorLattice.IsLaterallyComplete.prod`,
  `PaperLib.VectorLattice.IsUniversallyComplete.prod`,
  `PaperLib.VectorLattice.isLaterallyComplete_of_orderLinearEquiv`,
  `PaperLib.VectorLattice.isLaterallyComplete_of_isBand_range`
- `PaperLib.VectorLattice.HasProjectionProperty.hasPrincipalProjectionProperty`,
  `PaperLib.VectorLattice.hasProjectionProperty_of_orderLinearEquiv`,
  `PaperLib.VectorLattice.isProjectionBand_iff_forall_isLUB_Icc_nonneg`,
  `PaperLib.VectorLattice.isProjectionBand_iff_exists_compl_isOrderIdeal`,
  `PaperLib.VectorLattice.IsDedekindComplete.hasProjectionProperty`,
  `PaperLib.VectorLattice.HasProjectionProperty.prod`
- `PaperLib.VectorLattice.IsLaterallyComplete.hasPrincipalProjectionProperty`,
  `PaperLib.VectorLattice.IsOrderDense.majorizes_of_isLaterallyComplete`
- `PaperLib.VectorLattice.isLaterallyComplete_real`,
  `PaperLib.VectorLattice.isLaterallyComplete_pi`,
  `PaperLib.VectorLattice.isUniversallyComplete_real`,
  `PaperLib.VectorLattice.hasProjectionProperty_real`,
  `PaperLib.VectorLattice.not_isLaterallyComplete_finsupp`

## References

- C. D. Aliprantis and O. Burkinshaw, *Locally Solid Riesz Spaces with Applications to
  Economics*, 2nd ed., Mathematical Surveys and Monographs, Vol. 105, American Mathematical
  Society, Providence, RI, 2003 (`doi:10.1090/surv/105`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, Dordrecht, 2006
  (`doi:10.1007/978-1-4020-5008-4`).
- W. A. J. Luxemburg and A. C. Zaanen, *Riesz Spaces I*, North-Holland Mathematical Library,
  North-Holland, Amsterdam, 1971 (`ISBN 978-0-7204-2451-5`).
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Grundlehren der mathematischen
  Wissenschaften, Vol. 215, Springer-Verlag, Berlin, 1974 (`doi:10.1007/978-3-642-65970-6`).
- A. I. Veksler and V. A. Geiler, *Order and disjoint completeness of linear partially ordered
  spaces*, Siberian Math. J. **13** (1972), 30–35 (`doi:10.1007/bf00967633`).
* Mohamed Habibi, Hamza Hafsi, *On the Transfer of Completeness and Projection Properties in
  Truncated Vector Lattices*, arXiv:2505.24484 (2025) (source licensed under CC BY 4.0).

## Tags

vector lattice, Riesz space, lateral completeness, universal completeness, projection property,
principal projection property, projection band, order-dense majorization
-/

public section

namespace PaperLib.VectorLattice

open _root_.VectorLattice

/-! ### Lateral Completeness and Universal Completeness -/

section LateralAndUniversalDefs

section Defs
variable {E : Type*}

variable (E) in
/-- A lattice-ordered abelian group `E` is *laterally complete* if every nonempty pairwise
disjoint set of nonnegative elements admits a supremum in `E`. -/
@[expose] def IsLaterallyComplete [AddCommGroup E] [Lattice E] : Prop :=
  ∀ S : Set E, S.Nonempty → (∀ x ∈ S, 0 ≤ x) → S.Pairwise Disjoint → ∃ s : E, IsLUB S s

lemma isLaterallyComplete_def [AddCommGroup E] [Lattice E] :
    IsLaterallyComplete E =
      (∀ S : Set E, S.Nonempty → (∀ x ∈ S, 0 ≤ x) → S.Pairwise Disjoint →
        ∃ s : E, IsLUB S s) := rfl

@[grind =]
lemma isLaterallyComplete_iff [AddCommGroup E] [Lattice E] :
    IsLaterallyComplete E ↔
      ∀ S : Set E, S.Nonempty → (∀ x ∈ S, 0 ≤ x) → S.Pairwise Disjoint →
        ∃ s : E, IsLUB S s := Iff.rfl

variable (E) in
/-- A lattice-ordered abelian group `E` is *boundedly laterally complete* if every nonempty
bounded-above pairwise disjoint set of nonnegative elements admits a supremum in `E`. -/
@[expose] def IsBoundedlyLaterallyComplete [AddCommGroup E] [Lattice E] : Prop :=
  ∀ S : Set E, S.Nonempty → BddAbove S → (∀ x ∈ S, 0 ≤ x) → S.Pairwise Disjoint →
    ∃ s : E, IsLUB S s

lemma isBoundedlyLaterallyComplete_def [AddCommGroup E] [Lattice E] :
    IsBoundedlyLaterallyComplete E =
      (∀ S : Set E, S.Nonempty → BddAbove S → (∀ x ∈ S, 0 ≤ x) → S.Pairwise Disjoint →
        ∃ s : E, IsLUB S s) := rfl

@[grind =]
lemma isBoundedlyLaterallyComplete_iff [AddCommGroup E] [Lattice E] :
    IsBoundedlyLaterallyComplete E ↔
      ∀ S : Set E, S.Nonempty → BddAbove S → (∀ x ∈ S, 0 ≤ x) → S.Pairwise Disjoint →
        ∃ s : E, IsLUB S s := Iff.rfl

variable (E) in
/-- A lattice-ordered abelian group `E` is *universally complete* if it is both Dedekind complete
and laterally complete. -/
@[expose] def IsUniversallyComplete [AddCommGroup E] [Lattice E] : Prop :=
  IsDedekindComplete E ∧ IsLaterallyComplete E

lemma isUniversallyComplete_def [AddCommGroup E] [Lattice E] :
    IsUniversallyComplete E = (IsDedekindComplete E ∧ IsLaterallyComplete E) := rfl

@[simp, grind =]
lemma isUniversallyComplete_iff [AddCommGroup E] [Lattice E] :
    IsUniversallyComplete E ↔ IsDedekindComplete E ∧ IsLaterallyComplete E := Iff.rfl

end Defs

section LateralLemmas
variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- Lateral completeness yields suprema for nonempty pairwise disjoint indexed families in any
universe. -/
theorem IsLaterallyComplete.lub_of_indexed (hL : IsLaterallyComplete E) {ι : Type*} [Nonempty ι]
    (x : ι → E) (hx0 : ∀ i, 0 ≤ x i) (hxdisj : Pairwise (fun i j ↦ Disjoint (x i) (x j))) :
    ∃ s : E, IsLUB (Set.range x) s :=
  hL (Set.range x) (Set.range_nonempty x) (by rintro _ ⟨i, rfl⟩; exact hx0 i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact hxdisj fun heq ↦ hij (congrArg x heq))

end LateralLemmas

/-- Equivalence of `IsLaterallyComplete` with nonempty indexed pairwise disjoint families in the
universe of `E`. -/
theorem isLaterallyComplete_iff_indexed.{u} {E : Type u} [AddCommGroup E] [Lattice E] :
    IsLaterallyComplete E ↔
      ∀ (ι : Type u) [Nonempty ι] (x : ι → E),
        (∀ i, 0 ≤ x i) → Pairwise (fun i j ↦ Disjoint (x i) (x j)) →
          ∃ s : E, IsLUB (Set.range x) s := by
  refine ⟨fun hL ι _ x hx0 hdisj ↦ hL.lub_of_indexed x hx0 hdisj, fun hind S hSne hS0 hSdisj ↦ ?_⟩
  have hne : Nonempty ↥S := hSne.to_subtype
  obtain ⟨s, hs⟩ := hind ↥S Subtype.val (fun a ↦ hS0 a.val a.property)
    (fun a b hab ↦ hSdisj a.property b.property (Subtype.coe_ne_coe.mpr hab))
  rw [Subtype.range_coe_subtype] at hs
  exact ⟨s, hs⟩

section LateralLemmas
variable {E : Type*} [AddCommGroup E] [Lattice E]

theorem IsLaterallyComplete.toIsBoundedlyLaterallyComplete (hL : IsLaterallyComplete E) :
    IsBoundedlyLaterallyComplete E := fun S hne _ hS0 hdisj ↦ hL S hne hS0 hdisj

theorem IsDedekindComplete.toIsBoundedlyLaterallyComplete (hD : IsDedekindComplete E) :
    IsBoundedlyLaterallyComplete E := fun _ hne hbdd _ _ ↦ hD.exists_isLUB hne hbdd

theorem IsUniversallyComplete.isDedekindComplete (hU : IsUniversallyComplete E) :
    IsDedekindComplete E := hU.1

theorem IsUniversallyComplete.isLaterallyComplete (hU : IsUniversallyComplete E) :
    IsLaterallyComplete E := hU.2

theorem IsUniversallyComplete.isArchimedeanLatticeGroup [IsOrderedAddMonoid E]
    (hU : IsUniversallyComplete E) : IsArchimedeanLatticeGroup E :=
  IsDedekindComplete.isArchimedeanLatticeGroup hU.1

/-- The product of two laterally complete lattice-ordered groups is laterally complete. -/
theorem IsLaterallyComplete.prod {F : Type*} [AddCommGroup F] [Lattice F]
    (hE : IsLaterallyComplete E) (hF : IsLaterallyComplete F) :
    IsLaterallyComplete (E × F) := by
  intro S hSne hS0 hSdisj
  obtain ⟨s₁, hs₁⟩ := hE (Prod.fst '' S) (hSne.image _)
      (by rintro _ ⟨p, hp, rfl⟩; exact (hS0 p hp).1) <| by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    rcases eq_or_ne p q with rfl | hpq
    · exact (hne rfl).elim
    · exact congrArg Prod.fst (hSdisj hp hq hpq)
  obtain ⟨s₂, hs₂⟩ := hF (Prod.snd '' S) (hSne.image _)
      (by rintro _ ⟨p, hp, rfl⟩; exact (hS0 p hp).2) <| by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    rcases eq_or_ne p q with rfl | hpq
    · exact (hne rfl).elim
    · exact congrArg Prod.snd (hSdisj hp hq hpq)
  refine ⟨(s₁, s₂), ⟨fun p hp ↦ ⟨hs₁.1 ⟨p, hp, rfl⟩, hs₂.1 ⟨p, hp, rfl⟩⟩, fun w hw ↦ ⟨?_, ?_⟩⟩⟩
  · exact hs₁.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hw hp).1)
  · exact hs₂.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hw hp).2)

/-- The product of two universally complete lattice-ordered groups is universally complete. -/
theorem IsUniversallyComplete.prod {F : Type*} [AddCommGroup F] [Lattice F]
    (hE : IsUniversallyComplete E) (hF : IsUniversallyComplete F) :
    IsUniversallyComplete (E × F) :=
  ⟨IsDedekindComplete.prod hE.1 hF.1, hE.2.prod hF.2⟩

/-- Order-linear isomorphism transfers `IsLaterallyComplete`. -/
theorem isLaterallyComplete_of_orderLinearEquiv {F : Type*} [AddCommGroup F] [Lattice F]
    (e : E ≃+ F) (he : ∀ {x y : E}, x ≤ y ↔ e x ≤ e y) (hE : IsLaterallyComplete E) :
    IsLaterallyComplete F := by
  have he_abs : ∀ x : E, e |x| = |e x| := fun x ↦ by
    have hsup : ∀ a b : E, e (a ⊔ b) = e a ⊔ e b := fun a b ↦ by
      refine le_antisymm ?_ (sup_le (he.mp le_sup_left) (he.mp le_sup_right))
      have h1 : a ≤ e.symm (e a ⊔ e b) :=
        he.mpr (le_sup_left.trans_eq (e.apply_symm_apply _).symm)
      have h2 : b ≤ e.symm (e a ⊔ e b) :=
        he.mpr (le_sup_right.trans_eq (e.apply_symm_apply _).symm)
      have h3 := he.mp (sup_le h1 h2)
      rwa [e.apply_symm_apply] at h3
    change e (x ⊔ -x) = e x ⊔ -(e x)
    rw [hsup, map_neg]
  have he_inf : ∀ a b : E, e (a ⊓ b) = e a ⊓ e b := fun a b ↦ by
    refine le_antisymm (le_inf (he.mp inf_le_left) (he.mp inf_le_right)) ?_
    have h1 : e.symm (e a ⊓ e b) ≤ a :=
      he.mpr (by rw [e.apply_symm_apply]; exact inf_le_left)
    have h2 : e.symm (e a ⊓ e b) ≤ b :=
      he.mpr (by rw [e.apply_symm_apply]; exact inf_le_right)
    have h3 := he.mp (le_inf h1 h2)
    rwa [e.apply_symm_apply] at h3
  intro S hSne hS0 hSdisj
  obtain ⟨s, hs⟩ := hE (e.symm '' S) (hSne.image _) (by
    rintro _ ⟨y, hy, rfl⟩; rw [he, e.apply_symm_apply, map_zero]; exact hS0 y hy) <| by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg e.symm h)
    rw [_root_.VectorLattice.disjoint_iff, ← e.injective.eq_iff, he_inf, he_abs, he_abs,
      e.apply_symm_apply, e.apply_symm_apply, map_zero]
    exact hSdisj hx hy hxy
  refine ⟨e s, ?_⟩
  have himg : e '' (e.symm '' S) = S := by ext y; simp
  rw [← himg]
  let eo : E ≃o F := ⟨e.toEquiv, fun {a b} ↦ (@he a b).symm⟩
  exact (eo.isLUB_image').mpr hs

/-- An order-linear embedding whose image is a band inherits lateral completeness. -/
theorem isLaterallyComplete_of_isBand_range {F : Type*} [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] [Module ℝ E] [Module ℝ F]
    (ι : E →ₗ[ℝ] F) (hι_le : ∀ {x y : E}, x ≤ y ↔ ι x ≤ ι y)
    (hι_sup : ∀ x y : E, ι (x ⊔ y) = ι x ⊔ ι y)
    (hBand : IsBand (LinearMap.range ι)) (hF : IsLaterallyComplete F) :
    IsLaterallyComplete E := by
  have hι_inf : ∀ x y : E, ι (x ⊓ y) = ι x ⊓ ι y := fun x y ↦ by
    have h := congrArg Neg.neg (hι_sup (-x) (-y))
    simpa [← neg_inf, map_neg] using h
  have hι_abs : ∀ x : E, ι |x| = |ι x| := fun x ↦ by
    change ι (x ⊔ -x) = ι x ⊔ -(ι x)
    rw [hι_sup, map_neg]
  intro S hSne hS0 hSdisj
  obtain ⟨m, hm⟩ := hF (ι '' S) (hSne.image _)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hι_le.mp (hS0 x hx)) <| by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg ι h)
    rw [_root_.VectorLattice.disjoint_iff, ← hι_abs, ← hι_abs, ← hι_inf, ← map_zero ι]
    exact congrArg ι (hSdisj hx hy hxy)
  obtain ⟨a, ha⟩ := hBand.lub_mem (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩) hm
  exact ⟨a, fun x hx ↦ hι_le.mpr (ha ▸ hm.1 ⟨x, hx, rfl⟩),
    fun w hw ↦ hι_le.mpr (ha ▸ hm.2 (by rintro _ ⟨x, hx, rfl⟩; exact hι_le.mp (hw hx)))⟩

end LateralLemmas

end LateralAndUniversalDefs

/-! ### Projection Property and Band Characterizations -/

section ProjectionProperty

section DefAndEquivs
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

variable (E) in
/-- A real vector lattice `E` has the *projection property* if every band in `E` is a projection
band. -/
@[expose] def HasProjectionProperty : Prop := ∀ B : Submodule ℝ E, IsBand B → IsProjectionBand B

lemma hasProjectionProperty_def :
    HasProjectionProperty E = (∀ B : Submodule ℝ E, IsBand B → IsProjectionBand B) := rfl

@[grind =]
lemma hasProjectionProperty_iff :
    HasProjectionProperty E ↔ ∀ B : Submodule ℝ E, IsBand B → IsProjectionBand B := Iff.rfl

/-- Every space with the projection property has the principal projection property. -/
theorem HasProjectionProperty.hasPrincipalProjectionProperty (hP : HasProjectionProperty E) :
    HasPrincipalProjectionProperty E :=
  fun x ↦ hP (principalBand x) (isBand_principalBand x)

/-- Order-linear equivalence transfers `HasProjectionProperty`. -/
theorem hasProjectionProperty_of_orderLinearEquiv {F : Type*} [AddCommGroup F] [Lattice F]
    [Module ℝ F] (e : E ≃ₗ[ℝ] F) (he : ∀ {x y : E}, x ≤ y ↔ e x ≤ e y)
    (hE : HasProjectionProperty E) : HasProjectionProperty F := by
  have he_abs : ∀ x : E, e |x| = |e x| := fun x ↦ by
    have hsup : ∀ a b : E, e (a ⊔ b) = e a ⊔ e b := fun a b ↦ by
      refine le_antisymm ?_ (sup_le (he.mp le_sup_left) (he.mp le_sup_right))
      have h1 : a ≤ e.symm (e a ⊔ e b) :=
        he.mpr (le_sup_left.trans_eq (e.apply_symm_apply _).symm)
      have h2 : b ≤ e.symm (e a ⊔ e b) :=
        he.mpr (le_sup_right.trans_eq (e.apply_symm_apply _).symm)
      have h3 := he.mp (sup_le h1 h2)
      rwa [e.apply_symm_apply] at h3
    change e (x ⊔ -x) = e x ⊔ -(e x)
    rw [hsup, map_neg]
  have he_inf : ∀ a b : E, e (a ⊓ b) = e a ⊓ e b := fun a b ↦ by
    refine le_antisymm (le_inf (he.mp inf_le_left) (he.mp inf_le_right)) ?_
    have h1 : e.symm (e a ⊓ e b) ≤ a :=
      he.mpr (by rw [e.apply_symm_apply]; exact inf_le_left)
    have h2 : e.symm (e a ⊓ e b) ≤ b :=
      he.mpr (by rw [e.apply_symm_apply]; exact inf_le_right)
    have h3 := he.mp (le_inf h1 h2)
    rwa [e.apply_symm_apply] at h3
  intro B hB
  let B' : Submodule ℝ E := B.comap e.toLinearMap
  have hB' : IsBand B' := by
    refine ⟨fun x y hxy hy ↦ ?_, fun S x hS hx ↦ ?_⟩
    · change e x ∈ B
      have hle : |e x| ≤ |e y| := by
        rw [← he_abs x, ← he_abs y]
        exact he.mp hxy
      exact hB.isOrderIdeal hle hy
    · change e x ∈ B
      let eo : E ≃o F := ⟨e.toEquiv, fun {a b} ↦ (@he a b).symm⟩
      exact hB.lub_mem (by rintro _ ⟨y, hy, rfl⟩; exact hS y hy) ((eo.isLUB_image').mpr hx)
  refine ⟨hB, fun y ↦ ?_⟩
  obtain ⟨b, hbB', c, hcD, hdecomp⟩ := (hE B' hB').2 (e.symm y)
  refine ⟨e b, hbB', e c, fun z hz ↦ ?_, ?_⟩
  · rw [_root_.VectorLattice.disjoint_iff, ← e.symm.injective.eq_iff, ← e.apply_symm_apply z,
      ← he_abs, ← he_abs, ← he_inf, map_zero]
    simp only [e.symm_apply_apply]
    exact hcD (e.symm z) (by simpa [B'] using hz)
  · simpa [← map_add] using congrArg e hdecomp

variable [IsOrderedAddMonoid E]

/-- **Projection band supremum criterion** (Aliprantis–Burkinshaw): an order ideal `B` is a
projection band if and only if for every `x ≥ 0`, `B⁺ ∩ [0, x]` has a supremum belonging to `B`. -/
theorem isProjectionBand_iff_forall_isLUB_Icc_nonneg [PosSMulMono ℝ E] {B : Submodule ℝ E}
    (hB : IsOrderIdeal B) :
    IsProjectionBand B ↔ ∀ x : E, 0 ≤ x → ∃ b ∈ B, IsLUB {y : E | y ∈ B ∧ 0 ≤ y ∧ y ≤ x} b := by
  refine ⟨fun hProj x hx ↦ ?_, isProjectionBand_of_isOrderIdeal hB⟩
  obtain ⟨b, hbB, c, hcD, hxeq⟩ := hProj.2 x
  obtain ⟨hb0, hc0⟩ := nonneg_of_decomp_disjointComplement hx hbB hcD hxeq
  have hbx : b ≤ x := hxeq ▸ le_add_of_nonneg_right hc0
  refine ⟨b, hbB, fun y ⟨hyB, _, hyx⟩ ↦ ?_, fun w hw ↦ hw ⟨hbB, hb0, hbx⟩⟩
  have hle : (y - b)⁺ ≤ c := by
    refine sup_le ?_ hc0
    rw [hxeq] at hyx
    exact sub_le_iff_le_add'.mpr hyx
  have hmemB : (y - b)⁺ ∈ B := hB.posPart_mem (B.sub_mem hyB hbB)
  have hdisj' : Disjoint (y - b)⁺ (y - b)⁺ :=
    disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg hc0]; exact hle)
      (hcD _ hmemB)
  exact sub_nonpos.mp (posPart_eq_zero.mp (disjoint_self_iff.mp hdisj'))

/-- **Projection band complement criterion** (Aliprantis–Burkinshaw): an order ideal `B` is a
projection band if and only if there exists an order ideal `A` with `B ⊓ A = ⊥` and
`B ⊔ A = ⊤`. -/
theorem isProjectionBand_iff_exists_compl_isOrderIdeal [PosSMulMono ℝ E] {B : Submodule ℝ E}
    (hB : IsOrderIdeal B) :
    IsProjectionBand B ↔
      ∃ A : Submodule ℝ E, IsOrderIdeal A ∧ B ⊓ A = ⊥ ∧ B ⊔ A = ⊤ := by
  refine ⟨fun hProj ↦ ?_, fun ⟨A, hA, hBA_inf, hBA_sup⟩ ↦ ?_⟩
  · refine ⟨disjointComplementSubmodule (B : Set E),
      (isBand_disjointComplementSubmodule (B : Set E)).isOrderIdeal,
      le_antisymm (fun x ⟨hxB, hxD⟩ ↦ (Submodule.mem_bot ℝ).mpr
        (disjoint_self_iff.mp (hxD x hxB))) bot_le,
      le_antisymm le_top fun x _ ↦ ?_⟩
    obtain ⟨b, hbB, c, hcD, rfl⟩ := hProj.2 x
    exact Submodule.mem_sup.mpr ⟨b, hbB, c, hcD, rfl⟩
  · have hA_sub : (A : Set E) ⊆ disjointComplement (B : Set E) := fun a ha b hb ↦ by
      have hmemB : |b| ⊓ |a| ∈ B := hB.mem_of_nonneg_of_le
        (le_inf (abs_nonneg b) (abs_nonneg a)) inf_le_left (hB.abs_mem hb)
      have hmemA : |b| ⊓ |a| ∈ A := hA.mem_of_nonneg_of_le
        (le_inf (abs_nonneg b) (abs_nonneg a)) inf_le_right (hA.abs_mem ha)
      have hbot : |b| ⊓ |a| ∈ B ⊓ A := ⟨hmemB, hmemA⟩
      rw [hBA_inf, Submodule.mem_bot] at hbot
      rwa [_root_.VectorLattice.disjoint_iff, inf_comm]
    refine isProjectionBand_of_decomp_nonneg fun x _ ↦ ?_
    have hx_sup : x ∈ B ⊔ A := hBA_sup ▸ trivial
    obtain ⟨b, hbB, a, haA, hba⟩ := Submodule.mem_sup.mp hx_sup
    exact ⟨b, hbB, a, fun y hyB ↦ hA_sub haA y hyB, hba.symm⟩

/-- Every Dedekind complete real vector lattice has the projection property. -/
theorem IsDedekindComplete.hasProjectionProperty [PosSMulMono ℝ E] (hD : IsDedekindComplete E) :
    HasProjectionProperty E := fun B hB ↦ by
  refine isProjectionBand_of_isOrderIdeal hB.isOrderIdeal fun x hx ↦ ?_
  let A : Set E := {y : E | y ∈ B ∧ 0 ≤ y ∧ y ≤ x}
  obtain ⟨s, hs⟩ := hD.exists_isLUB (S := A) ⟨0, B.zero_mem, le_rfl, hx⟩
    ⟨x, fun _ (hy : _ ∈ B ∧ _ ∧ _) ↦ hy.2.2⟩
  exact ⟨s, hB.lub_mem (fun _ (hy : _ ∈ B ∧ _ ∧ _) ↦ hy.1) hs, hs⟩

end DefAndEquivs

section ProductProjection

private lemma fst_proj_mem_of_band {E F : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    (B : Submodule ℝ (E × F)) (hB : IsBand B) {p : E × F} (hp : p ∈ B) :
    (p.1, (0 : F)) ∈ B := by
  have hle : |(p.1, (0 : F))| ≤ |p| :=
    ⟨le_rfl, by change |(0 : F)| ≤ |p.2|; rw [abs_zero]; exact abs_nonneg p.2⟩
  exact hB.isOrderIdeal hle hp

private lemma snd_proj_mem_of_band {E F : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [AddCommGroup F] [Lattice F] [Module ℝ F]
    (B : Submodule ℝ (E × F)) (hB : IsBand B) {p : E × F} (hp : p ∈ B) :
    ((0 : E), p.2) ∈ B := by
  have hle : |((0 : E), p.2)| ≤ |p| :=
    ⟨by change |(0 : E)| ≤ |p.1|; rw [abs_zero]; exact abs_nonneg p.1, le_rfl⟩
  exact hB.isOrderIdeal hle hp

variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- The product of two real vector lattices with the projection property has the projection
property. -/
theorem HasProjectionProperty.prod (hE : HasProjectionProperty E) (hF : HasProjectionProperty F) :
    HasProjectionProperty (E × F) := by
  intro B hB
  let B₁ : Submodule ℝ E :=
    { carrier := {x : E | (x, (0 : F)) ∈ B}
      zero_mem' := B.zero_mem
      add_mem' := fun hx hy ↦ by simpa using B.add_mem hx hy
      smul_mem' := fun r x hx ↦ by simpa using B.smul_mem r hx }
  let B₂ : Submodule ℝ F :=
    { carrier := {y : F | ((0 : E), y) ∈ B}
      zero_mem' := B.zero_mem
      add_mem' := fun hx hy ↦ by simpa using B.add_mem hx hy
      smul_mem' := fun r y hy ↦ by simpa using B.smul_mem r hy }
  have hB₁ : IsBand B₁ := by
    refine ⟨fun x y hxy hy ↦ ?_, fun S x hS hx ↦ ?_⟩
    · change (x, (0 : F)) ∈ B
      have hle : |(x, (0 : F))| ≤ |(y, (0 : F))| := by
        change (|x|, |(0 : F)|) ≤ (|y|, |(0 : F)|)
        exact ⟨hxy, le_rfl⟩
      exact hB.isOrderIdeal hle hy
    · change (x, (0 : F)) ∈ B
      rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · have hx0 : x = 0 := by
          have hle : x ≤ x - |x| := hx.2 fun _ h ↦ h.elim
          have h0 : |x| ≤ 0 := by simpa using sub_le_sub_left hle x
          exact le_antisymm ((le_abs_self x).trans h0) (neg_nonpos.mp ((neg_le_abs x).trans h0))
        rw [hx0]; exact B.zero_mem
      · let S' : Set (E × F) := (fun e : E ↦ (e, (0 : F))) '' S
        have hlub : IsLUB S' (x, (0 : F)) := by
          refine ⟨by rintro _ ⟨e, he, rfl⟩; exact ⟨hx.1 he, le_rfl⟩,
            fun w hw ↦ ⟨hx.2 fun e he ↦ (hw ⟨e, he, rfl⟩).1, (hw ⟨e₀, he₀, rfl⟩).2⟩⟩
        exact hB.lub_mem (by rintro _ ⟨e, he, rfl⟩; exact hS e he) hlub
  have hB₂ : IsBand B₂ := by
    refine ⟨fun x y hxy hy ↦ ?_, fun S y hS hy ↦ ?_⟩
    · change ((0 : E), x) ∈ B
      have hle : |((0 : E), x)| ≤ |((0 : E), y)| := by
        change (|(0 : E)|, |x|) ≤ (|(0 : E)|, |y|)
        exact ⟨le_rfl, hxy⟩
      exact hB.isOrderIdeal hle hy
    · change ((0 : E), y) ∈ B
      rcases S.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
      · have hy0 : y = 0 := by
          have hle : y ≤ y - |y| := hy.2 fun _ h ↦ h.elim
          have h0 : |y| ≤ 0 := by simpa using sub_le_sub_left hle y
          exact le_antisymm ((le_abs_self y).trans h0) (neg_nonpos.mp ((neg_le_abs y).trans h0))
        rw [hy0]; exact B.zero_mem
      · let S' : Set (E × F) := (fun f : F ↦ ((0 : E), f)) '' S
        have hlub : IsLUB S' ((0 : E), y) := by
          refine ⟨by rintro _ ⟨f, hf, rfl⟩; exact ⟨le_rfl, hy.1 hf⟩,
            fun w hw ↦ ⟨(hw ⟨f₀, hf₀, rfl⟩).1, hy.2 fun f hf ↦ (hw ⟨f, hf, rfl⟩).2⟩⟩
        exact hB.lub_mem (by rintro _ ⟨f, hf, rfl⟩; exact hS f hf) hlub
  have hP₁ := hE B₁ hB₁
  have hP₂ := hF B₂ hB₂
  refine ⟨hB, fun p ↦ ?_⟩
  obtain ⟨b₁, hb₁, c₁, hc₁, hp₁⟩ := hP₁.2 p.1
  obtain ⟨b₂, hb₂, c₂, hc₂, hp₂⟩ := hP₂.2 p.2
  refine ⟨(b₁, b₂), ?_, (c₁, c₂), ?_, Prod.ext hp₁ hp₂⟩
  · have h1 : (b₁, (0 : F)) ∈ B := hb₁
    have h2 : ((0 : E), b₂) ∈ B := hb₂
    simpa using B.add_mem h1 h2
  · intro q hq
    have hq₁ : q.1 ∈ B₁ := fst_proj_mem_of_band B hB hq
    have hq₂ : q.2 ∈ B₂ := snd_proj_mem_of_band B hB hq
    exact Prod.ext (hc₁ q.1 hq₁) (hc₂ q.2 hq₂)

end ProductProjection

/-! ### Veksler–Geiler and Aliprantis–Burkinshaw Theorems -/

section VekslerGeilerAndAB
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E]

private lemma tent_bound_of_mem {v y : E} (hy : 0 ≤ y) (j : ℕ) (hj : 2 ≤ j) :
    let t := (v - (((j + 2 : ℕ) : ℝ)⁻¹ • y))⁺ ⊓ ((((j - 1 : ℕ) : ℝ)⁻¹ • y) - v)⁺
    let c : ℝ := ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)
    (y - c • t)⁺ ≤ c • (((j + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ ⊔ c • (v - ((j : ℕ) : ℝ)⁻¹ • y)⁺ := by
  intro t c
  have hc0 : 0 ≤ c := by positivity
  have hsub1 : y - c • (v - ((j + 2 : ℕ) : ℝ)⁻¹ • y)⁺ ≤
      c • (((j + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ := by
    have heq : y - c • (v - ((j + 2 : ℕ) : ℝ)⁻¹ • y) ≤
        c • (((j + 1 : ℕ) : ℝ)⁻¹ • y - v) := by
      have hcoef : (1 : ℝ) + c * ((j + 2 : ℕ) : ℝ)⁻¹ = c * ((j + 1 : ℕ) : ℝ)⁻¹ := by
        dsimp only [c]
        field_simp
        push_cast
        ring
      rw [← sub_nonneg, smul_sub, smul_sub, smul_smul, smul_smul]
      have hdiff : (c * ((j + 1 : ℕ) : ℝ)⁻¹) • y - c • v -
            (y - (c • v - (c * ((j + 2 : ℕ) : ℝ)⁻¹) • y)) =
          (c * ((j + 1 : ℕ) : ℝ)⁻¹ - 1 - c * ((j + 2 : ℕ) : ℝ)⁻¹) • y := by
        rw [sub_smul, sub_smul, one_smul]
        abel
      rw [hdiff, show c * ((j + 1 : ℕ) : ℝ)⁻¹ - 1 - c * ((j + 2 : ℕ) : ℝ)⁻¹ = 0 by linarith,
        zero_smul]
    exact (sub_le_sub_left (smul_le_smul_of_nonneg_left (le_posPart _) hc0) y).trans
      (heq.trans (smul_le_smul_of_nonneg_left (le_posPart _) hc0))
  have hsub2 : y - c • ((((j - 1 : ℕ) : ℝ)⁻¹ • y) - v)⁺ ≤
      c • (v - ((j : ℕ) : ℝ)⁻¹ • y)⁺ := by
    have hcoeff : c * ((j : ℕ) : ℝ)⁻¹ + 1 ≤ c * ((j - 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [c]
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have hpos1 : (0 : ℝ) < (j : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < j))
      rw [← sub_nonneg]
      have hsimp : ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j : ℝ) - 1)⁻¹ -
          (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * (j : ℝ)⁻¹ + 1) =
          (4 * (j : ℝ) + 2) / (((j : ℝ) - 1) * (j : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hsimp]
      positivity
    have hle0 : y - c • ((((j - 1 : ℕ) : ℝ)⁻¹ • y) - v) ≤ c • (v - ((j : ℕ) : ℝ)⁻¹ • y) := by
      rw [← sub_nonneg, smul_sub, smul_sub, smul_smul, smul_smul]
      have hdiff : c • v - (c * ((j : ℕ) : ℝ)⁻¹) • y -
            (y - ((c * ((j - 1 : ℕ) : ℝ)⁻¹) • y - c • v)) =
          (c * ((j - 1 : ℕ) : ℝ)⁻¹ - (c * ((j : ℕ) : ℝ)⁻¹ + 1)) • y := by
        rw [sub_smul, add_smul, one_smul]
        abel
      rw [hdiff]
      exact smul_nonneg (sub_nonneg.mpr hcoeff) hy
    exact (sub_le_sub_left (smul_le_smul_of_nonneg_left (le_posPart _) hc0) y).trans
      (hle0.trans (smul_le_smul_of_nonneg_left (le_posPart _) hc0))
  have h1 : y - c • t =
      (y - c • (v - ((j + 2 : ℕ) : ℝ)⁻¹ • y)⁺) ⊔
        (y - c • ((((j - 1 : ℕ) : ℝ)⁻¹ • y) - v)⁺) := by
    rw [smul_inf_of_nonneg hc0, sub_inf]
  rw [posPart_def, h1]
  exact sup_le (sup_le (hsub1.trans le_sup_left) (hsub2.trans le_sup_right))
    (le_sup_of_le_left (smul_nonneg hc0 (posPart_nonneg _)))

private lemma inf_sub_tent_lub_eq_zero [IsArchimedeanLatticeGroup E]
    {v y : E} (hv : 0 ≤ v) (hy : 0 ≤ y) (S : Fin 3 → E)
    (hS : ∀ r : Fin 3, IsLUB (Set.range fun a : ℕ ↦
      (((3 * a + r.val + 2 + 1 : ℕ) : ℝ) * ((3 * a + r.val + 2 + 2 : ℕ) : ℝ)) •
        ((v - (((3 * a + r.val + 2 + 2 : ℕ) : ℝ)⁻¹ • y))⁺ ⊓
          ((((3 * a + r.val + 2 - 1 : ℕ) : ℝ)⁻¹ • y) - v)⁺)) (S r)) :
    let U : E := S 0 ⊔ S 1 ⊔ S 2 ⊔ (2 : ℝ) • v
    let b : E := U ⊓ y
    (y - b) ⊓ v = 0 := by
  intro U b
  let t : ℕ → E := fun j ↦
    (v - (((j + 2 : ℕ) : ℝ)⁻¹ • y))⁺ ⊓ ((((j - 1 : ℕ) : ℝ)⁻¹ • y) - v)⁺
  let w : ℕ → E := fun j ↦ (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) • t j
  have hby : b ≤ y := inf_le_right
  have h_N : ∀ N : ℕ, 2 ≤ N → (y - b) ⊓ v ≤ ((N + 1 : ℕ) : ℝ)⁻¹ • y := fun N hN ↦ by
    let F : ℕ → E := fun k ↦ Nat.rec ((2 : ℝ) • v)
      (fun m acc ↦ if m + 1 ≥ 2 then acc ⊔ w (m + 1) else acc) k
    have hF_le : ∀ k, F k ≤ U := fun k ↦ by
      induction k with
      | zero => exact le_sup_right
      | succ m ih =>
        dsimp [F]
        split_ifs with hm
        · refine sup_le ih ?_
          let j := m + 1
          have hrem : (j - 2) % 3 = 0 ∨ (j - 2) % 3 = 1 ∨ (j - 2) % 3 = 2 := by omega
          have hle_S : ∀ r : Fin 3, (j - 2) % 3 = r.val → w j ≤ S r := fun r hr ↦ by
            have heq : 3 * ((j - 2) / 3) + r.val + 2 = j := by omega
            rw [← heq]
            exact (hS r).1 ⟨(j - 2) / 3, rfl⟩
          rcases hrem with h0 | h1 | h2
          · exact (hle_S 0 h0).trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
          · exact (hle_S 1 h1).trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
          · exact (hle_S 2 h2).trans (le_sup_right.trans le_sup_left)
        · exact ih
    have hQ : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ, 0 ≤ M ∧
        (y - F k)⁺ ≤ M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base =>
        refine ⟨2, zero_le_two, ?_⟩
        have hF1 : F 1 = (2 : ℝ) • v := by simp [F]
        rw [hF1]
        have heq : y - (2 : ℝ) • v = (2 : ℝ) • (((1 + 1 : ℕ) : ℝ)⁻¹ • y - v) := by
          rw [smul_sub, smul_smul]; norm_num
        rw [heq, posPart_smul_of_nonneg zero_le_two]
      | succ k hk ih =>
        obtain ⟨M, hM0, hMk⟩ := ih
        have hk2 : k + 1 ≥ 2 := by omega
        have hFk1 : F (k + 1) = F k ⊔ w (k + 1) := by
          change (if k + 1 ≥ 2 then F k ⊔ w (k + 1) else F k) = _
          exact ite_eq_left_iff.mpr fun h ↦ (h hk2).elim
        let c : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)
        refine ⟨c, by positivity, ?_⟩
        have hstep : (y - F (k + 1))⁺ ≤ (y - F k)⁺ ⊓ (y - w (k + 1))⁺ := by
          rw [hFk1]
          exact le_inf (posPart_mono (sub_le_sub_left le_sup_left y))
            (posPart_mono (sub_le_sub_left le_sup_right y))
        have hwk1 := tent_bound_of_mem (v := v) hy (k + 1) hk2
        have hdisj_k : Disjoint (M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺)
            (c • (v - ((k + 1 : ℕ) : ℝ)⁻¹ • y)⁺) := by
          refine disjoint_smul_left _ (disjoint_smul_right _ ?_)
          have hneg : v - ((k + 1 : ℕ) : ℝ)⁻¹ • y = -(((k + 1 : ℕ) : ℝ)⁻¹ • y - v) := by abel
          rw [hneg, posPart_neg]
          exact disjoint_posPart_negPart _
        let _ : DistribLattice E := AddGroup.toDistribLattice E
        calc (y - F (k + 1))⁺
            ≤ (M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺) ⊓
                (c • (((k + 2 : ℕ) : ℝ)⁻¹ • y - v)⁺ ⊔
                  c • (v - ((k + 1 : ℕ) : ℝ)⁻¹ • y)⁺) :=
              hstep.trans (inf_le_inf hMk hwk1)
          _ = (M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ ⊓
                c • (((k + 2 : ℕ) : ℝ)⁻¹ • y - v)⁺) ⊔
                (M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ ⊓
                  c • (v - ((k + 1 : ℕ) : ℝ)⁻¹ • y)⁺) := inf_sup_left _ _ _
          _ = (M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ ⊓
                c • (((k + 2 : ℕ) : ℝ)⁻¹ • y - v)⁺) ⊔ 0 := by
              congr 1
              exact (disjoint_iff_of_nonneg (smul_nonneg hM0 (posPart_nonneg _))
                (smul_nonneg (by positivity) (posPart_nonneg _))).mp hdisj_k
          _ = M • (((k + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺ ⊓
                c • (((k + 2 : ℕ) : ℝ)⁻¹ • y - v)⁺ :=
              sup_eq_left.mpr (le_inf (smul_nonneg hM0 (posPart_nonneg _))
                (smul_nonneg (by positivity) (posPart_nonneg _)))
          _ ≤ c • (((k + 2 : ℕ) : ℝ)⁻¹ • y - v)⁺ := inf_le_right
    obtain ⟨M, hM0, hMN⟩ := hQ N (by omega)
    have hyb_le : y - b ≤ (y - F N)⁺ := by
      have h1 : y - b = (y - U)⁺ := by
        dsimp [b]
        rw [sub_inf, sub_self, posPart_def, sup_comm]
      rw [h1]
      exact posPart_mono (sub_le_sub_left (hF_le N) y)
    have hdisj_N : Disjoint (y - b) (v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺ := by
      have hdisj_M : Disjoint (M • (((N + 1 : ℕ) : ℝ)⁻¹ • y - v)⁺)
          (v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺ := by
        refine disjoint_smul_left _ ?_
        have hneg : v - ((N + 1 : ℕ) : ℝ)⁻¹ • y = -(((N + 1 : ℕ) : ℝ)⁻¹ • y - v) := by abel
        rw [hneg, posPart_neg]
        exact disjoint_posPart_negPart _
      refine disjoint_of_abs_le_left ?_ hdisj_M
      rw [abs_of_nonneg (sub_nonneg.mpr hby),
        abs_of_nonneg (smul_nonneg hM0 (posPart_nonneg _))]
      exact hyb_le.trans hMN
    have hv_le : v ≤ ((N + 1 : ℕ) : ℝ)⁻¹ • y + (v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺ :=
      sub_le_iff_le_add'.mp (le_posPart _)
    calc (y - b) ⊓ v
        ≤ (y - b) ⊓ (((N + 1 : ℕ) : ℝ)⁻¹ • y + (v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺) :=
          inf_le_inf_left _ hv_le
      _ = (((N + 1 : ℕ) : ℝ)⁻¹ • y + (v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺) ⊓ (y - b) :=
          inf_comm _ _
      _ ≤ (((N + 1 : ℕ) : ℝ)⁻¹ • y ⊓ (y - b)) +
            ((v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺ ⊓ (y - b)) :=
          inf_add_le_add_inf (smul_nonneg (by positivity) hy) (posPart_nonneg _)
            (sub_nonneg.mpr hby)
      _ = (((N + 1 : ℕ) : ℝ)⁻¹ • y ⊓ (y - b)) + 0 := by
          rw [inf_comm ((v - ((N + 1 : ℕ) : ℝ)⁻¹ • y)⁺) (y - b),
            (disjoint_iff_of_nonneg (sub_nonneg.mpr hby) (posPart_nonneg _)).mp hdisj_N]
      _ = ((N + 1 : ℕ) : ℝ)⁻¹ • y ⊓ (y - b) := add_zero _
      _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ • y := inf_le_left
  refine le_antisymm ?_ (le_inf (sub_nonneg.mpr hby) hv)
  refine IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hy fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hN2 : (y - b) ⊓ v ≤ ((max N 2 + 1 : ℕ) : ℝ)⁻¹ • y :=
    h_N (max N 2) (le_max_right N 2)
  have hinv : ((max N 2 + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ ((max N 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (le_max_left N 2) 1
    have h1 : ((max N 2 + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hle
    exact h1.trans (by simpa [one_div] using hN.le)
  exact hN2.trans (smul_le_smul_of_nonneg_right hinv hy)

/-- **Veksler–Geiler PPP theorem**: every Archimedean laterally complete real vector lattice
has the principal projection property. -/
theorem IsLaterallyComplete.hasPrincipalProjectionProperty [IsArchimedeanLatticeGroup E]
    (hL : IsLaterallyComplete E) : HasPrincipalProjectionProperty E := by
  intro v_raw
  rw [← principalBand_abs v_raw]
  set v : E := |v_raw|
  have hv : 0 ≤ v := abs_nonneg v_raw
  refine isProjectionBand_of_isOrderIdeal (isBand_principalBand v).isOrderIdeal fun y hy ↦ ?_
  let t : ℕ → E := fun j ↦
    (v - (((j + 2 : ℕ) : ℝ)⁻¹ • y))⁺ ⊓ ((((j - 1 : ℕ) : ℝ)⁻¹ • y) - v)⁺
  let w : ℕ → E := fun j ↦ (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) • t j
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ le_inf (posPart_nonneg _) (posPart_nonneg _)
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ smul_nonneg (by positivity) (ht0 j)
  have ht_mem : ∀ j, j ≥ 2 → t j ∈ principalBand v := fun j _ ↦ by
    refine (isBand_principalBand v).isOrderIdeal.mem_of_nonneg_of_le (ht0 j) ?_
      (mem_principalBand_self v)
    exact inf_le_left.trans (sup_le (sub_le_self v (smul_nonneg (by positivity) hy)) hv)
  have hw_mem : ∀ j, j ≥ 2 → w j ∈ principalBand v := fun j hj ↦
    (principalBand v).smul_mem _ (ht_mem j hj)
  have hdisj_mod : ∀ r : Fin 3,
      Pairwise (fun a b : ℕ ↦ Disjoint (w (3 * a + r.val + 2)) (w (3 * b + r.val + 2))) := by
    intro r a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)).symm
    let j₁ := 3 * a + r.val + 2
    let j₂ := 3 * b + r.val + 2
    have hj_le : j₁ + 2 ≤ j₂ - 1 := by omega
    have hinv_le : ((j₂ - 1 : ℕ) : ℝ)⁻¹ ≤ ((j₁ + 2 : ℕ) : ℝ)⁻¹ :=
      (inv_le_inv₀ (by exact_mod_cast (by omega : 0 < j₂ - 1))
        (by exact_mod_cast (by omega : 0 < j₁ + 2))).mpr (Nat.cast_le.mpr hj_le)
    have hdisj_t : Disjoint (t j₁) (t j₂) := by
      refine disjoint_of_abs_le_left ?_ (disjoint_of_abs_le_right ?_
        (disjoint_posPart_negPart (v - ((j₁ + 2 : ℕ) : ℝ)⁻¹ • y)))
      · rw [abs_of_nonneg (ht0 j₁), abs_of_nonneg (posPart_nonneg _)]
        exact inf_le_left
      · rw [abs_of_nonneg (ht0 j₂), abs_of_nonneg (negPart_nonneg _)]
        refine inf_le_right.trans ?_
        rw [negPart_def]
        have hneg_eq : -(v - ((j₁ + 2 : ℕ) : ℝ)⁻¹ • y) = ((j₁ + 2 : ℕ) : ℝ)⁻¹ • y - v := by abel
        rw [hneg_eq]
        exact sup_le_sup_right (sub_le_sub_right (smul_le_smul_of_nonneg_right hinv_le hy) v) 0
    exact disjoint_smul_left _ (disjoint_smul_right _ hdisj_t)
  have hsup_r : ∀ r : Fin 3, ∃ s : E, IsLUB (Set.range fun a : ℕ ↦ w (3 * a + r.val + 2)) s :=
    fun r ↦ hL.lub_of_indexed (fun a : ℕ ↦ w (3 * a + r.val + 2))
      (fun a ↦ hw0 (3 * a + r.val + 2)) (hdisj_mod r)
  choose S hS using hsup_r
  have hSB : ∀ r : Fin 3, S r ∈ principalBand v := fun r ↦
    (isBand_principalBand v).lub_mem (by rintro _ ⟨a, rfl⟩; exact hw_mem _ (by omega)) (hS r)
  let U : E := S 0 ⊔ S 1 ⊔ S 2 ⊔ (2 : ℝ) • v
  have hUB : U ∈ principalBand v :=
    (isBand_principalBand v).isOrderIdeal.sup_mem
      ((isBand_principalBand v).isOrderIdeal.sup_mem
        ((isBand_principalBand v).isOrderIdeal.sup_mem (hSB 0) (hSB 1)) (hSB 2))
      ((principalBand v).smul_mem 2 (mem_principalBand_self v))
  let b : E := U ⊓ y
  have hU0 : 0 ≤ U := le_sup_of_le_right (smul_nonneg zero_le_two hv)
  have hb0 : 0 ≤ b := le_inf hU0 hy
  have hby : b ≤ y := inf_le_right
  have hbB : b ∈ principalBand v :=
    (isBand_principalBand v).isOrderIdeal.mem_of_nonneg_of_le hb0 inf_le_left hUB
  refine ⟨b, hbB, fun z ⟨hzB, _, hzy⟩ ↦ ?_, fun w hw ↦ hw ⟨hbB, hb0, hby⟩⟩
  have h_inf_yb : (y - b) ⊓ v = 0 := inf_sub_tent_lub_eq_zero hv hy S hS
  have hybD : y - b ∈ disjointComplement (principalBand v : Set E) := by
    intro u hu
    have hu_disj : u ∈ disjointComplement {y - b} := by
      have hsub : principalBand v ≤ disjointComplementSubmodule {y - b} :=
        (principalBand_le_iff (isBand_disjointComplementSubmodule {y - b})).mpr
          (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸
            (disjoint_iff_of_nonneg hv (sub_nonneg.mpr hby)).mpr (inf_comm v (y - b) ▸ h_inf_yb))
      exact hsub hu
    exact (hu_disj (y - b) rfl).symm
  have hle : (z - b)⁺ ≤ y - b := by
    refine sup_le (sub_le_sub_right hzy b) (sub_nonneg.mpr hby)
  have hmemB : (z - b)⁺ ∈ principalBand v :=
    (isBand_principalBand v).isOrderIdeal.posPart_mem ((principalBand v).sub_mem hzB hbB)
  have hdisj_self : Disjoint (z - b)⁺ (z - b)⁺ :=
    disjoint_of_abs_le_right
      (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (sub_nonneg.mpr hby)]; exact hle)
      (hybD _ hmemB).symm
  exact sub_nonpos.mp (posPart_eq_zero.mp (disjoint_self_iff.mp hdisj_self))

end VekslerGeilerAndAB

private lemma majorizes_zorn_step
    {E M : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [PosSMulMono ℝ E] [AddCommGroup M] [Lattice M] [IsOrderedAddMonoid M] [Module ℝ M]
    [IsArchimedeanLatticeGroup M]
    (ι : E →ₗ[ℝ] M) (hι_le : ∀ {x y : E}, x ≤ y ↔ ι x ≤ ι y)
    (hι_disj : ∀ {x y : E}, Disjoint x y ↔ Disjoint (ι x) (ι y))
    (hdense : IsOrderDense (LinearMap.range ι))
    (hPPP : HasPrincipalProjectionProperty E)
    {x : M} {P : Set (E × E)}
    (hP_prop : ∀ p ∈ P,
      0 < p.1 ∧ p.2 ∈ principalBand p.1 ∧ 0 ≤ p.2 ∧ Disjoint (x - ι p.2)⁺ (ι p.1))
    {w : E} (hw_lub : IsLUB (insert 0 (Prod.snd '' P)) w) (hxw : ¬ x ≤ ι w) :
    ∃ v w₁ : E, 0 < v ∧ w₁ ∈ principalBand v ∧ 0 ≤ w₁ ∧ Disjoint (x - ι w₁)⁺ (ι v) ∧
      ∀ q ∈ P, Disjoint v q.1 := by
  set z : M := (x - ι w)⁺
  have hz0 : 0 < z := lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ hxw
    (sub_nonpos.mp (posPart_eq_zero.mp h0.symm))
  have hz_disj : ∀ p ∈ P, Disjoint z (ι p.1) := fun p hp ↦ by
    have hp_le : ι p.2 ≤ ι w := hι_le.mp (hw_lub.1 (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
    have hz_le : z ≤ (x - ι p.2)⁺ := posPart_mono (sub_le_sub_left hp_le x)
    exact disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]; exact hz_le)
      (hP_prop p hp).2.2.2
  obtain ⟨e_M, ⟨e, rfl⟩, he0, hez⟩ := hdense hz0
  have he_pos : 0 < e := by
    refine lt_of_le_of_ne (hι_le.mpr (by simpa using he0.le)) fun h ↦ he0.ne' ?_
    rw [← h, map_zero]
  have he_disj : ∀ p ∈ P, Disjoint e p.1 := fun p hp ↦
    hι_disj.mpr (disjoint_of_abs_le_left
      (by rw [abs_of_nonneg he0.le, abs_of_nonneg (posPart_nonneg _)]; exact hez) (hz_disj p hp))
  have hex_n : ∃ n : ℕ, ¬ n • (ι e) ≤ z := by
    by_contra! h
    exact he0.ne' (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le he0.le hz0.le h)
  obtain ⟨n, hn⟩ := hex_n
  have hnez0 : 0 < (n • (ι e) - z)⁺ := lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ hn
    (sub_nonpos.mp (posPart_eq_zero.mp h0.symm))
  obtain ⟨v_M, ⟨v, rfl⟩, hv0, hv_le⟩ := hdense hnez0
  have hv_pos : 0 < v := by
    refine lt_of_le_of_ne (hι_le.mpr (by simpa using hv0.le)) fun h ↦ hv0.ne' ?_
    rw [← h, map_zero]
  have hv_le_ne : v ≤ n • e := hι_le.mpr <| by
    rw [map_nsmul]
    exact hv_le.trans (sup_le (sub_le_self _ hz0.le) (nsmul_nonneg he0.le n))
  have hv_disj_P : ∀ p ∈ P, Disjoint v p.1 := fun p hp ↦ by
    have hne_disj : Disjoint (n • e) p.1 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact disjoint_smul_left (n : ℝ) (he_disj p hp)
    exact disjoint_of_abs_le_left
      (by rw [abs_of_nonneg hv_pos.le, abs_of_nonneg (nsmul_nonneg he_pos.le n)]; exact hv_le_ne)
      hne_disj
  let w₁ : E := bandProj (principalBand v) (hPPP v) (n • e)
  let c₁ : E := n • e - w₁
  have hw₁_mem : w₁ ∈ principalBand v := bandProj_mem (principalBand v) (hPPP v) (n • e)
  have hw₁_nonneg : 0 ≤ w₁ :=
    bandProj_nonneg (principalBand v) (hPPP v) (nsmul_nonneg he_pos.le n)
  have hc₁_mem : c₁ ∈ disjointComplement (principalBand v : Set E) :=
    sub_bandProj_mem_disjointComplement (principalBand v) (hPPP v) (n • e)
  have hc₁_nonneg : 0 ≤ c₁ := sub_nonneg.mpr
    (bandProj_le (principalBand v) (hPPP v) (nsmul_nonneg he_pos.le n))
  have hc₁_disj : Disjoint (ι c₁) (ι v) :=
    hι_disj.mp (hc₁_mem v (mem_principalBand_self v))
  have hw_disj_v : Disjoint (ι w) (ι v) := by
    refine hι_disj.mp ?_
    have hsub : ∀ y ∈ insert (0 : E) (Prod.snd '' P), y ∈ disjointComplementSubmodule {v} := by
      rintro y (rfl | ⟨p, hp, rfl⟩)
      · exact (disjointComplementSubmodule {v}).zero_mem
      · have hp_sub : principalBand p.1 ≤ disjointComplementSubmodule {v} :=
          (principalBand_le_iff (isBand_disjointComplementSubmodule {v})).mpr
            (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ (hv_disj_P p hp).symm)
        exact hp_sub (hP_prop p hp).2.1
    exact (isBand_disjointComplementSubmodule {v}).lub_mem hsub hw_lub v rfl
  have hzne_disj : Disjoint (z - ι (n • e))⁺ (ι v) := by
    have hdisj_pn : Disjoint (z - ι (n • e))⁺ (n • ι e - z)⁺ := by
      have hneg : z - ι (n • e) = -(n • ι e - z) := by rw [map_nsmul]; abel
      rw [hneg, posPart_neg]
      exact (disjoint_posPart_negPart _).symm
    exact disjoint_of_abs_le_right
      (by rw [abs_of_nonneg hv0.le, abs_of_nonneg (posPart_nonneg _)]; exact hv_le)
      hdisj_pn
  have hw0 : 0 ≤ w := hw_lub.1 (Set.mem_insert 0 _)
  have hiw0 : 0 ≤ ι w := by simpa using hι_le.mp hw0
  have hic10 : 0 ≤ ι c₁ := by simpa using hι_le.mp hc₁_nonneg
  have hx_sub_le : (x - ι w₁)⁺ ≤ ι w + (z - ι (n • e))⁺ + ι c₁ := by
    refine sup_le ?_ (add_nonneg (add_nonneg hiw0 (posPart_nonneg _)) hic10)
    have hxz : x ≤ ι w + z := sub_le_iff_le_add'.mp (le_posPart _)
    have hne_eq : ι (n • e) = ι w₁ + ι c₁ := by
      rw [← map_add]; exact congrArg ι (by simp [c₁])
    have hstep : x - ι w₁ ≤ ι w + (z - ι (n • e)) + ι c₁ := by
      calc x - ι w₁ ≤ (ι w + z) - ι w₁ := sub_le_sub_right hxz (ι w₁)
        _ = ι w + (z - (ι w₁ + ι c₁)) + ι c₁ := by abel
        _ = ι w + (z - ι (n • e)) + ι c₁ := by rw [hne_eq]
    exact hstep.trans (add_le_add (add_le_add le_rfl (le_posPart _)) le_rfl)
  have hdisj_new : Disjoint (x - ι w₁)⁺ (ι v) := by
    refine disjoint_of_abs_le_left ?_
      (disjoint_add_left (disjoint_add_left hw_disj_v hzne_disj) hc₁_disj)
    rw [abs_of_nonneg (posPart_nonneg _),
      abs_of_nonneg (add_nonneg (add_nonneg hiw0 (posPart_nonneg _)) hic10)]
    exact hx_sub_le
  exact ⟨v, w₁, hv_pos, hw₁_mem, hw₁_nonneg, hdisj_new, hv_disj_P⟩

/-- **Aliprantis–Burkinshaw Theorem 7.15**: an order-dense laterally complete Riesz subspace
`ι : E →ₗ[ℝ] M` of an Archimedean real vector lattice `M` majorizes `M`. -/
theorem IsOrderDense.majorizes_of_isLaterallyComplete
    {E M : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [PosSMulMono ℝ E] [AddCommGroup M] [Lattice M] [IsOrderedAddMonoid M] [Module ℝ M]
    [IsArchimedeanLatticeGroup M]
    (ι : E →ₗ[ℝ] M) (hι_le : ∀ {x y : E}, x ≤ y ↔ ι x ≤ ι y)
    (hι_sup : ∀ x y : E, ι (x ⊔ y) = ι x ⊔ ι y)
    (hdense : IsOrderDense (LinearMap.range ι)) (hL : IsLaterallyComplete E) :
    Majorizes (LinearMap.range ι : Set M) := by
  have hι_inf : ∀ x y : E, ι (x ⊓ y) = ι x ⊓ ι y := fun x y ↦ by
    have h := congrArg Neg.neg (hι_sup (-x) (-y))
    simpa [← neg_inf, map_neg] using h
  have hι_abs : ∀ x : E, ι |x| = |ι x| := fun x ↦ by
    change ι (x ⊔ -x) = ι x ⊔ -(ι x)
    rw [hι_sup, map_neg]
  have hι_disj : ∀ {x y : E}, Disjoint x y ↔ Disjoint (ι x) (ι y) := fun {x y} ↦ by
    rw [_root_.VectorLattice.disjoint_iff, _root_.VectorLattice.disjoint_iff]
    constructor
    · intro h
      have h0 := congrArg ι h
      rwa [hι_inf, hι_abs, hι_abs, map_zero] at h0
    · intro h
      have hle : ι (|x| ⊓ |y|) = 0 := by rwa [hι_inf, hι_abs, hι_abs]
      exact le_antisymm (hι_le.mpr (by rw [hle, map_zero])) (le_inf (abs_nonneg x) (abs_nonneg y))
  have hArchE : IsArchimedeanLatticeGroup E := by
    rw [isArchimedeanLatticeGroup_iff]
    intro x y hx hy hb
    have h0 : ι x = 0 := IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (by simpa using hι_le.mp hx) (by simpa using hι_le.mp hy) fun n ↦ by
      simpa using hι_le.mp (hb n)
    exact le_antisymm (hι_le.mpr (by rw [h0, map_zero])) hx
  have hPPP : HasPrincipalProjectionProperty E := hL.hasPrincipalProjectionProperty
  refine majorizes_iff_nonneg.mpr fun x _ ↦ ?_
  let Good (P : Set (E × E)) : Prop :=
    (∀ p ∈ P, 0 < p.1 ∧ p.2 ∈ principalBand p.1 ∧ 0 ≤ p.2 ∧ Disjoint (x - ι p.2)⁺ (ι p.1)) ∧
      P.Pairwise (fun p q ↦ Disjoint p.1 q.1)
  have hchain : ∀ c : Set (Set (E × E)), c ⊆ {P | Good P} → IsChain (· ⊆ ·) c →
      ∃ ub ∈ {P | Good P}, ∀ P ∈ c, P ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨fun p ⟨P, hPc, hpP⟩ ↦ (hc hPc).1 p hpP, ?_⟩,
      fun P hPc ↦ Set.subset_sUnion_of_mem hPc⟩
    rintro p ⟨P₁, hP₁, hp₁⟩ q ⟨P₂, hP₂, hp₂⟩ hpq
    rcases hch.total hP₁ hP₂ with h12 | h21
    · exact (hc hP₂).2 (h12 hp₁) hp₂ hpq
    · exact (hc hP₁).2 hp₁ (h21 hp₂) hpq
  obtain ⟨P, ⟨hP_prop, hP_disj⟩, hP_max⟩ := zorn_subset {P | Good P} hchain
  have hP_snd_disj : (Prod.snd '' P).Pairwise Disjoint := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    have hpq1 : p ≠ q := fun h ↦ hpq (congrArg Prod.snd h)
    have hpq_disj : Disjoint p.1 q.1 := hP_disj hp hq hpq1
    have hp_sub : principalBand p.1 ≤ disjointComplementSubmodule {q.1} :=
      (principalBand_le_iff (isBand_disjointComplementSubmodule {q.1})).mpr
        (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hpq_disj)
    have hp2_q1 : Disjoint p.2 q.1 := hp_sub (hP_prop p hp).2.1 q.1 rfl
    have hq_sub : principalBand q.1 ≤ disjointComplementSubmodule {p.2} :=
      (principalBand_le_iff (isBand_disjointComplementSubmodule {p.2})).mpr
        (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hp2_q1.symm)
    exact (hq_sub (hP_prop q hq).2.1 p.2 rfl).symm
  obtain ⟨w, hw_lub⟩ := hL (insert 0 (Prod.snd '' P)) ⟨0, Set.mem_insert 0 _⟩
    (by
      rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact le_rfl
      · exact (hP_prop p hp).2.2.1)
    (Set.pairwise_insert.mpr ⟨hP_snd_disj, fun y _ _ ↦
      ⟨disjoint_zero_left y, disjoint_zero_right y⟩⟩)
  by_cases hxw : x ≤ ι w
  · exact ⟨ι w, ⟨w, rfl⟩, hxw⟩
  · exfalso
    obtain ⟨v, w₁, hv_pos, hw₁_mem, hw₁_nonneg, hdisj_new, hv_disj_P⟩ :=
      majorizes_zorn_step ι hι_le hι_disj hdense hPPP hP_prop hw_lub hxw
    have hGood_ins : Good (insert (v, w₁) P) := by
      refine ⟨?_, ?_⟩
      · rintro p (rfl | hp)
        · exact ⟨hv_pos, hw₁_mem, hw₁_nonneg, hdisj_new⟩
        · exact hP_prop p hp
      · rw [Set.pairwise_insert]
        refine ⟨hP_disj, fun q hq _ ↦ ?_⟩
        exact ⟨hv_disj_P q hq, (hv_disj_P q hq).symm⟩
    have hmem_vw : (v, w₁) ∈ P :=
      hP_max hGood_ins (Set.subset_insert _ _) (Set.mem_insert (v, w₁) P)
    exact hv_pos.ne' (disjoint_self_iff.mp (hv_disj_P (v, w₁) hmem_vw))

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is laterally complete. -/
theorem isLaterallyComplete_real : IsLaterallyComplete ℝ := by
  intro S ⟨x₁, hx₁⟩ hS0 hSdisj
  by_cases hex : ∃ x₀ ∈ S, x₀ ≠ 0
  · obtain ⟨x₀, hx₀, hx₀0⟩ := hex
    refine ⟨x₀, fun y hy ↦ ?_, fun w hw ↦ hw hx₀⟩
    rcases eq_or_ne y x₀ with rfl | hne
    · exact le_rfl
    · have hmin : min |y| |x₀| = 0 := hSdisj hy hx₀ hne
      rw [abs_of_nonneg (hS0 y hy), abs_of_nonneg (hS0 x₀ hx₀)] at hmin
      rcases min_choice y x₀ with h | h
      · exact (h.symm.trans hmin) ▸ hS0 x₀ hx₀
      · exact False.elim (hx₀0 (h.symm.trans hmin))
  · push Not at hex
    exact ⟨0, fun y hy ↦ (hex y hy).le, fun w hw ↦ (hex x₁ hx₁) ▸ hw hx₁⟩

/-- Positive witness: `ι → ℝ` is laterally complete for every index type `ι`. -/
theorem isLaterallyComplete_pi {ι : Type*} : IsLaterallyComplete (ι → ℝ) := by
  intro S ⟨f₀, hf₀⟩ hS0 hSdisj
  have hcoord : ∀ k : ι, ∃ s : ℝ, IsLUB ((fun f : ι → ℝ ↦ f k) '' S) s := fun k ↦ by
    by_cases hex : ∃ f ∈ S, f k ≠ 0
    · obtain ⟨f, hfS, hfk⟩ := hex
      refine ⟨f k, ?_, fun w hw ↦ hw ⟨f, hfS, rfl⟩⟩
      rintro _ ⟨g, hgS, rfl⟩
      rcases eq_or_ne g f with rfl | hne
      · exact le_rfl
      · have hmin : min |g k| |f k| = 0 := congrFun (hSdisj hgS hfS hne) k
        rw [abs_of_nonneg (hS0 g hgS k), abs_of_nonneg (hS0 f hfS k)] at hmin
        rcases min_choice (g k) (f k) with h | h
        · change g k ≤ f k
          exact (h.symm.trans hmin) ▸ (hS0 f hfS k)
        · exact (hfk (h.symm.trans hmin)).elim
    · push Not at hex
      exact ⟨0, by rintro _ ⟨f, hfS, rfl⟩; exact (hex f hfS).le,
        fun w hw ↦ hw ⟨f₀, hf₀, hex f₀ hf₀⟩⟩
  choose s hs using hcoord
  exact ⟨s, fun f hfS k ↦ (hs k).1 ⟨f, hfS, rfl⟩,
    fun w hw k ↦ (hs k).2 fun _ ⟨f, hfS, hfeq⟩ ↦ hfeq ▸ hw hfS k⟩

/-- Positive witness: `ℝ` is universally complete. -/
theorem isUniversallyComplete_real : IsUniversallyComplete ℝ :=
  ⟨isDedekindComplete_real, isLaterallyComplete_real⟩

/-- Positive witness: `ℝ` has the projection property. -/
theorem hasProjectionProperty_real : HasProjectionProperty ℝ :=
  IsDedekindComplete.hasProjectionProperty isDedekindComplete_real

/-- Separation witness: `c₀₀ = (ℕ →₀ ℝ)` is Dedekind complete (hence boundedly laterally
complete), yet fails lateral completeness. -/
theorem not_isLaterallyComplete_finsupp : ¬ IsLaterallyComplete (ℕ →₀ ℝ) := by
  intro hL
  let e : ℕ → (ℕ →₀ ℝ) := fun n ↦ Finsupp.single n (1 : ℝ)
  have he0 : ∀ n, 0 ≤ e n := fun n k ↦ by
    dsimp [e]
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  have he_disj : Pairwise (fun m n ↦ Disjoint (e m) (e n)) := fun m n hmn ↦ by
    dsimp only
    rw [disjoint_iff_of_nonneg (he0 m) (he0 n)]
    ext k
    change min (e m k) (e n k) = 0
    dsimp [e]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hm hn <;> simp_all
  obtain ⟨s, hs⟩ := hL.lub_of_indexed e he0 he_disj
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s.support
  have hle : e n n ≤ s n := hs.1 ⟨n, rfl⟩ n
  have hsn : s n = 0 := Finsupp.notMem_support_iff.mp hn
  have henn : e n n = 1 := Finsupp.single_eq_same
  linarith

end Witnesses

end ProjectionProperty

end PaperLib.VectorLattice
