module

public import PaperLib.Algebra.Order.UnitalPOGroup.Mundici
public import PaperLib.Algebra.EffectAlgebra.Refinement
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Ravindran's Riesz Equivalence Between Effect Algebras and Unital PO-Groups

This module proves Ravindran's categorical equivalence between effect algebras satisfying the
Riesz decomposition property (`Order.HasRieszDecomposition`) and unital partially ordered abelian
groups satisfying the Riesz interpolation property (`Order.HasRieszInterpolation`), under
standard Lean axioms:

- **Interval Riesz decomposition and counit isomorphism**: For any unital partially ordered
  abelian group `(A, u)` with `Order.HasRieszInterpolation A`, its Mundici interval effect
  algebra `Order.POInterval A.toPointedPOGroup` satisfies `Order.HasRieszDecomposition`
  (`Order.POInterval.hasRieszDecomposition_of_hasRieszInterpolation`), and the counit
  `ε_A : Gr(Γ(A)) ⟶ A` of Mundici's adjunction is an isomorphism in `Order.POGUnitCat`
  (`Order.universalGroupAdjunction_isIso_counit`).
- **Universal group interpolation and unit isomorphism**: For any effect algebra `E` with
  `Order.HasRieszDecomposition E`, the refinement-equivalence monoid of finite lists over `E` is
  cancellative and satisfies Riesz refinement; its Grothendieck unital PO-group satisfies Riesz
  interpolation and is isomorphic to `(Gr(E), u_E)`. Consequently, `Order.universalGroup E`
  satisfies `Order.HasRieszInterpolation` (`Order.HasRieszInterpolation.of_universalGroup`) and
  the unit `η_E : E ⟶ Γ(Gr(E))` is an isomorphism in `Order.EffectCat`
  (`Order.universalGroupAdjunction_isIso_unit`).
- **Categorical equivalence (`Order.rieszEquivalence`)**: Restricting Mundici's adjunction
  `Order.universalGroupAdjunction` to the full subcategories `Order.EffectRieszCat` and
  `Order.POGUnitRieszCat` yields an adjoint equivalence
  `Order.EffectRieszCat.{u} ≌ Order.POGUnitRieszCat.{u}`.

## Main declarations

- `Order.POInterval.hasRieszDecomposition_of_hasRieszInterpolation`,
  `Order.universalGroupAdjunction_isIso_counit`
- `Order.HasRieszInterpolation.of_universalGroup`, `Order.universalGroupAdjunction_isIso_unit`
- `Order.EffectRieszCat`, `Order.POGUnitRieszCat`, `Order.universalGroupRieszFunctor`,
  `Order.mundiciRieszFunctor`, `Order.universalGroupUnitIsoOfRiesz`,
  `Order.universalGroupCounitIsoOfInterpolation`, `Order.rieszEquivalence`

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

open CategoryTheory

universe u

/-! ### Interval Riesz Decomposition and Counit Isomorphism -/

section CounitIso

open GeneralizedEffectAlgebra EffectAlgebra

/-- If a unital partially ordered abelian group `A` has the Riesz interpolation property, then its
Mundici interval effect algebra `POInterval A.toPointedPOGroup` has the Riesz decomposition
property. -/
theorem POInterval.hasRieszDecomposition_of_hasRieszInterpolation
    (A : UnitalPOGroup.{u}) [HasRieszInterpolation A] :
    HasRieszDecomposition (POInterval A.toPointedPOGroup) where
  exists_decomposition a b₁ b₂ hb ha := by
    have hb_sum : b₁.val + b₂.val ≤ A.unit := POInterval.ortho_iff.mp hb
    have ha_sum : a.val ≤ b₁.val + b₂.val := by
      have h1 := POInterval.le_iff.mp ha
      rwa [POInterval.coe_oadd hb] at h1
    obtain ⟨x₁, hx1_0, hx1_sub, hx1_b1, hx1_a⟩ :=
      HasRieszInterpolation.exists_between (x₁ := (0 : A)) (x₂ := a.val - b₂.val)
        (y₁ := b₁.val) (y₂ := a.val) b₁.nonneg a.nonneg
        (sub_le_iff_le_add.mpr ha_sum) (sub_le_self a.val b₂.nonneg)
    let a₁ : POInterval A.toPointedPOGroup := ⟨x₁, hx1_0, le_trans hx1_b1 b₁.le_point⟩
    have hx2_b2 : a.val - x₁ ≤ b₂.val := sub_le_comm.mp hx1_sub
    let a₂ : POInterval A.toPointedPOGroup :=
      ⟨a.val - x₁, sub_nonneg.mpr hx1_a, le_trans hx2_b2 b₂.le_point⟩
    have ha12_ortho : Ortho a₁ a₂ := by
      rw [POInterval.ortho_iff]
      change x₁ + (a.val - x₁) ≤ A.unit
      rw [add_sub_cancel]
      exact a.le_point
    refine ⟨a₁, a₂, POInterval.le_iff.mpr hx1_b1, POInterval.le_iff.mpr hx2_b2, ha12_ortho, ?_⟩
    apply POInterval.ext
    rw [POInterval.coe_oadd ha12_ortho]
    change a.val = x₁ + (a.val - x₁)
    exact (add_sub_cancel x₁ a.val).symm

private lemma exists_interval_list_sum_eq (A : UnitalPOGroup.{u}) [HasRieszInterpolation A] :
    ∀ (bs : List (POInterval A.toPointedPOGroup)) {c : A},
      0 ≤ c → c ≤ (bs.map POInterval.val).sum →
      ∃ ds : List (POInterval A.toPointedPOGroup), (ds.map POInterval.val).sum = c
  | [], c, hc0, hc_le => by
    simp only [List.map_nil, List.sum_nil] at hc_le
    exact ⟨[], by simp [le_antisymm hc_le hc0]⟩
  | b :: bs, c, hc0, hc_le => by
    simp only [List.map_cons, List.sum_cons] at hc_le
    have hsum_nonneg : 0 ≤ (bs.map POInterval.val).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.nonneg
    obtain ⟨d, hd0, hd_sub, hd_b, hd_c⟩ :=
      HasRieszInterpolation.exists_between (x₁ := (0 : A))
        (x₂ := c - (bs.map POInterval.val).sum) (y₁ := b.val) (y₂ := c)
        b.nonneg hc0 (sub_le_iff_le_add.mpr hc_le) (sub_le_self c hsum_nonneg)
    let d' : POInterval A.toPointedPOGroup := ⟨d, hd0, le_trans hd_b b.le_point⟩
    obtain ⟨ds, hds⟩ := exists_interval_list_sum_eq A bs (sub_nonneg.mpr hd_c)
      (sub_le_comm.mp hd_sub)
    refine ⟨d' :: ds, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    change d + (ds.map POInterval.val).sum = c
    rw [hds, add_sub_cancel]

private lemma counit_hom_surjective (A : UnitalPOGroup.{u}) [HasRieszInterpolation A] :
    Function.Surjective (universalGroup.lift
      (EffectAlgebraHom.id : EffectAlgebraHom (POInterval A.toPointedPOGroup)
        (POInterval A.toPointedPOGroup))) := by
  let ε := universalGroup.lift (EffectAlgebraHom.id :
    EffectAlgebraHom (POInterval A.toPointedPOGroup) (POInterval A.toPointedPOGroup))
  have hnonneg :
      ∀ y : A, 0 ≤ y → ∃ w : universalGroup (POInterval A.toPointedPOGroup), ε w = y := by
    intro y hy
    obtain ⟨n, _, hyn⟩ := A.isOrderUnit_unit.exists_neg_nsmul_le_and_le_nsmul y
    have hrep : ((List.replicate n (1 : POInterval A.toPointedPOGroup)).map POInterval.val).sum =
        n • A.unit := by
      rw [List.map_replicate, POInterval.coe_one, UnitalPOGroup.point_toPointedPOGroup,
        List.sum_replicate]
    obtain ⟨ds, hds⟩ := exists_interval_list_sum_eq A (List.replicate n 1) hy (hrep ▸ hyn)
    refine ⟨(ds.map (universalGroup.ofGr _)).sum, ?_⟩
    rw [map_list_sum, List.map_map]
    have hmap : (ε ∘ universalGroup.ofGr (POInterval A.toPointedPOGroup)) = POInterval.val := by
      ext x
      exact (universalGroup.lift_ofGr
        (EffectAlgebraHom.id : EffectAlgebraHom (POInterval A.toPointedPOGroup)
          (POInterval A.toPointedPOGroup)) x).trans
        (congrArg POInterval.val (EffectAlgebraHom.id_apply x))
    rw [hmap, hds]
  intro y
  obtain ⟨n, hny, _⟩ := A.isOrderUnit_unit.exists_neg_nsmul_le_and_le_nsmul y
  have hy1 : 0 ≤ y + n • A.unit := neg_le_iff_add_nonneg.mp hny
  have hy2 : 0 ≤ n • A.unit := nsmul_nonneg A.isOrderUnit_unit.nonneg n
  obtain ⟨w₁, hw₁⟩ := hnonneg (y + n • A.unit) hy1
  obtain ⟨w₂, hw₂⟩ := hnonneg (n • A.unit) hy2
  refine ⟨w₁ - w₂, ?_⟩
  rw [map_sub, hw₁, hw₂, add_sub_cancel_right]

private lemma interval_list_ofGr_sum_eq_zero_of_sum_nonpos (A : UnitalPOGroup.{u}) :
    ∀ (bs : List (POInterval A.toPointedPOGroup)),
      (bs.map POInterval.val).sum ≤ 0 →
      (bs.map (universalGroup.ofGr _)).sum = 0
  | [], _ => by simp
  | b :: bs, h => by
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have hbs_nonneg : 0 ≤ (bs.map POInterval.val).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.nonneg
    have hb0 : b = 0 := POInterval.ext (le_antisymm
      (le_trans (le_add_of_nonneg_right hbs_nonneg) h) b.nonneg)
    have hbs0 : (bs.map POInterval.val).sum ≤ 0 :=
      le_trans (le_add_of_nonneg_left b.nonneg) h
    rw [hb0, universalGroup.ofGr_zero, zero_add,
      interval_list_ofGr_sum_eq_zero_of_sum_nonpos A bs hbs0]

private lemma exists_interval_list_split (A : UnitalPOGroup.{u}) [HasRieszInterpolation A] :
    ∀ (bs : List (POInterval A.toPointedPOGroup)) {s₀ s' : A},
      0 ≤ s₀ → 0 ≤ s' → (bs.map POInterval.val).sum = s₀ + s' →
      ∃ rs bs' : List (POInterval A.toPointedPOGroup),
        (rs.map POInterval.val).sum = s₀ ∧
        (bs'.map POInterval.val).sum = s' ∧
        (bs.map (universalGroup.ofGr _)).sum =
          (rs.map (universalGroup.ofGr _)).sum + (bs'.map (universalGroup.ofGr _)).sum
  | [], s₀, s', hs0, hs', hsum => by
    simp only [List.map_nil, List.sum_nil] at hsum
    have h0 : s₀ = 0 := le_antisymm (le_trans (le_add_of_nonneg_right hs') hsum.symm.le) hs0
    have h1 : s' = 0 := le_antisymm (le_trans (le_add_of_nonneg_left hs0) hsum.symm.le) hs'
    exact ⟨[], [], by simp [h0], by simp [h1], by simp⟩
  | b :: bs, s₀, s', hs0, hs', hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hbs_nonneg : 0 ≤ (bs.map POInterval.val).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.nonneg
    have hs0_le : s₀ ≤ b.val + (bs.map POInterval.val).sum := by
      rw [hsum]
      exact le_add_of_nonneg_right hs'
    obtain ⟨r₀, hr0_0, hr0_sub, hr0_b, hr0_s0⟩ :=
      HasRieszInterpolation.exists_between (x₁ := (0 : A))
        (x₂ := s₀ - (bs.map POInterval.val).sum) (y₁ := b.val) (y₂ := s₀)
        b.nonneg hs0 (sub_le_iff_le_add.mpr hs0_le) (sub_le_self s₀ hbs_nonneg)
    let r₀' : POInterval A.toPointedPOGroup := ⟨r₀, hr0_0, le_trans hr0_b b.le_point⟩
    let b₀' : POInterval A.toPointedPOGroup :=
      ⟨b.val - r₀, sub_nonneg.mpr hr0_b, le_trans (sub_le_self _ hr0_0) b.le_point⟩
    have h_bs_s'_eq : b.val - s' = s₀ - (bs.map POInterval.val).sum := by
      rw [sub_eq_sub_iff_add_eq_add, hsum, add_comm]
    have hb0'_le_s' : b.val - r₀ ≤ s' := sub_le_comm.mp (h_bs_s'_eq ▸ hr0_sub)
    have hsum' : (bs.map POInterval.val).sum = (s₀ - r₀) + (s' - (b.val - r₀)) := by
      calc (bs.map POInterval.val).sum = (b.val + (bs.map POInterval.val).sum) - b.val := by abel
        _ = (s₀ + s') - b.val := by rw [hsum]
        _ = (s₀ - r₀) + (s' - (b.val - r₀)) := by abel
    obtain ⟨rs, bs', hrs, hbs', hofGr⟩ :=
      exists_interval_list_split A bs (sub_nonneg.mpr hr0_s0) (sub_nonneg.mpr hb0'_le_s') hsum'
    have hortho : Ortho r₀' b₀' := by
      rw [POInterval.ortho_iff]
      change r₀ + (b.val - r₀) ≤ A.unit
      rw [add_sub_cancel]
      exact b.le_point
    have hoadd : oadd r₀' b₀' = b := by
      apply POInterval.ext
      rw [POInterval.coe_oadd hortho]
      exact add_sub_cancel r₀ b.val
    refine ⟨r₀' :: rs, b₀' :: bs', ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      change r₀ + (rs.map POInterval.val).sum = s₀
      rw [hrs, add_sub_cancel]
    · simp only [List.map_cons, List.sum_cons]
      change (b.val - r₀) + (bs'.map POInterval.val).sum = s'
      rw [hbs', add_sub_cancel]
    · simp only [List.map_cons, List.sum_cons]
      rw [← hoadd, universalGroup.ofGr_oadd hortho, hofGr]
      abel

private lemma exists_interval_list_ofGr_sum_eq_add (A : UnitalPOGroup.{u})
    [HasRieszInterpolation A] :
    ∀ (as bs : List (POInterval A.toPointedPOGroup)),
      (bs.map POInterval.val).sum ≤ (as.map POInterval.val).sum →
      ∃ ds : List (POInterval A.toPointedPOGroup),
        (as.map (universalGroup.ofGr _)).sum =
          (ds.map (universalGroup.ofGr _)).sum + (bs.map (universalGroup.ofGr _)).sum
  | [], bs, h =>
    ⟨[], by simp [interval_list_ofGr_sum_eq_zero_of_sum_nonpos A bs h]⟩
  | a₀ :: as, bs, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have hbs_nonneg : 0 ≤ (bs.map POInterval.val).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.nonneg
    have has_nonneg : 0 ≤ (as.map POInterval.val).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.nonneg
    obtain ⟨s₀, hs0_0, hs0_sub, hs0_a0, hs0_bs⟩ :=
      HasRieszInterpolation.exists_between (x₁ := (0 : A))
        (x₂ := (bs.map POInterval.val).sum - (as.map POInterval.val).sum)
        (y₁ := a₀.val) (y₂ := (bs.map POInterval.val).sum)
        a₀.nonneg hbs_nonneg (sub_le_iff_le_add.mpr h)
        (sub_le_self _ has_nonneg)
    let s' := (bs.map POInterval.val).sum - s₀
    obtain ⟨rs, bs', hrs, hbs', hsplit⟩ :=
      exists_interval_list_split A bs hs0_0 (sub_nonneg.mpr hs0_bs)
        (add_sub_cancel s₀ _).symm
    let d₀ : POInterval A.toPointedPOGroup :=
      ⟨a₀.val - s₀, sub_nonneg.mpr hs0_a0, le_trans (sub_le_self _ hs0_0) a₀.le_point⟩
    have hd0_ortho : ListOrthoSum (d₀ :: rs) a₀ := by
      rw [POInterval.listOrthoSum_iff_sum_eq]
      simp only [List.map_cons, List.sum_cons]
      change (a₀.val - s₀) + (rs.map POInterval.val).sum = a₀.val
      rw [hrs, sub_add_cancel]
    have ha0_eq : universalGroup.ofGr _ a₀ =
        universalGroup.ofGr _ d₀ + (rs.map (universalGroup.ofGr _)).sum := by
      have h1 : ∀ (zs : List (POInterval A.toPointedPOGroup)) (t : POInterval A.toPointedPOGroup),
          ListOrthoSum zs t → universalGroup.ofGr _ t = (zs.map (universalGroup.ofGr _)).sum := by
        intro zs t hzt
        induction hzt with
        | nil => exact universalGroup.ofGr_zero _
        | cons ho _ ih =>
          rw [universalGroup.ofGr_oadd ho, List.map_cons, List.sum_cons, ih]
      simpa using h1 (d₀ :: rs) a₀ hd0_ortho
    obtain ⟨ds, hds⟩ := exists_interval_list_ofGr_sum_eq_add A as bs'
      (hbs'.le.trans (sub_le_comm.mp hs0_sub))
    refine ⟨d₀ :: ds, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [ha0_eq, hds, hsplit]
    abel

private lemma counit_hom_reflect_nonneg (A : UnitalPOGroup.{u}) [HasRieszInterpolation A]
    (w : universalGroup (POInterval A.toPointedPOGroup))
    (hw : 0 ≤ universalGroup.lift
      (EffectAlgebraHom.id : EffectAlgebraHom (POInterval A.toPointedPOGroup)
        (POInterval A.toPointedPOGroup)) w) :
    0 ≤ w := by
  let U := universalGroup (POInterval A.toPointedPOGroup)
  obtain ⟨u, huw, hu0⟩ := @exists_ge_ge U _ U.isDirectedOrder w 0
  obtain ⟨as, has⟩ := (universalGroup.nonneg_iff_exists_list_ofGr _).mp hu0
  obtain ⟨bs, hbs⟩ := (universalGroup.nonneg_iff_exists_list_ofGr _).mp (sub_nonneg.mpr huw)
  have hw_eq :
      w = (as.map (universalGroup.ofGr _)).sum - (bs.map (universalGroup.ofGr _)).sum := by
    rw [← has, ← hbs, sub_sub_cancel]
  let ε := universalGroup.lift (EffectAlgebraHom.id :
    EffectAlgebraHom (POInterval A.toPointedPOGroup) (POInterval A.toPointedPOGroup))
  have hmap : (ε ∘ universalGroup.ofGr (POInterval A.toPointedPOGroup)) = POInterval.val := by
    ext x
    exact (universalGroup.lift_ofGr
      (EffectAlgebraHom.id : EffectAlgebraHom (POInterval A.toPointedPOGroup)
        (POInterval A.toPointedPOGroup)) x).trans
      (congrArg POInterval.val (EffectAlgebraHom.id_apply x))
  have hεw : ε w = (as.map POInterval.val).sum - (bs.map POInterval.val).sum := by
    rw [hw_eq, map_sub, map_list_sum, map_list_sum, List.map_map, List.map_map, hmap]
  have hle : (bs.map POInterval.val).sum ≤ (as.map POInterval.val).sum :=
    sub_nonneg.mp (hεw ▸ hw)
  obtain ⟨ds, hds⟩ := exists_interval_list_ofGr_sum_eq_add A as bs hle
  have hw_ds : w = (ds.map (universalGroup.ofGr _)).sum := by
    rw [hw_eq, hds, add_sub_cancel_right]
  rw [hw_ds]
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    exact universalGroup.ofGr_nonneg _ d

/-- For any unital partially ordered abelian group `A` with Riesz interpolation, the counit
`universalGroupAdjunction.counit.app A : Gr(Γ(A)) ⟶ A` is an isomorphism in `POGUnitCat`. -/
theorem universalGroupAdjunction_isIso_counit (A : POGUnitCat.{u}) [HasRieszInterpolation A] :
    IsIso (universalGroupAdjunction.counit.app A) := by
  rw [universalGroupAdjunction_counit_app]
  let ε := universalGroup.lift (EffectAlgebraHom.id :
    EffectAlgebraHom (POInterval A.toPointedPOGroup) (POInterval A.toPointedPOGroup))
  have hinj : Function.Injective ε := by
    intro w₁ w₂ h
    have h0 : ε (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 : 0 ≤ w₁ - w₂ := counit_hom_reflect_nonneg A (w₁ - w₂) (by rw [h0])
    have h2 : 0 ≤ w₂ - w₁ := by
      apply counit_hom_reflect_nonneg A (w₂ - w₁)
      rw [map_sub, h, sub_self]
    exact le_antisymm (sub_nonneg.mp h2) (sub_nonneg.mp h1)
  let e := AddEquiv.ofBijective ε.toOrderAddMonoidHom.toAddMonoidHom
    ⟨hinj, counit_hom_surjective A⟩
  have he_apply : ∀ x, e x = ε x := fun x ↦ UnitalPOGroupHom.toOrderAddMonoidHom_apply ε x
  let g : UnitalPOGroupHom A (universalGroup (POInterval A.toPointedPOGroup)) :=
    { toOrderAddMonoidHom :=
        { toFun := e.symm
          map_zero' := e.symm.map_zero
          map_add' := e.symm.map_add
          monotone' := fun x y hxy ↦ by
            rw [← sub_nonneg, ← map_sub]
            apply counit_hom_reflect_nonneg A (e.symm (y - x))
            rw [← he_apply, e.apply_symm_apply]
            exact sub_nonneg.mpr hxy }
      map_unit' := by
        apply hinj
        change e (e.symm A.unit) = ε (universalGroup (POInterval A.toPointedPOGroup)).unit
        rw [e.apply_symm_apply, UnitalPOGroupHom.map_unit ε] }
  refine ⟨⟨POGUnitCat.ofHom g, POGUnitCat.ext fun (x : universalGroup
      (POInterval A.toPointedPOGroup)) ↦ ?_, POGUnitCat.ext fun y ↦ ?_⟩⟩
  · change e.symm (ε x) = x
    rw [← he_apply, e.symm_apply_apply]
  · change ε (e.symm y) = y
    rw [← he_apply, e.apply_symm_apply]

end CounitIso

/-! ### Universal Group Interpolation and Unit Isomorphism -/

section UnitIso

open GeneralizedEffectAlgebra EffectAlgebra

private lemma ortho_oadd_four {E : Type*} [GeneralizedEffectAlgebra E] {a b c d : E}
    (hab : Ortho a b) (hcd : Ortho c d) (h : Ortho (oadd a b) (oadd c d)) :
    Ortho a c ∧ Ortho b d ∧ Ortho (oadd a c) (oadd b d) ∧
      oadd (oadd a b) (oadd c d) = oadd (oadd a c) (oadd b d) := by
  have hac : Ortho a c :=
    ortho_of_le_left (le_oadd_left hab) (ortho_of_le_right (le_oadd_left hcd) h)
  have hbd : Ortho b d :=
    ortho_of_le_left (le_oadd_right hab) (ortho_of_le_right (le_oadd_right hcd) h)
  have hab_c : Ortho (oadd a b) c := ortho_left_of_ortho_oadd_right hcd h
  have habc_d : Ortho (oadd (oadd a b) c) d := (ortho_assoc_iff hab_c hcd).mpr h
  have hbc : Ortho b c := ortho_right_of_ortho_oadd_left hab hab_c
  have ha_bc : Ortho a (oadd b c) := (ortho_assoc_iff hab hbc).mp hab_c
  have ha_cb : Ortho a (oadd c b) := by rwa [oadd_comm c b]
  have hac_b : Ortho (oadd a c) b := (ortho_assoc_iff hac hbc.symm).mpr ha_cb
  have heq3 : oadd (oadd a b) c = oadd (oadd a c) b := by
    rw [oadd_assoc hab hbc, oadd_comm b c, ← oadd_assoc hac hbc.symm]
  have hacb_d : Ortho (oadd (oadd a c) b) d := heq3 ▸ habc_d
  have hac_bd : Ortho (oadd a c) (oadd b d) := (ortho_assoc_iff hac_b hbd).mp hacb_d
  refine ⟨hac, hbd, hac_bd, ?_⟩
  rw [← oadd_assoc hab_c hcd, heq3, oadd_assoc hac_b hbd]

private lemma listOrthoSum_ofFn_zero {E : Type*} [GeneralizedEffectAlgebra E] :
    ∀ n : ℕ, ListOrthoSum (List.ofFn fun _ : Fin n ↦ (0 : E)) 0
  | 0 => by simp [List.ofFn_zero]
  | n + 1 => by
    rw [List.ofFn_succ]
    have hcons := ListOrthoSum.cons (ortho_zero_left (0 : E)) (listOrthoSum_ofFn_zero n)
    rwa [oadd_zero_left] at hcons

private lemma listOrthoSum_ofFn_single {E : Type*} [GeneralizedEffectAlgebra E] :
    ∀ {n : ℕ} (i : Fin n) (x : E),
      ListOrthoSum (List.ofFn fun j : Fin n ↦ if i = j then x else 0) x
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, x => by
    rw [List.ofFn_succ]
    refine Fin.cases ?_ ?_ i
    · have h0 : (if (0 : Fin (n + 1)) = 0 then x else (0 : E)) = x := by simp
      have htail : (fun j : Fin n ↦ if (0 : Fin (n + 1)) = j.succ then x else (0 : E)) =
          fun _ ↦ 0 := by
        ext j
        split_ifs with h
        · exact absurd h.symm (Fin.succ_ne_zero j)
        · rfl
      rw [h0, htail]
      have hcons := ListOrthoSum.cons (ortho_zero_right x) (listOrthoSum_ofFn_zero n)
      rwa [oadd_zero_right] at hcons
    · intro i'
      have h0 : (if i'.succ = (0 : Fin (n + 1)) then x else (0 : E)) = 0 := by
        split_ifs with h
        · exact absurd h (Fin.succ_ne_zero i')
        · rfl
      have htail : (fun j : Fin n ↦ if i'.succ = j.succ then x else (0 : E)) =
          fun j ↦ if i' = j then x else 0 := by
        ext j
        simp only [Fin.succ_inj]
      rw [h0, htail]
      have hcons := ListOrthoSum.cons (ortho_zero_left x) (listOrthoSum_ofFn_single i' x)
      rwa [oadd_zero_left] at hcons

private lemma listOrthoSum_ofFn_single_symm {E : Type*} [GeneralizedEffectAlgebra E]
    {n : ℕ} (j : Fin n) (x : E) :
    ListOrthoSum (List.ofFn fun i : Fin n ↦ if i = j then x else 0) x := by
  have heq : (fun i : Fin n ↦ if i = j then x else 0) =
      fun i : Fin n ↦ if j = i then x else 0 := by
    ext i
    simp only [eq_comm]
  rw [heq]
  exact listOrthoSum_ofFn_single j x

private lemma list_ofFn_cast {α : Type*} {m n : ℕ} (h : m = n) (f : Fin n → α) :
    List.ofFn (fun i : Fin m ↦ f (i.cast h)) = List.ofFn f := by
  subst h
  rfl

private lemma list_ofFn_addCases {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    List.ofFn (Fin.addCases f g) = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    rw [List.getElem_ofFn]
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by simp [hkm]), List.getElem_ofFn]
      exact Fin.addCases_left ⟨k, hkm⟩
    · have hkm' : k - m < n := by simp only [List.length_ofFn] at hk1; omega
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hidx : (⟨k, by simp only [List.length_ofFn] at hk1; exact hk1⟩ : Fin (m + n)) =
          Fin.natAdd m ⟨k - m, hkm'⟩ := by ext; simp; omega
      rw [hidx, Fin.addCases_right]
      congr 1; ext; simp

private lemma list_ofFn_split {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) :
    List.ofFn f = List.ofFn (fun i : Fin m ↦ f (Fin.castAdd n i)) ++
      List.ofFn (fun j : Fin n ↦ f (Fin.natAdd m j)) := by
  rw [← list_ofFn_addCases]
  congr 1; ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.addCases_left]
  · rw [Fin.addCases_right]

private lemma list_append_eq_ofFn_addCases {α : Type*} (xs ys : List α) :
    xs ++ ys = List.ofFn (Fin.addCases (fun i : Fin xs.length ↦ xs[i])
      (fun j : Fin ys.length ↦ ys[j])) := by
  rw [list_ofFn_addCases]
  simp only [Fin.getElem_fin, List.ofFn_getElem]

private lemma list_append_singleton_eq_ofFn {α : Type*} (xs : List α) (z : α) :
    xs ++ [z] = List.ofFn (Fin.addCases (fun i : Fin xs.length ↦ xs[i])
      (fun _ : Fin 1 ↦ z)) := by
  rw [list_ofFn_addCases]
  simp only [Fin.getElem_fin, List.ofFn_getElem, List.ofFn_succ, List.ofFn_zero]

private lemma listOrthoSum_ofFn_oadd {E : Type*} [GeneralizedEffectAlgebra E] :
    ∀ {n : ℕ} {u v : Fin n → E} {x y : E},
      ListOrthoSum (List.ofFn u) x → ListOrthoSum (List.ofFn v) y → Ortho x y →
      (∀ i : Fin n, Ortho (u i) (v i)) ∧
        ListOrthoSum (List.ofFn fun i : Fin n ↦ oadd (u i) (v i)) (oadd x y)
  | 0, u, v, x, y, hu, hv, _ => by
    rw [List.ofFn_zero, listOrthoSum_nil_iff] at hu hv
    subst hu; subst hv
    exact ⟨fun i ↦ Fin.elim0 i, by simp [List.ofFn_zero]⟩
  | n + 1, u, v, x, y, hu, hv, hxy => by
    rw [List.ofFn_succ] at hu hv
    rcases listOrthoSum_cons_iff.mp hu with ⟨x', hx', hu0, rfl⟩
    rcases listOrthoSum_cons_iff.mp hv with ⟨y', hy', hv0, rfl⟩
    obtain ⟨h0, hx'y', h_outer, heq⟩ := ortho_oadd_four hu0 hv0 hxy
    obtain ⟨h_tail, hsum_tail⟩ := listOrthoSum_ofFn_oadd hx' hy' hx'y'
    refine ⟨Fin.cases h0 h_tail, ?_⟩
    rw [List.ofFn_succ, heq]
    exact ListOrthoSum.cons h_outer hsum_tail

private lemma exists_listOrthoSum_ofFn_transpose {E : Type*} [GeneralizedEffectAlgebra E] :
    ∀ {m n : ℕ} {g : Fin m → Fin n → E} {h : Fin m → E} {s : E},
      (∀ i : Fin m, ListOrthoSum (List.ofFn fun j : Fin n ↦ g i j) (h i)) →
      ListOrthoSum (List.ofFn h) s →
      ∃ t : Fin n → E,
        (∀ j : Fin n, ListOrthoSum (List.ofFn fun i : Fin m ↦ g i j) (t j)) ∧
        ListOrthoSum (List.ofFn t) s
  | 0, n, g, h, s, _, hh => by
    rw [List.ofFn_zero, listOrthoSum_nil_iff] at hh
    subst hh
    exact ⟨fun _ ↦ 0, fun _ ↦ by simp [List.ofFn_zero], listOrthoSum_ofFn_zero n⟩
  | m + 1, n, g, h, s, hg, hh => by
    rw [List.ofFn_succ] at hh
    rcases listOrthoSum_cons_iff.mp hh with ⟨s', hs', hh0, rfl⟩
    obtain ⟨t', ht'col, ht'sum⟩ :=
      exists_listOrthoSum_ofFn_transpose (fun i : Fin m ↦ hg i.succ) hs'
    obtain ⟨hortho, hsum⟩ := listOrthoSum_ofFn_oadd (hg 0) ht'sum hh0
    refine ⟨fun j ↦ oadd (g 0 j) (t' j), fun j ↦ ?_, hsum⟩
    rw [List.ofFn_succ]
    exact ListOrthoSum.cons (hortho j) (ht'col j)

private def ListRef {E : Type u} [EffectAlgebra E] (xs ys : List E) : Prop :=
  ∃ c : Fin xs.length → Fin ys.length → E,
    (∀ i : Fin xs.length, ListOrthoSum (List.ofFn fun j ↦ c i j) xs[i]) ∧
    (∀ j : Fin ys.length, ListOrthoSum (List.ofFn fun i ↦ c i j) ys[j])

private lemma listRef_ofFn_iff {E : Type u} [EffectAlgebra E] {m n : ℕ}
    (f : Fin m → E) (g : Fin n → E) :
    ListRef (List.ofFn f) (List.ofFn g) ↔
      ∃ c : Fin m → Fin n → E,
        (∀ i : Fin m, ListOrthoSum (List.ofFn fun j ↦ c i j) (f i)) ∧
        (∀ j : Fin n, ListOrthoSum (List.ofFn fun i ↦ c i j) (g j)) := by
  constructor
  · rintro ⟨c, hr, hc⟩
    refine ⟨fun i j ↦ c (i.cast List.length_ofFn.symm) (j.cast List.length_ofFn.symm),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · have hri := hr (i.cast List.length_ofFn.symm)
      simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast, Fin.eta] at hri
      rw [list_ofFn_cast List.length_ofFn.symm (c (i.cast List.length_ofFn.symm))]
      exact hri
    · have hcj := hc (j.cast List.length_ofFn.symm)
      simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast, Fin.eta] at hcj
      rw [list_ofFn_cast List.length_ofFn.symm (fun k ↦ c k (j.cast List.length_ofFn.symm))]
      exact hcj
  · rintro ⟨c, hr, hc⟩
    refine ⟨fun i j ↦ c (i.cast List.length_ofFn) (j.cast List.length_ofFn),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_ofFn]
      rw [list_ofFn_cast List.length_ofFn (c (i.cast List.length_ofFn))]
      exact hr (i.cast List.length_ofFn)
    · simp only [Fin.getElem_fin, List.getElem_ofFn]
      rw [list_ofFn_cast List.length_ofFn (fun k ↦ c k (j.cast List.length_ofFn))]
      exact hc (j.cast List.length_ofFn)

private lemma listRef_refl {E : Type u} [EffectAlgebra E] (xs : List E) : ListRef xs xs := by
  refine ⟨fun i j ↦ if i = j then xs[i] else 0,
    fun i ↦ listOrthoSum_ofFn_single i xs[i], fun j ↦ ?_⟩
  have hcol : (fun i : Fin xs.length ↦ if i = j then xs[i] else 0) =
      fun i : Fin xs.length ↦ if i = j then xs[j] else 0 := by
    ext i; split_ifs with h
    · subst h; rfl
    · rfl
  rw [hcol]
  exact listOrthoSum_ofFn_single_symm j xs[j]

private lemma listRef_symm {E : Type u} [EffectAlgebra E] {xs ys : List E}
    (h : ListRef xs ys) : ListRef ys xs :=
  let ⟨c, hr, hc⟩ := h
  ⟨fun j i ↦ c i j, hc, hr⟩

private lemma listRef_trans {E : Type u} [EffectAlgebra E] [HasRieszDecomposition E]
    {xs ys zs : List E} (h₁ : ListRef xs ys) (h₂ : ListRef ys zs) : ListRef xs zs := by
  obtain ⟨c₁, hr₁, hc₁⟩ := h₁
  obtain ⟨c₂, hr₂, hc₂⟩ := h₂
  have hex : ∀ j : Fin ys.length, ∃ e : Fin xs.length → Fin zs.length → E,
      (∀ i : Fin xs.length, ListOrthoSum (List.ofFn fun k ↦ e i k) (c₁ i j)) ∧
      (∀ k : Fin zs.length, ListOrthoSum (List.ofFn fun i ↦ e i k) (c₂ j k)) :=
    fun j ↦ exists_listOrthoSum_refinement (hc₁ j) (hr₂ j)
  choose e he₁ he₂ using hex
  have hrow : ∀ i : Fin xs.length, ∃ t : Fin zs.length → E,
      (∀ k : Fin zs.length, ListOrthoSum (List.ofFn fun j ↦ e j i k) (t k)) ∧
      ListOrthoSum (List.ofFn t) xs[i] :=
    fun i ↦ exists_listOrthoSum_ofFn_transpose (fun j ↦ he₁ j i) (hr₁ i)
  choose f hf_col hf_sum using hrow
  refine ⟨f, hf_sum, fun k ↦ ?_⟩
  obtain ⟨u, hu_col, hu_sum⟩ :=
    exists_listOrthoSum_ofFn_transpose (fun j ↦ he₂ j k) (hc₂ k)
  have h_eq : u = fun i ↦ f i k := by ext i; exact listOrthoSum_unique (hu_col i) (hf_col i k)
  rwa [← h_eq]

private def listRefSetoid (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] :
    Setoid (List E) where
  r := ListRef
  iseqv := ⟨listRef_refl, listRef_symm, listRef_trans⟩

private lemma listRef_append {E : Type u} [EffectAlgebra E] {xs₁ ys₁ xs₂ ys₂ : List E}
    (h₁ : ListRef xs₁ ys₁) (h₂ : ListRef xs₂ ys₂) :
    ListRef (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  obtain ⟨c₁, hr₁, hc₁⟩ := h₁
  obtain ⟨c₂, hr₂, hc₂⟩ := h₂
  rw [list_append_eq_ofFn_addCases xs₁ xs₂, list_append_eq_ofFn_addCases ys₁ ys₂,
    listRef_ofFn_iff]
  let c : Fin (xs₁.length + xs₂.length) → Fin (ys₁.length + ys₂.length) → E :=
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ c₁ i₁ j₁) (fun _ ↦ 0))
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ c₂ i₂ j₂))
  refine ⟨c, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · dsimp [c]; rw [Fin.addCases_left, Fin.addCases_left, list_ofFn_addCases]
      have h := listOrthoSum_append (hr₁ i₁) (listOrthoSum_ofFn_zero ys₂.length)
        (ortho_zero_right _)
      rwa [oadd_zero_right] at h
    · dsimp [c]; rw [Fin.addCases_right, Fin.addCases_right, list_ofFn_addCases]
      have h := listOrthoSum_append (listOrthoSum_ofFn_zero ys₁.length) (hr₂ i₂)
        (ortho_zero_left _)
      rwa [oadd_zero_left] at h
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [Fin.addCases_left]
      have hcol : (fun i : Fin (xs₁.length + xs₂.length) ↦
          c i (Fin.castAdd ys₂.length j₁)) =
          Fin.addCases (fun i₁ ↦ c₁ i₁ j₁) (fun _ ↦ 0) := by
        ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
          simp [c, Fin.addCases_left, Fin.addCases_right]
      rw [hcol, list_ofFn_addCases]
      have h := listOrthoSum_append (hc₁ j₁) (listOrthoSum_ofFn_zero xs₂.length)
        (ortho_zero_right _)
      rwa [oadd_zero_right] at h
    · rw [Fin.addCases_right]
      have hcol : (fun i : Fin (xs₁.length + xs₂.length) ↦
          c i (Fin.natAdd ys₁.length j₂)) =
          Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ c₂ i₂ j₂) := by
        ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
          simp [c, Fin.addCases_left, Fin.addCases_right]
      rw [hcol, list_ofFn_addCases]
      have h := listOrthoSum_append (listOrthoSum_ofFn_zero xs₁.length) (hc₂ j₂)
        (ortho_zero_left _)
      rwa [oadd_zero_left] at h

private lemma listRef_append_comm {E : Type u} [EffectAlgebra E] (xs ys : List E) :
    ListRef (xs ++ ys) (ys ++ xs) := by
  rw [list_append_eq_ofFn_addCases xs ys, list_append_eq_ofFn_addCases ys xs,
    listRef_ofFn_iff]
  let c : Fin (xs.length + ys.length) → Fin (ys.length + xs.length) → E :=
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun _ ↦ 0) (fun i₁' ↦ if i₁ = i₁' then xs[i₁] else 0))
      (fun i₂ ↦ Fin.addCases (fun i₂' ↦ if i₂ = i₂' then ys[i₂] else 0) (fun _ ↦ 0))
  refine ⟨c, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · dsimp [c]; rw [Fin.addCases_left, Fin.addCases_left, list_ofFn_addCases]
      have h := listOrthoSum_append (listOrthoSum_ofFn_zero ys.length)
        (listOrthoSum_ofFn_single i₁ xs[i₁]) (ortho_zero_left _)
      rwa [oadd_zero_left] at h
    · dsimp [c]; rw [Fin.addCases_right, Fin.addCases_right, list_ofFn_addCases]
      have h := listOrthoSum_append (listOrthoSum_ofFn_single i₂ ys[i₂])
        (listOrthoSum_ofFn_zero xs.length) (ortho_zero_right _)
      rwa [oadd_zero_right] at h
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [Fin.addCases_left]
      have hcol : (fun i : Fin (xs.length + ys.length) ↦
          c i (Fin.castAdd xs.length j₁)) =
          Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ if i₂ = j₁ then ys[j₁] else 0) := by
        ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · simp [c, Fin.addCases_left]
        · simp only [c, Fin.addCases_right, Fin.addCases_left]
          split_ifs with h
          · exact congrArg (fun k : Fin ys.length ↦ ys[k]) h
          · rfl
      rw [hcol, list_ofFn_addCases]
      have h := listOrthoSum_append (listOrthoSum_ofFn_zero xs.length)
        (listOrthoSum_ofFn_single_symm j₁ ys[j₁]) (ortho_zero_left _)
      rwa [oadd_zero_left] at h
    · rw [Fin.addCases_right]
      have hcol : (fun i : Fin (xs.length + ys.length) ↦
          c i (Fin.natAdd ys.length j₂)) =
          Fin.addCases (fun i₁ ↦ if i₁ = j₂ then xs[j₂] else 0) (fun _ ↦ 0) := by
        ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · simp only [c, Fin.addCases_left, Fin.addCases_right]
          split_ifs with h
          · exact congrArg (fun k : Fin xs.length ↦ xs[k]) h
          · rfl
        · simp [c, Fin.addCases_right]
      rw [hcol, list_ofFn_addCases]
      have h := listOrthoSum_append (listOrthoSum_ofFn_single_symm j₂ xs[j₂])
        (listOrthoSum_ofFn_zero ys.length) (ortho_zero_right _)
      rwa [oadd_zero_right] at h

private abbrev RefMonoid (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] : Type u :=
  Quotient (listRefSetoid E)

private abbrev refMk {E : Type u} [EffectAlgebra E] [HasRieszDecomposition E]
    (xs : List E) : RefMonoid E :=
  Quotient.mk (listRefSetoid E) xs

private instance instZeroRefMonoid (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] :
    Zero (RefMonoid E) where
  zero := refMk []

private instance instAddRefMonoid (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] :
    Add (RefMonoid E) where
  add x y := Quotient.liftOn₂ x y (fun xs ys ↦ refMk (xs ++ ys))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (listRef_append h₁ h₂)

private instance instAddCommMonoidRefMonoid (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : AddCommMonoid (RefMonoid E) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun xs ys zs ↦ by
    change refMk ((xs ++ ys) ++ zs) = refMk (xs ++ (ys ++ zs))
    rw [List.append_assoc]
  zero_add x := Quotient.inductionOn x fun xs ↦ by
    change refMk ([] ++ xs) = refMk xs
    rw [List.nil_append]
  add_zero x := Quotient.inductionOn x fun xs ↦ by
    change refMk (xs ++ []) = refMk xs
    rw [List.append_nil]
  nsmul := nsmulRec
  add_comm x y := Quotient.inductionOn₂ x y fun xs ys ↦
    Quotient.sound (listRef_append_comm xs ys)

private lemma listRef_diag_split {E : Type u} [EffectAlgebra E] {n : ℕ}
    (u v w : Fin n → E) (h : ∀ i : Fin n, Ortho (u i) (v i) ∧ oadd (u i) (v i) = w i) :
    ListRef (List.ofFn w) (List.ofFn u ++ List.ofFn v) := by
  rw [← list_ofFn_addCases u v, listRef_ofFn_iff]
  let c : Fin n → Fin (n + n) → E := fun i ↦
    Fin.addCases (fun j₁ ↦ if i = j₁ then u i else 0) (fun j₂ ↦ if i = j₂ then v i else 0)
  refine ⟨c, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp [c]; rw [list_ofFn_addCases]
    exact (h i).2 ▸ listOrthoSum_append (listOrthoSum_ofFn_single i (u i))
      (listOrthoSum_ofFn_single i (v i)) (h i).1
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [Fin.addCases_left]
      have hcol : (fun i : Fin n ↦ c i (Fin.castAdd n j₁)) =
          fun i : Fin n ↦ if i = j₁ then u j₁ else 0 := by
        ext i; dsimp [c]; rw [Fin.addCases_left]
        split_ifs with h0
        · subst h0; rfl
        · rfl
      rw [hcol]
      exact listOrthoSum_ofFn_single_symm j₁ (u j₁)
    · rw [Fin.addCases_right]
      have hcol : (fun i : Fin n ↦ c i (Fin.natAdd n j₂)) =
          fun i : Fin n ↦ if i = j₂ then v j₂ else 0 := by
        ext i; dsimp [c]; rw [Fin.addCases_right]
        split_ifs with h0
        · subst h0; rfl
        · rfl
      rw [hcol]
      exact listOrthoSum_ofFn_single_symm j₂ (v j₂)

private lemma refMonoid_refinement {E : Type u} [EffectAlgebra E] [HasRieszDecomposition E]
    (x₁ x₂ y₁ y₂ : RefMonoid E) (h : x₁ + x₂ = y₁ + y₂) :
    ∃ c₁₁ c₁₂ c₂₁ c₂₂ : RefMonoid E,
      x₁ = c₁₁ + c₁₂ ∧ x₂ = c₂₁ + c₂₂ ∧ y₁ = c₁₁ + c₂₁ ∧ y₂ = c₁₂ + c₂₂ := by
  induction x₁, x₂, y₁ using Quotient.inductionOn₃ with
  | h xs₁ xs₂ ys₁ =>
    induction y₂ using Quotient.inductionOn with
    | h ys₂ =>
      have href : ListRef (xs₁ ++ xs₂) (ys₁ ++ ys₂) := Quotient.exact h
      rw [list_append_eq_ofFn_addCases xs₁ xs₂, list_append_eq_ofFn_addCases ys₁ ys₂,
        listRef_ofFn_iff] at href
      obtain ⟨c, hr, hc⟩ := href
      let c₁₁ : Fin xs₁.length → Fin ys₁.length → E :=
        fun i j ↦ c (Fin.castAdd xs₂.length i) (Fin.castAdd ys₂.length j)
      let c₁₂ : Fin xs₁.length → Fin ys₂.length → E :=
        fun i j ↦ c (Fin.castAdd xs₂.length i) (Fin.natAdd ys₁.length j)
      let c₂₁ : Fin xs₂.length → Fin ys₁.length → E :=
        fun i j ↦ c (Fin.natAdd xs₁.length i) (Fin.castAdd ys₂.length j)
      let c₂₂ : Fin xs₂.length → Fin ys₂.length → E :=
        fun i j ↦ c (Fin.natAdd xs₁.length i) (Fin.natAdd ys₁.length j)
      have hrow1 : ∀ i : Fin xs₁.length, ∃ u₁ u₂,
          ListOrthoSum (List.ofFn fun j ↦ c₁₁ i j) u₁ ∧
          ListOrthoSum (List.ofFn fun j ↦ c₁₂ i j) u₂ ∧
          Ortho u₁ u₂ ∧ xs₁[i] = oadd u₁ u₂ := by
        intro i
        have hri := hr (Fin.castAdd xs₂.length i)
        rw [Fin.addCases_left, list_ofFn_split] at hri
        exact listOrthoSum_append_iff.mp hri
      have hrow2 : ∀ i : Fin xs₂.length, ∃ u₃ u₄,
          ListOrthoSum (List.ofFn fun j ↦ c₂₁ i j) u₃ ∧
          ListOrthoSum (List.ofFn fun j ↦ c₂₂ i j) u₄ ∧
          Ortho u₃ u₄ ∧ xs₂[i] = oadd u₃ u₄ := by
        intro i
        have hri := hr (Fin.natAdd xs₁.length i)
        rw [Fin.addCases_right, list_ofFn_split] at hri
        exact listOrthoSum_append_iff.mp hri
      have hcol1 : ∀ j : Fin ys₁.length, ∃ v₁ v₃,
          ListOrthoSum (List.ofFn fun i ↦ c₁₁ i j) v₁ ∧
          ListOrthoSum (List.ofFn fun i ↦ c₂₁ i j) v₃ ∧
          Ortho v₁ v₃ ∧ ys₁[j] = oadd v₁ v₃ := by
        intro j
        have hcj := hc (Fin.castAdd ys₂.length j)
        rw [Fin.addCases_left, list_ofFn_split] at hcj
        exact listOrthoSum_append_iff.mp hcj
      have hcol2 : ∀ j : Fin ys₂.length, ∃ v₂ v₄,
          ListOrthoSum (List.ofFn fun i ↦ c₁₂ i j) v₂ ∧
          ListOrthoSum (List.ofFn fun i ↦ c₂₂ i j) v₄ ∧
          Ortho v₂ v₄ ∧ ys₂[j] = oadd v₂ v₄ := by
        intro j
        have hcj := hc (Fin.natAdd ys₁.length j)
        rw [Fin.addCases_right, list_ofFn_split] at hcj
        exact listOrthoSum_append_iff.mp hcj
      choose u₁ u₂ hu₁ hu₂ hu_ortho hu_eq using hrow1
      choose u₃ u₄ hu₃ hu₄ hu34_ortho hu34_eq using hrow2
      choose v₁ v₃ hv₁ hv₃ hv_ortho hv_eq using hcol1
      choose v₂ v₄ hv₂ hv₄ hv24_ortho hv24_eq using hcol2
      have h11 : ListRef (List.ofFn u₁) (List.ofFn v₁) :=
        (listRef_ofFn_iff u₁ v₁).mpr ⟨c₁₁, hu₁, hv₁⟩
      have h12 : ListRef (List.ofFn u₂) (List.ofFn v₂) :=
        (listRef_ofFn_iff u₂ v₂).mpr ⟨c₁₂, hu₂, hv₂⟩
      have h21 : ListRef (List.ofFn u₃) (List.ofFn v₃) :=
        (listRef_ofFn_iff u₃ v₃).mpr ⟨c₂₁, hu₃, hv₃⟩
      have h22 : ListRef (List.ofFn u₄) (List.ofFn v₄) :=
        (listRef_ofFn_iff u₄ v₄).mpr ⟨c₂₂, hu₄, hv₄⟩
      refine ⟨refMk (List.ofFn u₁), refMk (List.ofFn u₂), refMk (List.ofFn u₃),
        refMk (List.ofFn u₄), ?_, ?_, ?_, ?_⟩
      · conv_lhs => rw [← List.ofFn_getElem (xs := xs₁)]
        exact Quotient.sound (listRef_diag_split u₁ u₂ (fun i ↦ xs₁[i])
          fun i ↦ ⟨hu_ortho i, (hu_eq i).symm⟩)
      · conv_lhs => rw [← List.ofFn_getElem (xs := xs₂)]
        exact Quotient.sound (listRef_diag_split u₃ u₄ (fun i ↦ xs₂[i])
          fun i ↦ ⟨hu34_ortho i, (hu34_eq i).symm⟩)
      · have hs11 : refMk (List.ofFn u₁) = refMk (List.ofFn v₁) := Quotient.sound h11
        have hs21 : refMk (List.ofFn u₃) = refMk (List.ofFn v₃) := Quotient.sound h21
        rw [hs11, hs21]
        conv_lhs => rw [← List.ofFn_getElem (xs := ys₁)]
        exact Quotient.sound (listRef_diag_split v₁ v₃ (fun j ↦ ys₁[j])
          fun j ↦ ⟨hv_ortho j, (hv_eq j).symm⟩)
      · have hs12 : refMk (List.ofFn u₂) = refMk (List.ofFn v₂) := Quotient.sound h12
        have hs22 : refMk (List.ofFn u₄) = refMk (List.ofFn v₄) := Quotient.sound h22
        rw [hs12, hs22]
        conv_lhs => rw [← List.ofFn_getElem (xs := ys₂)]
        exact Quotient.sound (listRef_diag_split v₂ v₄ (fun j ↦ ys₂[j])
          fun j ↦ ⟨hv24_ortho j, (hv24_eq j).symm⟩)

private lemma listRef_cancel_singleton {E : Type u} [EffectAlgebra E] [HasRieszDecomposition E]
    (xs ys : List E) (z : E) (h : ListRef (xs ++ [z]) (ys ++ [z])) : ListRef xs ys := by
  rw [list_append_singleton_eq_ofFn xs z, list_append_singleton_eq_ofFn ys z,
    listRef_ofFn_iff] at h
  obtain ⟨M, hr, hc⟩ := h
  let a : Fin xs.length → Fin ys.length → E :=
    fun i j ↦ M (Fin.castAdd 1 i) (Fin.castAdd 1 j)
  let c : Fin xs.length → E := fun i ↦ M (Fin.castAdd 1 i) (Fin.natAdd ys.length 0)
  let d : Fin ys.length → E := fun j ↦ M (Fin.natAdd xs.length 0) (Fin.castAdd 1 j)
  let w : E := M (Fin.natAdd xs.length 0) (Fin.natAdd ys.length 0)
  have hrow_i : ∀ i : Fin xs.length, ∃ α,
      ListOrthoSum (List.ofFn fun j ↦ a i j) α ∧ Ortho α (c i) ∧ xs[i] = oadd α (c i) := by
    intro i; have hri := hr (Fin.castAdd 1 i)
    rw [Fin.addCases_left, list_ofFn_split] at hri
    simp only [List.ofFn_succ, List.ofFn_zero] at hri
    rcases listOrthoSum_append_iff.mp hri with ⟨α, c', hα, hc', ho, heq⟩
    rw [listOrthoSum_singleton_iff] at hc'; subst hc'; exact ⟨α, hα, ho, heq⟩
  have hcol_j : ∀ j : Fin ys.length, ∃ β,
      ListOrthoSum (List.ofFn fun i ↦ a i j) β ∧ Ortho β (d j) ∧ ys[j] = oadd β (d j) := by
    intro j; have hcj := hc (Fin.castAdd 1 j)
    rw [Fin.addCases_left, list_ofFn_split] at hcj
    simp only [List.ofFn_succ, List.ofFn_zero] at hcj
    rcases listOrthoSum_append_iff.mp hcj with ⟨β, d', hβ, hd', ho, heq⟩
    rw [listOrthoSum_singleton_iff] at hd'; subst hd'; exact ⟨β, hβ, ho, heq⟩
  have hrow_last : ∃ s_d, ListOrthoSum (List.ofFn d) s_d ∧ Ortho s_d w ∧ z = oadd s_d w := by
    have hrl := hr (Fin.natAdd xs.length 0)
    rw [Fin.addCases_right, list_ofFn_split] at hrl
    simp only [List.ofFn_succ, List.ofFn_zero] at hrl
    rcases listOrthoSum_append_iff.mp hrl with ⟨s_d, w', hs_d, hw', ho, heq⟩
    rw [listOrthoSum_singleton_iff] at hw'; subst hw'; exact ⟨s_d, hs_d, ho, heq⟩
  have hcol_last : ∃ s_c, ListOrthoSum (List.ofFn c) s_c ∧ Ortho s_c w ∧ z = oadd s_c w := by
    have hcl := hc (Fin.natAdd ys.length 0)
    rw [Fin.addCases_right, list_ofFn_split] at hcl
    simp only [List.ofFn_succ, List.ofFn_zero] at hcl
    rcases listOrthoSum_append_iff.mp hcl with ⟨s_c, w', hs_c, hw', ho, heq⟩
    rw [listOrthoSum_singleton_iff] at hw'; subst hw'; exact ⟨s_c, hs_c, ho, heq⟩
  choose α hα_sum hα_ortho hα_eq using hrow_i
  choose β hβ_sum hβ_ortho hβ_eq using hcol_j
  obtain ⟨s_d, hsd_sum, hsd_w, hzd⟩ := hrow_last
  obtain ⟨s_c, hsc_sum, hsc_w, hzc⟩ := hcol_last
  have hsc_eq_sd : s_c = s_d := oadd_right_cancel hsc_w hsd_w (hzc.symm.trans hzd)
  rw [hsc_eq_sd] at hsc_sum
  obtain ⟨e, he_row, he_col⟩ := exists_listOrthoSum_refinement hsc_sum hsd_sum
  refine ⟨fun i j ↦ oadd (a i j) (e i j), fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨_, hsum⟩ := listOrthoSum_ofFn_oadd (hα_sum i) (he_row i) (hα_ortho i)
    rwa [← hα_eq i] at hsum
  · obtain ⟨_, hsum⟩ := listOrthoSum_ofFn_oadd (hβ_sum j) (he_col j) (hβ_ortho j)
    rwa [← hβ_eq j] at hsum

private instance instIsCancelAddRefMonoid (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : IsCancelAdd (RefMonoid E) := by
  have hright : ∀ a b c : RefMonoid E, a + c = b + c → a = b := by
    intro a b c h
    induction c, a, b using Quotient.inductionOn₃ with
    | h zs xs ys =>
      induction zs generalizing xs ys with
      | nil =>
        change refMk (xs ++ []) = refMk (ys ++ []) at h
        simpa using h
      | cons z zs ih =>
        have h' : refMk ((xs ++ [z]) ++ zs) = refMk ((ys ++ [z]) ++ zs) := by
          simp only [List.append_assoc, List.singleton_append]
          exact h
        have h1 : refMk (xs ++ [z]) = refMk (ys ++ [z]) := ih (xs ++ [z]) (ys ++ [z]) h'
        exact Quotient.sound (listRef_cancel_singleton xs ys z (Quotient.exact h1))
  exact
    { add_left_cancel := fun a b c h ↦ hright b c a (by rwa [add_comm b a, add_comm c a])
      add_right_cancel := fun a b c h ↦ hright b c a h }

private lemma refMonoid_zero_of_add_eq_zero {E : Type u} [EffectAlgebra E]
    [HasRieszDecomposition E] (x y : RefMonoid E) (h : x + y = 0) : x = 0 := by
  induction x, y using Quotient.inductionOn₂ with
  | h xs ys =>
    have href : ListRef (xs ++ ys) [] := Quotient.exact h
    obtain ⟨c, hr, _⟩ := href
    apply Quotient.sound
    refine ⟨fun _ j ↦ Fin.elim0 j, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    have hri := hr (i.castAdd ys.length |>.cast List.length_append.symm)
    have hnil : (List.ofFn fun j : Fin ([] : List E).length ↦
        c (i.castAdd ys.length |>.cast List.length_append.symm) j) = [] := by
      simp [List.ofFn_zero]
    rw [hnil, listOrthoSum_nil_iff] at hri
    have hidx : (xs ++ ys)[((i.castAdd ys.length).cast List.length_append.symm).val] = xs[i] := by
      simp [List.getElem_append_left i.isLt]
    change (xs ++ ys)[((i.castAdd ys.length).cast List.length_append.symm).val] = 0 at hri
    rw [hidx] at hri
    change ListOrthoSum (List.ofFn fun _ : Fin ([] : List E).length ↦ _) xs[i]
    rw [hri]
    simp [List.ofFn_zero]

private lemma refMk_singleton_oadd {E : Type u} [EffectAlgebra E] [HasRieszDecomposition E]
    {a b : E} (h : Ortho a b) : refMk [a] + refMk [b] = refMk [oadd a b] := by
  apply Quotient.sound
  refine ⟨fun i _ ↦ [a, b][i.val], fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases j
    change ListOrthoSum [a, b] (oadd a b)
    exact listOrthoSum_two_iff.mpr ⟨h, rfl⟩

private abbrev RefGroupRaw (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] : Type u :=
  Algebra.GrothendieckAddGroup (RefMonoid E)

private def refCone (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] :
    AddSubmonoid (RefGroupRaw E) :=
  AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := RefMonoid E))

private lemma mem_refCone_iff {E : Type u} [EffectAlgebra E] [HasRieszDecomposition E]
    {g : RefGroupRaw E} :
    g ∈ refCone E ↔ ∃ m : RefMonoid E, Algebra.GrothendieckAddGroup.of m = g :=
  AddMonoidHom.mem_mrange

private lemma isPointed_refCone (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] :
    (refCone E).IsPointed := by
  rintro x hx hnx
  rw [mem_refCone_iff] at hx hnx
  rcases hx with ⟨m₁, rfl⟩
  rcases hnx with ⟨m₂, hm₂⟩
  have h0 : Algebra.GrothendieckAddGroup.of (m₁ + m₂) = (0 : RefGroupRaw E) := by
    rw [map_add, hm₂, add_neg_cancel]
  have hm : m₁ + m₂ = 0 :=
    Algebra.GrothendieckAddGroup.of_injective (h0.trans (map_zero _).symm)
  rw [refMonoid_zero_of_add_eq_zero m₁ m₂ hm, map_zero]

private instance instFactIsPointedRefCone (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : Fact (refCone E).IsPointed :=
  ⟨isPointed_refCone E⟩

private lemma refGroupRaw_eq_sub_of (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E]
    (g : RefGroupRaw E) :
    ∃ m₁ m₂ : RefMonoid E,
      g = Algebra.GrothendieckAddGroup.of m₁ - Algebra.GrothendieckAddGroup.of m₂ := by
  induction g using AddLocalization.ind with
  | H p =>
    refine ⟨p.1, p.2.val, ?_⟩
    change AddLocalization.mk p.1 p.2 = AddLocalization.mk p.1 0 - AddLocalization.mk p.2.val 0
    rw [Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

private lemma isOrderUnit_refGroup_unit (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] :
    Order.IsOrderUnit (Order.WithCone.toCone (refCone E)
      (Algebra.GrothendieckAddGroup.of (refMk [1]))) := by
  rw [Order.WithCone.isOrderUnit_toCone_iff]
  refine ⟨mem_refCone_iff.mpr ⟨refMk [1], rfl⟩, fun g ↦ ?_⟩
  have hm_bound : ∀ m : RefMonoid E, ∃ n : ℕ,
      n • Algebra.GrothendieckAddGroup.of (refMk [1]) -
        Algebra.GrothendieckAddGroup.of m ∈ refCone E := by
    intro m
    simp only [mem_refCone_iff]
    induction m using Quotient.inductionOn with
    | h xs =>
      induction xs with
      | nil =>
        refine ⟨0, ⟨0, ?_⟩⟩
        change Algebra.GrothendieckAddGroup.of (0 : RefMonoid E) =
          0 • Algebra.GrothendieckAddGroup.of (refMk [1]) -
            Algebra.GrothendieckAddGroup.of (0 : RefMonoid E)
        simp
      | cons a xs ih =>
        obtain ⟨n', k', hk'⟩ := ih
        have hcons : (⟦a :: xs⟧ : RefMonoid E) = refMk [a] + ⟦xs⟧ := rfl
        have hcompl : refMk [a] + refMk [compl a] = refMk [1] := by
          rw [refMk_singleton_oadd (ortho_compl_self a), oadd_compl_self]
        refine ⟨n' + 1, ⟨refMk [compl a] + k', ?_⟩⟩
        rw [hcons, map_add, map_add, hk', ← hcompl, map_add, succ_nsmul]
        abel
  obtain ⟨m₁, m₂, rfl⟩ := refGroupRaw_eq_sub_of E g
  obtain ⟨n₁, hk₁⟩ := hm_bound m₁
  obtain ⟨n₂, hk₂⟩ := hm_bound m₂
  rw [mem_refCone_iff] at hk₁ hk₂
  rcases hk₁ with ⟨k₁, hk₁⟩
  rcases hk₂ with ⟨k₂, hk₂⟩
  simp only [mem_refCone_iff]
  refine ⟨n₁ + n₂, ⟨k₁ + n₂ • refMk [1] + m₂, ?_⟩, ⟨k₂ + n₁ • refMk [1] + m₁, ?_⟩⟩
  · rw [map_add, map_add, map_nsmul, hk₁, add_nsmul]; abel
  · rw [map_add, map_add, map_nsmul, hk₂, add_nsmul]; abel

private noncomputable abbrev refGroup (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : UnitalPOGroup.{u} :=
  UnitalPOGroup.of (Order.WithCone (refCone E))
    (Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [1])))
    (isOrderUnit_refGroup_unit E)

private lemma hasRieszInterpolation_refGroup (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : HasRieszInterpolation (refGroup E) := by
  change HasRieszInterpolation (Order.WithCone (refCone E))
  rw [Order.WithCone.hasRieszInterpolation_iff_cone]
  simp only [mem_refCone_iff]
  rintro x₁ x₂ y₁ y₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  have hsum : Algebra.GrothendieckAddGroup.of (a₁ + b₂) =
      Algebra.GrothendieckAddGroup.of (b₁ + a₂) := by
    rw [map_add, map_add, ha₁, hb₂, hb₁, ha₂]; abel
  have hm : a₁ + b₂ = b₁ + a₂ := Algebra.GrothendieckAddGroup.of_injective hsum
  obtain ⟨c₁₁, c₁₂, c₂₁, c₂₂, ha1_eq, hb2_eq, hb1_eq, ha2_eq⟩ :=
    refMonoid_refinement a₁ b₂ b₁ a₂ hm
  have h1 : Algebra.GrothendieckAddGroup.of c₁₁ + Algebra.GrothendieckAddGroup.of c₁₂ =
      y₁ - x₁ := by rw [← map_add, ← ha1_eq, ha₁]
  refine ⟨x₁ + Algebra.GrothendieckAddGroup.of c₁₂, ⟨c₁₂, by abel⟩, ⟨c₂₁, ?_⟩,
    ⟨c₁₁, ?_⟩, ⟨c₂₂, ?_⟩⟩
  · have hb : Algebra.GrothendieckAddGroup.of c₂₁ + Algebra.GrothendieckAddGroup.of c₁₁ =
        y₁ - x₂ := by rw [← map_add, add_comm, ← hb1_eq, hb₁]
    calc Algebra.GrothendieckAddGroup.of c₂₁
        = (Algebra.GrothendieckAddGroup.of c₂₁ + Algebra.GrothendieckAddGroup.of c₁₁) -
            (Algebra.GrothendieckAddGroup.of c₁₁ + Algebra.GrothendieckAddGroup.of c₁₂) +
            Algebra.GrothendieckAddGroup.of c₁₂ := by abel
      _ = x₁ + Algebra.GrothendieckAddGroup.of c₁₂ - x₂ := by rw [hb, h1]; abel
  · calc Algebra.GrothendieckAddGroup.of c₁₁
        = (Algebra.GrothendieckAddGroup.of c₁₁ + Algebra.GrothendieckAddGroup.of c₁₂) -
            Algebra.GrothendieckAddGroup.of c₁₂ := by abel
      _ = y₁ - (x₁ + Algebra.GrothendieckAddGroup.of c₁₂) := by rw [h1]; abel
  · have h2 : Algebra.GrothendieckAddGroup.of c₁₂ + Algebra.GrothendieckAddGroup.of c₂₂ =
        y₂ - x₁ := by rw [← map_add, ← ha2_eq, ha₂]
    calc Algebra.GrothendieckAddGroup.of c₂₂
        = (Algebra.GrothendieckAddGroup.of c₁₂ + Algebra.GrothendieckAddGroup.of c₂₂) -
            Algebra.GrothendieckAddGroup.of c₁₂ := by abel
      _ = y₂ - (x₁ + Algebra.GrothendieckAddGroup.of c₁₂) := by rw [h2]; abel

private lemma ofGr_listOrthoSum {E : Type u} [EffectAlgebra E] :
    ∀ {xs : List E} {s : E}, ListOrthoSum xs s →
      universalGroup.ofGr E s = (xs.map (universalGroup.ofGr E)).sum
  | [], _, ListOrthoSum.nil => by simp [universalGroup.ofGr_zero]
  | x :: xs, _, ListOrthoSum.cons ho hxs => by
    rw [universalGroup.ofGr_oadd ho, List.map_cons, List.sum_cons, ofGr_listOrthoSum hxs]

private lemma grothendieck_lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m :=
  DFunLike.congr_fun ((Algebra.GrothendieckAddGroup.lift).symm_apply_apply f) m

private noncomputable def refMonoidToUniversalHom (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : RefMonoid E →+ universalGroup E where
  toFun m := Quotient.liftOn m (fun xs ↦ (xs.map (universalGroup.ofGr E)).sum) fun xs ys h ↦ by
    obtain ⟨c, hr, hc⟩ := h
    have hrow : ∀ i : Fin xs.length,
        universalGroup.ofGr E xs[i] = ∑ j : Fin ys.length, universalGroup.ofGr E (c i j) := by
      intro i; rw [ofGr_listOrthoSum (hr i), List.map_ofFn, List.sum_ofFn]; rfl
    have hcol : ∀ j : Fin ys.length,
        universalGroup.ofGr E ys[j] = ∑ i : Fin xs.length, universalGroup.ofGr E (c i j) := by
      intro j; rw [ofGr_listOrthoSum (hc j), List.map_ofFn, List.sum_ofFn]; rfl
    have hsum : ∀ zs : List E, (zs.map (universalGroup.ofGr E)).sum =
        ∑ i : Fin zs.length, universalGroup.ofGr E zs[i] := by
      intro zs; conv_lhs => rw [← List.ofFn_getElem (xs := zs)]
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum xs, hsum ys]; simp_rw [hrow, hcol]; exact Finset.sum_comm
  map_zero' := by change ([].map (universalGroup.ofGr E)).sum = 0; simp
  map_add' x y := Quotient.inductionOn₂ x y fun xs ys ↦ by
    change ((xs ++ ys).map (universalGroup.ofGr E)).sum =
      (xs.map (universalGroup.ofGr E)).sum + (ys.map (universalGroup.ofGr E)).sum
    rw [List.map_append, List.sum_append]

private noncomputable def universalToRefEffectHom (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] :
    EffectAlgebraHom E (POInterval (refGroup E).toPointedPOGroup) :=
  let f : E → POInterval (refGroup E).toPointedPOGroup := fun a ↦
    ⟨Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [a])),
      (Order.WithCone.nonneg_iff_mem (C := refCone E)).mpr (mem_refCone_iff.mpr ⟨refMk [a], rfl⟩),
      by
        rw [Order.WithCone.le_iff_sub_mem, mem_refCone_iff]
        refine ⟨refMk [compl a], ?_⟩
        change Algebra.GrothendieckAddGroup.of (refMk [compl a]) =
          Algebra.GrothendieckAddGroup.of (refMk [1]) -
            Algebra.GrothendieckAddGroup.of (refMk [a])
        have h1 : refMk [a] + refMk [compl a] = refMk [1] := by
          rw [refMk_singleton_oadd (ortho_compl_self a), oadd_compl_self]
        rw [← h1, map_add]; abel⟩
  have hortho : ∀ ⦃a b : E⦄, Ortho a b → Ortho (f a) (f b) := by
    intro a b ho
    rw [POInterval.ortho_iff]
    change Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [a])) +
      Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [b])) ≤
      Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [1]))
    rw [← map_add, Order.WithCone.le_iff_sub_mem, mem_refCone_iff]
    refine ⟨refMk [compl (oadd a b)], ?_⟩
    have h1 : (refMk [a] + refMk [b]) + refMk [compl (oadd a b)] = refMk [1] := by
      rw [refMk_singleton_oadd ho, refMk_singleton_oadd (ortho_compl_self _), oadd_compl_self]
    change Algebra.GrothendieckAddGroup.of (refMk [compl (oadd a b)]) =
      Algebra.GrothendieckAddGroup.of (refMk [1]) -
        Algebra.GrothendieckAddGroup.of (refMk [a] + refMk [b])
    rw [← h1, map_add]; abel
  have hoadd : ∀ ⦃a b : E⦄, Ortho a b → f (oadd a b) = oadd (f a) (f b) := by
    intro a b ho
    apply POInterval.ext
    rw [POInterval.coe_oadd (hortho ho)]
    change Order.WithCone.toCone (refCone E)
        (Algebra.GrothendieckAddGroup.of (refMk [oadd a b])) =
      Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [a])) +
        Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [b]))
    rw [← map_add, ← map_add, refMk_singleton_oadd ho]
  { toGEAHom := GEAHom.ofOrthoOadd f hortho hoadd
    map_one' := by
      apply POInterval.ext
      change ((GEAHom.ofOrthoOadd f hortho hoadd) 1).val = (1 : POInterval _).val
      rw [GEAHom.ofOrthoOadd_apply]
      rfl }

private noncomputable def universalToRefGroupHom (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : UnitalPOGroupHom (universalGroup E) (refGroup E) :=
  universalGroup.lift (universalToRefEffectHom E)

private noncomputable def refGroupToUniversalHom (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : UnitalPOGroupHom (refGroup E) (universalGroup E) where
  toOrderAddMonoidHom :=
    { toFun := fun x ↦
        Algebra.GrothendieckAddGroup.lift (refMonoidToUniversalHom E)
          (Order.WithCone.ofCone (refCone E) x)
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y ↦ by rw [map_add, map_add]
      monotone' := fun x y hxy ↦ by
        rw [Order.WithCone.le_iff_sub_mem, mem_refCone_iff] at hxy
        rcases hxy with ⟨m, hm⟩
        rw [← sub_nonneg, ← map_sub, ← hm, grothendieck_lift_of]
        induction m using Quotient.inductionOn with
        | h xs =>
          exact List.sum_nonneg fun z hz ↦ by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
            exact universalGroup.ofGr_nonneg E a }
  map_unit' := by
    change Algebra.GrothendieckAddGroup.lift (refMonoidToUniversalHom E)
      (Order.WithCone.ofCone (refCone E)
        (Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [1])))) =
      (universalGroup E).unit
    rw [Order.WithCone.ofCone_toCone, grothendieck_lift_of]
    change ([1].map (universalGroup.ofGr E)).sum = (universalGroup E).unit
    simp [universalGroup.ofGr_one_eq_unit]

private lemma universalToRefGroupHom_ofGr (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] (a : E) :
    universalToRefGroupHom E (universalGroup.ofGr E a) =
      Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of (refMk [a])) := by
  rw [universalToRefGroupHom, universalGroup.lift_ofGr]
  exact congrArg POInterval.val (GEAHom.ofOrthoOadd_apply _ _ _ a)

private lemma refGroupToUniversalHom_of (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] (m : RefMonoid E) :
    refGroupToUniversalHom E (Order.WithCone.toCone (refCone E)
      (Algebra.GrothendieckAddGroup.of m)) = refMonoidToUniversalHom E m := by
  change Algebra.GrothendieckAddGroup.lift (refMonoidToUniversalHom E)
    (Order.WithCone.ofCone (refCone E)
      (Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of m))) = _
  rw [Order.WithCone.ofCone_toCone, grothendieck_lift_of]

private lemma refGroup_left_inv (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E]
    (x : universalGroup E) :
    refGroupToUniversalHom E (universalToRefGroupHom E x) = x := by
  exact universalGroup.eq_of_eq_on_ofGr
    ((refGroupToUniversalHom E).comp (universalToRefGroupHom E))
    (UnitalPOGroupHom.id (universalGroup E)) (fun a ↦ by
      rw [UnitalPOGroupHom.comp_apply, universalToRefGroupHom_ofGr, refGroupToUniversalHom_of,
        UnitalPOGroupHom.id_apply]
      change ([a].map (universalGroup.ofGr E)).sum = universalGroup.ofGr E a
      simp) x

private lemma refGroup_right_inv (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E]
    (y : refGroup E) :
    universalToRefGroupHom E (refGroupToUniversalHom E y) = y := by
  have hm : ∀ m : RefMonoid E,
      universalToRefGroupHom E (refGroupToUniversalHom E
        (Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of m))) =
        Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of m) := by
    intro m
    induction m using Quotient.inductionOn with
    | h xs =>
      induction xs with
      | nil =>
        have h0 : (⟦[]⟧ : RefMonoid E) = 0 := rfl
        rw [h0, map_zero, map_zero, map_zero, map_zero]
      | cons a xs ih =>
        have hcons : (⟦a :: xs⟧ : RefMonoid E) = refMk [a] + refMk xs := rfl
        rw [hcons, map_add, map_add, map_add, map_add, ih]
        congr 1
        rw [refGroupToUniversalHom_of]
        have h1 : refMonoidToUniversalHom E (refMk [a]) = universalGroup.ofGr E a := by
          change ([a].map (universalGroup.ofGr E)).sum = universalGroup.ofGr E a; simp
        rw [h1, universalToRefGroupHom_ofGr]
  obtain ⟨m₁, m₂, hg⟩ := refGroupRaw_eq_sub_of E (Order.WithCone.ofCone (refCone E) y)
  have hy : y = Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of m₁) -
      Order.WithCone.toCone (refCone E) (Algebra.GrothendieckAddGroup.of m₂) := by
    apply (Order.WithCone.ofCone (refCone E)).injective
    rw [map_sub, Order.WithCone.ofCone_toCone, Order.WithCone.ofCone_toCone, hg]
  rw [hy, map_sub, map_sub, hm m₁, hm m₂]

/-- If an effect algebra `E` satisfies Riesz decomposition (`Order.HasRieszDecomposition`), then
its universal partially ordered abelian group `Order.universalGroup E` satisfies Riesz
interpolation (`Order.HasRieszInterpolation`). -/
theorem HasRieszInterpolation.of_universalGroup (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : HasRieszInterpolation (universalGroup E) := by
  let e : universalGroup E ≃o refGroup E :=
    { toFun := universalToRefGroupHom E
      invFun := refGroupToUniversalHom E
      left_inv := refGroup_left_inv E
      right_inv := refGroup_right_inv E
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by
          have h' := OrderHomClass.mono (refGroupToUniversalHom E) h
          change refGroupToUniversalHom E (universalToRefGroupHom E x) ≤
            refGroupToUniversalHom E (universalToRefGroupHom E y) at h'
          rwa [refGroup_left_inv E x, refGroup_left_inv E y] at h',
         fun h ↦ OrderHomClass.mono (universalToRefGroupHom E) h⟩ }
  exact (OrderIso.hasRieszInterpolation_iff e).mpr (hasRieszInterpolation_refGroup E)

private lemma ofGr_injective_of_hasRieszDecomposition (E : Type u) [EffectAlgebra E]
    [HasRieszDecomposition E] : Function.Injective (universalGroup.ofGr E) := by
  intro a b h
  have h1 := congrArg (universalToRefGroupHom E) h
  rw [universalToRefGroupHom_ofGr, universalToRefGroupHom_ofGr] at h1
  have h2 : refMk [a] = refMk [b] :=
    Algebra.GrothendieckAddGroup.of_injective ((Order.WithCone.toCone (refCone E)).injective h1)
  obtain ⟨c, hr, hc⟩ := Quotient.exact h2
  have ha := hr ⟨0, by simp⟩
  have hb := hc ⟨0, by simp⟩
  simp only [List.ofFn_succ, List.ofFn_zero, listOrthoSum_singleton_iff] at ha hb
  exact ha.trans hb.symm

private lemma listOrthoSum_of_listRef_singleton_one {E : Type u} [EffectAlgebra E]
    (zs : List E) (h : ListRef zs [1]) : ListOrthoSum zs 1 := by
  obtain ⟨c, hr, hc⟩ := h
  have h1 := hc ⟨0, by simp⟩
  have hlist : (List.ofFn fun i : Fin zs.length ↦ c i ⟨0, by simp⟩) = zs := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      rw [List.getElem_ofFn]
      have hrk := hr ⟨k, hk2⟩
      simp only [List.length_singleton, List.ofFn_succ, List.ofFn_zero,
        listOrthoSum_singleton_iff] at hrk
      exact hrk.symm
  rw [hlist] at h1
  exact h1

/-- For any effect algebra `E` with Riesz decomposition, the unit
`universalGroupAdjunction.unit.app E : E ⟶ Γ(Gr(E))` is an isomorphism in `EffectCat`. -/
theorem universalGroupAdjunction_isIso_unit (E : EffectCat.{u}) [HasRieszDecomposition E] :
    IsIso (universalGroupAdjunction.unit.app E) := by
  rw [universalGroupAdjunction_unit_app]
  let η := universalGroup.unitHom E
  have hinj : Function.Injective η := by
    intro a b h
    have hval : (η a).val = (η b).val := congrArg POInterval.val h
    rw [universalGroup.unitHom_coe, universalGroup.unitHom_coe] at hval
    exact ofGr_injective_of_hasRieszDecomposition E hval
  have hsurj : Function.Surjective η := by
    intro y
    have hy0 : 0 ≤ universalToRefGroupHom E y.val :=
      map_nonneg (universalToRefGroupHom E) y.nonneg
    have hy1 : universalToRefGroupHom E y.val ≤ (refGroup E).unit := by
      simpa [UnitalPOGroupHom.map_unit] using
        OrderHomClass.mono (universalToRefGroupHom E) y.le_point
    rw [Order.WithCone.nonneg_iff_mem (C := refCone E), mem_refCone_iff] at hy0
    rw [Order.WithCone.le_iff_sub_mem, mem_refCone_iff] at hy1
    rcases hy0 with ⟨m, hm⟩
    rcases hy1 with ⟨k, hk⟩
    have hmk : Algebra.GrothendieckAddGroup.of (m + k) =
        Algebra.GrothendieckAddGroup.of (refMk [1]) := by
      rw [map_add, hm, hk]; abel
    have hmk_eq : m + k = refMk [1] := Algebra.GrothendieckAddGroup.of_injective hmk
    induction m, k using Quotient.inductionOn₂ with
    | h xs ys =>
      have href : ListRef (xs ++ ys) [1] := Quotient.exact hmk_eq
      obtain ⟨s₁, _, hs₁, _, _, _⟩ :=
        listOrthoSum_append_iff.mp (listOrthoSum_of_listRef_singleton_one (xs ++ ys) href)
      refine ⟨s₁, POInterval.ext ?_⟩
      rw [universalGroup.unitHom_coe]
      have hs1_gr : universalGroup.ofGr E s₁ =
          refGroupToUniversalHom E (universalToRefGroupHom E y.val) := by
        rw [ofGr_listOrthoSum hs₁]
        have hmy : Order.WithCone.toCone (refCone E)
            (Algebra.GrothendieckAddGroup.of (refMk xs)) = universalToRefGroupHom E y.val := by
          apply (Order.WithCone.ofCone (refCone E)).injective
          rw [Order.WithCone.ofCone_toCone, hm]
        rw [← hmy, refGroupToUniversalHom_of]
        rfl
      exact hs1_gr.trans (refGroup_left_inv E y.val)
  have hreflect : ∀ a b s : E, oadd? (η a) (η b) = some (η s) → oadd? a b = some s := by
    intro a b s h
    rw [POInterval.oadd?_eq_some_iff] at h
    rcases h with ⟨hle, hsum⟩
    simp only [η, universalGroup.unitHom_coe] at hle hsum
    have hle' : universalToRefGroupHom E (universalGroup.ofGr E a + universalGroup.ofGr E b) ≤
        (refGroup E).unit := by
      simpa [UnitalPOGroupHom.map_unit] using
        OrderHomClass.mono (universalToRefGroupHom E) hle
    rw [map_add, universalToRefGroupHom_ofGr, universalToRefGroupHom_ofGr,
      Order.WithCone.le_iff_sub_mem, mem_refCone_iff] at hle'
    rcases hle' with ⟨k, hk⟩
    have hmk : Algebra.GrothendieckAddGroup.of ((refMk [a] + refMk [b]) + k) =
        Algebra.GrothendieckAddGroup.of (refMk [1]) := by
      rw [map_add, map_add, hk, map_add]
      simp only [Order.WithCone.ofCone_toCone]
      abel
    have hmk_eq : refMk [a] + refMk [b] + k = refMk [1] :=
      Algebra.GrothendieckAddGroup.of_injective hmk
    have hab_mk : refMk [a] + refMk [b] = refMk [a, b] := rfl
    rw [hab_mk] at hmk_eq
    induction k using Quotient.inductionOn with
    | h ys =>
      have href : ListRef ([a, b] ++ ys) [1] := Quotient.exact hmk_eq
      obtain ⟨s', _, hs', _, _, _⟩ :=
        listOrthoSum_append_iff.mp (listOrthoSum_of_listRef_singleton_one ([a, b] ++ ys) href)
      rcases listOrthoSum_two_iff.mp hs' with ⟨ho, rfl⟩
      have hs_eq : oadd a b = s := ofGr_injective_of_hasRieszDecomposition E
        ((universalGroup.ofGr_oadd ho).trans hsum.symm)
      rw [← hs_eq]
      exact oadd?_eq_some ho
  let eqv := Equiv.ofBijective η ⟨hinj, hsurj⟩
  have hoadd_symm : ∀ {x y : POInterval (universalGroup E).toPointedPOGroup},
      Ortho x y → oadd? (eqv.symm x) (eqv.symm y) = some (eqv.symm (oadd x y)) := by
    intro x y ho
    apply hreflect
    change oadd? (eqv (eqv.symm x)) (eqv (eqv.symm y)) = some (eqv (eqv.symm (oadd x y)))
    rw [eqv.apply_symm_apply, eqv.apply_symm_apply, eqv.apply_symm_apply]
    exact oadd?_eq_some ho
  have hg_ortho : ∀ ⦃x y : POInterval (universalGroup E).toPointedPOGroup⦄,
      Ortho x y → Ortho (eqv.symm x) (eqv.symm y) :=
    fun _ _ ho ↦ (oadd?_eq_some_iff.mp (hoadd_symm ho)).1
  have hg_oadd : ∀ ⦃x y : POInterval (universalGroup E).toPointedPOGroup⦄,
      Ortho x y → eqv.symm (oadd x y) = oadd (eqv.symm x) (eqv.symm y) :=
    fun _ _ ho ↦ ((oadd?_eq_some_iff.mp (hoadd_symm ho)).2).symm
  let g : EffectAlgebraHom (POInterval (universalGroup E).toPointedPOGroup) E :=
    { toGEAHom := GEAHom.ofOrthoOadd eqv.symm hg_ortho hg_oadd
      map_one' := by
        apply hinj
        change η ((GEAHom.ofOrthoOadd eqv.symm hg_ortho hg_oadd) 1) = η 1
        rw [GEAHom.ofOrthoOadd_apply]
        change eqv (eqv.symm 1) = η 1
        rw [eqv.apply_symm_apply, η.map_one] }
  have hg_apply : ∀ y, g y = eqv.symm y := fun y ↦ GEAHom.ofOrthoOadd_apply _ _ _ y
  let iso : EffectCat.of ↑E ≅ EffectCat.of (POInterval (universalGroup ↑E).toPointedPOGroup) :=
    { hom := EffectCat.ofHom η
      inv := EffectCat.ofHom g
      hom_inv_id := by
        rw [← EffectCat.ofHom_comp, ← EffectCat.ofHom_id]
        refine congrArg EffectCat.ofHom (EffectAlgebraHom.ext fun a ↦ ?_)
        rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.id_apply, hg_apply]
        exact eqv.symm_apply_apply a
      inv_hom_id := by
        rw [← EffectCat.ofHom_comp, ← EffectCat.ofHom_id]
        refine congrArg EffectCat.ofHom (EffectAlgebraHom.ext fun y ↦ ?_)
        rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.id_apply, hg_apply]
        exact eqv.apply_symm_apply y }
  exact iso.isIso_hom

end UnitIso

/-! ### Full Subcategories and Ravindran's Equivalence -/

section Equivalence

/-- The full subcategory of effect algebras satisfying Riesz decomposition. -/
abbrev EffectRieszCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun E : EffectCat.{u} ↦ HasRieszDecomposition E)

/-- Construct an object of `Order.EffectRieszCat` from an effect algebra with Riesz
decomposition. -/
abbrev EffectRieszCat.of (E : Type u) [EffectAlgebra E] [HasRieszDecomposition E] :
    EffectRieszCat.{u} := ⟨EffectCat.of E, ‹HasRieszDecomposition E›⟩

open scoped EffectAlgebra.Instances in
/-- Nonemptiness of `Order.EffectRieszCat` witnessed by `ULift.{u} Bool`. -/
instance EffectRieszCat.instNonempty : Nonempty EffectRieszCat.{u} :=
  ⟨EffectRieszCat.of (ULift.{u} Bool)⟩

/-- The full subcategory of unital partially ordered abelian groups satisfying Riesz
interpolation. -/
abbrev POGUnitRieszCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun A : POGUnitCat.{u} ↦ HasRieszInterpolation A)

/-- Construct an object of `Order.POGUnitRieszCat` from a unital partially ordered abelian group
with Riesz interpolation. -/
abbrev POGUnitRieszCat.of (A : UnitalPOGroup.{u}) [HasRieszInterpolation A] : POGUnitRieszCat.{u} :=
  ⟨A, ‹HasRieszInterpolation A›⟩

open scoped EffectAlgebra.Instances in
/-- Nonemptiness of `Order.POGUnitRieszCat` witnessed by `universalGroup (ULift.{u} Bool)`. -/
instance POGUnitRieszCat.instNonempty : Nonempty POGUnitRieszCat.{u} :=
  ⟨@POGUnitRieszCat.of (universalGroup (ULift.{u} Bool))
    (HasRieszInterpolation.of_universalGroup (ULift.{u} Bool))⟩

/-- Restriction of the universal group functor `Gr : EffectCat ⥤ POGUnitCat` to effect algebras
with Riesz decomposition. -/
@[expose] noncomputable def universalGroupRieszFunctor :
    EffectRieszCat.{u} ⥤ POGUnitRieszCat.{u} :=
  ObjectProperty.lift (fun A : POGUnitCat.{u} ↦ HasRieszInterpolation A)
    ((ObjectProperty.ι (fun E : EffectCat.{u} ↦ HasRieszDecomposition E)) ⋙
      universalGroupFunctor.{u})
    fun X ↦ @HasRieszInterpolation.of_universalGroup X.obj _ X.property

@[simp] theorem universalGroupRieszFunctor_obj_obj (X : EffectRieszCat.{u}) :
    (universalGroupRieszFunctor.obj X).obj = universalGroupFunctor.obj X.obj := rfl

@[simp] theorem universalGroupRieszFunctor_map_hom {X Y : EffectRieszCat.{u}} (f : X ⟶ Y) :
    (universalGroupRieszFunctor.map f).hom = universalGroupFunctor.map f.hom := rfl

/-- Restriction of Mundici's interval functor `Γ : POGUnitCat ⥤ EffectCat` to unital partially
ordered abelian groups with Riesz interpolation. -/
@[expose] noncomputable def mundiciRieszFunctor : POGUnitRieszCat.{u} ⥤ EffectRieszCat.{u} :=
  ObjectProperty.lift (fun E : EffectCat.{u} ↦ HasRieszDecomposition E)
    ((ObjectProperty.ι (fun A : POGUnitCat.{u} ↦ HasRieszInterpolation A)) ⋙
      mundiciFunctor.{u})
    fun Y ↦ @POInterval.hasRieszDecomposition_of_hasRieszInterpolation Y.obj Y.property

@[simp] theorem mundiciRieszFunctor_obj_obj (Y : POGUnitRieszCat.{u}) :
    (mundiciRieszFunctor.obj Y).obj = mundiciFunctor.obj Y.obj := rfl

@[simp] theorem mundiciRieszFunctor_map_hom {X Y : POGUnitRieszCat.{u}} (f : X ⟶ Y) :
    (mundiciRieszFunctor.map f).hom = mundiciFunctor.map f.hom := rfl

/-- For any effect algebra `E` with Riesz decomposition, the adjunction unit
`E ⟶ Γ(Gr(E))` is an isomorphism in `EffectCat`. -/
noncomputable def universalGroupUnitIsoOfRiesz (E : EffectCat.{u}) [HasRieszDecomposition E] :
    E ≅ mundiciFunctor.obj (universalGroupFunctor.obj E) :=
  @asIso _ _ _ _ (universalGroupAdjunction.unit.app E) (universalGroupAdjunction_isIso_unit E)

/-- For any unital partially ordered abelian group `A` with Riesz interpolation, the adjunction
counit `Gr(Γ(A)) ⟶ A` is an isomorphism in `POGUnitCat`. -/
noncomputable def universalGroupCounitIsoOfInterpolation
    (A : POGUnitCat.{u}) [HasRieszInterpolation A] :
    universalGroupFunctor.obj (mundiciFunctor.obj A) ≅ A :=
  @asIso _ _ _ _ (universalGroupAdjunction.counit.app A)
    (universalGroupAdjunction_isIso_counit A)

/-- **Ravindran's Riesz Equivalence**: the universal group functor `Gr` and Mundici's interval
functor `Γ` restrict to an adjoint equivalence of categories
`EffectRieszCat.{u} ≌ POGUnitRieszCat.{u}` between effect algebras with Riesz decomposition and
unital partially ordered abelian groups with Riesz interpolation. -/
noncomputable def rieszEquivalence : EffectRieszCat.{u} ≌ POGUnitRieszCat.{u} where
  functor := universalGroupRieszFunctor.{u}
  inverse := mundiciRieszFunctor.{u}
  unitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _ (@universalGroupUnitIsoOfRiesz X.obj X.property))
    (fun {_ _} f ↦ ObjectProperty.hom_ext _ (universalGroupAdjunction.unit.naturality f.hom))
  counitIso := NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk _ (@universalGroupCounitIsoOfInterpolation Y.obj Y.property))
    (fun {_ _} g ↦ ObjectProperty.hom_ext _ (universalGroupAdjunction.counit.naturality g.hom))
  functor_unitIso_comp X :=
    ObjectProperty.hom_ext _ (universalGroupAdjunction.left_triangle_components X.obj)

@[simp] theorem rieszEquivalence_functor :
    rieszEquivalence.{u}.functor = universalGroupRieszFunctor.{u} := by rw [rieszEquivalence]

@[simp] theorem rieszEquivalence_inverse :
    rieszEquivalence.{u}.inverse = mundiciRieszFunctor.{u} := by rw [rieszEquivalence]

end Equivalence

end Order
