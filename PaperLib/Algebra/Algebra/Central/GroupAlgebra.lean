module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Base
public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Algebra.Central.Matrix
public import TauCeti.Algebra.MonoidAlgebra.Conjugation

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

/-!
# Centers of Group Algebras and Passman's Infinite-Conjugacy-Class Theorem

Let `R` be a commutative semiring, let `A` be a unital associative `R`-algebra, and let `G` be a
group. This module characterizes the center `Subalgebra.center R (MonoidAlgebra A G)` of the group
algebra `MonoidAlgebra A G`, establishes containment of central supports inside the
finite-conjugacy subgroup `Group.fcCenter G` (`Δ(G)`), constructs finite conjugacy-class sums
`PaperLib.MonoidAlgebra.conjClassSum`, proves Passman's infinite-conjugacy-class (ICC) centrality
criterion for `MonoidAlgebra A G`, and exhibits contrasting nontrivial witnesses on the standard
restricted wreath-product lamplighter group `(ℤ/2ℤ) ≀ ℤ` versus the centerless finite symmetric
group `S₃`.

## Main declarations

- `PaperLib.MonoidAlgebra.commute_single_one_iff`,
  `PaperLib.MonoidAlgebra.commute_single_group_one_iff`, `PaperLib.MonoidAlgebra.mem_center_iff`:
  coefficientwise centrality and `G`-conjugation invariance characterizing
  `Subalgebra.center R (MonoidAlgebra A G)`.
- `PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center`,
  `PaperLib.MonoidAlgebra.mem_fcCenter_of_mem_center`,
  `PaperLib.MonoidAlgebra.centerFcCenterAlgHom`,
  `PaperLib.MonoidAlgebra.conjFixedFcCenterSubalgebra`,
  `PaperLib.MonoidAlgebra.center_eq_map_conjFixedFcCenterSubalgebra`,
  `PaperLib.MonoidAlgebra.center_le_range_centerFcCenterAlgHom`: FC-center support containment and
  identification of `Subalgebra.center R (MonoidAlgebra A G)` with the `G`-conjugation-fixed
  subalgebra of `MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)`.
- `PaperLib.MonoidAlgebra.conjClassSum`, `PaperLib.MonoidAlgebra.conjClassSum_mem_center`: finite
  conjugacy-class sums in `MonoidAlgebra A G` attached to elements of `Group.fcCenter G` and
  central coefficients in `Subalgebra.center R A`.
- `PaperLib.Algebra.IsCentral.of_monoidAlgebra`,
  `PaperLib.MonoidAlgebra.fcCenter_eq_bot_of_isCentral`,
  `PaperLib.Algebra.IsCentral.monoidAlgebra_of_fcCenter_eq_bot`,
  `PaperLib.MonoidAlgebra.isCentral_iff`, `PaperLib.MonoidAlgebra.isCentral_iff_isICC`,
  `PaperLib.Algebra.IsCentral.instMonoidAlgebraOfIsICC`: Passman's ICC centrality theorem for group
  algebras.
- `PaperLib.MonoidAlgebra.lamplighter_nontrivial_and_isCentral`,
  `PaperLib.MonoidAlgebra.lamplighter_rat_nontrivial_and_isCentral`,
  `PaperLib.MonoidAlgebra.lamplighter_matrix_two_rat_nontrivial_and_isCentral`,
  `PaperLib.Equiv.Perm.fcCenter_fin_three_eq_top`, `PaperLib.Equiv.Perm.fcCenter_fin_three_ne_bot`,
  `PaperLib.MonoidAlgebra.permFinThreeTranspositionSum`,
  `PaperLib.MonoidAlgebra.permFinThreeTranspositionSum_mem_center`,
  `PaperLib.MonoidAlgebra.permFinThreeTranspositionSum_notMem_bot`,
  `PaperLib.MonoidAlgebra.not_isCentral_rat_perm_fin_three`: positive lamplighter results and
  negative `S₃` result separating `Group.fcCenter G = ⊥` from `Subgroup.center G = ⊥`.
-/

public section

namespace PaperLib

/-! ### 1. Conjugacy Invariance and FC-Support of Group-Algebra Centers -/

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section CenterCharacterization

variable {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]

/-- An element `f : MonoidAlgebra A G` commutes with every scalar-group-identity monomial
`single 1 a` (`a : A`) if and only if every coefficient `f.coeff g` belongs to
`Subalgebra.center R A`. -/
theorem commute_single_one_iff (f : MonoidAlgebra A G) :
    (∀ a : A, Commute (single (1 : G) a) f) ↔
      ∀ g : G, f.coeff g ∈ Subalgebra.center R A := by
  refine ⟨fun h g ↦ Subalgebra.mem_center_iff.2 fun a ↦ ?_, fun h a ↦ ?_⟩
  · have hcomm := congrArg (fun x : MonoidAlgebra A G ↦ x.coeff g) (h a).eq
    simpa only [coeff_single_one_mul, coeff_mul_single_one] using hcomm
  · ext g
    rw [coeff_single_one_mul, coeff_mul_single_one]
    exact Subalgebra.mem_center_iff.1 (h g) a

/-- An element `f : MonoidAlgebra A G` commutes with every group-basis monomial `single x 1`
(`x : G`) if and only if its coefficients are invariant under `G`-conjugation:
`f.coeff (x * g * x⁻¹) = f.coeff g` for all `x, g : G`. -/
theorem commute_single_group_one_iff (f : MonoidAlgebra A G) :
    (∀ x : G, Commute (single x (1 : A)) f) ↔
      ∀ x g : G, f.coeff (x * g * x⁻¹) = f.coeff g := by
  refine ⟨fun h x g ↦ ?_, fun h x ↦ ?_⟩
  · have hcomm := congrArg (fun y : MonoidAlgebra A G ↦ y.coeff (x * g)) (h x).eq
    simpa only [coeff_single_mul_apply, coeff_mul_single_apply, inv_mul_cancel_left, one_mul,
      mul_one, mul_assoc] using hcomm.symm
  · ext k
    rw [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one]
    have hk := (h x (x⁻¹ * k)).symm
    rwa [mul_inv_cancel_left] at hk

/-- **Characterization of the center of a group algebra**: `f : MonoidAlgebra A G` belongs to
`Subalgebra.center R (MonoidAlgebra A G)` if and only if every coefficient `f.coeff g` lies in
`Subalgebra.center R A` and `f.coeff (x * g * x⁻¹) = f.coeff g` for all `x, g : G`. -/
theorem mem_center_iff {f : MonoidAlgebra A G} :
    f ∈ Subalgebra.center R (MonoidAlgebra A G) ↔
      (∀ g : G, f.coeff g ∈ Subalgebra.center R A) ∧
        ∀ x g : G, f.coeff (x * g * x⁻¹) = f.coeff g := by
  rw [Subalgebra.mem_center_iff, ← commute_single_one_iff (R := R), ← commute_single_group_one_iff]
  refine ⟨fun h ↦ ⟨fun a ↦ h _, fun x ↦ h _⟩, fun ⟨ha, hx⟩ b ↦ ?_⟩
  induction b using induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single x a =>
    have hdecomp : single x a = single (1 : G) a * single x (1 : A) := by
      rw [single_mul_single, one_mul, mul_one]
    rw [hdecomp]
    exact ((ha a).mul_left (hx x)).eq

/-- Every coefficient of an element in `Subalgebra.center R (MonoidAlgebra A G)` belongs to
`Subalgebra.center R A`. -/
theorem coeff_mem_center_of_mem_center {f : MonoidAlgebra A G}
    (hf : f ∈ Subalgebra.center R (MonoidAlgebra A G)) (g : G) :
    f.coeff g ∈ Subalgebra.center R A :=
  (mem_center_iff.1 hf).1 g

/-- Coefficients of any element in `Subalgebra.center R (MonoidAlgebra A G)` are constant on
conjugacy classes in `G`. -/
theorem coeff_conj_eq_of_mem_center {f : MonoidAlgebra A G}
    (hf : f ∈ Subalgebra.center R (MonoidAlgebra A G)) (x g : G) :
    f.coeff (x * g * x⁻¹) = f.coeff g :=
  (mem_center_iff.1 hf).2 x g

/-- **FC-support of central elements**: for every `f ∈ Subalgebra.center R (MonoidAlgebra A G)`,
the support `(f.coeff.support : Set G)` is contained in the finite-conjugacy subgroup
`Group.fcCenter G`. -/
theorem support_subset_fcCenter_of_mem_center {f : MonoidAlgebra A G}
    (hf : f ∈ Subalgebra.center R (MonoidAlgebra A G)) :
    (f.coeff.support : Set G) ⊆ Group.fcCenter G := by
  intro g hg
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hg
  rw [SetLike.mem_coe, Group.mem_fcCenter_iff]
  refine f.coeff.support.finite_toSet.subset fun y hy ↦ ?_
  rcases isConj_iff.1 hy with ⟨x, rfl⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_conj_eq_of_mem_center hf x g]
  exact hg

/-- Any group element `g : G` at which a central element
`f ∈ Subalgebra.center R (MonoidAlgebra A G)` has a nonzero coefficient belongs to
`Group.fcCenter G`. -/
theorem mem_fcCenter_of_mem_center {f : MonoidAlgebra A G}
    (hf : f ∈ Subalgebra.center R (MonoidAlgebra A G)) {g : G} (hg : f.coeff g ≠ 0) :
    g ∈ Group.fcCenter G :=
  support_subset_fcCenter_of_mem_center hf (Finsupp.mem_support_iff.2 hg)

variable (R A G) in
/-- Canonical `R`-algebra embedding of the FC-center group algebra with central coefficients
`MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)` into `MonoidAlgebra A G`, induced by
the subalgebra inclusion `Subalgebra.center R A →ₐ[R] A` and subgroup inclusion
`Group.fcCenter G →* G`. -/
noncomputable def centerFcCenterAlgHom :
    MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G) →ₐ[R] MonoidAlgebra A G :=
  (mapDomainAlgHom R A (Group.fcCenter G).subtype).comp
    (mapAlgHom (Group.fcCenter G) (Subalgebra.center R A).val)

/-- Defining composition formula for `MonoidAlgebra.centerFcCenterAlgHom`. -/
theorem centerFcCenterAlgHom_def :
    centerFcCenterAlgHom R A G =
      (mapDomainAlgHom R A (Group.fcCenter G).subtype).comp
        (mapAlgHom (Group.fcCenter G) (Subalgebra.center R A).val) :=
  (rfl)

/-- Evaluating `centerFcCenterAlgHom R A G` on a monomial `single h z` returns
`single (h : G) (z : A)`. -/
@[simp, grind =]
theorem centerFcCenterAlgHom_single (h : Group.fcCenter G) (z : Subalgebra.center R A) :
    centerFcCenterAlgHom R A G (single h z) = single (h : G) (z : A) := by
  simp [centerFcCenterAlgHom_def]

/-- For `h : Group.fcCenter G`, the coefficient of `centerFcCenterAlgHom R A G f` at `(h : G)` is
`(f.coeff h : A)`. -/
@[simp, grind =]
theorem coeff_centerFcCenterAlgHom_coe
    (f : MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)) (h : Group.fcCenter G) :
    (centerFcCenterAlgHom R A G f).coeff (h : G) = (f.coeff h : A) := by
  simp only [centerFcCenterAlgHom_def, AlgHom.coe_comp, Function.comp_apply, mapDomainAlgHom_apply,
    coeff_mapDomain, Subgroup.coe_subtype]
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, coeff_mapAlgHom,
    Subalgebra.coe_val]

/-- Outside `Group.fcCenter G`, every coefficient of `centerFcCenterAlgHom R A G f` vanishes. -/
@[simp, grind =]
theorem coeff_centerFcCenterAlgHom_of_notMem
    (f : MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)) {g : G}
    (hg : g ∉ Group.fcCenter G) :
    (centerFcCenterAlgHom R A G f).coeff g = 0 := by
  simp only [centerFcCenterAlgHom_def, AlgHom.coe_comp, Function.comp_apply, mapDomainAlgHom_apply,
    coeff_mapDomain, Subgroup.coe_subtype]
  refine Finsupp.mapDomain_of_notMem_range _ g ?_
  rintro ⟨h, rfl⟩
  exact hg h.property

/-- The canonical `R`-algebra homomorphism `centerFcCenterAlgHom R A G` is injective. -/
theorem centerFcCenterAlgHom_injective :
    Function.Injective (centerFcCenterAlgHom R A G) := by
  intro f₁ f₂ h
  ext ⟨g, hg⟩ : 2
  apply Subtype.ext
  have hc := congrArg (fun x : MonoidAlgebra A G ↦ x.coeff (⟨g, hg⟩ : Group.fcCenter G).val) h
  rw [coeff_centerFcCenterAlgHom_coe, coeff_centerFcCenterAlgHom_coe] at hc
  exact hc

variable (R A G) in
/-- The `R`-subalgebra of `MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)` fixed by the
conjugation action `MonoidAlgebra.conjNormalAlgAut R (Subalgebra.center R A) (Group.fcCenter G)` of
`G` on the normal subgroup `Group.fcCenter G`. -/
noncomputable def conjFixedFcCenterSubalgebra :
    Subalgebra R (MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)) :=
  ⨅ x : G,
    ((conjNormalAlgAut R (Subalgebra.center R A) (Group.fcCenter G) x).toAlgHom).equalizer
      (AlgHom.id R _)

/-- Defining infimum-of-equalizers presentation of `MonoidAlgebra.conjFixedFcCenterSubalgebra`. -/
theorem conjFixedFcCenterSubalgebra_def :
    conjFixedFcCenterSubalgebra R A G =
      ⨅ x : G,
        ((conjNormalAlgAut R (Subalgebra.center R A) (Group.fcCenter G) x).toAlgHom).equalizer
          (AlgHom.id R _) :=
  (rfl)

/-- Membership in `conjFixedFcCenterSubalgebra R A G` holds if and only if `f` is fixed by the
conjugation automorphism `conjNormalAlgAut R (Subalgebra.center R A) (Group.fcCenter G) x` for
every `x : G`. -/
@[grind =]
theorem mem_conjFixedFcCenterSubalgebra_iff
    {f : MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)} :
    f ∈ conjFixedFcCenterSubalgebra R A G ↔
      ∀ x : G, conjNormalAlgAut R (Subalgebra.center R A) (Group.fcCenter G) x f = f := by
  simp [conjFixedFcCenterSubalgebra_def, AlgHom.mem_equalizer]

/-- Coefficientwise characterization of `conjFixedFcCenterSubalgebra R A G`. -/
theorem mem_conjFixedFcCenterSubalgebra_iff_coeff
    {f : MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)} :
    f ∈ conjFixedFcCenterSubalgebra R A G ↔
      ∀ (x : G) (h : Group.fcCenter G), f.coeff (MulAut.conjNormal x h) = f.coeff h := by
  rw [mem_conjFixedFcCenterSubalgebra_iff]
  refine ⟨fun hf x h ↦ ?_, fun hf x ↦ ?_⟩
  · have hc := congrArg (fun y ↦ y.coeff (MulAut.conjNormal x h)) (hf x)
    rw [conjNormalAlgAut_apply, coeff_domCongr, MulEquiv.symm_apply_apply] at hc
    exact hc.symm
  · ext h : 2
    rw [conjNormalAlgAut_apply, coeff_domCongr]
    have key := hf x ((MulAut.conjNormal x).symm h)
    rw [MulEquiv.apply_symm_apply] at key
    exact key.symm

private noncomputable def liftToCenterFcCenter {f : MonoidAlgebra A G}
    (hf : f ∈ Subalgebra.center R (MonoidAlgebra A G)) :
    MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G) :=
  ∑ g ∈ f.coeff.support.attach,
    single ⟨g.val, support_subset_fcCenter_of_mem_center hf g.property⟩
      ⟨f.coeff g.val, coeff_mem_center_of_mem_center hf g.val⟩

private theorem coeff_liftToCenterFcCenter {f : MonoidAlgebra A G}
    (hf : f ∈ Subalgebra.center R (MonoidAlgebra A G)) (h : Group.fcCenter G) :
    (liftToCenterFcCenter hf).coeff h =
      ⟨f.coeff (h : G), coeff_mem_center_of_mem_center hf h⟩ := by
  classical
  rw [liftToCenterFcCenter, coeff_sum, sum_apply]
  by_cases hmem : (h : G) ∈ f.coeff.support
  · rw [Finset.sum_eq_single ⟨h.val, hmem⟩]
    · simp [coeff_single]
    · intro x _ hxh
      have hne : (⟨x.val, support_subset_fcCenter_of_mem_center hf x.property⟩ : Group.fcCenter G)
          ≠ h :=
        fun heq ↦ hxh (Subtype.ext (congrArg (Subtype.val : Group.fcCenter G → G) heq))
      simp [coeff_single, hne]
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  · rw [Finset.sum_eq_zero]
    · have hzero : f.coeff (h : G) = 0 := Finsupp.notMem_support_iff.1 hmem
      ext
      exact hzero.symm
    · intro x _
      have hne : (⟨x.val, support_subset_fcCenter_of_mem_center hf x.property⟩ : Group.fcCenter G)
          ≠ h :=
        fun heq ↦ hmem (congrArg (Subtype.val : Group.fcCenter G → G) heq ▸ x.property)
      simp [coeff_single, hne]

/-- **Structural decomposition of the group-algebra center**:
`Subalgebra.center R (MonoidAlgebra A G)` is the image under `centerFcCenterAlgHom R A G` of the
`G`-conjugation-fixed subalgebra `conjFixedFcCenterSubalgebra R A G` inside
`MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)`. -/
theorem center_eq_map_conjFixedFcCenterSubalgebra :
    Subalgebra.center R (MonoidAlgebra A G) =
      (conjFixedFcCenterSubalgebra R A G).map (centerFcCenterAlgHom R A G) := by
  ext f
  rw [Subalgebra.mem_map]
  refine ⟨fun hf ↦ ⟨liftToCenterFcCenter hf, ?_, ?_⟩, ?_⟩
  · rw [mem_conjFixedFcCenterSubalgebra_iff_coeff]
    intro x h
    rw [coeff_liftToCenterFcCenter, coeff_liftToCenterFcCenter]
    ext
    exact coeff_conj_eq_of_mem_center hf x h
  · ext g
    by_cases hg : g ∈ Group.fcCenter G
    · change (centerFcCenterAlgHom R A G (liftToCenterFcCenter hf)).coeff
        (⟨g, hg⟩ : Group.fcCenter G).val = f.coeff g
      rw [coeff_centerFcCenterAlgHom_coe, coeff_liftToCenterFcCenter]
    · rw [coeff_centerFcCenterAlgHom_of_notMem _ hg]
      by_contra hne
      exact hg (mem_fcCenter_of_mem_center hf (Ne.symm hne))
  · rintro ⟨u, hu, rfl⟩
    rw [mem_conjFixedFcCenterSubalgebra_iff_coeff] at hu
    rw [mem_center_iff]
    refine ⟨fun g ↦ ?_, fun x g ↦ ?_⟩
    · by_cases hg : g ∈ Group.fcCenter G
      · change (centerFcCenterAlgHom R A G u).coeff (⟨g, hg⟩ : Group.fcCenter G).val ∈ _
        rw [coeff_centerFcCenterAlgHom_coe]
        exact (u.coeff ⟨g, hg⟩).property
      · rw [coeff_centerFcCenterAlgHom_of_notMem _ hg]
        exact Subalgebra.zero_mem _
    · by_cases hg : g ∈ Group.fcCenter G
      · have hxg : x * g * x⁻¹ ∈ Group.fcCenter G :=
          (Group.fcCenter_normal G).conj_mem g hg x
        have hconj : (⟨x * g * x⁻¹, hxg⟩ : Group.fcCenter G) = MulAut.conjNormal x ⟨g, hg⟩ := rfl
        change (centerFcCenterAlgHom R A G u).coeff (⟨x * g * x⁻¹, hxg⟩ : Group.fcCenter G).val =
          (centerFcCenterAlgHom R A G u).coeff (⟨g, hg⟩ : Group.fcCenter G).val
        rw [coeff_centerFcCenterAlgHom_coe, coeff_centerFcCenterAlgHom_coe, hconj, hu x ⟨g, hg⟩]
      · have hxg : x * g * x⁻¹ ∉ Group.fcCenter G := by
          intro hmem
          have hmem' := (Group.fcCenter_normal G).conj_mem _ hmem x⁻¹
          have hback : x⁻¹ * (x * g * x⁻¹) * (x⁻¹)⁻¹ = g := by group
          exact hg (hback ▸ hmem')
        rw [coeff_centerFcCenterAlgHom_of_notMem _ hxg, coeff_centerFcCenterAlgHom_of_notMem _ hg]

/-- The center `Subalgebra.center R (MonoidAlgebra A G)` is contained in the range of the canonical
embedding `centerFcCenterAlgHom R A G` from
`MonoidAlgebra (Subalgebra.center R A) (Group.fcCenter G)`. -/
theorem center_le_range_centerFcCenterAlgHom :
    Subalgebra.center R (MonoidAlgebra A G) ≤ (centerFcCenterAlgHom R A G).range := by
  rw [center_eq_map_conjFixedFcCenterSubalgebra]
  rintro _ ⟨f, _, rfl⟩
  exact ⟨f, rfl⟩

end CenterCharacterization

/-! ### 2. Finite Conjugacy-Class Sums and Passman's ICC Centrality Theorem -/

section ConjClassSum

variable {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]

/-- The **conjugacy-class sum** `κ_{C, z} = ∑_{c ∈ conjugatesOf g₀} single c z` in
`MonoidAlgebra A G` associated to an element `g₀ ∈ Group.fcCenter G` (whose conjugacy class in `G`
is finite) and a central coefficient `z : Subalgebra.center R A`. -/
noncomputable def conjClassSum {g₀ : G} (hg₀ : g₀ ∈ Group.fcCenter G)
    (z : Subalgebra.center R A) : MonoidAlgebra A G :=
  ∑ c ∈ (Group.mem_fcCenter_iff.1 hg₀).toFinset, single c (z : A)

/-- Defining finite-sum formula for `MonoidAlgebra.conjClassSum`. -/
theorem conjClassSum_def {g₀ : G} (hg₀ : g₀ ∈ Group.fcCenter G) (z : Subalgebra.center R A) :
    conjClassSum hg₀ z =
      ∑ c ∈ (Group.mem_fcCenter_iff.1 hg₀).toFinset, single c (z : A) :=
  (rfl)

/-- For `g` in the conjugacy class of `g₀`, the `g`-coefficient of `conjClassSum hg₀ z` is
`(z : A)`. -/
@[simp, grind =]
theorem coeff_conjClassSum_of_mem {g₀ g : G} (hg₀ : g₀ ∈ Group.fcCenter G)
    (z : Subalgebra.center R A) (hg : g ∈ conjugatesOf g₀) :
    (conjClassSum hg₀ z).coeff g = (z : A) := by
  classical
  have hmem : g ∈ (Group.mem_fcCenter_iff.1 hg₀).toFinset :=
    (Group.mem_fcCenter_iff.1 hg₀).mem_toFinset.2 hg
  rw [conjClassSum_def, coeff_sum, sum_apply, Finset.sum_eq_single g]
  · simp [coeff_single]
  · intro c _ hcg
    simp [coeff_single, Finsupp.single_eq_of_ne' hcg]
  · intro hg'
    exact absurd hmem hg'

/-- For `g` outside the conjugacy class of `g₀`, the `g`-coefficient of `conjClassSum hg₀ z` is
`0`. -/
@[simp, grind =]
theorem coeff_conjClassSum_of_notMem {g₀ g : G} (hg₀ : g₀ ∈ Group.fcCenter G)
    (z : Subalgebra.center R A) (hg : g ∉ conjugatesOf g₀) :
    (conjClassSum hg₀ z).coeff g = 0 := by
  classical
  have hnot : g ∉ (Group.mem_fcCenter_iff.1 hg₀).toFinset :=
    (Group.mem_fcCenter_iff.1 hg₀).mem_toFinset.not.2 hg
  rw [conjClassSum_def, coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hcg : c ≠ g := fun h ↦ hnot (h ▸ hc)
  simp [coeff_single, Finsupp.single_eq_of_ne' hcg]

/-- The `g₀`-coefficient of `conjClassSum hg₀ z` is `(z : A)`. -/
@[simp, grind =]
theorem coeff_conjClassSum_self {g₀ : G} (hg₀ : g₀ ∈ Group.fcCenter G)
    (z : Subalgebra.center R A) :
    (conjClassSum hg₀ z).coeff g₀ = (z : A) :=
  coeff_conjClassSum_of_mem hg₀ z mem_conjugatesOf_self

/-- The conjugacy-class sum with zero coefficient vanishes. -/
@[simp]
theorem conjClassSum_zero {g₀ : G} (hg₀ : g₀ ∈ Group.fcCenter G) :
    conjClassSum hg₀ (0 : Subalgebra.center R A) = 0 := by
  classical
  simp [conjClassSum_def]

/-- `conjClassSum hg₀` is additive in its central coefficient. -/
@[simp]
theorem conjClassSum_add {g₀ : G} (hg₀ : g₀ ∈ Group.fcCenter G)
    (z₁ z₂ : Subalgebra.center R A) :
    conjClassSum hg₀ (z₁ + z₂) = conjClassSum hg₀ z₁ + conjClassSum hg₀ z₂ := by
  classical
  simp [conjClassSum_def, Finset.sum_add_distrib]

/-- Every finite conjugacy-class sum `conjClassSum hg₀ z` with `g₀ ∈ Group.fcCenter G` and
`z : Subalgebra.center R A` belongs to `Subalgebra.center R (MonoidAlgebra A G)`. -/
theorem conjClassSum_mem_center {g₀ : G} (hg₀ : g₀ ∈ Group.fcCenter G)
    (z : Subalgebra.center R A) :
    conjClassSum hg₀ z ∈ Subalgebra.center R (MonoidAlgebra A G) := by
  rw [mem_center_iff]
  refine ⟨fun g ↦ ?_, fun x g ↦ ?_⟩
  · by_cases hg : g ∈ conjugatesOf g₀
    · rw [coeff_conjClassSum_of_mem hg₀ z hg]
      exact z.property
    · rw [coeff_conjClassSum_of_notMem hg₀ z hg]
      exact Subalgebra.zero_mem _
  · have hiff : x * g * x⁻¹ ∈ conjugatesOf g₀ ↔ g ∈ conjugatesOf g₀ := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases isConj_iff.1 h with ⟨u, hu⟩
        refine isConj_iff.2 ⟨x⁻¹ * u, ?_⟩
        calc (x⁻¹ * u) * g₀ * (x⁻¹ * u)⁻¹
            = x⁻¹ * (u * g₀ * u⁻¹) * x := by group
          _ = x⁻¹ * (x * g * x⁻¹) * x := by rw [hu]
          _ = g := by group
      · rcases isConj_iff.1 h with ⟨u, rfl⟩
        refine isConj_iff.2 ⟨x * u, ?_⟩
        group
    by_cases hg : g ∈ conjugatesOf g₀
    · rw [coeff_conjClassSum_of_mem hg₀ z (hiff.2 hg), coeff_conjClassSum_of_mem hg₀ z hg]
    · rw [coeff_conjClassSum_of_notMem hg₀ z (hiff.not.2 hg),
        coeff_conjClassSum_of_notMem hg₀ z hg]

end ConjClassSum

end MonoidAlgebra

namespace Algebra.IsCentral

/-- Downward descent of centrality from a group algebra `MonoidAlgebra A G` to its coefficient
algebra `A` (valid unconditionally, without nontriviality hypotheses on `A` or `G`). -/
theorem of_monoidAlgebra {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
    [Algebra.IsCentral R (MonoidAlgebra A G)] :
    Algebra.IsCentral R A where
  out z hz := by
    have hmem :
        (MonoidAlgebra.single (1 : G) z : MonoidAlgebra A G) ∈
          Subalgebra.center R (MonoidAlgebra A G) := by
      rw [MonoidAlgebra.mem_center_iff]
      refine ⟨fun g ↦ ?_, fun x g ↦ ?_⟩
      · classical
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs
        · exact hz
        · exact Subalgebra.zero_mem _
      · classical
        have h1 : x * g * x⁻¹ = (1 : G) ↔ g = 1 := by
          rw [mul_inv_eq_one, mul_eq_left]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, h1]
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hmem)
    refine Algebra.mem_bot.2 ⟨r, ?_⟩
    have hc := congrArg (fun f : MonoidAlgebra A G ↦ f.coeff 1) hr
    simpa [MonoidAlgebra.coe_algebraMap] using hc

/-- Sufficient condition in Passman's theorem: if `A` is central over `R` and
`Group.fcCenter G = ⊥`, then `MonoidAlgebra A G` is central over `R` (valid for both trivial and
nontrivial `A`). -/
theorem monoidAlgebra_of_fcCenter_eq_bot {R A G : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Group G] [Algebra.IsCentral R A] (hG : Group.fcCenter G = ⊥) :
    Algebra.IsCentral R (MonoidAlgebra A G) where
  out f hf := by
    have hsupp := MonoidAlgebra.support_subset_fcCenter_of_mem_center hf
    rw [hG] at hsupp
    have hf_eq : f = MonoidAlgebra.single (1 : G) (f.coeff 1) := by
      ext g
      by_cases hg : g = 1
      · subst hg; simp [MonoidAlgebra.coeff_single]
      · have hnot : g ∉ f.coeff.support := fun hm ↦ hg (Subgroup.mem_bot.1 (hsupp hm))
        rw [Finsupp.notMem_support_iff.1 hnot, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hg]
    obtain ⟨r, hr⟩ :=
      Algebra.mem_bot.1 (Algebra.IsCentral.out (MonoidAlgebra.coeff_mem_center_of_mem_center hf 1))
    refine Algebra.mem_bot.2 ⟨r, ?_⟩
    rw [hf_eq, ← hr, MonoidAlgebra.coe_algebraMap, Function.comp_apply]

/-- For every central `R`-algebra `A` (trivial or nontrivial) and every ICC group `G`, the group
algebra `MonoidAlgebra A G` is central over `R`. -/
scoped instance instMonoidAlgebraOfIsICC {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Group G] [Algebra.IsCentral R A] [Group.IsICC G] :
    Algebra.IsCentral R (MonoidAlgebra A G) :=
  monoidAlgebra_of_fcCenter_eq_bot (Group.isICC_iff_fcCenter_eq_bot.1 ‹Group.IsICC G›)

end Algebra.IsCentral

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section PassmanCriterion

variable {R A G : Type*} [CommSemiring R] [Semiring A] [Nontrivial A] [Algebra R A] [Group G]

variable (R A) in
/-- If `A` is nontrivial and `MonoidAlgebra A G` is central over `R`, then
`Group.fcCenter G = ⊥`. -/
theorem fcCenter_eq_bot_of_isCentral [Algebra.IsCentral R (MonoidAlgebra A G)] :
    Group.fcCenter G = ⊥ := by
  rw [eq_bot_iff]
  intro g₀ hg₀
  have hmem := conjClassSum_mem_center (R := R) (A := A) hg₀ (1 : Subalgebra.center R A)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hmem)
  rw [Subgroup.mem_bot]
  by_contra hne
  have hc := congrArg (fun f : MonoidAlgebra A G ↦ f.coeff g₀) hr
  rw [coeff_conjClassSum_self, Subalgebra.coe_one] at hc
  have h0 : (algebraMap R (MonoidAlgebra A G) r).coeff g₀ = 0 := by
    rw [coe_algebraMap, Function.comp_apply, coeff_single, Finsupp.single_eq_of_ne hne]
  rw [h0] at hc
  exact zero_ne_one hc

/-- **Passman's FC-center centrality theorem**: for a nontrivial `R`-algebra `A` and group `G`,
`MonoidAlgebra A G` is central over `R` if and only if `A` is central over `R` and
`Group.fcCenter G = ⊥`. -/
theorem isCentral_iff :
    Algebra.IsCentral R (MonoidAlgebra A G) ↔
      Algebra.IsCentral R A ∧ Group.fcCenter G = ⊥ :=
  ⟨fun _ ↦ ⟨Algebra.IsCentral.of_monoidAlgebra (G := G), fcCenter_eq_bot_of_isCentral R A⟩,
    fun ⟨_, hG⟩ ↦ Algebra.IsCentral.monoidAlgebra_of_fcCenter_eq_bot hG⟩

/-- **Passman's ICC centrality theorem**: for a nontrivial `R`-algebra `A` and nontrivial group `G`,
`MonoidAlgebra A G` is central over `R` if and only if `A` is central over `R` and `G` is an
infinite-conjugacy-class (`Group.IsICC`) group. -/
theorem isCentral_iff_isICC [Nontrivial G] :
    Algebra.IsCentral R (MonoidAlgebra A G) ↔
      Algebra.IsCentral R A ∧ Group.IsICC G := by
  rw [isCentral_iff, Group.isICC_iff_fcCenter_eq_bot]

end PassmanCriterion

end MonoidAlgebra

/-! ### 3. Lamplighter Centrality Versus Centerless Finite-Group (`S₃`) Non-Centrality -/

namespace Equiv.Perm

/-- Because `Equiv.Perm (Fin 3)` (`S₃`) is finite, its FC-center is the entire group `⊤`. -/
theorem fcCenter_fin_three_eq_top :
    Group.fcCenter (Equiv.Perm (Fin 3)) = ⊤ :=
  Group.fcCenter_eq_top_of_finite

/-- The FC-center of `Equiv.Perm (Fin 3)` (`S₃`) is nontrivial (`≠ ⊥`), even though
`Subgroup.center (Equiv.Perm (Fin 3)) = ⊥`. -/
theorem fcCenter_fin_three_ne_bot :
    Group.fcCenter (Equiv.Perm (Fin 3)) ≠ ⊥ := by
  rw [fcCenter_fin_three_eq_top]
  exact top_ne_bot

end Equiv.Perm

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section Witnesses

open scoped PaperLib.Algebra.IsCentral

/-- **Positive infinite-dimensional witness on the lamplighter group**: for every nontrivial
central `R`-algebra `A`, the group algebra of the standard restricted wreath-product lamplighter
group `L = (ℤ/2ℤ) ≀ ℤ` over `A` is both nontrivial and central over `R`. -/
theorem lamplighter_nontrivial_and_isCentral (R A : Type*) [CommSemiring R] [Semiring A]
    [Nontrivial A] [Algebra R A] [Algebra.IsCentral R A] :
    Nontrivial
        (MonoidAlgebra A
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) ∧
      Algebra.IsCentral R
        (MonoidAlgebra A
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) :=
  ⟨inferInstance, inferInstance⟩

/-- Concrete commutative-coefficient specialization: the rational group algebra `ℚ[(ℤ/2ℤ) ≀ ℤ]` of
the lamplighter group is nontrivial and central over `ℚ`. -/
theorem lamplighter_rat_nontrivial_and_isCentral :
    Nontrivial
        (MonoidAlgebra ℚ
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) ∧
      Algebra.IsCentral ℚ
        (MonoidAlgebra ℚ
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) :=
  lamplighter_nontrivial_and_isCentral ℚ ℚ

/-- Concrete noncommutative-coefficient specialization: the matrix-valued group algebra
`M₂(ℚ)[(ℤ/2ℤ) ≀ ℤ]` of the lamplighter group is nontrivial and central over `ℚ`. -/
theorem lamplighter_matrix_two_rat_nontrivial_and_isCentral :
    Nontrivial
        (MonoidAlgebra (Matrix (Fin 2) (Fin 2) ℚ)
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) ∧
      Algebra.IsCentral ℚ
        (MonoidAlgebra (Matrix (Fin 2) (Fin 2) ℚ)
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) :=
  lamplighter_nontrivial_and_isCentral ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The explicit transposition class sum `(0 1) + (0 2) + (1 2)` in the rational group algebra
`MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` (`ℚ[S₃]`). -/
noncomputable def permFinThreeTranspositionSum : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  single (Equiv.swap 0 1) 1 + single (Equiv.swap 0 2) 1 + single (Equiv.swap 1 2) 1

/-- Defining sum-of-transpositions formula for `MonoidAlgebra.permFinThreeTranspositionSum`. -/
theorem permFinThreeTranspositionSum_def :
    permFinThreeTranspositionSum =
      single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) +
        single (Equiv.swap (0 : Fin 3) 2) 1 +
        single (Equiv.swap (1 : Fin 3) 2) 1 :=
  (rfl)

private theorem conjugatesOf_swap_zero_one_fin_three :
    conjugatesOf (Equiv.swap (0 : Fin 3) 1) =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  ext τ
  change IsConj (Equiv.swap (0 : Fin 3) 1) τ ↔
    τ ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3)))
  rw [isConj_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert τ
  decide

/-- `permFinThreeTranspositionSum` coincides with `conjClassSum` at `(0 1) ∈ Δ(S₃)` and
`1 ∈ Z(ℚ)`. -/
theorem permFinThreeTranspositionSum_eq_conjClassSum :
    permFinThreeTranspositionSum =
      conjClassSum
        (show Equiv.swap (0 : Fin 3) 1 ∈ Group.fcCenter (Equiv.Perm (Fin 3)) by simp)
        (1 : Subalgebra.center ℚ ℚ) := by
  have hg₀ : Equiv.swap (0 : Fin 3) 1 ∈ Group.fcCenter (Equiv.Perm (Fin 3)) := by simp
  have h01 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 := by decide
  have h01' : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  have h02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  ext τ
  by_cases hτ : τ ∈ conjugatesOf (Equiv.swap (0 : Fin 3) 1)
  · rw [coeff_conjClassSum_of_mem hg₀ 1 hτ, Subalgebra.coe_one]
    rw [conjugatesOf_swap_zero_one_fin_three] at hτ
    rcases hτ with rfl | rfl | rfl
    · simp [permFinThreeTranspositionSum_def, coeff_single,
        Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01']
    · simp [permFinThreeTranspositionSum_def, coeff_single,
        Finsupp.single_eq_of_ne' h01, Finsupp.single_eq_of_ne h02]
    · simp [permFinThreeTranspositionSum_def, coeff_single,
        Finsupp.single_eq_of_ne' h01', Finsupp.single_eq_of_ne' h02]
  · rw [coeff_conjClassSum_of_notMem hg₀ 1 hτ]
    rw [conjugatesOf_swap_zero_one_fin_three, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hτ
    push Not at hτ
    rcases hτ with ⟨h1, h2, h3⟩
    simp [permFinThreeTranspositionSum_def, coeff_single,
      Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]

/-- The coefficient of `permFinThreeTranspositionSum` at the transposition `(0 1)` is `1`. -/
@[simp, grind =]
theorem coeff_permFinThreeTranspositionSum_swap_zero_one :
    permFinThreeTranspositionSum.coeff (Equiv.swap 0 1) = 1 := by
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ conjugatesOf (Equiv.swap (0 : Fin 3) 1) :=
    mem_conjugatesOf_self
  rw [permFinThreeTranspositionSum_eq_conjClassSum, coeff_conjClassSum_of_mem _ _ hmem,
    Subalgebra.coe_one]

/-- The identity coefficient of `permFinThreeTranspositionSum` is `0`. -/
@[simp, grind =]
theorem coeff_permFinThreeTranspositionSum_one :
    permFinThreeTranspositionSum.coeff 1 = 0 := by
  have hnot : (1 : Equiv.Perm (Fin 3)) ∉ conjugatesOf (Equiv.swap (0 : Fin 3) 1) := by
    rw [conjugatesOf_swap_zero_one_fin_three]
    decide
  rw [permFinThreeTranspositionSum_eq_conjClassSum, coeff_conjClassSum_of_notMem _ _ hnot]

/-- The transposition class sum `(0 1) + (0 2) + (1 2)` belongs to the center of `ℚ[S₃]`. -/
theorem permFinThreeTranspositionSum_mem_center :
    permFinThreeTranspositionSum ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  rw [permFinThreeTranspositionSum_eq_conjClassSum]
  exact conjClassSum_mem_center _ _

/-- The transposition class sum `(0 1) + (0 2) + (1 2)` does not lie in the base scalar subalgebra
`⊥ : Subalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))`. -/
theorem permFinThreeTranspositionSum_notMem_bot :
    permFinThreeTranspositionSum ∉ (⊥ : Subalgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) := by
  intro hbot
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hbot
  have hc := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ↦ f.coeff (Equiv.swap 0 1)) hr
  rw [coeff_permFinThreeTranspositionSum_swap_zero_one] at hc
  have hne : (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
  have h0 : (algebraMap ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) r).coeff (Equiv.swap 0 1) = 0 := by
    rw [coe_algebraMap, Function.comp_apply, coeff_single, Finsupp.single_eq_of_ne hne]
  rw [h0] at hc
  exact zero_ne_one hc

/-- **Negative witness**: the rational group algebra `ℚ[S₃]` is *not* central over `ℚ`. -/
theorem not_isCentral_rat_perm_fin_three :
    ¬ Algebra.IsCentral ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := fun hcent ↦
  permFinThreeTranspositionSum_notMem_bot
    (hcent.out permFinThreeTranspositionSum_mem_center)

/-- Combined sharpness witness on `Equiv.Perm (Fin 3)` (`S₃`): `S₃` is nontrivial and centerless
(`Subgroup.center (Equiv.Perm (Fin 3)) = ⊥`), yet `Group.fcCenter (Equiv.Perm (Fin 3)) = ⊤ ≠ ⊥` and
`MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` is nontrivial and not central over `ℚ`, proving that
`Group.fcCenter G = ⊥` in `MonoidAlgebra.isCentral_iff` cannot be weakened to
`Subgroup.center G = ⊥`. -/
private theorem perm_fin_three_center_bot_not_isCentral_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Nontrivial (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ∧
      Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
      Group.fcCenter (Equiv.Perm (Fin 3)) = ⊤ ∧
      Group.fcCenter (Equiv.Perm (Fin 3)) ≠ ⊥ ∧
      ¬ Algebra.IsCentral ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) :=
  ⟨inferInstance, inferInstance, Equiv.Perm.center_fin_three_eq_bot,
    Equiv.Perm.fcCenter_fin_three_eq_top, Equiv.Perm.fcCenter_fin_three_ne_bot,
    not_isCentral_rat_perm_fin_three⟩

end Witnesses

end MonoidAlgebra

end PaperLib
