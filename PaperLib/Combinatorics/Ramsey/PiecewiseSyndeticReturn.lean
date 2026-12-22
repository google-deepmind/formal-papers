module

public import PaperLib.Algebra.Group.GroupPolynomial
public import PaperLib.Algebra.Group.Pointwise.Set.PiecewiseSyndeticSet
public import PaperLib.Combinatorics.Ramsey.SetPolynomial
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Dynamics.Minimal

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact

/-!
# Piecewise-Syndetic Set-Polynomial and $\mathrm{IP}_r^*$ Group-Polynomial Return

This module establishes the minimal-subshift orbit-closure bridge for piecewise syndetic subsets,
uniform piecewise-syndetic multiple return along set-polynomials under standard Lean axioms, the
subset-sum and subset-product bridges from group polynomials to set-polynomials, univariate
polynomial evaluation group polynomials over commutative rings, and uniform $\mathrm{IP}_r^*$
return-time sets together with concrete quadratic and sharpness witnesses on `ℤ`.

## Main declarations

- `SymbolicDynamics.FullShift.MulSubshift.instMulActionCommShift`,
  `MulSubshift.instContinuousConstSMulCommShift`, `MulSubshift.exists_minimal_le`,
  `MulSubshift.hull_singleton_eq_of_isMinimal` (and `Subshift`).
- `Set.indicatorBool`, `Set.IsPiecewiseSyndeticSet.exists_minimal_hull_ne_false` (and additive).
- `Combinatorics.exists_isPiecewiseSyndeticSet_inter_setPolynomial_of_degLe`,
  `Combinatorics.exists_isPiecewiseSyndeticSet_inter_setPolynomial` (and additive counterparts).
- `GroupPolynomial.mulDiff`, `GroupPolynomial.mulDiffList`,
  `GroupPolynomial.IsMulGroupPolynomialOfDegLe`, `GroupPolynomial.IsMulGroupPolynomial`,
  `GroupPolynomial.IsGroupPolynomialOfDegLe.isAddSetPolynomialOfDegLe_finset_sum`,
  `GroupPolynomial.IsMulGroupPolynomialOfDegLe.isSetPolynomialOfDegLe_finset_prod`,
  `GroupPolynomial.isGroupPolynomialOfDegLe_polynomial_eval`.
- `Combinatorics.isMulIPrStar_piecewiseSyndetic_mulGroupPolynomial`,
  `Combinatorics.isIPrStar_addPiecewiseSyndetic_groupPolynomial`,
  `Combinatorics.isIPrStar_addPiecewiseSyndetic_polynomial_eval`,
  `Combinatorics.exists_isIPrStar_nonneg_even_sq_int`,
  `Combinatorics.not_isAddPiecewiseSyndeticSet_even_inter_const_one_int`.

## References

* Rongzhong Xiao, *Monochromatic quotients, products and polynomial sums in the rationals*,
  arXiv:2212.09244 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Commutative Shift Action and Minimal Nonzero Orbit Closure -/

namespace SymbolicDynamics.FullShift

namespace Subshift
/-- Over an additive commutative monoid `G`, `X : Subshift A G` carries shift `VAdd`. -/
scoped instance instVAddCommShift {A G : Type*} [TopologicalSpace A] [AddCommMonoid G]
    (X : Subshift A G) : VAdd G X := ⟨X.restrictShift⟩

/-- Over an additive commutative monoid `G`, `X : Subshift A G` carries the shift `AddAction`. -/
scoped instance instAddActionCommShift {A G : Type*} [TopologicalSpace A] [AddCommMonoid G]
    (X : Subshift A G) : AddAction G X where
  zero_vadd := X.restrictShift_zero
  add_vadd g₁ g₂ x := by
    change X.restrictShift (g₁ + g₂) x = X.restrictShift g₁ (X.restrictShift g₂ x)
    rw [add_comm, X.restrictShift_add]

/-- Over an additive commutative monoid `G`, shift translations on `Subshift A G` are continuous.
-/
scoped instance instContinuousConstVAddCommShift {A G : Type*} [TopologicalSpace A]
    [AddCommMonoid G] (X : Subshift A G) : ContinuousConstVAdd G X :=
  ⟨X.continuous_restrictShift⟩

/-- Explicit definition of the additive shift action on `X : Subshift A G`. -/
theorem commShiftVAdd_def {A G : Type*} [TopologicalSpace A] [AddCommMonoid G]
    (X : Subshift A G) (g : G) (x : X) : g +ᵥ x = X.restrictShift g x := by rfl

@[simp, grind =] theorem coe_commShiftVAdd {A G : Type*} [TopologicalSpace A] [AddCommMonoid G]
    (X : Subshift A G) (g : G) (x : X) : ((g +ᵥ x : X) : G → A) = shift g x := by rfl
end Subshift

namespace MulSubshift
open scoped Subshift Pointwise

section CommMonoid
variable {A G : Type*} [TopologicalSpace A] [CommMonoid G]

/-- Over a commutative monoid `G`, `X : MulSubshift A G` carries shift `SMul`. -/
@[to_additive existing]
scoped instance instSMulCommShift (X : MulSubshift A G) : SMul G X := ⟨X.restrictShift⟩

/-- Over a commutative monoid `G`, `X : MulSubshift A G` carries the shift `MulAction`. -/
@[to_additive existing]
scoped instance instMulActionCommShift (X : MulSubshift A G) : MulAction G X where
  one_smul := X.restrictShift_one
  mul_smul g₁ g₂ x := by
    change X.restrictShift (g₁ * g₂) x = X.restrictShift g₁ (X.restrictShift g₂ x)
    rw [mul_comm, X.restrictShift_mul]

/-- Over a commutative monoid `G`, shift translations on `MulSubshift A G` are continuous. -/
@[to_additive existing]
scoped instance instContinuousConstSMulCommShift (X : MulSubshift A G) :
    ContinuousConstSMul G X :=
  ⟨X.continuous_restrictShift⟩

/-- Explicit definition of the multiplicative shift action on `X : MulSubshift A G`. -/
@[to_additive existing]
theorem commShiftSMul_def (X : MulSubshift A G) (g : G) (x : X) :
    g • x = X.restrictShift g x := by rfl

@[to_additive existing (attr := simp, grind =)]
theorem coe_commShiftSMul (X : MulSubshift A G) (g : G) (x : X) :
    ((g • x : X) : G → A) = mulShift g x := by rfl

/-- Over a compact alphabet `A` and a commutative monoid `G`, every nonempty subshift
`X : MulSubshift A G` contains a nonempty minimal subshift `Y ≤ X`. -/
@[to_additive
  /-- Over a compact alphabet `A` and an additive commutative monoid `G`, every nonempty additive
  subshift `X : Subshift A G` contains a nonempty minimal additive subshift `Y ≤ X`. -/]
theorem exists_minimal_le [CompactSpace A] {X : MulSubshift A G}
    (hX : (X : Set (G → A)).Nonempty) :
    ∃ Y : MulSubshift A G, Y ≤ X ∧ (Y : Set (G → A)).Nonempty ∧ MulAction.IsMinimal G Y := by
  let S : Set (Set (G → A)) :=
    {K : Set (G → A) | K ⊆ X ∧ K.Nonempty ∧ IsClosed K ∧ ∀ g : G, Set.MapsTo (mulShift g) K K}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hch hc_ne; have : Nonempty c := hc_ne.to_subtype
    let lb : Set (G → A) := ⋂ i : c, (i : Set (G → A))
    have hdir : Directed (· ⊇ ·) (fun i : c ↦ (i : Set (G → A))) := fun i j ↦
      (hch.total i.property j.property).elim (fun hij ↦ ⟨i, Set.Subset.rfl, hij⟩)
        (fun hji ↦ ⟨j, hji, Set.Subset.rfl⟩)
    have hlb_ne : lb.Nonempty := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ hdir (fun i ↦ (hc i.property).2.1) (fun i ↦ (hc i.property).2.2.1.isCompact) (fun i ↦
          (hc i.property).2.2.1)
    obtain ⟨K₀, hK₀⟩ := hc_ne
    refine ⟨lb, ⟨(Set.iInter_subset _ ⟨K₀, hK₀⟩).trans (hc hK₀).1, hlb_ne,
      isClosed_iInter fun i : c ↦ (hc i.property).2.2.1, fun g x hx ↦ ?_⟩,
      fun K hK ↦ Set.iInter_subset (fun i : c ↦ (i : Set (G → A))) ⟨K, hK⟩⟩
    rw [Set.mem_iInter] at hx ⊢; exact fun i ↦ (hc i.property).2.2.2 g (hx i)
  obtain ⟨K, hKX, hmin⟩ := zorn_superset_nonempty S hchain (X : Set (G → A))
    ⟨Set.Subset.rfl, hX, X.isClosed, X.mapsTo⟩
  let Y : MulSubshift A G := ⟨K, hmin.prop.2.2.1, hmin.prop.2.2.2⟩
  refine ⟨Y, hKX, hmin.prop.2.1,
    (isMinimal_iff_isClosed_smul_invariant G).mpr fun s hs_cl hinv ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact Or.inl rfl
  · refine Or.inr ?_; let K' : Set (G → A) := ((↑) : Y → G → A) '' s
    have hK'K : K' ⊆ K := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hK'_cl : IsClosed K' := Y.isClosed.isClosedEmbedding_subtypeVal.isClosedMap s hs_cl
    have hK'_maps : ∀ g : G, Set.MapsTo (mulShift g) K' K' := by
      rintro g _ ⟨y, hy, rfl⟩; exact ⟨g • y, hinv g (Set.mem_smul_set.mpr ⟨y, hy, rfl⟩), rfl⟩
    have hKK' : K ⊆ K' := hmin.le_of_le ⟨hK'K.trans hKX, hs_ne.image _, hK'_cl, hK'_maps⟩ hK'K
    ext y; refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := hKK' y.property; exact Subtype.ext hzy ▸ hz

/-- In a minimal subshift `Y : MulSubshift A G`, the hull of `{x}` (`x ∈ Y`) equals `Y`. -/
@[to_additive
  /-- In a minimal subshift `Y : Subshift A G`, the hull of `{x}` (`x ∈ Y`) equals `Y`. -/]
theorem hull_singleton_eq_of_isMinimal {Y : MulSubshift A G} [MulAction.IsMinimal G Y]
    {x : G → A} (hx : x ∈ Y) : hull ({x} : Set (G → A)) = Y := by
  refine le_antisymm (hull_le_iff.mpr (Set.singleton_subset_iff.mpr hx)) fun y hy ↦ ?_
  rw [mem_hull_iff]
  refine closure_mono ?_ (image_closure_subset_closure_image (f := ((↑) : Y → G → A))
    continuous_subtypeVal ⟨⟨y, hy⟩, (MulAction.dense_orbit G (⟨x, hx⟩ : Y)) ⟨y, hy⟩, rfl⟩)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact Set.mem_iUnion.mpr ⟨g, ⟨x, Set.mem_singleton x, rfl⟩⟩
end CommMonoid
end MulSubshift
end SymbolicDynamics.FullShift

namespace Set
open SymbolicDynamics.FullShift
open scoped SymbolicDynamics.FullShift.MulSubshift SymbolicDynamics.FullShift.Subshift

/-- The Boolean indicator configuration `G → Bool` of `A : Set G`. -/
noncomputable def indicatorBool {G : Type*} (A : Set G) : G → Bool :=
  fun g ↦ @decide (g ∈ A) (Classical.propDecidable (g ∈ A))

/-- Explicit definition of `Set.indicatorBool`. -/
theorem indicatorBool_def {G : Type*} (A : Set G) :
    indicatorBool A = fun g ↦ @decide (g ∈ A) (Classical.propDecidable (g ∈ A)) := by rfl

@[simp, grind =] theorem indicatorBool_eq_true_iff {G : Type*} {A : Set G} {g : G} :
    indicatorBool A g = true ↔ g ∈ A := by
  rw [indicatorBool_def]; exact @decide_eq_true_iff (g ∈ A) (Classical.propDecidable (g ∈ A))

@[simp] theorem indicatorBool_eq_false_iff {G : Type*} {A : Set G} {g : G} :
    indicatorBool A g = false ↔ g ∉ A := by
  rw [indicatorBool_def]; exact @decide_eq_false_iff_not (g ∈ A) (Classical.propDecidable (g ∈ A))

private lemma isClosed_eq_true {α : Type*} [TopologicalSpace α] {f : α → Bool}
    (hf : Continuous f) : IsClosed {w : α | f w = true} := by
  rw [show {w : α | f w = true} = f ⁻¹' {true} by ext; simp]
  exact (isClosed_discrete _).preimage hf

/-- **Minimal nonzero orbit closure for piecewise syndetic subsets**. -/
@[to_additive /-- **Minimal nonzero orbit closure for additively piecewise syndetic subsets**. -/]
theorem IsPiecewiseSyndeticSet.exists_minimal_hull_ne_false {G : Type*} [CommMonoid G]
    {A : Set G} (hA : IsPiecewiseSyndeticSet A) :
    ∃ x : G → Bool, x ∈ MulSubshift.hull {indicatorBool A} ∧
      x ≠ (fun _ ↦ false) ∧ (∃ g : G, x g = true) ∧
      MulAction.IsMinimal G (MulSubshift.hull {x}) := by
  classical
  obtain ⟨F, _, hF⟩ := isPiecewiseSyndeticSet_iff.mp hA
  let X : MulSubshift Bool G := MulSubshift.hull {indicatorBool A}
  let E : Finset G → Set X := fun K ↦ {w : X | ∀ k ∈ K, ∃ t ∈ F, w.val (t * k) = true}
  have hE_cl : ∀ K : Finset G, IsClosed (E K) := fun K ↦ by
    rw [show E K = ⋂ k ∈ K, ⋃ t ∈ F, {w : X | w.val (t * k) = true} by ext w; simp [E]]
    exact isClosed_biInter fun k _ ↦ F.finite_toSet.isClosed_biUnion fun t _ ↦
      isClosed_eq_true ((continuous_apply (t * k)).comp continuous_subtypeVal)
  have hE_ne : ∀ K : Finset G, (E K).Nonempty := fun K ↦ by
    obtain ⟨s, hs⟩ := isThickSet_iff.mp hF K
    have hw₀ := X.mapsTo s (MulSubshift.subset_hull {indicatorBool A} (Set.mem_singleton _))
    refine ⟨⟨mulShift s (indicatorBool A), hw₀⟩, fun k hk ↦ ?_⟩
    have hmem := hs k hk; simp only [Set.mem_iUnion, mem_leftPreimageSet_iff] at hmem
    obtain ⟨t, htF, htk⟩ := hmem; refine ⟨t, htF, ?_⟩
    change indicatorBool A (s * (t * k)) = true
    rwa [indicatorBool_eq_true_iff, show s * (t * k) = t * (k * s) by
      rw [← mul_assoc, mul_comm s t, mul_assoc, mul_comm s k]]
  have hdir : Directed (· ⊇ ·) E := fun K₁ K₂ ↦
    ⟨K₁ ∪ K₂, fun _ hw k hk ↦ hw k (Finset.mem_union_left K₂ hk),
      fun _ hw k hk ↦ hw k (Finset.mem_union_right K₁ hk)⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    E hdir hE_ne (fun K ↦ (hE_cl K).isCompact) hE_cl
  let C : Set (G → Bool) := ⋃ t ∈ F, {w : G → Bool | w t = true}
  have hC_cl : IsClosed C := F.finite_toSet.isClosed_biUnion fun t _ ↦
    isClosed_eq_true (continuous_apply t)
  let Z : MulSubshift Bool G := MulSubshift.hull {u.val}
  have hZX : Z ≤ X := MulSubshift.hull_le_iff.mpr (Set.singleton_subset_iff.mpr u.property)
  have hZC : (Z : Set (G → Bool)) ⊆ C := by
    rw [MulSubshift.coe_hull]; refine closure_minimal ?_ hC_cl
    rintro _ ⟨_, ⟨g, rfl⟩, _, rfl, rfl⟩
    obtain ⟨t, htF, htg⟩ := (Set.mem_iInter.mp hu {g}) g (Finset.mem_singleton_self g)
    exact Set.mem_iUnion₂.mpr ⟨t, htF, by simpa [mulShift_apply, mul_comm] using htg⟩
  obtain ⟨Y, hYZ, ⟨x, hxY⟩, hmin⟩ := MulSubshift.exists_minimal_le (X := Z)
    ⟨u.val, MulSubshift.subset_hull {u.val} (Set.mem_singleton _)⟩
  have : MulAction.IsMinimal G Y := hmin
  have hhull : MulSubshift.hull ({x} : Set (G → Bool)) = Y :=
    MulSubshift.hull_singleton_eq_of_isMinimal hxY
  obtain ⟨t, _, hxt⟩ := Set.mem_iUnion₂.mp (hZC (hYZ hxY))
  exact ⟨x, hZX (hYZ hxY), fun h ↦ Bool.noConfusion (hxt.symm.trans (congrFun h t)),
    ⟨t, hxt⟩, hhull.symm ▸ hmin⟩
end Set

/-! ### 2. Piecewise-Syndetic Set-Polynomial Multiple Return -/

namespace Combinatorics
open SymbolicDynamics.FullShift
open scoped Pointwise SymbolicDynamics.FullShift.MulSubshift SymbolicDynamics.FullShift.Subshift

private lemma isOpen_eq_true {α : Type*} [TopologicalSpace α] {f : α → Bool}
    (hf : Continuous f) : IsOpen {w : α | f w = true} := by
  rw [show {w : α | f w = true} = f ⁻¹' {true} by ext; simp]
  exact (isOpen_discrete _).preimage hf

/-- **Piecewise-syndetic set-polynomial multiple return (degree-bound form)**. -/
@[to_additive exists_isAddPiecewiseSyndeticSet_inter_addSetPolynomial_of_degLe
  /-- **Additive piecewise-syndetic set-polynomial multiple return (degree-bound form)**. -/]
theorem exists_isPiecewiseSyndeticSet_inter_setPolynomial_of_degLe {G : Type*} [CommGroup G]
    {A : Set G} (hA : Set.IsPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, IsSetPolynomialOfDegLe d (p i) ∧ p i ∅ = 1) →
      ∃ α : Finset S, α.Nonempty ∧
        Set.IsPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, (p i α)⁻¹ • A) := by
  classical
  let X : MulSubshift Bool G := MulSubshift.hull {Set.indicatorBool A}
  obtain ⟨x₀, hx₀X, _, ⟨g₁, hg₁⟩, hmin₀⟩ := hA.exists_minimal_hull_ne_false
  let Y : MulSubshift Bool G := MulSubshift.hull {x₀}; have : MulAction.IsMinimal G Y := hmin₀
  have hYX : Y ≤ X := MulSubshift.hull_le_iff.mpr (Set.singleton_subset_iff.mpr hx₀X)
  let x : G → Bool := mulShift g₁ x₀
  have hxY : x ∈ Y := Y.mapsTo g₁ (MulSubshift.subset_hull {x₀} (Set.mem_singleton _))
  have hx1 : x 1 = true := by simpa [x, mulShift_apply] using hg₁
  let U₀ : Set Y := {w : Y | w.val 1 = true}
  have hU₀_open : IsOpen U₀ :=
    isOpen_eq_true ((continuous_apply (1 : G)).comp continuous_subtypeVal)
  obtain ⟨I₀, hI₀⟩ := isCompact_univ.exists_finite_cover_smul G hU₀_open ⟨⟨x, hxY⟩, hx1⟩
  let F₀ : Finset G := I₀.image (·⁻¹)
  have hF₀ : ∀ g : G, ∃ h ∈ F₀, x (g * h) = true := fun g ↦ by
    have hcov := hI₀ (Set.mem_univ (g • (⟨x, hxY⟩ : Y)))
    simp only [Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem] at hcov
    obtain ⟨u, huI, huU⟩ := hcov; refine ⟨u⁻¹, Finset.mem_image.mpr ⟨u, huI, rfl⟩, ?_⟩
    have hval : ((u⁻¹ • (g • (⟨x, hxY⟩ : Y)) : Y) : G → Bool) 1 = true := huU
    simpa [mul_smul, MulSubshift.coe_commShiftSMul, mulShift_apply, mul_comm] using hval
  obtain ⟨N, hN, hBL⟩ := exists_mono_setPolynomial_of_degLe (κ := F₀ → Bool) k d
  refine ⟨N, hN, fun {S} hS p hp ↦ ?_⟩; let c : G → (F₀ → Bool) := fun g h ↦ x (g * h.val)
  obtain ⟨g₀, α, col, hα, hc₀, hci⟩ := hBL c hS p hp
  obtain ⟨h₀, hh₀F, hxgh⟩ := hF₀ g₀; let z : G → Bool := mulShift (g₀ * h₀) x
  have hzY : z ∈ Y := Y.mapsTo (g₀ * h₀) hxY
  have hz1 : z 1 = true := by simpa [z, mulShift_apply] using hxgh
  have hzi : ∀ i : Fin k, z (p i α) = true := fun i ↦ by
    have hceq : c (p i α * g₀) ⟨h₀, hh₀F⟩ = c g₀ ⟨h₀, hh₀F⟩ := by rw [hci i, hc₀]
    have hmul : (g₀ * h₀) * p i α = (p i α * g₀) * h₀ := by
      rw [mul_assoc, mul_comm h₀ (p i α), ← mul_assoc, mul_comm g₀ (p i α)]
    simpa [z, c, mulShift_apply, hmul, hxgh] using hceq
  let V : Set Y := {w : Y | w.val 1 = true ∧ ∀ i : Fin k, w.val (p i α) = true}
  have hV_open : IsOpen V := by
    rw [show V = U₀ ∩ ⋂ i : Fin k, {w : Y | w.val (p i α) = true} by ext w; simp [V, U₀]]
    exact hU₀_open.inter (isOpen_iInter_of_finite fun i ↦
      isOpen_eq_true ((continuous_apply (p i α)).comp continuous_subtypeVal))
  obtain ⟨I, hI⟩ := isCompact_univ.exists_finite_cover_smul G hV_open ⟨⟨z, hzY⟩, hz1, hzi⟩
  let E : Finset G := I.image (·⁻¹)
  have hI_ne : I.Nonempty := by
    have hcov0 := hI (Set.mem_univ (⟨z, hzY⟩ : Y))
    simp only [Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem] at hcov0
    obtain ⟨u₀, hu₀I, _⟩ := hcov0
    exact ⟨u₀, hu₀I⟩
  have hE : ∀ w : Y, ∃ e ∈ E, e • w ∈ V := fun w ↦ by
    have hcov := hI (Set.mem_univ w)
    simp only [Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem] at hcov
    obtain ⟨u, huI, huV⟩ := hcov; exact ⟨u⁻¹, Finset.mem_image.mpr ⟨u, huI, rfl⟩, huV⟩
  refine ⟨α, hα, Set.isPiecewiseSyndeticSet_iff.mpr
    ⟨E, hI_ne.image _, Set.isThickSet_iff.mpr fun K ↦ ?_⟩⟩
  choose e heE heV using fun a : G ↦ hE (a • ⟨z, hzY⟩)
  let W : Set (G → Bool) :=
    {w : G → Bool | ∀ a ∈ K, w (e a * a) = true ∧ ∀ i : Fin k, w (p i α * (e a * a)) = true}
  have hW_open : IsOpen W := by
    rw [show W = ⋂ a ∈ K, ({w : G → Bool | w (e a * a) = true} ∩
      ⋂ i : Fin k, {w : G → Bool | w (p i α * (e a * a)) = true}) by ext w; simp [W]]
    exact K.finite_toSet.isOpen_biInter fun a _ ↦
      (isOpen_eq_true (continuous_apply (e a * a))).inter
        (isOpen_iInter_of_finite fun i ↦ isOpen_eq_true (continuous_apply (p i α * (e a * a))))
  have hzW : z ∈ W := fun a _ ↦ by
    have haV := heV a; rw [← mul_smul] at haV
    exact ⟨by simpa [MulSubshift.coe_commShiftSMul, mulShift_apply] using haV.1, fun i ↦ by
      simpa [MulSubshift.coe_commShiftSMul, mulShift_apply, mul_comm] using haV.2 i⟩
  obtain ⟨_, hwW, hworbit⟩ :=
    mem_closure_iff.mp (MulSubshift.mem_hull_iff.mp (hYX hzY)) W hW_open hzW
  rcases Set.mem_iUnion.mp hworbit with ⟨s, _, rfl, rfl⟩
  refine ⟨s, fun a haK ↦ Set.mem_iUnion₂.mpr ⟨e a, heE a, ?_⟩⟩
  rw [Set.mem_leftPreimageSet_iff]; have haW := hwW a haK
  have hA1 : e a * (a * s) ∈ A := by
    have h1 : Set.indicatorBool A (s * (e a * a)) = true := haW.1
    rw [Set.indicatorBool_eq_true_iff] at h1
    rwa [show e a * (a * s) = s * (e a * a) by rw [← mul_assoc, mul_comm _ s]]
  refine ⟨hA1, Set.mem_iInter.mpr fun i ↦ ?_⟩
  rw [← Set.leftPreimageSet_eq_inv_smul, Set.mem_leftPreimageSet_iff]
  have hi : Set.indicatorBool A (s * (p i α * (e a * a))) = true := haW.2 i
  rw [Set.indicatorBool_eq_true_iff] at hi
  rwa [show p i α * (e a * (a * s)) = s * (p i α * (e a * a)) by
    rw [← mul_assoc (e a), mul_comm (e a * a) s, ← mul_assoc, mul_comm (p i α) s, mul_assoc]]

/-- **Piecewise-syndetic set-polynomial multiple return**. -/
@[to_additive exists_isAddPiecewiseSyndeticSet_inter_addSetPolynomial
  /-- **Additive piecewise-syndetic set-polynomial multiple return**. -/]
theorem exists_isPiecewiseSyndeticSet_inter_setPolynomial {G : Type*} [CommGroup G]
    {A : Set G} (hA : Set.IsPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {S : Type*}, (N : ℕ∞) ≤ ENat.card S → ∀ (p : Fin k → Finset S → G),
      (∀ i : Fin k, IsSetPolynomial (p i) ∧ setPolynomialDegree (p i) ≤ d ∧ p i ∅ = 1) →
      ∃ α : Finset S, α.Nonempty ∧
        Set.IsPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, (p i α)⁻¹ • A) := by
  obtain ⟨N, hN, hDeg⟩ := exists_isPiecewiseSyndeticSet_inter_setPolynomial_of_degLe hA k d
  exact ⟨N, hN, fun {S} hS p hp ↦ hDeg hS p fun i ↦
    ⟨isSetPolynomial_and_degree_le_iff.mp ⟨(hp i).1, (hp i).2.1⟩, (hp i).2.2⟩⟩
end Combinatorics

/-! ### 3. Multiplicative Group Polynomials, Subset Bridges, and $\mathrm{IP}_r^*$ Return -/

namespace GroupPolynomial
open scoped fwdDiff

section MulGroupPolynomial
variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- Multiplicative forward difference operator `(mulDiff g p) x = p (g * x) * (p x)⁻¹`. -/
def mulDiff (g : G) (p : G → H) (x : G) : H := p (g * x) * (p x)⁻¹

/-- Explicit definition of `GroupPolynomial.mulDiff`. -/
theorem mulDiff_def (g : G) (p : G → H) : mulDiff g p = fun x ↦ p (g * x) * (p x)⁻¹ := by rfl

@[simp, grind =] theorem mulDiff_apply (g : G) (p : G → H) (x : G) :
    mulDiff g p x = p (g * x) * (p x)⁻¹ := by rfl

/-- Iterated mixed multiplicative difference along a list of increments in `G`. -/
def mulDiffList : List G → (G → H) → G → H
  | [], p => p
  | g :: gs, p => mulDiff g (mulDiffList gs p)

@[simp, grind =] theorem mulDiffList_nil (p : G → H) : mulDiffList ([] : List G) p = p := by rfl

@[simp, grind =] theorem mulDiffList_cons (g : G) (gs : List G) (p : G → H) :
    mulDiffList (g :: gs) p = mulDiff g (mulDiffList gs p) := by rfl

/-- A map `p : G → H` has multiplicative group-polynomial degree at most `d`. -/
def IsMulGroupPolynomialOfDegLe (d : ℕ) (p : G → H) : Prop :=
  ∀ gs : List G, gs.length = d + 1 → mulDiffList gs p = 1

/-- Explicit definition of `GroupPolynomial.IsMulGroupPolynomialOfDegLe`. -/
theorem isMulGroupPolynomialOfDegLe_def (d : ℕ) (p : G → H) :
    IsMulGroupPolynomialOfDegLe d p =
      (∀ gs : List G, gs.length = d + 1 → mulDiffList gs p = 1) := by rfl

@[simp, grind =] theorem isMulGroupPolynomialOfDegLe_iff {d : ℕ} {p : G → H} :
    IsMulGroupPolynomialOfDegLe d p ↔
      ∀ gs : List G, gs.length = d + 1 → mulDiffList gs p = 1 := by rfl

/-- A map `p : G → H` is a multiplicative group polynomial if it has bounded degree. -/
def IsMulGroupPolynomial (p : G → H) : Prop := ∃ d : ℕ, IsMulGroupPolynomialOfDegLe d p

/-- Explicit definition of `GroupPolynomial.IsMulGroupPolynomial`. -/
theorem isMulGroupPolynomial_def (p : G → H) :
    IsMulGroupPolynomial p = ∃ d : ℕ, IsMulGroupPolynomialOfDegLe d p := by rfl

@[simp, grind =] theorem isMulGroupPolynomial_iff {p : G → H} :
    IsMulGroupPolynomial p ↔ ∃ d : ℕ, IsMulGroupPolynomialOfDegLe d p := by rfl

private lemma ofMul_mulDiffList (gs : List G) (p : G → H) (x : Additive G) :
    Additive.ofMul (mulDiffList gs p (Additive.toMul x)) =
      TauCeti.fwdDiffList (gs.map Additive.ofMul)
        (fun y : Additive G ↦ Additive.ofMul (p (Additive.toMul y))) x := by
  induction gs generalizing x with
  | nil => simp [TauCeti.fwdDiffList_nil]
  | cons g gs ih =>
    rw [mulDiffList_cons, mulDiff_apply, ofMul_mul, ofMul_inv, List.map_cons,
      TauCeti.fwdDiffList_cons, fwdDiff_apply, ← ih (x + Additive.ofMul g), ← ih x]
    rw [sub_eq_add_neg, show g * Additive.toMul x = Additive.toMul (x + Additive.ofMul g) by
      rw [toMul_add, toMul_ofMul, mul_comm]]

/-- Equivalence between bounded-degree multiplicative and additive group polynomials. -/
theorem isMulGroupPolynomialOfDegLe_iff_toAdditive {d : ℕ} {p : G → H} :
    IsMulGroupPolynomialOfDegLe d p ↔
      IsGroupPolynomialOfDegLe d
        (fun x : Additive G ↦ Additive.ofMul (p (Additive.toMul x))) := by
  rw [isMulGroupPolynomialOfDegLe_iff, isGroupPolynomialOfDegLe_iff]
  refine ⟨fun hp hs hlen ↦ funext fun x ↦ ?_, fun hp gs hlen ↦ funext fun x ↦ ?_⟩
  · have hmap : (hs.map Additive.toMul).map Additive.ofMul = hs := by
      simp [List.map_map, Function.comp_def]
    rw [← hmap, ← ofMul_mulDiffList, hp (hs.map Additive.toMul) (by simp [hlen])]; rfl
  · have h0 := congrFun (hp (gs.map Additive.ofMul) (by simp [hlen])) (Additive.ofMul x)
    have h1 := ofMul_mulDiffList gs p (Additive.ofMul x)
    rw [toMul_ofMul] at h1; exact Additive.ofMul.injective (h1.trans h0)

/-- Equivalence between multiplicative and additive group polynomials via `Additive`. -/
theorem isMulGroupPolynomial_iff_toAdditive {p : G → H} :
    IsMulGroupPolynomial p ↔
      IsGroupPolynomial (fun x : Additive G ↦ Additive.ofMul (p (Additive.toMul x))) := by
  simp only [isMulGroupPolynomial_iff, isGroupPolynomial_iff,
    isMulGroupPolynomialOfDegLe_iff_toAdditive]
end MulGroupPolynomial

section SubsetBridges
private def eraseSuccFinset {r : ℕ} (α : Finset (Fin (r + 1))) : Finset (Fin r) :=
  Finset.univ.filter fun j ↦ j.succ ∈ α

private lemma addSetMonomialMap_eraseSucc {H : Type*} [AddCommMonoid H] {e r : ℕ}
    (u : (Fin e → Fin r) → H) :
    ∃ u' : (Fin e → Fin (r + 1)) → H, ∀ α : Finset (Fin (r + 1)),
      Combinatorics.addSetMonomialMap u (eraseSuccFinset α) =
        Combinatorics.addSetMonomialMap u' α := by
  classical
  refine ⟨fun t ↦ if h : ∀ k : Fin e, t k ≠ 0 then u (fun k ↦ (t k).pred (h k)) else 0,
    fun α ↦ ?_⟩
  let A₀ := Fintype.piFinset (fun _ : Fin e ↦ eraseSuccFinset α)
  let f : (Fin e → Fin r) → (Fin e → Fin (r + 1)) := fun s k ↦ (s k).succ
  rw [Combinatorics.addSetMonomialMap_apply, Combinatorics.addSetMonomialMap_apply]
  have hsub : A₀.image f ⊆ Fintype.piFinset (fun _ : Fin e ↦ α) := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rw [Fintype.mem_piFinset] at hs ⊢; exact fun k ↦ by simpa [eraseSuccFinset] using hs k
  have hzero : ∀ t ∈ Fintype.piFinset (fun _ : Fin e ↦ α), t ∉ A₀.image f →
      (if h : ∀ k : Fin e, t k ≠ 0 then u (fun k ↦ (t k).pred (h k)) else 0) = 0 := by
    intro t ht hnot; split_ifs with h
    · refine False.elim (hnot (Finset.mem_image.mpr ⟨fun k ↦ (t k).pred (h k), ?_, ?_⟩))
      · rw [Fintype.mem_piFinset] at ht ⊢
        exact fun k ↦ by simp [eraseSuccFinset, Fin.succ_pred, ht k]
      · exact funext fun k ↦ Fin.succ_pred (t k) (h k)
    · rfl
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs with h
    · exact congrArg u (funext fun k ↦ Fin.pred_succ (s k) (h := h k))
    · exact absurd (fun k ↦ Fin.succ_ne_zero (s k)) h
  · exact fun s₁ _ s₂ _ h ↦ funext fun k ↦ Fin.succ_injective _ (congrFun h k)

private lemma isAddSetPolynomialOfDegLe_eraseSucc {H : Type*} [AddCommMonoid H] {d r : ℕ}
    {q : Finset (Fin r) → H} (hq : Combinatorics.IsAddSetPolynomialOfDegLe d q) :
    Combinatorics.IsAddSetPolynomialOfDegLe d (fun α ↦ q (eraseSuccFinset α)) := by
  rcases Combinatorics.isAddSetPolynomialOfDegLe_iff.mp hq with ⟨m, deg, u, hdeg, hval⟩
  choose u' hu' using fun j : Fin m ↦ addSetMonomialMap_eraseSucc (u j)
  exact Combinatorics.isAddSetPolynomialOfDegLe_iff.mpr
    ⟨m, deg, u', hdeg, fun α ↦ (hval (eraseSuccFinset α)).trans
      (Finset.sum_congr rfl fun j _ ↦ hu' j α)⟩

private lemma addSetMonomialMap_ite_zero_mem_eraseSucc {H : Type*} [AddCommMonoid H] {e r : ℕ}
    (u : (Fin e → Fin r) → H) :
    ∃ u'' : (Fin (e + 1) → Fin (r + 1)) → H, ∀ α : Finset (Fin (r + 1)),
      (if (0 : Fin (r + 1)) ∈ α then
        Combinatorics.addSetMonomialMap u (eraseSuccFinset α) else 0) =
        Combinatorics.addSetMonomialMap u'' α := by
  classical
  refine ⟨fun t ↦ if h : t 0 = 0 ∧ ∀ k : Fin e, t k.succ ≠ 0 then
    u (fun k ↦ (t k.succ).pred (h.2 k)) else 0, fun α ↦ ?_⟩
  let A₀ := Fintype.piFinset (fun _ : Fin e ↦ eraseSuccFinset α)
  let g : (Fin e → Fin r) → (Fin (e + 1) → Fin (r + 1)) := fun s ↦ Fin.cons 0 (fun k ↦ (s k).succ)
  simp_rw [Combinatorics.addSetMonomialMap_apply]
  by_cases h0 : (0 : Fin (r + 1)) ∈ α
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot]
    have hsub : A₀.image g ⊆ Fintype.piFinset (fun _ : Fin (e + 1) ↦ α) := fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; rw [Fintype.mem_piFinset] at hs ⊢
      exact Fin.cases h0 fun k ↦ by simpa [g, eraseSuccFinset] using hs k
    have hzero : ∀ t ∈ Fintype.piFinset (fun _ : Fin (e + 1) ↦ α), t ∉ A₀.image g →
        (if h : t 0 = 0 ∧ ∀ k : Fin e, t k.succ ≠ 0 then
          u (fun k ↦ (t k.succ).pred (h.2 k)) else 0) = 0 := by
      intro t ht hnot; split_ifs with h
      · refine False.elim (hnot (Finset.mem_image.mpr ⟨fun k ↦ (t k.succ).pred (h.2 k), ?_, ?_⟩))
        · rw [Fintype.mem_piFinset] at ht ⊢
          exact fun k ↦ by simp [eraseSuccFinset, Fin.succ_pred, ht k.succ]
        · exact funext (Fin.cases h.1.symm fun k ↦ by simp [g, Fin.succ_pred])
      · rfl
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs with h
      · exact congrArg u (funext fun k ↦ Fin.pred_succ (s k) (h := h.2 k))
      · exact absurd ⟨rfl, fun k ↦ Fin.succ_ne_zero (s k)⟩ h
    · exact fun s₁ _ s₂ _ h ↦ funext fun k ↦
        Fin.succ_injective _ (by simpa [g] using congrFun h k.succ)
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem h0]; symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Fintype.mem_piFinset] at ht; split_ifs with h
    · exact absurd (h.1 ▸ ht 0) h0
    · rfl

private lemma isAddSetPolynomialOfDegLe_ite_zero_mem {H : Type*} [AddCommMonoid H] {e r : ℕ}
    {q : Finset (Fin r) → H} (hq : Combinatorics.IsAddSetPolynomialOfDegLe e q) :
    Combinatorics.IsAddSetPolynomialOfDegLe (e + 1)
      (fun α ↦ if (0 : Fin (r + 1)) ∈ α then q (eraseSuccFinset α) else 0) := by
  rcases Combinatorics.isAddSetPolynomialOfDegLe_iff.mp hq with ⟨m, deg, u, hdeg, hval⟩
  choose u'' hu'' using fun j : Fin m ↦ addSetMonomialMap_ite_zero_mem_eraseSucc (u j)
  refine Combinatorics.isAddSetPolynomialOfDegLe_iff.mpr
    ⟨m, fun j ↦ deg j + 1, u'', fun j ↦ Nat.add_le_add_right (hdeg j) 1, fun α ↦ ?_⟩
  rw [hval (eraseSuccFinset α)]; by_cases h0 : (0 : Fin (r + 1)) ∈ α
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hu'' j α; rwa [ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn] at hj
  · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h0]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := (hu'' j α).symm; rwa [ite_eq_right_iff.mpr fun hm ↦ absurd hm h0] at hj

/-- **Subset-sum bridge**: if `p : Y → H` is an additive group polynomial of degree at most `d`,
then `α ↦ p (∑ m ∈ α, s m)` is an additive set-polynomial on `Fin r` of degree at most `d`. -/
theorem IsGroupPolynomialOfDegLe.isAddSetPolynomialOfDegLe_finset_sum
    {Y H : Type*} [AddCommMonoid Y] [AddCommGroup H] {d r : ℕ} {p : Y → H}
    (hp : IsGroupPolynomialOfDegLe d p) (s : Fin r → Y) :
    Combinatorics.IsAddSetPolynomialOfDegLe d (fun α : Finset (Fin r) ↦ p (∑ m ∈ α, s m)) := by
  induction r generalizing d p with
  | zero =>
    have hconst : (fun α : Finset (Fin 0) ↦ p (∑ m ∈ α, s m)) = fun _ ↦ p 0 :=
      funext fun α ↦ by rw [Finset.eq_empty_of_isEmpty α, Finset.sum_empty]
    exact hconst ▸ Combinatorics.isAddSetPolynomialOfDegLe_const d (p 0)
  | succ r ih =>
    have hsplit : ∀ α : Finset (Fin (r + 1)),
        p (∑ m ∈ α, s m) = p (∑ j ∈ eraseSuccFinset α, s j.succ) +
          (if (0 : Fin (r + 1)) ∈ α then
            (Δ_[s 0] p) (∑ j ∈ eraseSuccFinset α, s j.succ) else 0) := fun α ↦ by
      have hα : Finset.univ.filter (· ∈ α) = α := by ext x; simp
      have hsum : ∑ m ∈ α, s m = (if (0 : Fin (r + 1)) ∈ α then s 0 else 0) +
          ∑ j ∈ eraseSuccFinset α, s j.succ := by
        conv_lhs => rw [← hα]
        rw [Finset.sum_filter, Fin.sum_univ_succ, ← Finset.sum_filter]; rfl
      rw [hsum, add_comm]; by_cases h0 : (0 : Fin (r + 1)) ∈ α <;> simp [h0, fwdDiff_apply]
    have hfirst := isAddSetPolynomialOfDegLe_eraseSucc (ih hp (fun j ↦ s j.succ))
    have hsecond : Combinatorics.IsAddSetPolynomialOfDegLe d
        (fun α : Finset (Fin (r + 1)) ↦ if (0 : Fin (r + 1)) ∈ α then
          (Δ_[s 0] p) (∑ j ∈ eraseSuccFinset α, s j.succ) else 0) := by
      cases d with
      | zero =>
        have hzero : Δ_[s 0] p = 0 := (isGroupPolynomialOfDegLe_zero_iff.mp hp) (s 0)
        have hfun : (fun α : Finset (Fin (r + 1)) ↦ if (0 : Fin (r + 1)) ∈ α then
            (Δ_[s 0] p) (∑ j ∈ eraseSuccFinset α, s j.succ) else 0) = fun _ ↦ 0 := by
          ext α; split_ifs with h0
          · exact congrFun hzero _
          · rfl
        exact hfun ▸ Combinatorics.isAddSetPolynomialOfDegLe_zero 0
      | succ e =>
        exact isAddSetPolynomialOfDegLe_ite_zero_mem
          (ih ((isGroupPolynomialOfDegLe_succ_iff.mp hp) (s 0)) (fun j ↦ s j.succ))
    exact funext hsplit ▸ hfirst.add hsecond

/-- **Subset-product bridge**: if `p : G → H` is a multiplicative group polynomial of degree at
most `d`, then `α ↦ p (∏ m ∈ α, s m)` is a set-polynomial on `Fin r` of degree at most `d`. -/
theorem IsMulGroupPolynomialOfDegLe.isSetPolynomialOfDegLe_finset_prod
    {G H : Type*} [CommGroup G] [CommGroup H] {d r : ℕ} {p : G → H}
    (hp : IsMulGroupPolynomialOfDegLe d p) (s : Fin r → G) :
    Combinatorics.IsSetPolynomialOfDegLe d (fun α : Finset (Fin r) ↦ p (∏ m ∈ α, s m)) := by
  have hp' :=
    (isMulGroupPolynomialOfDegLe_iff_toAdditive.mp hp).isAddSetPolynomialOfDegLe_finset_sum
      (fun m : Fin r ↦ Additive.ofMul (s m))
  rcases Combinatorics.isAddSetPolynomialOfDegLe_iff.mp hp' with ⟨m, deg, u, hdeg, hval⟩
  refine Combinatorics.isSetPolynomialOfDegLe_iff.mpr
    ⟨m, deg, fun j t ↦ Additive.toMul (u j t), hdeg, fun α ↦ ?_⟩
  have hprod : Additive.toMul (∑ x ∈ α, Additive.ofMul (s x)) = ∏ x ∈ α, s x := by
    simp [toMul_sum]
  have hα := congrArg Additive.toMul (hval α)
  simp only [toMul_ofMul, hprod, toMul_sum] at hα
  exact hα.trans (Finset.prod_congr rfl fun j _ ↦ by
    rw [Combinatorics.addSetMonomialMap_apply, Combinatorics.setMonomialMap_apply, toMul_sum])
end SubsetBridges

section PolynomialEval
private lemma isGroupPolynomialOfDegLe_finset_sum {Y G ι : Type*} [AddCommMonoid Y]
    [AddCommGroup G] (I : Finset ι) {d : ℕ} {f : ι → Y → G}
    (hf : ∀ i ∈ I, IsGroupPolynomialOfDegLe d (f i)) :
    IsGroupPolynomialOfDegLe d (fun y : Y ↦ ∑ i ∈ I, f i y) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact isGroupPolynomialOfDegLe_zero (Y := Y) (G := G) d
  | @insert a s ha ih =>
    have hfun : (fun y : Y ↦ ∑ i ∈ insert a s, f i y) =
        (f a + fun y : Y ↦ ∑ i ∈ s, f i y) := funext fun y ↦ Finset.sum_insert ha
    exact hfun ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isGroupPolynomialOfDegLe_pow {R : Type*} [CommRing R] (m : ℕ) :
    IsGroupPolynomialOfDegLe m (fun x : R ↦ x ^ m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simpa using isGroupPolynomialOfDegLe_const (Y := R) (G := R) 0 (1 : R)
    | succ n =>
      rw [isGroupPolynomialOfDegLe_succ_iff]; intro h
      have hdiff : Δ_[h] (fun x : R ↦ x ^ (n + 1)) = fun x : R ↦ ∑ k ∈ Finset.range (n + 1),
          (h ^ (n + 1 - k) * ((n + 1).choose k : R)) • x ^ k := by
        ext x; rw [fwdDiff_apply, add_pow, Finset.sum_range_succ]
        simp [Nat.choose_self, mul_comm, mul_assoc]
      rw [hdiff]; refine isGroupPolynomialOfDegLe_finset_sum (Finset.range (n + 1)) fun k hk ↦ ?_
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      exact ((ih k hk_lt).mono (Nat.lt_succ_iff.mp hk_lt)).smul
        (h ^ (n + 1 - k) * ((n + 1).choose k : R))

/-- **Univariate polynomial evaluation bridge**: if `q : Polynomial R` has `q.natDegree ≤ d`,
then `fun x : R ↦ q.eval x` is an additive group polynomial of degree at most `d`. -/
theorem isGroupPolynomialOfDegLe_polynomial_eval {R : Type*} [CommRing R] {d : ℕ}
    {q : Polynomial R} (hq : q.natDegree ≤ d) :
    IsGroupPolynomialOfDegLe d (fun x : R ↦ q.eval x) := by
  have heval : (fun x : R ↦ q.eval x) =
      fun x : R ↦ ∑ k ∈ Finset.range (d + 1), q.coeff k • x ^ k :=
    funext fun x ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
  rw [heval]
  exact isGroupPolynomialOfDegLe_finset_sum (Finset.range (d + 1)) fun k hk ↦
    ((isGroupPolynomialOfDegLe_pow k).mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).smul
      (q.coeff k)

/-- Every `q : Polynomial R` over a commutative ring induces an additive group polynomial. -/
theorem isGroupPolynomial_polynomial_eval {R : Type*} [CommRing R] (q : Polynomial R) :
    IsGroupPolynomial (fun x : R ↦ q.eval x) :=
  (isGroupPolynomialOfDegLe_polynomial_eval le_rfl).isGroupPolynomial
end PolynomialEval
end GroupPolynomial

namespace Combinatorics
open scoped Pointwise

/-- **Uniform $\mathrm{IP}_r^*$ multiplicative group-polynomial return**. -/
theorem isMulIPrStar_piecewiseSyndetic_mulGroupPolynomial {H : Type*} [CommGroup H]
    {A : Set H} (hA : Set.IsPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {G : Type*} [CommGroup G] (p : Fin k → G → H),
      (∀ i : Fin k, GroupPolynomial.IsMulGroupPolynomialOfDegLe d (p i) ∧ p i 1 = 1) →
      Set.IsMulIPrStar r {g : G |
        Set.IsPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, (p i g)⁻¹ • A)} := by
  obtain ⟨r, hr, hret⟩ := exists_isPiecewiseSyndeticSet_inter_setPolynomial_of_degLe hA k d
  refine ⟨r, hr, fun {G} _ p hp ↦ Set.isMulIPrStar_iff.mpr fun B hB ↦ ?_⟩
  obtain ⟨s, hs⟩ := Set.isMulIPrSet_iff_exists_finsetProd.mp hB
  obtain ⟨α, hα, hps⟩ := hret (show (r : ℕ∞) ≤ ENat.card (Fin r) by simp)
    (fun i α ↦ p i (∏ m ∈ α, s m)) fun i ↦
      ⟨(hp i).1.isSetPolynomialOfDegLe_finset_prod s, by simp [(hp i).2]⟩
  exact ⟨∏ m ∈ α, s m, hps, hs α hα⟩

/-- **Uniform $\mathrm{IP}_r^*$ additive group-polynomial return**. -/
theorem isIPrStar_addPiecewiseSyndetic_groupPolynomial {H : Type*} [AddCommGroup H]
    {A : Set H} (hA : Set.IsAddPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {G : Type*} [AddCommGroup G] (p : Fin k → G → H),
      (∀ i : Fin k, GroupPolynomial.IsGroupPolynomialOfDegLe d (p i) ∧ p i 0 = 0) →
      Set.IsIPrStar r {g : G |
        Set.IsAddPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, (-p i g) +ᵥ A)} := by
  obtain ⟨r, hr, hret⟩ := exists_isAddPiecewiseSyndeticSet_inter_addSetPolynomial_of_degLe hA k d
  refine ⟨r, hr, fun {G} _ p hp ↦ Set.isIPrStar_iff.mpr fun B hB ↦ ?_⟩
  obtain ⟨s, hs⟩ := Set.isIPrSet_iff_exists_finsetSum.mp hB
  obtain ⟨α, hα, hps⟩ := hret (show (r : ℕ∞) ≤ ENat.card (Fin r) by simp)
    (fun i α ↦ p i (∑ m ∈ α, s m)) fun i ↦
      ⟨(hp i).1.isAddSetPolynomialOfDegLe_finset_sum s, by simp [(hp i).2]⟩
  exact ⟨∑ m ∈ α, s m, hps, hs α hα⟩

/-- **Uniform $\mathrm{IP}_r^*$ univariate ring-polynomial return**. -/
theorem isIPrStar_addPiecewiseSyndetic_polynomial_eval {R : Type*} [CommRing R]
    {A : Set R} (hA : Set.IsAddPiecewiseSyndeticSet A) (k d : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ (q : Fin k → Polynomial R),
      (∀ i : Fin k, (q i).natDegree ≤ d ∧ (q i).eval 0 = 0) →
      Set.IsIPrStar r {x : R |
        Set.IsAddPiecewiseSyndeticSet (A ∩ ⋂ i : Fin k, (-(q i).eval x) +ᵥ A)} := by
  obtain ⟨r, hr, hret⟩ := isIPrStar_addPiecewiseSyndetic_groupPolynomial hA k d
  exact ⟨r, hr, fun q hq ↦ hret (fun i x ↦ (q i).eval x) fun i ↦
    ⟨GroupPolynomial.isGroupPolynomialOfDegLe_polynomial_eval (hq i).1, (hq i).2⟩⟩

/-! ### 4. Concrete Positive and Hypothesis-Sharpness Witnesses on `ℤ` -/

/-- **Concrete quadratic $\mathrm{IP}_r^*$ return witness on `ℤ`**: for
`A = {n : ℤ | 0 ≤ n ∧ Even n}`, there exists `r ≥ 1` such that
`{g : ℤ | Set.IsAddPiecewiseSyndeticSet (A ∩ (-(g ^ 2) +ᵥ A))}` is $\mathrm{IP}_r^*$ and contains
some `g ≠ 0`. -/
theorem exists_isIPrStar_nonneg_even_sq_int :
    ∃ r : ℕ, 1 ≤ r ∧
      Set.IsIPrStar r {g : ℤ | Set.IsAddPiecewiseSyndeticSet
        ({n : ℤ | 0 ≤ n ∧ Even n} ∩ (-(g ^ 2) +ᵥ {n : ℤ | 0 ≤ n ∧ Even n}))} ∧
      ∃ g : ℤ, g ≠ 0 ∧ Set.IsAddPiecewiseSyndeticSet
        ({n : ℤ | 0 ≤ n ∧ Even n} ∩ (-(g ^ 2) +ᵥ {n : ℤ | 0 ≤ n ∧ Even n})) := by
  obtain ⟨r, hr, hret⟩ := isIPrStar_addPiecewiseSyndetic_groupPolynomial
    Set.isAddPiecewiseSyndeticSet_nonneg_even_int 1 2
  have hip : Set.IsIPrStar r {g : ℤ | Set.IsAddPiecewiseSyndeticSet
      ({n : ℤ | 0 ≤ n ∧ Even n} ∩ (-(g ^ 2) +ᵥ {n : ℤ | 0 ≤ n ∧ Even n}))} :=
    (hret (fun _ : Fin 1 ↦ fun x : ℤ ↦ x ^ 2)
      (fun _ ↦ ⟨GroupPolynomial.isGroupPolynomialOfDegLe_sq_int, by norm_num⟩)).mono
      fun g hg ↦ by simpa [Set.iInter_const] using hg
  have hne0 : Set.IsIPrSet r {g : ℤ | g ≠ 0} := by
    refine Set.isIPrSet_iff_exists_finsetSum.mpr ⟨fun _ : Fin r ↦ (1 : ℤ), fun α hα ↦ ?_⟩
    have hpos : 0 < α.card := Finset.card_pos.mpr hα
    simp only [Set.mem_ofPred_eq, Finset.sum_const, nsmul_eq_mul, mul_one]; omega
  obtain ⟨g, hgS, hg0⟩ := Set.isIPrStar_iff.mp hip hne0
  exact ⟨r, hr, hip, g, hg0, hgS⟩

/-- **Sharpness of `p 0 = 0` on `ℤ`**: `{n : ℤ | Even n}` is additively piecewise syndetic and
`fun _ : ℤ ↦ (1 : ℤ)` has degree at most `0`, yet `{n : ℤ | Even n} ∩ (-1 +ᵥ {n : ℤ | Even n})`
is empty and hence never additively piecewise syndetic. -/
theorem not_isAddPiecewiseSyndeticSet_even_inter_const_one_int :
    Set.IsAddPiecewiseSyndeticSet {n : ℤ | Even n} ∧
      GroupPolynomial.IsGroupPolynomialOfDegLe 0 (fun _ : ℤ ↦ (1 : ℤ)) ∧
      ∀ g : ℤ, ¬ Set.IsAddPiecewiseSyndeticSet
        ({n : ℤ | Even n} ∩ (-((fun _ : ℤ ↦ (1 : ℤ)) g) +ᵥ {n : ℤ | Even n})) := by
  refine ⟨Set.isAddPiecewiseSyndeticSet_nonneg_even_int.mono fun _ h ↦ h.2,
    GroupPolynomial.isGroupPolynomialOfDegLe_const 0 (1 : ℤ), fun g ↦ ?_⟩
  have hempty : ({n : ℤ | Even n} ∩ (-((fun _ : ℤ ↦ (1 : ℤ)) g) +ᵥ {n : ℤ | Even n})) = ∅ := by
    ext n; rw [← Set.leftAddPreimageSet_eq_neg_vadd]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_leftAddPreimageSet_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩; omega
  rw [hempty]; exact Set.not_isAddPiecewiseSyndeticSet_empty
end Combinatorics
