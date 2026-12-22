module

public import PaperLib.Algebra.Quandle.QuandleRing.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Mul

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Augmentation Ideals and Their Powers in Quandle Rings

This module develops the theory of the augmentation ideal
`PaperLib.QuandleRing.augmentationIdeal k S` and its two-sided ideal companion
`PaperLib.QuandleRing.augmentationTwoSidedIdeal k S` in shelf and quandle rings
`PaperLib.QuandleRing k S` over a commutative ring `k`. Following Bardakov--Passi--Singh, we
construct an explicit free `k`-basis `PaperLib.QuandleRing.augmentationBasis k x₀` consisting of
the differences `of k y - of k x₀` (`y ≠ x₀`) relative to any fixed basepoint `x₀ : S`,
establishing freeness, finiteness, and the rank identity
`finrank k (augmentationIdeal k S) + 1 = Fintype.card S`.

Using submodule multiplication `PaperLib.QuandleRing.mulSubmodule` via the `k`-bilinear
multiplication map `PaperLib.QuandleRing.mulBilin k S`, we define the filtration by powers
`PaperLib.QuandleRing.augmentationIdealPow` (`Δ⁰ = ⊤`, `Δ¹ = Δ`, `Δ^{n+2} = Δ^{n+1} · Δ`).
Exploiting right self-distributivity `(u * v) * of k z = (u * of k z) * (v * of k z)` on any
shelf `S`, we prove that every power `Δ^n` is closed under right multiplication by all of
`PaperLib.QuandleRing k S`, yielding the descending filtration `Δ^{n+1} ≤ Δ^n` and consecutive
quotients `PaperLib.QuandleRing.augmentationIdealQuotient k S n`. For medial quandles
(`Rack.IsAbelian Q`), each power `Δ^n` is also closed under left multiplication and therefore forms
a two-sided ideal, matching the non-associative two-sided ideal products `Δ₂ * Δ₂` and
`(Δ₂ * Δ₂) * Δ₂` from `PaperLib.RingTheory.TwoSidedIdeal.Mul`.

## Main definitions

- `PaperLib.QuandleRing.augmentationLinearMap`, `PaperLib.QuandleRing.augmentationIdeal`,
  `PaperLib.QuandleRing.augmentationTwoSidedIdeal`: augmentation ideal as a `k`-submodule and as a
  `TwoSidedIdeal`.
- `PaperLib.QuandleRing.augmentationReprEquiv`, `PaperLib.QuandleRing.augmentationBasis`: explicit
  coordinate equivalence and free `k`-basis `{e_y - e_{x₀} | y ≠ x₀}` relative to `x₀ : S`.
- `PaperLib.QuandleRing.mulBilin`, `PaperLib.QuandleRing.mulSubmodule`: `k`-bilinear
  multiplication map and submodule product `M · N`.
- `PaperLib.QuandleRing.augmentationIdealPow`, `PaperLib.QuandleRing.augmentationIdealPowTwoSided`,
  `PaperLib.QuandleRing.augmentationIdealQuotient`,
  `PaperLib.QuandleRing.augmentationIdealQuotientMk`: powers `Δ^n`, two-sided ideal bundle for
  medial quandles, consecutive quotients `Δ^n / Δ^{n+1}`, and quotient projection.

## Main results

- `PaperLib.QuandleRing.mem_augmentationIdeal_iff`,
  `PaperLib.QuandleRing.of_sub_of_mem_augmentationIdeal`,
  `PaperLib.QuandleRing.sub_smul_of_mem_augmentationIdeal`,
  `PaperLib.QuandleRing.mul_mem_augmentationIdeal_left`,
  `PaperLib.QuandleRing.mul_mem_augmentationIdeal_right`,
  `PaperLib.QuandleRing.map_mem_augmentationIdeal`,
  `PaperLib.QuandleRing.mem_augmentationTwoSidedIdeal_iff`,
  `PaperLib.QuandleRing.mem_augmentationTwoSidedIdeal_iff_mem_augmentationIdeal`: augmentation ideal
  membership and ideal-closure API.
- `PaperLib.QuandleRing.augmentationBasis_apply`,
  `PaperLib.QuandleRing.augmentationBasis_repr_apply`,
  `PaperLib.QuandleRing.augmentationIdeal_eq_span_of_sub`,
  `PaperLib.QuandleRing.instModuleFreeAugmentationIdeal`,
  `PaperLib.QuandleRing.instModuleFiniteAugmentationIdeal`,
  `PaperLib.QuandleRing.finrank_augmentationIdeal_add_one`,
  `PaperLib.QuandleRing.finrank_augmentationIdeal`: free `k`-basis `{e_y - e_{x₀} | y ≠ x₀}`,
  freeness, finiteness, and rank formula.
- `PaperLib.QuandleRing.mul_mem_mulSubmodule`, `PaperLib.QuandleRing.mulSubmodule_le`,
  `PaperLib.QuandleRing.mulSubmodule_mono`, `PaperLib.QuandleRing.mulSubmodule_span_span`,
  `PaperLib.QuandleRing.mulSubmodule_le_left_of_right_ideal`,
  `PaperLib.QuandleRing.mulSubmodule_le_right_of_left_ideal`: submodule product API.
- `PaperLib.QuandleRing.mul_mul_of_right_shelf`,
  `PaperLib.QuandleRing.of_mul_mul_left_of_isAbelian`,
  `PaperLib.QuandleRing.mul_mem_augmentationIdealPow_right`,
  `PaperLib.QuandleRing.augmentationIdealPow_succ_le`,
  `PaperLib.QuandleRing.augmentationIdealPow_antitone`,
  `PaperLib.QuandleRing.mul_mem_augmentationIdealPow_left_of_isAbelian`,
  `PaperLib.QuandleRing.coe_augmentationTwoSidedIdeal_mul_self`,
  `PaperLib.QuandleRing.coe_augmentationTwoSidedIdeal_mul_self_mul`: right-ideal stability for
  arbitrary shelves, descending filtration, two-sidedness and `TwoSidedIdeal` product bridge for
  medial quandles.
- `PaperLib.QuandleRing.surjective_augmentationIdealQuotientMk`,
  `PaperLib.QuandleRing.augmentationIdealQuotientMk_eq_zero_iff`: surjectivity and kernel
  characterization for consecutive quotients `Δ^n / Δ^{n+1}`.

## References

- V. G. Bardakov, I. B. S. Passi, and M. Singh, *Quandle rings*, Journal of Algebra and Its
  Applications **18** (2019), no. 8, 1950157, DOI `10.1142/S0219498819501573`.
- K. Bonvallet, B. Hartley, D. S. Passman, and M. K. Smith, *Group rings with simple augmentation
  ideals*, Proceedings of the American Mathematical Society **56** (1976), 79--82,
  DOI `10.1090/s0002-9939-1976-0399145-0`.
- M. Elhamdadi and S. Nelson, *Quandles: An Introduction to the Algebra of Knots*, Student
  Mathematical Library **74**, American Mathematical Society, Providence, RI, 2015,
  DOI `10.1090/stml/074`.
- P. A. Linnell, *Decomposition of augmentation ideals and relation modules*, Proceedings of the
  London Mathematical Society **s3-47** (1983), 83--127, DOI `10.1112/plms/s3-47.1.83`.
- I. B. S. Passi, *Group Rings and Their Augmentation Ideals*, Lecture Notes in Mathematics **715**,
  Springer-Verlag, Berlin, 1979, DOI `10.1007/BFb0067186`.
* Saikat Panja, Sachchidanand Prasad, *Counterexample to a conjecture about dihedral quandle*,
  arXiv:2205.15024 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles

namespace PaperLib

namespace QuandleRing

/-! ### Augmentation Ideal as Submodule and Two-Sided Ideal -/

section AugmentationIdeal
variable (k S : Type*) [CommRing k] [Shelf S]

/-- The augmentation homomorphism `QuandleRing.augmentation k S` viewed as a `k`-linear map. -/
noncomputable def augmentationLinearMap : QuandleRing k S →ₗ[k] k :=
  LinearMap.ofClass (augmentation k S)

/-- Evaluation of `QuandleRing.augmentationLinearMap k S` agrees with `augmentation k S`. -/
@[simp, grind =] theorem augmentationLinearMap_apply (u : QuandleRing k S) :
    augmentationLinearMap k S u = augmentation k S u := by rfl

/-- The augmentation ideal of `QuandleRing k S` as a `k`-submodule: the kernel of the
augmentation homomorphism `QuandleRing.augmentationLinearMap k S`. -/
noncomputable def augmentationIdeal : Submodule k (QuandleRing k S) :=
  LinearMap.ker (augmentationLinearMap k S)

/-- Definitional unfolding of `QuandleRing.augmentationIdeal`. -/
theorem augmentationIdeal_def :
    augmentationIdeal k S = LinearMap.ker (augmentationLinearMap k S) := by rfl

variable {k S}

/-- Membership in `QuandleRing.augmentationIdeal k S` is equivalent to vanishing augmentation. -/
@[simp, grind =] theorem mem_augmentationIdeal_iff {u : QuandleRing k S} :
    u ∈ augmentationIdeal k S ↔ augmentation k S u = 0 :=
  LinearMap.mem_ker

/-- Every difference `of k x - of k y` of basis elements lies in `augmentationIdeal k S`. -/
theorem of_sub_of_mem_augmentationIdeal (x y : S) :
    of k x - of k y ∈ augmentationIdeal k S := by
  rw [mem_augmentationIdeal_iff, map_sub, augmentation_of, augmentation_of, sub_self]

/-- Subtracting `augmentation k S u • of k x₀` from `u` lands in `augmentationIdeal k S`. -/
theorem sub_smul_of_mem_augmentationIdeal (u : QuandleRing k S) (x₀ : S) :
    u - augmentation k S u • of k x₀ ∈ augmentationIdeal k S := by
  rw [mem_augmentationIdeal_iff, map_sub, map_smul, augmentation_of, smul_eq_mul, mul_one, sub_self]

/-- `augmentationIdeal k S` is closed under left multiplication by any element of
`QuandleRing k S`. -/
theorem mul_mem_augmentationIdeal_left {u : QuandleRing k S}
    (hu : u ∈ augmentationIdeal k S) (v : QuandleRing k S) :
    v * u ∈ augmentationIdeal k S := by
  rw [mem_augmentationIdeal_iff] at hu ⊢
  rw [map_mul, hu, mul_zero]

/-- `augmentationIdeal k S` is closed under right multiplication by any element of
`QuandleRing k S`. -/
theorem mul_mem_augmentationIdeal_right {u : QuandleRing k S}
    (hu : u ∈ augmentationIdeal k S) (v : QuandleRing k S) :
    u * v ∈ augmentationIdeal k S := by
  rw [mem_augmentationIdeal_iff] at hu ⊢
  rw [map_mul, hu, zero_mul]

/-- The functorial map `QuandleRing.map k f` sends `augmentationIdeal k S₁` into
`augmentationIdeal k S₂`. -/
theorem map_mem_augmentationIdeal {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (f : S₁ →◃ S₂)
    {u : QuandleRing k S₁} (hu : u ∈ augmentationIdeal k S₁) :
    map k f u ∈ augmentationIdeal k S₂ := by
  rw [mem_augmentationIdeal_iff] at hu ⊢
  rw [augmentation_map, hu]

variable (k S) in
/-- The augmentation ideal of `QuandleRing k S` bundled as a `TwoSidedIdeal`. -/
noncomputable def augmentationTwoSidedIdeal : TwoSidedIdeal (QuandleRing k S) :=
  TwoSidedIdeal.ker (augmentation k S)

variable (k S) in
/-- Definitional unfolding of `QuandleRing.augmentationTwoSidedIdeal`. -/
theorem augmentationTwoSidedIdeal_def :
    augmentationTwoSidedIdeal k S = TwoSidedIdeal.ker (augmentation k S) := by rfl

/-- Membership in `QuandleRing.augmentationTwoSidedIdeal k S` is equivalent to vanishing
augmentation. -/
@[simp, grind =] theorem mem_augmentationTwoSidedIdeal_iff {u : QuandleRing k S} :
    u ∈ augmentationTwoSidedIdeal k S ↔ augmentation k S u = 0 :=
  TwoSidedIdeal.mem_ker (augmentation k S)

/-- `augmentationTwoSidedIdeal k S` and `augmentationIdeal k S` have the same elements. -/
theorem mem_augmentationTwoSidedIdeal_iff_mem_augmentationIdeal {u : QuandleRing k S} :
    u ∈ augmentationTwoSidedIdeal k S ↔ u ∈ augmentationIdeal k S := by
  rw [mem_augmentationTwoSidedIdeal_iff, mem_augmentationIdeal_iff]

end AugmentationIdeal

/-! ### Free Basis and Rank of the Augmentation Ideal -/

section AugmentationBasis
variable {k S : Type*} [CommRing k] [Shelf S]

/-- Coordinate equivalence between `QuandleRing.augmentationIdeal k S` and finitely supported
functions `{y : S // y ≠ x₀} →₀ k` relative to a basepoint `x₀ : S`. -/
noncomputable def augmentationReprEquiv (x₀ : S) :
    augmentationIdeal k S ≃ₗ[k] ({y : S // y ≠ x₀} →₀ k) where
  toFun u :=
    Finsupp.comapDomain (Subtype.val : {y : S // y ≠ x₀} → S) ((basis k S).repr u.val)
      Subtype.val_injective.injOn
  map_add' u v := by
    ext y
    simp
  map_smul' r u := by
    ext y
    simp
  invFun c :=
    ⟨∑ y ∈ c.support, c y • (of k y.val - of k x₀),
      Submodule.sum_mem _ fun y _ ↦
        Submodule.smul_mem _ _ (of_sub_of_mem_augmentationIdeal y.val x₀)⟩
  left_inv u := by
    classical
    apply Subtype.ext
    dsimp only
    let cu : {y : S // y ≠ x₀} →₀ k :=
      Finsupp.comapDomain (Subtype.val : {y : S // y ≠ x₀} → S) ((basis k S).repr u.val)
        Subtype.val_injective.injOn
    have hsupp : cu.support.map (Function.Embedding.subtype (· ≠ x₀)) =
        (support u.val).erase x₀ := by
      ext z
      simp only [cu, Finset.mem_map, Finsupp.mem_support_iff, Finsupp.comapDomain_apply,
        basis_repr_apply, Function.Embedding.coe_subtype, Finset.mem_erase, mem_support_iff]
      constructor
      · rintro ⟨⟨y, hy⟩, hcy, rfl⟩
        exact ⟨hy, hcy⟩
      · rintro ⟨hz, hcz⟩
        exact ⟨⟨z, hz⟩, hcz, rfl⟩
    have h1 :
        ∑ y ∈ cu.support, cu y • (of k y.val - of k x₀) =
          ∑ z ∈ (support u.val).erase x₀, coeff u.val z • (of k z - of k x₀) := by
      rw [← hsupp, Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [cu, Function.Embedding.coe_subtype, Finsupp.comapDomain_apply, basis_repr_apply]
    change ∑ y ∈ cu.support, cu y • (of k y.val - of k x₀) = u.val
    rw [h1]
    have haug : ∑ z ∈ support u.val, coeff u.val z = 0 := by
      rw [← augmentation_eq_sum_support, mem_augmentationIdeal_iff.mp u.property]
    have hcoeff_x0 :
        coeff u.val x₀ = -∑ z ∈ (support u.val).erase x₀, coeff u.val z := by
      by_cases hx0 : x₀ ∈ support u.val
      · have hsplit := Finset.add_sum_erase (support u.val) (fun z ↦ coeff u.val z) hx0
        rw [haug] at hsplit
        exact eq_neg_of_add_eq_zero_left hsplit
      · have h0 : coeff u.val x₀ = 0 := not_not.mp (mt mem_support_iff.mpr hx0)
        rw [Finset.erase_eq_of_notMem hx0, haug, neg_zero, h0]
    have hsplit_u :
        u.val = (∑ z ∈ (support u.val).erase x₀, coeff u.val z • of k z) +
            coeff u.val x₀ • of k x₀ := by
      conv_lhs => rw [← sum_support_smul_of u.val]
      by_cases hx0 : x₀ ∈ support u.val
      · rw [add_comm]
        exact (Finset.add_sum_erase (support u.val) (fun z ↦ coeff u.val z • of k z) hx0).symm
      · have h0 : coeff u.val x₀ = 0 := not_not.mp (mt mem_support_iff.mpr hx0)
        rw [Finset.erase_eq_of_notMem hx0, h0, zero_smul, add_zero]
    calc
      ∑ z ∈ (support u.val).erase x₀, coeff u.val z • (of k z - of k x₀)
          = (∑ z ∈ (support u.val).erase x₀, coeff u.val z • of k z) -
              ∑ z ∈ (support u.val).erase x₀, coeff u.val z • of k x₀ := by
            simp only [smul_sub, Finset.sum_sub_distrib]
      _ = (∑ z ∈ (support u.val).erase x₀, coeff u.val z • of k z) +
            (-∑ z ∈ (support u.val).erase x₀, coeff u.val z) • of k x₀ := by
            rw [← Finset.sum_smul, neg_smul, sub_eq_add_neg]
      _ = u.val := by rw [← hcoeff_x0, ← hsplit_u]
  right_inv c := by
    classical
    ext y
    simp only [Finsupp.comapDomain_apply, basis_repr_apply, coeff_sum, coeff_smul, coeff_sub]
    have hterm : ∀ z : {z : S // z ≠ x₀},
        c z * (coeff (of k z.val) y.val - coeff (of k x₀) y.val) = if z = y then c y else 0 := by
      intro z
      rw [coeff_of_of_ne y.property.symm, sub_zero]
      by_cases hzy : z = y
      · subst hzy
        simp
      · have hne : z.val ≠ y.val := fun h ↦ hzy (Subtype.ext h)
        simp [hzy, coeff_of_of_ne hne]
    simp_rw [hterm]
    by_cases hy : y ∈ c.support
    · simp [hy]
    · simp [Finsupp.notMem_support_iff.mp hy]

variable (k) in
/-- Free `k`-basis `{e_y - e_{x₀} | y ≠ x₀}` of `QuandleRing.augmentationIdeal k S` relative to a
fixed basepoint `x₀ : S` (Bardakov--Passi--Singh). -/
noncomputable def augmentationBasis (x₀ : S) :
    Module.Basis {y : S // y ≠ x₀} k (augmentationIdeal k S) :=
  Module.Basis.ofRepr (augmentationReprEquiv (k := k) x₀)

/-- Evaluating `QuandleRing.augmentationBasis k x₀` at `y ≠ x₀` yields `of k y.1 - of k x₀`. -/
@[simp, grind =] theorem augmentationBasis_apply (x₀ : S) (y : {y : S // y ≠ x₀}) :
    ((augmentationBasis k x₀ y : augmentationIdeal k S) : QuandleRing k S) =
      of k y.val - of k x₀ := by
  classical
  have hcoe := congrFun (Module.Basis.coe_ofRepr (augmentationReprEquiv (k := k) x₀)) y
  rw [augmentationBasis, hcoe]
  change (∑ z ∈ (Finsupp.single y (1 : k)).support,
      (Finsupp.single y (1 : k)) z • (of k z.val - of k x₀)) = of k y.val - of k x₀
  by_cases h1 : (1 : k) = 0
  · have : Subsingleton k := subsingleton_of_zero_eq_one h1.symm
    have : Subsingleton (QuandleRing k S) := by
      refine ⟨fun a b ↦ ?_⟩
      ext z
      exact Subsingleton.elim _ _
    exact Subsingleton.elim _ _
  · rw [Finsupp.support_single y h1, Finset.sum_singleton,
      Finsupp.single_eq_same, one_smul]

/-- Coordinate of `u ∈ augmentationIdeal k S` in `QuandleRing.augmentationBasis k x₀` at `y ≠ x₀`
is `coeff u.1 y.1`. -/
@[simp, grind =] theorem augmentationBasis_repr_apply (x₀ : S) (u : augmentationIdeal k S)
    (y : {y : S // y ≠ x₀}) :
    (augmentationBasis k x₀).repr u y = coeff u.val y.val := by
  change (augmentationReprEquiv (k := k) x₀ u) y = coeff u.val y.val
  change Finsupp.comapDomain (Subtype.val : {y : S // y ≠ x₀} → S) ((basis k S).repr u.val)
    Subtype.val_injective.injOn y = _
  rw [Finsupp.comapDomain_apply, basis_repr_apply]

/-- Relative to any basepoint `x₀ : S`, `augmentationIdeal k S` is the `k`-span of the differences
`{of k y - of k x₀ | y ≠ x₀}`. -/
theorem augmentationIdeal_eq_span_of_sub (x₀ : S) :
    augmentationIdeal k S =
      Submodule.span k (Set.range fun y : {y : S // y ≠ x₀} ↦ of k y.val - of k x₀) := by
  have hspan := (augmentationBasis k x₀).span_eq
  have hmap := congrArg (Submodule.map (augmentationIdeal k S).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
  rw [← hmap]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, (augmentationBasis_apply (k := k) x₀ y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨augmentationBasis k x₀ y, ⟨y, rfl⟩, augmentationBasis_apply (k := k) x₀ y⟩

/-- Whenever `S` is nonempty, `augmentationIdeal k S` is a free `k`-module. -/
instance instModuleFreeAugmentationIdeal [hS : Nonempty S] :
    Module.Free k (augmentationIdeal k S) :=
  let ⟨x₀⟩ := hS
  Module.Free.of_basis (augmentationBasis k x₀)

/-- Whenever `S` is finite, `augmentationIdeal k S` is a finitely generated `k`-module. -/
instance instModuleFiniteAugmentationIdeal [Finite S] :
    Module.Finite k (augmentationIdeal k S) := by
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    exact Module.Finite.of_basis (augmentationBasis k x₀)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have : Subsingleton (QuandleRing k S) := by
      refine ⟨fun u v ↦ ?_⟩
      ext x
      exact isEmptyElim x
    infer_instance

/-- For a finite nonempty shelf `S` over a commutative ring `k` with the strong rank condition,
`finrank k (augmentationIdeal k S) + 1 = Fintype.card S`. -/
theorem finrank_augmentationIdeal_add_one [Fintype S] [hS : Nonempty S] [StrongRankCondition k] :
    Module.finrank k (augmentationIdeal k S) + 1 = Fintype.card S := by
  classical
  obtain ⟨x₀⟩ := hS
  rw [Module.finrank_eq_card_basis (augmentationBasis k x₀), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq x₀]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x₀⟩)

/-- For a finite nonempty shelf `S` over a commutative ring `k` with the strong rank condition,
`finrank k (augmentationIdeal k S) = Fintype.card S - 1`. -/
theorem finrank_augmentationIdeal [Fintype S] [Nonempty S] [StrongRankCondition k] :
    Module.finrank k (augmentationIdeal k S) = Fintype.card S - 1 := by
  have h := finrank_augmentationIdeal_add_one (k := k) (S := S)
  omega

end AugmentationBasis

/-! ### Submodule Multiplication and Powers of the Augmentation Ideal -/

section MulSubmodule
variable (k S : Type*) [CommRing k] [Shelf S]

/-- The `k`-bilinear multiplication map on `QuandleRing k S`. -/
noncomputable def mulBilin :
    QuandleRing k S →ₗ[k] QuandleRing k S →ₗ[k] QuandleRing k S :=
  LinearMap.mk₂ k (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm

/-- Definitional unfolding of `QuandleRing.mulBilin`. -/
theorem mulBilin_def :
    mulBilin k S = LinearMap.mk₂ k (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm := by rfl

variable {k S}

/-- Evaluation of `QuandleRing.mulBilin k S` is ring multiplication in `QuandleRing k S`. -/
@[simp, grind =] theorem mulBilin_apply (u v : QuandleRing k S) :
    mulBilin k S u v = u * v := by rfl

/-- Product `M · N` of two `k`-submodules of `QuandleRing k S`, defined as the bilinear image
`Submodule.map₂ (mulBilin k S) M N`. -/
noncomputable def mulSubmodule (M N : Submodule k (QuandleRing k S)) :
    Submodule k (QuandleRing k S) :=
  Submodule.map₂ (mulBilin k S) M N

/-- Definitional unfolding of `QuandleRing.mulSubmodule`. -/
theorem mulSubmodule_def (M N : Submodule k (QuandleRing k S)) :
    mulSubmodule M N = Submodule.map₂ (mulBilin k S) M N := by rfl

/-- If `u ∈ M` and `v ∈ N`, then `u * v ∈ mulSubmodule M N`. -/
theorem mul_mem_mulSubmodule {M N : Submodule k (QuandleRing k S)}
    {u v : QuandleRing k S} (hu : u ∈ M) (hv : v ∈ N) :
    u * v ∈ mulSubmodule M N :=
  Submodule.apply_mem_map₂ (mulBilin k S) hu hv

/-- Universal property of `QuandleRing.mulSubmodule`: `mulSubmodule M N ≤ P` iff every product
`u * v` (`u ∈ M`, `v ∈ N`) lies in `P`. -/
theorem mulSubmodule_le {M N P : Submodule k (QuandleRing k S)} :
    mulSubmodule M N ≤ P ↔ ∀ u ∈ M, ∀ v ∈ N, u * v ∈ P :=
  Submodule.map₂_le

/-- Monotonicity of `QuandleRing.mulSubmodule` in both arguments. -/
theorem mulSubmodule_mono {M₁ M₂ N₁ N₂ : Submodule k (QuandleRing k S)}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    mulSubmodule M₁ N₁ ≤ mulSubmodule M₂ N₂ :=
  Submodule.map₂_le_map₂ hM hN

/-- Product of two spanned submodules equals the span of pairwise products of generators. -/
theorem mulSubmodule_span_span (s t : Set (QuandleRing k S)) :
    mulSubmodule (Submodule.span k s) (Submodule.span k t) =
      Submodule.span k (Set.image2 (· * ·) s t) :=
  Submodule.map₂_span_span k (mulBilin k S) s t

/-- If `M` is closed under right multiplication by elements of `N`, then `mulSubmodule M N ≤ M`. -/
theorem mulSubmodule_le_left_of_right_ideal {M N : Submodule k (QuandleRing k S)}
    (hM : ∀ u ∈ M, ∀ v ∈ N, u * v ∈ M) :
    mulSubmodule M N ≤ M :=
  mulSubmodule_le.mpr hM

/-- If `N` is closed under left multiplication by elements of `M`, then `mulSubmodule M N ≤ N`. -/
theorem mulSubmodule_le_right_of_left_ideal {M N : Submodule k (QuandleRing k S)}
    (hN : ∀ u ∈ M, ∀ v ∈ N, u * v ∈ N) :
    mulSubmodule M N ≤ N :=
  mulSubmodule_le.mpr hN

end MulSubmodule

section AugmentationPow
variable {k S : Type*} [CommRing k] [Shelf S]

/-- Right self-distributivity of basis right multiplication in any shelf ring `QuandleRing k S`:
`(u * v) * of k z = (u * of k z) * (v * of k z)`. -/
theorem mul_mul_of_right_shelf (u v : QuandleRing k S) (z : S) :
    (u * v) * of k z = (u * of k z) * (v * of k z) := by
  induction u using induction_on with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp only [add_mul, ih₁, ih₂]
  | single x a =>
    induction v using induction_on with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp only [mul_add, add_mul, ih₁, ih₂]
    | single y b =>
      simp only [single_eq_smul_of, smul_mul_assoc, mul_smul_comm, of_mul_of, smul_smul]
      rw [Shelf.self_distrib]

/-- Left self-distributivity of basis left multiplication in any medial quandle ring:
`of k z * (u * v) = (of k z * u) * (of k z * v)`. -/
theorem of_mul_mul_left_of_isAbelian {Q : Type*} [Quandle Q] (hmed : Rack.IsAbelian Q)
    (z : Q) (u v : QuandleRing k Q) :
    of k z * (u * v) = (of k z * u) * (of k z * v) := by
  calc
    of k z * (u * v) = (of k z * of k z) * (u * v) := by rw [of_mul_self]
    _ = (of k z * u) * (of k z * v) := mul_medial_of_medial hmed _ _ _ _

variable (k S) in
/-- Left-associated powers `Δ^n` of the augmentation ideal in `QuandleRing k S`:
`Δ^0 = ⊤`, `Δ^1 = augmentationIdeal k S`, and `Δ^{n+2} = Δ^{n+1} · Δ`. -/
noncomputable def augmentationIdealPow : ℕ → Submodule k (QuandleRing k S)
  | 0 => ⊤
  | 1 => augmentationIdeal k S
  | n + 2 => mulSubmodule (augmentationIdealPow (n + 1)) (augmentationIdeal k S)

/-- `augmentationIdealPow k S 0 = ⊤`. -/
@[simp] theorem augmentationIdealPow_zero :
    augmentationIdealPow k S 0 = ⊤ := by rfl

/-- `augmentationIdealPow k S 1 = augmentationIdeal k S`. -/
@[simp] theorem augmentationIdealPow_one :
    augmentationIdealPow k S 1 = augmentationIdeal k S := by rfl

/-- `augmentationIdealPow k S 2 = mulSubmodule (augmentationIdeal k S) (augmentationIdeal k S)`. -/
@[simp] theorem augmentationIdealPow_two :
    augmentationIdealPow k S 2 =
      mulSubmodule (augmentationIdeal k S) (augmentationIdeal k S) := by rfl

/-- Recursive step for `QuandleRing.augmentationIdealPow` at `n + 2`. -/
theorem augmentationIdealPow_succ_succ (n : ℕ) :
    augmentationIdealPow k S (n + 2) =
      mulSubmodule (augmentationIdealPow k S (n + 1)) (augmentationIdeal k S) := by rfl

/-- For every shelf `S` and every `n : ℕ`, `augmentationIdealPow k S n` is closed under right
multiplication by any basis element `of k z`. -/
theorem mul_of_mem_augmentationIdealPow_right :
    ∀ (n : ℕ) {u : QuandleRing k S}, u ∈ augmentationIdealPow k S n → ∀ z : S,
      u * of k z ∈ augmentationIdealPow k S n
  | 0, _, _, _ => trivial
  | 1, _, hu, z => mul_mem_augmentationIdeal_right hu (of k z)
  | n + 2, u, hu, z => by
    let P : Submodule k (QuandleRing k S) :=
      (augmentationIdealPow k S (n + 2)).comap (LinearMap.mulRight k (of k z))
    suffices hle : augmentationIdealPow k S (n + 2) ≤ P from hle hu
    rw [augmentationIdealPow_succ_succ, mulSubmodule_le]
    intro a ha b hb
    change (a * b) * of k z ∈ augmentationIdealPow k S (n + 2)
    rw [mul_mul_of_right_shelf]
    exact mul_mem_mulSubmodule
      (mul_of_mem_augmentationIdealPow_right (n + 1) ha z)
      (mul_mem_augmentationIdeal_right hb (of k z))

/-- For every shelf `S` and every `n : ℕ`, `augmentationIdealPow k S n` is closed under right
multiplication by any `w : QuandleRing k S`. -/
theorem mul_mem_augmentationIdealPow_right (n : ℕ) {u : QuandleRing k S}
    (hu : u ∈ augmentationIdealPow k S n) (w : QuandleRing k S) :
    u * w ∈ augmentationIdealPow k S n := by
  induction w using induction_on with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ =>
    rw [mul_add]
    exact (augmentationIdealPow k S n).add_mem ih₁ ih₂
  | single z r =>
    rw [single_eq_smul_of, mul_smul_comm]
    exact (augmentationIdealPow k S n).smul_mem r (mul_of_mem_augmentationIdealPow_right n hu z)

/-- The augmentation ideal powers form a descending chain:
`augmentationIdealPow k S (n + 1) ≤ augmentationIdealPow k S n`. -/
theorem augmentationIdealPow_succ_le :
    ∀ n : ℕ, augmentationIdealPow k S (n + 1) ≤ augmentationIdealPow k S n
  | 0 => le_top
  | n + 1 => by
    rw [augmentationIdealPow_succ_succ]
    exact mulSubmodule_le_left_of_right_ideal fun u hu v _ ↦
      mul_mem_augmentationIdealPow_right (n + 1) hu v

/-- Antitonicity of augmentation ideal powers: `m ≤ n → Δ^n ≤ Δ^m`. -/
theorem augmentationIdealPow_antitone :
    Antitone (augmentationIdealPow k S) :=
  antitone_nat_of_succ_le augmentationIdealPow_succ_le

/-- For any medial quandle `Q`, every power `augmentationIdealPow k Q n` is closed under left
multiplication by any basis element `of k z`. -/
theorem of_mul_mem_augmentationIdealPow_left_of_isAbelian {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) :
    ∀ (n : ℕ) {u : QuandleRing k Q}, u ∈ augmentationIdealPow k Q n → ∀ z : Q,
      of k z * u ∈ augmentationIdealPow k Q n
  | 0, _, _, _ => trivial
  | 1, _, hu, z => mul_mem_augmentationIdeal_left hu (of k z)
  | n + 2, u, hu, z => by
    let P : Submodule k (QuandleRing k Q) :=
      (augmentationIdealPow k Q (n + 2)).comap (LinearMap.mulLeft k (of k z))
    suffices hle : augmentationIdealPow k Q (n + 2) ≤ P from hle hu
    rw [augmentationIdealPow_succ_succ, mulSubmodule_le]
    intro a ha b hb
    change of k z * (a * b) ∈ augmentationIdealPow k Q (n + 2)
    rw [of_mul_mul_left_of_isAbelian hmed z a b]
    exact mul_mem_mulSubmodule
      (of_mul_mem_augmentationIdealPow_left_of_isAbelian hmed (n + 1) ha z)
      (mul_mem_augmentationIdeal_left hb (of k z))

/-- For any medial quandle `Q`, every power `augmentationIdealPow k Q n` is closed under left
multiplication by any `w : QuandleRing k Q`. -/
theorem mul_mem_augmentationIdealPow_left_of_isAbelian {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) (n : ℕ) {u : QuandleRing k Q}
    (hu : u ∈ augmentationIdealPow k Q n) (w : QuandleRing k Q) :
    w * u ∈ augmentationIdealPow k Q n := by
  induction w using induction_on with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ =>
    rw [add_mul]
    exact (augmentationIdealPow k Q n).add_mem ih₁ ih₂
  | single z r =>
    rw [single_eq_smul_of, smul_mul_assoc]
    exact (augmentationIdealPow k Q n).smul_mem r
      (of_mul_mem_augmentationIdealPow_left_of_isAbelian hmed n hu z)

variable (k) in
/-- For a medial quandle `Q`, `augmentationIdealPow k Q n` bundled as a `TwoSidedIdeal`. -/
noncomputable def augmentationIdealPowTwoSided {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) (n : ℕ) : TwoSidedIdeal (QuandleRing k Q) :=
  TwoSidedIdeal.mk' (augmentationIdealPow k Q n : Set (QuandleRing k Q))
    (augmentationIdealPow k Q n).zero_mem
    (fun hx hy ↦ (augmentationIdealPow k Q n).add_mem hx hy)
    (fun hx ↦ (augmentationIdealPow k Q n).neg_mem hx)
    (fun hy ↦ mul_mem_augmentationIdealPow_left_of_isAbelian hmed n hy _)
    (fun hx ↦ mul_mem_augmentationIdealPow_right n hx _)

/-- Membership in `augmentationIdealPowTwoSided k hmed n` coincides with membership in
`augmentationIdealPow k Q n`. -/
@[simp, grind =] theorem mem_augmentationIdealPowTwoSided_iff {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) (n : ℕ) {u : QuandleRing k Q} :
    u ∈ augmentationIdealPowTwoSided k hmed n ↔ u ∈ augmentationIdealPow k Q n :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ u

private lemma coe_twoSidedIdeal_mul_augmentationTwoSidedIdeal {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) (n : ℕ) (I : TwoSidedIdeal (QuandleRing k Q))
    (hI : (I : Set (QuandleRing k Q)) =
      (augmentationIdealPow k Q (n + 1) : Set (QuandleRing k Q))) :
    ((I * augmentationTwoSidedIdeal k Q : TwoSidedIdeal (QuandleRing k Q)) :
      Set (QuandleRing k Q)) =
      (augmentationIdealPow k Q (n + 2) : Set (QuandleRing k Q)) := by
  let J : TwoSidedIdeal (QuandleRing k Q) := I * augmentationTwoSidedIdeal k Q
  have hmemI : ∀ u : QuandleRing k Q, u ∈ I ↔ u ∈ augmentationIdealPow k Q (n + 1) := fun u ↦ by
    change u ∈ (I : Set (QuandleRing k Q)) ↔ u ∈ (augmentationIdealPow k Q (n + 1) : Set _)
    rw [hI]
  have hsmulJ : ∀ (r : k) {u : QuandleRing k Q}, u ∈ J → r • u ∈ J := by
    let M : TwoSidedIdeal (QuandleRing k Q) :=
      TwoSidedIdeal.mk' {u : QuandleRing k Q | ∀ r : k, r • u ∈ J}
        (fun r ↦ by rw [smul_zero]; exact J.zero_mem)
        (fun hx hy r ↦ by rw [smul_add]; exact J.add_mem (hx r) (hy r))
        (fun hx r ↦ by rw [smul_neg]; exact J.neg_mem (hx r))
        (fun {w u} hu r ↦ by rw [← mul_smul_comm]; exact J.mul_mem_left w (r • u) (hu r))
        (fun {u w} hu r ↦ by rw [← smul_mul_assoc]; exact J.mul_mem_right (r • u) w (hu r))
    have hJM : J ≤ M := by
      rw [TwoSidedIdeal.mul_le]
      intro a ha b hb
      rw [TwoSidedIdeal.mem_mk']
      intro r
      rw [← mul_smul_comm]
      have hrb : r • b ∈ augmentationTwoSidedIdeal k Q := by
        rw [mem_augmentationTwoSidedIdeal_iff_mem_augmentationIdeal] at hb ⊢
        exact (augmentationIdeal k Q).smul_mem r hb
      exact TwoSidedIdeal.mul_mem_mul ha hrb
    intro r u hu
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ u).mp (hJM hu) r
  let Jsub : Submodule k (QuandleRing k Q) :=
    { carrier := (J : Set (QuandleRing k Q))
      zero_mem' := J.zero_mem
      add_mem' := fun hx hy ↦ J.add_mem hx hy
      smul_mem' := fun r _ hx ↦ hsmulJ r hx }
  ext u
  constructor
  · intro hu
    have hle : J ≤ augmentationIdealPowTwoSided k hmed (n + 2) := by
      rw [TwoSidedIdeal.mul_le]
      intro a ha b hb
      rw [mem_augmentationIdealPowTwoSided_iff, augmentationIdealPow_succ_succ]
      exact mul_mem_mulSubmodule ((hmemI a).mp ha)
        (mem_augmentationTwoSidedIdeal_iff_mem_augmentationIdeal.mp hb)
    exact (mem_augmentationIdealPowTwoSided_iff hmed (n + 2)).mp (hle hu)
  · intro hu
    have hle : augmentationIdealPow k Q (n + 2) ≤ Jsub := by
      rw [augmentationIdealPow_succ_succ, mulSubmodule_le]
      intro a ha b hb
      exact TwoSidedIdeal.mul_mem_mul ((hmemI a).mpr ha)
        (mem_augmentationTwoSidedIdeal_iff_mem_augmentationIdeal.mpr hb)
    exact hle hu

/-- For any medial quandle `Q`, the two-sided ideal square `Δ * Δ` coincides set-theoretically
with `augmentationIdealPow k Q 2`. -/
theorem coe_augmentationTwoSidedIdeal_mul_self {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) :
    ((augmentationTwoSidedIdeal k Q * augmentationTwoSidedIdeal k Q :
      TwoSidedIdeal (QuandleRing k Q)) : Set (QuandleRing k Q)) =
      (augmentationIdealPow k Q 2 : Set (QuandleRing k Q)) := by
  refine coe_twoSidedIdeal_mul_augmentationTwoSidedIdeal hmed 0 (augmentationTwoSidedIdeal k Q) ?_
  ext u
  exact mem_augmentationTwoSidedIdeal_iff_mem_augmentationIdeal

/-- For any medial quandle `Q`, the left-associated two-sided ideal cube `(Δ * Δ) * Δ` coincides
set-theoretically with `augmentationIdealPow k Q 3`. -/
theorem coe_augmentationTwoSidedIdeal_mul_self_mul {Q : Type*} [Quandle Q]
    (hmed : Rack.IsAbelian Q) :
    (((augmentationTwoSidedIdeal k Q * augmentationTwoSidedIdeal k Q) *
      augmentationTwoSidedIdeal k Q : TwoSidedIdeal (QuandleRing k Q)) :
        Set (QuandleRing k Q)) =
      (augmentationIdealPow k Q 3 : Set (QuandleRing k Q)) :=
  coe_twoSidedIdeal_mul_augmentationTwoSidedIdeal hmed 1
    (augmentationTwoSidedIdeal k Q * augmentationTwoSidedIdeal k Q)
    (coe_augmentationTwoSidedIdeal_mul_self hmed)

end AugmentationPow

/-! ### Consecutive Quotients -/

section Quotients
variable (k S : Type*) [CommRing k] [Shelf S]

/-- The `n`-th consecutive quotient `Δ^n / Δ^{n+1}` of the augmentation ideal filtration on
`QuandleRing k S`. -/
abbrev augmentationIdealQuotient (n : ℕ) : Type _ :=
  augmentationIdealPow k S n ⧸
    (augmentationIdealPow k S (n + 1)).comap (augmentationIdealPow k S n).subtype

/-- Definitional unfolding of `QuandleRing.augmentationIdealQuotient`. -/
theorem augmentationIdealQuotient_def (n : ℕ) :
    augmentationIdealQuotient k S n =
      (augmentationIdealPow k S n ⧸
        (augmentationIdealPow k S (n + 1)).comap (augmentationIdealPow k S n).subtype) := by rfl

/-- Additive commutative group structure on `QuandleRing.augmentationIdealQuotient k S n`. -/
noncomputable instance instAddCommGroupAugmentationIdealQuotient (n : ℕ) :
    AddCommGroup (augmentationIdealQuotient k S n) :=
  inferInstance

/-- `k`-module structure on `QuandleRing.augmentationIdealQuotient k S n`. -/
noncomputable instance instModuleAugmentationIdealQuotient (n : ℕ) :
    Module k (augmentationIdealQuotient k S n) :=
  inferInstance

/-- Canonical quotient projection `Δ^n →ₗ[k] Δ^n / Δ^{n+1}`. -/
noncomputable def augmentationIdealQuotientMk (n : ℕ) :
    augmentationIdealPow k S n →ₗ[k] augmentationIdealQuotient k S n :=
  Submodule.mkQ ((augmentationIdealPow k S (n + 1)).comap (augmentationIdealPow k S n).subtype)

/-- The quotient projection `QuandleRing.augmentationIdealQuotientMk k S n` is surjective. -/
theorem surjective_augmentationIdealQuotientMk (n : ℕ) :
    Function.Surjective (augmentationIdealQuotientMk k S n) :=
  Submodule.mkQ_surjective _

variable {k S}

/-- An element `u ∈ Δ^n` maps to `0` in `Δ^n / Δ^{n+1}` iff `u.1 ∈ Δ^{n+1}`. -/
@[simp, grind =] theorem augmentationIdealQuotientMk_eq_zero_iff (n : ℕ)
    (u : augmentationIdealPow k S n) :
    augmentationIdealQuotientMk k S n u = 0 ↔ u.val ∈ augmentationIdealPow k S (n + 1) := by
  rw [augmentationIdealQuotientMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

end Quotients

/-! ### Concrete Witnesses -/

section Witnesses

-- On the two-element trivial quandle `Shelf.Trivial Bool` over `ℤ`, the square of the
-- augmentation ideal vanishes (`Δ^2 = ⊥`), the consecutive quotient `Δ^2 / Δ^3` is trivial, and
-- `Δ^1` has rank `1`.
private theorem witness_augmentationIdeal_trivial_bool :
    augmentationIdealPow ℤ (Shelf.Trivial Bool) 2 = ⊥ ∧
    Subsingleton (augmentationIdealQuotient ℤ (Shelf.Trivial Bool) 2) ∧
    Module.finrank ℤ (augmentationIdeal ℤ (Shelf.Trivial Bool)) = 1 := by
  have hpow2 : augmentationIdealPow ℤ (Shelf.Trivial Bool) 2 = ⊥ := by
    rw [augmentationIdealPow_two, eq_bot_iff, mulSubmodule_le]
    intro u _ v hv
    rw [Submodule.mem_bot, mul_eq_augmentation_smul (Shelf.Trivial.isTrivial Bool) u v,
      mem_augmentationIdeal_iff.mp hv, zero_smul]
  refine ⟨hpow2, ?_, ?_⟩
  · refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_augmentationIdealQuotientMk ℤ (Shelf.Trivial Bool) 2 a
    obtain ⟨y, rfl⟩ := surjective_augmentationIdealQuotientMk ℤ (Shelf.Trivial Bool) 2 b
    have hx : x = 0 := Subtype.ext (by simpa [hpow2] using x.property)
    have hy : y = 0 := Subtype.ext (by simpa [hpow2] using y.property)
    rw [hx, hy]
  · rw [finrank_augmentationIdeal]
    have hcard : Fintype.card (Shelf.Trivial Bool) = 2 := by
      rw [Fintype.card_congr (Shelf.Trivial.equiv Bool), Fintype.card_bool]
    omega

-- On the dihedral quandle `Quandle.Dihedral 3` over `ℤ`, the augmentation ideal has rank `2`
-- and its square `Δ^2` is nonzero.
private theorem witness_augmentationIdeal_dihedral_three :
    Module.finrank ℤ (augmentationIdeal ℤ (Quandle.Dihedral 3)) = 2 ∧
    augmentationIdealPow ℤ (Quandle.Dihedral 3) 2 ≠ ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [finrank_augmentationIdeal]
    have hcard : Fintype.card (Quandle.Dihedral 3) = 3 := by
      rw [Fintype.card_congr (Quandle.Dihedral.equivZMod 3), ZMod.card]
    omega
  · intro hbot
    let x0 : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 0
    let x1 : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 1
    let x2 : Quandle.Dihedral 3 := Quandle.Dihedral.ofZMod 2
    have hmem : (of ℤ x1 - of ℤ x0) * (of ℤ x1 - of ℤ x0) ∈
        augmentationIdealPow ℤ (Quandle.Dihedral 3) 2 :=
      mul_mem_mulSubmodule (of_sub_of_mem_augmentationIdeal x1 x0)
        (of_sub_of_mem_augmentationIdeal x1 x0)
    rw [hbot, Submodule.mem_bot] at hmem
    have hact10 : x1 ◃ x0 = x2 := Quandle.Dihedral.ext (by decide)
    have hact01 : x0 ◃ x1 = x2 := Quandle.Dihedral.ext (by decide)
    have hprod : (of ℤ x1 - of ℤ x0) * (of ℤ x1 - of ℤ x0) =
        of ℤ x1 - (2 : ℤ) • of ℤ x2 + of ℤ x0 := by
      rw [sub_mul, mul_sub, mul_sub, of_mul_self, of_mul_self, of_mul_of, of_mul_of,
        hact10, hact01]
      abel
    rw [hprod] at hmem
    have hc := congrArg (fun w ↦ coeff w x2) hmem
    have h12 : x1 ≠ x2 := fun h ↦ absurd (congrArg Quandle.Dihedral.toZMod h) (by decide)
    have h02 : x0 ≠ x2 := fun h ↦ absurd (congrArg Quandle.Dihedral.toZMod h) (by decide)
    simp only [coeff_add, coeff_sub, coeff_smul, coeff_zero, coeff_of_self,
      coeff_of_of_ne h12, coeff_of_of_ne h02] at hc
    omega

end Witnesses

end QuandleRing

end PaperLib
