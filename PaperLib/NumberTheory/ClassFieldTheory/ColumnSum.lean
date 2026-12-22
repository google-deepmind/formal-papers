module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule

/-!
# Cocycle Column Sums and the Degree Minus-Two Tate Cup-Product Formula

This module develops the column-sum calculus of inhomogeneous `2`-cocycles of finite groups,
descends column sums modulo norms to an additive homomorphism on `H²(G, A)`, proves the degree
`-2` Tate cup-product column-sum formula via dimension shifting along the augmentation and
splitting-module short exact sequences, and deduces the column-sum evaluation formula for
Nakayama's degree `-2` isomorphism in any class formation together with `[Nontrivial]` positive and
negative witnesses at the real archimedean place of `ℚ`.

## Main declarations

* `groupCohomology.cocycleColumnSum`: column sum `∑ γ : G, f (γ, g)` of a two-cochain `f` at `g`.
* `groupCohomology.cocycleColumnSumInvariant`: the column sum of a `2`-cocycle `c : cocycles₂ A`,
  bundled in the invariant submodule `A.ρ.invariants`.
* `groupCohomology.cocycleColumnSumAbelianizationHom`: the additive homomorphism from
  `Additive (Abelianization G)` to the norm quotient induced by `cocycleColumnSumInvariant`.
* `groupCohomology.columnSumHom`: the descended additive homomorphism from `H2 A` to homomorphisms
  from `Additive (Abelianization G)` into `A.ρ.invariants ⧸ (range A.ρ.norm)`.
* `groupCohomology.cup_neg_two_eq_H0π_cocycleColumnSum` and
  `groupCohomology.H0IsoNormQuotient_cup_neg_two`: the degree `-2` Tate cup product of the
  Artin–Tate sign-normalized class of `Abelianization.of g` with `H2π A c` equals the class of
  `cocycleColumnSumInvariant A c g`.
* `TauCeti.ClassFieldTheory.ClassFormation.nakayamaNegTwo_of_eq_cocycleColumnSum`: Nakayama's
  degree `-2` isomorphism evaluates on `Abelianization.of g` to the norm-quotient class of the
  column sum of any `2`-cocycle representing `cf.fundamentalClass L`.
* `TauCeti.ClassFieldTheory.ClassFormation.nakayamaNegTwo_eq_columnSumHom` and
  `TauCeti.ClassFieldTheory.ClassFormation.columnSumHom_fundamentalClass_ne_zero`: compatibility of
  `cf.nakayamaNegTwo L` with `groupCohomology.columnSumHom` on `cf.fundamentalClass L` and
  nonvanishing whenever `Abelianization L.Gal` is nontrivial.
* `TauCeti.ClassFieldTheory.columnSumHom_realLayer_fundamentalClass_ne_zero` and
  `TauCeti.ClassFieldTheory.columnSumHom_realLayer_zero`: domain-authentic `[Nontrivial]` positive
  and negative witnesses for `groupCohomology.columnSumHom` on the quadratic real layer over
  `ℚ_∞ = ℝ`.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory Rep NumberField

namespace groupCohomology

section ColumnSum

variable {G : Type*} [Fintype G]

/-- The **column sum** `S_f(g) = ∑ γ : G, f (γ, g)` of a two-cochain `f : G × G → M` on a finite
type `G` at `g : G`, valued in an additive commutative monoid `M`. -/
def cocycleColumnSum {M : Type*} [AddCommMonoid M] (f : G × G → M) (g : G) : M := ∑ γ : G, f (γ, g)

/-- Unfolded function-level formula for `cocycleColumnSum`. -/
theorem cocycleColumnSum_def {M : Type*} [AddCommMonoid M] (f : G × G → M) :
    cocycleColumnSum f = fun g ↦ ∑ γ : G, f (γ, g) := (rfl)

/-- Pointwise evaluation formula for `cocycleColumnSum`. -/
@[simp low, grind =]
theorem cocycleColumnSum_apply {M : Type*} [AddCommMonoid M] (f : G × G → M) (g : G) :
    cocycleColumnSum f g = ∑ γ : G, f (γ, g) := (rfl)

/-- The column sum of the zero two-cochain is zero. -/
@[simp, grind =]
theorem cocycleColumnSum_zero {M : Type*} [AddCommMonoid M] (g : G) :
    cocycleColumnSum (0 : G × G → M) g = 0 := by simp [cocycleColumnSum]

/-- Column summation is additive in the two-cochain. -/
@[simp, grind =]
theorem cocycleColumnSum_add {M : Type*} [AddCommMonoid M] (f₁ f₂ : G × G → M) (g : G) :
    cocycleColumnSum (f₁ + f₂) g = cocycleColumnSum f₁ g + cocycleColumnSum f₂ g := by
  simp [cocycleColumnSum, Finset.sum_add_distrib]

/-- Column summation commutes with negation of two-cochains. -/
@[simp, grind =]
theorem cocycleColumnSum_neg {M : Type*} [AddCommGroup M] (f : G × G → M) (g : G) :
    cocycleColumnSum (-f) g = -cocycleColumnSum f g := by simp [cocycleColumnSum]

/-- Column summation commutes with subtraction of two-cochains. -/
@[simp, grind =]
theorem cocycleColumnSum_sub {M : Type*} [AddCommGroup M] (f₁ f₂ : G × G → M) (g : G) :
    cocycleColumnSum (f₁ - f₂) g = cocycleColumnSum f₁ g - cocycleColumnSum f₂ g := by
  simp [cocycleColumnSum, Finset.sum_sub_distrib]

/-- Column summation commutes with scalar multiplication of two-cochains. -/
@[simp, grind =]
theorem cocycleColumnSum_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (r : R) (f : G × G → M) (g : G) :
    cocycleColumnSum (r • f) g = r • cocycleColumnSum f g := by
  simp [cocycleColumnSum, Finset.smul_sum]

end ColumnSum

section CocycleProps

universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (A : Rep.{u, u, u} k G)

/-- Every column sum `cocycleColumnSum c g` of an inhomogeneous `2`-cocycle `c : cocycles₂ A`
belongs to the invariant submodule `A.ρ.invariants`. -/
theorem cocycleColumnSum_mem_invariants (c : cocycles₂ A) (g : G) :
    cocycleColumnSum c g ∈ A.ρ.invariants := by
  rw [Representation.mem_invariants]; intro σ
  have hcoc (γ : G) : A.ρ σ (c (γ, g)) = c (σ * γ, g) - c (σ, γ * g) + c (σ, γ) := by
    linear_combination (norm := abel) (mem_cocycles₂_def c).mp c.property σ γ g
  simp only [cocycleColumnSum_apply, map_sum, hcoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (Equiv.mulLeft σ) (fun γ ↦ c (σ * γ, g)) (fun γ ↦ c (γ, g)) (fun _ ↦ rfl),
    Fintype.sum_equiv (Equiv.mulRight g) (fun γ ↦ c (σ, γ * g)) (fun γ ↦ c (σ, γ)) (fun _ ↦ rfl)]
  abel

/-- The column sum of an inhomogeneous `2`-cocycle `c : cocycles₂ A` at `g : G`, bundled in the
`G`-invariant submodule `A.ρ.invariants`. -/
def cocycleColumnSumInvariant (c : cocycles₂ A) (g : G) : A.ρ.invariants :=
  ⟨cocycleColumnSum c g, cocycleColumnSum_mem_invariants A c g⟩

/-- Unfolded subtype formula for `cocycleColumnSumInvariant`. -/
theorem cocycleColumnSumInvariant_def (c : cocycles₂ A) (g : G) :
    cocycleColumnSumInvariant A c g =
      ⟨cocycleColumnSum c g, cocycleColumnSum_mem_invariants A c g⟩ :=
  (rfl)

/-- Coercion of `cocycleColumnSumInvariant A c g` to `A` recovers `cocycleColumnSum c g`. -/
@[simp, grind =]
theorem coe_cocycleColumnSumInvariant (c : cocycles₂ A) (g : G) :
    (cocycleColumnSumInvariant A c g : A) = cocycleColumnSum c g := (rfl)

/-- The column sum of an inhomogeneous `2`-coboundary `d₁₂ A φ` at `g` equals `A.ρ.norm (φ g)`. -/
@[simp, grind =]
theorem cocycleColumnSum_d₁₂ (φ : G → A) (g : G) :
    (dsimp% only (cocycleColumnSum (d₁₂ A φ) g)) = A.ρ.norm (φ g) := by
  simp only [cocycleColumnSum_apply, d₁₂_hom_apply, Representation.norm, LinearMap.sum_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (Equiv.mulRight g) (fun γ ↦ φ (γ * g)) φ (fun _ ↦ rfl)]; abel

/-- Two inhomogeneous `2`-cocycles with the same cohomology class in `H2 A` have equal column-sum
classes in the norm quotient `A.ρ.invariants ⧸ (LinearMap.range A.ρ.norm).submoduleOf _`. -/
theorem normQuotient_cocycleColumnSum_eq_of_H2π_eq {c c' : cocycles₂ A}
    (h : H2π A c = H2π A c') (g : G) :
    Submodule.Quotient.mk (p := (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants)
        (cocycleColumnSumInvariant A c g) =
      Submodule.Quotient.mk (cocycleColumnSumInvariant A c' g) := by
  rw [Submodule.Quotient.eq]; obtain ⟨φ, hφ⟩ := (H2π_eq_iff c c').mp h
  refine ⟨φ g, ?_⟩; change A.ρ.norm (φ g) = cocycleColumnSum c g - cocycleColumnSum c' g
  rw [← cocycleColumnSum_d₁₂ A φ g, hφ]; exact cocycleColumnSum_sub (c : G × G → A) c' g

/-- Multiplicativity defect of column sums modulo norms: for every `2`-cocycle `c : cocycles₂ A`
and `g, h : G`,
`cocycleColumnSum c (g * h) - cocycleColumnSum c g - cocycleColumnSum c h = -A.ρ.norm (c (g, h))`.
-/
theorem cocycleColumnSum_mul_sub (c : cocycles₂ A) (g h : G) :
    cocycleColumnSum c (g * h) - cocycleColumnSum c g - cocycleColumnSum c h =
      -A.ρ.norm (c (g, h)) := by
  have hcoc (γ : G) : c (γ, g * h) - c (γ, g) - c (γ * g, h) = -A.ρ γ (c (g, h)) := by
    linear_combination (norm := abel) (mem_cocycles₂_def c).mp c.property γ g h
  rw [cocycleColumnSum_apply, cocycleColumnSum_apply, cocycleColumnSum_apply,
    ← Fintype.sum_equiv (Equiv.mulRight g) (fun γ ↦ c (γ * g, h)) (fun γ ↦ c (γ, h)) (fun _ ↦ rfl),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [hcoc, Finset.sum_neg_distrib, Representation.norm, LinearMap.sum_apply]

/-- Sending `g ∈ G` to the norm-quotient class of `cocycleColumnSumInvariant A c g` induces an
additive homomorphism out of `Additive (Abelianization G)`. -/
def cocycleColumnSumAbelianizationHom (c : cocycles₂ A) :
    Additive (Group.Abelianization G) →+
      (A.ρ.invariants ⧸ (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants) :=
  AddMonoidHom.toMultiplicativeRight.symm <| Group.Abelianization.lift
    { toFun g := Multiplicative.ofAdd <|
        Submodule.Quotient.mk (p := (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants)
          (cocycleColumnSumInvariant A c g)
      map_one' := by
        rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]; refine ⟨c (1, 1), ?_⟩
        change A.ρ.norm (c (1, 1)) = cocycleColumnSum c 1
        rw [Representation.norm, LinearMap.sum_apply, cocycleColumnSum_apply]
        exact Finset.sum_congr rfl fun γ _ ↦ (cocycles₂_map_one_snd c γ).symm
      map_mul' g h := by
        rw [← ofAdd_add, ← Submodule.Quotient.mk_add]; congr 1; rw [Submodule.Quotient.eq]
        refine ⟨-c (g, h), ?_⟩
        change A.ρ.norm (-c (g, h)) =
          cocycleColumnSum c (g * h) - (cocycleColumnSum c g + cocycleColumnSum c h)
        rw [map_neg, ← cocycleColumnSum_mul_sub, sub_sub] }

/-- `cocycleColumnSumAbelianizationHom` sends `Abelianization.of g` to the norm-quotient class of
`cocycleColumnSumInvariant A c g`. -/
@[simp, grind =]
theorem cocycleColumnSumAbelianizationHom_of (c : cocycles₂ A) (g : G) :
    cocycleColumnSumAbelianizationHom A c (Additive.ofMul (Group.Abelianization.of g)) =
      Submodule.Quotient.mk (cocycleColumnSumInvariant A c g) := (rfl)

/-- Unfolded characterization of `cocycleColumnSumAbelianizationHom` on `Abelianization.of g`. -/
theorem cocycleColumnSumAbelianizationHom_def (c : cocycles₂ A) :
    (cocycleColumnSumAbelianizationHom A c).toMultiplicativeRight.comp Group.Abelianization.of =
      { toFun g := Multiplicative.ofAdd <|
          Submodule.Quotient.mk (p := (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants)
            (cocycleColumnSumInvariant A c g)
        map_one' := by
          rw [← cocycleColumnSumAbelianizationHom_of, map_one, ofMul_one, map_zero, ofAdd_zero]
        map_mul' g h := by
          simp only [← cocycleColumnSumAbelianizationHom_of, map_mul, ofMul_mul, map_add,
            ofAdd_add] } := by
  ext g; rfl

/-- The **column-sum homomorphism** sending a second cohomology class `u : H2 A` to its induced
additive homomorphism `Additive (Abelianization G) →+ A.ρ.invariants ⧸ range A.ρ.norm`. -/
def columnSumHom :
    H2 A →+ (Additive (Group.Abelianization G) →+
      (A.ρ.invariants ⧸ (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants)) where
  toFun u := cocycleColumnSumAbelianizationHom A (Rep.h2Representative A u)
  map_zero' := AddMonoidHom.ext fun x ↦ by
    obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
    have h0 : H2π A (Rep.h2Representative A 0) = H2π A 0 := by
      rw [Rep.H2π_h2Representative, map_zero]
    refine (normQuotient_cocycleColumnSum_eq_of_H2π_eq A h0 g).trans ?_
    rw [AddMonoidHom.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by change A.ρ.norm 0 = ∑ _ : G, (0 : A); simp⟩
  map_add' u₁ u₂ := AddMonoidHom.ext fun x ↦ by
    obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
    simp only [cocycleColumnSumAbelianizationHom_of, AddMonoidHom.add_apply,
      ← Submodule.Quotient.mk_add]
    have hadd : H2π A (Rep.h2Representative A (u₁ + u₂)) =
        H2π A (Rep.h2Representative A u₁ + Rep.h2Representative A u₂) := by
      rw [Rep.H2π_h2Representative, map_add, Rep.H2π_h2Representative, Rep.H2π_h2Representative]
    exact (normQuotient_cocycleColumnSum_eq_of_H2π_eq A hadd g).trans
      (congrArg Submodule.Quotient.mk (Subtype.ext
        (cocycleColumnSum_add (Rep.h2Representative A u₁ : G × G → A) _ g)))

/-- Unfolded formula for `columnSumHom` in terms of `Rep.h2Representative`. -/
theorem columnSumHom_def (u : H2 A) :
    columnSumHom A u = cocycleColumnSumAbelianizationHom A (Rep.h2Representative A u) := (rfl)

/-- Evaluating `columnSumHom` on the cohomology class `H2π A c` and `Abelianization.of g` yields
the norm-quotient class of `cocycleColumnSumInvariant A c g`. -/
@[simp, grind =]
theorem columnSumHom_H2π_of (c : cocycles₂ A) (g : G) :
    columnSumHom A (H2π A c) (Additive.ofMul (Group.Abelianization.of g)) =
      Submodule.Quotient.mk (cocycleColumnSumInvariant A c g) :=
  normQuotient_cocycleColumnSum_eq_of_H2π_eq A (Rep.H2π_h2Representative A (H2π A c)) g

end CocycleProps

section CupNegTwo

open TauCeti.TateCohomology

private abbrev augSES (G : Type) [Group G] : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (augmentationι ℤ G) (augmentation ℤ G) (augmentationι_comp_augmentation ℤ G)

private lemma shortExact_augSES {G : Type} [Group G] : (augSES G).ShortExact := by
  simpa only [augmentationSES_def] using augmentationSES_shortExact ℤ G

private abbrev splitSES {G : Type} [Group G] (A : Rep ℤ G) (u : groupCohomology A 2) :
    ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (splittingModuleIncl A u) (splittingModuleProj A u)
    (splittingModuleIncl_comp_splittingModuleProj A u)

private lemma shortExact_splitSES {G : Type} [Group G] (A : Rep ℤ G) (u : groupCohomology A 2) :
    (splitSES A u).ShortExact := by
  simpa only [splittingModuleSES_def] using splittingModuleSES_shortExact A u

private lemma aug_cocycle_mem {G : Type} [Group G] :
    (fun g : G ↦ TauCeti.AugmentationIdeal.singleSub ℤ G 1 g) ∈
      cocycles₁ (augmentationIdeal ℤ G) := by
  rw [mem_cocycles₁_def]; intro g h; rw [TauCeti.AugmentationIdeal.ρ_singleSub]; abel

-- `Rep.splittingModuleCochain` in `TauCeti` has a non-exposed body under the `module` system and
-- no exported projection lemma `splittingModuleProj A u (splittingModuleCochain A u g) = ...`, so
-- we define the explicit lift locally via `splittingModuleMk`.
private def explicitSplittingCochain {k G : Type} [CommRing k] [Group G] (A : Rep k G)
    (u : groupCohomology A 2) (g : G) : splittingModule A u :=
  splittingModuleMk A u (TauCeti.AugmentationIdeal.singleSub k G 1 g)
    (A.ρ g (h2Representative A u (1, 1)))

private lemma explicitSplittingCochain_coboundary {k G : Type} [CommRing k] [Group G]
    (A : Rep k G) (u : groupCohomology A 2) (g h : G) :
    (splittingModule A u).ρ g (explicitSplittingCochain A u h) -
      explicitSplittingCochain A u (g * h) + explicitSplittingCochain A u g =
      splittingModuleIncl A u (h2Representative A u (g, h)) := by
  apply (splittingModuleEquiv A u).injective
  simp only [map_add, map_sub, splittingModuleEquiv_ρ_apply, explicitSplittingCochain,
    splittingModuleEquiv_mk, splittingModuleEquiv_incl_apply]
  refine Prod.ext (by
    rw [Prod.fst_add, Prod.fst_sub, TauCeti.AugmentationIdeal.ρ_singleSub]; abel_nf; simp) ?_
  simp only [Prod.snd_sub, Prod.snd_add, map_mul, mul_apply_eq_comp, add_sub_cancel_left,
    splittingTwist_apply]
  rw [TauCeti.AugmentationIdeal.ι_singleSub]
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]
  have h0 (x : G) : (0 : k) • h2Representative A u (g, x) = 0 := zero_smul _ _
  rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _),
    Finsupp.sum_single_index (h0 h), Finsupp.sum_single_index (h0 1),
    one_smul, one_smul, cocycles₂_map_one_snd (h2Representative A u) g]
  abel

variable {G : Type} [Group G] [Fintype G]

private lemma tate_δ_leftUnitor {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) (n : ℤ)
    (x : tateCohomology (Rep.trivial ℤ G ℤ ⊗ S.X₃) n) :
    (tateCohomologyFunctor (n + 1)).map (λ_ S.X₁).hom
      (_root_.TateCohomology.δ (shortExact_map_tensorLeft_of_flat hS (Rep.trivial ℤ G ℤ)) n x) =
    _root_.TateCohomology.δ hS n ((tateCohomologyFunctor n).map (λ_ S.X₃).hom x) :=
  ConcreteCategory.congr_hom (_root_.TateCohomology.δ_naturality
    (shortExact_map_tensorLeft_of_flat hS _) hS
    { τ₁ := (λ_ S.X₁).hom, τ₂ := (λ_ S.X₂).hom, τ₃ := (λ_ S.X₃).hom
      comm₁₂ := (MonoidalCategory.leftUnitor_naturality S.f).symm
      comm₂₃ := (MonoidalCategory.leftUnitor_naturality S.g).symm } n) x

private lemma singleSub_mem_ker_norm (g : G) :
    TauCeti.AugmentationIdeal.singleSub ℤ G 1 g ∈
      LinearMap.ker (augmentationIdeal ℤ G).ρ.norm := by
  rw [LinearMap.mem_ker]; apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ G
  rw [Representation.norm, LinearMap.sum_apply, map_sum, map_zero]
  have hterm (γ : G) : (augmentationι ℤ G).hom
      ((augmentationIdeal ℤ G).ρ γ (TauCeti.AugmentationIdeal.singleSub ℤ G 1 g)) =
      MonoidAlgebra.single (γ * g) (1 : ℤ) - MonoidAlgebra.single γ (1 : ℤ) := by
    rw [Rep.hom_comm_apply, TauCeti.AugmentationIdeal.ι_singleSub, map_sub,
      Representation.ofMulAction_single, Representation.ofMulAction_single]; simp
  simp only [hterm, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl)

/-- **Column-sum formula for the degree `-2` Tate cup product** (in `tateCohomology A 0`): for a
finite group `G`, an integral `G`-representation `A : Rep ℤ G`, an inhomogeneous `2`-cocycle
`c : cocycles₂ A`, and `g : G`, cupping the Artin–Tate sign-normalized degree `-2` class of
`Abelianization.of g` with the Tate image of `H2π A c` yields
`H0π A (cocycleColumnSumInvariant A c g)`. -/
theorem cup_neg_two_eq_H0π_cocycleColumnSum (A : Rep ℤ G) (c : cocycles₂ A) (g : G) :
    (tateCohomologyFunctor 0).map (λ_ A).hom
      (cup (Rep.trivial ℤ G ℤ) A (-2) 2 0 (by omega)
        (-(HNegTwoAddEquivAbelianization.symm (Additive.ofMul (Group.Abelianization.of g))))
        (((_root_.TateCohomology.isoGroupCohomology 2).app A).inv (H2π A c))) =
      TauCeti.TateCohomology.H0π A (cocycleColumnSumInvariant A c g) := by
  set u := H2π A c
  set x := -(HNegTwoAddEquivAbelianization.symm (Additive.ofMul (Group.Abelianization.of g)))
  let one : (Rep.trivial ℤ G ℤ).ρ.invariants := ⟨1, by simp [Representation.invariants]⟩
  have htate_aug : _root_.TateCohomology.δ (shortExact_augSES (G := G)) 0
      (H0π (Rep.trivial ℤ G ℤ) one) =
      fromGroupCohomology (augmentationIdeal ℤ G) 1
        (H1π (augmentationIdeal ℤ G) ⟨fun k ↦ TauCeti.AugmentationIdeal.singleSub ℤ G 1 k,
          aug_cocycle_mem⟩) := by
    have hord : groupCohomology.δ (shortExact_augSES (G := G)) 0 1 rfl
        ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv one) =
        H1π (augmentationIdeal ℤ G) ⟨_, aug_cocycle_mem⟩ :=
      groupCohomology.δ₀_apply (shortExact_augSES (G := G)) one (MonoidAlgebra.single 1 1)
        (by simp [one]) _ (funext fun k ↦ by
          rw [Function.comp_apply, TauCeti.AugmentationIdeal.ι_singleSub, d₀₁_hom_apply]
          simp [Representation.ofMulAction_single])
    have hcomp := ConcreteCategory.congr_hom
      (δ_comp_fromGroupCohomology (shortExact_augSES (G := G)) 0)
      ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv one)
    simp only [ConcreteCategory.comp_apply, fromGroupCohomology_zero, Iso.inv_hom_id_apply] at hcomp
    exact hcomp.symm.trans (congrArg _ hord)
  have htate_split : _root_.TateCohomology.δ (shortExact_splitSES A u) 1
      (_root_.TateCohomology.δ (shortExact_augSES (G := G)) 0 (H0π (Rep.trivial ℤ G ℤ) one)) =
      ((_root_.TateCohomology.isoGroupCohomology 2).app A).inv u := by
    rw [htate_aug]
    have hord : groupCohomology.δ (shortExact_splitSES A u) 1 2 rfl
        (H1π (augmentationIdeal ℤ G) ⟨_, aug_cocycle_mem⟩) = u :=
      (groupCohomology.δ₁_apply (shortExact_splitSES A u) ⟨_, aug_cocycle_mem⟩
        (explicitSplittingCochain A u) (funext fun _ ↦ by simp [explicitSplittingCochain])
        (h2Representative A u) (funext fun ⟨a, b⟩ ↦
          (explicitSplittingCochain_coboundary A u a b).symm)).trans (H2π_h2Representative A u)
    have hcomp := ConcreteCategory.congr_hom
      (δ_comp_fromGroupCohomology (shortExact_splitSES A u) 1)
      (H1π (augmentationIdeal ℤ G) ⟨_, aug_cocycle_mem⟩)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hord, fromGroupCohomology_succ] at hcomp
    norm_num at hcomp ⊢; exact hcomp.symm
  rw [← htate_split]
  have h1 := cup_δ_of_flat (Rep.trivial ℤ G ℤ) (shortExact_splitSES A u)
    (p := -2) (q := 1) (n := -1) (by omega) x
    (_root_.TateCohomology.δ (shortExact_augSES (G := G)) 0 (H0π (Rep.trivial ℤ G ℤ) one))
  have h2 := cup_δ_of_flat (Rep.trivial ℤ G ℤ) (shortExact_augSES (G := G))
    (p := -2) (q := 0) (n := -2) (by omega) x (H0π (Rep.trivial ℤ G ℤ) one)
  rw [Int.negOnePow_even (-2) ⟨-1, by norm_num⟩, one_smul] at h1 h2
  have step1 := (congrArg ((tateCohomologyFunctor (-1 + 1)).map (λ_ (splitSES A u).X₁).hom)
    h1).trans (tate_δ_leftUnitor (shortExact_splitSES A u) (-1) _)
  have step2 := (congrArg ((tateCohomologyFunctor (-2 + 1)).map (λ_ (augSES G).X₁).hom)
    h2).trans (tate_δ_leftUnitor (shortExact_augSES (G := G)) (-2) _)
  have hunit : (tateCohomologyFunctor (-2)).map (λ_ (Rep.trivial ℤ G ℤ)).hom
      (cup (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) (-2) 0 (-2) (add_zero _) x
        (H0π (Rep.trivial ℤ G ℤ) one)) = x := by
    rw [cup_zero_right, cupH0_H0π, ← ModuleCat.comp_apply,
      ← Functor.map_comp]
    have hcomp : Rep.tensorInvariant (Rep.trivial ℤ G ℤ) one ≫
        (λ_ (Rep.trivial ℤ G ℤ)).hom = 𝟙 (Rep.trivial ℤ G ℤ) := by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro m
      have ht : (Rep.tensorInvariant (Rep.trivial ℤ G ℤ) one).hom m = m ⊗ₜ[ℤ] (1 : ℤ) :=
        Rep.tensorInvariant_hom_apply (Rep.trivial ℤ G ℤ) one m
      simpa [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply] using
        congrArg (TensorProduct.lid ℤ ℤ) ht
    rw [hcomp, CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  have step12 : (tateCohomologyFunctor 0).map (λ_ A).hom
      (cup (Rep.trivial ℤ G ℤ) A (-2) 2 0 (by omega) x
        (_root_.TateCohomology.δ (shortExact_splitSES A u) 1
          (_root_.TateCohomology.δ (shortExact_augSES (G := G)) 0 (H0π (Rep.trivial ℤ G ℤ) one)))) =
      _root_.TateCohomology.δ (shortExact_splitSES A u) (-1)
        (_root_.TateCohomology.δ (shortExact_augSES (G := G)) (-2) x) :=
    step1.trans (congrArg (_root_.TateCohomology.δ (shortExact_splitSES A u) (-1))
      (step2.trans (congrArg (_root_.TateCohomology.δ (shortExact_augSES (G := G)) (-2)) hunit)))
  rw [step12]
  have haug_neg2 : _root_.TateCohomology.δ (shortExact_augSES (G := G)) (-2) x =
      HNegOneπ (augmentationIdeal ℤ G)
        ⟨TauCeti.AugmentationIdeal.singleSub ℤ G 1 g, singleSub_mem_ker_norm g⟩ := by
    rw [map_neg, neg_eq_iff_add_eq_zero]
    apply (ModuleCat.mono_iff_injective (toGroupHomology (augmentationIdeal ℤ G) 0)).mp
      inferInstance
    rw [map_add, map_zero]
    have hc1 := ConcreteCategory.congr_hom (HNegOneπ_comp_toGroupHomology (augmentationIdeal ℤ G))
      ⟨TauCeti.AugmentationIdeal.singleSub ℤ G 1 g, singleSub_mem_ker_norm g⟩
    have hc2 := ConcreteCategory.congr_hom (δ_comp_toGroupHomology (shortExact_augSES (G := G)) 0)
      (HNegTwoAddEquivAbelianization.symm (Additive.ofMul (Group.Abelianization.of g)))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc1 hc2
    erw [hc2, hc1]
    rw [toGroupHomology_eq_negSuccIso_hom, HNegTwoAddEquivAbelianization_symm_of, negSuccIso_hom]
    erw [Iso.inv_hom_id_apply]
    have hmk : groupHomology.H1π (Rep.trivial ℤ G ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).inv (Finsupp.single g 1)) =
        groupHomology.mkH1OfIsTrivial (Rep.trivial ℤ G ℤ)
          (Additive.ofMul (Group.Abelianization.of g)) 1 := by
      rw [groupHomology.mkH1OfIsTrivial_apply]
    erw [hmk, TauCeti.groupHomology.δ_mkH1OfIsTrivial (k := ℤ) g 1]
    change groupHomology.H0π (augmentationIdeal ℤ G)
        (TauCeti.AugmentationIdeal.singleSub ℤ G 1 g⁻¹) +
      groupHomology.H0π (augmentationIdeal ℤ G)
        (TauCeti.AugmentationIdeal.singleSub ℤ G 1 g) = 0
    rw [← map_add, add_comm]
    apply (ModuleCat.mono_iff_injective (groupHomology.H0Iso (augmentationIdeal ℤ G)).hom).mp
      inferInstance
    rw [map_zero, groupHomology.H0π_comp_H0Iso_hom_apply, Representation.Coinvariants.mk_eq_zero]
    have hid : TauCeti.AugmentationIdeal.singleSub ℤ G 1 g +
        TauCeti.AugmentationIdeal.singleSub ℤ G 1 g⁻¹ =
        -((augmentationIdeal ℤ G).ρ g (TauCeti.AugmentationIdeal.singleSub ℤ G 1 g⁻¹) -
          TauCeti.AugmentationIdeal.singleSub ℤ G 1 g⁻¹) := by
      rw [TauCeti.AugmentationIdeal.ρ_singleSub, mul_inv_cancel,
        TauCeti.AugmentationIdeal.singleSub_one]; abel
    rw [hid]; exact neg_mem (Representation.Coinvariants.sub_mem_ker g _)
  have hsplit_neg1 : _root_.TateCohomology.δ (shortExact_splitSES A u) (-1)
      (HNegOneπ (augmentationIdeal ℤ G)
        ⟨TauCeti.AugmentationIdeal.singleSub ℤ G 1 g, singleSub_mem_ker_norm g⟩) =
      TauCeti.TateCohomology.H0π A (cocycleColumnSumInvariant A (h2Representative A u) g) := by
    refine δ_neg_one_HNegOneπ (shortExact_splitSES A u) _ (explicitSplittingCochain A u g)
      (by simp [explicitSplittingCochain]) _ ?_
    have hcob (γ : G) : (splittingModule A u).ρ γ (explicitSplittingCochain A u g) =
        (splittingModuleIncl A u).hom (h2Representative A u (γ, g)) +
          explicitSplittingCochain A u (γ * g) - explicitSplittingCochain A u γ := by
      linear_combination (norm := abel) explicitSplittingCochain_coboundary A u γ g
    change (splittingModuleIncl A u).hom (∑ γ : G, h2Representative A u (γ, g)) =
      (splittingModule A u).ρ.norm (explicitSplittingCochain A u g)
    rw [map_sum, Representation.norm, LinearMap.sum_apply]
    simp only [hcob, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.mulRight g) (fun γ ↦ explicitSplittingCochain A u (γ * g))
      (explicitSplittingCochain A u) (fun _ ↦ rfl)]; abel
  rw [haug_neg2, hsplit_neg1, TauCeti.TateCohomology.H0π_eq_iff]
  obtain ⟨φ, hφ⟩ : (h2Representative A u : G × G → A) - c ∈ coboundaries₂ A := by
    rw [← groupCohomology.H2π_eq_iff, H2π_h2Representative]
  refine ⟨φ g, ?_⟩
  change A.ρ.norm (φ g) = cocycleColumnSum (h2Representative A u) g - cocycleColumnSum c g
  rw [← cocycleColumnSum_d₁₂ A φ g, hφ]; exact cocycleColumnSum_sub _ _ g

/-- **Column-sum formula for the degree `-2` Tate cup product** (in the norm quotient): under
`H0IsoNormQuotient A`, the degree `-2` Tate cup product of the Artin–Tate sign-normalized class of
`Abelianization.of g` with `H2π A c` equals the norm-quotient class of
`cocycleColumnSumInvariant A c g`. -/
theorem H0IsoNormQuotient_cup_neg_two (A : Rep ℤ G) (c : cocycles₂ A) (g : G) :
    (H0IsoNormQuotient A).hom
      ((tateCohomologyFunctor 0).map (λ_ A).hom
        (cup (Rep.trivial ℤ G ℤ) A (-2) 2 0 (by omega)
          (-(HNegTwoAddEquivAbelianization.symm (Additive.ofMul (Group.Abelianization.of g))))
          (((_root_.TateCohomology.isoGroupCohomology 2).app A).inv (H2π A c)))) =
      @Submodule.Quotient.mk ℤ A.ρ.invariants _ _ A.ρ.invariants.module
        ((LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants)
        (cocycleColumnSumInvariant A c g) := by
  rw [cup_neg_two_eq_H0π_cocycleColumnSum, H0π_comp_H0IsoNormQuotient_hom_apply]

end CupNegTwo

end groupCohomology

namespace TauCeti.ClassFieldTheory

/-- Every group `H` of prime cardinality has nontrivial abelianization `Abelianization H`. -/
theorem nontrivial_abelianization_of_natCard_prime {H : Type*} [Group H]
    (hH : (Nat.card H).Prime) : Nontrivial (Group.Abelianization H) := by
  have _ : Finite H := Nat.finite_of_card_ne_zero hH.ne_zero
  have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hH.one_lt
  let _ : Fact (Nat.card H).Prime := ⟨hH⟩
  have _ : IsCyclic H := isCyclic_of_prime_card rfl
  obtain ⟨g, hg⟩ := @exists_ne H hnt 1
  exact ⟨Group.Abelianization.of g, 1, fun hab ↦
    hg (Group.Abelianization.of_injective (hab.trans (map_one _).symm))⟩

section ClassFormationColumnSum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- **Column-sum formula for the Nakayama isomorphism of a class formation**: for any finite normal
layer `L` of a class formation `cf` and any inhomogeneous `2`-cocycle `c` representing
`cf.fundamentalClass L`, `cf.nakayamaNegTwo L` evaluates at `Abelianization.of g` to the
norm-quotient class of `cocycleColumnSumInvariant (L.rep F) c g`. -/
theorem ClassFormation.nakayamaNegTwo_of_eq_cocycleColumnSum (cf : ClassFormation F)
    (L : NormalLayer G) (c : groupCohomology.cocycles₂ (L.rep F))
    (hc : groupCohomology.H2π (L.rep F) c = cf.fundamentalClass L) (g : L.Gal) :
    cf.nakayamaNegTwo L (Additive.ofMul (Group.Abelianization.of g)) =
      L.normQuotientMk F
        (L.groundLevelEquiv F (groupCohomology.cocycleColumnSumInvariant (L.rep F) c g)) := by
  rw [cf.nakayamaNegTwo_apply, cf.cupFundamentalClass_apply, cupClass_apply, ← hc]
  have hsymm : L.tateHMinusTwoEquivAbelianization.symm (Additive.ofMul (Group.Abelianization.of g))
    =
      -(TauCeti.TateCohomology.HNegTwoAddEquivAbelianization.symm
        (Additive.ofMul (Group.Abelianization.of g))) :=
    L.tateHMinusTwoEquivAbelianization.injective <| by
      rw [AddEquiv.apply_symm_apply, L.tateHMinusTwoEquivAbelianization_apply, map_neg, neg_neg,
        AddEquiv.apply_symm_apply]
  rw [hsymm, L.tateHIsoH_def F 2]
  erw [groupCohomology.cup_neg_two_eq_H0π_cocycleColumnSum (L.rep F) c g]
  exact L.tateHZeroEquivNormQuotient_H0π F _

/-- Nakayama's degree `-2` isomorphism `cf.nakayamaNegTwo L` agrees on every element of
`Additive (Abelianization L.Gal)` with `groupCohomology.columnSumHom` evaluated at
`cf.fundamentalClass L`, transported along the canonical norm-quotient equivalence induced by
`L.groundLevelEquiv F`. -/
theorem ClassFormation.nakayamaNegTwo_eq_columnSumHom (cf : ClassFormation F)
    (L : NormalLayer G) (x : Additive (Group.Abelianization L.Gal)) :
    cf.nakayamaNegTwo L x =
      Submodule.Quotient.equiv _ _ (L.groundLevelEquiv F) (L.map_groundLevelEquiv_submoduleOf F)
        (groupCohomology.columnSumHom (L.rep F) (cf.fundamentalClass L) x) := by
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
  rw [cf.nakayamaNegTwo_of_eq_cocycleColumnSum L
      (Rep.h2Representative (L.rep F) (cf.fundamentalClass L))
      (Rep.H2π_h2Representative (L.rep F) (cf.fundamentalClass L)) g,
    groupCohomology.columnSumHom_def, groupCohomology.cocycleColumnSumAbelianizationHom_of,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap,
    L.normQuotientMk_apply F]

/-- Whenever the abelianized Galois group `Abelianization L.Gal` of a finite normal layer `L` in a
class formation `cf` is nontrivial, `groupCohomology.columnSumHom` evaluated at
`cf.fundamentalClass L` is nonzero. -/
theorem ClassFormation.columnSumHom_fundamentalClass_ne_zero (cf : ClassFormation F)
    (L : NormalLayer G) [Nontrivial (Group.Abelianization L.Gal)] :
    groupCohomology.columnSumHom (L.rep F) (cf.fundamentalClass L) ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_ne (1 : Group.Abelianization L.Gal)
  intro hzero
  have h1 : cf.nakayamaNegTwo L (Additive.ofMul z) ≠ 0 := by
    rw [(cf.nakayamaNegTwo L).map_ne_zero_iff, ne_eq, ofMul_eq_zero]
    exact hz
  have h2 : cf.nakayamaNegTwo L (Additive.ofMul z) = 0 := by
    rw [cf.nakayamaNegTwo_eq_columnSumHom L, hzero, AddMonoidHom.zero_apply, LinearEquiv.map_zero]
  exact h1 h2

private lemma columnSumHom_fundamentalClass_ne_zero_of_degree_eq_two (cf : ClassFormation F)
    (L : NormalLayer G) (hdeg : L.degree = 2) :
    Nontrivial L.Gal ∧
      groupCohomology.columnSumHom (L.rep F) (cf.fundamentalClass L) ≠ 0 ∧
      groupCohomology.columnSumHom (L.rep F) 0 = 0 := by
  have hcard : Nat.card L.Gal = 2 := by rw [← L.degree_eq_natCard_gal, hdeg]
  have hnt : Nontrivial L.Gal := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : Nontrivial (Group.Abelianization L.Gal) :=
    nontrivial_abelianization_of_natCard_prime (hcard ▸ Nat.prime_two)
  exact ⟨hnt, cf.columnSumHom_fundamentalClass_ne_zero L, map_zero _⟩

end ClassFormationColumnSum

section ColumnSumWitnesses

/-- The Galois group of the quadratic real layer `ℂ/ℝ` at the infinite place of `ℚ` is nontrivial
of degree `2`. -/
theorem nontrivial_gal_realLayer_rat :
    let L := NormalLayer.ofOpenNormal
      (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
    L.degree = 2 ∧ Nontrivial L.Gal := by
  have hdeg := degree_realLayer Rat.infinitePlace Rat.isReal_infinitePlace
  exact ⟨hdeg, (columnSumHom_fundamentalClass_ne_zero_of_degree_eq_two
    (infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace) _ hdeg).1⟩

/-- **Positive `[Nontrivial]` witness for `groupCohomology.columnSumHom`**: on the quadratic real
layer `L` over `ℚ_∞ = ℝ` (`Nontrivial L.Gal`), `columnSumHom` evaluated at the fundamental class
`cf.fundamentalClass L` is nonzero. -/
theorem columnSumHom_realLayer_fundamentalClass_ne_zero :
    let cf := infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace
    let L := NormalLayer.ofOpenNormal
      (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
    Nontrivial L.Gal ∧
      groupCohomology.columnSumHom (L.rep (unitsFormation Rat.infinitePlace.Completion))
        (cf.fundamentalClass L) ≠ 0 := by
  have hw := columnSumHom_fundamentalClass_ne_zero_of_degree_eq_two
    (infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace)
    (NormalLayer.ofOpenNormal (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace))
    (degree_realLayer Rat.infinitePlace Rat.isReal_infinitePlace)
  exact ⟨hw.1, hw.2.1⟩

/-- **Negative `[Nontrivial]` witness for `groupCohomology.columnSumHom`**: on the same nontrivial
quadratic real layer `L` over `ℚ_∞ = ℝ`, `columnSumHom` maps the zero cohomology class `0` to `0`.
-/
theorem columnSumHom_realLayer_zero :
    let L := NormalLayer.ofOpenNormal
      (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace)
    Nontrivial L.Gal ∧
      groupCohomology.columnSumHom (L.rep (unitsFormation Rat.infinitePlace.Completion)) 0 = 0 := by
  have hw := columnSumHom_fundamentalClass_ne_zero_of_degree_eq_two
    (infiniteClassFormationOfIsReal Rat.infinitePlace Rat.isReal_infinitePlace)
    (NormalLayer.ofOpenNormal (realOpenNormalSubgroup Rat.infinitePlace Rat.isReal_infinitePlace))
    (degree_realLayer Rat.infinitePlace Rat.isReal_infinitePlace)
  exact ⟨hw.1, hw.2.2⟩

end ColumnSumWitnesses

end TauCeti.ClassFieldTheory
