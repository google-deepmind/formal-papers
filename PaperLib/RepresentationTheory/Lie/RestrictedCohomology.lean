module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.RepresentationTheory.Lie.RestrictedDifferential
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import Mathlib.Algebra.Lie.Solvable
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Low-Degree Restricted Lie Algebra Cohomology and Six-Term Exact Sequence

Over a commutative ring `R` of prime characteristic `p`, this module develops low-degree restricted
Chevalley--Eilenberg cohomology `H^1_*(L; R)` and `H^2_*(L; R)` with trivial coefficients, and
establishes the Hochschild six-term exact sequence
`0 → H^1_*(L; R) → H^1(L; R) → Hom_Fr(L, R) → H^2_*(L; R) → H^2(L; R) → Hom_Fr(L, H^1(L; R))`
together with its decoupled exact sequence and dimension formula over fields (following Hochschild
1954, Evans--Fuchs 2008, and Viviani 2012). The classification of restricted one-dimensional
central extensions by `H^2_*(L; R)` is developed in
`PaperLib.RepresentationTheory.Lie.RestrictedCentralExt`.

## Main declarations

* `LieAlgebra.RestrictedCohomology.ScalarFirstCohomology`,
  `LieAlgebra.RestrictedCohomology.scalarFirstCohomologyEquivTauCeti`,
  `LieAlgebra.RestrictedCohomology.scalarFirstCohomologyEquivDualQuot`,
  `LieAlgebra.RestrictedCohomology.pSpan`,
  `LieAlgebra.RestrictedCohomology.RestrictedFirstCohomology`,
  `LieAlgebra.RestrictedCohomology.restrictedFirstCohomologyEquivDualQuot`:
  ordinary and restricted first cohomology with trivial coefficients and their dual-quotient
  identifications.
* `LieAlgebra.RestrictedCohomology.ScalarSecondCohomology`,
  `LieAlgebra.RestrictedCohomology.RestrictedTwoCocycle`,
  `LieAlgebra.RestrictedCohomology.RestrictedTwoCocycle.toScalarTwoCocycle`,
  `LieAlgebra.RestrictedCohomology.d₁StarCocycle`,
  `LieAlgebra.RestrictedCohomology.RestrictedTwoCoboundary`,
  `LieAlgebra.RestrictedCohomology.RestrictedSecondCohomology`,
  `LieAlgebra.RestrictedCohomology.restrictedSecondCohomologyMk`,
  `LieAlgebra.RestrictedCohomology.restrictedSecondCohomologyLift`,
  `LieAlgebra.RestrictedCohomology.ind₂_of_twoCochain_eq`,
  `LieAlgebra.RestrictedCohomology.twoCochain_swap_of_d₁Pos`:
  restricted `2`-cocycles, `2`-coboundaries, and restricted second cohomology `H^2_*(L; R)`.
* `LieAlgebra.RestrictedCohomology.firstInclusion`,
  `LieAlgebra.RestrictedCohomology.firstToFrobenius`,
  `LieAlgebra.RestrictedCohomology.frobeniusToSecond`,
  `LieAlgebra.RestrictedCohomology.secondForget`,
  `LieAlgebra.RestrictedCohomology.connectingDeltaCocycle`,
  `LieAlgebra.RestrictedCohomology.connectingDelta`,
  `LieAlgebra.RestrictedCohomology.range_firstInclusion_eq_ker_firstToFrobenius`,
  `LieAlgebra.RestrictedCohomology.range_firstToFrobenius_eq_ker_frobeniusToSecond`,
  `LieAlgebra.RestrictedCohomology.range_frobeniusToSecond_eq_ker_secondForget`,
  `LieAlgebra.RestrictedCohomology.range_secondForget_eq_ker_connectingDelta`,
  `LieAlgebra.RestrictedCohomology.firstToFrobenius_eq_zero`,
  `LieAlgebra.RestrictedCohomology.firstInclusionEquiv`,
  `LieAlgebra.RestrictedCohomology.frobeniusToSecond_injective`,
  `LieAlgebra.RestrictedCohomology.secondForget_surjective`,
  `LieAlgebra.RestrictedCohomology.finrank_frobeniusHom_eq`,
  `LieAlgebra.RestrictedCohomology.finrank_restrictedSecondCohomology_eq`:
  the Hochschild six-term exact sequence, decoupled exact sequence, and dimension formula.

## References

* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace LieAlgebra.RestrictedCohomology

/-! ### Private Arithmetic Helpers -/

section Helpers

private lemma neg_one_pow_prime_eq {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] : (-1 : R) ^ p = -1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · rw [sq, neg_one_mul, neg_neg]
    exact (CharTwo.neg_eq (1 : R)).symm
  · exact Odd.neg_one_pow hodd

private lemma iterRightBracket_prime_eq {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [CharP R p] {L : Type v} [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]
    (x g : L) :
    iterRightBracket x g p = ⁅x, TauCeti.RestrictedLieAlgebra.pMap R p g⁆ := by
  rw [iterRightBracket_eq_neg_one_pow_ad_pow R x g p, neg_one_pow_prime_eq (p := p) R,
    neg_one_smul, ← TauCeti.RestrictedLieAlgebra.pMap_lie (R := R) (p := p) g x,
    ← lie_skew x (TauCeti.RestrictedLieAlgebra.pMap R p g)]

private lemma iterRightBracket_add_right {L : Type v} [LieRing L] (x g : L) (j k : ℕ) :
    iterRightBracket (iterRightBracket x g j) g k = iterRightBracket x g (j + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterRightBracket_succ, ih, ← Nat.add_assoc, iterRightBracket_succ]

end Helpers

/-! ### Ordinary and Restricted First Cohomology -/

section OrdinaryFirstCohomology

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Ordinary first scalar cohomology `H^1(L; R) = ker(d^1)` with trivial coefficients. -/
abbrev ScalarFirstCohomology := LinearMap.ker (d₁Pos R L)

/-- Characterization of membership in `ScalarFirstCohomology R L`. -/
theorem mem_scalarFirstCohomology_iff (ψ : ScalarOneCochain R L) :
    ψ ∈ ScalarFirstCohomology R L ↔ ∀ x y : L, toDual R L ψ ⁅x, y⁆ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x y
    have h0 := congrArg (fun φ ↦ eval₂ φ x y) h
    simpa [eval₂_d₁Pos] using h0
  · intro h
    refine scalarTwoCochain_ext fun x y ↦ ?_
    rw [eval₂_d₁Pos, eval₂_zero, h x y]

/-- Canonical identification of `ScalarFirstCohomology R L` with the `TauCeti` first cohomology
`TauCeti.LieModule.Cohomology.firstCohomology R L (TrivialLieModule R L R)`. -/
def scalarFirstCohomologyEquivTauCeti :
    ScalarFirstCohomology R L ≃ₗ[R]
      TauCeti.LieModule.Cohomology.firstCohomology R L (TrivialLieModule R L R) :=
  let toCocycle : ScalarFirstCohomology R L →ₗ[R]
      TauCeti.LieModule.Cohomology.oneCocycle R L (TrivialLieModule R L R) :=
    { toFun ψ :=
        ⟨ψ.val, (TauCeti.LieModule.Cohomology.mem_oneCocycle_iff (R := R) (L := L)
            (M := TrivialLieModule R L R)).mpr fun x y ↦ by
          have h := (mem_scalarFirstCohomology_iff R L ψ.val).mp ψ.property x y
          rw [toDual_apply] at h
          have h0 : ψ.val ⁅x, y⁆ = 0 := (TrivialLieModule.equiv R L R).injective (by simpa using h)
          simp [h0, trivial_lie_zero]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let fromCocycle : TauCeti.LieModule.Cohomology.oneCocycle R L (TrivialLieModule R L R) →ₗ[R]
      ScalarFirstCohomology R L :=
    { toFun f :=
        ⟨f.val, (mem_scalarFirstCohomology_iff R L f.val).mpr fun x y ↦ by
          have h := TauCeti.LieModule.Cohomology.oneCocycle_apply_lie R L
            (TrivialLieModule R L R) f x y
          simp only [trivial_lie_zero, sub_self] at h
          rw [toDual_apply, h, map_zero]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let invMap : TauCeti.LieModule.Cohomology.firstCohomology R L (TrivialLieModule R L R) →ₗ[R]
      ScalarFirstCohomology R L :=
    TauCeti.LieModule.Cohomology.firstCohomologyLift R L (TrivialLieModule R L R) fromCocycle
      fun m ↦ by
        apply Subtype.ext
        ext x
        change (TauCeti.LieModule.Cohomology.d₀₁Cocycle R L (TrivialLieModule R L R) m).val x = 0
        rw [TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe, TauCeti.LieModule.Cohomology.d₀₁_apply]
        simp [trivial_lie_zero]
  LinearEquiv.ofLinearMap
    ((TauCeti.LieModule.Cohomology.firstCohomologyMk R L (TrivialLieModule R L R)).comp toCocycle)
    invMap
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨f, rfl⟩ :=
        TauCeti.LieModule.Cohomology.firstCohomologyMk_surjective R L (TrivialLieModule R L R) q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invMap,
        TauCeti.LieModule.Cohomology.firstCohomologyLift_mk]
      rfl)
    (by
      apply LinearMap.ext
      intro ψ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invMap,
        TauCeti.LieModule.Cohomology.firstCohomologyLift_mk]
      rfl)

@[simp]
theorem scalarFirstCohomologyEquivTauCeti_apply (ψ : ScalarFirstCohomology R L) :
    scalarFirstCohomologyEquivTauCeti R L ψ =
      TauCeti.LieModule.Cohomology.firstCohomologyMk R L (TrivialLieModule R L R)
        ⟨ψ.val, (TauCeti.LieModule.Cohomology.mem_oneCocycle_iff (R := R) (L := L)
          (M := TrivialLieModule R L R)).mpr fun x y ↦ by
          have h := (mem_scalarFirstCohomology_iff R L ψ.val).mp ψ.property x y
          rw [toDual_apply] at h
          have h0 : ψ.val ⁅x, y⁆ = 0 := (TrivialLieModule.equiv R L R).injective (by simpa using h)
          simp [h0, trivial_lie_zero]⟩ := (rfl)

private lemma derivedSeries_one_le_ker_toDual (ψ : ScalarFirstCohomology R L) :
    (LieAlgebra.derivedSeries R L 1).toSubmodule ≤ LinearMap.ker (toDual R L ψ.val) := by
  have hspan : (LieAlgebra.derivedSeries R L 1).toSubmodule =
      Submodule.span R {z : L | ∃ x y : L, ⁅x, y⁆ = z} := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  rw [hspan, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact (mem_scalarFirstCohomology_iff R L ψ.val).mp ψ.property x y

/-- Fuchs's identification `H^1(L; R) ≃ₗ[R] (L / [L, L])^*`. -/
def scalarFirstCohomologyEquivDualQuot :
    ScalarFirstCohomology R L ≃ₗ[R]
      Module.Dual R (L ⧸ (LieAlgebra.derivedSeries R L 1).toSubmodule) where
  toFun ψ :=
    (LieAlgebra.derivedSeries R L 1).toSubmodule.liftQ (toDual R L ψ.val)
      (derivedSeries_one_le_ker_toDual R L ψ)
  invFun f :=
    ⟨(toDual R L).symm (f.comp (LieAlgebra.derivedSeries R L 1).toSubmodule.mkQ),
      (mem_scalarFirstCohomology_iff R L _).mpr fun x y ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
        have hmem : ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries R L 1).toSubmodule :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]⟩
  map_add' ψ₁ ψ₂ := by
    apply Submodule.linearMap_qext (LieAlgebra.derivedSeries R L 1).toSubmodule
    ext x
    simp
  map_smul' a ψ := by
    apply Submodule.linearMap_qext (LieAlgebra.derivedSeries R L 1).toSubmodule
    ext x
    simp
  left_inv ψ := by
    apply Subtype.ext
    apply (toDual R L).injective
    ext x
    simp
  right_inv f := by
    apply Submodule.linearMap_qext (LieAlgebra.derivedSeries R L 1).toSubmodule
    ext x
    simp

theorem scalarFirstCohomologyEquivDualQuot_apply (ψ : ScalarFirstCohomology R L) (x : L) :
    scalarFirstCohomologyEquivDualQuot R L ψ
        ((LieAlgebra.derivedSeries R L 1).toSubmodule.mkQ x) =
      toDual R L ψ.val x := (rfl)

end OrdinaryFirstCohomology

section RestrictedFirstCohomologySection

variable (p : ℕ) (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- The `R`-submodule of `L` spanned by the image of the `p`-map `x ↦ x^[p]`. -/
def pSpan : Submodule R L :=
  Submodule.span R (Set.range (TauCeti.RestrictedLieAlgebra.pMap R p : L → L))

/-- Explicit definition of `pSpan`. -/
theorem pSpan_def :
    pSpan p R L = Submodule.span R (Set.range (TauCeti.RestrictedLieAlgebra.pMap R p : L → L)) :=
  (rfl)

/-- Every `p`-power `x^[p]` lies in `pSpan p R L`. -/
theorem pMap_mem_pSpan (x : L) : TauCeti.RestrictedLieAlgebra.pMap R p x ∈ pSpan p R L :=
  Submodule.subset_span ⟨x, rfl⟩

variable [Fact p.Prime] [CharP R p]

/-- Restricted first scalar cohomology `H^1_*(L; R) = ker(d^1_*)` with trivial coefficients. -/
abbrev RestrictedFirstCohomology := LinearMap.ker (d₁Star p R L)

/-- Characterization of membership in `RestrictedFirstCohomology p R L`. -/
theorem mem_restrictedFirstCohomology_iff (ψ : ScalarOneCochain R L) :
    ψ ∈ RestrictedFirstCohomology p R L ↔
      (∀ x y : L, toDual R L ψ ⁅x, y⁆ = 0) ∧
        (∀ x : L, toDual R L ψ (TauCeti.RestrictedLieAlgebra.pMap R p x) = 0) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hco : d₁Pos R L ψ = 0 := by
      simpa [d₁Star_cochain] using congrArg TwoCochain.cochain h
    have hmap : ind₁ p R ψ = 0 := by
      simpa [d₁Star_map] using congrArg TwoCochain.map h
    exact ⟨(mem_scalarFirstCohomology_iff R L ψ).mp (LinearMap.mem_ker.mpr hco),
      fun x ↦ by simpa [ind₁_def] using congrFun hmap x⟩
  · rintro ⟨h1, h2⟩
    apply TwoCochain.ext
    · rw [d₁Star_cochain, TwoCochain.zero_cochain]
      exact LinearMap.mem_ker.mp ((mem_scalarFirstCohomology_iff R L ψ).mpr h1)
    · funext x
      rw [d₁Star_map, TwoCochain.zero_map, Pi.zero_apply, ind₁_def]
      exact h2 x

private lemma derived_sup_pSpan_le_ker_toDual (ψ : RestrictedFirstCohomology p R L) :
    (LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L ≤
      LinearMap.ker (toDual R L ψ.val) := by
  have hmem := (mem_restrictedFirstCohomology_iff p R L ψ.val).mp ψ.property
  refine sup_le ?_ ?_
  · exact derivedSeries_one_le_ker_toDual R L
      ⟨ψ.val, (mem_scalarFirstCohomology_iff R L ψ.val).mpr hmem.1⟩
  · rw [pSpan_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hmem.2 x

/-- **Hochschild's Theorem 2.1**: `H^1_*(L; R) ≃ₗ[R] (L / ([L, L] + ⟨L^[p]⟩))^*`. -/
def restrictedFirstCohomologyEquivDualQuot :
    RestrictedFirstCohomology p R L ≃ₗ[R]
      Module.Dual R (L ⧸ ((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L)) where
  toFun ψ :=
    ((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L).liftQ (toDual R L ψ.val)
      (derived_sup_pSpan_le_ker_toDual p R L ψ)
  invFun f :=
    ⟨(toDual R L).symm
        (f.comp ((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L).mkQ),
      (mem_restrictedFirstCohomology_iff p R L _).mpr ⟨fun x y ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
        have hmem : ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L :=
          Submodule.mem_sup_left
            (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero],
      fun x ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
        have hmem : TauCeti.RestrictedLieAlgebra.pMap R p x ∈
            (LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L :=
          Submodule.mem_sup_right (pMap_mem_pSpan p R L x)
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]⟩⟩
  map_add' ψ₁ ψ₂ := by
    apply Submodule.linearMap_qext ((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L)
    ext x
    simp
  map_smul' a ψ := by
    apply Submodule.linearMap_qext ((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L)
    ext x
    simp
  left_inv ψ := by
    apply Subtype.ext
    apply (toDual R L).injective
    ext x
    simp
  right_inv f := by
    apply Submodule.linearMap_qext ((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L)
    ext x
    simp

theorem restrictedFirstCohomologyEquivDualQuot_apply (ψ : RestrictedFirstCohomology p R L)
    (x : L) :
    restrictedFirstCohomologyEquivDualQuot p R L ψ
        (((LieAlgebra.derivedSeries R L 1).toSubmodule ⊔ pSpan p R L).mkQ x) =
      toDual R L ψ.val x := (rfl)

end RestrictedFirstCohomologySection

/-! ### Ordinary and Restricted Second Cohomology -/

section OrdinarySecondCohomology

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Ordinary second scalar cohomology `H^2(L; R)` with trivial coefficients. -/
abbrev ScalarSecondCohomology :=
  LieModule.Cohomology.secondCohomology R L (TrivialLieModule R L R)

end OrdinarySecondCohomology

section RestrictedSecondCohomologySection

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]
  (L : Type v) [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- Restricted `2`-cocycles `Z^2_*(L; R) = ker(d^2_*)`. -/
abbrev RestrictedTwoCocycle := LinearMap.ker (d₂Star p R L)

/-- Characterization of membership in `RestrictedTwoCocycle p R L`. -/
theorem mem_restrictedTwoCocycle_iff (x : TwoCochain p R L) :
    x ∈ RestrictedTwoCocycle p R L ↔ d₂Pos R L x.cochain = 0 ∧ ind₂ p R x.cochain = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨by simpa [d₂Star_cochain] using congrArg ThreeCochain.cochain h,
      by simpa [d₂Star_map] using congrArg ThreeCochain.map h⟩
  · rintro ⟨h1, h2⟩
    apply ThreeCochain.ext
    · rw [d₂Star_cochain, ThreeCochain.zero_cochain]
      exact h1
    · rw [d₂Star_map, ThreeCochain.zero_map]
      exact h2

/-- Forgetful map from restricted `2`-cocycles to ordinary scalar `2`-cocycles. -/
def RestrictedTwoCocycle.toScalarTwoCocycle :
    RestrictedTwoCocycle p R L →ₗ[R] ScalarTwoCocycle R L where
  toFun z :=
    ⟨z.val.cochain,
      (mem_scalarTwoCocycle_iff_d₂Pos_eq_zero R L z.val.cochain).mpr
        ((mem_restrictedTwoCocycle_iff p R L z.val).mp z.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem RestrictedTwoCocycle.coe_toScalarTwoCocycle (z : RestrictedTwoCocycle p R L) :
    (RestrictedTwoCocycle.toScalarTwoCocycle p R L z : ScalarTwoCochain R L) = z.val.cochain :=
  (rfl)

/-- The degree-`1` restricted differential `d^1_*` with codomain restricted to
`RestrictedTwoCocycle p R L`. -/
def d₁StarCocycle : ScalarOneCochain R L →ₗ[R] RestrictedTwoCocycle p R L :=
  (d₁Star p R L).codRestrict (RestrictedTwoCocycle p R L) fun ψ ↦
    LinearMap.mem_ker.mpr (d₂Star_d₁Star p R ψ)

/-- Explicit `LinearMap.codRestrict` definition of `d₁StarCocycle`. -/
theorem d₁StarCocycle_def :
    d₁StarCocycle p R L =
      (d₁Star p R L).codRestrict (RestrictedTwoCocycle p R L) fun ψ ↦
        LinearMap.mem_ker.mpr (d₂Star_d₁Star p R ψ) := (rfl)

@[simp]
theorem coe_d₁StarCocycle (ψ : ScalarOneCochain R L) :
    (d₁StarCocycle p R L ψ : TwoCochain p R L) = d₁Star p R L ψ := (rfl)

/-- Restricted `2`-coboundaries `B^2_*(L; R) = range(d^1_*)` inside `Z^2_*(L; R)`. -/
def RestrictedTwoCoboundary : Submodule R (RestrictedTwoCocycle p R L) :=
  LinearMap.range (d₁StarCocycle p R L)

/-- Explicit definition of `RestrictedTwoCoboundary`. -/
theorem RestrictedTwoCoboundary_def :
    RestrictedTwoCoboundary p R L = LinearMap.range (d₁StarCocycle p R L) := (rfl)

/-- Membership characterization for `RestrictedTwoCoboundary`. -/
@[simp]
theorem mem_restrictedTwoCoboundary_iff {z : RestrictedTwoCocycle p R L} :
    z ∈ RestrictedTwoCoboundary p R L ↔ ∃ ψ : ScalarOneCochain R L, d₁StarCocycle p R L ψ = z :=
  LinearMap.mem_range

/-- Restricted second scalar cohomology `H^2_*(L; R) = Z^2_*(L; R) ⧸ B^2_*(L; R)`. -/
abbrev RestrictedSecondCohomology :=
  RestrictedTwoCocycle p R L ⧸ RestrictedTwoCoboundary p R L

/-- Canonical surjective `R`-linear projection `Z^2_*(L; R) →ₗ[R] H^2_*(L; R)`. -/
def restrictedSecondCohomologyMk :
    RestrictedTwoCocycle p R L →ₗ[R] RestrictedSecondCohomology p R L :=
  (RestrictedTwoCoboundary p R L).mkQ

/-- Explicit definition of `restrictedSecondCohomologyMk`. -/
theorem restrictedSecondCohomologyMk_def :
    restrictedSecondCohomologyMk p R L = (RestrictedTwoCoboundary p R L).mkQ := (rfl)

/-- Every class in `RestrictedSecondCohomology` is represented by a restricted `2`-cocycle. -/
theorem restrictedSecondCohomologyMk_surjective :
    Function.Surjective (restrictedSecondCohomologyMk p R L) :=
  (RestrictedTwoCoboundary p R L).mkQ_surjective

/-- A restricted `2`-cocycle vanishes in `H^2_*(L; R)` iff it is a restricted `2`-coboundary. -/
@[simp]
theorem restrictedSecondCohomologyMk_eq_zero_iff {z : RestrictedTwoCocycle p R L} :
    restrictedSecondCohomologyMk p R L z = 0 ↔
      ∃ ψ : ScalarOneCochain R L, d₁StarCocycle p R L ψ = z := by
  rw [restrictedSecondCohomologyMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_restrictedTwoCoboundary_iff]

/-- Every restricted `2`-coboundary vanishes in `H^2_*(L; R)`. -/
@[simp]
theorem restrictedSecondCohomologyMk_d₁StarCocycle (ψ : ScalarOneCochain R L) :
    restrictedSecondCohomologyMk p R L (d₁StarCocycle p R L ψ) = 0 :=
  (restrictedSecondCohomologyMk_eq_zero_iff p R L).mpr ⟨ψ, rfl⟩

/-- Two restricted `2`-cocycles have the same class in `H^2_*(L; R)` iff their difference is a
restricted `2`-coboundary. -/
theorem restrictedSecondCohomologyMk_eq_iff {z z' : RestrictedTwoCocycle p R L} :
    restrictedSecondCohomologyMk p R L z = restrictedSecondCohomologyMk p R L z' ↔
      ∃ ψ : ScalarOneCochain R L, z - z' = d₁StarCocycle p R L ψ := by
  rw [← sub_eq_zero, ← map_sub, restrictedSecondCohomologyMk_eq_zero_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ, hψ.symm⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ, hψ.symm⟩⟩

/-- Extensionality for `R`-linear maps out of `RestrictedSecondCohomology`. -/
theorem restrictedSecondCohomology_hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {g₁ g₂ : RestrictedSecondCohomology p R L →ₗ[R] N}
    (h : ∀ z : RestrictedTwoCocycle p R L,
      g₁ (restrictedSecondCohomologyMk p R L z) = g₂ (restrictedSecondCohomologyMk p R L z)) :
    g₁ = g₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨z, rfl⟩ := restrictedSecondCohomologyMk_surjective p R L q
  exact h z

/-- Universal descent of an `R`-linear map on `RestrictedTwoCocycle` vanishing on
`d₁StarCocycle`. -/
def restrictedSecondCohomologyLift {N : Type*} [AddCommGroup N] [Module R N]
    (f : RestrictedTwoCocycle p R L →ₗ[R] N)
    (hf : ∀ ψ : ScalarOneCochain R L, f (d₁StarCocycle p R L ψ) = 0) :
    RestrictedSecondCohomology p R L →ₗ[R] N :=
  (RestrictedTwoCoboundary p R L).liftQ f <| by
    rintro _ ⟨ψ, rfl⟩
    exact LinearMap.mem_ker.mpr (hf ψ)

@[simp]
theorem restrictedSecondCohomologyLift_mk {N : Type*} [AddCommGroup N] [Module R N]
    (f : RestrictedTwoCocycle p R L →ₗ[R] N)
    (hf : ∀ ψ : ScalarOneCochain R L, f (d₁StarCocycle p R L ψ) = 0)
    (z : RestrictedTwoCocycle p R L) :
    restrictedSecondCohomologyLift p R L f hf (restrictedSecondCohomologyMk p R L z) = f z :=
  (rfl)

/-- Uniqueness of universal descent from `RestrictedSecondCohomology`. -/
theorem restrictedSecondCohomologyLift_unique {N : Type*} [AddCommGroup N] [Module R N]
    (f : RestrictedTwoCocycle p R L →ₗ[R] N)
    (hf : ∀ ψ : ScalarOneCochain R L, f (d₁StarCocycle p R L ψ) = 0)
    {g : RestrictedSecondCohomology p R L →ₗ[R] N}
    (hg : g.comp (restrictedSecondCohomologyMk p R L) = f) :
    g = restrictedSecondCohomologyLift p R L f hf :=
  restrictedSecondCohomology_hom_ext p R L fun z ↦ by
    rw [← LinearMap.comp_apply, hg, restrictedSecondCohomologyLift_mk]

/-- The companion map `(d^2_* x).map = ind₂ x.cochain` depends only on the underlying scalar
`2`-cochain `x.cochain`, independently of `x.map`. -/
theorem ind₂_of_twoCochain_eq {x y : TwoCochain p R L} (h : x.cochain = y.cochain) :
    (d₂Star p R L x).map = (d₂Star p R L y).map := by
  simp [h]

/-- **Swap lemma for exact underlying `2`-cochains**: if `x : TwoCochain p R L` has underlying
scalar `2`-cochain `x.cochain = d₁Pos R L ψ`, then swapping `x.map` to `ind₁ p R ψ` preserves
`d₂Star` (so `d₂Star p R L x = 0`), and `x = TwoCochain.ofFrobeniusHom p R L f + d₁Star p R L ψ`
for a Frobenius-semilinear functional `f`. -/
theorem twoCochain_swap_of_d₁Pos (x : TwoCochain p R L) (ψ : ScalarOneCochain R L)
    (hx : x.cochain = d₁Pos R L ψ) :
    d₂Star p R L x = 0 ∧
      ∃ f : FrobeniusHom p R L R, x = TwoCochain.ofFrobeniusHom p R L f + d₁Star p R L ψ := by
  have hd : d₂Star p R L x = 0 := by
    apply ThreeCochain.ext
    · simp [hx]
    · funext g h
      simp [hx]
  have hcompat : IsPhiCompatible p R (d₁Pos R L ψ) x.map := hx ▸ x.compat
  obtain ⟨f, hf⟩ := hcompat.sub_mem_frobeniusHom p R (isPhiCompatible_ind₁ p R ψ)
  refine ⟨hd, f, ?_⟩
  apply TwoCochain.ext
  · simp [hx]
  · funext g
    have hfg := congrFun hf g
    simp only [Pi.sub_apply] at hfg
    simp only [TwoCochain.add_map, TwoCochain.ofFrobeniusHom_map, d₁Star_map, Pi.add_apply, hfg,
      sub_add_cancel]

end RestrictedSecondCohomologySection

/-! ### Iterated Adjoint Action Helpers for the Connecting Homomorphism -/

section ConnectingHelpers

private def iterAdAction {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
    (g : L) (φ : ScalarTwoCochain R L) : ℕ → L → L → R
  | 0, x, y => eval₂ φ x y
  | k + 1, x, y => iterAdAction g φ k ⁅x, g⁆ y + iterAdAction g φ k x ⁅y, g⁆

private lemma iterAdAction_leibniz {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (g : L) (φ : ScalarTwoCochain R L) :
    ∀ (k : ℕ) (x y : L),
      iterAdAction g φ k x y =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : R) *
            eval₂ φ (iterRightBracket x g j) (iterRightBracket y g (k - j))
  | 0, x, y => by simp [iterAdAction]
  | k + 1, x, y => by
    rw [iterAdAction, iterAdAction_leibniz g φ k ⁅x, g⁆ y,
      iterAdAction_leibniz g φ k x ⁅y, g⁆]
    have h1 : ∀ j, iterRightBracket ⁅x, g⁆ g j = iterRightBracket x g (j + 1) := fun j ↦ by
      simpa [Nat.add_comm] using iterRightBracket_add_right x g 1 j
    have h2 : ∀ j, iterRightBracket ⁅y, g⁆ g j = iterRightBracket y g (j + 1) := fun j ↦ by
      simpa [Nat.add_comm] using iterRightBracket_add_right y g 1 j
    simp only [h1, h2]
    rw [Finset.sum_range_succ' (fun j ↦ ((k + 1).choose j : R) *
          eval₂ φ (iterRightBracket x g j) (iterRightBracket y g (k + 1 - j))),
      Finset.sum_range_succ' (fun j ↦ (k.choose j : R) *
          eval₂ φ (iterRightBracket x g j) (iterRightBracket y g (k - j + 1))),
      Finset.sum_range_succ (fun j ↦ (k.choose j : R) *
          eval₂ φ (iterRightBracket x g (j + 1)) (iterRightBracket y g (k - j)))]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self]
    rw [Finset.sum_range_succ (fun j ↦ ((k + 1).choose (j + 1) : R) *
          eval₂ φ (iterRightBracket x g (j + 1)) (iterRightBracket y g (k + 1 - (j + 1))))]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
    have hmid :
        (∑ j ∈ Finset.range k,
            (k.choose j : R) *
              eval₂ φ (iterRightBracket x g (j + 1)) (iterRightBracket y g (k - j))) +
          (∑ j ∈ Finset.range k,
            (k.choose (j + 1) : R) *
              eval₂ φ (iterRightBracket x g (j + 1)) (iterRightBracket y g (k - (j + 1) + 1))) =
        ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : R) *
            eval₂ φ (iterRightBracket x g (j + 1)) (iterRightBracket y g (k + 1 - (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show k - (j + 1) + 1 = k - j by omega, show k + 1 - (j + 1) = k - j by omega,
        ← add_mul, ← Nat.cast_add, Nat.choose_succ_succ]
    rw [← add_assoc, add_right_comm _ (eval₂ φ (iterRightBracket x g (k + 1))
      (iterRightBracket y g 0)), hmid]

private lemma iterAdAction_cocycle_one {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (c : ScalarTwoCocycle R L) (g x y : L) :
    iterAdAction g c.val 1 x y = eval₂ c.val ⁅x, y⁆ g := by
  have hc : d₂Pos R L c.val ![x, y, g] = 0 := by
    rw [(mem_scalarTwoCocycle_iff_d₂Pos_eq_zero R L c.val).mp c.property]; rfl
  rw [d₂Pos_apply] at hc
  simp only [iterAdAction]
  rw [eval₂_skew c.val ⁅y, g⁆ x]
  have h0 : eval₂ c.val ⁅x, y⁆ g - (eval₂ c.val ⁅x, g⁆ y + -eval₂ c.val ⁅y, g⁆ x) = 0 := by
    calc
      eval₂ c.val ⁅x, y⁆ g - (eval₂ c.val ⁅x, g⁆ y + -eval₂ c.val ⁅y, g⁆ x)
          = eval₂ c.val ⁅x, y⁆ g - eval₂ c.val ⁅x, g⁆ y + eval₂ c.val ⁅y, g⁆ x := by ring
      _ = 0 := hc
  exact (sub_eq_zero.mp h0).symm

private lemma iterAdAction_cocycle_succ {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (c : ScalarTwoCocycle R L) (g : L) :
    ∀ (k : ℕ) (x y : L),
      iterAdAction g c.val (k + 1) x y = eval₂ c.val (iterRightBracket ⁅x, y⁆ g k) g
  | 0, x, y => by
    rw [iterRightBracket_zero]
    exact iterAdAction_cocycle_one c g x y
  | k + 1, x, y => by
    rw [iterAdAction, iterAdAction_cocycle_succ c g k ⁅x, g⁆ y,
      iterAdAction_cocycle_succ c g k x ⁅y, g⁆, ← eval₂_add_left, ← iterRightBracket_add_left]
    have hjac : ⁅⁅x, g⁆, y⁆ + ⁅x, ⁅y, g⁆⁆ = ⁅⁅x, y⁆, g⁆ := by
      have h := leibniz_lie g x y
      rw [← lie_skew g ⁅x, y⁆, ← lie_skew g x, ← lie_skew g y, neg_lie, lie_neg, ← neg_add] at h
      exact (neg_injective h).symm
    rw [hjac]
    exact congrArg (fun z ↦ eval₂ c.val z g) (by
      simpa [Nat.add_comm] using iterRightBracket_add_right ⁅x, y⁆ g 1 k)

private lemma ind₂_lie_eq_zero_of_twoCocycle {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [CharP R p] {L : Type v} [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]
    (c : ScalarTwoCocycle R L) (x y g : L) :
    ind₂ p R c.val ⁅x, y⁆ g = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h1 : iterAdAction g c.val p x y = eval₂ c.val (iterRightBracket ⁅x, y⁆ g (p - 1)) g := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1]
    exact iterAdAction_cocycle_succ c g (p - 1) x y
  have h2 : iterAdAction g c.val p x y =
      eval₂ c.val x (iterRightBracket y g p) + eval₂ c.val (iterRightBracket x g p) y := by
    rw [iterAdAction_leibniz, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iterRightBracket_zero]
    have hhead :
        ∑ j ∈ Finset.range p,
          ((p.choose j : ℕ) : R) *
            eval₂ c.val (iterRightBracket x g j) (iterRightBracket y g (p - j)) =
        eval₂ c.val x (iterRightBracket y g p) := by
      rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [Nat.sub_add_cancel hp1],
        Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        iterRightBracket_zero]
      have hmid :
          ∑ j ∈ Finset.range (p - 1),
            ((p.choose (j + 1) : ℕ) : R) *
              eval₂ c.val (iterRightBracket x g (j + 1))
                (iterRightBracket y g (p - (j + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
        rw [(CharP.cast_eq_zero_iff R p _).mpr hdvd, zero_mul]
      rw [hmid, zero_add]
    rw [hhead]
  rw [iterRightBracket_prime_eq (R := R), iterRightBracket_prime_eq (R := R)] at h2
  have h3 : eval₂ c.val x ⁅y, TauCeti.RestrictedLieAlgebra.pMap R p g⁆ +
      eval₂ c.val ⁅x, TauCeti.RestrictedLieAlgebra.pMap R p g⁆ y =
      eval₂ c.val ⁅x, y⁆ (TauCeti.RestrictedLieAlgebra.pMap R p g) := by
    have hcoc := iterAdAction_cocycle_one c (TauCeti.RestrictedLieAlgebra.pMap R p g) x y
    simp only [iterAdAction] at hcoc
    rw [add_comm, hcoc]
  rw [ind₂_def, ← h3, ← h2, h1, sub_self]

end ConnectingHelpers

/-! ### Hochschild Six-Term Exact Sequence -/

section SixTermExactSequence

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]
  (L : Type v) [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- Inclusion `H^1_*(L; R) →ₗ[R] H^1(L; R)`. -/
def firstInclusion : RestrictedFirstCohomology p R L →ₗ[R] ScalarFirstCohomology R L where
  toFun ψ :=
    ⟨ψ.val, (mem_scalarFirstCohomology_iff R L ψ.val).mpr
      ((mem_restrictedFirstCohomology_iff p R L ψ.val).mp ψ.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem firstInclusion_apply (ψ : RestrictedFirstCohomology p R L) :
    (firstInclusion p R L ψ : ScalarOneCochain R L) = ψ.val := (rfl)

/-- `firstInclusion` is injective. -/
theorem firstInclusion_injective : Function.Injective (firstInclusion p R L) := by
  intro ψ₁ ψ₂ h
  apply Subtype.ext
  have hval := congrArg Subtype.val h
  simpa [firstInclusion_apply] using hval

/-- `ker(firstInclusion) = ⊥`. -/
theorem ker_firstInclusion : LinearMap.ker (firstInclusion p R L) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (firstInclusion_injective p R L)

/-- Map `H^1(L; R) →ₗ[R] Hom_Fr(L, R)` sending `ψ` to `g ↦ ψ(g^[p])`. -/
def firstToFrobenius : ScalarFirstCohomology R L →ₗ[R] FrobeniusHom p R L R where
  toFun ψ :=
    { toFun := ind₁ p R ψ.val
      map_add' g h := by
        have hcomp := (isPhiCompatible_iff p R _ _).mp (isPhiCompatible_ind₁ p R ψ.val)
        have hd : d₁Pos R L ψ.val = 0 := LinearMap.mem_ker.mp ψ.property
        have hadd := hcomp.2 g h
        rw [hd, phiCompatSum_zero, add_zero] at hadd
        exact hadd
      map_smul' a g := by
        have hcomp := (isPhiCompatible_iff p R _ _).mp (isPhiCompatible_ind₁ p R ψ.val)
        simpa [frobenius_def] using hcomp.1 a g }
  map_add' ψ₁ ψ₂ := by
    ext g
    simp [ind₁_def]
  map_smul' a ψ := by
    ext g
    simp [ind₁_def]

@[simp]
theorem firstToFrobenius_apply (ψ : ScalarFirstCohomology R L) (g : L) :
    firstToFrobenius p R L ψ g = toDual R L ψ.val (TauCeti.RestrictedLieAlgebra.pMap R p g) := by
  change ind₁ p R ψ.val g = toDual R L ψ.val (TauCeti.RestrictedLieAlgebra.pMap R p g)
  rw [ind₁_def]

/-- Exactness at `H^1(L; R)`: `range(firstInclusion) = ker(firstToFrobenius)`. -/
theorem range_firstInclusion_eq_ker_firstToFrobenius :
    LinearMap.range (firstInclusion p R L) = LinearMap.ker (firstToFrobenius p R L) := by
  ext ψ
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨ψ', rfl⟩
    ext g
    rw [firstToFrobenius_apply, firstInclusion_apply, LinearMap.zero_apply]
    exact ((mem_restrictedFirstCohomology_iff p R L ψ'.val).mp ψ'.property).2 g
  · intro h
    have h1 := (mem_scalarFirstCohomology_iff R L ψ.val).mp ψ.property
    have h2 : ∀ g : L, toDual R L ψ.val (TauCeti.RestrictedLieAlgebra.pMap R p g) = 0 := fun g ↦ by
      simpa [firstToFrobenius_apply] using DFunLike.congr_fun h g
    exact ⟨⟨ψ.val, (mem_restrictedFirstCohomology_iff p R L ψ.val).mpr ⟨h1, h2⟩⟩, rfl⟩

/-- Map `Hom_Fr(L, R) →ₗ[R] Z^2_*(L; R)` sending `f ↦ (0, f)`. -/
def frobeniusToTwoCocycle : FrobeniusHom p R L R →ₗ[R] RestrictedTwoCocycle p R L where
  toFun f :=
    ⟨TwoCochain.ofFrobeniusHom p R L f,
      (mem_restrictedTwoCocycle_iff p R L _).mpr ⟨by simp, by funext g h; simp⟩⟩
  map_add' f₁ f₂ := Subtype.ext (map_add (TwoCochain.ofFrobeniusHom p R L) f₁ f₂)
  map_smul' a f := Subtype.ext (map_smul (TwoCochain.ofFrobeniusHom p R L) a f)

@[simp]
theorem coe_frobeniusToTwoCocycle (f : FrobeniusHom p R L R) :
    (frobeniusToTwoCocycle p R L f : TwoCochain p R L) = TwoCochain.ofFrobeniusHom p R L f :=
  (rfl)

/-- Map `Hom_Fr(L, R) →ₗ[R] H^2_*(L; R)` sending `f ↦ [(0, f)]`. -/
def frobeniusToSecond : FrobeniusHom p R L R →ₗ[R] RestrictedSecondCohomology p R L :=
  (restrictedSecondCohomologyMk p R L).comp (frobeniusToTwoCocycle p R L)

@[simp]
theorem frobeniusToSecond_apply (f : FrobeniusHom p R L R) :
    frobeniusToSecond p R L f =
      restrictedSecondCohomologyMk p R L (frobeniusToTwoCocycle p R L f) := (rfl)

/-- Exactness at `Hom_Fr(L, R)`: `range(firstToFrobenius) = ker(frobeniusToSecond)`. -/
theorem range_firstToFrobenius_eq_ker_frobeniusToSecond :
    LinearMap.range (firstToFrobenius p R L) = LinearMap.ker (frobeniusToSecond p R L) := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, frobeniusToSecond_apply,
    restrictedSecondCohomologyMk_eq_zero_iff]
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ.val, Subtype.ext (TwoCochain.ext ?_ ?_)⟩
    · rw [coe_d₁StarCocycle, d₁Star_cochain, coe_frobeniusToTwoCocycle,
        TwoCochain.ofFrobeniusHom_cochain]
      exact LinearMap.mem_ker.mp ψ.property
    · funext g
      rw [coe_d₁StarCocycle, d₁Star_map, coe_frobeniusToTwoCocycle,
        TwoCochain.ofFrobeniusHom_map, ind₁_def, firstToFrobenius_apply]
  · rintro ⟨ψ, hψ⟩
    have hco : d₁Pos R L ψ = 0 := by
      have h := congrArg (fun z : RestrictedTwoCocycle p R L ↦ z.val.cochain) hψ
      simpa [coe_d₁StarCocycle, d₁Star_cochain, coe_frobeniusToTwoCocycle,
        TwoCochain.ofFrobeniusHom_cochain] using h
    have hmap : ind₁ p R ψ = ⇑f := by
      have h := congrArg (fun z : RestrictedTwoCocycle p R L ↦ z.val.map) hψ
      simpa [coe_d₁StarCocycle, d₁Star_map, coe_frobeniusToTwoCocycle,
        TwoCochain.ofFrobeniusHom_map] using h
    refine ⟨⟨ψ, LinearMap.mem_ker.mpr hco⟩, ?_⟩
    ext g
    rw [firstToFrobenius_apply, ← ind₁_def]
    exact congrFun hmap g

/-- Forgetful map `H^2_*(L; R) →ₗ[R] H^2(L; R)` sending `[(φ, ω)] ↦ [φ]`. -/
def secondForget : RestrictedSecondCohomology p R L →ₗ[R] ScalarSecondCohomology R L :=
  restrictedSecondCohomologyLift p R L
    ((LieModule.Cohomology.secondCohomologyMk R L (TrivialLieModule R L R)).comp
      (RestrictedTwoCocycle.toScalarTwoCocycle p R L))
    fun ψ ↦ by
      rw [LinearMap.comp_apply, LieModule.Cohomology.secondCohomologyMk_eq_zero_iff]
      refine ⟨-ψ, Subtype.ext ?_⟩
      rw [LieModule.Cohomology.coe_d₁₂Cocycle, RestrictedTwoCocycle.coe_toScalarTwoCocycle,
        coe_d₁StarCocycle, d₁Star_cochain, d₁Pos_def, map_neg, LinearMap.neg_apply]

@[simp]
theorem secondForget_mk (z : RestrictedTwoCocycle p R L) :
    secondForget p R L (restrictedSecondCohomologyMk p R L z) =
      LieModule.Cohomology.secondCohomologyMk R L (TrivialLieModule R L R)
        (RestrictedTwoCocycle.toScalarTwoCocycle p R L z) := (rfl)

/-- Exactness at `H^2_*(L; R)`: `range(frobeniusToSecond) = ker(secondForget)`. -/
theorem range_frobeniusToSecond_eq_ker_secondForget :
    LinearMap.range (frobeniusToSecond p R L) = LinearMap.ker (secondForget p R L) := by
  ext q
  obtain ⟨z, rfl⟩ := restrictedSecondCohomologyMk_surjective p R L q
  simp only [LinearMap.mem_range, LinearMap.mem_ker, secondForget_mk,
    LieModule.Cohomology.secondCohomologyMk_eq_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    rw [frobeniusToSecond_apply, restrictedSecondCohomologyMk_eq_iff] at hf
    obtain ⟨ψ, hψ⟩ := hf
    refine ⟨ψ, Subtype.ext ?_⟩
    have hco : (0 : ScalarTwoCochain R L) - z.val.cochain = d₁Pos R L ψ := by
      have h := congrArg (fun w : RestrictedTwoCocycle p R L ↦ w.val.cochain) hψ
      simpa [AddSubgroupClass.coe_sub, TwoCochain.sub_cochain, coe_frobeniusToTwoCocycle,
        TwoCochain.ofFrobeniusHom_cochain, coe_d₁StarCocycle, d₁Star_cochain] using h
    rw [zero_sub] at hco
    rw [LieModule.Cohomology.coe_d₁₂Cocycle, RestrictedTwoCocycle.coe_toScalarTwoCocycle]
    have hneg := congrArg Neg.neg hco
    simpa [d₁Pos_def] using hneg.symm
  · rintro ⟨ψ, hψ⟩
    have hco : z.val.cochain = d₁Pos R L (-ψ) := by
      have hv := congrArg Subtype.val hψ
      rw [LieModule.Cohomology.coe_d₁₂Cocycle, RestrictedTwoCocycle.coe_toScalarTwoCocycle] at hv
      rw [d₁Pos_def, LinearMap.neg_apply, map_neg, neg_neg, hv]
    obtain ⟨_, f, hxf⟩ := twoCochain_swap_of_d₁Pos p R L z.val (-ψ) hco
    refine ⟨f, ?_⟩
    rw [frobeniusToSecond_apply, restrictedSecondCohomologyMk_eq_iff]
    refine ⟨ψ, Subtype.ext ?_⟩
    rw [AddSubgroupClass.coe_sub, coe_frobeniusToTwoCocycle, coe_d₁StarCocycle, hxf, map_neg]
    abel

/-- Cocycle-level connecting map `Z^2(L; R) →ₗ[R] Hom_Fr(L, H^1(L; R))` sending `c` to
`g ↦ (h ↦ ind₂ c h g)`. -/
def connectingDeltaCocycle :
    ScalarTwoCocycle R L →ₗ[R] FrobeniusHom p R L (ScalarFirstCohomology R L) where
  toFun c :=
    { toFun g :=
        ⟨(toDual R L).symm
            { toFun h := ind₂ p R c.val h g
              map_add' h₁ h₂ :=
                ((isZetaCompatible_iff p R _ _).mp (isZetaCompatible_ind₂ p R c.val)).1 h₁ h₂ g
              map_smul' a h := by
                have hcomp := (isZetaCompatible_iff p R _ _).mp (isZetaCompatible_ind₂ p R c.val)
                simpa [smul_eq_mul] using hcomp.2.1 a h g },
          (mem_scalarFirstCohomology_iff R L _).mpr fun x y ↦ by
            simpa using ind₂_lie_eq_zero_of_twoCocycle c x y g⟩
      map_add' g₁ g₂ := by
        apply Subtype.ext
        apply (toDual R L).injective
        ext h
        have hcomp :=
          ((isZetaCompatible_iff p R _ _).mp (isZetaCompatible_ind₂ p R c.val)).2.2.2 h g₁ g₂
        rw [(mem_scalarTwoCocycle_iff_d₂Pos_eq_zero R L c.val).mp c.property,
          zetaCompatSum_zero, sub_zero] at hcomp
        simpa using hcomp
      map_smul' a g := by
        apply Subtype.ext
        apply (toDual R L).injective
        ext h
        have hcomp :=
          ((isZetaCompatible_iff p R _ _).mp (isZetaCompatible_ind₂ p R c.val)).2.2.1 a h g
        simpa [frobenius_def, smul_eq_mul] using hcomp }
  map_add' c₁ c₂ := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    apply (toDual R L).injective
    ext h
    simpa using ind₂_add p R c₁.val c₂.val h g
  map_smul' a c := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    apply (toDual R L).injective
    ext h
    simpa [smul_eq_mul] using ind₂_smul p R a c.val h g

theorem connectingDeltaCocycle_apply (c : ScalarTwoCocycle R L) (g h : L) :
    toDual R L (connectingDeltaCocycle p R L c g).val h = ind₂ p R c.val h g := by
  change toDual R L ((toDual R L).symm _) h = ind₂ p R c.val h g
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The connecting homomorphism `Δ : H^2(L; R) →ₗ[R] Hom_Fr(L, H^1(L; R))` of the Hochschild
six-term exact sequence. -/
def connectingDelta :
    ScalarSecondCohomology R L →ₗ[R] FrobeniusHom p R L (ScalarFirstCohomology R L) :=
  LieModule.Cohomology.secondCohomologyLift R L (TrivialLieModule R L R)
    (connectingDeltaCocycle p R L) fun ψ ↦ by
      apply LinearMap.ext
      intro g
      apply Subtype.ext
      apply (toDual R L).injective
      ext h
      have hco : (LieModule.Cohomology.d₁₂Cocycle R L (TrivialLieModule R L R) ψ).val =
          d₁Pos R L (-ψ) := by
        rw [LieModule.Cohomology.coe_d₁₂Cocycle, d₁Pos_def, LinearMap.neg_apply, map_neg, neg_neg]
      rw [connectingDeltaCocycle_apply, hco, ind₂_d₁Pos]
      simp

theorem connectingDelta_mk_apply (c : ScalarTwoCocycle R L) (g h : L) :
    toDual R L
        (connectingDelta p R L
          (LieModule.Cohomology.secondCohomologyMk R L (TrivialLieModule R L R) c) g).val h =
      ind₂ p R c.val h g := by
  rw [connectingDelta, LieModule.Cohomology.secondCohomologyLift_mk, connectingDeltaCocycle_apply]

/-- Exactness at `H^2(L; R)` for free `R`-Lie algebras (in particular over any field):
`range(secondForget) = ker(connectingDelta)`. -/
theorem range_secondForget_eq_ker_connectingDelta [Module.Free R L] :
    LinearMap.range (secondForget p R L) = LinearMap.ker (connectingDelta p R L) := by
  ext q
  obtain ⟨c, rfl⟩ :=
    LieModule.Cohomology.secondCohomologyMk_surjective R L (TrivialLieModule R L R) q
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨z, rfl⟩ := restrictedSecondCohomologyMk_surjective p R L q'
    rw [secondForget_mk] at hq'
    rw [← hq']
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    apply (toDual R L).injective
    ext h
    rw [connectingDelta_mk_apply, RestrictedTwoCocycle.coe_toScalarTwoCocycle]
    have hind := ((mem_restrictedTwoCocycle_iff p R L z.val).mp z.property).2
    simpa using congrFun (congrFun hind h) g
  · intro hker
    have hind : ind₂ p R c.val = 0 := by
      funext h g
      have h0 := congrArg (fun f : FrobeniusHom p R L (ScalarFirstCohomology R L) ↦
        toDual R L (f g).val h) hker
      rw [connectingDelta_mk_apply] at h0
      simpa using h0
    obtain ⟨ω, hω⟩ := exists_isPhiCompatible_of_mem_twoCocycle p R c
    let z : RestrictedTwoCocycle p R L :=
      ⟨⟨c.val, ω, hω⟩, (mem_restrictedTwoCocycle_iff p R L _).mpr
        ⟨(mem_scalarTwoCocycle_iff_d₂Pos_eq_zero R L c.val).mp c.property, hind⟩⟩
    refine ⟨restrictedSecondCohomologyMk p R L z, ?_⟩
    rw [secondForget_mk]
    exact congrArg (LieModule.Cohomology.secondCohomologyMk R L (TrivialLieModule R L R))
      (Subtype.ext rfl)

/-! #### Decoupled Exact Sequence and Dimension Formula -/

/-- When `⟨L^[p]⟩ ≤ [L, L]`, the map `firstToFrobenius : H^1(L; R) → Hom_Fr(L, R)` vanishes. -/
theorem firstToFrobenius_eq_zero
    (hp_le : pSpan p R L ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule) :
    firstToFrobenius p R L = 0 := by
  apply LinearMap.ext
  intro ψ
  ext g
  rw [LinearMap.zero_apply, LinearMap.zero_apply, firstToFrobenius_apply]
  exact derivedSeries_one_le_ker_toDual R L ψ (hp_le (pMap_mem_pSpan p R L g))

/-- When `⟨L^[p]⟩ ≤ [L, L]`, `firstInclusion` is an `R`-linear isomorphism
`H^1_*(L; R) ≃ₗ[R] H^1(L; R)`. -/
noncomputable def firstInclusionEquiv
    (hp_le : pSpan p R L ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule) :
    RestrictedFirstCohomology p R L ≃ₗ[R] ScalarFirstCohomology R L :=
  LinearEquiv.ofBijective (firstInclusion p R L)
    ⟨firstInclusion_injective p R L, by
      rw [← LinearMap.range_eq_top, range_firstInclusion_eq_ker_firstToFrobenius,
        firstToFrobenius_eq_zero p R L hp_le, LinearMap.ker_zero]⟩

@[simp]
theorem firstInclusionEquiv_apply
    (hp_le : pSpan p R L ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule)
    (ψ : RestrictedFirstCohomology p R L) :
    firstInclusionEquiv p R L hp_le ψ = firstInclusion p R L ψ := (rfl)

/-- When `⟨L^[p]⟩ ≤ [L, L]`, `frobeniusToSecond : Hom_Fr(L, R) → H^2_*(L; R)` is injective. -/
theorem frobeniusToSecond_injective
    (hp_le : pSpan p R L ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule) :
    Function.Injective (frobeniusToSecond p R L) := by
  rw [← LinearMap.ker_eq_bot, ← range_firstToFrobenius_eq_ker_frobeniusToSecond,
    firstToFrobenius_eq_zero p R L hp_le, LinearMap.range_zero]

/-- When `L` is free over `R` and the connecting map `Δ` vanishes,
`secondForget : H^2_*(L; R) → H^2(L; R)` is surjective. -/
theorem secondForget_surjective [Module.Free R L]
    (hdelta : connectingDelta p R L = 0) :
    Function.Surjective (secondForget p R L) := by
  rw [← LinearMap.range_eq_top, range_secondForget_eq_ker_connectingDelta, hdelta,
    LinearMap.ker_zero]

end SixTermExactSequence

section DimensionFormula

variable (p : ℕ) (K : Type u) [Fact p.Prime] [Field K] [CharP K p]

/-- Over a field `K` of characteristic `p`, `dim_K Hom_Fr(L, K) = dim_K L` when `L` is
finite-dimensional. -/
theorem finrank_frobeniusHom_eq (L : Type v) [AddCommGroup L] [Module K L] [Module.Finite K L] :
    Module.finrank K (FrobeniusHom p K L K) = Module.finrank K L := by
  let b := Module.finBasis K L
  rw [Module.finrank_eq_card_basis (frobeniusDualBasis p K b), Fintype.card_fin]

variable (L : Type v) [LieRing L] [LieAlgebra K L] [TauCeti.RestrictedLieAlgebra K L p]

/-- **Dimension formula for the decoupled short exact sequence**: over a field `K` of prime
characteristic `p`, if `L` is finite-dimensional, `⟨L^[p]⟩ ≤ [L, L]`, and `Δ = 0`, then
`dim_K H^2_*(L; K) = dim_K Hom_Fr(L, K) + dim_K H^2(L; K)`. -/
theorem finrank_restrictedSecondCohomology_eq [Module.Finite K L]
    (hp_le : pSpan p K L ≤ (LieAlgebra.derivedSeries K L 1).toSubmodule)
    (hdelta : connectingDelta p K L = 0) :
    Module.finrank K (RestrictedSecondCohomology p K L) =
      Module.finrank K (FrobeniusHom p K L K) + Module.finrank K (ScalarSecondCohomology K L) := by
  have : Module.Finite K (FrobeniusHom p K L K) :=
    Module.Finite.of_basis (frobeniusDualBasis p K (Module.finBasis K L))
  have : Module.Finite K (TrivialLieModule K L K) :=
    Module.Finite.equiv (TrivialLieModule.equiv K L K).symm
  have : Module.Finite K (ScalarTwoCochain K L) := inferInstance
  have : Module.Finite K (ScalarSecondCohomology K L) := inferInstance
  have hker_eq : LinearMap.ker (secondForget p K L) = LinearMap.range (frobeniusToSecond p K L) :=
    (range_frobeniusToSecond_eq_ker_secondForget p K L).symm
  have hsurj : Function.Surjective (secondForget p K L) :=
    secondForget_surjective p K L hdelta
  have hinj : Function.Injective (frobeniusToSecond p K L) :=
    frobeniusToSecond_injective p K L hp_le
  have : Module.Finite K (LinearMap.ker (secondForget p K L)) := by
    rw [hker_eq]
    exact Module.Finite.range (frobeniusToSecond p K L)
  have : Module.Finite K (RestrictedSecondCohomology p K L) := by
    have hquot : Module.Finite K
        (RestrictedSecondCohomology p K L ⧸ LinearMap.ker (secondForget p K L)) :=
      Module.Finite.equiv (secondForget p K L).quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (secondForget p K L))
  have hrank := LinearMap.finrank_range_add_finrank_ker (secondForget p K L)
  have hrange_finrank : Module.finrank K (LinearMap.range (secondForget p K L)) =
      Module.finrank K (ScalarSecondCohomology K L) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact finrank_top K (ScalarSecondCohomology K L)
  have hker_finrank : Module.finrank K (LinearMap.ker (secondForget p K L)) =
      Module.finrank K (FrobeniusHom p K L K) := by
    rw [hker_eq]
    exact LinearMap.finrank_range_of_inj hinj
  rw [← hrank, hrange_finrank, hker_finrank, add_comm]

end DimensionFormula

end LieAlgebra.RestrictedCohomology
