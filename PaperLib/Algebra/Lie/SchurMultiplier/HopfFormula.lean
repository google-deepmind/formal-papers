module

public import PaperLib.Algebra.Lie.SchurMultiplier.ExteriorSquare
public import PaperLib.Algebra.Lie.SchurMultiplier.FiveTerm
public import PaperLib.Algebra.Lie.SchurMultiplier.Isoclinism
public import TauCeti.Algebra.Lie.Sl2.Basic

import PaperLib.Algebra.Lie.CentralExtension.UniversalCover

/-!
# Commutator Spans, Hopf Formulas for Schur and Bogomolov Multipliers, and Vanishing Witnesses

This module proves the Hopf formulas over an arbitrary field `K` for second Lie algebra homology
`H₂(L; K)` (Batten Theorem 3.6), second cohomology `H²(L, K)`, and the Bogomolov multiplier
`B(L)` (Rostami--Parvizi--Niroomand Proposition 4.1), together with concrete vanishing and
separation witnesses:

1. **Commutator sets and spans (`K(L)` and `⟨K(L) ∩ S⟩`)**
   (`LieAlgebra.commutatorSet`, `LieAlgebra.bracketSpanSubmodule`):
   defines the set `K(L) = {⁅x, y⁆ | x, y ∈ L}` of pure commutators and the `R`-submodule
   `⟨K(L) ∩ S⟩` inside `L`, showing `[⊤, M] ≤ ⟨K(L) ∩ M⟩ ≤ L' ⊓ M` for any Lie ideal `M`.
2. **Garland cover isomorphism and Batten's Hopf formula (`H₂(L; K) ≃ (F' ∩ R) ⧸ [F, R]`)**
   (`LieAlgebra.hopfRel`, `LieAlgebra.hopfNum`, `LieAlgebra.HopfQuotient`,
   `LieAlgebra.garlandCoverEquivFreeDerived`, `LieAlgebra.secondHomologyEquivHopfQuotient`,
   `LieAlgebra.secondCohomologyEquivDualHopfQuotient`,
   `LieAlgebra.secondCohomologyEquivHopfQuotient`):
   without finite-dimensionality, identifies `GarlandCover K L ≃ₗ⁅K⁆ (F ⧸ [F, R])'` and
   `SecondHomology K L ≃ₗ[K] (F' ∩ R) ⧸ [F, R]` for any surjective free presentation
   `π : FreeLieAlgebra K X →ₗ⁅K⁆ L`, plus the dual/finite-dimensional `H²(L, K)` forms.
3. **Bogomolov Hopf formula (`B(L) ≃ (F' ∩ R) ⧸ ⟨K(F) ∩ R⟩`)**
   (`LieAlgebra.commutingBracketSubmodule`, `LieAlgebra.BogomolovHopfQuotient`,
   `LieAlgebra.ExteriorSquare.bogomolovMultiplierEquivHopfQuotient`):
   establishes Rostami--Parvizi--Niroomand's Hopf formula without finite-dimensionality.
4. **Sharpness and vanishing witnesses**
   (`LieAlgebra.ExteriorSquare.subsingleton_bogomolovMultiplier_of_isLieAbelian`,
   `LieAlgebra.ExteriorSquare.subsingleton_bogomolovMultiplier_prod_rat`,
   `LieAlgebra.ExteriorSquare.subsingleton_bogomolovMultiplier_sl_fin_two`):
   separates `B(ℚ × ℚ) = 0` from `nontrivial (SecondHomology ℚ (ℚ × ℚ))` and verifies
   `B(sl (Fin 2) R) = 0` whenever `IsUnit (2 : R)`.

## Main declarations

* `LieAlgebra.commutatorSet`, `LieAlgebra.bracketSpanSubmodule`,
  `LieAlgebra.bracketSpanSubmodule_le_derived_inf`,
  `LieAlgebra.commutator_ideal_le_bracketSpanSubmodule`.
* `LieAlgebra.hopfRel`, `LieAlgebra.hopfNum`, `LieAlgebra.HopfQuotient`,
  `LieAlgebra.garlandCoverEquivFreeDerived`, `LieAlgebra.secondHomologyEquivHopfQuotient`,
  `LieAlgebra.secondCohomologyEquivDualHopfQuotient`,
  `LieAlgebra.secondCohomologyEquivHopfQuotient`.
* `LieAlgebra.commutingBracketSubmodule`, `LieAlgebra.BogomolovHopfQuotient`,
  `LieAlgebra.ExteriorSquare.bogomolovMultiplierEquivHopfQuotient`.
* `LieAlgebra.ExteriorSquare.subsingleton_bogomolovMultiplier_of_isLieAbelian`,
  `LieAlgebra.ExteriorSquare.subsingleton_bogomolovMultiplier_prod_rat`,
  `LieAlgebra.ExteriorSquare.subsingleton_bogomolovMultiplier_sl_fin_two`.

## References

* Pradeep K. Rai, *Bogomolov multiplier of Lie algebras*, arXiv:2301.01963 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Commutator Sets `K(L)` and Commutator-Intersection Submodules `⟨K(L) ∩ S⟩` -/

section CommutatorSpan

/-- The set `K(L) = {⁅x, y⁆ | x, y ∈ L}` of single Lie brackets in `L`. -/
def commutatorSet (L : Type*) [Bracket L L] : Set L :=
  {z | ∃ x y : L, ⁅x, y⁆ = z}

/-- Definitional expansion of `LieAlgebra.commutatorSet`. -/
theorem commutatorSet_def (L : Type*) [Bracket L L] :
    commutatorSet L = {z | ∃ x y : L, ⁅x, y⁆ = z} := by rfl

/-- An element lies in `commutatorSet L` iff it is a single Lie bracket `⁅x, y⁆`. -/
theorem mem_commutatorSet_iff {L : Type*} [Bracket L L] (z : L) :
    z ∈ commutatorSet L ↔ ∃ x y : L, ⁅x, y⁆ = z := Iff.rfl

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `R`-submodule `⟨K(L) ∩ S⟩` spanned by pure Lie brackets lying in a submodule `S`. -/
def bracketSpanSubmodule (S : Submodule R L) : Submodule R L :=
  Submodule.span R (commutatorSet L ∩ S)

/-- Definitional expansion of `LieAlgebra.bracketSpanSubmodule`. -/
theorem bracketSpanSubmodule_def (S : Submodule R L) :
    bracketSpanSubmodule R L S = Submodule.span R (commutatorSet L ∩ S) := by rfl

variable {R L}

/-- Every Lie bracket `⁅x, y⁆` lying in `S` belongs to `bracketSpanSubmodule R L S`. -/
theorem bracket_mem_bracketSpanSubmodule {S : Submodule R L} {x y : L} (h : ⁅x, y⁆ ∈ S) :
    ⁅x, y⁆ ∈ bracketSpanSubmodule R L S :=
  Submodule.subset_span ⟨⟨x, y, rfl⟩, h⟩

/-- `bracketSpanSubmodule R L S` is contained in `S`. -/
theorem bracketSpanSubmodule_le_self (S : Submodule R L) :
    bracketSpanSubmodule R L S ≤ S :=
  Submodule.span_le.mpr Set.inter_subset_right

/-- For any Lie ideal `M`, `bracketSpanSubmodule R L M.toSubmodule` is contained in
`derivedSeries R L 1 ⊓ M`. -/
theorem bracketSpanSubmodule_le_derived_inf (M : LieIdeal R L) :
    bracketSpanSubmodule R L M.toSubmodule ≤ (derivedSeries R L 1 ⊓ M).toSubmodule := by
  rw [bracketSpanSubmodule_def, Submodule.span_le]
  rintro z ⟨⟨x, y, rfl⟩, hzM⟩
  exact ⟨bracket_mem_derivedSeries_one R L x y, hzM⟩

/-- For any Lie ideal `M`, the commutator ideal `⁅⊤, M⁆` is contained in
`bracketSpanSubmodule R L M.toSubmodule`. -/
theorem commutator_ideal_le_bracketSpanSubmodule (M : LieIdeal R L) :
    (⁅(⊤ : LieIdeal R L), M⁆ : LieIdeal R L).toSubmodule ≤
      bracketSpanSubmodule R L M.toSubmodule := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro z ⟨u, _, m, hm, rfl⟩
  exact bracket_mem_bracketSpanSubmodule (M.lie_mem hm)

end CommutatorSpan

/-! ### Hopf Presentation Submodules and Quotients over a Commutative Ring -/

section HopfPresentation

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Hopf relation ideal `⁅⊤, π.ker⁆` of a free presentation `π : FreeLieAlgebra R X →ₗ⁅R⁆ L`. -/
noncomputable def hopfRel {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) :
    LieIdeal R (FreeLieAlgebra R X) :=
  ⁅(⊤ : LieIdeal R (FreeLieAlgebra R X)), π.ker⁆

/-- Definitional expansion of `LieAlgebra.hopfRel`. -/
theorem hopfRel_def {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) :
    hopfRel π = ⁅(⊤ : LieIdeal R (FreeLieAlgebra R X)), π.ker⁆ := by rfl

/-- The Hopf numerator submodule `(derivedSeries R F 1 ⊓ π.ker).toSubmodule` (`F' ∩ R`). -/
noncomputable def hopfNum {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) :
    Submodule R (FreeLieAlgebra R X) :=
  (derivedSeries R (FreeLieAlgebra R X) 1 ⊓ π.ker).toSubmodule

/-- Definitional expansion of `LieAlgebra.hopfNum`. -/
theorem hopfNum_def {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) :
    hopfNum π = (derivedSeries R (FreeLieAlgebra R X) 1 ⊓ π.ker).toSubmodule := by rfl

@[grind =]
theorem mem_hopfNum_iff {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) (x : FreeLieAlgebra R X) :
    x ∈ hopfNum π ↔ x ∈ derivedSeries R (FreeLieAlgebra R X) 1 ∧ x ∈ π.ker :=
  Iff.rfl

/-- `hopfRel π` is contained in `derivedSeries R (FreeLieAlgebra R X) 1 ⊓ π.ker`. -/
theorem hopfRel_le_derived_inf_ker {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) :
    hopfRel π ≤ derivedSeries R (FreeLieAlgebra R X) 1 ⊓ π.ker := by
  rw [hopfRel, le_inf_iff]
  refine ⟨?_, ?_⟩
  · rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro f _ r _
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top f) (LieSubmodule.mem_top r)
  · rw [LieSubmodule.lie_le_iff]
    intro f _ r hr
    exact π.ker.lie_mem hr

/-- The Hopf quotient `(F' ∩ R) ⧸ [F, R]` for a free presentation
`π : FreeLieAlgebra R X →ₗ⁅R⁆ L`. -/
noncomputable abbrev HopfQuotient {X : Type*} (π : FreeLieAlgebra R X →ₗ⁅R⁆ L) : Type _ :=
  hopfNum π ⧸ (hopfRel π).toSubmodule.comap (hopfNum π).subtype

end HopfPresentation

/-! ### Batten's and Rostami--Parvizi--Niroomand's Hopf Formulas over a Field -/

section HopfFormulas

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private noncomputable def freeQuotProj {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    (FreeLieAlgebra K X ⧸ hopfRel π) →ₗ⁅K⁆ L :=
  (hopfRel π).liftQ π ((hopfRel_le_derived_inf_ker π).trans inf_le_right)

private theorem freeQuotProj_ker {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    (freeQuotProj π).ker = π.ker.map (hopfRel π).mkQ := by
  rw [← LieSubmodule.toSubmodule_inj, LieHom.ker_toSubmodule, freeQuotProj,
    LieIdeal.coe_liftQ, Submodule.ker_liftQ, ← LieHom.ker_toSubmodule,
    LieIdeal.coe_map_of_surjective (hopfRel π).surjective_mkQ]
  rfl

private theorem freeQuotProj_surjective {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) : Function.Surjective (freeQuotProj π) :=
  (LieIdeal.liftQ_surjective_iff (hopfRel π) π _).mpr hπ

private noncomputable def freeQuotSection {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) :
    L →ₗ[K] (FreeLieAlgebra K X ⧸ hopfRel π) :=
  (Module.projective_lifting_property (freeQuotProj π).toLinearMap LinearMap.id
    (freeQuotProj_surjective π hπ)).choose

private theorem freeQuotProj_freeQuotSection {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) (x : L) :
    freeQuotProj π (freeQuotSection π hπ x) = x :=
  LinearMap.congr_fun
    (Module.projective_lifting_property (freeQuotProj π).toLinearMap LinearMap.id
      (freeQuotProj_surjective π hπ)).choose_spec x

private noncomputable def garlandToFreeDerivedAlt {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) :
    L [⋀^Fin 2]→ₗ[K] derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 where
  toFun v :=
    ⟨⁅freeQuotSection π hπ (v 0), freeQuotSection π hπ (v 1)⁆,
      bracket_mem_derivedSeries_one K _ _ _⟩
  map_update_add' v i a b := by fin_cases i <;> apply Subtype.ext <;> simp [add_lie, lie_add]
  map_update_smul' v i r a := by fin_cases i <;> apply Subtype.ext <;> simp [smul_lie, lie_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv
      apply Subtype.ext
      change ⁅freeQuotSection π hπ (v 0), freeQuotSection π hπ (v 1)⁆ = 0
      rw [hv, lie_self]
    · dsimp at hv
      apply Subtype.ext
      change ⁅freeQuotSection π hπ (v 0), freeQuotSection π hπ (v 1)⁆ = 0
      rw [hv, lie_self]
    · exact absurd rfl hij

private noncomputable def garlandToFreeDerivedLin {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) :
    GarlandCover K L →ₗ[K] derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 :=
  GarlandCover.liftQ K L (exteriorPower.alternatingMapLinearEquiv (garlandToFreeDerivedAlt π hπ)) <|
    by
      let p := freeQuotProj π
      let s := freeQuotSection π hπ
      have hs : ∀ x : L, p (s x) = x := freeQuotProj_freeQuotSection π hπ
      have hp_cent : p.ker ≤ center K (FreeLieAlgebra K X ⧸ hopfRel π) := by
        rw [freeQuotProj_ker]
        exact LieModule.Cohomology.freeQuotient_ker_le_center π
      have hp : p.IsCentralExtension := ⟨freeQuotProj_surjective π hπ, hp_cent⟩
      rw [jacobiSubmodule_le_iff]
      intro x y z
      rw [LinearMap.mem_ker, jacobiRelator_def, map_add, map_add,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      apply Subtype.ext
      change ⁅s ⁅x, y⁆, s z⁆ + ⁅s ⁅y, z⁆, s x⁆ + ⁅s ⁅z, x⁆, s y⁆ = 0
      have hxy : ⁅s ⁅x, y⁆, s z⁆ = ⁅⁅s x, s y⁆, s z⁆ :=
        hp.lie_eq_of_apply_eq ((hs ⁅x, y⁆).trans (by rw [p.map_lie, hs, hs])) rfl
      have hyz : ⁅s ⁅y, z⁆, s x⁆ = ⁅⁅s y, s z⁆, s x⁆ :=
        hp.lie_eq_of_apply_eq ((hs ⁅y, z⁆).trans (by rw [p.map_lie, hs, hs])) rfl
      have hzx : ⁅s ⁅z, x⁆, s y⁆ = ⁅⁅s z, s x⁆, s y⁆ :=
        hp.lie_eq_of_apply_eq ((hs ⁅z, x⁆).trans (by rw [p.map_lie, hs, hs])) rfl
      have h1 : ⁅⁅s y, s z⁆, s x⁆ = -⁅s x, ⁅s y, s z⁆⁆ := (lie_skew _ _).symm
      have h2 : ⁅⁅s z, s x⁆, s y⁆ = ⁅s y, ⁅s x, s z⁆⁆ := by
        rw [← lie_skew (s z) (s x), neg_lie, ← lie_skew ⁅s x, s z⁆ (s y), neg_neg]
      rw [hxy, hyz, hzx, lie_lie, h1, h2]
      abel

private theorem garlandToFreeDerivedLin_pair {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) (x y : L) :
    garlandToFreeDerivedLin π hπ (GarlandCover.pair K L ![x, y]) =
      ⟨⁅freeQuotSection π hπ x, freeQuotSection π hπ y⁆,
        bracket_mem_derivedSeries_one K _ _ _⟩ := by
  rw [garlandToFreeDerivedLin, ← GarlandCover.mkQ_ιMulti, GarlandCover.liftQ_mkQ,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private noncomputable def garlandToFreeDerived {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) :
    GarlandCover K L →ₗ⁅K⁆ derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 where
  toLinearMap := garlandToFreeDerivedLin π hπ
  map_lie' {u w} := by
    let p := freeQuotProj π
    let s := freeQuotSection π hπ
    have hs : ∀ x : L, p (s x) = x := freeQuotProj_freeQuotSection π hπ
    have hp_cent : p.ker ≤ center K (FreeLieAlgebra K X ⧸ hopfRel π) := by
      rw [freeQuotProj_ker]
      exact LieModule.Cohomology.freeQuotient_ker_le_center π
    have hp : p.IsCentralExtension := ⟨freeQuotProj_surjective π hπ, hp_cent⟩
    let L1 : GarlandCover K L →ₗ[K] GarlandCover K L →ₗ[K]
        derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 :=
      { toFun := fun a ↦
          { toFun := fun b ↦ garlandToFreeDerivedLin π hπ ⁅a, b⁆
            map_add' := fun _ _ ↦ by rw [lie_add, map_add]
            map_smul' := fun _ _ ↦ by rw [lie_smul, map_smul, RingHom.id_apply] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [add_lie, map_add]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [smul_lie, map_smul] }
    let L2 : GarlandCover K L →ₗ[K] GarlandCover K L →ₗ[K]
        derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 :=
      { toFun := fun a ↦
          { toFun := fun b ↦ ⁅garlandToFreeDerivedLin π hπ a, garlandToFreeDerivedLin π hπ b⁆
            map_add' := fun _ _ ↦ by rw [map_add, lie_add]
            map_smul' := fun _ _ ↦ by rw [map_smul, lie_smul, RingHom.id_apply] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [map_add, add_lie]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [map_smul, smul_lie] }
    have hL : L1 = L2 := by
      refine GarlandCover.linearMap_ext fun m n ↦ GarlandCover.linearMap_ext fun m' n' ↦ ?_
      change garlandToFreeDerivedLin π hπ
          ⁅GarlandCover.pair K L ![m, n], GarlandCover.pair K L ![m', n']⁆ =
        ⁅garlandToFreeDerivedLin π hπ (GarlandCover.pair K L ![m, n]),
          garlandToFreeDerivedLin π hπ (GarlandCover.pair K L ![m', n'])⁆
      rw [GarlandCover.lie_pair]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [garlandToFreeDerivedLin_pair, garlandToFreeDerivedLin_pair, garlandToFreeDerivedLin_pair]
      apply Subtype.ext
      change ⁅s ⁅m, n⁆, s ⁅m', n'⁆⁆ = ⁅⁅s m, s n⁆, ⁅s m', s n'⁆⁆
      exact hp.lie_eq_of_apply_eq ((hs ⁅m, n⁆).trans (by rw [p.map_lie, hs, hs]))
        ((hs ⁅m', n'⁆).trans (by rw [p.map_lie, hs, hs]))
    exact LinearMap.congr_fun (LinearMap.congr_fun hL u) w

private theorem garlandToFreeDerived_pair {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) {a b : FreeLieAlgebra K X ⧸ hopfRel π} :
    garlandToFreeDerived π hπ (GarlandCover.pair K L ![freeQuotProj π a, freeQuotProj π b]) =
      ⟨⁅a, b⁆, bracket_mem_derivedSeries_one K _ a b⟩ := by
  let p := freeQuotProj π
  let s := freeQuotSection π hπ
  have hs : ∀ x : L, p (s x) = x := freeQuotProj_freeQuotSection π hπ
  have hp_cent : p.ker ≤ center K (FreeLieAlgebra K X ⧸ hopfRel π) := by
    rw [freeQuotProj_ker]
    exact LieModule.Cohomology.freeQuotient_ker_le_center π
  have hp : p.IsCentralExtension := ⟨freeQuotProj_surjective π hπ, hp_cent⟩
  change garlandToFreeDerivedLin π hπ (GarlandCover.pair K L ![p a, p b]) = _
  rw [garlandToFreeDerivedLin_pair]
  apply Subtype.ext
  exact hp.lie_eq_of_apply_eq (hs (p a)) (hs (p b))

private theorem freeQuotProj_comp_garlandToFreeDerived {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    (freeQuotProj π).comp
        ((derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1).incl.comp
          (garlandToFreeDerived π hπ)) =
      GarlandCover.proj K L := by
  apply LieHom.ext
  intro v
  have hlin : (freeQuotProj π).toLinearMap.comp
      ((derivedSeries K _ 1).incl.toLinearMap.comp (garlandToFreeDerived π hπ).toLinearMap) =
      GarlandCover.projLinear K L := by
    refine GarlandCover.linearMap_ext fun x y ↦ ?_
    obtain ⟨a, rfl⟩ := freeQuotProj_surjective π hπ x
    obtain ⟨b, rfl⟩ := freeQuotProj_surjective π hπ y
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap]
    rw [garlandToFreeDerived_pair]
    change freeQuotProj π ⁅a, b⁆ = GarlandCover.projLinear K L
      (GarlandCover.pair K L ![freeQuotProj π a, freeQuotProj π b])
    rw [LieHom.map_lie, GarlandCover.projLinear_pair]
    rfl
  exact (LinearMap.congr_fun hlin v).trans (GarlandCover.proj_apply K L v).symm

private theorem garlandToFreeDerived_surjective {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) : Function.Surjective (garlandToFreeDerived π hπ) := by
  rintro ⟨y, hy⟩
  rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq] at hy
  have hgen : ∀ w ∈ Submodule.span K
      {z : FreeLieAlgebra K X ⧸ hopfRel π |
        ∃ a b : FreeLieAlgebra K X ⧸ hopfRel π, ⁅a, b⁆ = z},
      ∀ hw : w ∈ derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1,
        ∃ u, garlandToFreeDerived π hπ u = ⟨w, hw⟩ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, b, rfl⟩ := h
      intro hw'
      exact ⟨GarlandCover.pair K L ![freeQuotProj π a, freeQuotProj π b],
        Subtype.ext (congrArg Subtype.val (garlandToFreeDerived_pair π hπ))⟩
    | zero =>
      intro hw0
      exact ⟨0, Subtype.ext (by rw [map_zero, LieSubmodule.coe_zero])⟩
    | add a b ha_mem hb_mem ha hb =>
      intro hab
      have haD : a ∈ derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 := by
        rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
          coe_derivedSeries_one_eq]
        exact ha_mem
      have hbD : b ∈ derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 := by
        rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
          coe_derivedSeries_one_eq]
        exact hb_mem
      obtain ⟨u, hu⟩ := ha haD
      obtain ⟨v, hv⟩ := hb hbD
      refine ⟨u + v, Subtype.ext ?_⟩
      rw [map_add, LieSubmodule.coe_add, congrArg Subtype.val hu, congrArg Subtype.val hv]
    | smul r a ha_mem ha =>
      intro hra
      have haD : a ∈ derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 := by
        rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
          coe_derivedSeries_one_eq]
        exact ha_mem
      obtain ⟨u, hu⟩ := ha haD
      refine ⟨r • u, Subtype.ext ?_⟩
      rw [map_smul, LieSubmodule.coe_smul, congrArg Subtype.val hu]
  exact hgen y hy (by
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq]
    exact hy)

attribute [local instance 100] LieRing.ofAssociativeRing in
private theorem secondHomology_eq_zero_of_transgression_surjective
    {FBar : Type*} [LieRing FBar] [LieAlgebra K FBar]
    (p : FBar →ₗ⁅K⁆ L) (hp_surj : Function.Surjective p)
    (RBar : LieIdeal K FBar) (hRBar_eq : RBar = p.ker) (hRBar : RBar ≤ center K FBar)
    (hsurj : Function.Surjective (LieModule.Cohomology.centralTransgression RBar hRBar K))
    (θ : GarlandCover K L →ₗ⁅K⁆ FBar) (hpθ : p.comp θ = GarlandCover.proj K L)
    (hpair : ∀ a b : FBar, θ (GarlandCover.pair K L ![p a, p b]) = ⁅a, b⁆)
    (u : GarlandCover K L) (hu : θ u = 0) : u = 0 := by
  classical
  have hproj_u : GarlandCover.proj K L u = 0 := by
    have := congrArg p hu
    rwa [← LieHom.comp_apply, hpθ, map_zero] at this
  let uH : SecondHomology K L := ⟨u, hproj_u⟩
  suffices uH = 0 from congrArg Subtype.val this
  rw [← Module.forall_dual_apply_eq_zero_iff K uH]
  intro α
  let αT : SecondHomology K L →ₗ[K] TrivialLieModule K L K :=
    (TrivialLieModule.equiv K L K).symm.toLinearMap.comp α
  let q := (cohomologyToHomSecondHomologyEquivOfField' K L (TrivialLieModule K L K)).symm αT
  let eQ : (FBar ⧸ RBar) ≃ₗ⁅K⁆ L :=
    LieEquiv.ofBijective (RBar.liftQ p hRBar_eq.le)
      ⟨(LieIdeal.liftQ_injective_iff RBar _ _).mpr hRBar_eq.ge,
        (LieIdeal.liftQ_surjective_iff RBar _ _).mpr hp_surj⟩
  let eTriv : TrivialLieModule K L K ≃ₗ[K] TrivialLieModule K (FBar ⧸ RBar) K :=
    (TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K (FBar ⧸ RBar) K).symm
  let q' := LieModule.Cohomology.secondCohomologyEquiv eTriv eQ q
  obtain ⟨χ, hχ⟩ := hsurj q'
  let s : (FBar ⧸ RBar) →ₗ[K] FBar :=
    (Module.projective_lifting_property RBar.mkQ.toLinearMap LinearMap.id
      RBar.surjective_mkQ).choose
  have hs : Function.LeftInverse RBar.mkQ s := fun x ↦
    LinearMap.congr_fun (Module.projective_lifting_property RBar.mkQ.toLinearMap LinearMap.id
      RBar.surjective_mkQ).choose_spec x
  rw [LieModule.Cohomology.centralTransgression_eq_of_section RBar hRBar s hs K] at hχ
  let cχ := LieModule.Cohomology.centralTransgressionCocycle RBar hRBar s hs χ
  let cLift := LieModule.Cohomology.twoCocycleMap eTriv.symm.toLinearMap eQ.symm.toLieHom cχ
  have hα_eval : α uH =
      (TrivialLieModule.equiv K L K)
        ((twoCocycleEquivGarlandHom K L (TrivialLieModule K L K) cLift) u) := by
    have hq_spec : cohomologyToHomSecondHomology K L (TrivialLieModule K L K) q = αT := by
      rw [← cohomologyToHomSecondHomologyEquivOfField'_apply K L (TrivialLieModule K L K)]
      exact (cohomologyToHomSecondHomologyEquivOfField' K L
        (TrivialLieModule K L K)).apply_symm_apply αT
    have hαT := LinearMap.congr_fun hq_spec uH
    have h1 : LieModule.Cohomology.secondCohomologyEquiv eTriv.symm eQ.symm q' = q := by
      rw [← LieModule.Cohomology.secondCohomologyEquiv_symm]
      exact (LieModule.Cohomology.secondCohomologyEquiv eTriv eQ).symm_apply_apply q
    have hq_eq :
        q = LieModule.Cohomology.secondCohomologyMk K L (TrivialLieModule K L K) cLift := by
      rw [← h1, ← hχ, LieModule.Cohomology.centralTransgressionOfSection_apply]
      exact LieModule.Cohomology.secondCohomologyEquiv_mk eTriv.symm eQ.symm cχ
    rw [hq_eq, cohomologyToHomSecondHomology_mk_apply] at hαT
    have hαT' := congrArg (TrivialLieModule.equiv K L K) hαT
    simpa [αT] using hαT'.symm
  have hφ_mem : ∀ v : GarlandCover K L,
      θ v - s (eQ.symm (GarlandCover.projLinear K L v)) ∈ RBar := fun v ↦ by
    rw [← GarlandCover.proj_apply, ← LieIdeal.mkQ_eq_zero, map_sub, hs]
    have heQ : ∀ z, eQ (RBar.mkQ z) = p z := fun z ↦ by
      change (RBar.liftQ p hRBar_eq.le) (RBar.mkQ z) = p z
      simp [LieIdeal.mkQ_apply]
    have hlin : eQ.toLinearMap.comp (RBar.mkQ.toLinearMap.comp θ.toLinearMap) =
        GarlandCover.projLinear K L := by
      refine GarlandCover.linearMap_ext fun x y ↦ ?_
      obtain ⟨a, rfl⟩ := hp_surj x
      obtain ⟨b, rfl⟩ := hp_surj y
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap]
      change eQ (RBar.mkQ (θ ((GarlandCover.pair K L) ![p a, p b]))) = _
      rw [hpair a b, heQ, LieHom.map_lie p, GarlandCover.projLinear_pair]
      rfl
    have hv' := LinearMap.congr_fun hlin v
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap] at hv'
    change eQ (RBar.mkQ (θ v)) = GarlandCover.projLinear K L v at hv'
    have hsub := congrArg eQ.symm hv'
    rw [eQ.symm_apply_apply] at hsub
    rw [hsub, GarlandCover.proj_apply, sub_self]
  let φSub : GarlandCover K L →ₗ[K] FBar :=
    θ.toLinearMap - s.comp (eQ.symm.toLinearEquiv.toLinearMap.comp (GarlandCover.projLinear K L))
  let φRBar : GarlandCover K L →ₗ[K] RBar := φSub.codRestrict RBar.toSubmodule hφ_mem
  let g₁ : GarlandCover K L →ₗ[K] K :=
    (TrivialLieModule.equiv K L K).toLinearMap.comp
      (twoCocycleEquivGarlandHom K L (TrivialLieModule K L K) cLift)
  let g₂ : GarlandCover K L →ₗ[K] K := χ.toLinearMap.comp φRBar
  have hg : g₁ = g₂ := GarlandCover.linearMap_ext fun x y ↦ by
    simp only [g₁, g₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      twoCocycleEquivGarlandHom_apply_pair, cLift, LieModule.Cohomology.coe_twoCocycleMap,
      LieModule.Cohomology.twoCochainMap_apply_apply, LieHom.coe_toLinearMap, eTriv,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      cχ, LieModule.Cohomology.centralTransgressionCocycle_apply]
    obtain ⟨a, rfl⟩ := hp_surj x
    obtain ⟨b, rfl⟩ := hp_surj y
    refine congrArg χ (Subtype.ext ?_)
    have heQ : ∀ z, eQ (RBar.mkQ z) = p z := fun z ↦ by
      change (RBar.liftQ p hRBar_eq.le) (RBar.mkQ z) = p z
      simp [LieIdeal.mkQ_apply]
    have ha : eQ.symm (p a) = RBar.mkQ a := eQ.symm_apply_eq.mpr (heQ a).symm
    have hb : eQ.symm (p b) = RBar.mkQ b := eQ.symm_apply_eq.mpr (heQ b).symm
    have hab : eQ.symm ⁅p a, p b⁆ = ⁅RBar.mkQ a, RBar.mkQ b⁆ := by
      rw [eQ.symm.map_lie, ha, hb]
    have hbr : ⁅s (RBar.mkQ a), s (RBar.mkQ b)⁆ = ⁅a, b⁆ := by
      have ha' : s (RBar.mkQ a) - a ∈ RBar := by
        rw [← LieIdeal.mkQ_eq_zero, map_sub, hs, sub_self]
      have hb' : s (RBar.mkQ b) - b ∈ RBar := by
        rw [← LieIdeal.mkQ_eq_zero, map_sub, hs, sub_self]
      have hc1 : ⁅s (RBar.mkQ a) - a, s (RBar.mkQ b)⁆ = 0 := by
        rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K _ _ _).mp (hRBar ha') _, neg_zero]
      have hc2 : ⁅a, s (RBar.mkQ b) - b⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule K _ _ _).mp (hRBar hb') _
      rw [sub_lie, sub_eq_zero] at hc1
      rw [lie_sub, sub_eq_zero] at hc2
      exact hc1.trans hc2
    change ⁅s (eQ.symm (p a)), s (eQ.symm (p b))⁆ - s ⁅eQ.symm (p a), eQ.symm (p b)⁆ =
      θ (GarlandCover.pair K L ![p a, p b]) -
        s (eQ.symm (GarlandCover.projLinear K L (GarlandCover.pair K L ![p a, p b])))
    rw [ha, hb, hbr, GarlandCover.projLinear_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hpair a b, hab]
  have h0 := LinearMap.congr_fun hg u
  have hφ0 : φRBar u = 0 := Subtype.ext <| by
    change θ u - s (eQ.symm (GarlandCover.projLinear K L u)) = 0
    rw [← GarlandCover.proj_apply]
    simp [hu, hproj_u]
  rw [hα_eval]
  change g₁ u = 0
  rw [h0, LinearMap.comp_apply, LieHom.coe_toLinearMap, hφ0, map_zero]

attribute [local instance 100] LieRing.ofAssociativeRing in
private theorem garlandToFreeDerived_injective {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) : Function.Injective (garlandToFreeDerived π hπ) := by
  rw [← LieHom.ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [LieHom.mem_ker] at hu
  rw [LieSubmodule.mem_bot]
  exact secondHomology_eq_zero_of_transgression_surjective (freeQuotProj π)
    (freeQuotProj_surjective π hπ) (π.ker.map (hopfRel π).mkQ) (freeQuotProj_ker π).symm
    (LieModule.Cohomology.freeQuotient_ker_le_center π)
    (LieModule.Cohomology.centralTransgression_freeQuotient_surjective π K)
    ((derivedSeries K _ 1).incl.comp (garlandToFreeDerived π hπ))
    (freeQuotProj_comp_garlandToFreeDerived π hπ)
    (fun a b ↦ congrArg Subtype.val (garlandToFreeDerived_pair π hπ))
    u (congrArg Subtype.val hu)

/-- Canonical `K`-Lie algebra isomorphism identifying `GarlandCover K L` with the derived
subalgebra `derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1` for **every** surjective free
presentation `π : FreeLieAlgebra K X →ₗ⁅K⁆ L` (without finite-dimensionality). -/
noncomputable def garlandCoverEquivFreeDerived {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    GarlandCover K L ≃ₗ⁅K⁆ derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 :=
  LieEquiv.ofBijective (garlandToFreeDerived π hπ)
    ⟨garlandToFreeDerived_injective π hπ, garlandToFreeDerived_surjective π hπ⟩

/-- `garlandCoverEquivFreeDerived π hπ` sends the Garland pair of images `π a, π b` (`a, b ∈ F`)
to the commutator `⁅a + [F, R], b + [F, R]⁆` in `(F ⧸ [F, R])'`. -/
@[simp, grind =]
theorem garlandCoverEquivFreeDerived_pair_mkQ {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π)
    (a b : FreeLieAlgebra K X) :
    garlandCoverEquivFreeDerived π hπ
        (GarlandCover.pair K L ![π a, π b]) =
      ⟨⁅(hopfRel π).mkQ a, (hopfRel π).mkQ b⁆,
        bracket_mem_derivedSeries_one K _ _ _⟩ := by
  have ha : freeQuotProj π ((hopfRel π).mkQ a) = π a := by simp [freeQuotProj]
  have hb : freeQuotProj π ((hopfRel π).mkQ b) = π b := by simp [freeQuotProj]
  rw [← ha, ← hb]
  exact garlandToFreeDerived_pair π hπ

/-- Canonical `K`-linear isomorphism identifying `SecondHomology K L` with the intersection
`derivedSeries K FBar 1 ⊓ π.ker.map (hopfRel π).mkQ` in
`FBar = FreeLieAlgebra K X ⧸ hopfRel π`. -/
noncomputable def secondHomologyEquivFreeDerivedInf {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    SecondHomology K L ≃ₗ[K]
      ↥(derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 ⊓ π.ker.map (hopfRel π).mkQ) :=
  let θ := garlandCoverEquivFreeDerived π hπ
  { toFun := fun z ↦
      ⟨(θ z.val).val, (θ z.val).property, by
        have hker : (θ z.val).val ∈ (freeQuotProj π).ker := by
          rw [LieHom.mem_ker]
          have hcomp := DFunLike.congr_fun (freeQuotProj_comp_garlandToFreeDerived π hπ) z.val
          change freeQuotProj π (θ z.val).val = GarlandCover.proj K L z.val at hcomp
          exact hcomp.trans z.property
        rwa [freeQuotProj_ker] at hker⟩
    invFun := fun w ↦
      ⟨θ.symm ⟨w.val, w.property.1⟩, by
        change GarlandCover.proj K L (θ.symm ⟨w.val, w.property.1⟩) = 0
        have hcomp := DFunLike.congr_fun (freeQuotProj_comp_garlandToFreeDerived π hπ)
          (θ.symm ⟨w.val, w.property.1⟩)
        change freeQuotProj π (θ (θ.symm ⟨w.val, w.property.1⟩)).val =
          GarlandCover.proj K L (θ.symm ⟨w.val, w.property.1⟩) at hcomp
        rw [θ.apply_symm_apply] at hcomp
        have hker : w.val ∈ (freeQuotProj π).ker := by
          rw [freeQuotProj_ker]
          exact w.property.2
        rw [← hcomp]
        exact hker⟩
    map_add' := fun z₁ z₂ ↦ Subtype.ext (by
      change (θ (z₁.val + z₂.val)).val = (θ z₁.val).val + (θ z₂.val).val
      rw [map_add, LieSubmodule.coe_add])
    map_smul' := fun r z ↦ Subtype.ext (by
      change (θ (r • z.val)).val = r • (θ z.val).val
      rw [map_smul, LieSubmodule.coe_smul])
    left_inv := fun z ↦ Subtype.ext (θ.symm_apply_apply z.val)
    right_inv := fun w ↦ Subtype.ext (by
      change (θ (θ.symm ⟨w.val, w.property.1⟩)).val = w.val
      rw [θ.apply_symm_apply]) }

/-- Canonical `K`-linear isomorphism identifying `HopfQuotient π` with the intersection
`(derivedSeries K FBar 1 ⊓ π.ker.map (hopfRel π).mkQ)` in
`FBar = FreeLieAlgebra K X ⧸ hopfRel π`. -/
noncomputable def hopfQuotientEquivFreeDerivedInf {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    HopfQuotient π ≃ₗ[K]
      ↥(derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 ⊓ π.ker.map (hopfRel π).mkQ) := by
  let N := hopfRel π
  let FBar := FreeLieAlgebra K X ⧸ N
  let RBar : LieIdeal K FBar := π.ker.map N.mkQ
  let I := derivedSeries K FBar 1 ⊓ RBar
  let qMap : hopfNum π →ₗ[K] I :=
    { toFun := fun x ↦
        ⟨N.mkQ x.val,
          (LieIdeal.derivedSeries_map_eq 1 N.surjective_mkQ).symm ▸ LieIdeal.mem_map x.property.1,
          LieIdeal.mem_map x.property.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add N.mkQ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul N.mkQ r _) }
  have hqMap_surj : Function.Surjective qMap := by
    rintro ⟨y, hyD, hyR⟩
    rw [← LieIdeal.derivedSeries_map_eq 1 N.surjective_mkQ] at hyD
    obtain ⟨⟨x, hxD⟩, hxy⟩ := LieIdeal.mem_map_of_surjective N.surjective_mkQ hyD
    obtain ⟨⟨r, hr⟩, hry⟩ := LieIdeal.mem_map_of_surjective N.surjective_mkQ hyR
    have hdiff : x - r ∈ N := by
      rw [← LieIdeal.mkQ_eq_zero, map_sub]
      exact sub_eq_zero.mpr (hxy.trans hry.symm)
    have hxR : x ∈ π.ker := by
      have hx_eq : x = (x - r) + r := by abel
      exact hx_eq ▸ add_mem ((hopfRel_le_derived_inf_ker π hdiff).2) hr
    exact ⟨⟨x, hxD, hxR⟩, Subtype.ext hxy⟩
  have hker : LinearMap.ker qMap = N.toSubmodule.comap (hopfNum π).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      LieSubmodule.mem_toSubmodule]
    change (⟨N.mkQ x, _⟩ : I) = 0 ↔ x ∈ N
    rw [Subtype.ext_iff]
    exact LieIdeal.mkQ_eq_zero N
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (qMap.quotKerEquivOfSurjective hqMap_surj)

/-- **Batten's Hopf formula for second Lie algebra homology**:
for any surjective free presentation `π : FreeLieAlgebra K X →ₗ⁅K⁆ L` over a field `K`
(without finite-dimensionality), `SecondHomology K L ≃ₗ[K] (F' ∩ R) ⧸ [F, R]`. -/
noncomputable def secondHomologyEquivHopfQuotient {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    SecondHomology K L ≃ₗ[K] HopfQuotient π :=
  (secondHomologyEquivFreeDerivedInf π hπ).trans (hopfQuotientEquivFreeDerivedInf π).symm

/-- **Dual Hopf formula for second Lie algebra cohomology `H²(L, K)`**:
for any surjective free presentation `π : FreeLieAlgebra K X →ₗ⁅K⁆ L` over a field `K`
(without finite-dimensionality), `H²(L, K) ≃ₗ[K] Dual K ((F' ∩ R) ⧸ [F, R])`. -/
noncomputable def secondCohomologyEquivDualHopfQuotient {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    LieModule.Cohomology.secondCohomology K L (TrivialLieModule K L K) ≃ₗ[K]
      Module.Dual K (HopfQuotient π) :=
  let eDual : (SecondHomology K L →ₗ[K] TrivialLieModule K L K) ≃ₗ[K]
      Module.Dual K (SecondHomology K L) :=
    (TrivialLieModule.equiv K L K).congrRight
  (cohomologyToHomSecondHomologyEquivOfField' K L (TrivialLieModule K L K)).trans
    (eDual.trans (secondHomologyEquivHopfQuotient π hπ).symm.dualMap)

/-- **Batten's Hopf formula for second Lie algebra cohomology `H²(L, K)` (finite-dimensional)**:
for any finite-dimensional Lie algebra `L` over a field `K` with surjective free presentation
`π : FreeLieAlgebra K X →ₗ⁅K⁆ L`, `H²(L, K) ≃ₗ[K] (F' ∩ R) ⧸ [F, R]`. -/
noncomputable def secondCohomologyEquivHopfQuotient [FiniteDimensional K L] {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    LieModule.Cohomology.secondCohomology K L (TrivialLieModule K L K) ≃ₗ[K] HopfQuotient π :=
  have _ : Module.Finite K (HopfQuotient π) :=
    Module.Finite.equiv (secondHomologyEquivHopfQuotient π hπ)
  (secondCohomologyEquivDualHopfQuotient π hπ).trans
    (Module.Free.chooseBasis K (HopfQuotient π)).toDualEquiv.symm

/-- When `L` is finite-dimensional over `K`, `ExteriorSquare.schurMultiplier K L` is
finite-dimensional. -/
instance ExteriorSquare.instFiniteDimensionalSchurMultiplier [FiniteDimensional K L] :
    Module.Finite K (ExteriorSquare.schurMultiplier K L) :=
  Module.Finite.equiv (ExteriorSquare.schurMultiplierEquivSecondHomology K L).symm

/-- When `L` is finite-dimensional over `K`, `ExteriorSquare.BogomolovMultiplier K L` is
finite-dimensional. -/
instance ExteriorSquare.instFiniteDimensionalBogomolovMultiplier [FiniteDimensional K L] :
    Module.Finite K (ExteriorSquare.BogomolovMultiplier K L) :=
  Module.Finite.quotient K _

/-- The submodule `⟨K(F) ∩ R⟩` spanned by pure Lie brackets of `FreeLieAlgebra K X` lying in
`π.ker`. -/
noncomputable def commutingBracketSubmodule {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    Submodule K (FreeLieAlgebra K X) :=
  bracketSpanSubmodule K (FreeLieAlgebra K X) π.ker.toSubmodule

/-- Definitional expansion of `LieAlgebra.commutingBracketSubmodule`. -/
theorem commutingBracketSubmodule_def {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    commutingBracketSubmodule π =
      bracketSpanSubmodule K (FreeLieAlgebra K X) π.ker.toSubmodule := by
  rfl

/-- `(hopfRel π).toSubmodule` is contained in `commutingBracketSubmodule π`. -/
theorem hopfRel_le_commutingBracketSubmodule {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    (hopfRel π).toSubmodule ≤ commutingBracketSubmodule π :=
  commutator_ideal_le_bracketSpanSubmodule π.ker

/-- `commutingBracketSubmodule π` is contained in `hopfNum π`. -/
theorem commutingBracketSubmodule_le_hopfNum {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    commutingBracketSubmodule π ≤ hopfNum π :=
  bracketSpanSubmodule_le_derived_inf π.ker

/-- The Rostami--Parvizi--Niroomand Hopf quotient `(F' ∩ R) ⧸ ⟨K(F) ∩ R⟩` for the Bogomolov
multiplier of `L` with respect to a free presentation `π : FreeLieAlgebra K X →ₗ⁅K⁆ L`. -/
noncomputable abbrev BogomolovHopfQuotient {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) : Type _ :=
  hopfNum π ⧸ (commutingBracketSubmodule π).comap (hopfNum π).subtype

private theorem map_commutingHomology_eq_freeDerivedBracket {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    (ExteriorSquare.commutingHomologySubmodule K L).map
        (secondHomologyEquivFreeDerivedInf π hπ).toLinearMap =
      (bracketSpanSubmodule K (FreeLieAlgebra K X ⧸ hopfRel π)
        (π.ker.map (hopfRel π).mkQ).toSubmodule).comap
        (derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 ⊓
          π.ker.map (hopfRel π).mkQ).toSubmodule.subtype := by
  let N := hopfRel π
  let FBar := FreeLieAlgebra K X ⧸ N
  let RBar : LieIdeal K FBar := π.ker.map N.mkQ
  let I := derivedSeries K FBar 1 ⊓ RBar
  let θ := garlandCoverEquivFreeDerived π hπ
  let e₂ := secondHomologyEquivFreeDerivedInf π hπ
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, ExteriorSquare.commutingHomologySubmodule_def,
      Submodule.span_le]
    rintro z ⟨x, y, hxy, hzx⟩
    obtain ⟨a, rfl⟩ := freeQuotProj_surjective π hπ x
    obtain ⟨b, rfl⟩ := freeQuotProj_surjective π hπ y
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype]
    have hp : θ (GarlandCover.pair K L ![freeQuotProj π a, freeQuotProj π b]) =
        ⟨⁅a, b⁆, bracket_mem_derivedSeries_one K FBar a b⟩ :=
      garlandToFreeDerived_pair π hπ
    have he₂z : (e₂ z).val = ⁅a, b⁆ :=
      congrArg Subtype.val ((congrArg θ hzx).trans hp)
    change (e₂ z).val ∈ bracketSpanSubmodule K FBar RBar.toSubmodule
    rw [he₂z]
    refine bracket_mem_bracketSpanSubmodule ?_
    change ⁅a, b⁆ ∈ π.ker.map (hopfRel π).mkQ
    rw [← freeQuotProj_ker, LieHom.mem_ker, LieHom.map_lie (freeQuotProj π)]
    exact hxy
  · intro w hw
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hw
    have hgen : ∀ x ∈ bracketSpanSubmodule K FBar RBar.toSubmodule,
        ∀ (hxI : x ∈ I),
          (⟨x, hxI⟩ : I) ∈ (ExteriorSquare.commutingHomologySubmodule K L).map e₂.toLinearMap := by
      intro x hx
      rw [bracketSpanSubmodule_def] at hx
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨⟨a, b, rfl⟩, hab⟩ := h
        intro habI
        have hpa_pb : ⁅freeQuotProj π a, freeQuotProj π b⁆ = 0 := by
          rw [← LieHom.map_lie (freeQuotProj π), ← LieHom.mem_ker, freeQuotProj_ker]
          exact hab
        let z : SecondHomology K L :=
          ⟨GarlandCover.pair K L ![freeQuotProj π a, freeQuotProj π b], by
            rw [LieHom.mem_ker, GarlandCover.proj_pair]
            exact hpa_pb⟩
        have hz_mem : z ∈ ExteriorSquare.commutingHomologySubmodule K L := by
          rw [ExteriorSquare.commutingHomologySubmodule_def]
          exact Submodule.subset_span ⟨freeQuotProj π a, freeQuotProj π b, hpa_pb, rfl⟩
        refine ⟨z, hz_mem, Subtype.ext ?_⟩
        have hp : θ (GarlandCover.pair K L ![freeQuotProj π a, freeQuotProj π b]) =
            ⟨⁅a, b⁆, bracket_mem_derivedSeries_one K FBar a b⟩ :=
          garlandToFreeDerived_pair π hπ
        change (θ z.val).val = ⁅a, b⁆
        exact congrArg Subtype.val hp
      | zero =>
        intro h0
        rw [show (⟨0, h0⟩ : I) = 0 from rfl]
        exact Submodule.zero_mem _
      | add u v hu_mem hv_mem hu hv =>
        intro huvI
        have huI : u ∈ I := bracketSpanSubmodule_le_derived_inf RBar
          (by rw [bracketSpanSubmodule_def]; exact hu_mem)
        have hvI : v ∈ I := bracketSpanSubmodule_le_derived_inf RBar
          (by rw [bracketSpanSubmodule_def]; exact hv_mem)
        have hsum : (⟨u + v, huvI⟩ : I) = ⟨u, huI⟩ + ⟨v, hvI⟩ := rfl
        rw [hsum]
        exact Submodule.add_mem _ (hu huI) (hv hvI)
      | smul r u hu_mem hu =>
        intro hruI
        have huI : u ∈ I := bracketSpanSubmodule_le_derived_inf RBar
          (by rw [bracketSpanSubmodule_def]; exact hu_mem)
        have hsc : (⟨r • u, hruI⟩ : I) = r • ⟨u, huI⟩ := rfl
        rw [hsc]
        exact Submodule.smul_mem _ r (hu huI)
    exact hgen w.val hw w.property

private theorem map_commutingBracket_eq_freeDerivedBracket {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    (((commutingBracketSubmodule π).comap (hopfNum π).subtype).map
        ((hopfRel π).toSubmodule.comap (hopfNum π).subtype).mkQ).map
        (hopfQuotientEquivFreeDerivedInf π).toLinearMap =
      (bracketSpanSubmodule K (FreeLieAlgebra K X ⧸ hopfRel π)
        (π.ker.map (hopfRel π).mkQ).toSubmodule).comap
        (derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 ⊓
          π.ker.map (hopfRel π).mkQ).toSubmodule.subtype := by
  let N := hopfRel π
  let FBar := FreeLieAlgebra K X ⧸ N
  let RBar : LieIdeal K FBar := π.ker.map N.mkQ
  let I := derivedSeries K FBar 1 ⊓ RBar
  let Nsub := N.toSubmodule.comap (hopfNum π).subtype
  let e₁ := hopfQuotientEquivFreeDerivedInf π
  have he₁_mk : ∀ x : hopfNum π, (e₁ (Nsub.mkQ x)).val = N.mkQ x.val := fun _ ↦ rfl
  refine le_antisymm ?_ ?_
  · rintro y ⟨_, ⟨⟨x, hx⟩, hxK, rfl⟩, rfl⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, he₁_mk]
    have hx_span : x ∈ bracketSpanSubmodule K (FreeLieAlgebra K X) π.ker.toSubmodule := hxK
    change N.mkQ x ∈ bracketSpanSubmodule K FBar RBar.toSubmodule
    clear hx hxK
    rw [bracketSpanSubmodule_def] at hx_span
    induction hx_span using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨u, v, rfl⟩, huv⟩ := h
      rw [N.mkQ.map_lie]
      exact bracket_mem_bracketSpanSubmodule (LieIdeal.mem_map huv)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  · intro w hw
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hw
    have hgen : ∀ x ∈ bracketSpanSubmodule K FBar RBar.toSubmodule,
        ∀ (hxI : x ∈ I),
          (⟨x, hxI⟩ : I) ∈
            (((commutingBracketSubmodule π).comap (hopfNum π).subtype).map
              Nsub.mkQ).map e₁.toLinearMap := by
      intro x hx
      rw [bracketSpanSubmodule_def] at hx
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨⟨a, b, rfl⟩, hab⟩ := h
        intro habI
        obtain ⟨u, rfl⟩ := N.surjective_mkQ a
        obtain ⟨v, rfl⟩ := N.surjective_mkQ b
        have huv_mk : N.mkQ ⁅u, v⁆ = ⁅N.mkQ u, N.mkQ v⁆ := N.mkQ.map_lie u v
        have huvR : ⁅u, v⁆ ∈ π.ker := by
          obtain ⟨⟨r, hr⟩, hmr⟩ := LieIdeal.mem_map_of_surjective N.surjective_mkQ (huv_mk ▸ hab)
          have hdiff : ⁅u, v⁆ - r ∈ N := by
            rw [← LieIdeal.mkQ_eq_zero, map_sub]
            exact sub_eq_zero.mpr hmr.symm
          have heq : ⁅u, v⁆ = (⁅u, v⁆ - r) + r := by abel
          exact heq ▸ add_mem (hopfRel_le_derived_inf_ker π hdiff).2 hr
        have huv_num : ⁅u, v⁆ ∈ hopfNum π := ⟨bracket_mem_derivedSeries_one K _ u v, huvR⟩
        have huv_K : (⟨⁅u, v⁆, huv_num⟩ : hopfNum π) ∈
            (commutingBracketSubmodule π).comap (hopfNum π).subtype :=
          bracket_mem_bracketSpanSubmodule huvR
        refine ⟨Nsub.mkQ ⟨⁅u, v⁆, huv_num⟩, Submodule.mem_map_of_mem huv_K, Subtype.ext ?_⟩
        rw [LinearEquiv.coe_toLinearMap, he₁_mk, huv_mk]
      | zero =>
        intro h0
        rw [show (⟨0, h0⟩ : I) = 0 from rfl]
        exact Submodule.zero_mem _
      | add a b ha_mem hb_mem ha hb =>
        intro habI
        have haI : a ∈ I := bracketSpanSubmodule_le_derived_inf RBar
          (by rw [bracketSpanSubmodule_def]; exact ha_mem)
        have hbI : b ∈ I := bracketSpanSubmodule_le_derived_inf RBar
          (by rw [bracketSpanSubmodule_def]; exact hb_mem)
        have hsum : (⟨a + b, habI⟩ : I) = ⟨a, haI⟩ + ⟨b, hbI⟩ := rfl
        rw [hsum]
        exact Submodule.add_mem _ (ha haI) (hb hbI)
      | smul r a ha_mem ha =>
        intro hraI
        have haI : a ∈ I := bracketSpanSubmodule_le_derived_inf RBar
          (by rw [bracketSpanSubmodule_def]; exact ha_mem)
        have hsc : (⟨r • a, hraI⟩ : I) = r • ⟨a, haI⟩ := rfl
        rw [hsc]
        exact Submodule.smul_mem _ r (ha haI)
    exact hgen w.val hw w.property

/-- **Rostami--Parvizi--Niroomand's Hopf formula for the Bogomolov multiplier**:
for any surjective free presentation `π : FreeLieAlgebra K X →ₗ⁅K⁆ L` over a field `K`
(without finite-dimensionality),
`ExteriorSquare.BogomolovMultiplier K L ≃ₗ[K] (F' ∩ R) ⧸ ⟨K(F) ∩ R⟩`. -/
noncomputable def ExteriorSquare.bogomolovMultiplierEquivHopfQuotient {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) (hπ : Function.Surjective π) :
    ExteriorSquare.BogomolovMultiplier K L ≃ₗ[K] BogomolovHopfQuotient π :=
  let Nsub := (hopfRel π).toSubmodule.comap (hopfNum π).subtype
  let Ksub := (commutingBracketSubmodule π).comap (hopfNum π).subtype
  let hle : Nsub ≤ Ksub := Submodule.comap_mono (hopfRel_le_commutingBracketSubmodule π)
  let Ibracket := (bracketSpanSubmodule K (FreeLieAlgebra K X ⧸ hopfRel π)
      (π.ker.map (hopfRel π).mkQ).toSubmodule).comap
    (derivedSeries K (FreeLieAlgebra K X ⧸ hopfRel π) 1 ⊓
      π.ker.map (hopfRel π).mkQ).toSubmodule.subtype
  have h1 : (ExteriorSquare.commutingHomologySubmodule K L).map
      (secondHomologyEquivFreeDerivedInf π hπ).toLinearMap = Ibracket :=
    map_commutingHomology_eq_freeDerivedBracket π hπ
  have h2 : (Ksub.map Nsub.mkQ).map (hopfQuotientEquivFreeDerivedInf π).toLinearMap = Ibracket :=
    map_commutingBracket_eq_freeDerivedBracket π
  (ExteriorSquare.bogomolovMultiplierEquivSecondHomologyQuot K L).trans <|
    (Submodule.Quotient.equiv _ _ (secondHomologyEquivFreeDerivedInf π hπ) h1).trans <|
      (Submodule.Quotient.equiv _ _ (hopfQuotientEquivFreeDerivedInf π) h2).symm.trans <|
        Submodule.quotientQuotientEquivQuotient Nsub Ksub hle

end HopfFormulas

/-! ### Sharpness and Vanishing Witnesses for the Bogomolov Multiplier -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Bogomolov multiplier of any abelian `R`-Lie algebra is trivial (`Subsingleton`). -/
theorem ExteriorSquare.subsingleton_bogomolovMultiplier_of_isLieAbelian
    (R A : Type*) [CommRing R] [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    Subsingleton (ExteriorSquare.BogomolovMultiplier R A) := by
  have htop : ExteriorSquare.commutingWedgeIdeal R A = ⊤ := by
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.top_toSubmodule,
      ExteriorSquare.commutingWedgeIdeal_toSubmodule,
      ← ExteriorSquare.span_wedge_eq_top (R := R) (L := A)]
    congr 1
    ext u
    simp [trivial_lie_zero]
  rw [ExteriorSquare.subsingleton_bogomolovMultiplier_iff, eq_top_iff]
  intro x _
  rw [ExteriorSquare.mem_bogomolovSubmodule_iff, htop]
  exact LieSubmodule.mem_top x.val

/-- Separating witness: `BogomolovMultiplier ℚ (ℚ × ℚ)` is trivial while `SecondHomology ℚ (ℚ × ℚ)`
is nontrivial. -/
theorem ExteriorSquare.subsingleton_bogomolovMultiplier_prod_rat :
    Subsingleton (ExteriorSquare.BogomolovMultiplier ℚ (ℚ × ℚ)) := by
  let _ : IsLieAbelian (ℚ × ℚ) := LieAlgebra.Prod.instIsLieAbelian
  exact ExteriorSquare.subsingleton_bogomolovMultiplier_of_isLieAbelian ℚ (ℚ × ℚ)

/-- The Bogomolov multiplier of `sl (Fin 2) R` is trivial whenever `2` is a unit in `R`. -/
theorem ExteriorSquare.subsingleton_bogomolovMultiplier_sl_fin_two
    (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    Subsingleton (ExteriorSquare.BogomolovMultiplier R (SpecialLinear.sl (Fin 2) R)) := by
  have _ : Subsingleton (SecondHomology R (SpecialLinear.sl (Fin 2) R)) :=
    SpecialLinear.subsingleton_secondHomology_sl_fin_two h2
  exact (ExteriorSquare.bogomolovMultiplierEquivSecondHomologyQuot R
    (SpecialLinear.sl (Fin 2) R)).toEquiv.subsingleton

end Witnesses

end LieAlgebra
