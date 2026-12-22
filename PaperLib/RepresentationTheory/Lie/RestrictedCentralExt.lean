/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Lie.RestrictedCohomology

/-!
# Restricted One-Dimensional Central Extensions and Classification by `H^2_*(L; R)`

Over a commutative ring `R` of prime characteristic `p`, this module constructs the restricted
one-dimensional central extension `RestrictedCentralExt p R L z` associated to a restricted
`2`-cocycle `z = (φ, ω) ∈ Z^2_*(L; R)` with trivial `p`-map on the central ideal `0 ⊕ R`, and
establishes Hochschild's classification and splitting theorems (Hochschild 1954, Theorem 3.3;
Evans--Fuchs 2008). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `LieAlgebra.RestrictedCohomology.RestrictedCentralExt`: wrapper around
  `LieAlgebra.ofTwoCocycle` carrying `AddCommGroup`, `Module R`, `LieRing`, `LieAlgebra R`, and
  `TauCeti.RestrictedLieAlgebra R _ p` instances for `z : RestrictedTwoCocycle p R L`.
* `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.toOfTwoCocycleEquiv`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.ofProd`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.fst`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.snd`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.centralGen`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.proj`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.restrictedProj`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.incl`: canonical equivalence, coordinates,
  central generator, projection (as a Lie and restricted Lie homomorphism), and central inclusion.

## Main results

* `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.pMap_ofProd`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.pMap_centralGen`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.isCentralExtension_proj`,
  `LieAlgebra.RestrictedCohomology.RestrictedCentralExt.proj_pMap`: `p`-map formulas and
  restricted central extension properties of `RestrictedCentralExt`.
* In `LieAlgebra.RestrictedCohomology`:
  * `restrictedSecondCohomologyMk_eq_iff_exists_sectionChange`,
  * `secondForget_mk_eq_zero_iff_exists_lieSection`,
  * `restrictedSecondCohomologyMk_eq_zero_iff_exists_restrictedSection`,
  * `mem_range_frobeniusToSecond_iff_exists_lieSection`:
    section-change classification by `H^2_*(L; R)`, ordinary and restricted splitting criteria,
    and characterization of `range(frobeniusToSecond)`.
* `LieAlgebra.RestrictedCohomology.exists_restrictedTwoCocycle_of_centralExt`: realization of
  abstract split-as-`R`-module restricted one-dimensional central extensions with trivial central
  `p`-map by restricted `2`-cocycles.

## References

* G. Hochschild, *Cohomology of restricted Lie algebras*, Amer. J. Math. **76** (1954), 555–578,
  doi:10.2307/2372701.
* T. J. Evans and D. Fuchs, *A complex for the cohomology of restricted Lie algebras*, J. Fixed
  Point Theory Appl. **3** (2008), 159–179, doi:10.1007/s11784-008-0060-y.
* H. Strade and R. Farnsteiner, *Modular Lie Algebras and Their Representations*, Monographs and
  Textbooks in Pure and Applied Mathematics **116**, Marcel Dekker, New York, 1988,
  ISBN 0824775945.
* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace LieAlgebra.RestrictedCohomology

/-! ### Private Helpers -/

section Helpers

private lemma neg_one_pow_prime_eq {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] : (-1 : R) ^ p = -1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · rw [sq, neg_one_mul, neg_neg]
    exact (CharTwo.neg_eq (1 : R)).symm
  · exact Odd.neg_one_pow hodd

private lemma ad_pow_prime_eq_neg_iterRightBracket (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] {E : Type w} [LieRing E] [LieAlgebra R E] (u v : E) :
    ((LieAlgebra.ad R E u) ^ p) v = -iterRightBracket v u p := by
  have hiter := iterRightBracket_eq_neg_one_pow_ad_pow R v u p
  rw [neg_one_pow_prime_eq (p := p) R, neg_one_smul] at hiter
  rw [← neg_neg (((LieAlgebra.ad R E u) ^ p) v), ← hiter]

end Helpers

/-! ### Restricted One-Dimensional Central Extension Construction -/

section RestrictedCentralExtSection

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]
  (L : Type v) [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- The restricted one-dimensional central extension `L ⊕_φ R` associated to a restricted
`2`-cocycle `z = (φ, ω) ∈ Z^2_*(L; R)`, wrapped over `LieAlgebra.ofTwoCocycle` to carry a
canonical `TauCeti.RestrictedLieAlgebra R _ p` structure with `(x, r)^[p] = (x^[p], ω(x))`. -/
structure RestrictedCentralExt (z : RestrictedTwoCocycle p R L) where
  /-- The underlying element of the ordinary central extension `LieAlgebra.ofTwoCocycle`. -/
  toOfTwoCocycle :
    LieAlgebra.ofTwoCocycle (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)

namespace RestrictedCentralExt

variable {p R L} {z : RestrictedTwoCocycle p R L}

instance instZero : Zero (RestrictedCentralExt p R L z) := ⟨⟨0⟩⟩

instance instAdd : Add (RestrictedCentralExt p R L z) :=
  ⟨fun u v ↦ ⟨u.toOfTwoCocycle + v.toOfTwoCocycle⟩⟩

instance instNeg : Neg (RestrictedCentralExt p R L z) := ⟨fun u ↦ ⟨-u.toOfTwoCocycle⟩⟩

instance instSub : Sub (RestrictedCentralExt p R L z) :=
  ⟨fun u v ↦ ⟨u.toOfTwoCocycle - v.toOfTwoCocycle⟩⟩

instance instSMul : SMul R (RestrictedCentralExt p R L z) :=
  ⟨fun a u ↦ ⟨a • u.toOfTwoCocycle⟩⟩

instance instBracket : Bracket (RestrictedCentralExt p R L z) (RestrictedCentralExt p R L z) :=
  ⟨fun u v ↦ ⟨⁅u.toOfTwoCocycle, v.toOfTwoCocycle⁆⟩⟩

instance instAddCommGroup : AddCommGroup (RestrictedCentralExt p R L z) where
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _)
  nsmul n u := ⟨n • u.toOfTwoCocycle⟩
  nsmul_zero u := congrArg mk (AddMonoid.nsmul_zero u.toOfTwoCocycle)
  nsmul_succ n u := congrArg mk (AddMonoid.nsmul_succ n u.toOfTwoCocycle)
  zsmul n u := ⟨n • u.toOfTwoCocycle⟩
  zsmul_zero' u := congrArg mk (SubNegMonoid.zsmul_zero' u.toOfTwoCocycle)
  zsmul_succ' n u := congrArg mk (SubNegMonoid.zsmul_succ' n u.toOfTwoCocycle)
  zsmul_neg' n u := congrArg mk (SubNegMonoid.zsmul_neg' n u.toOfTwoCocycle)
  add_comm _ _ := congrArg mk (add_comm _ _)
  neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)

instance instModule : Module R (RestrictedCentralExt p R L z) where
  one_smul _ := congrArg mk (one_smul R _)
  mul_smul r s _ := congrArg mk (mul_smul r s _)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r _ _ := congrArg mk (smul_add r _ _)
  add_smul r s _ := congrArg mk (add_smul r s _)
  zero_smul _ := congrArg mk (zero_smul R _)

instance instLieRing : LieRing (RestrictedCentralExt p R L z) where
  add_lie _ _ _ := congrArg mk (add_lie _ _ _)
  lie_add _ _ _ := congrArg mk (lie_add _ _ _)
  lie_self _ := congrArg mk (lie_self _)
  leibniz_lie _ _ _ := congrArg mk (leibniz_lie _ _ _)

instance instLieAlgebra : LieAlgebra R (RestrictedCentralExt p R L z) where
  lie_smul r _ _ := congrArg mk (lie_smul r _ _)

variable (p R L z) in
/-- Canonical Lie algebra isomorphism between `RestrictedCentralExt p R L z` and the underlying
`LieAlgebra.ofTwoCocycle`. -/
def toOfTwoCocycleEquiv :
    RestrictedCentralExt p R L z ≃ₗ⁅R⁆
      LieAlgebra.ofTwoCocycle (RestrictedTwoCocycle.toScalarTwoCocycle p R L z) where
  toFun := toOfTwoCocycle
  invFun := RestrictedCentralExt.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toOfTwoCocycleEquiv_apply (u : RestrictedCentralExt p R L z) :
    toOfTwoCocycleEquiv p R L z u = u.toOfTwoCocycle := (rfl)

@[simp] theorem toOfTwoCocycleEquiv_symm_apply
    (w : LieAlgebra.ofTwoCocycle (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)) :
    (toOfTwoCocycleEquiv p R L z).symm w = ⟨w⟩ := (rfl)

/-- Constructor `(x, r) ↦ ofProd x r` for elements of `RestrictedCentralExt p R L z`. -/
def ofProd (x : L) (r : R) : RestrictedCentralExt p R L z :=
  ⟨LieAlgebra.ofProd (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)
    (x, (TrivialLieModule.equiv R L R).symm r)⟩

/-- Explicit definition of `RestrictedCentralExt.ofProd`. -/
theorem ofProd_def (x : L) (r : R) :
    (ofProd x r : RestrictedCentralExt p R L z) =
      ⟨LieAlgebra.ofProd (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)
        (x, (TrivialLieModule.equiv R L R).symm r)⟩ := (rfl)

/-- First (`L`-valued) coordinate of an element of `RestrictedCentralExt p R L z`. -/
def fst (u : RestrictedCentralExt p R L z) : L :=
  ((LieAlgebra.ofProd (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)).symm u.toOfTwoCocycle).1

/-- Explicit definition of `RestrictedCentralExt.fst`. -/
theorem fst_def (u : RestrictedCentralExt p R L z) :
    u.fst =
      ((LieAlgebra.ofProd (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)).symm
        u.toOfTwoCocycle).1 := (rfl)

/-- Second (`R`-valued) coordinate of an element of `RestrictedCentralExt p R L z`. -/
def snd (u : RestrictedCentralExt p R L z) : R :=
  TrivialLieModule.equiv R L R
    ((LieAlgebra.ofProd (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)).symm
      u.toOfTwoCocycle).2

/-- Explicit definition of `RestrictedCentralExt.snd`. -/
theorem snd_def (u : RestrictedCentralExt p R L z) :
    u.snd =
      TrivialLieModule.equiv R L R
        ((LieAlgebra.ofProd (RestrictedTwoCocycle.toScalarTwoCocycle p R L z)).symm
          u.toOfTwoCocycle).2 := (rfl)

@[simp] theorem fst_ofProd (x : L) (r : R) :
    (ofProd x r : RestrictedCentralExt p R L z).fst = x := by simp [ofProd_def, fst_def]

@[simp] theorem snd_ofProd (x : L) (r : R) :
    (ofProd x r : RestrictedCentralExt p R L z).snd = r := by simp [ofProd_def, snd_def]

@[simp] theorem ofProd_fst_snd (u : RestrictedCentralExt p R L z) :
    ofProd u.fst u.snd = u := by
  cases u with | mk w => simp [ofProd_def, fst_def, snd_def]

/-- Coordinate extensionality for `RestrictedCentralExt p R L z`. -/
@[ext] theorem ext {u v : RestrictedCentralExt p R L z} (h₁ : u.fst = v.fst)
    (h₂ : u.snd = v.snd) : u = v := by
  rw [← ofProd_fst_snd u, ← ofProd_fst_snd v, h₁, h₂]

@[simp] theorem fst_zero : (0 : RestrictedCentralExt p R L z).fst = 0 := by
  change ((LieAlgebra.ofProd _).symm 0).1 = 0; simp

@[simp] theorem snd_zero : (0 : RestrictedCentralExt p R L z).snd = 0 := by
  change TrivialLieModule.equiv R L R ((LieAlgebra.ofProd _).symm 0).2 = 0; simp

@[simp] theorem fst_add (u v : RestrictedCentralExt p R L z) : (u + v).fst = u.fst + v.fst := by
  change ((LieAlgebra.ofProd _).symm (u.toOfTwoCocycle + v.toOfTwoCocycle)).1 = _; simp [fst_def]

@[simp] theorem snd_add (u v : RestrictedCentralExt p R L z) : (u + v).snd = u.snd + v.snd := by
  change TrivialLieModule.equiv R L R
    ((LieAlgebra.ofProd _).symm (u.toOfTwoCocycle + v.toOfTwoCocycle)).2 = _; simp [snd_def]

@[simp] theorem fst_neg (u : RestrictedCentralExt p R L z) : (-u).fst = -u.fst :=
  eq_neg_of_add_eq_zero_left (by rw [← fst_add, neg_add_cancel, fst_zero])

@[simp] theorem snd_neg (u : RestrictedCentralExt p R L z) : (-u).snd = -u.snd :=
  eq_neg_of_add_eq_zero_left (by rw [← snd_add, neg_add_cancel, snd_zero])

@[simp] theorem fst_sub (u v : RestrictedCentralExt p R L z) : (u - v).fst = u.fst - v.fst := by
  rw [sub_eq_add_neg, fst_add, fst_neg, sub_eq_add_neg]

@[simp] theorem snd_sub (u v : RestrictedCentralExt p R L z) : (u - v).snd = u.snd - v.snd := by
  rw [sub_eq_add_neg, snd_add, snd_neg, sub_eq_add_neg]

@[simp] theorem fst_smul (a : R) (u : RestrictedCentralExt p R L z) :
    (a • u).fst = a • u.fst := by
  change ((LieAlgebra.ofProd _).symm (a • u.toOfTwoCocycle)).1 = _; simp [fst_def]

@[simp] theorem snd_smul (a : R) (u : RestrictedCentralExt p R L z) :
    (a • u).snd = a * u.snd := by
  change TrivialLieModule.equiv R L R ((LieAlgebra.ofProd _).symm (a • u.toOfTwoCocycle)).2 = _
  simp [snd_def]

@[simp] theorem fst_lie (u v : RestrictedCentralExt p R L z) : ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ := by
  change ((LieAlgebra.ofProd _).symm ⁅u.toOfTwoCocycle, v.toOfTwoCocycle⁆).1 = _
  rw [LieAlgebra.bracket_ofTwoCocycle]; simp [fst_def]

@[simp] theorem snd_lie (u v : RestrictedCentralExt p R L z) :
    ⁅u, v⁆.snd = eval₂ z.val.cochain u.fst v.fst := by
  change TrivialLieModule.equiv R L R
    ((LieAlgebra.ofProd _).symm ⁅u.toOfTwoCocycle, v.toOfTwoCocycle⁆).2 = _
  rw [LieAlgebra.bracket_ofTwoCocycle]; simp [fst_def, eval₂_def, trivial_lie_zero]

@[simp] theorem ofProd_zero :
    (ofProd (0 : L) (0 : R) : RestrictedCentralExt p R L z) = 0 := by ext <;> simp

@[simp] theorem ofProd_add (x y : L) (r₁ r₂ : R) :
    (ofProd x r₁ : RestrictedCentralExt p R L z) + ofProd y r₂ =
      ofProd (x + y) (r₁ + r₂) := by ext <;> simp

@[simp] theorem ofProd_neg (x : L) (r : R) :
    -(ofProd x r : RestrictedCentralExt p R L z) = ofProd (-x) (-r) := by ext <;> simp

@[simp] theorem ofProd_sub (x y : L) (r₁ r₂ : R) :
    (ofProd x r₁ : RestrictedCentralExt p R L z) - ofProd y r₂ =
      ofProd (x - y) (r₁ - r₂) := by ext <;> simp

@[simp] theorem ofProd_smul (a : R) (x : L) (r : R) :
    a • (ofProd x r : RestrictedCentralExt p R L z) = ofProd (a • x) (a * r) := by ext <;> simp

@[simp] theorem ofProd_lie (x y : L) (r₁ r₂ : R) :
    ⁅(ofProd x r₁ : RestrictedCentralExt p R L z),
      (ofProd y r₂ : RestrictedCentralExt p R L z)⁆ =
      ofProd ⁅x, y⁆ (eval₂ z.val.cochain x y) := by ext <;> simp

/-- `ofProd` is injective on pairs `(x, r)`. -/
theorem ofProd_injective :
    Function.Injective (fun q : L × R ↦ (ofProd q.1 q.2 : RestrictedCentralExt p R L z)) := by
  rintro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ h
  exact Prod.ext (by simpa using congrArg fst h) (by simpa using congrArg snd h)

variable (p R L z)

/-- The canonical central generator `(0, 1)` of `RestrictedCentralExt p R L z`. -/
def centralGen : RestrictedCentralExt p R L z := ofProd 0 1

/-- Explicit definition of `RestrictedCentralExt.centralGen`. -/
theorem centralGen_def : centralGen p R L z = ofProd 0 1 := (rfl)

@[simp] theorem fst_centralGen : (centralGen p R L z).fst = 0 := fst_ofProd 0 1

@[simp] theorem snd_centralGen : (centralGen p R L z).snd = 1 := snd_ofProd 0 1

@[simp] theorem lie_centralGen (u : RestrictedCentralExt p R L z) :
    ⁅u, centralGen p R L z⁆ = 0 := by ext <;> simp

@[simp] theorem centralGen_lie (u : RestrictedCentralExt p R L z) :
    ⁅centralGen p R L z, u⁆ = 0 := by ext <;> simp

/-- `centralGen p R L z` lies in the center of `RestrictedCentralExt p R L z`. -/
theorem centralGen_mem_center :
    centralGen p R L z ∈ LieAlgebra.center R (RestrictedCentralExt p R L z) := by
  rw [LieModule.mem_maxTrivSubmodule]
  exact lie_centralGen p R L z

/-- Over a nontrivial ring `R`, `centralGen p R L z` is nonzero. -/
theorem centralGen_ne_zero [Nontrivial R] : centralGen p R L z ≠ 0 := by
  intro h
  have h1 : (1 : R) = 0 := by simpa using congrArg snd h
  exact one_ne_zero h1

/-- Canonical Lie algebra projection `RestrictedCentralExt p R L z →ₗ⁅R⁆ L` sending
`(x, r) ↦ x`. -/
def proj : RestrictedCentralExt p R L z →ₗ⁅R⁆ L where
  toFun := fst
  map_add' := fst_add
  map_smul' := fst_smul
  map_lie' {u v} := fst_lie u v

@[simp] theorem proj_apply (u : RestrictedCentralExt p R L z) : proj p R L z u = u.fst := (rfl)

/-- Evaluation of `proj p R L z` on `ofProd x r`. -/
theorem proj_ofProd (x : L) (r : R) : proj p R L z (ofProd x r) = x :=
  fst_ofProd (z := z) x r

/-- `proj p R L z` is surjective. -/
theorem proj_surjective : Function.Surjective (proj p R L z) :=
  fun x ↦ ⟨ofProd x 0, proj_ofProd p R L z x 0⟩

/-- `proj p R L z` is a central extension of `L`. -/
theorem isCentralExtension_proj : (proj p R L z).IsCentralExtension where
  surjective := proj_surjective p R L z
  ker_le_center u hu := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro v
    have hfst : u.fst = 0 := hu
    ext <;> simp [hfst]

/-- Canonical `R`-linear central inclusion `R →ₗ[R] RestrictedCentralExt p R L z` sending
`r ↦ (0, r)`. -/
def incl : R →ₗ[R] RestrictedCentralExt p R L z where
  toFun r := ofProd 0 r
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem incl_apply (r : R) : incl p R L z r = ofProd 0 r := (rfl)

/-- `incl p R L z` is injective. -/
theorem incl_injective : Function.Injective (incl p R L z) := fun _ _ h ↦ by
  simpa using congrArg snd h

/-- `proj p R L z` vanishes on `incl p R L z`. -/
theorem proj_incl (r : R) : proj p R L z (incl p R L z r) = 0 := by simp

/-- The image of `incl p R L z` equals the kernel of `proj p R L z`. -/
theorem range_incl_eq_ker_proj :
    LinearMap.range (incl p R L z) = (proj p R L z).ker.toSubmodule := by
  ext u
  constructor
  · rintro ⟨r, rfl⟩
    change proj p R L z (incl p R L z r) = 0
    simp
  · intro hu
    have hfst : u.fst = 0 := hu
    exact ⟨u.snd, by ext <;> simp [hfst]⟩

/-! #### Restricted Lie Algebra Structure on `RestrictedCentralExt` -/

private lemma iterRightBracket_fst (v u : RestrictedCentralExt p R L z) (k : ℕ) :
    (iterRightBracket v u k).fst = iterRightBracket v.fst u.fst k :=
  map_iterRightBracket (proj p R L z) v u k

private lemma jacobsonCoeff_eq_ofProd_zero (u v : RestrictedCentralExt p R L z) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ j : ℕ,
      TauCeti.LieAlgebra.jacobsonCoeff u v k j =
        TauCeti.LieAlgebra.jacobsonCoeff (ofProd u.fst 0) (ofProd v.fst 0) k j
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, 0 => by
    simp only [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero,
      TauCeti.LieAlgebra.jacobsonCoeff_zero_zero]
    ext <;> simp
  | 1, _, j + 1 => by
    rcases j with _ | j
    · simp [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ,
        TauCeti.LieAlgebra.jacobsonCoeff_zero_zero,
        TauCeti.LieAlgebra.jacobsonCoeff_zero_succ]
    · simp [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ,
        TauCeti.LieAlgebra.jacobsonCoeff_zero_succ]
  | k + 2, _, 0 => by
    have ih := jacobsonCoeff_eq_ofProd_zero u v (k := k + 1) (by omega) 0
    conv_lhs => rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero]
    conv_rhs => rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero]
    rw [ih]
    ext <;> simp
  | k + 2, _, j + 1 => by
    have ih₁ := jacobsonCoeff_eq_ofProd_zero u v (k := k + 1) (by omega) j
    have ih₂ := jacobsonCoeff_eq_ofProd_zero u v (k := k + 1) (by omega) (j + 1)
    conv_lhs => rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ]
    conv_rhs => rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ]
    rw [ih₁, ih₂]
    ext <;> simp

private lemma jacobson_eq_ofProd_zero (u v : RestrictedCentralExt p R L z) :
    TauCeti.LieAlgebra.jacobson p u v =
      TauCeti.LieAlgebra.jacobson p (ofProd u.fst 0) (ofProd v.fst 0) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [TauCeti.LieAlgebra.jacobson_def, TauCeti.LieAlgebra.jacobson_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacobsonCoeff_eq_ofProd_zero p R L z u v (by omega) j]

private lemma snd_jacobson (u v : RestrictedCentralExt p R L z) :
    (TauCeti.LieAlgebra.jacobson p u v).snd =
      phiCompatSum p R z.val.cochain u.fst v.fst := by
  let c := RestrictedTwoCocycle.toScalarTwoCocycle p R L z
  have hj_eq :
      (TauCeti.LieAlgebra.jacobson p u v).toOfTwoCocycle =
        TauCeti.LieAlgebra.jacobson p (LieAlgebra.ofProd c (u.fst, 0))
          (LieAlgebra.ofProd c (v.fst, 0)) := by
    change (toOfTwoCocycleEquiv p R L z).toLieHom (TauCeti.LieAlgebra.jacobson p u v) = _
    rw [jacobson_eq_ofProd_zero p R L z u v, LieHom.map_jacobson]
    simp [ofProd_def, c]
  rw [snd_def, hj_eq, ← RestrictedTwoCocycle.coe_toScalarTwoCocycle p R L z]
  exact phiCompatSum_eq_snd_jacobson p R c u.fst v.fst

/-- Canonical `TauCeti.RestrictedLieAlgebra R _ p` structure on `RestrictedCentralExt p R L z`
with `(x, r)^[p] = (x^[p], z.val.map x)`. -/
instance instRestricted : TauCeti.RestrictedLieAlgebra R (RestrictedCentralExt p R L z) p where
  pMap u := ofProd (TauCeti.RestrictedLieAlgebra.pMap R p u.fst) (z.val.map u.fst)
  pMap_smul a u := by
    ext
    · simp [TauCeti.RestrictedLieAlgebra.pMap_smul]
    · simp [((isPhiCompatible_iff p R _ _).mp z.val.compat).1 a u.fst]
  ad_pMap u := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    ext v
    · rw [LieAlgebra.ad_apply, ad_pow_prime_eq_neg_iterRightBracket p R u v, fst_lie, fst_ofProd,
        fst_neg, iterRightBracket_fst, ← ad_pow_prime_eq_neg_iterRightBracket p R u.fst v.fst,
        ← TauCeti.RestrictedLieAlgebra.pMap_lie]
    · have hsucc : iterRightBracket v u p = ⁅iterRightBracket v u (p - 1), u⁆ := by
        rw [← iterRightBracket_succ]
        exact congrArg (iterRightBracket v u) (Nat.sub_add_cancel hp1).symm
      rw [LieAlgebra.ad_apply, ad_pow_prime_eq_neg_iterRightBracket p R u v, snd_lie, fst_ofProd,
        snd_neg, hsucc, snd_lie, iterRightBracket_fst,
        eval₂_skew z.val.cochain v.fst (TauCeti.RestrictedLieAlgebra.pMap R p u.fst)]
      have hind : ind₂ p R z.val.cochain v.fst u.fst = 0 := by
        have h0 := ((mem_restrictedTwoCocycle_iff p R L z.val).mp z.property).2
        simpa using congrFun (congrFun h0 v.fst) u.fst
      rw [ind₂_def, sub_eq_zero] at hind
      rw [hind]
  pMap_add u v := by
    have hfst_j :
        (TauCeti.LieAlgebra.jacobson p u v).fst =
          TauCeti.LieAlgebra.jacobson p u.fst v.fst :=
      (proj p R L z).map_jacobson p u v
    ext
    · simp [TauCeti.RestrictedLieAlgebra.pMap_add, hfst_j]
    · simp [((isPhiCompatible_iff p R _ _).mp z.val.compat).2 u.fst v.fst, snd_jacobson]

variable {p R L z}

@[simp] theorem fst_pMap (u : RestrictedCentralExt p R L z) :
    (TauCeti.RestrictedLieAlgebra.pMap R p u).fst =
      TauCeti.RestrictedLieAlgebra.pMap R p u.fst :=
  fst_ofProd _ _

@[simp] theorem snd_pMap (u : RestrictedCentralExt p R L z) :
    (TauCeti.RestrictedLieAlgebra.pMap R p u).snd = z.val.map u.fst :=
  snd_ofProd _ _

/-- Formula for the `p`-map on `ofProd x r`: `(x, r)^[p] = (x^[p], z.val.map x)`. -/
@[simp] theorem pMap_ofProd (x : L) (r : R) :
    TauCeti.RestrictedLieAlgebra.pMap R p (ofProd x r : RestrictedCentralExt p R L z) =
      ofProd (TauCeti.RestrictedLieAlgebra.pMap R p x) (z.val.map x) := by ext <;> simp

variable (p R L z)

/-- The `p`-map vanishes on `centralGen p R L z`. -/
@[simp] theorem pMap_centralGen :
    TauCeti.RestrictedLieAlgebra.pMap R p (centralGen p R L z) = 0 := by
  ext
  · simp [TauCeti.RestrictedLieAlgebra.pMap_zero]
  · simp [z.val.compat.map_zero p R]

/-- The `p`-map vanishes on the central ideal `range(incl p R L z)`. -/
theorem pMap_incl (r : R) :
    TauCeti.RestrictedLieAlgebra.pMap R p (incl p R L z r) = 0 := by
  ext
  · simp [TauCeti.RestrictedLieAlgebra.pMap_zero]
  · simp [z.val.compat.map_zero p R]

/-- The canonical projection `proj p R L z` as a restricted Lie algebra homomorphism. -/
def restrictedProj : TauCeti.RestrictedLieHom R (RestrictedCentralExt p R L z) L p where
  toLieHom := proj p R L z
  map_pMap' _ := by simp

@[simp] theorem toLieHom_restrictedProj :
    (restrictedProj p R L z).toLieHom = proj p R L z := (rfl)

@[simp] theorem restrictedProj_apply (u : RestrictedCentralExt p R L z) :
    restrictedProj p R L z u = u.fst := (rfl)

/-- The canonical projection `proj p R L z` preserves the `p`-map. -/
theorem proj_pMap (u : RestrictedCentralExt p R L z) :
    proj p R L z (TauCeti.RestrictedLieAlgebra.pMap R p u) =
      TauCeti.RestrictedLieAlgebra.pMap R p (proj p R L z u) :=
  (restrictedProj p R L z).map_pMap u

end RestrictedCentralExt

end RestrictedCentralExtSection

/-! ### Classification and Splitting Theorems (Hochschild Theorem 3.3) -/

section Classification

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]
  (L : Type v) [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- **Hochschild's Theorem 3.3 (section-change classification)**: two restricted `2`-cocycles
`z, z' ∈ Z^2_*(L; R)` define the same cohomology class in `H^2_*(L; R)` iff there exist
`ψ ∈ C^1(L; R)` and a restricted Lie algebra isomorphism
`Φ : RestrictedCentralExt p R L z' ≃ₗ⁅R⁆ RestrictedCentralExt p R L z` of the form
`Φ(x, r) = (x, r + ψ(x))`. -/
theorem restrictedSecondCohomologyMk_eq_iff_exists_sectionChange
    (z z' : RestrictedTwoCocycle p R L) :
    restrictedSecondCohomologyMk p R L z = restrictedSecondCohomologyMk p R L z' ↔
      ∃ (ψ : ScalarOneCochain R L)
        (Φ : RestrictedCentralExt p R L z' ≃ₗ⁅R⁆ RestrictedCentralExt p R L z),
        (∀ u : RestrictedCentralExt p R L z',
          Φ (TauCeti.RestrictedLieAlgebra.pMap R p u) =
            TauCeti.RestrictedLieAlgebra.pMap R p (Φ u)) ∧
          ∀ (x : L) (r : R),
            Φ (RestrictedCentralExt.ofProd x r) =
              RestrictedCentralExt.ofProd x (r + toDual R L ψ x) := by
  rw [restrictedSecondCohomologyMk_eq_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    have hco : ∀ x y : L,
        eval₂ z.val.cochain x y = eval₂ z'.val.cochain x y + toDual R L ψ ⁅x, y⁆ := fun x y ↦ by
      have h := congrArg (fun w : RestrictedTwoCocycle p R L ↦ eval₂ w.val.cochain x y) hψ
      simp only [AddSubgroupClass.coe_sub, TwoCochain.sub_cochain, eval₂_sub,
        coe_d₁StarCocycle, d₁Star_cochain, eval₂_d₁Pos] at h
      exact eq_add_of_sub_eq' h
    have hmap : ∀ x : L,
        z.val.map x = z'.val.map x +
          toDual R L ψ (TauCeti.RestrictedLieAlgebra.pMap R p x) := fun x ↦ by
      have h := congrArg (fun w : RestrictedTwoCocycle p R L ↦ w.val.map x) hψ
      simp only [AddSubgroupClass.coe_sub, TwoCochain.sub_map, Pi.sub_apply,
        coe_d₁StarCocycle, d₁Star_map, ind₁_def] at h
      exact eq_add_of_sub_eq' h
    let Φ : RestrictedCentralExt p R L z' ≃ₗ⁅R⁆ RestrictedCentralExt p R L z :=
      { toFun u := RestrictedCentralExt.ofProd u.fst (u.snd + toDual R L ψ u.fst)
        invFun u := RestrictedCentralExt.ofProd u.fst (u.snd - toDual R L ψ u.fst)
        map_add' _ _ := by ext <;> [simp; (simp; ring)]
        map_smul' _ _ := by ext <;> [simp; (simp; ring)]
        map_lie' {u v} := by ext <;> simp [hco u.fst v.fst]
        left_inv _ := by ext <;> simp
        right_inv _ := by ext <;> simp }
    refine ⟨ψ, Φ, fun u ↦ ?_, fun x r ↦ ?_⟩
    · change RestrictedCentralExt.ofProd (TauCeti.RestrictedLieAlgebra.pMap R p u).fst
          ((TauCeti.RestrictedLieAlgebra.pMap R p u).snd +
            toDual R L ψ (TauCeti.RestrictedLieAlgebra.pMap R p u).fst) =
        TauCeti.RestrictedLieAlgebra.pMap R p
          (RestrictedCentralExt.ofProd u.fst (u.snd + toDual R L ψ u.fst))
      ext <;> simp [hmap u.fst]
    · change RestrictedCentralExt.ofProd (RestrictedCentralExt.ofProd (z := z') x r).fst
          ((RestrictedCentralExt.ofProd (z := z') x r).snd +
            toDual R L ψ (RestrictedCentralExt.ofProd (z := z') x r).fst) = _
      simp
  · rintro ⟨ψ, Φ, hres, hΦ⟩
    refine ⟨ψ, Subtype.ext (TwoCochain.ext (scalarTwoCochain_ext fun x y ↦ ?_) (funext fun x ↦ ?_))⟩
    · have hlie := Φ.map_lie
        (RestrictedCentralExt.ofProd (z := z') x 0)
        (RestrictedCentralExt.ofProd (z := z') y 0)
      rw [RestrictedCentralExt.ofProd_lie, hΦ, hΦ, hΦ, RestrictedCentralExt.ofProd_lie] at hlie
      have hsnd := congrArg RestrictedCentralExt.snd hlie
      simp only [RestrictedCentralExt.snd_ofProd] at hsnd
      simp only [AddSubgroupClass.coe_sub, TwoCochain.sub_cochain, eval₂_sub,
        coe_d₁StarCocycle, d₁Star_cochain, eval₂_d₁Pos]
      rw [← hsnd]; ring
    · have hp := hres (RestrictedCentralExt.ofProd (z := z') x 0)
      rw [RestrictedCentralExt.pMap_ofProd, hΦ, hΦ, RestrictedCentralExt.pMap_ofProd] at hp
      have hsnd := congrArg RestrictedCentralExt.snd hp
      simp only [RestrictedCentralExt.snd_ofProd] at hsnd
      simp only [AddSubgroupClass.coe_sub, TwoCochain.sub_map, Pi.sub_apply,
        coe_d₁StarCocycle, d₁Star_map, ind₁_def]
      rw [← hsnd]; ring

/-- An ordinary scalar cohomology class `secondForget [z] ∈ H^2(L; R)` vanishes iff the central
extension `RestrictedCentralExt p R L z` admits a Lie algebra section of `proj`. -/
theorem secondForget_mk_eq_zero_iff_exists_lieSection
    (z : RestrictedTwoCocycle p R L) :
    secondForget p R L (restrictedSecondCohomologyMk p R L z) = 0 ↔
      ∃ s : L →ₗ⁅R⁆ RestrictedCentralExt p R L z,
        (RestrictedCentralExt.proj p R L z).comp s = LieHom.id := by
  rw [secondForget_mk, LieModule.Cohomology.secondCohomologyMk_eq_zero_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    have hco : ∀ x y : L, eval₂ z.val.cochain x y = toDual R L (-ψ) ⁅x, y⁆ := fun x y ↦ by
      have h := congrArg (fun c : ScalarTwoCocycle R L ↦ eval₂ c.val x y) hψ
      rw [LieModule.Cohomology.coe_d₁₂Cocycle, RestrictedTwoCocycle.coe_toScalarTwoCocycle] at h
      have hd : LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R) ψ = d₁Pos R L (-ψ) := by
        rw [d₁Pos_def]
        change _ = -(LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R) (-ψ))
        rw [map_neg]
        exact (neg_neg (LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R) ψ)).symm
      rw [hd, eval₂_d₁Pos] at h
      exact h.symm
    let s : L →ₗ⁅R⁆ RestrictedCentralExt p R L z :=
      { toFun x := RestrictedCentralExt.ofProd x (toDual R L (-ψ) x)
        map_add' _ _ := by ext <;> [simp; (simp; abel)]
        map_smul' _ _ := by ext <;> simp
        map_lie' {x y} := by ext <;> simp [hco x y] }
    exact ⟨s, by ext x; simp [s]⟩
  · rintro ⟨s, hs⟩
    have hfst : ∀ x : L, (s x).fst = x := fun x ↦ by simpa using DFunLike.congr_fun hs x
    let f : Module.Dual R L :=
      { toFun x := (s x).snd
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }
    refine ⟨-((toDual R L).symm f), Subtype.ext (scalarTwoCochain_ext fun x y ↦ ?_)⟩
    rw [LieModule.Cohomology.coe_d₁₂Cocycle, RestrictedTwoCocycle.coe_toScalarTwoCocycle]
    have hd : LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R) (-((toDual R L).symm f)) =
        d₁Pos R L ((toDual R L).symm f) := by
      rw [d₁Pos_def, map_neg]
      rfl
    rw [hd, eval₂_d₁Pos, LinearEquiv.apply_symm_apply]
    simp [f, hfst]

/-- A restricted cohomology class `[z] ∈ H^2_*(L; R)` vanishes iff the restricted central extension
`RestrictedCentralExt p R L z` admits a restricted Lie algebra section of `restrictedProj`. -/
theorem restrictedSecondCohomologyMk_eq_zero_iff_exists_restrictedSection
    (z : RestrictedTwoCocycle p R L) :
    restrictedSecondCohomologyMk p R L z = 0 ↔
      ∃ s : TauCeti.RestrictedLieHom R L (RestrictedCentralExt p R L z) p,
        (RestrictedCentralExt.restrictedProj p R L z).comp s =
          TauCeti.RestrictedLieHom.id R L p := by
  rw [restrictedSecondCohomologyMk_eq_zero_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    have hco : ∀ x y : L, eval₂ z.val.cochain x y = toDual R L ψ ⁅x, y⁆ := fun x y ↦ by
      have h := congrArg (fun w : RestrictedTwoCocycle p R L ↦ eval₂ w.val.cochain x y) hψ
      simpa using h.symm
    have hmap : ∀ x : L,
        z.val.map x = toDual R L ψ (TauCeti.RestrictedLieAlgebra.pMap R p x) := fun x ↦ by
      have h := congrArg (fun w : RestrictedTwoCocycle p R L ↦ w.val.map x) hψ
      simpa [ind₁_def] using h.symm
    let s : TauCeti.RestrictedLieHom R L (RestrictedCentralExt p R L z) p :=
      { toLieHom :=
          { toFun x := RestrictedCentralExt.ofProd x (toDual R L ψ x)
            map_add' _ _ := by ext <;> simp
            map_smul' _ _ := by ext <;> simp
            map_lie' {x y} := by ext <;> simp [hco x y] }
        map_pMap' x := by ext <;> simp [hmap x] }
    exact ⟨s, TauCeti.RestrictedLieHom.ext fun x ↦ by simp [s]⟩
  · rintro ⟨s, hs⟩
    have hfst : ∀ x : L, (s x).fst = x := fun x ↦ by simpa using DFunLike.congr_fun hs x
    let f : Module.Dual R L :=
      { toFun x := (s x).snd
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }
    refine ⟨(toDual R L).symm f,
      Subtype.ext (TwoCochain.ext (scalarTwoCochain_ext fun x y ↦ ?_) (funext fun x ↦ ?_))⟩
    · rw [coe_d₁StarCocycle, d₁Star_cochain, eval₂_d₁Pos, LinearEquiv.apply_symm_apply]
      simp [f, hfst, s.map_lie]
    · rw [coe_d₁StarCocycle, d₁Star_map, ind₁_def, LinearEquiv.apply_symm_apply]
      simp [f, hfst]

/-- A class `[z] ∈ H^2_*(L; R)` lies in `range(frobeniusToSecond p R L)` iff the underlying
ordinary central extension `RestrictedCentralExt p R L z` splits as a Lie algebra extension. -/
theorem mem_range_frobeniusToSecond_iff_exists_lieSection
    (z : RestrictedTwoCocycle p R L) :
    restrictedSecondCohomologyMk p R L z ∈ LinearMap.range (frobeniusToSecond p R L) ↔
      ∃ s : L →ₗ⁅R⁆ RestrictedCentralExt p R L z,
        (RestrictedCentralExt.proj p R L z).comp s = LieHom.id := by
  rw [range_frobeniusToSecond_eq_ker_secondForget, LinearMap.mem_ker,
    secondForget_mk_eq_zero_iff_exists_lieSection]

/-- **Realization of restricted one-dimensional central extensions**: given any restricted Lie
algebra `E`, a restricted central extension `0 → R → E → L → 0` whose `p`-map vanishes on the
central image of `R`, and an `R`-linear section `s : L →ₗ[R] E` of `π`, there exist a restricted
`2`-cocycle `z ∈ Z^2_*(L; R)` and a restricted Lie algebra isomorphism
`Φ : E ≃ₗ⁅R⁆ RestrictedCentralExt p R L z` intertwining `ι` and `π`. -/
theorem exists_restrictedTwoCocycle_of_centralExt
    {E : Type w} [LieRing E] [LieAlgebra R E] [TauCeti.RestrictedLieAlgebra R E p]
    (ι : R →ₗ[R] E) (hι_inj : Function.Injective ι)
    (π : TauCeti.RestrictedLieHom R E L p) (hπ_cent : π.toLieHom.IsCentralExtension)
    (hexact : LinearMap.range ι = π.toLieHom.ker.toSubmodule)
    (hι_pMap : ∀ r : R, TauCeti.RestrictedLieAlgebra.pMap R p (ι r) = 0)
    (s : L →ₗ[R] E) (hs : ∀ x : L, π (s x) = x) :
    ∃ (z : RestrictedTwoCocycle p R L) (Φ : E ≃ₗ⁅R⁆ RestrictedCentralExt p R L z),
      (∀ e : E, Φ (TauCeti.RestrictedLieAlgebra.pMap R p e) =
        TauCeti.RestrictedLieAlgebra.pMap R p (Φ e)) ∧
        (RestrictedCentralExt.proj p R L z).comp Φ.toLieHom = π.toLieHom ∧
        ∀ r : R, Φ (ι r) = RestrictedCentralExt.incl p R L z r := by
  -- Step 1: Extract the `R`-linear retraction `rMap : E →ₗ[R] R` determined by `ι` and `s`.
  have hπι : ∀ a : R, π (ι a) = 0 := fun a ↦ by
    have hm : ι a ∈ π.toLieHom.ker.toSubmodule := hexact ▸ LinearMap.mem_range_self ι a
    exact hm
  let eKer : R ≃ₗ[R] π.toLieHom.ker.toSubmodule :=
    (LinearEquiv.ofInjective ι hι_inj).trans (LinearEquiv.ofEq _ _ hexact)
  let kerProj : E →ₗ[R] π.toLieHom.ker.toSubmodule :=
    { toFun e := ⟨e - s (π e), by
        change π (e - s (π e)) = 0; rw [map_sub, hs (π e), sub_self]⟩
      map_add' e₁ e₂ := Subtype.ext (by
        change e₁ + e₂ - s (π (e₁ + e₂)) = (e₁ - s (π e₁)) + (e₂ - s (π e₂))
        simp only [map_add]; abel)
      map_smul' a e := Subtype.ext (by
        change a • e - s (π (a • e)) = a • (e - s (π e))
        rw [map_smul, map_smul, smul_sub]) }
  let rMap : E →ₗ[R] R := eKer.symm.toLinearMap.comp kerProj
  have hι_rMap : ∀ e : E, ι (rMap e) = e - s (π e) := fun e ↦
    congrArg Subtype.val (eKer.apply_symm_apply (kerProj e))
  have hrMap_ι : ∀ a : R, rMap (ι a) = a := fun a ↦
    hι_inj (by rw [hι_rMap, hπι a, map_zero, sub_zero])
  have hrMap_s : ∀ x : L, rMap (s x) = 0 := fun x ↦
    hι_inj (by rw [hι_rMap, hs, sub_self, map_zero])
  -- Step 2: Build the scalar `2`-cocycle `φ(x, y) = rMap ⁅s x, s y⁆` and ordinary Lie map `Ψ`.
  let φ : ScalarTwoCochain R L :=
    ⟨LinearMap.mk₂ R (fun x y ↦ (TrivialLieModule.equiv R L R).symm (rMap ⁅s x, s y⁆))
      (fun _ _ _ ↦ by rw [map_add, add_lie, map_add, map_add])
      (fun _ _ _ ↦ by rw [map_smul, smul_lie, map_smul, map_smul])
      (fun _ _ _ ↦ by rw [map_add, lie_add, map_add, map_add])
      (fun _ _ _ ↦ by rw [map_smul, lie_smul, map_smul, map_smul]),
      fun x ↦ by simp⟩
  have hevalφ : ∀ x y : L, eval₂ φ x y = rMap ⁅s x, s y⁆ := fun x y ↦ by
    rw [eval₂_def]
    exact (TrivialLieModule.equiv R L R).apply_symm_apply (rMap ⁅s x, s y⁆)
  have hφ_coc : d₂Pos R L φ = 0 := by
    ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, d₂Pos_apply, zero_apply, hevalφ, hevalφ, hevalφ, ← map_sub, ← map_add]
    have hlift : ∀ x y z : L, ⁅s ⁅x, y⁆, s z⁆ = ⁅⁅s x, s y⁆, s z⁆ := fun x y z ↦
      hπ_cent.lie_eq_of_apply_eq
        (by simp only [TauCeti.RestrictedLieHom.toLieHom_apply, hs, π.map_lie]) rfl
    rw [hlift, hlift, hlift]
    have hjac : ⁅⁅s (v 0), s (v 1)⁆, s (v 2)⁆ - ⁅⁅s (v 0), s (v 2)⁆, s (v 1)⁆ +
        ⁅⁅s (v 1), s (v 2)⁆, s (v 0)⁆ = 0 := by
      have hleib := leibniz_lie (s (v 0)) (s (v 1)) (s (v 2))
      rw [← lie_skew (s (v 0)) ⁅s (v 1), s (v 2)⁆,
        ← lie_skew (s (v 1)) ⁅s (v 0), s (v 2)⁆] at hleib
      have hzero := sub_eq_zero.mpr hleib
      calc
        ⁅⁅s (v 0), s (v 1)⁆, s (v 2)⁆ - ⁅⁅s (v 0), s (v 2)⁆, s (v 1)⁆ +
            ⁅⁅s (v 1), s (v 2)⁆, s (v 0)⁆
            = -(-⁅⁅s (v 1), s (v 2)⁆, s (v 0)⁆ -
                (⁅⁅s (v 0), s (v 1)⁆, s (v 2)⁆ + -⁅⁅s (v 0), s (v 2)⁆, s (v 1)⁆)) := by abel
        _ = 0 := by rw [hzero, neg_zero]
    rw [hjac, map_zero]
  let c : ScalarTwoCocycle R L := ⟨φ, (mem_scalarTwoCocycle_iff_d₂Pos_eq_zero R L φ).mpr hφ_coc⟩
  let Ψ : E →ₗ⁅R⁆ LieAlgebra.ofTwoCocycle c :=
    { toFun e := LieAlgebra.ofProd c (π e, (TrivialLieModule.equiv R L R).symm (rMap e))
      map_add' _ _ := by rw [map_add, map_add, map_add, ← Prod.mk_add_mk, LieAlgebra.of_add]
      map_smul' _ _ := by
        rw [map_smul, map_smul, map_smul, RingHom.id_apply, ← Prod.smul_mk, LieAlgebra.of_smul]
      map_lie' {e₁ e₂} := by
        rw [LieAlgebra.bracket_ofTwoCocycle]
        simp only [Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero, π.map_lie]
        congr 1
        refine Prod.ext rfl ?_
        apply (TrivialLieModule.equiv R L R).injective
        rw [LinearEquiv.apply_symm_apply]
        simp only [c, φ, LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]
        rw [hπ_cent.lie_eq_of_apply_eq (hs (π e₁)).symm (hs (π e₂)).symm] }
  -- Step 3: Define `ω(x) = rMap ((s x)^[p])` and verify `IsPhiCompatible` and `ind₂ p R φ = 0`.
  let ω : L → R := fun x ↦ rMap (TauCeti.RestrictedLieAlgebra.pMap R p (s x))
  have hcompat : IsPhiCompatible p R φ ω := by
    rw [isPhiCompatible_iff]
    refine ⟨fun a x ↦ ?_, fun x y ↦ ?_⟩
    · simp only [ω, map_smul, TauCeti.RestrictedLieAlgebra.pMap_smul, smul_eq_mul]
    · simp only [ω, map_add, TauCeti.RestrictedLieAlgebra.pMap_add]
      congr 1
      have hψj :
          Ψ (TauCeti.LieAlgebra.jacobson p (s x) (s y)) =
            TauCeti.LieAlgebra.jacobson p (LieAlgebra.ofProd c (x, 0))
              (LieAlgebra.ofProd c (y, 0)) := by
        rw [Ψ.map_jacobson]
        simp [Ψ, hs, hrMap_s]
      have hsnd_j := congrArg
        (fun w ↦ TrivialLieModule.equiv R L R ((LieAlgebra.ofProd c).symm w).2) hψj
      rw [phiCompatSum_eq_snd_jacobson p R c x y] at hsnd_j
      have hrMap_j :
          TrivialLieModule.equiv R L R ((LieAlgebra.ofProd c).symm
            (Ψ (TauCeti.LieAlgebra.jacobson p (s x) (s y)))).2 =
          rMap (TauCeti.LieAlgebra.jacobson p (s x) (s y)) := by
        change TrivialLieModule.equiv R L R
          ((LieAlgebra.ofProd c).symm (LieAlgebra.ofProd c (_, _))).2 = _
        simp
      rw [← hrMap_j]
      exact hsnd_j
  have hind : ind₂ p R φ = 0 := by
    funext g h
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [ind₂_def, Pi.zero_apply, Pi.zero_apply, hevalφ, hevalφ, sub_eq_zero]
    have hs_pMap : ⁅s g, s (TauCeti.RestrictedLieAlgebra.pMap R p h)⁆ =
        ⁅s g, TauCeti.RestrictedLieAlgebra.pMap R p (s h)⁆ :=
      hπ_cent.lie_eq_of_apply_eq rfl
        (by simp only [TauCeti.RestrictedLieHom.toLieHom_apply, hs, π.map_pMap])
    have hs_iter : ⁅s g, TauCeti.RestrictedLieAlgebra.pMap R p (s h)⁆ =
        iterRightBracket (s g) (s h) p := by
      rw [← neg_neg (iterRightBracket (s g) (s h) p),
        ← ad_pow_prime_eq_neg_iterRightBracket p R (s h) (s g),
        ← TauCeti.RestrictedLieAlgebra.pMap_lie, ← lie_skew]
    have hs_iter_succ :
        iterRightBracket (s g) (s h) p = ⁅iterRightBracket (s g) (s h) (p - 1), s h⁆ := by
      rw [← iterRightBracket_succ]
      exact congrArg (iterRightBracket (s g) (s h)) (Nat.sub_add_cancel hp1).symm
    have hs_iter_lift : ⁅iterRightBracket (s g) (s h) (p - 1), s h⁆ =
        ⁅s (iterRightBracket g h (p - 1)), s h⁆ :=
      hπ_cent.lie_eq_of_apply_eq
        (by
          rw [map_iterRightBracket π.toLieHom]
          simp only [TauCeti.RestrictedLieHom.toLieHom_apply, hs]) rfl
    rw [hs_pMap, hs_iter, hs_iter_succ, hs_iter_lift]
  -- Step 4: Assemble `z` and the restricted Lie isomorphism `Φ` intertwining `π` and `ι`.
  let z : RestrictedTwoCocycle p R L :=
    ⟨⟨φ, ω, hcompat⟩, (mem_restrictedTwoCocycle_iff p R L _).mpr ⟨hφ_coc, hind⟩⟩
  let Φ : E ≃ₗ⁅R⁆ RestrictedCentralExt p R L z :=
    { toFun e := RestrictedCentralExt.ofProd (π e) (rMap e)
      invFun u := s u.fst + ι u.snd
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp
      map_lie' {e₁ e₂} := by
        ext
        · simp [π.map_lie]
        · simp [z, hevalφ, hπ_cent.lie_eq_of_apply_eq (hs (π e₁)).symm (hs (π e₂)).symm]
      left_inv e := by
        simp only [RestrictedCentralExt.fst_ofProd, RestrictedCentralExt.snd_ofProd, hι_rMap]
        abel
      right_inv u := by
        ext
        · simp [hs, hπι u.snd]
        · simp [hrMap_s, hrMap_ι] }
  refine ⟨z, Φ, fun e ↦ ?_, by ext e; simp [Φ], fun r ↦ ?_⟩
  · have he : e = s (π e) + ι (rMap e) := by rw [hι_rMap]; abel
    have hcent : ι (rMap e) ∈ LieAlgebra.center R E :=
      hπ_cent.ker_le_center (LieHom.mem_ker.mpr (hπι (rMap e)))
    have hlie0 : ⁅s (π e), ι (rMap e)⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule R E E _).mp hcent (s (π e))
    have hpE : TauCeti.RestrictedLieAlgebra.pMap R p e =
        TauCeti.RestrictedLieAlgebra.pMap R p (s (π e)) := by
      conv_lhs => rw [he]
      rw [TauCeti.RestrictedLieAlgebra.pMap_add_of_lie_eq_zero hlie0, hι_pMap, add_zero]
    change RestrictedCentralExt.ofProd (π (TauCeti.RestrictedLieAlgebra.pMap R p e))
        (rMap (TauCeti.RestrictedLieAlgebra.pMap R p e)) =
      TauCeti.RestrictedLieAlgebra.pMap R p (RestrictedCentralExt.ofProd (π e) (rMap e))
    ext
    · simp [π.map_pMap]
    · simp [hpE, z, ω]
  · change RestrictedCentralExt.ofProd (π (ι r)) (rMap (ι r)) =
      RestrictedCentralExt.incl p R L z r
    ext <;> simp [hπι r, hrMap_ι]

end Classification

end LieAlgebra.RestrictedCohomology
