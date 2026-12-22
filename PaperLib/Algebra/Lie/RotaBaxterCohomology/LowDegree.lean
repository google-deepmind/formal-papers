/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.RotaBaxterCohomology.Complex
import Mathlib.Tactic.FinCases

/-!
# Low-Degree Relative Rota–Baxter Lie Algebra Cohomology

Over an arbitrary commutative ring `R`, this module identifies degree-`1` and degree-`2` cochains
of a relative Rota–Baxter Lie algebra `(A, V, T)` with coefficients in a representation
`rep : LieAlgebra.RelRotaBaxter.Rep T S` on `S : M →ₗ[R] B`, computes the explicit degree-`1`
differential `d12`, constructs the `1`-cocycle, `2`-cocycle, and `2`-coboundary submodules and the
second cohomology module `secondCohomology`, proves `isTwoCocycle_iff_d_two_eq_zero`, and gives
a nontrivial coboundary witness on `upperTriangularOp R`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LieAlgebra.RelRotaBaxter.Cohomology.OneCochain`,
  `LieAlgebra.RelRotaBaxter.Cohomology.TwoCochain`: concrete degree-`1` and degree-`2` cochain
  spaces.
* `LieAlgebra.RelRotaBaxter.Cohomology.cochainOneEquiv`,
  `LieAlgebra.RelRotaBaxter.Cohomology.cochainTwoEquiv`: `R`-linear equivalences identifying
  `Cochain` in degrees `1` and `2` with `OneCochain` and `TwoCochain`.
* `LieAlgebra.RelRotaBaxter.Cohomology.d12`, `LieAlgebra.RelRotaBaxter.Cohomology.d12Cocycle`:
  explicit degree-`1` differential and its corestriction to `twoCocycle rep`.
* `LieAlgebra.RelRotaBaxter.Cohomology.oneCocycle`,
  `LieAlgebra.RelRotaBaxter.Cohomology.IsTwoCocycle`,
  `LieAlgebra.RelRotaBaxter.Cohomology.twoCocycle`,
  `LieAlgebra.RelRotaBaxter.Cohomology.twoCoboundary`: `1`-cocycles `𝒵¹(𝒜, ℬ)`, `2`-cocycles
  `𝒵²(𝒜, ℬ)`, and `2`-coboundaries `ℬ²(𝒜, ℬ)`.
* `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomology`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyMk`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyLift`: second cohomology `R`-module
  `ℋ²(𝒜, ℬ) = 𝒵²(𝒜, ℬ) ⧸ ℬ²(𝒜, ℬ)`, quotient map, and universal descent.

## Main results

* `LieAlgebra.RelRotaBaxter.Cohomology.cochainTwoEquiv_d_one`: agreement of `d12` with `d rep 1`
  under `cochainOneEquiv` and `cochainTwoEquiv`.
* `LieAlgebra.RelRotaBaxter.Cohomology.mem_oneCocycle_iff`,
  `LieAlgebra.RelRotaBaxter.Cohomology.mem_twoCocycle_iff`,
  `LieAlgebra.RelRotaBaxter.Cohomology.isTwoCocycle_iff_d_two_eq_zero`: explicit equational
  characterizations of `1`-cocycles and `2`-cocycles.
* `LieAlgebra.RelRotaBaxter.Cohomology.d12_mem_twoCocycle`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyMk_surjective`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyMk_eq_zero_iff`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyMk_d12Cocycle`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyMk_eq_iff`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomology_hom_ext`,
  `LieAlgebra.RelRotaBaxter.Cohomology.secondCohomologyLift_mk`: cocycle inclusion and quotient API
  for `secondCohomology`.
* `LieAlgebra.RelRotaBaxter.Cohomology.upperTriangularCohomWitness_mem_twoCoboundary`: nontrivial
  coboundary witness on `upperTriangularOp R`.

## References

* J. Jiang and Y. Sheng, *Representations and cohomologies of relative Rota–Baxter Lie algebras
  and applications*, J. Algebra **602** (2022), 637–670, `doi:10.1016/j.jalgebra.2022.03.027`.
* A. Lazarev, Y. Sheng, and R. Tang, *Deformations and homotopy theory of relative Rota–Baxter Lie
  algebras*, Comm. Math. Phys. **383** (2021), 595–631, `doi:10.1007/s00220-020-03881-3`.
* A. Das, *Cohomology and deformations of twisted Rota–Baxter operators and NS-algebras*, J.
  Homotopy Relat. Struct. **17** (2022), 233–262, `doi:10.1007/s40062-022-00305-y`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`, `ISBN 0-521-43500-5`.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  `ISBN 3-540-64242-0`.
* Qinxiu Sun, Qianwen Zhu, *Non-abelian extensions of relative Rota-Baxter Lie algebras and
  Wells type exact sequences*, arXiv:2404.02752 (2024) (source licensed under CC BY 4.0).

## Tags

relative Rota--Baxter operator, Lie algebra cohomology, low-degree cocycles, coboundaries
-/

public section

universe uR uA uV uB uM

namespace LieAlgebra.RelRotaBaxter.Cohomology

open Fin AlternatingMap TauCeti.LieModule.Cohomology

section LowDegreeTypes

private lemma vecCons_singleton_eq_update {X : Type*} [Zero X] (x : X) :
    ![x] = Function.update ![(0 : X)] 0 x := by
  ext i; fin_cases i; rfl

private def oneLinEquiv (R : Type uR) (X : Type*) (Y : Type*)
    [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :
    (X [⋀^Fin 1]→ₗ[R] Y) ≃ₗ[R] (X →ₗ[R] Y) where
  toFun f :=
    { toFun := fun x ↦ f ![x]
      map_add' := fun x y ↦ by
        rw [vecCons_singleton_eq_update (x + y), vecCons_singleton_eq_update x,
          vecCons_singleton_eq_update y, f.map_update_add]
      map_smul' := fun c x ↦ by
        rw [vecCons_singleton_eq_update (c • x), vecCons_singleton_eq_update x,
          f.map_update_smul, RingHom.id_apply] }
  invFun g := AlternatingMap.ofSubsingleton R X Y 0 g
  left_inv f := AlternatingMap.ext fun v ↦ congrArg f (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp]
private theorem oneLinEquiv_apply {R : Type uR} {X : Type*} {Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X [⋀^Fin 1]→ₗ[R] Y) (x : X) : oneLinEquiv R X Y f x = f ![x] := rfl

@[simp]
private theorem oneLinEquiv_symm_apply {R : Type uR} {X : Type*} {Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (g : X →ₗ[R] Y) (v : Fin 1 → X) : (oneLinEquiv R X Y).symm g v = g (v 0) := rfl

variable (R : Type uR) (A : Type uA) (V : Type uV) (B : Type uB) (M : Type uM)
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

/-- Low-degree `1`-cochains `(A →ₗ[R] B) × (V →ₗ[R] M)`. -/
abbrev OneCochain :=
  (A →ₗ[R] B) × (V →ₗ[R] M)

/-- Equivalence identifying `Cochain R A V B M 1` with `OneCochain R A V B M`. -/
def cochainOneEquiv : Cochain R A V B M 1 ≃ₗ[R] OneCochain R A V B M where
  toFun c := (oneLinEquiv R A B c.1, c.2 ![])
  invFun c := ((oneLinEquiv R A B).symm c.1, AlternatingMap.constOfIsEmpty R A (Fin 0) c.2)
  left_inv c := Prod.ext ((oneLinEquiv R A B).symm_apply_apply c.1)
    (AlternatingMap.ext fun _v ↦ congrArg c.2 (Subsingleton.elim _ _))
  right_inv _c := Prod.ext rfl rfl
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl

end LowDegreeTypes

section TwoCochainTypes

variable (R : Type uR) (A : Type uA) (V : Type uV) (B : Type uB) (M : Type uM)
  [CommRing R] [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

/-- Low-degree `2`-cochains `twoCochain R A B × (A →ₗ[R] V →ₗ[R] M) × (V →ₗ[R] B)`. -/
abbrev TwoCochain :=
  _root_.LieModule.Cohomology.twoCochain R A B × (A →ₗ[R] V →ₗ[R] M) × (V →ₗ[R] B)

/-- Equivalence identifying `Cochain R A V B M 2` with `TwoCochain R A V B M`. -/
def cochainTwoEquiv : Cochain R A V B M 2 ≃ₗ[R] TwoCochain R A V B M where
  toFun c :=
    (twoCochainEquiv R A B c.1.1,
      oneLinEquiv R A (V →ₗ[R] M) c.1.2,
      oneLinEquiv R V B c.2)
  invFun c :=
    (((twoCochainEquiv R A B).symm c.1,
      (oneLinEquiv R A (V →ₗ[R] M)).symm c.2.1),
      (oneLinEquiv R V B).symm c.2.2)
  left_inv c := by
    rcases c with ⟨⟨fB, fM⟩, θ⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (twoCochainEquiv R A B).symm_apply_apply fB
    · exact (oneLinEquiv R A (V →ₗ[R] M)).symm_apply_apply fM
    · exact (oneLinEquiv R V B).symm_apply_apply θ
  right_inv c := by
    rcases c with ⟨fB, fM, θ⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (twoCochainEquiv R A B).apply_symm_apply fB
    · exact (oneLinEquiv R A (V →ₗ[R] M)).apply_symm_apply fM
    · exact (oneLinEquiv R V B).apply_symm_apply θ
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

end TwoCochainTypes

section EquivSimps

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

@[simp]
theorem cochainOneEquiv_fst (c : Cochain R A V B M 1) (x : A) :
    (cochainOneEquiv R A V B M c).1 x = c.1 ![x] := by rfl

@[simp]
theorem cochainOneEquiv_snd (c : Cochain R A V B M 1) :
    (cochainOneEquiv R A V B M c).2 = c.2 ![] := by rfl

@[simp]
theorem cochainOneEquiv_symm_fst (φ : OneCochain R A V B M) (x : A) :
    ((cochainOneEquiv R A V B M).symm φ).1 ![x] = φ.1 x := by rfl

@[simp]
theorem cochainOneEquiv_symm_snd (φ : OneCochain R A V B M) :
    ((cochainOneEquiv R A V B M).symm φ).2 ![] = φ.2 := by rfl

end EquivSimps

section TwoEquivSimps

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

@[simp]
theorem cochainTwoEquiv_fst (c : Cochain R A V B M 2) (x y : A) :
    (cochainTwoEquiv R A V B M c).1 x y = c.1.1 ![x, y] := by
  have h : (cochainTwoEquiv R A V B M c).1 = twoCochainEquiv R A B c.1.1 := rfl
  rw [h, twoCochainEquiv_apply]

@[simp]
theorem cochainTwoEquiv_snd_fst (c : Cochain R A V B M 2) (x : A) (v : V) :
    (cochainTwoEquiv R A V B M c).2.1 x v = c.1.2 ![x] v := by rfl

@[simp]
theorem cochainTwoEquiv_snd_snd (c : Cochain R A V B M 2) (v : V) :
    (cochainTwoEquiv R A V B M c).2.2 v = c.2 ![v] := by rfl

@[simp]
theorem cochainTwoEquiv_symm_fst (f : TwoCochain R A V B M) (x y : A) :
    ((cochainTwoEquiv R A V B M).symm f).1.1 ![x, y] = f.1 x y := by
  have h : ((cochainTwoEquiv R A V B M).symm f).1.1 = (twoCochainEquiv R A B).symm f.1 := rfl
  rw [h, twoCochainEquiv_symm_apply]
  rfl

@[simp]
theorem cochainTwoEquiv_symm_snd_fst (f : TwoCochain R A V B M) (x : A) (v : V) :
    ((cochainTwoEquiv R A V B M).symm f).1.2 ![x] v = f.2.1 x v := by rfl

@[simp]
theorem cochainTwoEquiv_symm_snd_snd (f : TwoCochain R A V B M) (v : V) :
    ((cochainTwoEquiv R A V B M).symm f).2 ![v] = f.2.2 v := by rfl

end TwoEquivSimps

section LowDegree

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM}
  [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V] [LieModule R A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

private def d12B (rep : Rep T S) :
    OneCochain R A V B M →ₗ[R] _root_.LieModule.Cohomology.twoCochain R A B where
  toFun φ :=
    { val :=
        { toFun := fun x ↦
            { toFun := fun y ↦ rep.rhoB x (φ.1 y) - rep.rhoB y (φ.1 x) - φ.1 ⁅x, y⁆
              map_add' := fun _ _ ↦ by simp; abel
              map_smul' := fun _ _ ↦ by simp [smul_sub] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] }
      property := fun x ↦ by simp }
  map_add' φ ψ := by
    ext x y
    change rep.rhoB x (φ.1 y + ψ.1 y) - rep.rhoB y (φ.1 x + ψ.1 x) -
        (φ.1 ⁅x, y⁆ + ψ.1 ⁅x, y⁆) =
      (rep.rhoB x (φ.1 y) - rep.rhoB y (φ.1 x) - φ.1 ⁅x, y⁆) +
        (rep.rhoB x (ψ.1 y) - rep.rhoB y (ψ.1 x) - ψ.1 ⁅x, y⁆)
    rw [map_add, map_add]; abel
  map_smul' c φ := by
    ext x y
    change rep.rhoB x (c • φ.1 y) - rep.rhoB y (c • φ.1 x) - c • φ.1 ⁅x, y⁆ =
      c • (rep.rhoB x (φ.1 y) - rep.rhoB y (φ.1 x) - φ.1 ⁅x, y⁆)
    rw [map_smul, map_smul, smul_sub, smul_sub]

private def d12M (rep : Rep T S) :
    OneCochain R A V B M →ₗ[R] (A →ₗ[R] V →ₗ[R] M) where
  toFun φ :=
    { toFun := fun x ↦
        { toFun := fun v ↦ -rep.mu v (φ.1 x) + rep.rhoM x (φ.2 v) - φ.2 ⁅x, v⁆
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add, smul_sub] }
  map_add' φ ψ := by
    ext x v
    change -rep.mu v (φ.1 x + ψ.1 x) + rep.rhoM x (φ.2 v + ψ.2 v) -
        (φ.2 ⁅x, v⁆ + ψ.2 ⁅x, v⁆) =
      (-rep.mu v (φ.1 x) + rep.rhoM x (φ.2 v) - φ.2 ⁅x, v⁆) +
        (-rep.mu v (ψ.1 x) + rep.rhoM x (ψ.2 v) - ψ.2 ⁅x, v⁆)
    rw [map_add, map_add]; abel
  map_smul' c φ := by
    ext x v
    change -rep.mu v (c • φ.1 x) + rep.rhoM x (c • φ.2 v) - c • φ.2 ⁅x, v⁆ =
      c • (-rep.mu v (φ.1 x) + rep.rhoM x (φ.2 v) - φ.2 ⁅x, v⁆)
    rw [map_smul, map_smul, smul_sub, smul_add, smul_neg]

private def d12T (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    OneCochain R A V B M →ₗ[R] (V →ₗ[R] B) where
  toFun φ :=
    { toFun := fun v ↦ -φ.1 (T v) + S (φ.2 v)
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  map_add' φ ψ := by
    ext v
    change -(φ.1 (T v) + ψ.1 (T v)) + S (φ.2 v + ψ.2 v) =
      (-φ.1 (T v) + S (φ.2 v)) + (-ψ.1 (T v) + S (ψ.2 v))
    rw [map_add]; abel
  map_smul' c φ := by
    ext v
    change -(c • φ.1 (T v)) + S (c • φ.2 v) = c • (-φ.1 (T v) + S (φ.2 v))
    rw [map_smul, smul_add, smul_neg]

/-- Explicit degree-`1` differential `d₁₂ : OneCochain →ₗ[R] TwoCochain`. -/
def d12 (rep : Rep T S) : OneCochain R A V B M →ₗ[R] TwoCochain R A V B M :=
  (d12B rep).prod ((d12M rep).prod (d12T T S))

@[simp]
theorem d12_fst_apply (rep : Rep T S) (φ : OneCochain R A V B M) (x y : A) :
    (d12 rep φ).1 x y = rep.rhoB x (φ.1 y) - rep.rhoB y (φ.1 x) - φ.1 ⁅x, y⁆ := by rfl

@[simp]
theorem d12_snd_fst_apply (rep : Rep T S) (φ : OneCochain R A V B M) (x : A) (v : V) :
    (d12 rep φ).2.1 x v = -rep.mu v (φ.1 x) + rep.rhoM x (φ.2 v) - φ.2 ⁅x, v⁆ := by rfl

@[simp]
theorem d12_snd_snd_apply (rep : Rep T S) (φ : OneCochain R A V B M) (v : V) :
    (d12 rep φ).2.2 v = -φ.1 (T v) + S (φ.2 v) := by rfl

/-- In degree `1`, the cochain differential agrees with `d12` under `cochainOneEquiv` and
`cochainTwoEquiv`. -/
theorem cochainTwoEquiv_d_one [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (c : Cochain R A V B M 1) :
    cochainTwoEquiv R A V B M (d rep 1 c) = d12 rep (cochainOneEquiv R A V B M c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine DFunLike.ext _ _ fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [cochainTwoEquiv_fst, d_one_fst_fst, deltaB_zero_apply]
    rfl
  · ext x v
    have hdm : deltaM rep 0 c = deltaM rep 0 (c.1, c.2) := rfl
    rw [cochainTwoEquiv_snd_fst, d_one_fst_snd, hdm, deltaM_zero_apply]
    rfl
  · ext v
    have hc : hT T S 0 c = hT T S 0 (c.1, c.2) := rfl
    have h1 : T ∘ ![v] = ![T v] := by ext i; fin_cases i; rfl
    rw [cochainTwoEquiv_snd_snd, d_one_snd, hc, hT_apply, add_apply, hB_apply, hM_zero_apply,
      pow_one, neg_one_zsmul, h1]
    rfl

/-- The `R`-submodule of `1`-cocycles `𝒵¹(𝒜, ℬ) = ker (d12 rep)`. -/
def oneCocycle (rep : Rep T S) : Submodule R (OneCochain R A V B M) :=
  LinearMap.ker (d12 rep)

theorem mem_oneCocycle_iff (rep : Rep T S) {φ : OneCochain R A V B M} :
    φ ∈ oneCocycle rep ↔
      (∀ x y : A, rep.rhoB x (φ.1 y) - rep.rhoB y (φ.1 x) = φ.1 ⁅x, y⁆) ∧
      (∀ (x : A) (v : V), rep.mu v (φ.1 x) + φ.2 ⁅x, v⁆ = rep.rhoM x (φ.2 v)) ∧
      (∀ v : V, φ.1 (T v) = S (φ.2 v)) := by
  rw [oneCocycle, LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun x v ↦ ?_, fun v ↦ ?_⟩
    · have hxy := congrArg (fun c ↦ c.1 x y) h
      change rep.rhoB x (φ.1 y) - rep.rhoB y (φ.1 x) - φ.1 ⁅x, y⁆ = 0 at hxy
      exact sub_eq_zero.mp hxy
    · have hxv := congrArg (fun c ↦ c.2.1 x v) h
      simp only [d12_snd_fst_apply, Prod.snd_zero, Prod.fst_zero, LinearMap.zero_apply] at hxv
      have h' : rep.mu v (φ.1 x) + φ.2 ⁅x, v⁆ - rep.rhoM x (φ.2 v) = 0 := by
        rw [← neg_eq_zero]; convert hxv using 1; abel
      exact sub_eq_zero.mp h'
    · have hv := congrArg (fun c ↦ c.2.2 v) h
      simp only [d12_snd_snd_apply, Prod.snd_zero, LinearMap.zero_apply] at hv
      have h' : φ.1 (T v) - S (φ.2 v) = 0 := by rw [← neg_eq_zero]; convert hv using 1; abel
      exact sub_eq_zero.mp h'
  · rintro ⟨h1, h2, h3⟩
    ext x y
    · simp [h1 x y]
    · simp [← h2 x y]
    · simp [h3 x]

/-- Predicate characterizing `2`-cocycles `(f_B, f_M, θ) ∈ 𝒵²(𝒜, ℬ)`. -/
def IsTwoCocycle (rep : Rep T S) (f : TwoCochain R A V B M) : Prop :=
  (∀ x y z : A,
    rep.rhoB x (f.1 y z) + rep.rhoB z (f.1 x y) - rep.rhoB y (f.1 x z) -
      f.1 ⁅x, y⁆ z - f.1 ⁅y, z⁆ x + f.1 ⁅x, z⁆ y = 0) ∧
  (∀ (x y : A) (v : V),
    -f.2.1 ⁅x, y⁆ v + rep.mu v (f.1 x y) + rep.rhoM x (f.2.1 y v) -
      rep.rhoM y (f.2.1 x v) + f.2.1 x ⁅y, v⁆ - f.2.1 y ⁅x, v⁆ = 0) ∧
  (∀ v₁ v₂ : V,
    rep.rhoB (T v₁) (f.2.2 v₂) - rep.rhoB (T v₂) (f.2.2 v₁) -
      S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁)) -
      f.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) + f.1 (T v₁) (T v₂) -
      S (f.2.1 (T v₁) v₂ - f.2.1 (T v₂) v₁) = 0)

omit [LieModule R A V] in
/-- Characterizing conjunction for `IsTwoCocycle`. -/
theorem isTwoCocycle_def (rep : Rep T S) (f : TwoCochain R A V B M) :
    IsTwoCocycle rep f ↔
      (∀ x y z : A,
        rep.rhoB x (f.1 y z) + rep.rhoB z (f.1 x y) - rep.rhoB y (f.1 x z) -
          f.1 ⁅x, y⁆ z - f.1 ⁅y, z⁆ x + f.1 ⁅x, z⁆ y = 0) ∧
      (∀ (x y : A) (v : V),
        -f.2.1 ⁅x, y⁆ v + rep.mu v (f.1 x y) + rep.rhoM x (f.2.1 y v) -
          rep.rhoM y (f.2.1 x v) + f.2.1 x ⁅y, v⁆ - f.2.1 y ⁅x, v⁆ = 0) ∧
      (∀ v₁ v₂ : V,
        rep.rhoB (T v₁) (f.2.2 v₂) - rep.rhoB (T v₂) (f.2.2 v₁) -
          S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁)) -
          f.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) + f.1 (T v₁) (T v₂) -
          S (f.2.1 (T v₁) v₂ - f.2.1 (T v₂) v₁) = 0) :=
  Iff.rfl

omit [LieModule R A V] in
private lemma isTwoCocycleB_iff_deltaB_eq_zero (rep : Rep T S) (f : TwoCochain R A V B M) :
    (∀ x y z : A,
      rep.rhoB x (f.1 y z) + rep.rhoB z (f.1 x y) - rep.rhoB y (f.1 x z) -
        f.1 ⁅x, y⁆ z - f.1 ⁅y, z⁆ x + f.1 ⁅x, z⁆ y = 0) ↔
      deltaB rep 1 ((cochainTwoEquiv R A V B M).symm f).1.1 = 0 := by
  have hfun : ∀ x y z : A,
      (deltaB rep 1 ((cochainTwoEquiv R A V B M).symm f).1.1) ![x, y, z] =
        rep.rhoB x (f.1 y z) + rep.rhoB z (f.1 x y) - rep.rhoB y (f.1 x z) -
          f.1 ⁅x, y⁆ z - f.1 ⁅y, z⁆ x + f.1 ⁅x, z⁆ y := by
    intro x y z
    rw [deltaB_one_apply]
    simp
  constructor
  · intro h; ext xs
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, xs = ![x, y, z] :=
      ⟨xs 0, xs 1, xs 2, by ext i; fin_cases i <;> rfl⟩
    rw [hfun x y z, h x y z, zero_apply]
  · intro h x y z; rw [← hfun x y z, h, zero_apply]

private lemma isTwoCocycleM_iff_deltaM_eq_zero (rep : Rep T S) (f : TwoCochain R A V B M) :
    (∀ (x y : A) (v : V),
      -f.2.1 ⁅x, y⁆ v + rep.mu v (f.1 x y) + rep.rhoM x (f.2.1 y v) -
        rep.rhoM y (f.2.1 x v) + f.2.1 x ⁅y, v⁆ - f.2.1 y ⁅x, v⁆ = 0) ↔
      deltaM rep 1 ((cochainTwoEquiv R A V B M).symm f).1 = 0 := by
  have hfun : ∀ (x y : A) (v : V),
      (deltaM rep 1 ((cochainTwoEquiv R A V B M).symm f).1) ![x, y] v =
        -f.2.1 ⁅x, y⁆ v + rep.mu v (f.1 x y) + rep.rhoM x (f.2.1 y v) -
          rep.rhoM y (f.2.1 x v) + f.2.1 x ⁅y, v⁆ - f.2.1 y ⁅x, v⁆ := by
    intro x y v
    rw [deltaM_one_apply]
    simp
  constructor
  · intro h; ext xs v
    obtain ⟨x, y, rfl⟩ : ∃ x y, xs = ![x, y] := ⟨xs 0, xs 1, by ext i; fin_cases i <;> rfl⟩
    rw [hfun x y v, h x y v, zero_apply, LinearMap.zero_apply]
  · intro h x y v; rw [← hfun x y v, h, zero_apply, LinearMap.zero_apply]

private lemma isTwoCocycleV_iff_partialOp_add_hT_eq_zero [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (f : TwoCochain R A V B M) :
    (∀ v₁ v₂ : V,
      rep.rhoB (T v₁) (f.2.2 v₂) - rep.rhoB (T v₂) (f.2.2 v₁) -
        S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁)) -
        f.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) + f.1 (T v₁) (T v₂) -
        S (f.2.1 (T v₁) v₂ - f.2.1 (T v₂) v₁) = 0) ↔
      partialOp rep 1 ((cochainTwoEquiv R A V B M).symm f).2 +
        hT T S 1 ((cochainTwoEquiv R A V B M).symm f).1 = 0 := by
  let c := (cochainTwoEquiv R A V B M).symm f
  have hfun : ∀ v₁ v₂ : V, (partialOp rep 1 c.2 + hT T S 1 c.1) ![v₁, v₂] =
      rep.rhoB (T v₁) (f.2.2 v₂) - rep.rhoB (T v₂) (f.2.2 v₁) -
        S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁)) -
        f.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) + f.1 (T v₁) (T v₂) -
        S (f.2.1 (T v₁) v₂ - f.2.1 (T v₂) v₁) := by
    intro v₁ v₂
    have hp : partialOp rep 1 c.2 ![v₁, v₂] =
        rep.rhoB (T v₁) (f.2.2 v₂) - rep.rhoB (T v₂) (f.2.2 v₁) -
          S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁)) -
          f.2.2 (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) := by
      rw [partialOp_one_apply]
      simp [c]
    have hh : hT T S 1 c.1 ![v₁, v₂] =
        f.1 (T v₁) (T v₂) - S (f.2.1 (T v₁) v₂ - f.2.1 (T v₂) v₁) := by
      have hT2 : T ∘ ![v₁, v₂] = ![T v₁, T v₂] := by ext i; fin_cases i <;> rfl
      have hrem0' : (fun j : Fin 1 ↦ T ((0 : Fin 2).removeNth ![v₁, v₂] j)) = ![T v₂] := by
        ext i; fin_cases i; rfl
      have hrem1' : (fun j : Fin 1 ↦ T ((1 : Fin 2).removeNth ![v₁, v₂] j)) = ![T v₁] := by
        ext i; fin_cases i; rfl
      have hpow : (-1 : ℤ) ^ (1 + 1) = 1 := by norm_num
      rw [hT_apply, add_apply, hB_apply, hpow, one_zsmul, hT2, hM_apply, Fin.sum_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_zero, pow_one, one_zsmul, neg_one_zsmul, hrem0', hrem1']
      have hf0 : c.1.1 ![T v₁, T v₂] = f.1 (T v₁) (T v₂) := cochainTwoEquiv_symm_fst f _ _
      have hf1 : c.1.2 ![T v₁] v₂ = f.2.1 (T v₁) v₂ := cochainTwoEquiv_symm_snd_fst f _ _
      have hf2 : c.1.2 ![T v₂] v₁ = f.2.1 (T v₂) v₁ := cochainTwoEquiv_symm_snd_fst f _ _
      rw [hf0, hf1, hf2, map_sub]
      abel
    rw [add_apply, hp, hh]
    abel
  constructor
  · intro h; ext xs
    obtain ⟨v₁, v₂, rfl⟩ : ∃ v₁ v₂, xs = ![v₁, v₂] := ⟨xs 0, xs 1, by ext i; fin_cases i <;> rfl⟩
    rw [hfun v₁ v₂, h v₁ v₂, zero_apply]
  · intro h v₁ v₂; rw [← hfun v₁ v₂, h, zero_apply]

/-- A `2`-cochain `f` satisfies `IsTwoCocycle rep f` iff `d rep 2` vanishes on
`cochainTwoEquiv.symm f`. -/
theorem isTwoCocycle_iff_d_two_eq_zero [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (f : TwoCochain R A V B M) :
    IsTwoCocycle rep f ↔ d rep 2 ((cochainTwoEquiv R A V B M).symm f) = 0 := by
  let c := (cochainTwoEquiv R A V B M).symm f
  rw [isTwoCocycle_def, isTwoCocycleB_iff_deltaB_eq_zero, isTwoCocycleM_iff_deltaM_eq_zero,
    isTwoCocycleV_iff_partialOp_add_hT_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (d_succ_fst_fst rep 0 c).trans h1
    · exact (d_succ_fst_snd rep 0 c).trans h2
    · exact (d_succ_snd rep 0 c).trans h3
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (d_succ_fst_fst rep 0 c).symm.trans
        (congrArg (fun x : Cochain R A V B M 3 ↦ x.1.1) h)
    · exact (d_succ_fst_snd rep 0 c).symm.trans
        (congrArg (fun x : Cochain R A V B M 3 ↦ x.1.2) h)
    · exact (d_succ_snd rep 0 c).symm.trans
        (congrArg (fun x : Cochain R A V B M 3 ↦ x.2) h)

/-- The `R`-submodule of `2`-cocycles `𝒵²(𝒜, ℬ)` inside `TwoCochain R A V B M`. -/
def twoCocycle [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    Submodule R (TwoCochain R A V B M) where
  carrier := { f | IsTwoCocycle rep f }
  zero_mem' := by simp [isTwoCocycle_iff_d_two_eq_zero]
  add_mem' {a b} ha hb := by
    change IsTwoCocycle rep (a + b)
    change IsTwoCocycle rep a at ha
    change IsTwoCocycle rep b at hb
    rw [isTwoCocycle_iff_d_two_eq_zero] at ha hb ⊢
    rw [map_add, map_add, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change IsTwoCocycle rep (c • a)
    change IsTwoCocycle rep a at ha
    rw [isTwoCocycle_iff_d_two_eq_zero] at ha ⊢
    rw [map_smul, map_smul, ha, smul_zero]

@[simp]
theorem mem_twoCocycle_iff [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {f : TwoCochain R A V B M} : f ∈ twoCocycle rep ↔ IsTwoCocycle rep f := Iff.rfl

/-- Every `1`-cochain maps under `d12` into `twoCocycle rep`. -/
theorem d12_mem_twoCocycle [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (φ : OneCochain R A V B M) : d12 rep φ ∈ twoCocycle rep := by
  rw [mem_twoCocycle_iff, isTwoCocycle_iff_d_two_eq_zero,
    ← cochainOneEquiv (R := R) (A := A) (V := V) (B := B) (M := M) |>.apply_symm_apply φ,
    ← cochainTwoEquiv_d_one, LinearEquiv.symm_apply_apply, d_d]

/-- Restricted differential `d12Cocycle : OneCochain →ₗ[R] twoCocycle rep`. -/
def d12Cocycle [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    OneCochain R A V B M →ₗ[R] twoCocycle rep :=
  (d12 rep).codRestrict (twoCocycle rep) (d12_mem_twoCocycle rep)

/-- Defining `LinearMap.codRestrict` identity for `d12Cocycle`. -/
theorem d12Cocycle_def [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    d12Cocycle rep = (d12 rep).codRestrict (twoCocycle rep) (d12_mem_twoCocycle rep) := by rfl

@[simp]
theorem coe_d12Cocycle [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (φ : OneCochain R A V B M) : (d12Cocycle rep φ : TwoCochain R A V B M) = d12 rep φ := by rfl

/-- The `R`-submodule of `2`-coboundaries `ℬ²(𝒜, ℬ)` inside `twoCocycle rep`. -/
def twoCoboundary [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    Submodule R (twoCocycle rep) :=
  LinearMap.range (d12Cocycle rep)

/-- Defining range identity for `twoCoboundary`. -/
theorem twoCoboundary_def [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    twoCoboundary rep = LinearMap.range (d12Cocycle rep) := by rfl

theorem mem_twoCoboundary_iff [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {c : twoCocycle rep} :
    c ∈ twoCoboundary rep ↔ ∃ φ : OneCochain R A V B M, d12Cocycle rep φ = c :=
  LinearMap.mem_range

/-- The second cohomology `R`-module `ℋ²(𝒜, ℬ) = 𝒵²(𝒜, ℬ) ⧸ ℬ²(𝒜, ℬ)`. -/
abbrev secondCohomology [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :=
  twoCocycle rep ⧸ twoCoboundary rep

/-- Canonical quotient map `twoCocycle rep →ₗ[R] secondCohomology rep`. -/
def secondCohomologyMk [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    twoCocycle rep →ₗ[R] secondCohomology rep :=
  (twoCoboundary rep).mkQ

/-- Defining quotient-map identity for `secondCohomologyMk`. -/
theorem secondCohomologyMk_def [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    secondCohomologyMk rep = (twoCoboundary rep).mkQ := by rfl

/-- The quotient map `secondCohomologyMk rep` is surjective. -/
theorem secondCohomologyMk_surjective [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    Function.Surjective (secondCohomologyMk rep) :=
  (twoCoboundary rep).mkQ_surjective

theorem secondCohomologyMk_eq_zero_iff [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {c : twoCocycle rep} :
    secondCohomologyMk rep c = 0 ↔ ∃ φ : OneCochain R A V B M, d12Cocycle rep φ = c := by
  rw [secondCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_twoCoboundary_iff]

@[simp]
theorem secondCohomologyMk_d12Cocycle [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    (φ : OneCochain R A V B M) : secondCohomologyMk rep (d12Cocycle rep φ) = 0 :=
  (secondCohomologyMk_eq_zero_iff rep).mpr ⟨φ, rfl⟩

/-- Two `2`-cocycles represent the same class in `secondCohomology rep` iff their difference is a
`2`-coboundary `d12Cocycle rep φ`. -/
theorem secondCohomologyMk_eq_iff [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {c c' : twoCocycle rep} :
    secondCohomologyMk rep c = secondCohomologyMk rep c' ↔
      ∃ φ : OneCochain R A V B M, c - c' = d12Cocycle rep φ := by
  rw [← sub_eq_zero, ← map_sub, secondCohomologyMk_eq_zero_iff]
  exact ⟨fun ⟨φ, h⟩ ↦ ⟨φ, h.symm⟩, fun ⟨φ, h⟩ ↦ ⟨φ, h.symm⟩⟩

/-- Extensionality for `R`-linear maps out of `secondCohomology rep`. -/
theorem secondCohomology_hom_ext [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {N : Type*} [AddCommGroup N] [Module R N]
    {g₁ g₂ : secondCohomology rep →ₗ[R] N}
    (h : ∀ c : twoCocycle rep, g₁ (secondCohomologyMk rep c) = g₂ (secondCohomologyMk rep c)) :
    g₁ = g₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective rep q
  exact h c

/-- Universal descent out of `secondCohomology rep`. -/
def secondCohomologyLift [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {N : Type*} [AddCommGroup N] [Module R N] (φ : twoCocycle rep →ₗ[R] N)
    (hφ : ∀ ψ : OneCochain R A V B M, φ (d12Cocycle rep ψ) = 0) :
    secondCohomology rep →ₗ[R] N :=
  (twoCoboundary rep).liftQ φ <| by rintro _ ⟨ψ, rfl⟩; exact LinearMap.mem_ker.mpr (hφ ψ)

@[simp]
theorem secondCohomologyLift_mk [LieModule.IsRelRotaBaxterOp T] (rep : Rep T S)
    {N : Type*} [AddCommGroup N] [Module R N] (φ : twoCocycle rep →ₗ[R] N)
    (hφ : ∀ ψ : OneCochain R A V B M, φ (d12Cocycle rep ψ) = 0) (c : twoCocycle rep) :
    secondCohomologyLift rep φ hφ (secondCohomologyMk rep c) = φ c := by rfl

end LowDegree

section Witness

/-- The `1`-cochain `(id, id)` maps under `d12` for the adjoint representation of
`upperTriangularOp R` to a `2`-cocycle whose `B`-component is non-vanishing when `R` is
nontrivial. -/
theorem upperTriangularCohomWitness_mem_twoCoboundary (R : Type*) [CommRing R] [Nontrivial R] :
    d12Cocycle (Rep.adjoint (upperTriangularOp R)) (LinearMap.id, LinearMap.id) ∈
      twoCoboundary (Rep.adjoint (upperTriangularOp R)) ∧
      (d12 (Rep.adjoint (upperTriangularOp R)) (LinearMap.id, LinearMap.id)).1
        (upperTriangularOp R ![1, 0]) (upperTriangularOp R ![0, 1]) ≠ 0 := by
  refine ⟨⟨(LinearMap.id, LinearMap.id), rfl⟩, fun h ↦ ?_⟩
  simp only [d12_fst_apply, LinearMap.id_coe, id_eq, Rep.adjoint_rhoB, LieAlgebra.ad_apply] at h
  have h' : ⁅upperTriangularOp R ![1, 0], upperTriangularOp R ![0, 1]⁆ = 0 := by
    rw [← lie_skew (upperTriangularOp R ![0, 1])] at h
    calc ⁅upperTriangularOp R ![1, 0], upperTriangularOp R ![0, 1]⁆
        = ⁅upperTriangularOp R ![1, 0], upperTriangularOp R ![0, 1]⁆ -
            -⁅upperTriangularOp R ![1, 0], upperTriangularOp R ![0, 1]⁆ -
            ⁅upperTriangularOp R ![1, 0], upperTriangularOp R ![0, 1]⁆ := by abel
      _ = 0 := h
  exact upperTriangularOp_bracket_ne_zero R h'

end Witness

end LieAlgebra.RelRotaBaxter.Cohomology
