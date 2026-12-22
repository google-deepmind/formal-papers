module

public import PaperLib.Algebra.Multicomplex.Defs
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Multicomplex Conjugations, Composition Group, and Total Conjugation

This module develops the principal multicomplex conjugations `†_k` (`Multicomplex.conj`),
arbitrary compositions indexed by `Fin n → ZMod 2` (`Multicomplex.conjZMod` and
`Multicomplex.conjHom`), the abelian group of all conjugations `(‡, ∘)` isomorphic to
`Multiplicative (Fin n → ZMod 2)` whenever `2 ≠ 0` in the base ring (`Multicomplex.conjGroup` and
`Multicomplex.conjGroupEquiv`), the total conjugation `Λ_n = †_1 ⋯ †_n` (`Multicomplex.totalConj`),
and compatibility with the `ℂ`-algebra structure over `ℝ`.

## Main declarations

- `Multicomplex.algebraMap_injective`: injectivity of `algebraMap R (Multicomplex R n)`.
- `Multicomplex.stepConj`: conjugation negating only the top imaginary unit `ω_{n+1}` in
  `Multicomplex R (n + 1)`.
- `Multicomplex.mapSuccAlgEquiv`: lifting an `R`-algebra automorphism of `Multicomplex R n` to
  `Multicomplex R (n + 1)`.
- `Multicomplex.conj`: the `k`-th principal conjugation `†_{k+1}` as an `R`-algebra automorphism of
  `Multicomplex R n`.
- `Multicomplex.conjZMod`, `Multicomplex.conjWord`: arbitrary compositions of principal
  conjugations indexed by `Fin n → ZMod 2` or `Finset (Fin n)`.
- `Multicomplex.conjHom`, `Multicomplex.conjGroup`, `Multicomplex.conjGroupEquiv`: homomorphism
  from `Multiplicative (Fin n → ZMod 2)` onto the group of all conjugations, with exact
  injectivity criterion `n = 0 ∨ (2 : R) ≠ 0` and cardinality `2 ^ n` under `[NeZero (2 : R)]`.
- `Multicomplex.totalConj`: total conjugation `Λ_n = †_1 ⋯ †_n`.
- `Multicomplex.tricomplex_conj_witness`, `Multicomplex.conjGroup_zmod_two_witness`: concrete
  tricomplex computation and characteristic-`2` sharpness witness.

## References

* Derek Courchesne, Sébastien Tremblay, *Multicomplex Ideals, Modules and Hilbert Spaces*,
  arXiv:2405.04683 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Multicomplex

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod_two_neg_eq (x : ZMod 2) : -x = x := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

section Injectivity

variable {R : Type u} [CommRing R]

/-- The canonical scalar map `algebraMap R (Multicomplex R n)` is injective for every `n`. -/
theorem algebraMap_injective (n : ℕ) :
    Function.Injective (algebraMap R (Multicomplex R n)) := by
  induction n with
  | zero =>
    intro r₁ r₂ h
    simpa using congrArg (equivZero R) h
  | succ n ih =>
    intro r₁ r₂ h
    exact ih (by simpa using congrArg reSucc h)

end Injectivity

section StepAndLift

variable (R : Type u) [CommRing R]

/-- Conjugation negating only the newly adjoined imaginary unit `ω_{n+1}` in
`Multicomplex R (n + 1)`, induced by `QuadraticAlgebra.starAlgEquiv`. -/
def stepConj (n : ℕ) : Multicomplex R (n + 1) ≃ₐ[R] Multicomplex R (n + 1) where
  toFun x := (equivSucc R n).symm (QuadraticAlgebra.starAlgEquiv (equivSucc R n x))
  invFun x := (equivSucc R n).symm (QuadraticAlgebra.starAlgEquiv (equivSucc R n x))
  left_inv x := by
    apply (equivSucc R n).injective
    simp
  right_inv x := by
    apply (equivSucc R n).injective
    simp
  map_mul' x y := by
    apply (equivSucc R n).injective
    simp [map_mul]
  map_add' x y := by
    apply (equivSucc R n).injective
    simp [map_add]
  map_smul' r x := by
    apply (equivSucc R n).injective
    simp only [AlgEquiv.apply_symm_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply R (Multicomplex R n), AlgEquiv.commutes]

/-- Lifting an `R`-algebra automorphism of `Multicomplex R n` to `Multicomplex R (n + 1)`
componentwise on `reSucc` and `imSucc`. -/
def mapSuccAlgEquiv {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n) :
    Multicomplex R (n + 1) ≃ₐ[R] Multicomplex R (n + 1) where
  toFun x := mkSucc (φ x.reSucc) (φ x.imSucc)
  invFun x := mkSucc (φ.symm x.reSucc) (φ.symm x.imSucc)
  left_inv x := by
    ext <;> simp
  right_inv x := by
    ext <;> simp
  map_mul' x y := by
    ext <;> simp [sub_eq_add_neg]
  map_add' x y := by
    ext <;> simp [reSucc_add, imSucc_add]
  map_smul' r x := by
    ext <;> simp

end StepAndLift

section StepAndLiftSimp

variable {R : Type u} [CommRing R]

/-- Explicit coordinate formula for `stepConj R n x`. -/
theorem stepConj_apply (n : ℕ) (x : Multicomplex R (n + 1)) :
    stepConj R n x = mkSucc x.reSucc (-x.imSucc) := by
  apply (equivSucc R n).injective
  ext <;> simp [stepConj]

/-- `stepConj R n` acts on `mkSucc η₁ η₂` by negating `η₂`. -/
@[simp]
theorem stepConj_mkSucc (n : ℕ) (η₁ η₂ : Multicomplex R n) :
    stepConj R n (mkSucc η₁ η₂) = mkSucc η₁ (-η₂) := by
  rw [stepConj_apply, reSucc_mkSucc, imSucc_mkSucc]

/-- Real part under `stepConj R n`. -/
@[simp]
theorem reSucc_stepConj (n : ℕ) (x : Multicomplex R (n + 1)) :
    (stepConj R n x).reSucc = x.reSucc := by
  rw [stepConj_apply, reSucc_mkSucc]

/-- Imaginary part under `stepConj R n`. -/
@[simp]
theorem imSucc_stepConj (n : ℕ) (x : Multicomplex R (n + 1)) :
    (stepConj R n x).imSucc = -x.imSucc := by
  rw [stepConj_apply, imSucc_mkSucc]

/-- `stepConj R n` fixes elements embedded from `Multicomplex R n`. -/
@[simp]
theorem stepConj_stepHom (n : ℕ) (η : Multicomplex R n) :
    stepConj R n (stepHom R n η) = stepHom R n η := by
  ext <;> simp

/-- `stepConj R n` negates `omegaSucc R n`. -/
@[simp]
theorem stepConj_omegaSucc (n : ℕ) :
    stepConj R n (omegaSucc R n) = -omegaSucc R n := by
  ext <;> simp [reSucc_neg, imSucc_neg]

/-- `stepConj R n` is involutive. -/
@[simp]
theorem stepConj_involutive (n : ℕ) (x : Multicomplex R (n + 1)) :
    stepConj R n (stepConj R n x) = x := by
  ext <;> simp

/-- In the automorphism group, `stepConj R n * stepConj R n = 1`. -/
@[simp]
theorem stepConj_mul_self (n : ℕ) : stepConj R n * stepConj R n = 1 := by
  ext x <;> simp

/-- `stepConj R n` is its own inverse equivalence. -/
@[simp]
theorem stepConj_symm (n : ℕ) : (stepConj R n).symm = stepConj R n := by
  apply AlgEquiv.ext
  intro x
  rw [AlgEquiv.symm_apply_eq]
  exact (stepConj_involutive n x).symm

/-- Explicit action of `mapSuccAlgEquiv R φ` on `mkSucc η₁ η₂`. -/
@[simp]
theorem mapSuccAlgEquiv_mkSucc {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)
    (η₁ η₂ : Multicomplex R n) :
    mapSuccAlgEquiv R φ (mkSucc η₁ η₂) = mkSucc (φ η₁) (φ η₂) := by
  change mkSucc (φ (mkSucc η₁ η₂).reSucc) (φ (mkSucc η₁ η₂).imSucc) = _
  simp

/-- Real part under `mapSuccAlgEquiv R φ`. -/
@[simp]
theorem reSucc_mapSuccAlgEquiv {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)
    (x : Multicomplex R (n + 1)) :
    (mapSuccAlgEquiv R φ x).reSucc = φ x.reSucc :=
  rfl

/-- Imaginary part under `mapSuccAlgEquiv R φ`. -/
@[simp]
theorem imSucc_mapSuccAlgEquiv {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)
    (x : Multicomplex R (n + 1)) :
    (mapSuccAlgEquiv R φ x).imSucc = φ x.imSucc :=
  rfl

/-- `mapSuccAlgEquiv R` preserves `stepHom`. -/
@[simp]
theorem mapSuccAlgEquiv_stepHom {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)
    (η : Multicomplex R n) :
    mapSuccAlgEquiv R φ (stepHom R n η) = stepHom R n (φ η) := by
  ext <;> simp

/-- `mapSuccAlgEquiv R` fixes `omegaSucc R n`. -/
@[simp]
theorem mapSuccAlgEquiv_omegaSucc {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n) :
    mapSuccAlgEquiv R φ (omegaSucc R n) = omegaSucc R n := by
  ext <;> simp

/-- `mapSuccAlgEquiv R` preserves the identity automorphism. -/
@[simp]
theorem mapSuccAlgEquiv_one (n : ℕ) :
    mapSuccAlgEquiv R (1 : Multicomplex R n ≃ₐ[R] Multicomplex R n) = 1 := by
  ext x <;> simp

/-- `mapSuccAlgEquiv R` respects automorphism multiplication. -/
@[simp]
theorem mapSuccAlgEquiv_mul {n : ℕ} (φ ψ : Multicomplex R n ≃ₐ[R] Multicomplex R n) :
    mapSuccAlgEquiv R (φ * ψ) = mapSuccAlgEquiv R φ * mapSuccAlgEquiv R ψ := by
  ext x <;> simp

/-- `mapSuccAlgEquiv R` commutes with `stepConj R n`. -/
theorem stepConj_comm_mapSuccAlgEquiv {n : ℕ} (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n) :
    stepConj R n * mapSuccAlgEquiv R φ = mapSuccAlgEquiv R φ * stepConj R n := by
  ext x <;> simp

end StepAndLiftSimp

section ConjDefs

variable (R : Type u) [CommRing R]

/-- The `k`-th principal multicomplex conjugation `†_{k+1}` on `Multicomplex R n`, negating
`unit R n k` and fixing all other principal imaginary units. -/
def conj : (n : ℕ) → Fin n → (Multicomplex R n ≃ₐ[R] Multicomplex R n)
  | 0, k => Fin.elim0 k
  | n + 1, k => Fin.lastCases (stepConj R n) (fun j ↦ mapSuccAlgEquiv R (conj n j)) k

/-- Composition of principal conjugations indexed by a binary vector `v : Fin n → ZMod 2`,
applying `conj R n k` on precisely the coordinates with `v k ≠ 0`. -/
def conjZMod : (n : ℕ) → (Fin n → ZMod 2) → (Multicomplex R n ≃ₐ[R] Multicomplex R n)
  | 0, _ => 1
  | n + 1, v =>
    let φ := mapSuccAlgEquiv R (conjZMod n fun j ↦ v j.castSucc)
    if v (Fin.last n) = 0 then φ else stepConj R n * φ

/-- Composition of principal conjugations indexed by a subset `s : Finset (Fin n)` of principal
unit indices. -/
def conjWord (n : ℕ) (s : Finset (Fin n)) : Multicomplex R n ≃ₐ[R] Multicomplex R n :=
  conjZMod R n fun k ↦ by
    classical
    exact if k ∈ s then 1 else 0

/-- Group homomorphism from `Multiplicative (Fin n → ZMod 2)` to `Multicomplex R n ≃ₐ[R] _`. -/
def conjHom (n : ℕ) :
    Multiplicative (Fin n → ZMod 2) →* (Multicomplex R n ≃ₐ[R] Multicomplex R n) where
  toFun v := conjZMod R n v.toAdd
  map_one' := by
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [conjZMod]
      change mapSuccAlgEquiv R (conjZMod R n 0) = 1
      change conjZMod R n 0 = 1 at ih
      rw [ih, mapSuccAlgEquiv_one]
  map_mul' u v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ih' := ih (Multiplicative.ofAdd fun j ↦ u.toAdd j.castSucc)
        (Multiplicative.ofAdd fun j ↦ v.toAdd j.castSucc)
      change conjZMod R (n + 1) (u.toAdd + v.toAdd) =
        conjZMod R (n + 1) u.toAdd * conjZMod R (n + 1) v.toAdd
      simp only [conjZMod, Pi.add_apply]
      have hsub :
          mapSuccAlgEquiv R (conjZMod R n fun j ↦ u.toAdd j.castSucc + v.toAdd j.castSucc) =
            mapSuccAlgEquiv R (conjZMod R n fun j ↦ u.toAdd j.castSucc) *
              mapSuccAlgEquiv R (conjZMod R n fun j ↦ v.toAdd j.castSucc) := by
        change mapSuccAlgEquiv R
            (conjZMod R n ((fun j ↦ u.toAdd j.castSucc) + fun j ↦ v.toAdd j.castSucc)) = _
        rw [← mapSuccAlgEquiv_mul]
        exact congrArg (mapSuccAlgEquiv R) ih'
      have h01 : (1 : ZMod 2) ≠ 0 := by decide
      rcases zmod_two_eq_zero_or_one (u.toAdd (Fin.last n)) with hu | hu <;>
        rcases zmod_two_eq_zero_or_one (v.toAdd (Fin.last n)) with hv | hv
      · simp [hu, hv, hsub]
      · simp only [hu, hv, zero_add, h01, ↓reduceIte, hsub]
        rw [← mul_assoc, stepConj_comm_mapSuccAlgEquiv, mul_assoc]
      · simp [hu, hv, hsub, ← mul_assoc, stepConj_comm_mapSuccAlgEquiv]
      · have hab : (1 + 1 : ZMod 2) = 0 := by decide
        simp only [hu, hv, hab, h01, ↓reduceIte, hsub]
        rw [← mul_assoc _ (stepConj R n), mul_assoc (stepConj R n) _,
          ← stepConj_comm_mapSuccAlgEquiv, ← mul_assoc (stepConj R n) (stepConj R n),
          stepConj_mul_self, one_mul]

/-- The subgroup `(‡, ∘)` of all multicomplex conjugations of `Multicomplex R n`. -/
def conjGroup (n : ℕ) : Subgroup (Multicomplex R n ≃ₐ[R] Multicomplex R n) :=
  (conjHom R n).range

/-- Total conjugation `Λ_n = †_1 ⋯ †_n` negating all principal imaginary units of
`Multicomplex R n`. -/
def totalConj (n : ℕ) : Multicomplex R n ≃ₐ[R] Multicomplex R n :=
  conjWord R n Finset.univ

end ConjDefs

section ConjugationAPI

variable {R : Type u} [CommRing R]

/-- Evaluation of `conjHom R n` on `v : Multiplicative (Fin n → ZMod 2)`. -/
theorem conjHom_apply (n : ℕ) (v : Multiplicative (Fin n → ZMod 2)) :
    conjHom R n v = conjZMod R n v.toAdd :=
  rfl

/-- Evaluation of `conjWord R n s`. -/
theorem conjWord_def (n : ℕ) (s : Finset (Fin n)) :
    conjWord R n s = conjZMod R n (fun k ↦ by classical exact if k ∈ s then 1 else 0) :=
  rfl

/-- `conjWord R n` agrees with `conjHom R n` on indicator vectors in `Fin n → ZMod 2`. -/
theorem conjWord_eq_conjHom (n : ℕ) (s : Finset (Fin n)) :
    conjWord R n s =
      conjHom R n (Multiplicative.ofAdd fun k ↦ by classical exact if k ∈ s then 1 else 0) :=
  rfl

/-- Top principal conjugation equals `stepConj R n`. -/
@[simp]
theorem conj_last (n : ℕ) : conj R (n + 1) (Fin.last n) = stepConj R n :=
  Fin.lastCases_last

/-- Lower principal conjugations lift from `Multicomplex R n` via `mapSuccAlgEquiv`. -/
@[simp]
theorem conj_castSucc (n : ℕ) (k : Fin n) :
    conj R (n + 1) k.castSucc = mapSuccAlgEquiv R (conj R n k) :=
  Fin.lastCases_castSucc k

/-- `conj R 0` is vacuous on `Fin 0`. -/
@[simp]
theorem conj_zero (k : Fin 0) : conj R 0 k = 1 :=
  Fin.elim0 k

/-- `conjZMod` of `0` is the identity automorphism. -/
@[simp]
theorem conjZMod_zero (n : ℕ) : conjZMod R n 0 = 1 :=
  (conjHom R n).map_one

/-- Pointwise addition in `Fin n → ZMod 2` corresponds to composition in `conjZMod`. -/
theorem conjZMod_add (n : ℕ) (u v : Fin n → ZMod 2) :
    conjZMod R n (u + v) = conjZMod R n u * conjZMod R n v :=
  (conjHom R n).map_mul (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

/-- Negation in `Fin n → ZMod 2` equals itself, and `conjZMod R n (-v) = conjZMod R n v`. -/
@[simp]
theorem conjZMod_neg (n : ℕ) (v : Fin n → ZMod 2) :
    conjZMod R n (-v) = conjZMod R n v := by
  have hv : -v = v := funext fun k ↦ zmod_two_neg_eq (v k)
  rw [hv]

/-- Every `conjZMod R n v` is self-inverse in the automorphism group. -/
@[simp]
theorem conjZMod_mul_self (n : ℕ) (v : Fin n → ZMod 2) :
    conjZMod R n v * conjZMod R n v = 1 := by
  rw [← conjZMod_add]
  have hv : v + v = 0 := funext fun k ↦ zmod_two_add_self (v k)
  rw [hv, conjZMod_zero]

/-- Applying `conjZMod R n v` twice yields the identity. -/
@[simp]
theorem conjZMod_involutive (n : ℕ) (v : Fin n → ZMod 2) (x : Multicomplex R n) :
    conjZMod R n v (conjZMod R n v x) = x := by
  change (conjZMod R n v * conjZMod R n v) x = x
  rw [conjZMod_mul_self, AlgEquiv.one_apply]

/-- The inverse equivalence of `conjZMod R n v` is itself. -/
@[simp]
theorem conjZMod_symm (n : ℕ) (v : Fin n → ZMod 2) :
    (conjZMod R n v).symm = conjZMod R n v := by
  ext x
  rw [AlgEquiv.symm_apply_eq, conjZMod_involutive]

/-- `conjZMod` automorphisms commute pairwise. -/
theorem conjZMod_comm (n : ℕ) (u v : Fin n → ZMod 2) :
    conjZMod R n u * conjZMod R n v = conjZMod R n v * conjZMod R n u := by
  rw [← conjZMod_add, add_comm, conjZMod_add]

/-- On indicator vectors `Pi.single k 1`, `conjZMod R n` agrees with `conj R n k`. -/
@[simp]
theorem conjZMod_single (n : ℕ) (k : Fin n) :
    conjZMod R n (by classical exact Pi.single k (1 : ZMod 2)) = conj R n k := by
  classical
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [conjZMod, Pi.single_eq_same]
      have hzero : (fun j : Fin n ↦
          (Pi.single (Fin.last n) (1 : ZMod 2) : Fin (n + 1) → ZMod 2) j.castSucc) = 0 := by
        ext j
        rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last j))]
        rfl
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hzero, conjZMod_zero,
        mapSuccAlgEquiv_one, mul_one, conj_last]
    · simp only [conjZMod, conj_castSucc]
      have hne : (Pi.single j.castSucc (1 : ZMod 2) : Fin (n + 1) → ZMod 2) (Fin.last n) = 0 := by
        simp [(Fin.castSucc_ne_last j).symm]
      simp only [hne, ↓reduceIte]
      congr 1
      convert ih j using 2
      ext i
      simp [Pi.single_apply, Fin.castSucc_inj]

/-- `conjHom R n` maps `Multiplicative.ofAdd (Pi.single k 1)` to `conj R n k`. -/
@[simp]
theorem conjHom_single (n : ℕ) (k : Fin n) :
    conjHom R n (Multiplicative.ofAdd (by classical exact Pi.single k (1 : ZMod 2))) =
      conj R n k :=
  conjZMod_single n k

/-- Action of `conj R n j` on principal imaginary units `unit R n k`. -/
@[simp]
theorem conj_unit (n : ℕ) (j k : Fin n) :
    conj R n j (unit R n k) = by classical exact if j = k then -unit R n k else unit R n k := by
  classical
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp
    · simp [(Fin.castSucc_ne_last k').symm]
    · simp [Fin.castSucc_ne_last j']
    · simp only [conj_castSucc, unit_castSucc, mapSuccAlgEquiv_stepHom, ih j' k',
        Fin.castSucc_inj]
      split_ifs <;> simp

/-- Action of `conj R n j` on composite imaginary units `prodUnit R n s`. -/
theorem conj_prodUnit (n : ℕ) (j : Fin n) (s : Finset (Fin n)) :
    conj R n j (prodUnit R n s) =
      by classical exact if j ∈ s then -prodUnit R n s else prodUnit R n s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prodUnit_def, Finset.prod_insert hk, map_mul, ← prodUnit_def, conj_unit, ih]
    by_cases hjk : j = k
    · subst hjk
      simp [hk]
    · simp [hjk]

/-- Each principal conjugation is involutive. -/
@[simp]
theorem conj_involutive (n : ℕ) (k : Fin n) (x : Multicomplex R n) :
    conj R n k (conj R n k x) = x := by
  classical
  rw [← conjZMod_single]
  exact conjZMod_involutive n _ x

/-- In the automorphism group, `conj R n k * conj R n k = 1`. -/
@[simp]
theorem conj_mul_self (n : ℕ) (k : Fin n) : conj R n k * conj R n k = 1 := by
  ext x
  simp

/-- Each principal conjugation is its own inverse equivalence. -/
@[simp]
theorem conj_symm (n : ℕ) (k : Fin n) : (conj R n k).symm = conj R n k := by
  ext x
  rw [AlgEquiv.symm_apply_eq, conj_involutive]

/-- Principal conjugations commute pairwise. -/
theorem conj_comm (n : ℕ) (j k : Fin n) : conj R n j * conj R n k = conj R n k * conj R n j := by
  classical
  rw [← conjZMod_single n j, ← conjZMod_single n k, conjZMod_comm]

/-- Pointwise evaluation of commuting conjugations. -/
theorem conj_conj_apply (n : ℕ) (j k : Fin n) (x : Multicomplex R n) :
    conj R n j (conj R n k x) = conj R n k (conj R n j x) :=
  AlgEquiv.ext_iff.mp (conj_comm n j k) x

/-- Action of `conjZMod R n v` on principal imaginary units `unit R n k`. -/
theorem conjZMod_unit (n : ℕ) (v : Fin n → ZMod 2) (k : Fin n) :
    conjZMod R n v (unit R n k) = if v k = 0 then unit R n k else -unit R n k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · dsimp [conjZMod]
      split_ifs <;> simp
    · dsimp [conjZMod]
      by_cases hlast : v (Fin.last n) = 0
      · simp only [hlast, ↓reduceIte, unit_castSucc, mapSuccAlgEquiv_stepHom, ih _ j]
        split_ifs <;> simp
      · simp only [hlast, ↓reduceIte, unit_castSucc, AlgEquiv.mul_apply,
          mapSuccAlgEquiv_stepHom, ih _ j]
        split_ifs <;> simp

/-- Action of `conjZMod R n v` on composite imaginary units `prodUnit R n s`. -/
theorem conjZMod_prodUnit (n : ℕ) (v : Fin n → ZMod 2) (s : Finset (Fin n)) :
    conjZMod R n v (prodUnit R n s) =
      (-1 : R) ^ (s.filter fun k ↦ v k ≠ 0).card • prodUnit R n s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prodUnit_def, Finset.prod_insert hk, map_mul, ← prodUnit_def, conjZMod_unit, ih]
    by_cases hvk : v k = 0
    · simp [hvk, Finset.filter_insert]
    · have hkmem : k ∉ s.filter fun i ↦ v i ≠ 0 := by
        simp [hk]
      simp [hvk, Finset.filter_insert, Finset.card_insert_of_notMem hkmem, pow_succ]

/-- `conjWord R n ∅` is the identity automorphism. -/
@[simp]
theorem conjWord_empty (n : ℕ) : conjWord R n ∅ = 1 := by
  rw [conjWord_def]
  have hzero : (fun k : Fin n ↦ by classical exact if k ∈ (∅ : Finset (Fin n)) then (1 : ZMod 2)
      else 0) = 0 := funext fun _ ↦ rfl
  rw [hzero, conjZMod_zero]

/-- `conjWord R n {k}` is `conj R n k`. -/
@[simp]
theorem conjWord_singleton (n : ℕ) (k : Fin n) : conjWord R n {k} = conj R n k := by
  classical
  rw [conjWord_def, ← conjZMod_single n k]
  congr 1
  ext j
  simp [Pi.single_apply, eq_comm]

/-- Multiplying two `conjWord` automorphisms corresponds to symmetric difference of index sets. -/
theorem conjWord_mul (n : ℕ) (s t : Finset (Fin n)) :
    conjWord R n s * conjWord R n t = conjWord R n (symmDiff s t) := by
  classical
  rw [conjWord_def, conjWord_def, conjWord_def, ← conjZMod_add]
  congr 1
  ext k
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t
  · simp [hs, ht, symmDiff, zmod_two_add_self]
  · simp [hs, ht, symmDiff]
  · simp [hs, ht, symmDiff]
  · simp [hs, ht, symmDiff]

/-- Inserting a fresh index multiplies `conjWord` by `conj`. -/
theorem conjWord_insert (n : ℕ) {k : Fin n} {s : Finset (Fin n)} (hk : k ∉ s) :
    conjWord R n (insert k s) = conj R n k * conjWord R n s := by
  classical
  rw [← conjWord_singleton, conjWord_mul]
  congr 1
  ext i
  by_cases hik : i = k
  · subst hik
    simp [hk, symmDiff]
  · simp [hik, symmDiff]

/-- Every `conjWord R n s` is self-inverse. -/
@[simp]
theorem conjWord_mul_self (n : ℕ) (s : Finset (Fin n)) :
    conjWord R n s * conjWord R n s = 1 :=
  conjZMod_mul_self n _

/-- The inverse of `conjWord R n s` is itself. -/
@[simp]
theorem conjWord_symm (n : ℕ) (s : Finset (Fin n)) :
    (conjWord R n s).symm = conjWord R n s :=
  conjZMod_symm n _

/-- Action of `conjWord R n s` on principal units. -/
theorem conjWord_unit (n : ℕ) (s : Finset (Fin n)) (k : Fin n) :
    conjWord R n s (unit R n k) =
      by classical exact if k ∈ s then -unit R n k else unit R n k := by
  classical
  rw [conjWord_def, conjZMod_unit]
  split_ifs <;> simp_all

/-- Action of `conjWord R n s` on composite units. -/
theorem conjWord_prodUnit (n : ℕ) (s t : Finset (Fin n)) :
    conjWord R n s (prodUnit R n t) = (-1 : R) ^ (t ∩ s).card • prodUnit R n t := by
  classical
  rw [conjWord_def, conjZMod_prodUnit]
  have hset : (t.filter fun k ↦ (if k ∈ s then (1 : ZMod 2) else 0) ≠ 0) = t ∩ s := by
    ext k
    simp [Finset.mem_inter]
  rw [hset]

/-- Exact injectivity criterion for `conjHom R n`: injective iff `n = 0 ∨ (2 : R) ≠ 0`. -/
theorem conjHom_injective_iff (n : ℕ) :
    Function.Injective (conjHom R n) ↔ n = 0 ∨ (2 : R) ≠ 0 := by
  constructor
  · intro hinj
    by_cases hn : n = 0
    · exact Or.inl hn
    · refine Or.inr fun h2 ↦ ?_
      let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let v : Multiplicative (Fin n → ZMod 2) :=
        Multiplicative.ofAdd (by classical exact Pi.single k0 1)
      have hv_ne : v ≠ 1 := by
        intro hv1
        have := congrArg (fun x : Multiplicative (Fin n → ZMod 2) ↦ x.toAdd k0) hv1
        simp [v] at this
      have hconj1 : conjHom R n v = 1 := by
        have hneg : (-1 : Multicomplex R n) = 1 := by
          rw [eq_comm, ← sub_eq_zero]
          have htwo : (1 : Multicomplex R n) - (-1) = algebraMap R (Multicomplex R n) 2 := by
            rw [sub_neg_eq_add, ← one_add_one_eq_two, map_add, map_one]
          rw [htwo, h2, map_zero]
        have hunit : conj R n k0 (unit R n k0) = unit R n k0 := by
          rw [conj_unit]
          simp only [↓reduceIte]
          calc
            -unit R n k0 = (-1 : Multicomplex R n) * unit R n k0 := by ring
            _ = 1 * unit R n k0 := by rw [hneg]
            _ = unit R n k0 := one_mul _
        have h_all : ∀ k : Fin n, conj R n k0 (unit R n k) = unit R n k := by
          intro k
          by_cases hkk : k0 = k
          · subst hkk
            exact hunit
          · rw [conj_unit]
            simp [hkk]
        have h_basis : ∀ s : Finset (Fin n),
            conj R n k0 (standardBasis R n s) = standardBasis R n s := by
          intro s
          rw [standardBasis_apply, prodUnit_def, map_prod]
          exact Finset.prod_congr rfl fun k _ ↦ h_all k
        have h_lin : (conj R n k0).toLinearMap = LinearMap.id :=
          (standardBasis R n).ext fun s ↦ by simpa using h_basis s
        ext x
        rw [conjHom_single]
        exact DFunLike.congr_fun h_lin x
      exact hv_ne (hinj (hconj1.trans (conjHom R n).map_one.symm))
  · rintro (rfl | h2)
    · intro u v _
      exact Subsingleton.elim u v
    · rw [injective_iff_map_eq_one]
      intro v hv
      apply Multiplicative.toAdd.injective
      ext k
      have hunit := congrArg (fun f : Multicomplex R n ≃ₐ[R] Multicomplex R n ↦ f (unit R n k)) hv
      rw [conjHom_apply, conjZMod_unit, AlgEquiv.one_apply] at hunit
      split_ifs at hunit with hvk
      · exact hvk
      · have htwo_u : (2 : Multicomplex R n) * unit R n k = 0 := by
          calc
            (2 : Multicomplex R n) * unit R n k = unit R n k + unit R n k := two_mul _
            _ = -unit R n k + unit R n k := by rw [hunit]
            _ = 0 := neg_add_cancel _
        obtain ⟨uinv, huinv⟩ := isUnit_unit (R := R) n k
        have htwo : (2 : Multicomplex R n) = 0 := by
          calc
            (2 : Multicomplex R n) = (2 : Multicomplex R n) * (↑uinv * ↑uinv⁻¹) := by
              rw [Units.mul_inv, mul_one]
            _ = (2 * unit R n k) * ↑uinv⁻¹ := by rw [huinv, mul_assoc]
            _ = 0 := by rw [htwo_u, zero_mul]
        have hmap : algebraMap R (Multicomplex R n) 2 = algebraMap R (Multicomplex R n) 0 := by
          rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two, map_zero, htwo]
        exact (h2 (algebraMap_injective n hmap)).elim

/-- When `(2 : R) ≠ 0`, `conjHom R n` is injective. -/
theorem conjHom_injective [NeZero (2 : R)] (n : ℕ) :
    Function.Injective (conjHom R n) :=
  (conjHom_injective_iff n).mpr (Or.inr (NeZero.ne (2 : R)))

/-- When `(2 : R) ≠ 0`, `conjHom R n v = 1` iff `v = 1`. -/
@[simp]
theorem conjHom_eq_one_iff [NeZero (2 : R)] (n : ℕ) (v : Multiplicative (Fin n → ZMod 2)) :
    conjHom R n v = 1 ↔ v = 1 :=
  (conjHom_injective n).eq_iff' (conjHom R n).map_one

/-- Membership characterization for `conjGroup R n`. -/
theorem mem_conjGroup_iff (n : ℕ) (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n) :
    φ ∈ conjGroup R n ↔ ∃ v : Fin n → ZMod 2, conjZMod R n v = φ :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v.toAdd, hv⟩, fun ⟨v, hv⟩ ↦ ⟨Multiplicative.ofAdd v, hv⟩⟩

/-- Every principal conjugation lies in `conjGroup R n`. -/
@[simp]
theorem conj_mem_conjGroup (n : ℕ) (k : Fin n) : conj R n k ∈ conjGroup R n := by
  classical
  exact ⟨Multiplicative.ofAdd (Pi.single k 1), conjHom_single n k⟩

/-- Every `conjWord R n s` lies in `conjGroup R n`. -/
@[simp]
theorem conjWord_mem_conjGroup (n : ℕ) (s : Finset (Fin n)) :
    conjWord R n s ∈ conjGroup R n :=
  ⟨_, (conjWord_eq_conjHom n s).symm⟩

/-- `conjGroup R n` is equal to the range of `conjWord R n`. -/
theorem range_conjWord_eq_conjGroup (n : ℕ) :
    Set.range (conjWord R n) = (conjGroup R n : Set (Multicomplex R n ≃ₐ[R] Multicomplex R n)) := by
  classical
  ext φ
  simp only [Set.mem_range, SetLike.mem_coe, mem_conjGroup_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨Finset.univ.filter fun k ↦ v k ≠ 0, ?_⟩
    rw [conjWord_def]
    congr 1
    ext k
    rcases zmod_two_eq_zero_or_one (v k) with hk | hk <;> simp [hk]

/-- Elements of `conjGroup R n` commute pairwise. -/
theorem conjGroup_mul_comm (n : ℕ) (φ ψ : conjGroup R n) : φ * ψ = ψ * φ := by
  obtain ⟨u, hu⟩ := φ.property
  obtain ⟨v, hv⟩ := ψ.property
  apply Subtype.ext
  change (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n) *
    (ψ : Multicomplex R n ≃ₐ[R] Multicomplex R n) =
    (ψ : Multicomplex R n ≃ₐ[R] Multicomplex R n) *
    (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)
  rw [← hu, ← hv, ← map_mul, mul_comm u v, map_mul]

/-- Commutative group instance on `conjGroup R n`. -/
instance instCommGroupConjGroup (n : ℕ) : CommGroup (conjGroup R n) where
  mul_comm := conjGroup_mul_comm n

/-- `conjGroup R n` is finite for every `n`. -/
instance instFiniteConjGroup (n : ℕ) : Finite (conjGroup R n) := by
  change Finite (conjHom R n).range
  exact (Set.finite_range (conjHom R n)).to_subtype

/-- Every element of `conjGroup R n` is self-inverse. -/
@[simp]
theorem conjGroup_inv_eq_self (n : ℕ) (φ : conjGroup R n) : φ⁻¹ = φ := by
  obtain ⟨u, hu⟩ := φ.property
  apply Subtype.ext
  change ((φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)⁻¹) =
    (φ : Multicomplex R n ≃ₐ[R] Multicomplex R n)
  rw [← hu]
  exact conjZMod_symm n u.toAdd

end ConjugationAPI

/-- Group isomorphism between `Multiplicative (Fin n → ZMod 2)` and `conjGroup R n` whenever
`2 ≠ 0` in `R`. -/
noncomputable def conjGroupEquiv (R : Type u) [CommRing R] [NeZero (2 : R)] (n : ℕ) :
    Multiplicative (Fin n → ZMod 2) ≃* conjGroup R n :=
  MulEquiv.ofBijective (conjHom R n).rangeRestrict
    ⟨fun _ _ huv ↦ conjHom_injective n (congrArg Subtype.val huv),
      (conjHom R n).rangeRestrict_surjective⟩

section ConjugationGroupAndTotal

variable {R : Type u} [CommRing R]

/-- Evaluation of `conjGroupEquiv R n`. -/
@[simp]
theorem coe_conjGroupEquiv_apply [NeZero (2 : R)] (n : ℕ)
    (v : Multiplicative (Fin n → ZMod 2)) :
    ((conjGroupEquiv R n v : conjGroup R n) : Multicomplex R n ≃ₐ[R] Multicomplex R n) =
      conjZMod R n v.toAdd :=
  rfl

/-- Cardinality of `conjGroup R n` equals `2 ^ n` whenever `2 ≠ 0` in `R`. -/
theorem conjGroup_card [NeZero (2 : R)] (n : ℕ) : Nat.card (conjGroup R n) = 2 ^ n := by
  rw [Nat.card_congr (conjGroupEquiv R n).symm.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Explicit definition of `totalConj`. -/
theorem totalConj_def (n : ℕ) : totalConj R n = conjWord R n Finset.univ :=
  rfl

/-- `totalConj R 0` is the identity on `Multicomplex R 0`. -/
@[simp]
theorem totalConj_zero : totalConj R 0 = 1 := by
  simp [totalConj_def]

/-- Recursive formula for `totalConj` on `Multicomplex R (n + 1)`. -/
theorem totalConj_succ (n : ℕ) (x : Multicomplex R (n + 1)) :
    totalConj R (n + 1) x = mkSucc (totalConj R n x.reSucc) (-totalConj R n x.imSucc) := by
  have hfn :
      (fun k : Fin (n + 1) ↦ if k ∈ (Finset.univ : Finset (Fin (n + 1))) then (1 : ZMod 2)
        else 0) = fun _ ↦ 1 :=
    funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h
  have hfn' :
      (fun j : Fin n ↦ if j ∈ (Finset.univ : Finset (Fin n)) then (1 : ZMod 2)
        else 0) = fun _ ↦ 1 :=
    funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h
  change conjWord R (n + 1) Finset.univ x = _
  rw [conjWord_def, hfn]
  dsimp [conjZMod]
  rw [stepConj_apply]
  have hsub : totalConj R n = conjZMod R n fun _ ↦ 1 := by
    rw [totalConj_def, conjWord_def, hfn']
  simp only [reSucc_mapSuccAlgEquiv, imSucc_mapSuccAlgEquiv, ← hsub]

/-- Action of `totalConj R (n + 1)` on `mkSucc η₁ η₂`. -/
@[simp]
theorem totalConj_mkSucc (n : ℕ) (η₁ η₂ : Multicomplex R n) :
    totalConj R (n + 1) (mkSucc η₁ η₂) = mkSucc (totalConj R n η₁) (-totalConj R n η₂) := by
  rw [totalConj_succ, reSucc_mkSucc, imSucc_mkSucc]

/-- Real part under `totalConj R (n + 1)`. -/
@[simp]
theorem reSucc_totalConj (n : ℕ) (x : Multicomplex R (n + 1)) :
    (totalConj R (n + 1) x).reSucc = totalConj R n x.reSucc := by
  rw [totalConj_succ, reSucc_mkSucc]

/-- Imaginary part under `totalConj R (n + 1)`. -/
@[simp]
theorem imSucc_totalConj (n : ℕ) (x : Multicomplex R (n + 1)) :
    (totalConj R (n + 1) x).imSucc = -totalConj R n x.imSucc := by
  rw [totalConj_succ, imSucc_mkSucc]

/-- `totalConj R n` negates every principal imaginary unit. -/
@[simp]
theorem totalConj_unit (n : ℕ) (k : Fin n) :
    totalConj R n (unit R n k) = -unit R n k := by
  rw [totalConj_def, conjWord_unit]
  simp

/-- Action of `totalConj R n` on composite imaginary units. -/
theorem totalConj_prodUnit (n : ℕ) (s : Finset (Fin n)) :
    totalConj R n (prodUnit R n s) = (-1 : R) ^ s.card • prodUnit R n s := by
  rw [totalConj_def, conjWord_prodUnit, Finset.inter_univ]

/-- `totalConj R n` is involutive. -/
@[simp]
theorem totalConj_involutive (n : ℕ) (x : Multicomplex R n) :
    totalConj R n (totalConj R n x) = x := by
  change (totalConj R n * totalConj R n) x = x
  rw [totalConj_def, conjWord_mul_self, AlgEquiv.one_apply]

/-- In the automorphism group, `totalConj R n * totalConj R n = 1`. -/
@[simp]
theorem totalConj_mul_self (n : ℕ) : totalConj R n * totalConj R n = 1 :=
  conjWord_mul_self n Finset.univ

/-- The inverse of `totalConj R n` is itself. -/
@[simp]
theorem totalConj_symm (n : ℕ) : (totalConj R n).symm = totalConj R n :=
  conjWord_symm n Finset.univ

/-- `totalConj R n` belongs to `conjGroup R n`. -/
@[simp]
theorem totalConj_mem_conjGroup (n : ℕ) : totalConj R n ∈ conjGroup R n :=
  conjWord_mem_conjGroup n Finset.univ

/-- `totalConj` commutes with `stepHom R n`. -/
theorem totalConj_stepHom (n : ℕ) (x : Multicomplex R n) :
    totalConj R (n + 1) (stepHom R n x) = stepHom R n (totalConj R n x) := by
  ext <;> simp

end ConjugationGroupAndTotal

section RealComplex

/-- Over `ℝ`, the first conjugation `†_1` acts as complex conjugation on
`ℂ →ₐ[ℝ] Multicomplex ℝ (n + 1)`. -/
@[simp]
theorem conj_zero_complexToMulticomplex (n : ℕ) (z : ℂ) :
    conj ℝ (n + 1) 0 (complexToMulticomplex n z) = complexToMulticomplex n (star z) := by
  induction n with
  | zero =>
    rw [complexToMulticomplex_re_add_im, complexToMulticomplex_re_add_im]
    simp only [map_add, AlgEquiv.commutes, map_smul, conj_unit, Complex.star_def,
      Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, Fin.isValue, ↓reduceIte]
  | succ n ih =>
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [complexToMulticomplex_succ, AlgHom.comp_apply, h0, conj_castSucc,
      mapSuccAlgEquiv_stepHom, ih, ← AlgHom.comp_apply, ← complexToMulticomplex_succ]

/-- Over `ℝ`, higher principal conjugations `†_{k+2}` fix `complexToMulticomplex n z`. -/
@[simp]
theorem conj_succ_complexToMulticomplex (n : ℕ) (k : Fin n) (z : ℂ) :
    conj ℝ (n + 1) k.succ (complexToMulticomplex n z) = complexToMulticomplex n z := by
  rw [complexToMulticomplex_re_add_im, map_add, AlgEquiv.commutes, map_smul, conj_unit]
  have hne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]

/-- Over `ℝ`, `†_1` is conjugate-linear with respect to `ℂ`. -/
@[simp]
theorem conj_zero_complex_smul (n : ℕ) (z : ℂ) (x : Multicomplex ℝ (n + 1)) :
    conj ℝ (n + 1) 0 (z • x) = (star z) • conj ℝ (n + 1) 0 x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change conj ℝ (n + 1) 0 (complexToMulticomplex n z) * _ =
    complexToMulticomplex n (star z) * _
  rw [conj_zero_complexToMulticomplex]

/-- Over `ℝ`, higher principal conjugations `†_{k+2}` are `ℂ`-linear. -/
@[simp]
theorem conj_succ_complex_smul (n : ℕ) (k : Fin n) (z : ℂ) (x : Multicomplex ℝ (n + 1)) :
    conj ℝ (n + 1) k.succ (z • x) = z • conj ℝ (n + 1) k.succ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change conj ℝ (n + 1) k.succ (complexToMulticomplex n z) * _ =
    complexToMulticomplex n z * _
  rw [conj_succ_complexToMulticomplex]

/-- Over `ℝ`, `totalConj` acts as complex conjugation on `complexToMulticomplex`. -/
@[simp]
theorem totalConj_complexToMulticomplex (n : ℕ) (z : ℂ) :
    totalConj ℝ (n + 1) (complexToMulticomplex n z) = complexToMulticomplex n (star z) := by
  rw [complexToMulticomplex_re_add_im, complexToMulticomplex_re_add_im]
  simp only [map_add, AlgEquiv.commutes, map_smul, totalConj_unit, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

/-- Over `ℝ`, `totalConj` is conjugate-linear with respect to `ℂ`. -/
@[simp]
theorem totalConj_complex_smul (n : ℕ) (z : ℂ) (x : Multicomplex ℝ (n + 1)) :
    totalConj ℝ (n + 1) (z • x) = (star z) • totalConj ℝ (n + 1) x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change totalConj ℝ (n + 1) (complexToMulticomplex n z) * _ =
    complexToMulticomplex n (star z) * _
  rw [totalConj_complexToMulticomplex]

end RealComplex

section Witnesses

/-- Concrete non-degenerate computation in the real tricomplex algebra `Multicomplex ℝ 3`:
`(†_1 ∘ †_3)` flips `i_0` and `i_2`, fixes `i_1` and `i_0 i_1 i_2`, `totalConj` flips all
three principal units and `i_0 i_1 i_2`, and the conjugation group has order `8`. -/
theorem tricomplex_conj_witness :
    let φ := conj ℝ 3 0 * conj ℝ 3 2
    φ (unit ℝ 3 0) = -unit ℝ 3 0 ∧
      φ (unit ℝ 3 1) = unit ℝ 3 1 ∧
      φ (unit ℝ 3 2) = -unit ℝ 3 2 ∧
      φ (prodUnit ℝ 3 Finset.univ) = prodUnit ℝ 3 Finset.univ ∧
      totalConj ℝ 3 (prodUnit ℝ 3 Finset.univ) = -prodUnit ℝ 3 Finset.univ ∧
      Nat.card (conjGroup ℝ 3) = 8 := by
  intro φ
  have h1 : φ (unit ℝ 3 0) = -unit ℝ 3 0 := by
    simp [φ, Fin.ext_iff]
  have h2 : φ (unit ℝ 3 1) = unit ℝ 3 1 := by
    simp [φ, Fin.ext_iff]
  have h3 : φ (unit ℝ 3 2) = -unit ℝ 3 2 := by
    simp [φ, Fin.ext_iff]
  have huniv : prodUnit ℝ 3 Finset.univ = unit ℝ 3 0 * unit ℝ 3 1 * unit ℝ 3 2 := by
    rw [prodUnit_def, Fin.prod_univ_three, mul_assoc]
  have h4 : φ (prodUnit ℝ 3 Finset.univ) = prodUnit ℝ 3 Finset.univ := by
    rw [huniv, map_mul, map_mul, h1, h2, h3]
    ring
  have h5 : totalConj ℝ 3 (prodUnit ℝ 3 Finset.univ) = -prodUnit ℝ 3 Finset.univ := by
    rw [totalConj_prodUnit, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h6 : Nat.card (conjGroup ℝ 3) = 8 := by
    rw [conjGroup_card]
    norm_num
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Characteristic-`2` sharpness witness: over `ZMod 2`, `conjHom (ZMod 2) 1` fails to be
injective and `conjGroup (ZMod 2) 1 = ⊥`. -/
theorem conjGroup_zmod_two_witness :
    ¬ Function.Injective (conjHom (ZMod 2) 1) ∧
      conjGroup (ZMod 2) 1 = ⊥ := by
  have hnot : ¬ Function.Injective (conjHom (ZMod 2) 1) := by
    rw [conjHom_injective_iff]
    rintro (h0 | h2)
    · exact Nat.succ_ne_zero 0 h0
    · exact h2 (by decide)
  have hbot : conjGroup (ZMod 2) 1 = ⊥ := by
    rw [eq_bot_iff]
    intro φ hφ
    rw [mem_conjGroup_iff] at hφ
    obtain ⟨v, rfl⟩ := hφ
    rw [Subgroup.mem_bot]
    have h0 : (-1 : Multicomplex (ZMod 2) 1) = 1 := by
      rw [eq_comm, ← sub_eq_zero]
      have htwo : (1 : Multicomplex (ZMod 2) 1) - (-1) = algebraMap (ZMod 2) _ (1 + 1) := by
        rw [sub_neg_eq_add, map_add, map_one]
      rw [htwo, (by decide : (1 + 1 : ZMod 2) = 0), map_zero]
    rcases zmod_two_eq_zero_or_one (v 0) with hv0 | hv1
    · have hv : v = 0 := funext fun i ↦ by fin_cases i; exact hv0
      simp [hv]
    · have hv : v = fun _ ↦ 1 := funext fun i ↦ by fin_cases i; exact hv1
      have hunit : conjZMod (ZMod 2) 1 v (unit (ZMod 2) 1 0) = unit (ZMod 2) 1 0 := by
        rw [hv, conjZMod_unit]
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        calc
          -unit (ZMod 2) 1 0 = (-1 : Multicomplex (ZMod 2) 1) * unit (ZMod 2) 1 0 := by ring
          _ = 1 * unit (ZMod 2) 1 0 := by rw [h0]
          _ = unit (ZMod 2) 1 0 := one_mul _
      have hbasis : ∀ s : Finset (Fin 1),
          conjZMod (ZMod 2) 1 v (standardBasis (ZMod 2) 1 s) = standardBasis (ZMod 2) 1 s := by
        intro s
        rw [standardBasis_apply, prodUnit_def, map_prod]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        fin_cases k
        exact hunit
      exact AlgEquiv.toLinearMap_injective ((standardBasis (ZMod 2) 1).ext fun s ↦ by
        simpa using hbasis s)
  exact ⟨hnot, hbot⟩

end Witnesses

end Multicomplex
