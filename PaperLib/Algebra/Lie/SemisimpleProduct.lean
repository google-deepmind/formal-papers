module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Algebra.Lie.Pi.Ideals
public import TauCeti.Algebra.Lie.Pi.Subdirect

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Killing.Prod
import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Basic

/-!
# Semisimple Lie Algebras as Finite Products of Simple Ideals

This module develops the direct-sum and finite-product decomposition of a semisimple Lie algebra
into its simple ideals, together with canonical Lie algebra equivalences for finite products,
perfectness of simple Lie algebras and finite products, and the characteristic-zero equivalence
between `LieAlgebra.IsSemisimple` and `LieAlgebra.IsKilling`.

Over any commutative ring `R`, a semisimple Lie algebra `L` (`[LieAlgebra.IsSemisimple R L]`) has
an atomistic Boolean lattice of ideals whose atoms are simple Lie algebras (`IsSimple R I`) and
form an internal direct sum `DirectSum.IsInternal`. Whenever `L` is Noetherian as an `R`-module
(in particular, whenever `L` is finite-dimensional over a field `K`), the set of simple ideals
`{I : LieIdeal R L // IsAtom I}` is finite, yielding a canonical Lie algebra equivalence
`LieAlgebra.IsSemisimple.equivPiSimpleIdeals : L ≃ₗ⁅R⁆ (∀ I : {I : LieIdeal R L // IsAtom I}, I.1)`
and a `Fin m`-indexed decomposition `LieAlgebra.IsSemisimple.exists_equivPi_isSimple`.

## Main declarations

* `LieEquiv.piCongrLeft'`, `LieEquiv.piCongrLeft`, `LieEquiv.piCongrRight`, `LieEquiv.piFinSucc`,
  `LieEquiv.piUnique`, `LieEquiv.piEmpty`: canonical Lie algebra equivalences for dependent
  products.
* `LieAlgebra.derivedSeries_one_eq_top_of_equiv`, `LieAlgebra.derivedSeries_one_eq_top_of_isSimple`,
  `LieAlgebra.derivedSeries_one_eq_top_prod`, `LieAlgebra.derivedSeries_one_eq_top_prod_iff`,
  `LieAlgebra.derivedSeries_one_eq_top_pi`, `LieAlgebra.derivedSeries_one_eq_top_pi_iff`:
  perfectness of simple Lie algebras, binary products, and finite dependent products.
* `LieAlgebra.isKilling_of_isSemisimple`, `LieAlgebra.isKilling_iff_isSemisimple`: equivalence of
  semisimplicity and nondegeneracy of the Killing form for finite-dimensional Lie algebras in
  characteristic zero.
* `LieAlgebra.IsSemisimple.derivedSeries_one_eq_top_of_isAtom`,
  `LieAlgebra.IsSemisimple.derivedSeries_one_eq_top`,
  `LieAlgebra.IsSemisimple.finiteDimensional_of_isAtom`,
  `LieAlgebra.IsSemisimple.isKilling_of_isAtom`: simplicity, finite-dimensionality, Killing
  nondegeneracy, and perfectness of simple ideals of a semisimple Lie algebra.
* `LieIdeal.lie_eq_zero_of_isAtom_ne`: disjoint (in particular,
  distinct atomic) Lie ideals commute.
* `LieAlgebra.IsSemisimple.instFiniteSimpleIdeals`,
  `LieAlgebra.IsSemisimple.isInternal_simpleIdeals`,
  `LieAlgebra.IsSemisimple.equivPiSimpleIdeals`, `LieAlgebra.IsSemisimple.projSimpleIdeal`,
  `LieAlgebra.IsSemisimple.exists_equivPi_isSimple`: finiteness of the set of simple ideals,
  internal direct-sum decomposition, canonical product Lie algebra isomorphism with coordinate
  inclusions and projections, and `Fin m`-indexed product decomposition.
* `LieAlgebra.isSimple_sl_fin_two`, `LieAlgebra.isSemisimple_sl_fin_two_prod`,
  `LieAlgebra.not_isSimple_sl_fin_two_prod`, `LieAlgebra.card_simpleIdeals_sl_fin_two_prod`,
  `LieAlgebra.not_isSemisimple_gl_fin_two`, `LieAlgebra.not_isKilling_gl_fin_two`: non-vacuity
  and sharpness witnesses on `sl₂(ℚ)`, `sl₂(ℚ) × sl₂(ℚ)`, and `gl₂(ℚ)`.

## References

* Arezoo Zohrabi, Pasha Zusmanovich, *A $\delta$-first Whitehead Lemma*, arXiv:2211.06645 (2022)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Canonical Lie equivalences for dependent products -/

namespace LieEquiv

section PiEquiv

variable {ι κ : Type*} (R : Type*) [CommRing R]

/-- Reindex a dependent product of Lie algebras along a bijection `e : ι ≃ κ` of index types. -/
def piCongrLeft' (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (e : ι ≃ κ) :
    (∀ i, L i) ≃ₗ⁅R⁆ (∀ k, L (e.symm k)) where
  __ := LinearEquiv.piCongrLeft' R L e
  map_lie' := funext fun _ ↦ rfl

/-- Definitional characterization of `LieEquiv.piCongrLeft'`. -/
theorem piCongrLeft'_def (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (e : ι ≃ κ) :
    (piCongrLeft' R L e).toLinearEquiv = LinearEquiv.piCongrLeft' R L e :=
  (rfl)

@[simp, grind =]
theorem piCongrLeft'_apply (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (e : ι ≃ κ) (x : ∀ i, L i) (k : κ) :
    piCongrLeft' R L e x k = x (e.symm k) :=
  (rfl)

@[simp, grind =]
theorem piCongrLeft'_symm_apply (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (e : ι ≃ κ) (y : ∀ k, L (e.symm k)) :
    (piCongrLeft' R L e).symm y = (Equiv.piCongrLeft' L e).symm y :=
  (rfl)

/-- Reindex a dependent product of Lie algebras along a bijection `e : ι ≃ κ` of index types,
mapping `(∀ i, L (e i))` to `(∀ k, L k)`. -/
def piCongrLeft (L : κ → Type*) [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)] (e : ι ≃ κ) :
    (∀ i, L (e i)) ≃ₗ⁅R⁆ (∀ k, L k) :=
  (piCongrLeft' R L e.symm).symm

/-- Definitional characterization of `LieEquiv.piCongrLeft`. -/
theorem piCongrLeft_def (L : κ → Type*) [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)]
    (e : ι ≃ κ) :
    piCongrLeft R L e = (piCongrLeft' R L e.symm).symm :=
  (rfl)

@[simp, grind =]
theorem piCongrLeft_apply (L : κ → Type*) [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)]
    (e : ι ≃ κ) (x : ∀ i, L (e i)) :
    piCongrLeft R L e x = Equiv.piCongrLeft L e x :=
  (rfl)

@[simp, grind =]
theorem piCongrLeft_symm_apply (L : κ → Type*) [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)]
    (e : ι ≃ κ) (y : ∀ k, L k) (i : ι) :
    (piCongrLeft R L e).symm y i = y (e i) :=
  (rfl)

end PiEquiv

section PiCongrRight

variable {ι R : Type*} [CommRing R]

/-- Combine a family of Lie algebra equivalences coordinatewise into a Lie algebra equivalence of
dependent products. -/
def piCongrRight {L₁ L₂ : ι → Type*}
    [∀ i, LieRing (L₁ i)] [∀ i, LieAlgebra R (L₁ i)]
    [∀ i, LieRing (L₂ i)] [∀ i, LieAlgebra R (L₂ i)]
    (e : ∀ i, L₁ i ≃ₗ⁅R⁆ L₂ i) :
    (∀ i, L₁ i) ≃ₗ⁅R⁆ (∀ i, L₂ i) where
  __ := LinearEquiv.piCongrRight fun i ↦ (e i).toLinearEquiv
  map_lie' {x y} := funext fun i ↦ (e i).map_lie (x i) (y i)

/-- Definitional characterization of `LieEquiv.piCongrRight`. -/
theorem piCongrRight_def {L₁ L₂ : ι → Type*}
    [∀ i, LieRing (L₁ i)] [∀ i, LieAlgebra R (L₁ i)]
    [∀ i, LieRing (L₂ i)] [∀ i, LieAlgebra R (L₂ i)]
    (e : ∀ i, L₁ i ≃ₗ⁅R⁆ L₂ i) :
    (piCongrRight e).toLinearEquiv = LinearEquiv.piCongrRight fun i ↦ (e i).toLinearEquiv :=
  (rfl)

@[simp, grind =]
theorem piCongrRight_apply {L₁ L₂ : ι → Type*}
    [∀ i, LieRing (L₁ i)] [∀ i, LieAlgebra R (L₁ i)]
    [∀ i, LieRing (L₂ i)] [∀ i, LieAlgebra R (L₂ i)]
    (e : ∀ i, L₁ i ≃ₗ⁅R⁆ L₂ i) (x : ∀ i, L₁ i) (i : ι) :
    piCongrRight e x i = e i (x i) :=
  (rfl)

@[simp, grind =]
theorem piCongrRight_symm {L₁ L₂ : ι → Type*}
    [∀ i, LieRing (L₁ i)] [∀ i, LieAlgebra R (L₁ i)]
    [∀ i, LieRing (L₂ i)] [∀ i, LieAlgebra R (L₂ i)]
    (e : ∀ i, L₁ i ≃ₗ⁅R⁆ L₂ i) :
    (piCongrRight e).symm = piCongrRight fun i ↦ (e i).symm :=
  (rfl)

@[simp]
theorem piCongrRight_refl {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] :
    piCongrRight (fun i ↦ (LieEquiv.refl : L i ≃ₗ⁅R⁆ L i)) = LieEquiv.refl :=
  (rfl)

@[simp]
theorem piCongrRight_trans {L₁ L₂ L₃ : ι → Type*}
    [∀ i, LieRing (L₁ i)] [∀ i, LieAlgebra R (L₁ i)]
    [∀ i, LieRing (L₂ i)] [∀ i, LieAlgebra R (L₂ i)]
    [∀ i, LieRing (L₃ i)] [∀ i, LieAlgebra R (L₃ i)]
    (e₁ : ∀ i, L₁ i ≃ₗ⁅R⁆ L₂ i) (e₂ : ∀ i, L₂ i ≃ₗ⁅R⁆ L₃ i) :
    (piCongrRight e₁).trans (piCongrRight e₂) = piCongrRight fun i ↦ (e₁ i).trans (e₂ i) :=
  (rfl)

end PiCongrRight

section PiFinUniqueEmpty

variable {ι : Type*} (R : Type*) [CommRing R]

/-- Splitting off the `0`-th factor of a `Fin (n + 1)`-indexed product of Lie algebras. -/
def piFinSucc {n : ℕ} (L : Fin (n + 1) → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] :
    (∀ i : Fin (n + 1), L i) ≃ₗ⁅R⁆ L 0 × (∀ i : Fin n, L i.succ) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext <| Fin.cases rfl fun _ ↦ rfl
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Definitional characterization of `LieEquiv.piFinSucc`. -/
theorem piFinSucc_def {n : ℕ} (L : Fin (n + 1) → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] :
    (piFinSucc R L).toLinearEquiv = (Fin.consLinearEquiv R L).symm :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem piFinSucc_apply {n : ℕ} (L : Fin (n + 1) → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (f : ∀ i : Fin (n + 1), L i) :
    piFinSucc R L f = (f 0, fun i : Fin n ↦ f i.succ) :=
  (rfl)

@[simp, grind =]
theorem piFinSucc_symm_apply {n : ℕ} (L : Fin (n + 1) → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (p : L 0 × (∀ i : Fin n, L i.succ)) :
    (piFinSucc R L).symm p = Fin.cons p.1 p.2 :=
  (rfl)

theorem piFinSucc_symm_apply_zero {n : ℕ} (L : Fin (n + 1) → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (p : L 0 × (∀ i : Fin n, L i.succ)) :
    (piFinSucc R L).symm p 0 = p.1 :=
  (rfl)

theorem piFinSucc_symm_apply_succ {n : ℕ} (L : Fin (n + 1) → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (p : L 0 × (∀ i : Fin n, L i.succ))
    (i : Fin n) :
    (piFinSucc R L).symm p i.succ = p.2 i :=
  (rfl)

/-- A product of Lie algebras over a `Unique` index type is equivalent to its sole factor. -/
def piUnique [Unique ι] (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] :
    (∀ i, L i) ≃ₗ⁅R⁆ L default where
  __ := LinearEquiv.piUnique R L
  map_lie' := rfl

/-- Definitional characterization of `LieEquiv.piUnique`. -/
theorem piUnique_def [Unique ι] (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] :
    (piUnique R L).toLinearEquiv = LinearEquiv.piUnique R L :=
  (rfl)

@[simp, grind =]
theorem piUnique_apply [Unique ι] (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (f : ∀ i, L i) :
    piUnique R L f = f default :=
  (rfl)

@[simp, grind =]
theorem piUnique_symm_apply [Unique ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] (x : L default) :
    (piUnique R L).symm x = (Equiv.piUnique L).symm x :=
  (rfl)

/-- A product of Lie algebras over an empty index type is equivalent to any subsingleton Lie
algebra. -/
def piEmpty [IsEmpty ι] (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (M : Type*) [LieRing M] [LieAlgebra R M] [Subsingleton M] :
    (∀ i, L i) ≃ₗ⁅R⁆ M where
  toFun _ := 0
  invFun _ := isEmptyElim
  left_inv _ := funext isEmptyElim
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  map_lie' := (lie_zero 0).symm

/-- Definitional characterization of `LieEquiv.piEmpty`. -/
theorem piEmpty_def [IsEmpty ι] (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (M : Type*) [LieRing M] [LieAlgebra R M] [Subsingleton M] :
    (piEmpty R L M : (∀ i, L i) → M) = fun _ ↦ 0 :=
  (rfl)

@[simp, grind =]
theorem piEmpty_apply [IsEmpty ι] (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (M : Type*) [LieRing M] [LieAlgebra R M] [Subsingleton M] (f : ∀ i, L i) :
    piEmpty R L M f = 0 :=
  (rfl)

@[simp, grind =]
theorem piEmpty_symm_apply [IsEmpty ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (M : Type*) [LieRing M] [LieAlgebra R M] [Subsingleton M] (m : M) :
    (piEmpty R L M).symm m = isEmptyElim :=
  (rfl)

end PiFinUniqueEmpty

end LieEquiv

/-! ### 2. Perfectness of simple Lie algebras, binary products, and finite dependent products -/

namespace LieAlgebra

/-- Every simple Lie algebra over a commutative ring is perfect: `⁅L, L⁆ = L`. -/
theorem derivedSeries_one_eq_top_of_isSimple (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsSimple R L] :
    derivedSeries R L 1 = ⊤ := by
  refine (IsSimple.eq_bot_or_eq_top (derivedSeries R L 1)).resolve_left fun hbot ↦ ?_
  have habTop : IsLieAbelian (⊤ : LieIdeal R L) :=
    (abelian_iff_derived_one_eq_bot (I := (⊤ : LieIdeal R L))).mpr hbot
  have hab : IsLieAbelian L :=
    (lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp habTop
  exact IsSimple.non_abelian R (L := L) hab

section Perfect

variable {R L₁ L₂ : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]

/-- Perfectness (`derivedSeries R L 1 = ⊤`) transports across Lie algebra equivalences. -/
theorem derivedSeries_one_eq_top_of_equiv (e : L₁ ≃ₗ⁅R⁆ L₂)
    (h : derivedSeries R L₁ 1 = ⊤) : derivedSeries R L₂ 1 = ⊤ := by
  rw [← LieIdeal.derivedSeries_map_eq (f := (e : L₁ →ₗ⁅R⁆ L₂)) 1 e.surjective, h,
    ← LieHom.idealRange_eq_map]
  exact LieHom.idealRange_eq_top_of_surjective _ e.surjective

/-- Equivalent Lie algebras are simultaneously perfect. -/
theorem derivedSeries_one_eq_top_iff_of_equiv (e : L₁ ≃ₗ⁅R⁆ L₂) :
    derivedSeries R L₁ 1 = ⊤ ↔ derivedSeries R L₂ 1 = ⊤ :=
  ⟨derivedSeries_one_eq_top_of_equiv e, derivedSeries_one_eq_top_of_equiv e.symm⟩

/-- The product of two perfect Lie algebras is perfect. -/
theorem derivedSeries_one_eq_top_prod (h₁ : derivedSeries R L₁ 1 = ⊤)
    (h₂ : derivedSeries R L₂ 1 = ⊤) :
    derivedSeries R (L₁ × L₂) 1 = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have h1 : (p.1, (0 : L₂)) ∈ derivedSeries R (L₁ × L₂) 1 := by
    have hp1 : p.1 ∈ derivedSeries R L₁ 1 := by rw [h₁]; exact LieSubmodule.mem_top _
    exact LieIdeal.derivedSeries_map_le (f := LieHom.inl R L₁ L₂) 1 (LieIdeal.mem_map hp1)
  have h2 : ((0 : L₁), p.2) ∈ derivedSeries R (L₁ × L₂) 1 := by
    have hp2 : p.2 ∈ derivedSeries R L₂ 1 := by rw [h₂]; exact LieSubmodule.mem_top _
    exact LieIdeal.derivedSeries_map_le (f := LieHom.inr R L₁ L₂) 1 (LieIdeal.mem_map hp2)
  have hsum : (p.1, (0 : L₂)) + ((0 : L₁), p.2) = p := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  exact hsum ▸ add_mem h1 h2

/-- A binary product of Lie algebras is perfect if and only if both factors are perfect. -/
theorem derivedSeries_one_eq_top_prod_iff :
    derivedSeries R (L₁ × L₂) 1 = ⊤ ↔
      derivedSeries R L₁ 1 = ⊤ ∧ derivedSeries R L₂ 1 = ⊤ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ derivedSeries_one_eq_top_prod h₁ h₂⟩
  · have hsurj : Function.Surjective (LieHom.fst R L₁ L₂) := LieHom.fst_surjective
    rw [← LieIdeal.derivedSeries_map_eq (f := LieHom.fst R L₁ L₂) 1 hsurj, h,
      ← LieHom.idealRange_eq_map]
    exact LieHom.idealRange_eq_top_of_surjective _ hsurj
  · have hsurj : Function.Surjective (LieHom.snd R L₁ L₂) := LieHom.snd_surjective
    rw [← LieIdeal.derivedSeries_map_eq (f := LieHom.snd R L₁ L₂) 1 hsurj, h,
      ← LieHom.idealRange_eq_map]
    exact LieHom.idealRange_eq_top_of_surjective _ hsurj

/-- A finite dependent product of perfect Lie algebras is perfect. -/
theorem derivedSeries_one_eq_top_pi {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]
    (h : ∀ i, derivedSeries R (L i) 1 = ⊤) :
    derivedSeries R (∀ i, L i) 1 = ⊤ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [eq_top_iff]
  intro f _
  rw [← Finset.univ_sum_single f]
  refine sum_mem fun i _ ↦ ?_
  have hi : f i ∈ derivedSeries R (L i) 1 := by rw [h i]; exact LieSubmodule.mem_top _
  have hmem := LieIdeal.derivedSeries_map_le (f := LieHom.single R L i) 1 (LieIdeal.mem_map hi)
  rwa [LieHom.single_apply] at hmem

/-- A finite dependent product of Lie algebras is perfect if and only if every factor is perfect. -/
theorem derivedSeries_one_eq_top_pi_iff {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] :
    derivedSeries R (∀ i, L i) 1 = ⊤ ↔ ∀ i, derivedSeries R (L i) 1 = ⊤ := by
  refine ⟨fun h i ↦ ?_, derivedSeries_one_eq_top_pi⟩
  classical
  have hsurj : Function.Surjective (LieHom.proj (R := R) (L := L) i) := fun x ↦
    ⟨Pi.single i x, by simp⟩
  rw [← LieIdeal.derivedSeries_map_eq (f := LieHom.proj (R := R) (L := L) i) 1 hsurj, h,
    ← LieHom.idealRange_eq_map]
  exact LieHom.idealRange_eq_top_of_surjective _ hsurj

end Perfect

/-! ### 3. Equivalence of `IsSemisimple` and `IsKilling` in characteristic zero -/

section KillingEquiv

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- Over a field of characteristic zero, every finite-dimensional semisimple Lie algebra has
nondegenerate Killing form (`LieAlgebra.IsKilling`). -/
theorem isKilling_of_isSemisimple [IsSemisimple K L] : IsKilling K L :=
  inferInstance

/-- Over a field of characteristic zero, a finite-dimensional Lie algebra is Killing if and only if
it is semisimple. -/
theorem isKilling_iff_isSemisimple : IsKilling K L ↔ IsSemisimple K L :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isKilling_of_isSemisimple K L⟩

end KillingEquiv

namespace IsSemisimple

/-- Every atomic (simple) ideal of a semisimple Lie algebra over a commutative ring is perfect. -/
theorem derivedSeries_one_eq_top_of_isAtom {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsSemisimple R L] (I : LieIdeal R L) (hI : IsAtom I) :
    derivedSeries R I 1 = ⊤ :=
  have := isSimple_of_isAtom I hI
  derivedSeries_one_eq_top_of_isSimple R I

/-- Every semisimple Lie algebra over a commutative ring is perfect. -/
theorem derivedSeries_one_eq_top (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsSemisimple R L] :
    derivedSeries R L 1 = ⊤ := by
  rw [eq_top_iff, ← sSup_atoms_eq_top (R := R) (L := L), sSup_le_iff]
  intro I hI
  have hII : ⁅I, I⁆ = I :=
    lie_eq_self_of_isAtom_of_nonabelian I hI (non_abelian_of_isAtom I hI)
  rw [← hII, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.mono_lie le_top le_top

/-- Every ideal of a finite-dimensional Lie algebra over a field is finite-dimensional. -/
theorem finiteDimensional_of_isAtom {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (I : LieIdeal K L) :
    FiniteDimensional K I :=
  inferInstance

/-- Over a field of characteristic zero, every simple ideal of a finite-dimensional semisimple Lie
algebra has nondegenerate Killing form. -/
theorem isKilling_of_isAtom {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsSemisimple K L] (I : LieIdeal K L) (hI : IsAtom I) :
    IsKilling K I :=
  have := isSimple_of_isAtom I hI
  isKilling_of_isSemisimple K I

end IsSemisimple

end LieAlgebra

/-! ### 4. Commutation of disjoint ideals, internal direct sum, and product isomorphism -/

section DisjointIdeals

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Elements of distinct atomic Lie ideals have zero Lie bracket. -/
theorem LieIdeal.lie_eq_zero_of_isAtom_ne {I J : LieIdeal R L} (hI : IsAtom I) (hJ : IsAtom J)
    (hne : I ≠ J) {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    ⁅x, y⁆ = 0 :=
  lie_eq_zero_of_disjoint (hI.disjoint_of_ne hJ hne) hx hy

end DisjointIdeals

namespace LieAlgebra.IsSemisimple

section InternalDirectSum

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [IsSemisimple R L]

/-- In a semisimple Lie algebra, the family of underlying submodules of all simple (atomic) ideals
forms an internal direct sum. -/
theorem isInternal_simpleIdeals [DecidableEq {I : LieIdeal R L // IsAtom I}] :
    DirectSum.IsInternal (fun I : {I : LieIdeal R L // IsAtom I} ↦ I.val.toSubmodule) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [LieSubmodule.iSupIndep_toSubmodule]
    exact (sSupIndep_iff {I : LieIdeal R L | IsAtom I}).mp
      (IsSemisimple.sSupIndep_isAtom (R := R) (L := L))
  · rw [LieSubmodule.iSup_toSubmodule_eq_top]
    change (⨆ I : {I : LieIdeal R L | IsAtom I}, (I : LieIdeal R L)) = ⊤
    rw [← sSup_eq_iSup']
    exact IsSemisimple.sSup_atoms_eq_top (R := R) (L := L)

/-- A Noetherian semisimple Lie algebra (in particular, any finite-dimensional semisimple Lie
algebra over a field) has finitely many simple ideals. -/
instance instFiniteSimpleIdeals [IsNoetherian R L] :
    Finite {I : LieIdeal R L // IsAtom I} :=
  (WellFoundedGT.finite_of_sSupIndep (IsSemisimple.sSupIndep_isAtom (R := R) (L := L))).to_subtype

end InternalDirectSum

section ProductIso

open scoped DirectSum

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [IsNoetherian R L] [IsSemisimple R L]

private noncomputable def sumSimpleIdealsHom :
    (∀ I : {I : LieIdeal R L // IsAtom I}, I.val) →ₗ⁅R⁆ L :=
  let _ : Fintype {I : LieIdeal R L // IsAtom I} := Fintype.ofFinite _
  { toFun := fun f ↦ ∑ I, (f I : L)
    map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
    map_smul' := fun r f ↦ by simp [Finset.smul_sum]
    map_lie' := fun {f g} ↦ by
      classical
      rw [sum_lie_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_eq_single I]
      · rfl
      · intro J _ hJI
        exact LieIdeal.lie_eq_zero_of_isAtom_ne I.property J.property (fun h ↦
          hJI (Subtype.ext h).symm)
          (f I).property (g J).property
      · intro hI
        exact absurd (Finset.mem_univ I) hI }

private theorem bijective_sumSimpleIdealsHom :
    Function.Bijective (sumSimpleIdealsHom R L) := by
  classical
  let S := {I : LieIdeal R L // IsAtom I}
  let _ : Fintype S := Fintype.ofFinite S
  have hInt : DirectSum.IsInternal (fun I : S ↦ I.val.toSubmodule) :=
    isInternal_simpleIdeals R L
  let M : S → Type _ := fun I ↦ ↥I.val.toSubmodule
  let eDF : (⨁ I : S, M I) ≃ₗ[R] (∀ I : S, M I) :=
    DirectSum.linearEquivFunOnFintype R S M
  let eSub : (∀ I : S, I.val) ≃ (∀ I : S, M I) :=
    { toFun := fun f I ↦ ⟨(f I : L), (f I).property⟩
      invFun := fun g I ↦ ⟨(g I : L), (g I).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp :
      (sumSimpleIdealsHom R L : (∀ I : S, I.val) → L) =
        (DirectSum.coeLinearMap fun I : S ↦ I.val.toSubmodule) ∘ eDF.symm ∘ eSub := by
    funext f
    change ∑ I : S, (f I : L) =
      DirectSum.coeLinearMap (fun I : S ↦ I.val.toSubmodule) (eDF.symm (eSub f))
    have hg : eSub f = ∑ I : S, Pi.single (M := M) I (eSub f I) :=
      (Finset.univ_sum_single (eSub f)).symm
    conv_rhs => rw [hg]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hsingle : eDF.symm (Pi.single (M := M) I (eSub f I)) = DirectSum.lof R S M I (eSub f I) :=
      eDF.symm_apply_eq.mpr rfl
    rw [hsingle, DirectSum.coeLinearMap_lof]
    rfl
  rw [hcomp]
  exact hInt.comp (eDF.symm.bijective.comp eSub.bijective)

/-- The canonical Lie algebra isomorphism from a Noetherian (in particular, finite-dimensional)
semisimple Lie algebra to the product of its simple ideals. -/
noncomputable def equivPiSimpleIdeals :
    L ≃ₗ⁅R⁆ (∀ I : {I : LieIdeal R L // IsAtom I}, I.val) :=
  (LieEquiv.ofBijective (sumSimpleIdealsHom R L) (bijective_sumSimpleIdealsHom R L)).symm

/-- The inverse of `equivPiSimpleIdeals` sums the components in `L`. -/
@[simp, grind =]
theorem equivPiSimpleIdeals_symm_apply [Fintype {I : LieIdeal R L // IsAtom I}]
    (f : ∀ I : {I : LieIdeal R L // IsAtom I}, I.val) :
    (equivPiSimpleIdeals R L).symm f = ∑ I, (f I : L) := by
  change (sumSimpleIdealsHom R L) f = ∑ I, (f I : L)
  dsimp only [sumSimpleIdealsHom, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrArg (fun u ↦ ∑ I ∈ u, (f I : L)) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))

/-- Characterization of `equivPiSimpleIdeals`: `equivPiSimpleIdeals R L x = f` iff the components
of `f` sum to `x` in `L`. -/
theorem equivPiSimpleIdeals_apply_eq_iff [Fintype {I : LieIdeal R L // IsAtom I}]
    (x : L) (f : ∀ I : {I : LieIdeal R L // IsAtom I}, I.val) :
    equivPiSimpleIdeals R L x = f ↔ ∑ I, (f I : L) = x := by
  rw [← LieEquiv.eq_symm_apply, equivPiSimpleIdeals_symm_apply, eq_comm]

/-- Evaluating the inverse of `equivPiSimpleIdeals` on a single-coordinate tuple recovers the
embedded element of that simple ideal. -/
@[simp, grind =]
theorem equivPiSimpleIdeals_symm_single [DecidableEq {I : LieIdeal R L // IsAtom I}]
    (I : {I : LieIdeal R L // IsAtom I}) (x : I.val) :
    (equivPiSimpleIdeals R L).symm (Pi.single I x) = (x : L) := by
  let _ : Fintype {I : LieIdeal R L // IsAtom I} := Fintype.ofFinite _
  rw [equivPiSimpleIdeals_symm_apply, Finset.sum_eq_single I]
  · simp
  · intro J _ hJI
    simp [Pi.single_eq_of_ne hJI]
  · intro hI
    exact absurd (Finset.mem_univ I) hI

/-- Every element of a simple ideal `I` projects to itself in the `I`-coordinate under
`equivPiSimpleIdeals`. -/
@[simp, grind =]
theorem equivPiSimpleIdeals_apply_self (I : {I : LieIdeal R L // IsAtom I}) (x : I.val) :
    equivPiSimpleIdeals R L (x : L) I = x := by
  classical
  have h := congrArg (fun f : ∀ J : {J : LieIdeal R L // IsAtom J}, J.val ↦ f I)
    ((equivPiSimpleIdeals R L).apply_symm_apply (Pi.single I x))
  rw [equivPiSimpleIdeals_symm_single, Pi.single_eq_same] at h
  exact h

/-- Every element of a simple ideal `I` projects to `0` in every distinct simple ideal `J ≠ I`. -/
@[simp, grind =]
theorem equivPiSimpleIdeals_apply_ne {I J : {I : LieIdeal R L // IsAtom I}}
    (hIJ : I ≠ J) (x : I.val) :
    equivPiSimpleIdeals R L (x : L) J = 0 := by
  classical
  have h := congrArg (fun f : ∀ K : {K : LieIdeal R L // IsAtom K}, K.val ↦ f J)
    ((equivPiSimpleIdeals R L).apply_symm_apply (Pi.single I x))
  rw [equivPiSimpleIdeals_symm_single, Pi.single_eq_of_ne hIJ.symm] at h
  exact h

/-- Under `equivPiSimpleIdeals`, an element of a simple ideal `I` maps to the corresponding
single-coordinate tuple. -/
theorem equivPiSimpleIdeals_apply_coe [DecidableEq {I : LieIdeal R L // IsAtom I}]
    (I : {I : LieIdeal R L // IsAtom I}) (x : I.val) :
    equivPiSimpleIdeals R L (x : L) = Pi.single I x := by
  ext J
  by_cases hJI : J = I
  · subst hJI
    simp
  · simp [Pi.single_eq_of_ne hJI, equivPiSimpleIdeals_apply_ne R L (Ne.symm hJI) x]

/-- Every element of `L` is the sum of its simple-ideal components under `equivPiSimpleIdeals`. -/
@[simp]
theorem sum_equivPiSimpleIdeals [Fintype {I : LieIdeal R L // IsAtom I}] (x : L) :
    ∑ I : {I : LieIdeal R L // IsAtom I}, (equivPiSimpleIdeals R L x I : L) = x := by
  rw [← equivPiSimpleIdeals_symm_apply, LieEquiv.symm_apply_apply]

/-- Composing `equivPiSimpleIdeals` with the inclusion of a simple ideal yields the single-factor
inclusion into the product. -/
theorem equivPiSimpleIdeals_comp_incl [DecidableEq {I : LieIdeal R L // IsAtom I}]
    (I : {I : LieIdeal R L // IsAtom I}) :
    (equivPiSimpleIdeals R L).toLieHom.comp I.val.incl =
      LieHom.single R (fun J : {J : LieIdeal R L // IsAtom J} ↦ ↥J.val) I := by
  ext x
  simp [LieHom.single_apply, equivPiSimpleIdeals_apply_coe]

/-- Composing the inverse of `equivPiSimpleIdeals` with the single-factor inclusion recovers the
ideal inclusion into `L`. -/
theorem equivPiSimpleIdeals_symm_comp_single [DecidableEq {I : LieIdeal R L // IsAtom I}]
    (I : {I : LieIdeal R L // IsAtom I}) :
    (equivPiSimpleIdeals R L).symm.toLieHom.comp
        (LieHom.single R (fun J : {J : LieIdeal R L // IsAtom J} ↦ ↥J.val) I) =
      I.val.incl := by
  ext x
  simp [LieHom.single_apply]

/-- The canonical Lie algebra projection from a Noetherian semisimple Lie algebra onto one of its
simple ideals. -/
noncomputable def projSimpleIdeal (I : {I : LieIdeal R L // IsAtom I}) : L →ₗ⁅R⁆ I.val :=
  (LieHom.proj I).comp (equivPiSimpleIdeals R L).toLieHom

/-- Definitional characterization of `projSimpleIdeal`. -/
theorem projSimpleIdeal_def (I : {I : LieIdeal R L // IsAtom I}) :
    projSimpleIdeal R L I = (LieHom.proj I).comp (equivPiSimpleIdeals R L).toLieHom :=
  (rfl)

@[simp, grind =]
theorem projSimpleIdeal_apply (I : {I : LieIdeal R L // IsAtom I}) (x : L) :
    projSimpleIdeal R L I x = equivPiSimpleIdeals R L x I := by
  rw [projSimpleIdeal_def, LieHom.comp_apply, LieHom.proj_apply, LieEquiv.coe_toLieHom]

@[simp, grind =]
theorem projSimpleIdeal_comp_incl_self (I : {I : LieIdeal R L // IsAtom I}) :
    (projSimpleIdeal R L I).comp I.val.incl = LieHom.id := by
  ext x
  simp

@[simp, grind =]
theorem projSimpleIdeal_comp_incl_ne {I J : {I : LieIdeal R L // IsAtom I}} (hIJ : I ≠ J) :
    (projSimpleIdeal R L J).comp I.val.incl = 0 := by
  ext x
  simp [equivPiSimpleIdeals_apply_ne R L hIJ]

/-- The canonical projection onto each simple ideal is surjective. -/
theorem projSimpleIdeal_surjective (I : {I : LieIdeal R L // IsAtom I}) :
    Function.Surjective (projSimpleIdeal R L I) :=
  fun x ↦ ⟨(x : L), by simp⟩

/-- The canonical projections onto the simple ideals sum to the identity on `L`. -/
theorem sum_projSimpleIdeal [Fintype {I : LieIdeal R L // IsAtom I}] (x : L) :
    ∑ I : {I : LieIdeal R L // IsAtom I}, (projSimpleIdeal R L I x : L) = x := by
  simp

/-- Every Noetherian (in particular, finite-dimensional) semisimple Lie algebra is isomorphic as a
Lie algebra to a `Fin m`-indexed product of its simple ideals. -/
theorem exists_equivPi_isSimple :
    ∃ (m : ℕ) (S : Fin m → LieIdeal R L),
      (∀ i, IsAtom (S i)) ∧
      (∀ i, IsSimple R (S i)) ∧
      Nonempty (L ≃ₗ⁅R⁆ (∀ i : Fin m, S i)) := by
  let m := Nat.card {I : LieIdeal R L // IsAtom I}
  let eFin : Fin m ≃ {I : LieIdeal R L // IsAtom I} := (Finite.equivFin _).symm
  refine ⟨m, fun i ↦ (eFin i).val, fun i ↦ (eFin i).property,
    fun i ↦ isSimple_of_isAtom (eFin i).val (eFin i).property,
    ⟨(equivPiSimpleIdeals R L).trans
      (LieEquiv.piCongrLeft R (fun I : {I : LieIdeal R L // IsAtom I} ↦ ↥I.val) eFin).symm⟩⟩

end ProductIso

end LieAlgebra.IsSemisimple

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

namespace LieAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `sl₂(ℚ)` is a simple Lie algebra over `ℚ`. -/
theorem isSimple_sl_fin_two : IsSimple ℚ (SpecialLinear.sl (Fin 2) ℚ) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hne : ∃ x : SpecialLinear.sl (Fin 2) ℚ, x ∈ J ∧ x ≠ 0 := by
        by_contra! hall
        exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
      obtain ⟨x, hxJ, hx0⟩ := hne
      let f : J →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ :=
        (SpecialLinear.sl (Fin 2) ℚ).incl.comp J.incl
      have hIde : f.IsIdealMorphism := by
        rw [LieHom.isIdealMorphism_iff]
        intro A y
        obtain ⟨X, r, rfl⟩ :=
          TauCeti.exists_sl_add_smul_one_eq (R := ℚ) (n := Fin 2)
            (fun _ ↦ isUnit_iff_ne_zero.mpr (by norm_num)) A
        refine ⟨⟨⁅X, (y : SpecialLinear.sl (Fin 2) ℚ)⁆, J.lie_mem y.property⟩, ?_⟩
        simp [f, LieRing.of_associative_ring_bracket, add_mul, mul_add]
      have hx_not_center :
          (x : Matrix (Fin 2) (Fin 2) ℚ) ∉ center ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
        intro hc
        let _ : Invertible (Fintype.card (Fin 2) : ℚ) := invertibleOfNonzero (by norm_num)
        have hder : (x : Matrix (Fin 2) (Fin 2) ℚ) ∈
            (derivedSeries ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_slIdeal ℚ (Fin 2), LieSubmodule.mem_toSubmodule,
            TauCeti.mem_slIdeal_iff]
          exact x.property
        have hz : (x : Matrix (Fin 2) (Fin 2) ℚ) = 0 :=
          (TauCeti.isCompl_center_derivedSeries_one_matrix ℚ (Fin 2)).disjoint.le_bot ⟨hc, hder⟩
        exact hx0 (Subtype.ext hz)
      have hmem_range : (x : Matrix (Fin 2) (Fin 2) ℚ) ∈ f.idealRange :=
        f.mem_idealRange ⟨x, hxJ⟩
      have hsl_le : TauCeti.slIdeal ℚ (Fin 2) ≤ f.idealRange :=
        TauCeti.slIdeal_le_of_notMem_center f.idealRange (by norm_num) hmem_range hx_not_center
      rw [eq_top_iff]
      intro y _
      have hy_mem : (y : Matrix (Fin 2) (Fin 2) ℚ) ∈ f.idealRange :=
        hsl_le ((TauCeti.mem_slIdeal_iff (R := ℚ) (n := Fin 2)).mpr y.property)
      rw [← LieIdeal.mem_toLieSubalgebra, hIde.eq] at hy_mem
      obtain ⟨z, hz⟩ := hy_mem
      have hyz : (z.val : SpecialLinear.sl (Fin 2) ℚ) = y := Subtype.ext hz
      exact hyz ▸ z.property
  non_abelian h := by
    have ht := TauCeti.isSl2Triple_single (R := ℚ) (n := Fin 2) (i := (0 : Fin 2)) (j := 1)
      (by decide)
    have h0 : ⁅(⟨Matrix.single (0 : Fin 2) 1 (1 : ℚ), by simp⟩ : SpecialLinear.sl (Fin 2) ℚ),
        (⟨Matrix.single (1 : Fin 2) 0 (1 : ℚ), by simp⟩ : SpecialLinear.sl (Fin 2) ℚ)⁆ = 0 :=
      h.trivial _ _
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans h0)

/-- The product `sl₂(ℚ) × sl₂(ℚ)` is a finite-dimensional semisimple Lie algebra over `ℚ`. -/
theorem isSemisimple_sl_fin_two_prod :
    IsSemisimple ℚ (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) := by
  have _ : IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) := inferInstance
  have _ : IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) := inferInstance
  infer_instance

/-- The product `sl₂(ℚ) × sl₂(ℚ)` is not simple. -/
theorem not_isSimple_sl_fin_two_prod :
    ¬ IsSimple ℚ (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) := by
  intro hS
  have ht := TauCeti.isSl2Triple_single (R := ℚ) (n := Fin 2) (i := (0 : Fin 2)) (j := 1)
    (by decide)
  let h : SpecialLinear.sl (Fin 2) ℚ :=
    ⟨Matrix.single (0 : Fin 2) 0 (1 : ℚ) - Matrix.single 1 1 (1 : ℚ), by simp⟩
  have hh : h ≠ 0 := ht.h_ne_zero
  rcases hS.eq_bot_or_eq_top (LieHom.snd ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (SpecialLinear.sl (Fin 2) ℚ)).ker with hbot | htop
  · have hmem : (h, (0 : SpecialLinear.sl (Fin 2) ℚ)) ∈
        (LieHom.snd ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ)).ker := by
      simp
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hh (congrArg Prod.fst hmem)
  · have hmem : ((0 : SpecialLinear.sl (Fin 2) ℚ), h) ∈
        (LieHom.snd ℚ (SpecialLinear.sl (Fin 2) ℚ) (SpecialLinear.sl (Fin 2) ℚ)).ker := by
      rw [htop]; exact LieSubmodule.mem_top _
    simp only [LieHom.mem_ker, LieHom.snd_apply] at hmem
    exact hh hmem

private theorem isAtom_ker_snd_of_isSimple {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [IsSimple R L₁] :
    IsAtom (LieHom.snd R L₁ L₂).ker := by
  have _ : Nontrivial L₁ := IsSimple.nontrivial R L₁
  refine ⟨fun hbot ↦ ?_, fun J hJ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : L₁)
    have hmem : (x, (0 : L₂)) ∈ (LieHom.snd R L₁ L₂).ker := by simp
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hx (congrArg Prod.fst hmem)
  · have hcomap : J.comap (LieHom.inl R L₁ L₂) = ⊥ ∨ J.comap (LieHom.inl R L₁ L₂) = ⊤ :=
      IsSimple.eq_bot_or_eq_top _
    rcases hcomap with hbot | htop
    · rw [eq_bot_iff]
      intro p hp
      have hp2 : p.2 = 0 := by
        have hpker := hJ.le hp
        simpa [LieHom.mem_ker] using hpker
      have hp1 : p.1 ∈ J.comap (LieHom.inl R L₁ L₂) := by
        rw [LieIdeal.mem_comap, LieHom.inl_apply]
        exact (Prod.ext rfl hp2.symm : (p.1, (0 : L₂)) = p) ▸ hp
      rw [hbot, LieSubmodule.mem_bot] at hp1
      exact Prod.ext hp1 hp2
    · exfalso
      refine hJ.ne (le_antisymm hJ.le fun p hp ↦ ?_)
      have hp2 : p.2 = 0 := by simpa [LieHom.mem_ker] using hp
      have hp1 : p.1 ∈ J.comap (LieHom.inl R L₁ L₂) := by rw [htop]; exact LieSubmodule.mem_top _
      rw [LieIdeal.mem_comap, LieHom.inl_apply] at hp1
      exact (Prod.ext rfl hp2.symm : (p.1, (0 : L₂)) = p) ▸ hp1

private theorem isAtom_ker_fst_of_isSimple {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [IsSimple R L₂] :
    IsAtom (LieHom.fst R L₁ L₂).ker := by
  have _ : Nontrivial L₂ := IsSimple.nontrivial R L₂
  refine ⟨fun hbot ↦ ?_, fun J hJ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := exists_ne (0 : L₂)
    have hmem : ((0 : L₁), y) ∈ (LieHom.fst R L₁ L₂).ker := by simp
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hy (congrArg Prod.snd hmem)
  · have hcomap : J.comap (LieHom.inr R L₁ L₂) = ⊥ ∨ J.comap (LieHom.inr R L₁ L₂) = ⊤ :=
      IsSimple.eq_bot_or_eq_top _
    rcases hcomap with hbot | htop
    · rw [eq_bot_iff]
      intro p hp
      have hp1 : p.1 = 0 := by
        have hpker := hJ.le hp
        simpa [LieHom.mem_ker] using hpker
      have hp2 : p.2 ∈ J.comap (LieHom.inr R L₁ L₂) := by
        rw [LieIdeal.mem_comap, LieHom.inr_apply]
        exact (Prod.ext hp1.symm rfl : ((0 : L₁), p.2) = p) ▸ hp
      rw [hbot, LieSubmodule.mem_bot] at hp2
      exact Prod.ext hp1 hp2
    · exfalso
      refine hJ.ne (le_antisymm hJ.le fun p hp ↦ ?_)
      have hp1 : p.1 = 0 := by simpa [LieHom.mem_ker] using hp
      have hp2 : p.2 ∈ J.comap (LieHom.inr R L₁ L₂) := by rw [htop]; exact LieSubmodule.mem_top _
      rw [LieIdeal.mem_comap, LieHom.inr_apply] at hp2
      exact (Prod.ext hp1.symm rfl : ((0 : L₁), p.2) = p) ▸ hp2

/-- The semisimple Lie algebra `sl₂(ℚ) × sl₂(ℚ)` has exactly two simple ideals. -/
theorem card_simpleIdeals_sl_fin_two_prod :
    Nat.card {I : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) //
      IsAtom I} = 2 := by
  classical
  let L := SpecialLinear.sl (Fin 2) ℚ
  let _ : IsSimple ℚ L := isSimple_sl_fin_two
  have _ : Nontrivial L := IsSimple.nontrivial ℚ L
  let I₁ : LieIdeal ℚ (L × L) := (LieHom.snd ℚ L L).ker
  let I₂ : LieIdeal ℚ (L × L) := (LieHom.fst ℚ L L).ker
  have hI₁ : IsAtom I₁ := isAtom_ker_snd_of_isSimple
  have hI₂ : IsAtom I₂ := isAtom_ker_fst_of_isSimple
  have hne : I₁ ≠ I₂ := by
    intro heq
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    have hmem : (x, (0 : L)) ∈ I₂ := heq ▸ (by simp [I₁] : (x, (0 : L)) ∈ I₁)
    simp only [I₂, LieHom.mem_ker, LieHom.fst_apply] at hmem
    exact hx hmem
  have hmem_pair (J : LieIdeal ℚ (L × L)) (hJ : IsAtom J) : J = I₁ ∨ J = I₂ := by
    by_contra! hnot
    have hbot : J = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      have hcomm (q : L × L) : ⁅p, q⁆ = 0 := by
        have h1 : ⁅p, (q.1, (0 : L))⁆ = 0 :=
          LieIdeal.lie_eq_zero_of_isAtom_ne hJ hI₁ hnot.1 hp (by simp [I₁])
        have h2 : ⁅p, ((0 : L), q.2)⁆ = 0 :=
          LieIdeal.lie_eq_zero_of_isAtom_ne hJ hI₂ hnot.2 hp (by simp [I₂])
        have hq : (q.1, (0 : L)) + ((0 : L), q.2) = q := by rw [Prod.mk_add_mk, add_zero, zero_add]
        rw [← hq, lie_add, h1, h2, add_zero]
      have hp1 : p.1 ∈ center ℚ L := (LieModule.mem_maxTrivSubmodule ℚ L L p.1).mpr fun x ↦ by
        have h := congrArg Prod.fst (hcomm (x, 0))
        rw [← lie_skew]
        simpa using congrArg Neg.neg h
      have hp2 : p.2 ∈ center ℚ L := (LieModule.mem_maxTrivSubmodule ℚ L L p.2).mpr fun y ↦ by
        have h := congrArg Prod.snd (hcomm (0, y))
        rw [← lie_skew]
        simpa using congrArg Neg.neg h
      rw [center_eq_bot, LieSubmodule.mem_bot] at hp1 hp2
      exact Prod.ext hp1 hp2
    exact hJ.1 hbot
  let e : Bool ≃ {I : LieIdeal ℚ (L × L) // IsAtom I} :=
    { toFun := fun b ↦ if b then ⟨I₁, hI₁⟩ else ⟨I₂, hI₂⟩
      invFun := fun I ↦ decide (I.val = I₁)
      left_inv := fun b ↦ by cases b <;> simp [hne.symm]
      right_inv := fun I ↦ by
        rcases hmem_pair I.val I.property with h1 | h2
        · apply Subtype.ext; simp [h1]
        · apply Subtype.ext; simp [h2, hne.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Sharpness witness: `gl₂(ℚ)` is finite-dimensional and reductive over `ℚ`, yet not semisimple
(since its scalar matrices form a nonzero abelian ideal). -/
theorem not_isSemisimple_gl_fin_two :
    ¬ IsSemisimple ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hss
  have htriv : HasTrivialRadical ℚ (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance
  have hbot : center ℚ (Matrix (Fin 2) (Fin 2) ℚ) = ⊥ := center_eq_bot _ _
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ center ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro A
    simp [LieRing.of_associative_ring_bracket]
  rw [hbot, LieSubmodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Sharpness witness: `gl₂(ℚ)` is not Killing over `ℚ`. -/
theorem not_isKilling_gl_fin_two :
    ¬ IsKilling ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [isKilling_iff_isSemisimple]
  exact not_isSemisimple_gl_fin_two

end Witnesses

end LieAlgebra
