module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.ZMod.MulCastHom

import PaperLib.LinearAlgebra.SymplecticGroup.Card
import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Prime-Power and Chinese Remainder Cardinality of Symplectic Groups over `ZMod d`

This module develops functoriality of `Matrix.symplecticGroup l R` in the commutative base ring
`R`, proves Hensel-type surjectivity of the reduction map
`Matrix.symplecticGroup l (ZMod (p ^ (m + 1))) →* Matrix.symplecticGroup l (ZMod (p ^ m))`
for every `p : ℕ` and `1 ≤ m` (in particular every prime `p`, including `p = 2`), identifies its
congruence kernel for prime `p` with triples `(X, Y, Z)` of `l × l` matrices over `ZMod p` with
`Y, Z` symmetric, and computes `Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d))` for all
`d ≠ 0` via the Chinese Remainder Theorem.

## Main declarations

- `Matrix.SymplecticGroup.mapHom`, `Matrix.SymplecticGroup.mapHom_def`,
  `Matrix.SymplecticGroup.coe_mapHom`, `Matrix.SymplecticGroup.mapHom_id`,
  `Matrix.SymplecticGroup.mapHom_comp`:
  functoriality of `Matrix.symplecticGroup l` along ring homomorphisms.
- `Matrix.SymplecticGroup.mapEquiv`, `Matrix.SymplecticGroup.mapEquiv_def`,
  `Matrix.SymplecticGroup.coe_mapEquiv`, `Matrix.SymplecticGroup.coe_mapEquiv_symm`,
  `Matrix.SymplecticGroup.piEquiv`, `Matrix.SymplecticGroup.piEquiv_def`,
  `Matrix.SymplecticGroup.coe_piEquiv`, `Matrix.SymplecticGroup.coe_piEquiv_symm`,
  `Matrix.SymplecticGroup.zmodEquivPiPrimePow`, `Matrix.SymplecticGroup.zmodEquivPiPrimePow_def`,
  `Matrix.SymplecticGroup.zmodEquivPiPrimePow_apply`,
  `Matrix.SymplecticGroup.coe_zmodEquivPiPrimePow`:
  ring-equivalence transfer, product compatibility, and the Chinese Remainder Theorem product
  decomposition for `Matrix.symplecticGroup l (ZMod d)`.
- `Matrix.SymplecticGroup.mapHom_zmodCastHom_surjective`:
  Hensel-type surjectivity of reduction modulo `p ^ m` from `ZMod (p ^ (m + 1))` for all `p` and
  `1 ≤ m`.
- `Matrix.SymplecticGroup.kerMapHomZModCastHomEquiv`,
  `Matrix.SymplecticGroup.coe_kerMapHomZModCastHomEquiv_symm`,
  `Matrix.SymplecticGroup.natCard_ker_mapHom_zmodCastHom`:
  block parametrization and exact cardinality `p ^ (2 * |l| ^ 2 + |l|)` of the congruence kernel.
- `Matrix.SymplecticGroup.natCard_zmod_prime_pow`,
  `Matrix.SymplecticGroup.natCard_zmod_prime_pow_pos`,
  `Matrix.SymplecticGroup.natCard_zmod_eq_prod_primeFactors`,
  `Matrix.SymplecticGroup.natCard_zmod`, `Matrix.SymplecticGroup.natCard_zmod_pos`,
  `Matrix.SymplecticGroup.natCard_zmod_four_one`, `Matrix.SymplecticGroup.natCard_zmod_six_one`:
  closed-form orders over `ZMod (p ^ m)` and `ZMod d` (`d ≠ 0`), positivity, and concrete
  evaluations over `ZMod 4` and `ZMod 6`.

## References

* Tanmay Singal, Che Chiang, Eugene Hsu, Eunsang Kim, Hsi-Sheng Goan, et al., *Counting
  stabiliser codes for arbitrary dimension*, arXiv:2209.01449 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

/-! ### Part 1: Functoriality, Products, and CRT Decomposition -/

section Functoriality

/-- Induced group homomorphism `Matrix.symplecticGroup l R →* Matrix.symplecticGroup l S` from
a commutative ring homomorphism `f : R →+* S` acting entrywise. -/
def mapHom {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : Matrix.symplecticGroup l R →* Matrix.symplecticGroup l S where
  toFun A := ⟨(A : Matrix (l ⊕ l) (l ⊕ l) R).map f, _root_.SymplecticGroup.map_mem A.property f⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by simp [Matrix.map_mul])

/-- Definitional unfolding of `mapHom`. -/
theorem mapHom_def {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix.symplecticGroup l R) :
    mapHom (l := l) f A =
      ⟨(A : Matrix (l ⊕ l) (l ⊕ l) R).map f, _root_.SymplecticGroup.map_mem A.property f⟩ := by
  rfl

/-- Matrix-entry evaluation of `mapHom`. -/
@[simp]
theorem coe_mapHom {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix.symplecticGroup l R) :
    ((mapHom (l := l) f A : Matrix.symplecticGroup l S) : Matrix (l ⊕ l) (l ⊕ l) S) =
      (A : Matrix (l ⊕ l) (l ⊕ l) R).map f := by
  rfl

/-- Functoriality of `mapHom` on the identity ring homomorphism. -/
@[simp]
theorem mapHom_id (l : Type*) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R] :
    mapHom (l := l) (RingHom.id R) = MonoidHom.id (Matrix.symplecticGroup l R) := by
  ext A i j
  simp

/-- Functoriality of `mapHom` with respect to composition of ring homomorphisms. -/
@[simp]
theorem mapHom_comp {l : Type*} [Fintype l] [DecidableEq l] {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] (g : S →+* T) (f : R →+* S) :
    mapHom (l := l) (g.comp f) = (mapHom (l := l) g).comp (mapHom (l := l) f) := by
  ext A i j
  simp

/-- Induced group isomorphism `Matrix.symplecticGroup l R ≃* Matrix.symplecticGroup l S` from a
ring isomorphism `e : R ≃+* S`. -/
def mapEquiv {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Matrix.symplecticGroup l R ≃* Matrix.symplecticGroup l S where
  toFun := mapHom (l := l) e.toRingHom
  invFun := mapHom (l := l) e.symm.toRingHom
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  map_mul' := (mapHom (l := l) e.toRingHom).map_mul

/-- Definitional unfolding of `mapEquiv`. -/
theorem mapEquiv_def {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S) (A : Matrix.symplecticGroup l R) :
    mapEquiv (l := l) e A = mapHom (l := l) e.toRingHom A := by
  rfl

/-- Matrix-entry evaluation of `mapEquiv`. -/
@[simp]
theorem coe_mapEquiv {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S) (A : Matrix.symplecticGroup l R) :
    ((mapEquiv (l := l) e A : Matrix.symplecticGroup l S) : Matrix (l ⊕ l) (l ⊕ l) S) =
      (A : Matrix (l ⊕ l) (l ⊕ l) R).map e := by
  rfl

/-- Matrix-entry evaluation of `(mapEquiv e).symm`. -/
@[simp]
theorem coe_mapEquiv_symm {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S) (B : Matrix.symplecticGroup l S) :
    (((mapEquiv (l := l) e).symm B : Matrix.symplecticGroup l R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      (B : Matrix (l ⊕ l) (l ⊕ l) S).map e.symm := by
  rfl

/-- Compatibility of `Matrix.symplecticGroup l` with arbitrary products of commutative rings. -/
def piEquiv {l ι : Type*} [Fintype l] [DecidableEq l] (R : ι → Type*) [∀ i, CommRing (R i)] :
    Matrix.symplecticGroup l (∀ i, R i) ≃* ∀ i, Matrix.symplecticGroup l (R i) where
  toFun A i := mapHom (l := l) (Pi.evalRingHom R i) A
  invFun B :=
    ⟨Matrix.of fun x y i ↦ (B i : Matrix (l ⊕ l) (l ⊕ l) (R i)) x y, by
      rw [_root_.SymplecticGroup.mem_iff]
      ext x y i
      let M : Matrix (l ⊕ l) (l ⊕ l) (∀ j, R j) :=
        Matrix.of fun a b j ↦ (B j : Matrix (l ⊕ l) (l ⊕ l) (R j)) a b
      have hM : M.map (Pi.evalRingHom R i) = (B i : Matrix (l ⊕ l) (l ⊕ l) (R i)) := rfl
      change ((Pi.evalRingHom R i).mapMatrix (M * Matrix.J l (∀ j, R j) * Mᵀ)) x y =
        ((Pi.evalRingHom R i).mapMatrix (Matrix.J l (∀ j, R j))) x y
      rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, Matrix.transpose_map, Matrix.map_J, hM,
        _root_.SymplecticGroup.mem_iff.mp (B i).property]⟩
  left_inv A := by ext x y i; rfl
  right_inv B := by ext i x y; rfl
  map_mul' _ _ := by ext i x y; simp

/-- Definitional unfolding of `piEquiv`. -/
theorem piEquiv_def {l ι : Type*} [Fintype l] [DecidableEq l] (R : ι → Type*)
    [∀ i, CommRing (R i)] (A : Matrix.symplecticGroup l (∀ i, R i)) (i : ι) :
    piEquiv (l := l) R A i = mapHom (l := l) (Pi.evalRingHom R i) A := by
  rfl

/-- Matrix-entry evaluation of `piEquiv` at coordinate `i`. -/
@[simp]
theorem coe_piEquiv {l ι : Type*} [Fintype l] [DecidableEq l] (R : ι → Type*)
    [∀ i, CommRing (R i)] (A : Matrix.symplecticGroup l (∀ i, R i)) (i : ι) :
    ((piEquiv (l := l) R A i : Matrix.symplecticGroup l (R i)) :
      Matrix (l ⊕ l) (l ⊕ l) (R i)) =
      (A : Matrix (l ⊕ l) (l ⊕ l) (∀ j, R j)).map (Pi.evalRingHom R i) := by
  rfl

/-- Matrix-entry evaluation of `(piEquiv R).symm`. -/
@[simp]
theorem coe_piEquiv_symm {l ι : Type*} [Fintype l] [DecidableEq l] (R : ι → Type*)
    [∀ i, CommRing (R i)] (B : ∀ i, Matrix.symplecticGroup l (R i)) :
    (((piEquiv (l := l) R).symm B : Matrix.symplecticGroup l (∀ i, R i)) :
      Matrix (l ⊕ l) (l ⊕ l) (∀ i, R i)) =
      Matrix.of fun x y i ↦ (B i : Matrix (l ⊕ l) (l ⊕ l) (R i)) x y := by
  rfl

/-- Chinese Remainder Theorem decomposition of `Matrix.symplecticGroup l (ZMod d)` as a product
over the prime-power factors `p ^ d.factorization p` for `d ≠ 0`. -/
noncomputable def zmodEquivPiPrimePow {l : Type*} [Fintype l] [DecidableEq l] {d : ℕ}
    (hd : d ≠ 0) :
    Matrix.symplecticGroup l (ZMod d) ≃*
      ∀ p : d.primeFactors, Matrix.symplecticGroup l (ZMod ((p : ℕ) ^ d.factorization p)) :=
  (mapEquiv (l := l) (ZMod.equivPi d hd)).trans
    (piEquiv (l := l) fun p : d.primeFactors ↦ ZMod ((p : ℕ) ^ d.factorization p))

/-- Definitional unfolding of `zmodEquivPiPrimePow`. -/
theorem zmodEquivPiPrimePow_def {l : Type*} [Fintype l] [DecidableEq l] {d : ℕ} (hd : d ≠ 0) :
    zmodEquivPiPrimePow (l := l) hd =
      (mapEquiv (l := l) (ZMod.equivPi d hd)).trans
        (piEquiv (l := l) fun p : d.primeFactors ↦ ZMod ((p : ℕ) ^ d.factorization p)) := by
  rfl

/-- The `p`-th component of `zmodEquivPiPrimePow` is reduction modulo `p ^ d.factorization p`. -/
@[simp]
theorem zmodEquivPiPrimePow_apply {l : Type*} [Fintype l] [DecidableEq l] {d : ℕ} (hd : d ≠ 0)
    (A : Matrix.symplecticGroup l (ZMod d)) (p : d.primeFactors) :
    zmodEquivPiPrimePow (l := l) hd A p =
      mapHom (l := l) (ZMod.castHom (Nat.ordProj_dvd d p)
        (ZMod ((p : ℕ) ^ d.factorization p))) A := by
  ext x y
  simp [zmodEquivPiPrimePow_def, ZMod.equivPi_apply]

/-- Matrix-entry evaluation of `zmodEquivPiPrimePow`. -/
theorem coe_zmodEquivPiPrimePow {l : Type*} [Fintype l] [DecidableEq l] {d : ℕ} (hd : d ≠ 0)
    (A : Matrix.symplecticGroup l (ZMod d)) (p : d.primeFactors) :
    ((zmodEquivPiPrimePow (l := l) hd A p :
        Matrix.symplecticGroup l (ZMod ((p : ℕ) ^ d.factorization p))) :
      Matrix (l ⊕ l) (l ⊕ l) (ZMod ((p : ℕ) ^ d.factorization p))) =
      (A : Matrix (l ⊕ l) (l ⊕ l) (ZMod d)).map
        (ZMod.castHom (Nat.ordProj_dvd d p) (ZMod ((p : ℕ) ^ d.factorization p))) := by
  simp

end Functoriality

/-! ### Part 2: Hensel Lifting and Congruence Kernel over `ZMod (p ^ m)` -/

section Hensel

private lemma ker_zmodCastHom_sq_eq_bot {p m : ℕ} (hm : 1 ≤ m) :
    RingHom.ker (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) ^ 2 = ⊥ := by
  have hmul : p * p ^ m = p ^ (m + 1) := (pow_succ' p m).symm
  have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
  simpa using ZMod.ker_castHom_sq_eq_bot (m := p) (n := p ^ (m + 1)) (k := p ^ m) (h := hmul) hdvd

/-- **Hensel surjectivity for symplectic matrices over prime powers**: for every `p : ℕ` (in
particular every prime `p`, including `p = 2`) and every `m ≥ 1`, entrywise reduction modulo
`p ^ m` from `ZMod (p ^ (m + 1))` is surjective on `Matrix.symplecticGroup l`. -/
theorem mapHom_zmodCastHom_surjective (l : Type*) [Fintype l] [DecidableEq l] {p m : ℕ}
    (hm : 1 ≤ m) :
    Function.Surjective
      (mapHom (l := l) (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))) := by
  let f : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  intro B
  choose lift hlift using fun i j ↦
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ m))
      ((B : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ m))) i j)
  let M : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1))) := Matrix.of lift
  have hM_map : M.map f = (B : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ m))) := by
    ext i j; exact hlift i j
  let E : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1))) :=
    M * Matrix.J l (ZMod (p ^ (m + 1))) * Mᵀ - Matrix.J l (ZMod (p ^ (m + 1)))
  have hE_map : E.map f = 0 := by
    change f.mapMatrix E = 0
    dsimp [E]
    rw [map_sub, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.transpose_map, Matrix.map_J, hM_map,
      _root_.SymplecticGroup.mem_iff.mp B.property, sub_self]
  have hE_mem : ∀ i j, E i j ∈ RingHom.ker f :=
    Matrix.forall_mem_ker_iff_map_eq_zero.mpr hE_map
  obtain ⟨X, hX_mem, hX_eq⟩ := Matrix.exists_entries_mem_add_mul_J_add_J_mul_transpose_eq_zero
    (RingHom.ker f) E hE_mem (Matrix.transpose_mul_J_mul_transpose_sub_J M)
    (Matrix.mul_J_mul_transpose_sub_J_apply_self M)
  have hmem : (1 + X) * M ∈ Matrix.symplecticGroup l (ZMod (p ^ (m + 1))) :=
    Matrix.one_add_mul_mem_symplecticGroup (ker_zmodCastHom_sq_eq_bot hm) rfl hX_mem hX_eq
  refine ⟨⟨(1 + X) * M, hmem⟩, Subtype.ext ?_⟩
  have hX_map : X.map f = 0 := Matrix.forall_mem_ker_iff_map_eq_zero.mp hX_mem
  change f.mapMatrix ((1 + X) * M) = (B : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ m)))
  rw [map_mul, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hX_map, hM_map,
    add_zero, one_mul]

private lemma ker_mapHom_zmodCastHom_mem_iff {l : Type*} [Fintype l] [DecidableEq l] {p m : ℕ}
    (hm : 1 ≤ m) (A : Matrix.symplecticGroup l (ZMod (p ^ (m + 1)))) :
    A ∈ (mapHom (l := l)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker ↔
      (∀ i j, ((A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1) i j ∈
        RingHom.ker (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))) ∧
      ((A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1) *
        Matrix.J l (ZMod (p ^ (m + 1))) +
        Matrix.J l (ZMod (p ^ (m + 1))) *
        ((A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1)ᵀ = 0 := by
  let f : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let K : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1))) :=
    (A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1
  have hI : RingHom.ker f ^ 2 = ⊥ := ker_zmodCastHom_sq_eq_bot hm
  constructor
  · intro hA
    have hmap : (A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))).map f = 1 :=
      congrArg Subtype.val hA
    have hK_map : K.map f = 0 := by
      change f.mapMatrix K = 0
      dsimp [K]
      rw [map_sub, map_one, RingHom.mapMatrix_apply, hmap, sub_self]
    have hK_mem : ∀ i j, K i j ∈ RingHom.ker f :=
      Matrix.forall_mem_ker_iff_map_eq_zero.mpr hK_map
    have hKt_mem : ∀ i j, Kᵀ i j ∈ RingHom.ker f := fun i j ↦ hK_mem j i
    have hKJ_mem : ∀ i j, (K * Matrix.J l (ZMod (p ^ (m + 1)))) i j ∈ RingHom.ker f := fun i j ↦ by
      simpa using Matrix.mul_mul_apply_mem hK_mem 1 (Matrix.J l (ZMod (p ^ (m + 1)))) i j
    have hKJKt : K * Matrix.J l (ZMod (p ^ (m + 1))) * Kᵀ = 0 :=
      Matrix.mul_eq_zero_of_mul_eq_bot (by rwa [← sq]) hKJ_mem hKt_mem
    have hsymp : (1 + K) * Matrix.J l (ZMod (p ^ (m + 1))) * (1 + K)ᵀ =
        Matrix.J l (ZMod (p ^ (m + 1))) := by
      have h1K : 1 + K = (A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) := by simp [K]
      rw [h1K]
      exact _root_.SymplecticGroup.mem_iff.mp A.property
    have hexp : (1 + K) * Matrix.J l (ZMod (p ^ (m + 1))) * (1 + K)ᵀ =
        Matrix.J l (ZMod (p ^ (m + 1))) +
          (K * Matrix.J l (ZMod (p ^ (m + 1))) +
            Matrix.J l (ZMod (p ^ (m + 1))) * Kᵀ) +
          K * Matrix.J l (ZMod (p ^ (m + 1))) * Kᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
      noncomm_ring
    rw [hexp, hKJKt, add_zero] at hsymp
    exact ⟨hK_mem, add_eq_left.mp hsymp⟩
  · rintro ⟨hK_mem, _⟩
    have hK_map : K.map f = 0 := Matrix.forall_mem_ker_iff_map_eq_zero.mp hK_mem
    apply Subtype.ext
    change f.mapMatrix (A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) = 1
    have hA_eq : (A : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) = 1 + K := by simp [K]
    rw [hA_eq, map_add, map_one, RingHom.mapMatrix_apply, hK_map, add_zero]

private lemma linearized_fromBlocks_eq_zero_iff {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] (A₁ B₁ C₁ D₁ : Matrix l l R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ * Matrix.J l R +
      Matrix.J l R * (Matrix.fromBlocks A₁ B₁ C₁ D₁)ᵀ = 0 ↔
      B₁.IsSymm ∧ C₁.IsSymm ∧ D₁ = -A₁ᵀ := by
  have hmul : Matrix.fromBlocks A₁ B₁ C₁ D₁ * Matrix.J l R +
      Matrix.J l R * (Matrix.fromBlocks A₁ B₁ C₁ D₁)ᵀ =
      Matrix.fromBlocks (B₁ - B₁ᵀ) (-A₁ - D₁ᵀ) (D₁ + A₁ᵀ) (-C₁ + C₁ᵀ) := by
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, zero_add, add_zero]
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm]
  rw [hmul, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hB, _, hDA, hC⟩
    exact ⟨(sub_eq_zero.mp hB).symm, (neg_add_eq_zero.mp hC).symm, eq_neg_of_add_eq_zero_left hDA⟩
  · rintro ⟨hB, hC, rfl⟩
    refine ⟨by rw [hB.eq, sub_self], by simp, by simp, by rw [hC.eq, neg_add_cancel]⟩

private lemma kerInv_mem_and_lin {l : Type*} [Fintype l] [DecidableEq l] {p : ℕ} (m : ℕ)
    (T : Matrix l l (ZMod p) ×
      { Y : Matrix l l (ZMod p) // Y.IsSymm } ×
      { Z : Matrix l l (ZMod p) // Z.IsSymm }) :
    let f := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
    let ψ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
    let K := (Matrix.fromBlocks T.1 T.2.1.val T.2.2.val (-T.1ᵀ)).map ψ
    (∀ i j, K i j ∈ RingHom.ker f) ∧
      K * Matrix.J l (ZMod (p ^ (m + 1))) + Matrix.J l (ZMod (p ^ (m + 1))) * Kᵀ = 0 := by
  intro f ψ K
  have hexact : Function.Exact ψ f := ZMod.exact_mulCastHom_castHom (p ^ m) (pow_succ' p m).symm
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rw [RingHom.mem_ker]
    exact (hexact (K i j)).mpr ⟨Matrix.fromBlocks T.1 T.2.1.val T.2.2.val (-T.1ᵀ) i j, rfl⟩
  · have hK_blocks : K = Matrix.fromBlocks (T.1.map ψ) (T.2.1.val.map ψ) (T.2.2.val.map ψ)
        ((-T.1ᵀ).map ψ) := by ext (i | i) (j | j) <;> rfl
    rw [hK_blocks, linearized_fromBlocks_eq_zero_iff]
    refine ⟨T.2.1.property.map ψ, T.2.2.property.map ψ, ?_⟩
    ext i j
    simp [map_neg]

private noncomputable def kerInvMap (l : Type*) [Fintype l] [DecidableEq l] {p m : ℕ}
    (hm : 1 ≤ m)
    (T : Matrix l l (ZMod p) ×
      { Y : Matrix l l (ZMod p) // Y.IsSymm } ×
      { Z : Matrix l l (ZMod p) // Z.IsSymm }) :
    (mapHom (l := l) (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker :=
  ⟨⟨1 + (Matrix.fromBlocks T.1 T.2.1.val T.2.2.val (-T.1ᵀ)).map
      (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm), by
    have hI : RingHom.ker (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) ^ 2 = ⊥ :=
      ker_zmodCastHom_sq_eq_bot hm
    have hKL := kerInv_mem_and_lin m T
    simpa using Matrix.one_add_mul_mem_symplecticGroup hI
      (M := 1) (E := 0) (by simp) hKL.1 (by simpa using hKL.2)⟩, by
    rw [ker_mapHom_zmodCastHom_mem_iff hm]
    have hKL := kerInv_mem_and_lin m T
    refine ⟨fun i j ↦ ?_, ?_⟩
    · dsimp only; rw [add_sub_cancel_left]; exact hKL.1 i j
    · dsimp only; rw [add_sub_cancel_left]; exact hKL.2⟩

private noncomputable def kerLiftMatrix (l : Type*) [Fintype l] [DecidableEq l] {p m : ℕ}
    (hm : 1 ≤ m)
    (A : (mapHom (l := l)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker) :
    Matrix (l ⊕ l) (l ⊕ l) (ZMod p) :=
  let f := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let ψ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
  let hexact : Function.Exact ψ f := ZMod.exact_mulCastHom_castHom (p ^ m) (pow_succ' p m).symm
  let hA := (ker_mapHom_zmodCastHom_mem_iff hm A.val).mp A.property
  Matrix.of fun i j ↦
    Classical.choose ((hexact (((A.val : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1) i j)).mp
      (RingHom.mem_ker.mp (hA.1 i j)))

private lemma kerLiftMatrix_map {l : Type*} [Fintype l] [DecidableEq l] {p m : ℕ}
    (hm : 1 ≤ m)
    (A : (mapHom (l := l)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker) :
    (kerLiftMatrix l hm A).map (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) =
      (A.val : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1 := by
  ext i j
  let f := ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let ψ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
  let hexact : Function.Exact ψ f := ZMod.exact_mulCastHom_castHom (p ^ m) (pow_succ' p m).symm
  let hA := (ker_mapHom_zmodCastHom_mem_iff hm A.val).mp A.property
  dsimp only [Matrix.map_apply, kerLiftMatrix, Matrix.of_apply]
  exact Classical.choose_spec
    ((hexact (((A.val : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1) i j)).mp
      (RingHom.mem_ker.mp (hA.1 i j)))

private lemma kerLiftMatrix_blocks {l : Type*} [Fintype l] [DecidableEq l] {p m : ℕ}
    [Fact p.Prime] (hm : 1 ≤ m)
    (A : (mapHom (l := l)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker) :
    (kerLiftMatrix l hm A).toBlocks₁₂.IsSymm ∧
      (kerLiftMatrix l hm A).toBlocks₂₁.IsSymm ∧
      (kerLiftMatrix l hm A).toBlocks₂₂.map (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) =
        -((kerLiftMatrix l hm A).toBlocks₁₁.map
          (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm))ᵀ := by
  let ψ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
  have hψ_inj : Function.Injective ψ :=
    ZMod.mulCastHom_injective (p ^ m) (pow_succ' p m).symm
      (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  let K₀ := kerLiftMatrix l hm A
  have hA := (ker_mapHom_zmodCastHom_mem_iff hm A.val).mp A.property
  have hblocks :
      Matrix.fromBlocks (K₀.toBlocks₁₁.map ψ) (K₀.toBlocks₁₂.map ψ) (K₀.toBlocks₂₁.map ψ)
        (K₀.toBlocks₂₂.map ψ) * Matrix.J l (ZMod (p ^ (m + 1))) +
        Matrix.J l (ZMod (p ^ (m + 1))) *
        (Matrix.fromBlocks (K₀.toBlocks₁₁.map ψ) (K₀.toBlocks₁₂.map ψ) (K₀.toBlocks₂₁.map ψ)
          (K₀.toBlocks₂₂.map ψ))ᵀ = 0 := by
    have hK_blocks : (A.val : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1 =
        Matrix.fromBlocks (K₀.toBlocks₁₁.map ψ) (K₀.toBlocks₁₂.map ψ) (K₀.toBlocks₂₁.map ψ)
          (K₀.toBlocks₂₂.map ψ) := by
      rw [← kerLiftMatrix_map hm A]; ext (i | i) (j | j) <;> rfl
    rw [← hK_blocks]; exact hA.2
  rw [linearized_fromBlocks_eq_zero_iff] at hblocks
  exact ⟨(Matrix.isSymm_map_iff hψ_inj).mp hblocks.1,
    (Matrix.isSymm_map_iff hψ_inj).mp hblocks.2.1, hblocks.2.2⟩

/-- **Congruence kernel parametrization**: the kernel of reduction modulo `p ^ m` on
`Matrix.symplecticGroup l (ZMod (p ^ (m + 1)))` is in bijection with triples `(X, Y, Z)` of
`l × l` matrices over `ZMod p` where `Y` and `Z` are symmetric, via
`(X, Y, Z) ↦ I + p^m · [[X, Y], [Z, -Xᵀ]]`. -/
noncomputable def kerMapHomZModCastHomEquiv (l : Type*) [Fintype l] [DecidableEq l] {p m : ℕ}
    [Fact p.Prime] (hm : 1 ≤ m) :
    ((mapHom (l := l)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker : Type _) ≃
      Matrix l l (ZMod p) ×
        { Y : Matrix l l (ZMod p) // Y.IsSymm } ×
        { Z : Matrix l l (ZMod p) // Z.IsSymm } where
  toFun A :=
    ((kerLiftMatrix l hm A).toBlocks₁₁,
      ⟨(kerLiftMatrix l hm A).toBlocks₁₂, (kerLiftMatrix_blocks hm A).1⟩,
      ⟨(kerLiftMatrix l hm A).toBlocks₂₁, (kerLiftMatrix_blocks hm A).2.1⟩)
  invFun := kerInvMap l hm
  left_inv A := by
    ext1; apply Subtype.ext
    let ψ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
    let K₀ := kerLiftMatrix l hm A
    have h22 := (kerLiftMatrix_blocks hm A).2.2
    have hmap_eq : (Matrix.fromBlocks K₀.toBlocks₁₁ K₀.toBlocks₁₂ K₀.toBlocks₂₁
        (-K₀.toBlocks₁₁ᵀ)).map ψ =
        (A.val : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) - 1 := by
      rw [← kerLiftMatrix_map hm A]
      ext (i | i) (j | j)
      · rfl
      · rfl
      · rfl
      · have hij := congrFun (congrFun h22 i) j
        change ψ (-K₀.toBlocks₁₁ j i) = ψ (K₀.toBlocks₂₂ i j)
        rw [map_neg]
        exact hij.symm
    change (1 + (Matrix.fromBlocks K₀.toBlocks₁₁ K₀.toBlocks₁₂ K₀.toBlocks₂₁
        (-K₀.toBlocks₁₁ᵀ)).map ψ : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) =
      (A.val : Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1))))
    rw [hmap_eq]; simp
  right_inv := by
    rintro ⟨X, ⟨Y, hY⟩, ⟨Z, hZ⟩⟩
    let ψ := ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm
    have hψ_inj : Function.Injective ψ :=
      ZMod.mulCastHom_injective (p ^ m) (pow_succ' p m).symm
        (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    have hmap : (kerLiftMatrix l hm (kerInvMap l hm (X, ⟨Y, hY⟩, ⟨Z, hZ⟩))).map ψ =
        (Matrix.fromBlocks X Y Z (-Xᵀ)).map ψ := by
      rw [kerLiftMatrix_map]
      change (1 + (Matrix.fromBlocks X Y Z (-Xᵀ)).map ψ) - 1 = _
      exact add_sub_cancel_left 1 _
    ext i j
    · exact hψ_inj (congrFun (congrFun hmap (Sum.inl i)) (Sum.inl j))
    · exact hψ_inj (congrFun (congrFun hmap (Sum.inl i)) (Sum.inr j))
    · exact hψ_inj (congrFun (congrFun hmap (Sum.inr i)) (Sum.inl j))

/-- Matrix-entry formula for `(kerMapHomZModCastHomEquiv l hm).symm`. -/
@[simp]
theorem coe_kerMapHomZModCastHomEquiv_symm (l : Type*) [Fintype l] [DecidableEq l] {p m : ℕ}
    [Fact p.Prime] (hm : 1 ≤ m)
    (T : Matrix l l (ZMod p) ×
      { Y : Matrix l l (ZMod p) // Y.IsSymm } ×
      { Z : Matrix l l (ZMod p) // Z.IsSymm }) :
    (((kerMapHomZModCastHomEquiv l hm).symm T :
        Matrix.symplecticGroup l (ZMod (p ^ (m + 1)))) :
      Matrix (l ⊕ l) (l ⊕ l) (ZMod (p ^ (m + 1)))) =
      1 + (Matrix.fromBlocks T.1 T.2.1.val T.2.2.val (-T.1ᵀ)).map
        (ZMod.mulCastHom (p ^ m) (pow_succ' p m).symm) := by
  rfl

/-- **Cardinality of the prime-power congruence kernel**:
`Nat.card` of `ker(Sp_{2|l|}(ZMod (p ^ (m + 1))) → Sp_{2|l|}(ZMod (p ^ m)))` equals
`p ^ (2 * |l| ^ 2 + |l|)` for every prime `p` and `1 ≤ m`. -/
theorem natCard_ker_mapHom_zmodCastHom (l : Type*) [Fintype l] [DecidableEq l] {p m : ℕ}
    [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (mapHom (l := l)
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).ker =
      p ^ (2 * (Fintype.card l) ^ 2 + Fintype.card l) := by
  rw [Nat.card_congr (kerMapHomZModCastHomEquiv l hm), Nat.card_prod, Nat.card_prod]
  have hmat : Nat.card (Matrix l l (ZMod p)) = p ^ ((Fintype.card l) ^ 2) := by
    rw [Nat.card_congr (Matrix.of.symm : Matrix l l (ZMod p) ≃ (l → l → ZMod p))]
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, ← pow_mul, Nat.card_eq_fintype_card, sq]
  have hsymm : Nat.card { Y : Matrix l l (ZMod p) // Y.IsSymm } =
      p ^ ((Fintype.card l + 1).choose 2) := by
    rw [Matrix.natCard_isSymm, Nat.card_zmod]
  rw [hmat, hsymm, ← pow_add, ← pow_add]
  congr 1
  set n := Fintype.card l
  have hchoose : (n + 1).choose 2 + (n + 1).choose 2 = n ^ 2 + n := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (n + 1) * n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(n + 1) * k, by rw [hk]; ring⟩
      · exact ⟨(k + 1) * n, by rw [hk]; ring⟩
    have hmul : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' heven
    calc
      (n + 1) * n / 2 + (n + 1) * n / 2 = 2 * ((n + 1) * n / 2) := by ring
      _ = (n + 1) * n := hmul
      _ = n ^ 2 + n := by ring
  omega

end Hensel

/-! ### Part 3: Exact Order Formulas over `ZMod (p ^ m)` and `ZMod d` -/

section PrimePowerAndCRTCard

/-- **Order of `Sp_{2n}(ZMod (p ^ m))`**: for every prime `p`, every `m ≥ 1`, and every genus `n`,
`Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ m))) =
  p ^ ((2 * m - 1) * n ^ 2 + (m - 1) * n) * ∏ j ∈ Finset.Icc 1 n, (p ^ (2 * j) - 1)`. -/
theorem natCard_zmod_prime_pow (n p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ m))) =
      p ^ ((2 * m - 1) * n ^ 2 + (m - 1) * n) * ∏ j ∈ Finset.Icc 1 n, (p ^ (2 * j) - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    rw [Nat.card_congr (mapEquiv (l := Fin n) he).toEquiv]
    simpa using natCard_zmod_prime n p
  | succ m hm ih =>
    let φ : Matrix.symplecticGroup (Fin n) (ZMod (p ^ (m + 1))) →*
        Matrix.symplecticGroup (Fin n) (ZMod (p ^ m)) :=
      mapHom (l := Fin n) (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
    have hsurj : Function.Surjective φ := mapHom_zmodCastHom_surjective (Fin n) hm
    have hquot :
        Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ (m + 1))) ⧸ φ.ker) =
          Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ m))) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [hquot, ih, natCard_ker_mapHom_zmodCastHom (Fin n) hm, Fintype.card_fin] at hcard
    rw [hcard]
    have hmul :
        p ^ ((2 * m - 1) * n ^ 2 + (m - 1) * n) *
          (∏ j ∈ Finset.Icc 1 n, (p ^ (2 * j) - 1)) * p ^ (2 * n ^ 2 + n) =
          p ^ (((2 * m - 1) * n ^ 2 + (m - 1) * n) + (2 * n ^ 2 + n)) *
            ∏ j ∈ Finset.Icc 1 n, (p ^ (2 * j) - 1) := by
      rw [mul_right_comm, ← pow_add]
    rw [hmul]
    congr 2
    have hm1 : 2 * m - 1 + 2 = 2 * (m + 1) - 1 := by omega
    have hm2 : m - 1 + 1 = m + 1 - 1 := by omega
    calc
      (2 * m - 1) * n ^ 2 + (m - 1) * n + (2 * n ^ 2 + n)
          = (2 * m - 1 + 2) * n ^ 2 + (m - 1 + 1) * n := by ring
      _ = (2 * (m + 1) - 1) * n ^ 2 + (m + 1 - 1) * n := by rw [hm1, hm2]

/-- For every prime `p`, every `m : ℕ`, and every `n : ℕ`, `Matrix.symplecticGroup (Fin n)
(ZMod (p ^ m))` has strictly positive cardinality. -/
theorem natCard_zmod_prime_pow_pos (n p m : ℕ) [hp : Fact p.Prime] :
    0 < Nat.card (Matrix.symplecticGroup (Fin n) (ZMod (p ^ m))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero]
    have : Unique (Matrix.symplecticGroup (Fin n) (ZMod 1)) :=
      { default := 1
        uniq := fun A ↦ Subtype.ext (Matrix.ext fun i j ↦ Subsingleton.elim _ _) }
    rw [Nat.card_unique]
    exact Nat.zero_lt_one
  · rw [natCard_zmod_prime_pow n p m hm]
    refine mul_pos (pow_pos hp.out.pos _) ?_
    refine Finset.prod_pos fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hlt : 1 < p ^ (2 * j) := one_lt_pow₀ hp.out.one_lt (by omega)
    omega

/-- Chinese Remainder product factorization of `Nat.card (Matrix.symplecticGroup l (ZMod d))`
for any `d ≠ 0`. -/
theorem natCard_zmod_eq_prod_primeFactors (l : Type*) [Fintype l] [DecidableEq l] {d : ℕ}
    (hd : d ≠ 0) :
    Nat.card (Matrix.symplecticGroup l (ZMod d)) =
      ∏ p ∈ d.primeFactors, Nat.card (Matrix.symplecticGroup l (ZMod (p ^ d.factorization p))) := by
  rw [Nat.card_congr (zmodEquivPiPrimePow (l := l) hd).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort d.primeFactors
    fun p ↦ Nat.card (Matrix.symplecticGroup l (ZMod (p ^ d.factorization p)))

/-- **Order of `Sp_{2n}(ZMod d)`**: for every `n : ℕ` and every `d ≠ 0`,
`Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d))` is the product over `p ∈ d.primeFactors` of
the prime-power order at `p ^ d.factorization p`. -/
theorem natCard_zmod (n : ℕ) {d : ℕ} (hd : d ≠ 0) :
    Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d)) =
      ∏ p ∈ d.primeFactors,
        (p ^ ((2 * d.factorization p - 1) * n ^ 2 + (d.factorization p - 1) * n) *
          ∏ j ∈ Finset.Icc 1 n, (p ^ (2 * j) - 1)) := by
  rw [natCard_zmod_eq_prod_primeFactors (Fin n) hd]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hm : 1 ≤ d.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hd
      (Nat.dvd_of_mem_primeFactors hp)
  exact natCard_zmod_prime_pow n p (d.factorization p) hm

/-- For every `n : ℕ` and every `d ≠ 0`, `Matrix.symplecticGroup (Fin n) (ZMod d)` has strictly
positive cardinality. -/
theorem natCard_zmod_pos (n : ℕ) {d : ℕ} (hd : d ≠ 0) :
    0 < Nat.card (Matrix.symplecticGroup (Fin n) (ZMod d)) := by
  rw [natCard_zmod_eq_prod_primeFactors (Fin n) hd]
  refine Finset.prod_pos fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact natCard_zmod_prime_pow_pos n p (d.factorization p)

/-- Concrete prime-power evaluation:
$\lvert \mathrm{Sp}_2(\mathbb{Z}/4\mathbb{Z}) \rvert = 48$. -/
theorem natCard_zmod_four_one :
    Nat.card (Matrix.symplecticGroup (Fin 1) (ZMod 4)) = 48 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using natCard_zmod_prime_pow 1 2 2 (by omega)

/-- Concrete composite evaluation:
$\lvert \mathrm{Sp}_2(\mathbb{Z}/6\mathbb{Z}) \rvert = 144$. -/
theorem natCard_zmod_six_one :
    Nat.card (Matrix.symplecticGroup (Fin 1) (ZMod 6)) = 144 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors]
    rfl
  have hfact : ∀ p, p = 2 ∨ p = 3 → (6 : ℕ).factorization p = 1 := by
    rintro p (rfl | rfl) <;>
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
        add_apply] <;>
      simp [(by decide : Nat.Prime 2).factorization_self,
        (by decide : Nat.Prime 3).factorization_self, Nat.factorization_eq_zero_iff]
  rw [natCard_zmod 1 (d := 6) (by decide), hpf, Finset.prod_pair (by decide),
    hfact 2 (.inl rfl), hfact 3 (.inr rfl)]
  norm_num

end PrimePowerAndCRTCard

end Matrix.SymplecticGroup
