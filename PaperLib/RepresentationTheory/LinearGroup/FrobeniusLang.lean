module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Frobenius

import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Entrywise Frobenius Endomorphisms, Fixed Subgroups, and Lang–Steinberg on $\mathrm{GL}$

This module bridges `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Frobenius`,
`TauCeti.Algebra.CharP.Frobenius.Fixed`, and `TauCeti.GroupTheory.FixedSubgroup` to develop
entrywise $p^n$-power Frobenius endomorphisms `Matrix.GeneralLinearGroup.frobeniusEnd` on
$\mathrm{GL}_\iota(R)$ in exponential characteristic $p$, Frobenius twists of representations,
the fixed subgroup `Matrix.GeneralLinearGroup.frobeniusFixedSubgroup` and its isomorphism with
$\mathrm{GL}_\iota(\mathbb{F}_{p^n})$, unconditional Lang–Steinberg surjectivity for
`Matrix.GeneralLinearGroup.langMap`, and the $\mathbb{F}_{p^n}$-rationality criterion for
Frobenius-twist-similar representations.

## Main declarations

* `Matrix.GeneralLinearGroup.frobeniusEnd`, `MonoidHom.frobeniusTwist`,
  `ContinuousMonoidHom.frobeniusTwist`: entrywise $p^n$-power Frobenius endomorphisms and twists.
* `Matrix.GeneralLinearGroup.frobeniusFixedSubgroup`, `GaloisField.toIsAlgClosedRingHom`,
  `GaloisField.range_ringHom_eq`, `Matrix.GeneralLinearGroup.frobeniusFixedSubgroup_eq_range_map`,
  `Matrix.GeneralLinearGroup.galoisFieldMulEquivFrobeniusFixedSubgroup`,
  `Matrix.GeneralLinearGroup.finite_frobeniusFixedSubgroup`: fixed subgroup via
  `TauCeti.fixedSubgroup` and its identification with $\mathrm{GL}_\iota(\mathbb{F}_{p^n})$.
* `Matrix.GeneralLinearGroup.langMap`, `Matrix.GeneralLinearGroup.langMap_inv_eq_commutatorMap`,
  `Matrix.GeneralLinearGroup.surjective_langMap`,
  `Matrix.GeneralLinearGroup.surjective_commutatorMap_frobeniusEnd`,
  `Matrix.GeneralLinearGroup.exists_inv_mul_frobeniusEnd_eq`: Lang–Steinberg map and surjectivity.
* `MonoidHom.IsFrobeniusTwistConj`,
  `Matrix.GeneralLinearGroup.exists_frobeniusEnd_eq_conj_iff_exists_map_galoisField`,
  `Matrix.GeneralLinearGroup.exists_frobeniusEnd_eq_conj_iff_exists_continuousMonoidHom`:
  Frobenius-twist rationality and rank-$2$ witnesses over $\overline{\mathbb{F}}_2$.

## References

* Thanh Hoai Hoang, *Degeneration of Fermat hypersurfaces in positive characteristic*,
  arXiv:1604.01936 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Matrix.GeneralLinearGroup

/-- The entrywise $p^n$-power Frobenius group endomorphism on `Matrix.GeneralLinearGroup` over a
commutative ring $R$ of exponential characteristic $p$. -/
def frobeniusEnd (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (p : ℕ) [ExpChar R p] (n : ℕ) : GL ι R →* GL ι R := map (iterateFrobenius R p n)

lemma frobeniusEnd_def (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (p : ℕ) [ExpChar R p] (n : ℕ) : frobeniusEnd ι R p n = map (iterateFrobenius R p n) := rfl

@[simp, grind =] lemma val_frobeniusEnd_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (p : ℕ) [ExpChar R p] (n : ℕ) (A : GL ι R) (i j : ι) :
    (frobeniusEnd ι R p n A : Matrix ι ι R) i j = (A : Matrix ι ι R) i j ^ (p ^ n) := rfl

section FrobeniusEndExplicit
variable (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p]

/-- At exponent $0$, `Matrix.GeneralLinearGroup.frobeniusEnd` is the identity homomorphism. -/
@[simp, grind =]
lemma frobeniusEnd_zero : frobeniusEnd ι R p 0 = MonoidHom.id (GL ι R) := by ext; simp

/-- Addition law for `Matrix.GeneralLinearGroup.frobeniusEnd` at exponent $m + n$. -/
lemma frobeniusEnd_add (m n : ℕ) :
    frobeniusEnd ι R p (m + n) = (frobeniusEnd ι R p m).comp (frobeniusEnd ι R p n) := by
  rw [frobeniusEnd, frobeniusEnd, frobeniusEnd, iterateFrobenius_add R p m n, map_comp]
end FrobeniusEndExplicit

section FrobeniusEndPointwise
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p]

/-- Pointwise evaluation of `Matrix.GeneralLinearGroup.frobeniusEnd` at exponent $0$. -/
lemma frobeniusEnd_zero_apply (A : GL ι R) : frobeniusEnd ι R p 0 A = A := by simp

/-- Pointwise composition law for `Matrix.GeneralLinearGroup.frobeniusEnd` at exponent $m + n$. -/
lemma frobeniusEnd_add_apply (m n : ℕ) (A : GL ι R) :
    frobeniusEnd ι R p (m + n) A = frobeniusEnd ι R p m (frobeniusEnd ι R p n A) := by
  rw [frobeniusEnd_add, MonoidHom.comp_apply]

/-- Compatibility of `det` with `Matrix.GeneralLinearGroup.frobeniusEnd`. -/
@[simp, grind =]
lemma det_frobeniusEnd (n : ℕ) (A : GL ι R) : det (frobeniusEnd ι R p n A) = det A ^ (p ^ n) := by
  rw [frobeniusEnd, Matrix.GeneralLinearGroup.map_det]; ext; simp [iterateFrobenius_def]
end FrobeniusEndPointwise

/-- Naturality of `Matrix.GeneralLinearGroup.frobeniusEnd` along $f : R \to S$. -/
lemma map_frobeniusEnd {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (p : ℕ) [ExpChar R p] [ExpChar S p] (n : ℕ) (f : R →+* S) (A : GL ι R) :
    map f (frobeniusEnd ι R p n A) = frobeniusEnd ι S p n (map f A) := by ext; simp [map_pow]

section ContinuousFrobeniusEnd
variable (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p] (n : ℕ)
  [TopologicalSpace (GL ι R)] [DiscreteTopology (GL ι R)]

/-- `frobeniusEnd` packaged as a `ContinuousMonoidHom` under the discrete topology. -/
def continuousFrobeniusEnd : ContinuousMonoidHom (GL ι R) (GL ι R) :=
  ⟨frobeniusEnd ι R p n, continuous_of_discreteTopology⟩

lemma continuousFrobeniusEnd_def :
    continuousFrobeniusEnd ι R p n = ⟨frobeniusEnd ι R p n, continuous_of_discreteTopology⟩ := rfl

@[simp, grind =] lemma coe_continuousFrobeniusEnd :
    (continuousFrobeniusEnd ι R p n : GL ι R →* GL ι R) = frobeniusEnd ι R p n := rfl
end ContinuousFrobeniusEnd

@[simp, grind =]
lemma continuousFrobeniusEnd_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (p : ℕ) [ExpChar R p] (n : ℕ) [TopologicalSpace (GL ι R)] [DiscreteTopology (GL ι R)]
    (A : GL ι R) : continuousFrobeniusEnd ι R p n A = frobeniusEnd ι R p n A := rfl

section ContinuousMap
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
  [TopologicalSpace (GL ι R)] [DiscreteTopology (GL ι R)] [TopologicalSpace (GL ι S)]

/-- Entrywise application of $f : R \to S$ as a `ContinuousMonoidHom` from a discrete `GL`. -/
def continuousMap (f : R →+* S) : ContinuousMonoidHom (GL ι R) (GL ι S) :=
  ⟨map f, continuous_of_discreteTopology⟩

lemma continuousMap_def (f : R →+* S) : continuousMap (ι := ι) f =
    ⟨map f, continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
lemma continuousMap_apply (f : R →+* S) (A : GL ι R) : continuousMap f A = map f A := rfl

@[simp, grind =] lemma coe_continuousMap (f : R →+* S) :
    (continuousMap (ι := ι) f : GL ι R →* GL ι S) = map f := rfl
end ContinuousMap

end Matrix.GeneralLinearGroup

section FrobeniusTwistAlgebraic
variable {G ι R : Type*} [Monoid G] [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p]

/-- The $p^n$-Frobenius twist of $\rho : G \to \mathrm{GL}_\iota(R)$ over a commutative ring $R$
of exponential characteristic $p$. -/
def MonoidHom.frobeniusTwist (n : ℕ) (ρ : G →* GL ι R) : G →* GL ι R :=
  (Matrix.GeneralLinearGroup.frobeniusEnd ι R p n).comp ρ

lemma MonoidHom.frobeniusTwist_def (n : ℕ) (ρ : G →* GL ι R) :
    ρ.frobeniusTwist p n = (Matrix.GeneralLinearGroup.frobeniusEnd ι R p n).comp ρ := rfl

@[simp, grind =] lemma MonoidHom.frobeniusTwist_apply (n : ℕ) (ρ : G →* GL ι R) (g : G) :
    ρ.frobeniusTwist p n g = Matrix.GeneralLinearGroup.frobeniusEnd ι R p n (ρ g) := rfl

/-- At exponent $0$, `MonoidHom.frobeniusTwist` leaves $\rho$ unchanged. -/
@[simp, grind =]
lemma MonoidHom.frobeniusTwist_zero (ρ : G →* GL ι R) : ρ.frobeniusTwist p 0 = ρ := by ext g; simp

/-- Composition law for `MonoidHom.frobeniusTwist` at exponent $m + n$. -/
lemma MonoidHom.frobeniusTwist_add (m n : ℕ) (ρ : G →* GL ι R) :
    ρ.frobeniusTwist p (m + n) = (ρ.frobeniusTwist p n).frobeniusTwist p m := by
  ext g; simp [Matrix.GeneralLinearGroup.frobeniusEnd_add_apply]
end FrobeniusTwistAlgebraic

section FrobeniusTwistContinuous
variable {G ι R : Type*} [Monoid G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [CommRing R]
  (p : ℕ) [ExpChar R p] [TopologicalSpace (GL ι R)] [DiscreteTopology (GL ι R)]

/-- The $p^n$-Frobenius twist of a continuous monoid homomorphism
$\rho : G \to \mathrm{GL}_\iota(R)$ in exponential characteristic $p$ into a discrete target. -/
def ContinuousMonoidHom.frobeniusTwist (n : ℕ) (ρ : ContinuousMonoidHom G (GL ι R)) :
    ContinuousMonoidHom G (GL ι R) :=
  (Matrix.GeneralLinearGroup.continuousFrobeniusEnd ι R p n).comp ρ

lemma ContinuousMonoidHom.frobeniusTwist_def (n : ℕ) (ρ : ContinuousMonoidHom G (GL ι R)) :
    ρ.frobeniusTwist p n = (Matrix.GeneralLinearGroup.continuousFrobeniusEnd ι R p n).comp ρ := rfl

@[simp, grind =]
lemma ContinuousMonoidHom.frobeniusTwist_apply (n : ℕ) (ρ : ContinuousMonoidHom G (GL ι R))
    (g : G) : ρ.frobeniusTwist p n g = Matrix.GeneralLinearGroup.frobeniusEnd ι R p n (ρ g) := rfl

@[simp, grind =]
lemma ContinuousMonoidHom.coe_frobeniusTwist (n : ℕ) (ρ : ContinuousMonoidHom G (GL ι R)) :
    (ρ.frobeniusTwist p n : G →* GL ι R) = (ρ : G →* GL ι R).frobeniusTwist p n := rfl

/-- Underlying `MonoidHom` of `ContinuousMonoidHom.frobeniusTwist`. -/
@[grind =]
lemma ContinuousMonoidHom.toMonoidHom_frobeniusTwist (n : ℕ) (ρ : ContinuousMonoidHom G (GL ι R)) :
    (ρ.frobeniusTwist p n).toMonoidHom = ρ.toMonoidHom.frobeniusTwist p n := rfl

/-- At exponent $0$, `ContinuousMonoidHom.frobeniusTwist` leaves $\rho$ unchanged. -/
@[simp, grind =]
lemma ContinuousMonoidHom.frobeniusTwist_zero (ρ : ContinuousMonoidHom G (GL ι R)) :
    ρ.frobeniusTwist p 0 = ρ := by ext g; simp

/-- Composition law for `ContinuousMonoidHom.frobeniusTwist` at exponent $m + n$. -/
lemma ContinuousMonoidHom.frobeniusTwist_add (m n : ℕ) (ρ : ContinuousMonoidHom G (GL ι R)) :
    ρ.frobeniusTwist p (m + n) = (ρ.frobeniusTwist p n).frobeniusTwist p m := by
  ext g; simp [Matrix.GeneralLinearGroup.frobeniusEnd_add_apply]
end FrobeniusTwistContinuous

namespace Matrix.GeneralLinearGroup

section ExpCharFixed
variable (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p]

/-- The subgroup of `GL` over a commutative ring $R$ of exponential characteristic $p$ fixed by
`frobeniusEnd`, defined via `TauCeti.fixedSubgroup`. -/
def frobeniusFixedSubgroup (n : ℕ) : Subgroup (GL ι R) :=
  TauCeti.fixedSubgroup (frobeniusEnd ι R p n)

lemma frobeniusFixedSubgroup_def (n : ℕ) :
    frobeniusFixedSubgroup ι R p n = TauCeti.fixedSubgroup (frobeniusEnd ι R p n) := rfl

/-- At exponent $0$, `Matrix.GeneralLinearGroup.frobeniusFixedSubgroup` is the full group. -/
@[simp, grind =] lemma frobeniusFixedSubgroup_zero : frobeniusFixedSubgroup ι R p 0 = ⊤ :=
  fixedSubgroup_map_iterateFrobenius_zero p
end ExpCharFixed

section ExpCharFixedImplicit
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p]

@[simp, grind =] lemma mem_frobeniusFixedSubgroup_iff (n : ℕ) {A : GL ι R} :
    A ∈ frobeniusFixedSubgroup ι R p n ↔ frobeniusEnd ι R p n A = A := TauCeti.mem_fixedSubgroup

/-- Membership in `frobeniusFixedSubgroup` is equivalent to every entry lying in
`TauCeti.frobeniusFixedSubring`. -/
lemma mem_frobeniusFixedSubgroup_iff_mem_frobeniusFixedSubring (n : ℕ) {A : GL ι R} :
    A ∈ frobeniusFixedSubgroup ι R p n ↔
      ∀ i j : ι, (A : Matrix ι ι R) i j ∈ TauCeti.frobeniusFixedSubring R p n := by
  rw [mem_frobeniusFixedSubgroup_iff, frobeniusEnd_def, map_iterateFrobenius_eq_self_iff]

/-- Entrywise characterization of membership in `frobeniusFixedSubgroup`. -/
lemma mem_frobeniusFixedSubgroup_iff_forall_entry (n : ℕ) {A : GL ι R} :
    A ∈ frobeniusFixedSubgroup ι R p n ↔
      ∀ i j : ι, (A : Matrix ι ι R) i j ^ (p ^ n) = (A : Matrix ι ι R) i j := by
  simp_rw [mem_frobeniusFixedSubgroup_iff_mem_frobeniusFixedSubring,
    TauCeti.mem_frobeniusFixedSubring]

/-- The Frobenius-fixed general linear subgroups grow along divisibility of the exponent. -/
lemma frobeniusFixedSubgroup_le_of_dvd {m l : ℕ} (hml : m ∣ l) :
    frobeniusFixedSubgroup ι R p m ≤ frobeniusFixedSubgroup ι R p l :=
  fixedSubgroup_map_iterateFrobenius_le_of_dvd p hml
end ExpCharFixedImplicit

end Matrix.GeneralLinearGroup

section GaloisFieldEmbedding

section AlgClosedLift
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (k : Type*) [Field k] [IsAlgClosed k] [CharP k p]

attribute [local instance] ZMod.algebra in
/-- A ring homomorphism from `GaloisField` into any algebraically closed field $k$ of prime
characteristic $p$, constructed via `IsAlgClosed.lift` over `ZMod`. -/
noncomputable def GaloisField.toIsAlgClosedRingHom : GaloisField p n →+* k :=
  (IsAlgClosed.lift (R := ZMod p) (S := GaloisField p n) (M := k)).toRingHom

attribute [local instance] ZMod.algebra in
lemma GaloisField.toIsAlgClosedRingHom_def :
    GaloisField.toIsAlgClosedRingHom p n k =
      (IsAlgClosed.lift (R := ZMod p) (S := GaloisField p n) (M := k)).toRingHom := rfl

attribute [local instance] ZMod.algebra in
@[simp, grind =] lemma GaloisField.toIsAlgClosedRingHom_algebraMap (a : ZMod p) :
    GaloisField.toIsAlgClosedRingHom p n k (algebraMap (ZMod p) (GaloisField p n) a) =
      ZMod.castHom (dvd_refl p) k a :=
  (IsAlgClosed.lift (R := ZMod p) (S := GaloisField p n) (M := k)).commutes a

/-- Existence of a ring embedding of `GaloisField` into any algebraically closed field $k$ of
prime characteristic $p$. -/
theorem GaloisField.nonempty_ringHom_of_isAlgClosed : Nonempty (GaloisField p n →+* k) :=
  ⟨GaloisField.toIsAlgClosedRingHom p n k⟩
end AlgClosedLift

@[simp, grind =] lemma GaloisField.toIsAlgClosedRingHom_inj {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type*} [Field k] [IsAlgClosed k] [CharP k p] {x y : GaloisField p n} :
    GaloisField.toIsAlgClosedRingHom p n k x = GaloisField.toIsAlgClosedRingHom p n k y ↔ x = y :=
  (GaloisField.toIsAlgClosedRingHom p n k).injective.eq_iff

/-- For $n > 0$ and any ring homomorphism $\varphi : \mathbb{F}_{p^n} \to k$ into a field $k$,
the image of $\varphi$ is $\{x \in k \mid x^{p^n} = x\}$. -/
theorem GaloisField.range_ringHom_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    {k : Type*} [Field k] (φ : GaloisField p n →+* k) :
    Set.range φ = {x : k | x ^ (p ^ n) = x} := by
  ext x
  simpa [GaloisField.card p n hn.ne', RingHom.algebraMap_toAlgebra] using
    (@TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
      (GaloisField p n) k _ _ _ _ φ.toAlgebra x).symm

end GaloisFieldEmbedding

namespace Matrix.GeneralLinearGroup

/-- Entrywise application of any ring homomorphism $\varphi : \mathbb{F}_{p^n} \to k$ into a field
$k$ is injective on `Matrix.GeneralLinearGroup`. -/
theorem map_galoisField_injective {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : GaloisField p n →+* k) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := ι) φ) :=
  Matrix.GeneralLinearGroup.map_injective φ.injective

section GaloisFieldIso
variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- For $n > 0$ and $\varphi : \mathbb{F}_{p^n} \to k$, every matrix in the image of `map φ` lies
in `frobeniusFixedSubgroup`. -/
lemma map_mem_frobeniusFixedSubgroup {n : ℕ} (hn : 0 < n) (φ : GaloisField p n →+* k)
    (A₀ : GL ι (GaloisField p n)) : map φ A₀ ∈ frobeniusFixedSubgroup ι k p n := by
  rw [mem_frobeniusFixedSubgroup_iff_forall_entry]
  exact fun i j ↦ (Set.ext_iff.mp (GaloisField.range_ringHom_eq hn φ) _).mp ⟨_, rfl⟩

/-- Over a field $k$ of prime characteristic $p$ ($n > 0$), `frobeniusFixedSubgroup` coincides
with the range of `map φ` along $\varphi : \mathbb{F}_{p^n} \to k$. -/
theorem frobeniusFixedSubgroup_eq_range_map {n : ℕ} (hn : 0 < n) (φ : GaloisField p n →+* k) :
    frobeniusFixedSubgroup ι k p n = (map φ).range := by
  have hrange := GaloisField.range_ringHom_eq hn φ
  ext B; rw [MonoidHom.mem_range]
  refine ⟨fun hB ↦ ?_, fun ⟨A₀, hA₀⟩ ↦ hA₀ ▸ map_mem_frobeniusFixedSubgroup p hn φ A₀⟩
  rw [mem_frobeniusFixedSubgroup_iff_forall_entry] at hB
  choose f hf using fun p_ij : ι × ι ↦ (Set.ext_iff.mp hrange _).mpr (hB p_ij.1 p_ij.2)
  let M₀ : Matrix ι ι (GaloisField p n) := Matrix.of fun i j ↦ f (i, j)
  have hmap : M₀.map φ = (B : Matrix ι ι k) := Matrix.ext fun i j ↦ hf (i, j)
  have hdet : M₀.det ≠ 0 := fun hd ↦ det_ne_zero B <| by
    rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_zero]
  exact ⟨mkOfDetNeZero M₀ hdet, ext fun i j ↦ hf (i, j)⟩

/-- Group isomorphism between $\mathrm{GL}_\iota(\mathbb{F}_{p^n})$ and `frobeniusFixedSubgroup`
induced by $\varphi : \mathbb{F}_{p^n} \to k$ for $n > 0$. -/
noncomputable def galoisFieldMulEquivFrobeniusFixedSubgroup {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) : GL ι (GaloisField p n) ≃* frobeniusFixedSubgroup ι k p n :=
  MulEquiv.ofBijective
    ((map φ).codRestrict (frobeniusFixedSubgroup ι k p n) (map_mem_frobeniusFixedSubgroup p hn φ))
    ⟨fun _ _ hAB ↦ map_galoisField_injective p n φ (congr_arg Subtype.val hAB),
      fun B ↦ by
      have hmem : B.val ∈ (map φ).range := by
        rw [← frobeniusFixedSubgroup_eq_range_map p hn φ]; exact B.property
      rcases hmem with ⟨A₀, hA₀⟩; exact ⟨A₀, Subtype.ext hA₀⟩⟩

lemma galoisFieldMulEquivFrobeniusFixedSubgroup_def {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) :
    (galoisFieldMulEquivFrobeniusFixedSubgroup p hn φ).toMonoidHom =
      (map φ).codRestrict (frobeniusFixedSubgroup ι k p n)
        (map_mem_frobeniusFixedSubgroup p hn φ) := rfl

@[simp, grind =] lemma coe_galoisFieldMulEquivFrobeniusFixedSubgroup_apply {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) (A₀ : GL ι (GaloisField p n)) :
    (galoisFieldMulEquivFrobeniusFixedSubgroup p hn φ A₀ : GL ι k) = map φ A₀ := rfl

@[simp, grind =] lemma map_galoisFieldMulEquivFrobeniusFixedSubgroup_symm_apply {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) (B : frobeniusFixedSubgroup ι k p n) :
    map φ ((galoisFieldMulEquivFrobeniusFixedSubgroup p hn φ).symm B) = (B : GL ι k) :=
  congr_arg Subtype.val ((galoisFieldMulEquivFrobeniusFixedSubgroup p hn φ).apply_symm_apply B)
end GaloisFieldIso

/-- Over an algebraically closed field $k$ of prime characteristic $p$, `frobeniusFixedSubgroup`
is finite for every $n > 0$. -/
theorem finite_frobeniusFixedSubgroup (ι k : Type*) [Fintype ι] [DecidableEq ι]
    [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n) :
    Finite (frobeniusFixedSubgroup ι k p n) :=
  Finite.of_equiv (GL ι (GaloisField p n))
    (galoisFieldMulEquivFrobeniusFixedSubgroup p hn
      (GaloisField.toIsAlgClosedRingHom p n k)).toEquiv

/-- The Lang–Steinberg map $B \mapsto B^{-1} \sigma_n(B)$ on `GL` over a commutative ring $R$ of
exponential characteristic $p$. -/
def langMap (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (p : ℕ) [ExpChar R p] (n : ℕ) (B : GL ι R) : GL ι R := B⁻¹ * frobeniusEnd ι R p n B

section LangMapProps
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p] (n : ℕ)

lemma langMap_def (B : GL ι R) : langMap ι R p n B = B⁻¹ * frobeniusEnd ι R p n B := rfl

/-- At the identity matrix, `Matrix.GeneralLinearGroup.langMap` equals $1$. -/
@[simp, grind =] lemma langMap_one : langMap ι R p n 1 = 1 := by simp [langMap]

/-- Twisted cocycle identity for `Matrix.GeneralLinearGroup.langMap` on a product $C B$. -/
@[grind =] lemma langMap_mul (C B : GL ι R) :
    langMap ι R p n (C * B) = B⁻¹ * langMap ι R p n C * frobeniusEnd ι R p n B := by
  simp [langMap, mul_assoc]

/-- `langMap` at $B^{-1}$ equals `MonoidHom.commutatorMap` of `frobeniusEnd` at $B$. -/
@[grind =] lemma langMap_inv_eq_commutatorMap (B : GL ι R) :
    langMap ι R p n B⁻¹ = MonoidHom.commutatorMap (frobeniusEnd ι R p n) B := by
  rw [langMap, inv_inv, map_inv, ← div_eq_mul_inv, MonoidHom.commutatorMap_apply]

/-- $L_n(B) = 1$ holds if and only if $B \in \mathrm{GL}_\iota(R)^{\sigma_n}$. -/
@[simp, grind =] lemma langMap_eq_one_iff {B : GL ι R} :
    langMap ι R p n B = 1 ↔ B ∈ frobeniusFixedSubgroup ι R p n := by
  rw [langMap, inv_mul_eq_one, eq_comm, mem_frobeniusFixedSubgroup_iff]

/-- $L_n(B_1) = L_n(B_2)$ holds if and only if $B_2 B_1^{-1}$ lies in `frobeniusFixedSubgroup`. -/
@[simp, grind =] lemma langMap_eq_langMap_iff {B₁ B₂ : GL ι R} :
    langMap ι R p n B₁ = langMap ι R p n B₂ ↔ B₂ * B₁⁻¹ ∈ frobeniusFixedSubgroup ι R p n := by
  rw [mem_frobeniusFixedSubgroup_iff, map_mul, map_inv, langMap, langMap,
    eq_inv_mul_iff_mul_eq, ← mul_assoc, ← eq_mul_inv_iff_mul_eq, eq_comm]
end LangMapProps

section FrobeniusFixedVector
open Polynomial

/-- Over an algebraically closed field $k$, every equation $z^q - z = b$ with $q > 1$ has a root. -/
lemma exists_pow_sub_self_eq {k : Type*} [Field k] [IsAlgClosed k] {q : ℕ} (hq : 1 < q)
    (b : k) : ∃ z : k, z ^ q - z = b := by
  let P : Polynomial k := X ^ q - (X + C b)
  have hdeg_lt : (X + C b : Polynomial k).degree < (X ^ q : Polynomial k).degree := by
    rw [degree_X_pow]
    exact (degree_add_le X (C b)).trans_lt (max_lt
      (degree_X_le.trans_lt (WithBot.coe_lt_coe.mpr hq))
      (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (zero_lt_one.trans hq))))
  have hP_deg : P.degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
    exact ne_of_gt (WithBot.coe_pos.mpr (zero_lt_one.trans hq))
  rcases IsAlgClosed.exists_root P hP_deg with ⟨z, hz⟩
  rw [IsRoot.def, eval_sub, eval_pow, eval_add, eval_X, eval_C, sub_add_eq_sub_sub,
    sub_eq_zero] at hz
  exact ⟨z, hz⟩

private noncomputable def frobeniusRecQuotPoly {k : Type*} [Semiring k] (q : ℕ) {s : ℕ}
    (c : Fin (s + 1) → k) : Fin (s + 1) → Polynomial k :=
  Fin.induction (C (c 0) * X ^ (q - 1)) fun j S ↦ C (c j.succ) * X ^ (q - 1) + X ^ (q - 1) * S ^ q

private lemma frobeniusRecQuotPoly_zero {k : Type*} [Semiring k] (q : ℕ) {s : ℕ}
    (c : Fin (s + 1) → k) : frobeniusRecQuotPoly q c 0 = C (c 0) * X ^ (q - 1) :=
  Fin.induction_zero _ _

private lemma frobeniusRecQuotPoly_succ {k : Type*} [Semiring k] (q : ℕ) {s : ℕ}
    (c : Fin (s + 1) → k) (j : Fin s) : frobeniusRecQuotPoly q c j.succ =
      C (c j.succ) * X ^ (q - 1) + X ^ (q - 1) * (frobeniusRecQuotPoly q c j.castSucc) ^ q :=
  Fin.induction_succ _ _ j

private lemma eval_zero_frobeniusRecQuotPoly {k : Type*} [CommSemiring k] {q : ℕ} (hq : 1 < q)
    {s : ℕ} (c : Fin (s + 1) → k) (i : Fin (s + 1)) :
    (frobeniusRecQuotPoly q c i).eval 0 = 0 := by
  have hq0 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;>
    simp [frobeniusRecQuotPoly_zero, frobeniusRecQuotPoly_succ, zero_pow hq0]

private lemma degree_frobeniusRecQuotPoly {k : Type*} [Field k] {q : ℕ} (hq : 1 < q) {s : ℕ}
    {c : Fin (s + 1) → k} (hc0 : c 0 ≠ 0) (i : Fin (s + 1)) :
    (frobeniusRecQuotPoly q c i).degree = ((q ^ (i.val + 1) - 1 : ℕ) : WithBot ℕ) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) i
  · rw [frobeniusRecQuotPoly_zero, degree_C_mul_X_pow (q - 1) hc0, Fin.val_zero, zero_add, pow_one]
  · rw [frobeniusRecQuotPoly_succ]
    have hdeg_right :
        (X ^ (q - 1) * (frobeniusRecQuotPoly q c j.castSucc) ^ q).degree =
          ((q ^ (j.val + 2) - 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X_pow, degree_pow, ih, Fin.val_castSucc, nsmul_eq_mul]
      norm_cast
      have hmul : q * (q ^ (j.val + 1) - 1) = q ^ (j.val + 2) - q := by
        rw [Nat.mul_sub_one]; congr 1; ring
      have hpow_pos : 1 ≤ q ^ (j.val + 1) := Nat.one_le_pow (j.val + 1) q (zero_lt_one.trans hq)
      have hq_le2 : q ≤ q ^ (j.val + 2) := (Nat.le_mul_of_pos_right q hpow_pos).trans_eq (by ring)
      rw [hmul]; omega
    have hlt : (C (c j.succ) * X ^ (q - 1)).degree <
        (X ^ (q - 1) * (frobeniusRecQuotPoly q c j.castSucc) ^ q).degree := by
      rw [hdeg_right]
      refine (degree_C_mul_X_pow_le (q - 1) (c j.succ)).trans_lt (WithBot.coe_lt_coe.mpr ?_)
      have hq2 : q < q ^ (j.val + 2) :=
        (lt_mul_of_one_lt_right (zero_lt_one.trans hq) hq).trans_le
          ((sq q).symm ▸ Nat.pow_le_pow_right (zero_lt_one.trans hq) (by omega))
      exact Nat.sub_lt_sub_right hq.le hq2
    rw [degree_add_eq_right_of_degree_lt hlt, hdeg_right, Fin.val_succ]

/-- Solvability of $x_0 = c_0 x_s^q$, $x_{j + 1} = c_{j + 1} x_s^q + x_j^q$ with $x_s \neq 0$
over an algebraically closed field when $q > 1$ and $c_0 \neq 0$. -/
lemma exists_ne_zero_frobeniusRecurrence {k : Type*} [Field k] [IsAlgClosed k] {q : ℕ}
    (hq : 1 < q) {s : ℕ} {c : Fin (s + 1) → k} (hc0 : c 0 ≠ 0) :
    ∃ x : Fin (s + 1) → k,
      x (Fin.last s) ≠ 0 ∧ x 0 = c 0 * x (Fin.last s) ^ q ∧
      ∀ j : Fin s, x j.succ = c j.succ * x (Fin.last s) ^ q + x j.castSucc ^ q := by
  let S := frobeniusRecQuotPoly q c (Fin.last s)
  have hq_pow : 1 < q ^ (s + 1) := one_lt_pow₀ hq (Nat.succ_ne_zero s)
  have hS_deg : S.degree = ((q ^ (s + 1) - 1 : ℕ) : WithBot ℕ) :=
    degree_frobeniusRecQuotPoly hq hc0 (Fin.last s)
  have h1_lt : (1 : Polynomial k).degree < S.degree := by
    rw [degree_one, hS_deg]; exact WithBot.coe_lt_coe.mpr (Nat.sub_pos_of_lt hq_pow)
  have hQ_deg : (S - 1).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt h1_lt, hS_deg]
    exact ne_of_gt (WithBot.coe_pos.mpr (Nat.sub_pos_of_lt hq_pow))
  rcases IsAlgClosed.exists_root (S - 1) hQ_deg with ⟨ξ, hξ⟩
  have hSξ : S.eval ξ = 1 := sub_eq_zero.mp (by simpa [IsRoot.def] using hξ)
  have hξ0 : ξ ≠ 0 := fun h0 ↦
    zero_ne_one ((eval_zero_frobeniusRecQuotPoly hq c (Fin.last s)).symm.trans (h0 ▸ hSξ))
  have hq1 : 1 + (q - 1) = q := Nat.add_sub_of_le hq.le
  refine ⟨fun i ↦ ξ * (frobeniusRecQuotPoly q c i).eval ξ, by simpa [S, hSξ] using hξ0, ?_, ?_⟩
  · simp only [S, hSξ, mul_one, frobeniusRecQuotPoly_zero, eval_mul, eval_C, eval_pow, eval_X]
    rw [show ξ * (c 0 * ξ ^ (q - 1)) = c 0 * (ξ ^ 1 * ξ ^ (q - 1)) by ring, ← pow_add, hq1]
  · intro j
    simp only [S, hSξ, mul_one, frobeniusRecQuotPoly_succ, eval_add, eval_mul, eval_C, eval_pow,
      eval_X]
    rw [show ξ * (c j.succ * ξ ^ (q - 1) +
        ξ ^ (q - 1) * (frobeniusRecQuotPoly q c j.castSucc).eval ξ ^ q) =
        c j.succ * (ξ ^ 1 * ξ ^ (q - 1)) +
          (ξ ^ 1 * ξ ^ (q - 1)) * (frobeniusRecQuotPoly q c j.castSucc).eval ξ ^ q by ring,
      ← pow_add, hq1, mul_pow]

/-- Every $A \in \mathrm{GL}_{r + 1}(k)$ over an algebraically closed field $k$ of prime
characteristic $p$ admits a nonzero vector $w \in k^{r + 1}$ with $A w^{(p^n)} = w$ ($n > 0$). -/
lemma exists_ne_zero_mulVec_pow_eq {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n) {r : ℕ} (A : GL (Fin (r + 1)) k) :
    ∃ w : Fin (r + 1) → k, w ≠ 0 ∧
      (A : Matrix (Fin (r + 1)) (Fin (r + 1)) k).mulVec (fun i ↦ w i ^ (p ^ n)) = w := by
  classical
  let q := p ^ n
  have hq : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  let T : (Fin (r + 1) → k) →+ (Fin (r + 1) → k) :=
    AddMonoidHom.mk' (fun v ↦ A.val.mulVec (fun i ↦ iterateFrobenius k p n (v i))) fun u v ↦ by
      rw [show (fun i ↦ iterateFrobenius k p n ((u + v) i)) =
        (fun i ↦ iterateFrobenius k p n (u i)) + (fun i ↦ iterateFrobenius k p n (v i)) from
          funext fun i ↦ map_add (iterateFrobenius k p n) (u i) (v i), Matrix.mulVec_add]
  have hT_smul : ∀ (a : k) (v : Fin (r + 1) → k), T (a • v) = (a ^ q) • T v := fun a v ↦
    (congr_arg A.val.mulVec (funext fun _ ↦ by simp [iterateFrobenius_def, q, mul_pow])).trans
      (Matrix.mulVec_smul _ _ _)
  have hT_inj : Function.Injective T := fun u v huv ↦ by
    have hmul := congr_arg A.inv.mulVec huv
    simp only [T, AddMonoidHom.mk'_apply, Matrix.mulVec_mulVec, A.inv_val,
      Matrix.one_mulVec] at hmul
    exact funext fun i ↦ (bijective_iterateFrobenius k p n).1 (congr_fun hmul i)
  let e₀ : Fin (r + 1) → k := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congr_fun h0 0
  have hex : ∃ d : ℕ, ¬ LinearIndependent k (fun j : Fin (d + 1) ↦ (T^[j.val]) e₀) :=
    ⟨r + 1, fun hli ↦ by have hcard := hli.fintype_card_le_finrank; simp at hcard⟩
  let d := Nat.find hex
  have hd_spec : ¬ LinearIndependent k (fun j : Fin (d + 1) ↦ (T^[j.val]) e₀) := Nat.find_spec hex
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have hd0_spec : ¬ LinearIndependent k (fun j : Fin 1 ↦ (T^[j.val]) e₀) := by
      rwa [hd0] at hd_spec
    exact hd0_spec (linearIndependent_unique_iff.mpr (by simpa using he₀))
  let s := d - 1
  have hb : LinearIndependent k (fun j : Fin (s + 1) ↦ (T^[j.val]) e₀) := by
    by_contra hnot; exact Nat.find_min hex (by omega : s < d) hnot
  let b : Fin (s + 1) → (Fin (r + 1) → k) := fun j ↦ (T^[j.val]) e₀
  have hdep_s : ¬ LinearIndependent k (fun j : Fin (s + 2) ↦ (T^[j.val]) e₀) := by
    rwa [← (by omega : d + 1 = s + 2)]
  rw [Fintype.linearIndependent_iff] at hdep_s; push Not at hdep_s
  rcases hdep_s with ⟨g, hg_sum, i₀, hgi₀⟩
  rw [Fin.sum_univ_castSucc] at hg_sum
  have hlast_ne : g (Fin.last (s + 1)) ≠ 0 := fun hlast ↦ by
    rw [hlast, zero_smul, add_zero] at hg_sum
    exact hgi₀ (Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hb _ hg_sum) i₀)
  let c : Fin (s + 1) → k := fun j ↦ -(g (Fin.last (s + 1)))⁻¹ * g j.castSucc
  have hc_rel : (T^[s + 1]) e₀ = ∑ j : Fin (s + 1), c j • b j := by
    have h2 := congr_arg ((g (Fin.last (s + 1)))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg_sum)
    simpa [smul_smul, inv_mul_cancel₀ hlast_ne, Finset.smul_sum, c, neg_mul] using h2
  have hc0 : c 0 ≠ 0 := fun hc0_eq ↦ by
    let a : Fin s → k := fun j ↦ (iterateFrobeniusEquiv k p n).symm (c j.succ)
    have hTa : T (∑ j : Fin s, a j • b j.castSucc) = T (b (Fin.last s)) := by
      have hrhs : T (b (Fin.last s)) = (T^[s + 1]) e₀ := by simp [b, Function.iterate_succ_apply']
      rw [map_sum, hrhs, hc_rel, Fin.sum_univ_succ, hc0_eq, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha_pow : a j ^ q = c j.succ := (iterateFrobeniusEquiv k p n).apply_symm_apply (c j.succ)
      rw [hT_smul, ha_pow]; simp [b, Function.iterate_succ_apply']
    let coeff : Fin (s + 1) → k := Fin.snoc a (-1)
    have hcoeff_sum : ∑ j : Fin (s + 1), coeff j • b j = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [coeff, hT_inj hTa]
    have hlast_zero := Fintype.linearIndependent_iff.mp hb coeff hcoeff_sum (Fin.last s)
    simp [coeff] at hlast_zero
  rcases exists_ne_zero_frobeniusRecurrence hq hc0 with ⟨x, hx_ne, hx0, hxs⟩
  let w : Fin (r + 1) → k := ∑ i : Fin (s + 1), x i • b i
  refine ⟨w, fun hw0 ↦ hx_ne (Fintype.linearIndependent_iff.mp hb x hw0 (Fin.last s)), ?_⟩
  change T w = w
  rw [show T w = ∑ i : Fin (s + 1), (x i ^ q) • T (b i) by simp only [w, map_sum, hT_smul],
    Fin.sum_univ_castSucc]
  have hlast_T : T (b (Fin.last s)) = ∑ i : Fin (s + 1), c i • b i := by
    rw [← hc_rel]; simp [b, Function.iterate_succ_apply']
  have hcast_T : ∀ j : Fin s, T (b j.castSucc) = b j.succ := fun j ↦ by
    simp [b, Function.iterate_succ_apply']
  simp only [hcast_T, hlast_T, Finset.smul_sum, smul_smul]
  rw [Fin.sum_univ_succ, add_left_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [show w = ∑ i : Fin (s + 1), x i • b i from rfl, Fin.sum_univ_succ]
  congr 1
  · rw [hx0, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hxs j, add_smul, mul_comm (x (Fin.last s) ^ q) (c j.succ)]; exact add_comm _ _
end FrobeniusFixedVector

private noncomputable def firstColGL {r : ℕ} {k : Type*} [Field k] {w : Fin (r + 1) → k}
    (hw : w ≠ 0) : GL (Fin (r + 1)) k := by
  classical
  let σ := Equiv.swap (0 : Fin (r + 1)) (Classical.choose (Function.ne_iff.mp hw))
  let u : Fin (r + 1) → k := w ∘ σ
  have hu0 : u 0 ≠ 0 := by simpa [u, σ] using Classical.choose_spec (Function.ne_iff.mp hw)
  have h0s : ∀ x : Fin r, (0 : Fin (r + 1)) ≠ x.succ := fun x ↦ (Fin.succ_ne_zero x).symm
  let L : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun i j ↦ Fin.cases (u i) (fun j' ↦ if i = j'.succ then 1 else 0) j
  let Linv : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun i j ↦ Fin.cases (Fin.cases (u 0)⁻¹ (fun i' ↦ -u i'.succ * (u 0)⁻¹) i)
      (fun j' ↦ if i = j'.succ then 1 else 0) j
  have hLinvL : Linv * L = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (Fin.cases ?_ (fun _ ↦ ?_) i) (fun _ ↦ Fin.cases ?_ (fun _ ↦ ?_) i) j <;>
      simp [L, Linv, Matrix.one_apply, Fin.succ_inj, h0s, inv_mul_cancel₀ hu0,
        inv_mul_cancel_right₀ hu0]
  let S : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (σ i) j
  have hSS : S * S = 1 := by
    ext i j
    simp only [S, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [σ]
  exact ⟨S, S, hSS, hSS⟩ * ⟨L, Linv, mul_eq_one_comm.1 hLinvL, hLinvL⟩

private lemma val_firstColGL_zero {r : ℕ} {k : Type*} [Field k] {w : Fin (r + 1) → k} (hw : w ≠ 0)
    (i : Fin (r + 1)) : (firstColGL hw : Matrix (Fin (r + 1)) (Fin (r + 1)) k) i 0 = w i := by
  classical
  simp only [firstColGL, coe_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
    Fin.cases_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Function.comp_apply, Equiv.swap_apply_self]

private def lowerRightBlockGL {r : ℕ} {R : Type*} [CommRing R] (A : GL (Fin (r + 1)) R)
    (hA : ∀ i : Fin r, A.val i.succ 0 = 0) : GL (Fin r) R := by
  have hM : (Matrix.of fun i j : Fin r ↦ A.val i.succ j.succ) *
      (Matrix.of fun i j : Fin r ↦ A.inv i.succ j.succ) = 1 := by
    ext i j; have h := Matrix.ext_iff.mpr A.val_inv i.succ j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hA i, zero_mul, zero_add, Matrix.one_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h
  exact ⟨_, _, hM, mul_eq_one_comm.1 hM⟩

private lemma val_lowerRightBlockGL_apply {r : ℕ} {R : Type*} [CommRing R] (A : GL (Fin (r + 1)) R)
    (hA : ∀ i : Fin r, A.val i.succ 0 = 0) (i j : Fin r) :
    (lowerRightBlockGL A hA : Matrix (Fin r) (Fin r) R) i j = A.val i.succ j.succ := rfl

private def upperTriBlockGL {r : ℕ} {R : Type*} [CommRing R] (z : Fin r → R)
    (C₂₂ : GL (Fin r) R) : GL (Fin (r + 1)) R := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 z j) (fun i' ↦ Fin.cases 0 (fun j' ↦ C₂₂.val i' j') j) i
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun j' ↦ -∑ l : Fin r, z l * C₂₂.inv l j') j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ C₂₂.inv i' j') j) i
  have hMN : M * N = 1 := by
    have h0s : ∀ x : Fin r, (0 : Fin (r + 1)) ≠ x.succ := fun x ↦ (Fin.succ_ne_zero x).symm
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (Fin.cases ?_ (fun _ ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · simp [M, N]
    · simp [M, N, h0s]
    · simp [M, N]
    · simpa [M, N, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using
        Matrix.ext_iff.mpr C₂₂.val_inv i' j'
  exact ⟨M, N, hMN, mul_eq_one_comm.1 hMN⟩

/-- For every $r \in \mathbb{N}$ and $A \in \mathrm{GL}_r(k)$ over an algebraically closed field
$k$ of prime characteristic $p$ ($n > 0$), there exists $C \in \mathrm{GL}_r(k)$ with
$A \sigma_n(C) = C$. -/
lemma exists_mul_frobeniusEnd_eq_self_fin {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n) :
    ∀ (r : ℕ) (A : GL (Fin r) k), ∃ C : GL (Fin r) k, A * frobeniusEnd (Fin r) k p n C = C
  | 0, _ => ⟨1, by ext i j; exact Fin.elim0 i⟩
  | r + 1, A => by
      have hq : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
      rcases exists_ne_zero_mulVec_pow_eq p hn A with ⟨w, hw, hAw⟩
      let P := firstColGL hw
      have hP0 : ∀ i : Fin (r + 1), (P : Matrix (Fin (r + 1)) (Fin (r + 1)) k) i 0 = w i :=
        val_firstColGL_zero hw
      let A₁ := P⁻¹ * A * frobeniusEnd (Fin (r + 1)) k p n P
      have hAP_col0 : ∀ m : Fin (r + 1),
          (A * frobeniusEnd (Fin (r + 1)) k p n P).val m 0 = P.val m 0 := fun m ↦ by
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hP0] using congr_fun hAw m
      have hA₁_col0 : ∀ i : Fin (r + 1),
          A₁.val i 0 = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) i 0 := fun i ↦ by
        rw [show A₁.val = P.inv * (A * frobeniusEnd (Fin (r + 1)) k p n P).val by
          simp [A₁, mul_assoc], Matrix.mul_apply,
          Finset.sum_congr rfl fun m _ ↦ by rw [hAP_col0 m], ← Matrix.mul_apply, P.inv_val]
      have hA₁_00 : A₁.val 0 0 = 1 := by simpa using hA₁_col0 0
      have hA₁_succ0 : ∀ i : Fin r, A₁.val i.succ 0 = 0 := fun i ↦ by
        simpa [Matrix.one_apply, Fin.succ_ne_zero] using hA₁_col0 i.succ
      let A₂₂ := lowerRightBlockGL A₁ hA₁_succ0
      rcases exists_mul_frobeniusEnd_eq_self_fin p hn r A₂₂ with ⟨C₂₂, hC₂₂⟩
      choose z hz using fun j : Fin r ↦
        exists_pow_sub_self_eq hq (-∑ l : Fin r, A₁.val 0 l.succ * C₂₂.val l j ^ (p ^ n))
      let C₁ := upperTriBlockGL z C₂₂
      have hC₁ : A₁ * frobeniusEnd (Fin (r + 1)) k p n C₁ = C₁ := by
        ext i j; rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [C₁, upperTriBlockGL, hA₁_00, one_pow, zero_pow (zero_lt_one.trans hq).ne']
        · simp only [C₁, upperTriBlockGL, val_frobeniusEnd_apply, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, hA₁_00, one_mul]
          rw [eq_add_of_sub_eq (hz j')]; ring
        · simp [C₁, upperTriBlockGL, hA₁_succ0 i', zero_pow (zero_lt_one.trans hq).ne']
        · simp only [C₁, upperTriBlockGL, val_frobeniusEnd_apply, Matrix.of_apply,
            Fin.cases_succ, hA₁_succ0 i', zero_mul, zero_add]
          simpa only [A₂₂, coe_mul, Matrix.mul_apply, val_lowerRightBlockGL_apply,
            val_frobeniusEnd_apply] using (ext_iff _ _).mp hC₂₂ i' j'
      refine ⟨P * C₁, ?_⟩
      calc
        A * frobeniusEnd (Fin (r + 1)) k p n (P * C₁) =
            P * (A₁ * frobeniusEnd (Fin (r + 1)) k p n C₁) := by simp [A₁, map_mul, mul_assoc]
        _ = P * C₁ := by rw [hC₁]

section Surjective
variable (ι k : Type*) [Fintype ι] [DecidableEq ι] [Field k] [IsAlgClosed k]
  (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Over an algebraically closed field $k$ of prime characteristic $p$ ($n > 0$), the
Lang–Steinberg map `Matrix.GeneralLinearGroup.langMap` is surjective. -/
theorem surjective_langMap {n : ℕ} (hn : 0 < n) : Function.Surjective (langMap ι k p n) :=
  fun A ↦ by
    let Φ : GL ι k ≃* GL (Fin (Fintype.card ι)) k :=
      Units.mapEquiv (Matrix.reindexRingEquiv k (Fintype.equivFin ι)).toMulEquiv
    have hΦ_frob : ∀ X : GL (Fin (Fintype.card ι)) k,
        Φ.symm (frobeniusEnd (Fin (Fintype.card ι)) k p n X) =
          frobeniusEnd ι k p n (Φ.symm X) := fun _ ↦ by ext; rfl
    rcases exists_mul_frobeniusEnd_eq_self_fin p hn (Fintype.card ι) (Φ A) with ⟨C', hC'⟩
    let C : GL ι k := Φ.symm C'
    have hC : A * frobeniusEnd ι k p n C = C := by
      rw [show A * frobeniusEnd ι k p n C =
        Φ.symm (Φ A * frobeniusEnd (Fin (Fintype.card ι)) k p n C') by
          rw [map_mul, MulEquiv.symm_apply_apply, hΦ_frob], hC']
    refine ⟨C⁻¹, ?_⟩
    calc
      langMap ι k p n C⁻¹ = C * (frobeniusEnd ι k p n C)⁻¹ := by rw [langMap, inv_inv, map_inv]
      _ = (A * frobeniusEnd ι k p n C) * (frobeniusEnd ι k p n C)⁻¹ := by rw [hC]
      _ = A := mul_inv_cancel_right A _

/-- Over an algebraically closed field $k$ of prime characteristic $p$ ($n > 0$), the
right-quotient commutator map `MonoidHom.commutatorMap` of `frobeniusEnd` is surjective. -/
theorem surjective_commutatorMap_frobeniusEnd {n : ℕ} (hn : 0 < n) :
    Function.Surjective (MonoidHom.commutatorMap (frobeniusEnd ι k p n)) := fun A ↦ by
  rcases surjective_langMap ι k p hn A with ⟨B, hB⟩
  exact ⟨B⁻¹, by rw [← langMap_inv_eq_commutatorMap, inv_inv, hB]⟩

/-- For every $A \in \mathrm{GL}_\iota(k)$ over an algebraically closed field $k$ of prime
characteristic $p$ ($n > 0$), there exists $B$ with $B^{-1} \sigma_n(B) = A$. -/
theorem exists_inv_mul_frobeniusEnd_eq {n : ℕ} (hn : 0 < n) (A : GL ι k) :
    ∃ B : GL ι k, B⁻¹ * frobeniusEnd ι k p n B = A := surjective_langMap ι k p hn A
end Surjective

end Matrix.GeneralLinearGroup

section TwistConjDef
variable {G ι R : Type*} [Monoid G] [Fintype ι] [DecidableEq ι] [CommRing R] (p : ℕ) [ExpChar R p]

/-- A representation $\rho : G \to \mathrm{GL}_\iota(R)$ in exponential characteristic $p$ is
Frobenius-twist conjugate at $n$ if $\sigma_n(\rho(g)) = A^{-1} \rho(g) A$ for all $g \in G$. -/
def MonoidHom.IsFrobeniusTwistConj (n : ℕ) (ρ : G →* GL ι R) : Prop :=
  ∃ A : GL ι R, ∀ g : G, Matrix.GeneralLinearGroup.frobeniusEnd ι R p n (ρ g) = A⁻¹ * ρ g * A

@[simp, grind =] lemma MonoidHom.isFrobeniusTwistConj_iff (n : ℕ) {ρ : G →* GL ι R} :
    ρ.IsFrobeniusTwistConj p n ↔
      ∃ A : GL ι R, ∀ g : G, Matrix.GeneralLinearGroup.frobeniusEnd ι R p n (ρ g) = A⁻¹ * ρ g * A :=
  Iff.rfl
end TwistConjDef

namespace Matrix.GeneralLinearGroup

section RationalityField
variable {G ι k : Type*} [Monoid G] [Fintype ι] [DecidableEq ι] [Field k]
  (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Over a field $k$ of characteristic $p$ ($n > 0$), if $B \rho(g) B^{-1} = \varphi_*(\rho_0(g))$
along $\varphi : \mathbb{F}_{p^n} \to k$, then $\sigma_n(\rho(g)) = L_n(B)^{-1} \rho(g) L_n(B)$. -/
theorem frobeniusEnd_eq_conj_langMap_of_conj_eq_map_galoisField {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) (ρ : G →* GL ι k) (ρ₀ : G →* GL ι (GaloisField p n))
    (B : GL ι k) (hB : ∀ g : G, B * ρ g * B⁻¹ = map φ (ρ₀ g)) (g : G) :
    frobeniusEnd ι k p n (ρ g) = (langMap ι k p n B)⁻¹ * ρ g * langMap ι k p n B := by
  have hfix : frobeniusEnd ι k p n (B * ρ g * B⁻¹) = B * ρ g * B⁻¹ :=
    (mem_frobeniusFixedSubgroup_iff p n).mp (hB g ▸ map_mem_frobeniusFixedSubgroup p hn φ (ρ₀ g))
  rw [map_mul, map_mul, map_inv] at hfix
  calc
    frobeniusEnd ι k p n (ρ g) = (frobeniusEnd ι k p n B)⁻¹ *
        (frobeniusEnd ι k p n B * frobeniusEnd ι k p n (ρ g) * (frobeniusEnd ι k p n B)⁻¹) *
        frobeniusEnd ι k p n B := by simp [mul_assoc]
    _ = (frobeniusEnd ι k p n B)⁻¹ * (B * ρ g * B⁻¹) * frobeniusEnd ι k p n B := by rw [hfix]
    _ = (langMap ι k p n B)⁻¹ * ρ g * langMap ι k p n B := by simp [langMap, mul_assoc]

/-- Any representation $\rho : G \to \mathrm{GL}_\iota(k)$ ($n > 0$) conjugate to an
$\mathbb{F}_{p^n}$-representation satisfies $\sigma_n(\rho(g)) = A^{-1} \rho(g) A$. -/
theorem exists_frobeniusEnd_eq_conj_of_exists_map_galoisField {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) (ρ : G →* GL ι k)
    (h : ∃ (ρ₀ : G →* GL ι (GaloisField p n)) (B : GL ι k),
      ∀ g : G, B * ρ g * B⁻¹ = map φ (ρ₀ g)) :
    ∃ A : GL ι k, ∀ g : G, frobeniusEnd ι k p n (ρ g) = A⁻¹ * ρ g * A := by
  rcases h with ⟨ρ₀, B, hB⟩; exact ⟨langMap ι k p n B,
    frobeniusEnd_eq_conj_langMap_of_conj_eq_map_galoisField p hn φ ρ ρ₀ B hB⟩

/-- Over an algebraically closed field $k$ of prime characteristic $p$ ($n > 0$), $\rho$ has
Frobenius twist conjugate to $\rho$ iff conjugate to an $\mathbb{F}_{p^n}$-representation. -/
theorem exists_frobeniusEnd_eq_conj_iff_exists_map_galoisField [IsAlgClosed k] {n : ℕ} (hn : 0 < n)
    (φ : GaloisField p n →+* k) (ρ : G →* GL ι k) :
    (∃ A : GL ι k, ∀ g : G, frobeniusEnd ι k p n (ρ g) = A⁻¹ * ρ g * A) ↔
    ∃ (ρ₀ : G →* GL ι (GaloisField p n)) (B : GL ι k), ∀ g : G, B * ρ g * B⁻¹ = map φ (ρ₀ g) := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, exists_frobeniusEnd_eq_conj_of_exists_map_galoisField p hn φ ρ⟩
  rcases surjective_langMap ι k p hn A with ⟨B, hB⟩
  have hF : frobeniusEnd ι k p n B = B * A := by rwa [langMap, inv_mul_eq_iff_eq_mul] at hB
  have hmem : ∀ g : G, B * ρ g * B⁻¹ ∈ frobeniusFixedSubgroup ι k p n := fun g ↦ by
    rw [mem_frobeniusFixedSubgroup_iff, map_mul, map_mul, map_inv, hA g, hF]; group
  let conjHom : G →* frobeniusFixedSubgroup ι k p n :=
    ((MulAut.conj B).toMonoidHom.comp ρ).codRestrict (frobeniusFixedSubgroup ι k p n) hmem
  exact ⟨(galoisFieldMulEquivFrobeniusFixedSubgroup p hn φ).symm.toMonoidHom.comp conjHom, B,
    fun g ↦ (map_galoisFieldMulEquivFrobeniusFixedSubgroup_symm_apply p hn φ (conjHom g)).symm⟩

/-- Predicate form of `exists_frobeniusEnd_eq_conj_iff_exists_map_galoisField` via
`MonoidHom.IsFrobeniusTwistConj`. -/
theorem _root_.MonoidHom.isFrobeniusTwistConj_iff_exists_map_galoisField [IsAlgClosed k] {n : ℕ}
    (hn : 0 < n) (φ : GaloisField p n →+* k) (ρ : G →* GL ι k) :
    ρ.IsFrobeniusTwistConj p n ↔
    ∃ (ρ₀ : G →* GL ι (GaloisField p n)) (B : GL ι k), ∀ g : G, B * ρ g * B⁻¹ = map φ (ρ₀ g) :=
  exists_frobeniusEnd_eq_conj_iff_exists_map_galoisField p hn φ ρ
end RationalityField

/-- When $\mathrm{GL}_\iota(R)$ and $\mathrm{GL}_\iota(S)$ carry discrete topologies,
`Matrix.GeneralLinearGroup.map` along an injective $f : R \to S$ is topological-inducing. -/
lemma isInducing_map_of_discreteTopology {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] [TopologicalSpace (GL ι R)] [DiscreteTopology (GL ι R)]
    [TopologicalSpace (GL ι S)] [DiscreteTopology (GL ι S)]
    {f : R →+* S} (hf : Function.Injective f) : Topology.IsInducing (map (n := ι) f) := by
  rw [Topology.isInducing_iff]; ext U; rw [isOpen_induced_iff]
  exact ⟨fun _ ↦ ⟨map f '' U, isOpen_discrete _,
    Set.preimage_image_eq U (Matrix.GeneralLinearGroup.map_injective hf)⟩,
    fun _ ↦ isOpen_discrete U⟩

/-- Under discrete general linear topologies over an algebraically closed field $k$ of prime
characteristic $p$ ($n > 0$), a continuous $\rho : G \to \mathrm{GL}_\iota(k)$ is Frobenius-twist
conjugate to $\rho$ iff $\rho$ is conjugate to a continuous $\mathbb{F}_{p^n}$-representation. -/
theorem exists_frobeniusEnd_eq_conj_iff_exists_continuousMonoidHom
    {G ι k : Type*} [Monoid G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n)
    [TopologicalSpace (GL ι k)] [DiscreteTopology (GL ι k)]
    [TopologicalSpace (GL ι (GaloisField p n))] [DiscreteTopology (GL ι (GaloisField p n))]
    (φ : GaloisField p n →+* k) (ρ : ContinuousMonoidHom G (GL ι k)) :
    (∃ A : GL ι k, ∀ g : G, frobeniusEnd ι k p n (ρ g) = A⁻¹ * ρ g * A) ↔
    ∃ (ρ₀ : ContinuousMonoidHom G (GL ι (GaloisField p n))) (B : GL ι k),
      ∀ g : G, B * ρ g * B⁻¹ = map φ (ρ₀ g) := by
  refine ⟨fun h ↦ ?_, fun ⟨ρ₀, B, hB⟩ ↦
    exists_frobeniusEnd_eq_conj_of_exists_map_galoisField p hn φ ρ.toMonoidHom
      ⟨ρ₀.toMonoidHom, B, hB⟩⟩
  rcases (exists_frobeniusEnd_eq_conj_iff_exists_map_galoisField p hn φ ρ.toMonoidHom).mp h with
    ⟨ρ₀, B, hB⟩
  have hcomp : map φ ∘ ρ₀ = (fun X : GL ι k ↦ B * X * B⁻¹) ∘ ρ := funext fun g ↦ (hB g).symm
  have hcont : Continuous ρ₀ := by
    rw [(isInducing_map_of_discreteTopology φ.injective).continuous_iff, hcomp]
    exact continuous_of_discreteTopology.comp (map_continuous ρ)
  exact ⟨⟨ρ₀, hcont⟩, B, hB⟩

section RankTwoWitnesses
open Polynomial

private lemma exists_sq_add_self_add_one_eq_zero_algebraicClosure_zmod2 :
    ∃ ω : AlgebraicClosure (ZMod 2), ω ^ 2 + ω + 1 = 0 := by
  let P : Polynomial (AlgebraicClosure (ZMod 2)) := X ^ 2 + (X + 1)
  have hlt : (X + 1 : Polynomial (AlgebraicClosure (ZMod 2))).degree <
      (X ^ 2 : Polynomial (AlgebraicClosure (ZMod 2))).degree := by
    rw [degree_X_pow]
    exact (degree_add_le X 1).trans_lt
      (max_lt (degree_X_le.trans_lt (by decide)) (degree_one_le.trans_lt (by decide)))
  have hdeg : P.degree ≠ 0 := by rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; decide
  rcases IsAlgClosed.exists_root P hdeg with ⟨ω, hω⟩
  exact ⟨ω, by simpa [P, IsRoot.def, add_assoc] using hω⟩

private noncomputable def frobLangWitnessOmega : AlgebraicClosure (ZMod 2) :=
  Classical.choose exists_sq_add_self_add_one_eq_zero_algebraicClosure_zmod2

private lemma frobLangWitnessOmega_sq_add_self_add_one :
    frobLangWitnessOmega ^ 2 + frobLangWitnessOmega + 1 = 0 :=
  Classical.choose_spec exists_sq_add_self_add_one_eq_zero_algebraicClosure_zmod2

private lemma frobLangWitnessOmega_ne_zero : frobLangWitnessOmega ≠ 0 := fun h0 ↦ by
  have h := frobLangWitnessOmega_sq_add_self_add_one; rw [h0] at h; norm_num at h

private lemma frobLangWitnessOmega_sq_ne_self :
    frobLangWitnessOmega ^ 2 ≠ frobLangWitnessOmega := fun hsq ↦ by
  have h := frobLangWitnessOmega_sq_add_self_add_one
  have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
  rw [hsq, show frobLangWitnessOmega + frobLangWitnessOmega = 0 by rw [← two_mul, h2, zero_mul],
    zero_add] at h
  exact one_ne_zero h

private def swapGLFinTwo (R : Type*) [CommRing R] : GL (Fin 2) R :=
  have h : (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R) else 1) *
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R) else 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ⟨_, _, h, h⟩

private noncomputable def omegaDiagGLFinTwo : GL (Fin 2) (AlgebraicClosure (ZMod 2)) :=
  have h : (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then frobLangWitnessOmega else 1) *
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then frobLangWitnessOmega⁻¹ else 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ frobLangWitnessOmega_ne_zero]
  ⟨_, _, h, mul_eq_one_comm.1 h⟩

private noncomputable def twistedGL2ZMod2Rep :
    GL (Fin 2) (ZMod 2) →* GL (Fin 2) (AlgebraicClosure (ZMod 2)) :=
  (MulAut.conj omegaDiagGLFinTwo⁻¹).toMonoidHom.comp
    (map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))))

/-- Positive rank-$2$ witness ($p = 2, n = 1$): there exists a non-identity matrix in
$\mathrm{GL}_2(\overline{\mathbb{F}}_2)$ belonging to `frobeniusFixedSubgroup`. -/
theorem exists_ne_one_mem_frobeniusFixedSubgroup_zmod2 :
    ∃ S : GL (Fin 2) (AlgebraicClosure (ZMod 2)),
      S ≠ 1 ∧ S ∈ frobeniusFixedSubgroup (Fin 2) (AlgebraicClosure (ZMod 2)) 2 1 :=
  ⟨swapGLFinTwo (AlgebraicClosure (ZMod 2)),
    fun h ↦ by simpa [swapGLFinTwo] using (ext_iff _ _).mp h 0 0,
    by rw [mem_frobeniusFixedSubgroup_iff_forall_entry]; intro i j
       fin_cases i <;> fin_cases j <;> simp [swapGLFinTwo]⟩

/-- Negative rank-$2$ witness ($p = 2, n = 1$): there exists a matrix in
$\mathrm{GL}_2(\overline{\mathbb{F}}_2)$ not belonging to `frobeniusFixedSubgroup`. -/
theorem exists_notMem_frobeniusFixedSubgroup_zmod2 :
    ∃ D : GL (Fin 2) (AlgebraicClosure (ZMod 2)),
      D ∉ frobeniusFixedSubgroup (Fin 2) (AlgebraicClosure (ZMod 2)) 2 1 :=
  ⟨omegaDiagGLFinTwo, fun h ↦ frobLangWitnessOmega_sq_ne_self <| by
    simpa [omegaDiagGLFinTwo] using (mem_frobeniusFixedSubgroup_iff_forall_entry 2 1).mp h 0 0⟩

/-- Joint positive rank-$2$ witness ($p = 2, n = 1$): there exists an injective representation
$\rho : \mathrm{GL}_2(\mathbb{F}_2) \to \mathrm{GL}_2(\overline{\mathbb{F}}_2)$ whose image does
not lie inside `frobeniusFixedSubgroup` and which satisfies `MonoidHom.IsFrobeniusTwistConj`. -/
theorem exists_injective_not_subset_isFrobeniusTwistConj_zmod2 :
    ∃ ρ : GL (Fin 2) (ZMod 2) →* GL (Fin 2) (AlgebraicClosure (ZMod 2)),
      Function.Injective ρ ∧
      (∃ g : GL (Fin 2) (ZMod 2),
        ρ g ∉ frobeniusFixedSubgroup (Fin 2) (AlgebraicClosure (ZMod 2)) 2 1) ∧
      ρ.IsFrobeniusTwistConj 2 1 := by
  refine ⟨twistedGL2ZMod2Rep,
    (MulAut.conj omegaDiagGLFinTwo⁻¹).injective.comp
      (Matrix.GeneralLinearGroup.map_injective (RingHom.injective _)),
    ⟨swapGLFinTwo (ZMod 2), ?_⟩, ?_⟩
  · rw [mem_frobeniusFixedSubgroup_iff_forall_entry]
    intro h; have h10 := h 1 0
    have entry10 : (twistedGL2ZMod2Rep (swapGLFinTwo (ZMod 2)) :
        Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))) 1 0 = frobLangWitnessOmega := by
      simp [twistedGL2ZMod2Rep, MulAut.conj_apply, omegaDiagGLFinTwo, swapGLFinTwo,
        Matrix.mul_apply, Fin.sum_univ_two]
    rw [entry10, pow_one] at h10
    exact frobLangWitnessOmega_sq_ne_self h10
  · let e := GaloisField.equivZmodP 2
    refine exists_frobeniusEnd_eq_conj_of_exists_map_galoisField (k := AlgebraicClosure (ZMod 2))
      2 Nat.one_pos ((algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).comp e.toRingHom)
      twistedGL2ZMod2Rep ⟨(map e.symm.toRingHom).comp (MonoidHom.id (GL (Fin 2) (ZMod 2))),
        omegaDiagGLFinTwo, fun g ↦ ?_⟩
    ext i j; simp [twistedGL2ZMod2Rep, mul_assoc]

/-- Negative rank-$2$ witness ($p = 2, n = 1$): there exists a representation
$\rho : \mathrm{Multiplicative}\;\mathbb{Z} \to \mathrm{GL}_2(\overline{\mathbb{F}}_2)$ that does
not satisfy `MonoidHom.IsFrobeniusTwistConj`. -/
theorem exists_not_isFrobeniusTwistConj_zmod2 :
    ∃ ρ : Multiplicative ℤ →* GL (Fin 2) (AlgebraicClosure (ZMod 2)),
      ¬ ρ.IsFrobeniusTwistConj 2 1 := by
  let ρ := zpowersHom (GL (Fin 2) (AlgebraicClosure (ZMod 2))) omegaDiagGLFinTwo
  refine ⟨ρ, fun ⟨A, hA⟩ ↦ ?_⟩
  have h1 := hA (Multiplicative.ofAdd 1)
  rw [show ρ (Multiplicative.ofAdd 1) = omegaDiagGLFinTwo by simp [ρ]] at h1
  have htr : (frobeniusEnd (Fin 2) (AlgebraicClosure (ZMod 2)) 2 1 omegaDiagGLFinTwo :
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))).trace =
      (omegaDiagGLFinTwo : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))).trace := by
    rw [h1, coe_mul, coe_mul, Matrix.trace_mul_comm]
    have hAA : (A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))) *
        ((A⁻¹ : GL (Fin 2) (AlgebraicClosure (ZMod 2))) :
          Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))) = 1 :=
      congr_arg Units.val (mul_inv_cancel A)
    rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  exact frobLangWitnessOmega_sq_ne_self
    (by simpa [Matrix.trace, Fin.sum_univ_two, omegaDiagGLFinTwo] using htr)
end RankTwoWitnesses

end Matrix.GeneralLinearGroup
