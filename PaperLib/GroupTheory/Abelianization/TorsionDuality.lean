/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import PaperLib.GroupTheory.Abelianization.ExponentResidual

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Roots of Unity, Pontryagin Duality for $G / G^{[n]}$, and Character Restriction Fibers

Building on `PaperLib.GroupTheory.Abelianization.ExponentResidual`, this module develops, under
standard Lean axioms, the roots-of-unity identification for `Subgroup.nTorsion Mˣ n`, finite-abelian
Pontryagin duality identifications for $G / G^{[n]}$, and the generalized Müller character
restriction fiber theory:

1. **Roots-of-unity bridges**: `Subgroup.nTorsionUnitsEquivRootsOfUnity`, finiteness, cyclicity,
   and order divisibility in integral domains (`n ≠ 0`),
   `IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity`, and the `n = 0` sharpness witness
   `IsPrimitiveRoot (0 : ℚ) 0 ∧ Infinite ↥(Subgroup.nTorsion ℚˣ 0)`.
2. **Pontryagin duality for $G / G^{[n]}$**: cyclic character isomorphism
   `(G →* C) ≃* G ⧸ Subgroup.exponentResidual G n` for finite cyclic `C` of order `n > 0`,
   functorial map `QuotientGroup.mapExponentResidual`, canonical evaluation double-dual isomorphism
   `QuotientGroup.evalNTorsionDualMulEquiv` with naturality in `G`, cyclic and domain-unit double
   dualities with `n = |Rˣ_{exp(G^ab)}|`.
3. **Subgroup restriction fibers and character sums**: generalized Müller restriction image
   isomorphism `MonoidHom.rangeDomRestrictHomNTorsionEquiv`, fiber cardinality
   `[G : H ⊔ G^{[n]}]` for both `nTorsion` and cyclic targets, and fiber character-sum evaluation
   on $H G^{[n]}$ versus $G \setminus H G^{[n]}$.

## Main definitions

* `Subgroup.nTorsionUnitsEquivRootsOfUnity`: canonical isomorphism `(Mˣ)_n ≃* rootsOfUnity n M`.
* `QuotientGroup.mapExponentResidual`: functorial map $G / G^{[n]} \to^* H / H^{[n]}$.
* `QuotientGroup.evalNTorsionDualMulEquiv`: natural double-dual isomorphism
  $G / G^{[n]} \simeq^* \mathrm{Hom}(\mathrm{Hom}(G, (M^\times)_n), M^\times)$.
* `QuotientGroup.evalCyclicDualMulEquiv`: cyclic double-dual isomorphism
  $G / G^{[n]} \simeq^* \mathrm{Hom}(\mathrm{Hom}(G, C), M^\times)$.
* `MonoidHom.unitsEquivNTorsionExponentAbelianization`: identification
  $\mathrm{Hom}(G, R^\times) \simeq^* \mathrm{Hom}(G, (R^\times)_{\mathrm{exp}(G^{\mathrm{ab}})})$.
* `QuotientGroup.evalUnitsDualMulEquiv`: domain-unit double-dual isomorphism
  $G / G^{[n]} \simeq^* \mathrm{Hom}(\mathrm{Hom}(G, R^\times), M^\times)$ for
  $n = |(R^\times)_{\mathrm{exp}(G^{\mathrm{ab}})}|$.
* `MonoidHom.rangeDomRestrictHomNTorsionEquiv`: generalized Müller restriction image isomorphism
  $\mathrm{Im}(\mathrm{res}^G_H) \simeq^* \mathrm{Hom}(H G^{[n]} / G^{[n]}, M^\times)$.

## Main results

* `Subgroup.instFiniteNTorsionUnits`, `Subgroup.instIsCyclicNTorsionUnits`,
  `Subgroup.natCard_nTorsion_units_dvd`, `IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity`,
  `Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity`,
  `Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity`,
  `Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity`.
* `MonoidHom.nonempty_monoidHom_cyclic_mulEquiv_quotientExponentResidual`,
  `MonoidHom.card_monoidHom_cyclic_eq_index_exponentResidual`,
  `QuotientGroup.evalNTorsionDualMulEquiv_naturality`,
  `QuotientGroup.nonempty_quotientExponentResidual_mulEquiv_dual_cyclic`,
  `QuotientGroup.nonempty_quotientExponentResidual_mulEquiv_dual_units`.
* `MonoidHom.nonempty_range_domRestrictHom_nTorsion_mulEquiv_map`,
  `MonoidHom.nonempty_range_domRestrictHom_cyclic_mulEquiv_map`,
  `MonoidHom.card_ker_domRestrictHom_nTorsion`, `MonoidHom.card_fiber_domRestrictHom_nTorsion`,
  `MonoidHom.card_fiber_domRestrictHom_cyclic`,
  `MonoidHom.finsum_fiber_domRestrictHom_nTorsion_of_mem`,
  `MonoidHom.finsum_fiber_domRestrictHom_nTorsion_of_notMem`,
  `MonoidHom.sum_fiber_domRestrictHom_nTorsion_eq_ite`,
  `MonoidHom.sum_fiber_domRestrictHom_nTorsion_of_mul`,
  `MonoidHom.sum_fiber_domRestrictHom_nTorsion_eq_zero_of_notMem`.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer-Verlag, New York, 2002.
  DOI: `10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, 2nd ed., Grundlehren der mathematischen
  Wissenschaften 115, Springer-Verlag, New York, 1979.
  DOI: `10.1007/978-1-4419-8638-2`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons, New York, 1990.
  DOI: `10.1002/9781118165621`.
* Benjamín García, Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
  cyclic fiber groups*, arXiv:2406.14513 (2024) (source licensed under CC BY 4.0).

## Tags

roots of unity, n-torsion, exponent residual, Pontryagin duality, character orthogonality,
subgroup restriction
-/

public section

/-! ### 1. Roots of unity and $n$-torsion unit subgroups -/

namespace Subgroup

/-- For a commutative monoid $M$, `(Mˣ)_n` equals `rootsOfUnity n M` as subgroups of $Mˣ$. -/
theorem nTorsion_units_eq_rootsOfUnity (M : Type*) [CommMonoid M] (n : ℕ) :
    nTorsion Mˣ n = rootsOfUnity n M := rfl

/-- Canonical isomorphism between `Subgroup.nTorsion Mˣ n` and `rootsOfUnity n M`. -/
@[expose]
def nTorsionUnitsEquivRootsOfUnity (M : Type*) [CommMonoid M] (n : ℕ) :
    ↥(nTorsion Mˣ n) ≃* ↥(rootsOfUnity n M) :=
  MulEquiv.subgroupCongr (nTorsion_units_eq_rootsOfUnity M n)

/-- Definitional expansion of `Subgroup.nTorsionUnitsEquivRootsOfUnity`. -/
theorem nTorsionUnitsEquivRootsOfUnity_def (M : Type*) [CommMonoid M] (n : ℕ) :
    nTorsionUnitsEquivRootsOfUnity M n =
      MulEquiv.subgroupCongr (nTorsion_units_eq_rootsOfUnity M n) := rfl

@[simp, grind =]
theorem coe_nTorsionUnitsEquivRootsOfUnity_apply (M : Type*) [CommMonoid M] (n : ℕ)
    (x : ↥(nTorsion Mˣ n)) :
    ((nTorsionUnitsEquivRootsOfUnity M n x : rootsOfUnity n M) : Mˣ) = (x : Mˣ) := rfl

@[simp, grind =]
theorem coe_nTorsionUnitsEquivRootsOfUnity_symm_apply (M : Type*) [CommMonoid M] (n : ℕ)
    (y : ↥(rootsOfUnity n M)) :
    (((nTorsionUnitsEquivRootsOfUnity M n).symm y : nTorsion Mˣ n) : Mˣ) = (y : Mˣ) := rfl

/-- For an integral domain $R$ and $n \ne 0$, `(Rˣ)_n` is finite. -/
instance instFiniteNTorsionUnits (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) [NeZero n] :
    Finite ↥(nTorsion Rˣ n) :=
  Finite.of_equiv ↥(rootsOfUnity n R) (nTorsionUnitsEquivRootsOfUnity R n).symm.toEquiv

/-- For an integral domain $R$ and $n \ne 0$, `(Rˣ)_n` is cyclic. -/
instance instIsCyclicNTorsionUnits (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) [NeZero n] :
    IsCyclic ↥(nTorsion Rˣ n) :=
  ((nTorsionUnitsEquivRootsOfUnity R n).isCyclic).mpr (rootsOfUnity.isCyclic R n)

/-- For an integral domain $R$ and $n \ne 0$, `(nTorsion Rˣ n : Set Rˣ)` is finite. -/
theorem finite_coe_nTorsion_units (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} (hn : n ≠ 0) :
    (nTorsion Rˣ n : Set Rˣ).Finite :=
  have _ : NeZero n := ⟨hn⟩
  Set.finite_coe_iff.mp (instFiniteNTorsionUnits R n)

/-- For an integral domain $R$ and $n \ne 0$, $|(Rˣ)_n|$ divides $n$. -/
theorem natCard_nTorsion_units_dvd (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) [NeZero n] :
    Nat.card ↥(nTorsion Rˣ n) ∣ n := by
  rw [← IsCyclic.exponent_eq_card]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext
      (mem_nTorsion_iff.mp x.property)

/-- When $M$ has enough $n$-th roots of unity ($n \ne 0$), `nTorsion Mˣ n` is finite. -/
theorem finite_nTorsion_units_of_hasEnoughRootsOfUnity (M : Type*) [CommMonoid M] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity M n] : Finite ↥(nTorsion Mˣ n) :=
  Finite.of_equiv ↥(rootsOfUnity n M) (nTorsionUnitsEquivRootsOfUnity M n).symm.toEquiv

/-- When $M$ has enough $n$-th roots of unity, `nTorsion Mˣ n` is cyclic. -/
theorem isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity (M : Type*) [CommMonoid M] (n : ℕ)
    [HasEnoughRootsOfUnity M n] : IsCyclic ↥(nTorsion Mˣ n) :=
  ((nTorsionUnitsEquivRootsOfUnity M n).isCyclic).mpr
    (HasEnoughRootsOfUnity.rootsOfUnity_isCyclic M n)

/-- When $M$ has enough $n$-th roots of unity ($n \ne 0$), $|(Mˣ)_n| = n$. -/
theorem natCard_nTorsion_units_of_hasEnoughRootsOfUnity (M : Type*) [CommMonoid M] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity M n] : Nat.card ↥(nTorsion Mˣ n) = n := by
  rw [Nat.card_congr (nTorsionUnitsEquivRootsOfUnity M n).toEquiv]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity M n

/-- Sharpness witness at $n = 0$: `IsPrimitiveRoot (0 : ℚ) 0` holds, while
`Subgroup.nTorsion ℚˣ 0 = ⊤` is infinite. -/
theorem isPrimitiveRoot_zero_and_infinite_nTorsion_rat_units :
    IsPrimitiveRoot (0 : ℚ) 0 ∧ Infinite ↥(nTorsion ℚˣ 0) :=
  ⟨⟨by simp, fun l hl ↦ by
    rcases l with _ | l
    · rfl
    · simp at hl⟩, infinite_nTorsion_rat_units_zero⟩

end Subgroup

/-- For an integral domain $R$ and $n \ne 0$, `R` contains a primitive $n$-th root of unity if and
only if `HasEnoughRootsOfUnity R n` holds. -/
theorem IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity (R : Type*) [CommRing R] [IsDomain R]
    (n : ℕ) [NeZero n] : (∃ ζ : R, IsPrimitiveRoot ζ n) ↔ HasEnoughRootsOfUnity R n :=
  ⟨fun h ↦ ⟨h, rootsOfUnity.isCyclic R n⟩, fun h ↦ h.prim⟩

/-! ### 2. Pontryagin duality for $G / G^{[n]}$ and unit groups -/

section PontryaginDuality

private noncomputable def cyclicEquivAlgebraicClosureNTorsion {n : ℕ} [NeZero n]
    (C : Type*) [CommGroup C] [IsCyclic C] (hC : Nat.card C = n) :
    C ≃* ↥(Subgroup.nTorsion (AlgebraicClosure ℚ)ˣ n) :=
  let _ : Finite C := Nat.finite_of_card_ne_zero (hC.symm ▸ NeZero.ne n)
  let _ : HasEnoughRootsOfUnity (AlgebraicClosure ℚ) n :=
    IsSepClosed.hasEnoughRootsOfUnity (AlgebraicClosure ℚ) n
  mulEquivOfCyclicCardEq
    (hC.trans
      (Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity (AlgebraicClosure ℚ) n).symm)

/-- For any group $G$ with finite abelianization, $n \ne 0$, and any finite cyclic group $C$ of
order $n$, $\mathrm{Hom}(G, C) \simeq^* G / G^{[n]}$. -/
theorem MonoidHom.nonempty_monoidHom_cyclic_mulEquiv_quotientExponentResidual (G : Type*) [Group G]
    [Finite (Group.Abelianization G)] {n : ℕ} [NeZero n] (C : Type*) [CommGroup C] [IsCyclic C]
    (hC : Nat.card C = n) :
    Nonempty ((G →* C) ≃* (G ⧸ Subgroup.exponentResidual G n)) := by
  let K := AlgebraicClosure ℚ
  let cQ : CommGroup (G ⧸ Subgroup.exponentResidual G n) :=
    { toGroup := inferInstance, mul_comm := IsMulCommutative.is_comm.comm }
  have hQ_roots : HasEnoughRootsOfUnity K (Monoid.exponent (G ⧸ Subgroup.exponentResidual G n)) :=
    @HasEnoughRootsOfUnity.of_dvd K _ _ n _ (Subgroup.exponent_quotient_exponentResidual_dvd G n)
      (IsSepClosed.hasEnoughRootsOfUnity K n)
  have eC : C ≃* ↥(Subgroup.nTorsion Kˣ n) := cyclicEquivAlgebraicClosureNTorsion C hC
  have eHom : (G →* C) ≃* (G ⧸ Subgroup.exponentResidual G n →* Kˣ) :=
    (eC.monoidHomCongrRight).trans (MonoidHom.monoidHomNTorsionEquivQuotientTarget G Kˣ n)
  obtain ⟨eDual⟩ := @CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (G ⧸ Subgroup.exponentResidual G n) K cQ _ _ hQ_roots
  exact ⟨eHom.trans eDual⟩

/-- The cardinality of $\mathrm{Hom}(G, C)$ for finite cyclic $C$ of order $n \ne 0$ equals
$[G : G^{[n]}]$. -/
theorem MonoidHom.card_monoidHom_cyclic_eq_index_exponentResidual (G : Type*) [Group G]
    [Finite (Group.Abelianization G)] {n : ℕ} [NeZero n] (C : Type*) [CommGroup C] [IsCyclic C]
    (hC : Nat.card C = n) :
    Nat.card (G →* C) = (Subgroup.exponentResidual G n).index := by
  obtain ⟨e⟩ := nonempty_monoidHom_cyclic_mulEquiv_quotientExponentResidual G C hC
  exact Nat.card_congr e.toEquiv

namespace QuotientGroup

/-- Functorial induced homomorphism $G / G^{[n]} \to^* H / H^{[n]}$ associated to
$f : G \to^* H$. -/
@[expose]
def mapExponentResidual {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    G ⧸ Subgroup.exponentResidual G n →* H ⧸ Subgroup.exponentResidual H n :=
  map (Subgroup.exponentResidual G n) (Subgroup.exponentResidual H n) f
    (Subgroup.map_le_iff_le_comap.mp (Subgroup.map_exponentResidual_le f n))

/-- Definitional expansion of `QuotientGroup.mapExponentResidual`. -/
theorem mapExponentResidual_def {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    mapExponentResidual f n =
      map (Subgroup.exponentResidual G n) (Subgroup.exponentResidual H n) f
        (Subgroup.map_le_iff_le_comap.mp (Subgroup.map_exponentResidual_le f n)) := rfl

@[simp, grind =]
theorem mapExponentResidual_mk {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ) (g : G) :
    mapExponentResidual f n (g : G ⧸ Subgroup.exponentResidual G n) =
      (f g : H ⧸ Subgroup.exponentResidual H n) := rfl

@[simp, grind =]
theorem mapExponentResidual_id (G : Type*) [Group G] (n : ℕ) :
    mapExponentResidual (MonoidHom.id G) n = MonoidHom.id (G ⧸ Subgroup.exponentResidual G n) :=
  hom_ext_exponentResidual fun _ ↦ rfl

@[simp, grind =]
theorem mapExponentResidual_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (g : H →* K) (f : G →* H) (n : ℕ) :
    mapExponentResidual (g.comp f) n =
      (mapExponentResidual g n).comp (mapExponentResidual f n) :=
  hom_ext_exponentResidual fun _ ↦ rfl

/-- **Canonical evaluation double-dual isomorphism**: for $G$ with finite abelianization and $M$
with enough $n$-th roots of unity ($n \ne 0$), $G / G^{[n]} \simeq^*
\mathrm{Hom}(\mathrm{Hom}(G, (M^\times)_n), M^\times)$ via evaluation at group elements. -/
@[expose]
noncomputable def evalNTorsionDualMulEquiv (G M : Type*) [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] :
    (G ⧸ Subgroup.exponentResidual G n) ≃*
      ((G →* ↥(Subgroup.nTorsion Mˣ n)) →* Mˣ) :=
  let cQ : CommGroup (G ⧸ Subgroup.exponentResidual G n) :=
    { toGroup := inferInstance, mul_comm := IsMulCommutative.is_comm.comm }
  have hQ_roots : HasEnoughRootsOfUnity M (Monoid.exponent (G ⧸ Subgroup.exponentResidual G n)) :=
    HasEnoughRootsOfUnity.of_dvd M (Subgroup.exponent_quotient_exponentResidual_dvd G n)
  let e₁ := MonoidHom.monoidHomNTorsionEquivQuotientTarget G Mˣ n
  let e₂ := @CommGroup.monoidHomMonoidHomEquiv
    (G ⧸ Subgroup.exponentResidual G n) M cQ _ _ hQ_roots
  e₂.symm.trans e₁.symm.monoidHomCongrLeft

/-- Definitional expansion of `QuotientGroup.evalNTorsionDualMulEquiv` on cosets. -/
theorem evalNTorsionDualMulEquiv_def (G M : Type*) [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n]
    (g : G) (φ : G →* ↥(Subgroup.nTorsion Mˣ n)) :
    evalNTorsionDualMulEquiv G M n (mk' (Subgroup.exponentResidual G n) g) φ = (φ g : Mˣ) := rfl

@[simp, grind =]
theorem evalNTorsionDualMulEquiv_mk_apply (G M : Type*) [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n]
    (g : G) (φ : G →* ↥(Subgroup.nTorsion Mˣ n)) :
    evalNTorsionDualMulEquiv G M n (g : G ⧸ Subgroup.exponentResidual G n) φ = (φ g : Mˣ) := rfl

/-- **Naturality of `evalNTorsionDualMulEquiv`**: intertwines `mapExponentResidual f n` with
double precomposition along $f : G \to^* H$. -/
theorem evalNTorsionDualMulEquiv_naturality {G H : Type*} (M : Type*) [Group G] [Group H]
    [Finite (Group.Abelianization G)] [Finite (Group.Abelianization H)] [CommMonoid M] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity M n] (f : G →* H) (q : G ⧸ Subgroup.exponentResidual G n)
    (ψ : H →* ↥(Subgroup.nTorsion Mˣ n)) :
    evalNTorsionDualMulEquiv H M n (mapExponentResidual f n q) ψ =
      evalNTorsionDualMulEquiv G M n q (ψ.comp f) := by
  refine induction_on q fun g ↦ ?_
  rw [mapExponentResidual_mk, evalNTorsionDualMulEquiv_mk_apply, evalNTorsionDualMulEquiv_mk_apply]
  rfl

/-- Given $e : C \simeq^* (M^\times)_n$ ($n \ne 0$, `[HasEnoughRootsOfUnity M n]`),
$G / G^{[n]} \simeq^* \mathrm{Hom}(\mathrm{Hom}(G, C), M^\times)$. -/
@[expose]
noncomputable def evalCyclicDualMulEquiv (G M C : Type*) [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] [CommGroup C]
    (e : C ≃* ↥(Subgroup.nTorsion Mˣ n)) :
    (G ⧸ Subgroup.exponentResidual G n) ≃* ((G →* C) →* Mˣ) :=
  (evalNTorsionDualMulEquiv G M n).trans
    ((e.monoidHomCongrRight (M := G)).monoidHomCongrLeft (N := Mˣ)).symm

/-- Definitional expansion of `QuotientGroup.evalCyclicDualMulEquiv` on cosets. -/
theorem evalCyclicDualMulEquiv_def (G M C : Type*) [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] [CommGroup C]
    (e : C ≃* ↥(Subgroup.nTorsion Mˣ n)) (g : G) (φ : G →* C) :
    evalCyclicDualMulEquiv G M C n e (mk' (Subgroup.exponentResidual G n) g) φ =
      (e (φ g) : Mˣ) := rfl

@[simp, grind =]
theorem evalCyclicDualMulEquiv_mk_apply (G M C : Type*) [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] [CommGroup C]
    (e : C ≃* ↥(Subgroup.nTorsion Mˣ n)) (g : G) (φ : G →* C) :
    evalCyclicDualMulEquiv G M C n e (g : G ⧸ Subgroup.exponentResidual G n) φ =
      (e (φ g) : Mˣ) := rfl

/-- For finite cyclic $C$ of order $n \ne 0$ and $M$ with enough $n$-th roots of unity,
$\mathrm{Hom}(\mathrm{Hom}(G, C), M^\times) \simeq^* G / G^{[n]}$. -/
theorem nonempty_quotientExponentResidual_mulEquiv_dual_cyclic (G M C : Type*) [Group G]
    [Finite (Group.Abelianization G)] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
    [CommGroup C] [IsCyclic C] (hC : Nat.card C = n) :
    Nonempty ((G ⧸ Subgroup.exponentResidual G n) ≃* ((G →* C) →* Mˣ)) := by
  let _ : Finite C := Nat.finite_of_card_ne_zero (hC.symm ▸ NeZero.ne n)
  have hcard_nt : Nat.card ↥(Subgroup.nTorsion Mˣ n) = n :=
    Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity M n
  have hcyc : IsCyclic ↥(Subgroup.nTorsion Mˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity M n
  exact ⟨evalCyclicDualMulEquiv G M C n (mulEquivOfCyclicCardEq (hC.trans hcard_nt.symm))⟩

end QuotientGroup

/-- Every homomorphism $G \to^* R^\times$ lands in $(R^\times)_{\mathrm{exp}(G^{\mathrm{ab}})}$. -/
@[expose]
noncomputable def MonoidHom.unitsEquivNTorsionExponentAbelianization (G R : Type*) [Group G]
    [CommMonoid R] :
    (G →* Rˣ) ≃* (G →* ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))) where
  toFun φ := φ.codRestrict _ fun g ↦ by
    rw [Subgroup.mem_nTorsion_iff, ← map_pow]
    have hpow : g ^ Monoid.exponent (Group.Abelianization G) ∈ _root_.commutator G := by
      rw [← Group.Abelianization.of_eq_one_iff, map_pow, Monoid.pow_exponent_eq_one]
    exact MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker φ hpow)
  invFun ψ := (Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))).subtype.comp ψ
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `MonoidHom.unitsEquivNTorsionExponentAbelianization`. -/
theorem MonoidHom.unitsEquivNTorsionExponentAbelianization_def (G R : Type*) [Group G]
    [CommMonoid R] (φ : G →* Rˣ) (g : G) :
    (MonoidHom.unitsEquivNTorsionExponentAbelianization G R φ g : Rˣ) = φ g := rfl

@[simp, grind =]
theorem MonoidHom.coe_unitsEquivNTorsionExponentAbelianization_apply (G R : Type*) [Group G]
    [CommMonoid R] (φ : G →* Rˣ) (g : G) :
    (MonoidHom.unitsEquivNTorsionExponentAbelianization G R φ g : Rˣ) = φ g := rfl

@[simp, grind =]
theorem MonoidHom.unitsEquivNTorsionExponentAbelianization_symm_apply (G R : Type*) [Group G]
    [CommMonoid R]
    (ψ : G →* ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))) (g : G) :
    (MonoidHom.unitsEquivNTorsionExponentAbelianization G R).symm ψ g = (ψ g : Rˣ) := rfl

namespace QuotientGroup

section UnitsDual

variable (G R M : Type*) [Group G] [Finite (Group.Abelianization G)] [CommRing R] [IsDomain R]
  [CommMonoid M]

/-- Given an integral domain $R$, $M$ with enough $n$-th roots of unity for
$n = |(R^\times)_{\mathrm{exp}(G^{\mathrm{ab}})}|$, and
$\iota : (R^\times)_{\mathrm{exp}(G^{\mathrm{ab}})} \simeq^* (M^\times)_n$, $G / G^{[n]}$ is
isomorphic to $\mathrm{Hom}(\mathrm{Hom}(G, R^\times), M^\times)$. -/
@[expose]
noncomputable def evalUnitsDualMulEquiv
    (hM : HasEnoughRootsOfUnity M
      (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))))
    (ι : ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))) ≃*
      ↥(Subgroup.nTorsion Mˣ
        (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))))) :
    (G ⧸ Subgroup.exponentResidual G
      (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))))) ≃*
      ((G →* Rˣ) →* Mˣ) :=
  let _ : NeZero (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))) :=
    ⟨Nat.card_pos.ne'⟩
  (@evalCyclicDualMulEquiv G M _ _ _ _ _ _ hM _ ι).trans
    ((MonoidHom.unitsEquivNTorsionExponentAbelianization G R).monoidHomCongrLeft (N := Mˣ)).symm

/-- Definitional expansion of `QuotientGroup.evalUnitsDualMulEquiv` on cosets. -/
theorem evalUnitsDualMulEquiv_def
    (hM : HasEnoughRootsOfUnity M
      (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))))
    (ι : ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))) ≃*
      ↥(Subgroup.nTorsion Mˣ
        (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))))))
    (g : G) (φ : G →* Rˣ) :
    evalUnitsDualMulEquiv G R M hM ι (mk' (Subgroup.exponentResidual G _) g) φ =
      (ι (MonoidHom.unitsEquivNTorsionExponentAbelianization G R φ g) : Mˣ) := rfl

@[simp, grind =]
theorem evalUnitsDualMulEquiv_mk_apply
    (hM : HasEnoughRootsOfUnity M
      (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G)))))
    (ι : ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))) ≃*
      ↥(Subgroup.nTorsion Mˣ
        (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))))))
    (g : G) (φ : G →* Rˣ) :
    evalUnitsDualMulEquiv G R M hM ι (g : G ⧸ Subgroup.exponentResidual G _) φ =
      (ι (MonoidHom.unitsEquivNTorsionExponentAbelianization G R φ g) : Mˣ) := rfl

/-- For an integral domain $R$, a group $G$ with finite abelianization, and
$n = |(R^\times)_{\mathrm{exp}(G^{\mathrm{ab}})}|$, any $M$ with enough $n$-th roots of unity
satisfies $\mathrm{Hom}(\mathrm{Hom}(G, R^\times), M^\times) \simeq^* G / G^{[n]}$. -/
theorem nonempty_quotientExponentResidual_mulEquiv_dual_units
    [hM : HasEnoughRootsOfUnity M
      (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))))] :
    Nonempty ((G ⧸ Subgroup.exponentResidual G
      (Nat.card ↥(Subgroup.nTorsion Rˣ (Monoid.exponent (Group.Abelianization G))))) ≃*
      ((G →* Rˣ) →* Mˣ)) := by
  set e := Monoid.exponent (Group.Abelianization G)
  set n := Nat.card ↥(Subgroup.nTorsion Rˣ e)
  let _ : NeZero n := ⟨Nat.card_pos.ne'⟩
  have hcard_M : Nat.card ↥(Subgroup.nTorsion Mˣ n) = n :=
    Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity M n
  have hcyc_M : IsCyclic ↥(Subgroup.nTorsion Mˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity M n
  exact ⟨evalUnitsDualMulEquiv G R M hM (mulEquivOfCyclicCardEq hcard_M.symm)⟩

end UnitsDual

end QuotientGroup

end PontryaginDuality

/-! ### 3. Subgroup character restriction fibers and generalized Müller lemma -/

namespace MonoidHom

section RestrictionFiber

private lemma normal_sup_exponentResidual {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    (H ⊔ Subgroup.exponentResidual G n).Normal :=
  Subgroup.Normal.of_commutator_le G
    ((Subgroup.commutator_le_exponentResidual G n).trans le_sup_right)

private lemma isMulCommutative_quotient_sup_exponentResidual {G : Type*} [Group G]
    (H : Subgroup G) (n : ℕ) :
    let _ := normal_sup_exponentResidual H n
    IsMulCommutative (G ⧸ (H ⊔ Subgroup.exponentResidual G n)) :=
  let _ := normal_sup_exponentResidual H n
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    ((Subgroup.commutator_le_exponentResidual G n).trans le_sup_right)

private lemma quotientMap_sup_exponentResidual_surjective {G : Type*} [Group G]
    (H : Subgroup G) (n : ℕ) :
    let _ := normal_sup_exponentResidual H n
    Function.Surjective (QuotientGroup.map (Subgroup.exponentResidual G n)
      (H ⊔ Subgroup.exponentResidual G n) (MonoidHom.id G) le_sup_right) := by
  let _ := normal_sup_exponentResidual H n
  exact fun q ↦ QuotientGroup.induction_on q fun g ↦ ⟨QuotientGroup.mk' _ g, rfl⟩

private lemma finite_quotient_sup_exponentResidual {G : Type*} [Group G]
    [Finite (Group.Abelianization G)] (H : Subgroup G) (n : ℕ) :
    let _ := normal_sup_exponentResidual H n
    Finite (G ⧸ (H ⊔ Subgroup.exponentResidual G n)) :=
  let _ := normal_sup_exponentResidual H n
  Finite.of_surjective _ (quotientMap_sup_exponentResidual_surjective H n)

private lemma hasEnoughRootsOfUnity_quotient_sup_exponentResidual {G M : Type*} [Group G]
    [CommMonoid M] (H : Subgroup G) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] :
    let _ := normal_sup_exponentResidual H n
    HasEnoughRootsOfUnity M (Monoid.exponent (G ⧸ (H ⊔ Subgroup.exponentResidual G n))) :=
  let _ := normal_sup_exponentResidual H n
  HasEnoughRootsOfUnity.of_dvd M
    ((MonoidHom.exponent_dvd (quotientMap_sup_exponentResidual_surjective H n)).trans
      (Subgroup.exponent_quotient_exponentResidual_dvd G n))

private def subtypeFiberEquivKer {A B : Type*} [Group A] [Group B] (f : A →* B) (a₀ : A) :
    {a : A // f a = f a₀} ≃ f.ker where
  toFun := fun ⟨a, ha⟩ ↦ ⟨a₀⁻¹ * a, by rw [mem_ker, map_mul, map_inv, ha, inv_mul_cancel]⟩
  invFun := fun ⟨x, hx⟩ ↦ ⟨a₀ * x, by rw [map_mul, mem_ker.mp hx, mul_one]⟩
  left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (mul_inv_cancel_left a₀ a)
  right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_mul_cancel_left a₀ x)

private def domRestrictHomKerEquivQuotientUnits {G M : Type*} [Group G] [CommMonoid M]
    (H : Subgroup G) (n : ℕ) :
    let _ := normal_sup_exponentResidual H n
    (domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)).ker ≃*
      (G ⧸ (H ⊔ Subgroup.exponentResidual G n) →* Mˣ) :=
  let _ := normal_sup_exponentResidual H n
  { toFun := fun χ ↦ QuotientGroup.lift (H ⊔ Subgroup.exponentResidual G n)
      ((Subgroup.nTorsion Mˣ n).subtype.comp χ.val) (sup_le
        (fun h hh ↦ by
          have hmem := DFunLike.congr_fun (mem_ker.mp χ.property) ⟨h, hh⟩
          simpa using congrArg Subtype.val hmem)
        ((Subgroup.exponentResidual_le_ker_iff _).mpr fun g ↦
          Subgroup.mem_nTorsion_iff.mp (χ.val g).property))
    invFun := fun θ ↦
      ⟨(θ.comp (QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n))).codRestrict _ fun g ↦ by
        rw [Subgroup.mem_nTorsion_iff, ← map_pow]
        have hmk : QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n) (g ^ n) = 1 :=
          (QuotientGroup.eq_one_iff (g ^ n)).mpr
            (Subgroup.mem_sup_right (Subgroup.pow_mem_exponentResidual G n g))
        rw [MonoidHom.comp_apply, hmk, map_one],
        mem_ker.mpr (MonoidHom.ext fun ⟨h, hh⟩ ↦ Subtype.ext (by
          have h1 : QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n) h = 1 :=
            (QuotientGroup.eq_one_iff h).mpr (Subgroup.mem_sup_left hh)
          change θ (QuotientGroup.mk' _ h) = 1
          rw [h1, map_one]))⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun θ ↦ MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl
    map_mul' := fun _ _ ↦ MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl }

/-- **Generalized Müller restriction image isomorphism**: for $G$ with finite abelianization,
$H \le G$, $n \ne 0$, and $M$ with enough $n$-th roots of unity,
$\mathrm{Im}(\mathrm{res}^G_H) \simeq^* \mathrm{Hom}(H G^{[n]} / G^{[n]}, M^\times)$. -/
@[expose]
noncomputable def rangeDomRestrictHomNTorsionEquiv {G M : Type*} [Group G]
    [Finite (Group.Abelianization G)] [CommMonoid M] (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity M n] :
    (domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)).range ≃*
      (↥(H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n))) →* Mˣ) :=
  let Q := G ⧸ Subgroup.exponentResidual G n
  let K : Subgroup Q := H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n))
  let qH : H →* ↥K :=
    ((QuotientGroup.mk' (Subgroup.exponentResidual G n)).domRestrict H).codRestrict _
      fun h ↦ Subgroup.mem_map_of_mem _ h.property
  let injH : (K →* Mˣ) →* (H →* ↥(Subgroup.nTorsion Mˣ n)) :=
    { toFun := fun α ↦ (α.comp qH).codRestrict _ fun h ↦ by
        rw [Subgroup.mem_nTorsion_iff, comp_apply, ← map_pow]
        have hqn : qH h ^ n = 1 := Subtype.ext (Subgroup.pow_mk_exponentResidual_eq_one G n _)
        rw [hqn, map_one]
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective injH := fun α β hab ↦ MonoidHom.ext fun x ↦ by
    rcases x with ⟨q, h, hh, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun hab ⟨h, hh⟩)
  have hrange : (domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)).range = injH.range := by
    let cQ : CommGroup Q := { toGroup := inferInstance, mul_comm := IsMulCommutative.is_comm.comm }
    have hQ_roots : HasEnoughRootsOfUnity M (Monoid.exponent Q) :=
      HasEnoughRootsOfUnity.of_dvd M (Subgroup.exponent_quotient_exponentResidual_dvd G n)
    let eQ : (G →* ↥(Subgroup.nTorsion Mˣ n)) ≃* (Q →* Mˣ) :=
      monoidHomNTorsionEquivQuotientTarget G Mˣ n
    have hcomp : ∀ φ : G →* ↥(Subgroup.nTorsion Mˣ n),
        domRestrictHom H ↥(Subgroup.nTorsion Mˣ n) φ = injH (domRestrictHom K Mˣ (eQ φ)) :=
      fun φ ↦ MonoidHom.ext fun h ↦ Subtype.ext rfl
    have hsurj : Function.Surjective (domRestrictHom K Mˣ : (Q →* Mˣ) →* (K →* Mˣ)) :=
      @MonoidHom.domRestrict_surjective Q M cQ _ _ hQ_roots K
    ext ψ; simp only [mem_range]
    refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨domRestrictHom K Mˣ (eQ φ), hφ ▸ (hcomp φ).symm⟩, ?_⟩
    rintro ⟨α, rfl⟩; obtain ⟨η, rfl⟩ := hsurj α
    exact ⟨eQ.symm η, by rw [hcomp, MulEquiv.apply_symm_apply]⟩
  (MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hinj).symm

/-- For $G$ with finite abelianization, $H \le G$, $n \ne 0$, and $M$ with enough $n$-th roots of
unity, `MonoidHom.rangeDomRestrictHomNTorsionEquiv` maps $\psi = \phi|_H$ to the unique
homomorphism on $H G^{[n]} / G^{[n]}$ agreeing with $\phi$ on $H$. -/
@[simp, grind =]
theorem rangeDomRestrictHomNTorsionEquiv_apply {G M : Type*} [Group G]
    [Finite (Group.Abelianization G)] [CommMonoid M] (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity M n] (φ : G →* ↥(Subgroup.nTorsion Mˣ n)) (h : H) :
    rangeDomRestrictHomNTorsionEquiv H n
        ⟨φ.domRestrict H, φ, rfl⟩
        ⟨(h.val : G ⧸ Subgroup.exponentResidual G n), Subgroup.mem_map_of_mem _ h.property⟩ =
      (φ h : Mˣ) := by
  let K : Subgroup (G ⧸ Subgroup.exponentResidual G n) :=
    H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n))
  let α : K →* Mˣ := domRestrictHom K Mˣ (monoidHomNTorsionEquivQuotientTarget G Mˣ n φ)
  have heq : rangeDomRestrictHomNTorsionEquiv H n ⟨φ.domRestrict H, φ, rfl⟩ = α := by
    rw [rangeDomRestrictHomNTorsionEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
    exact Subtype.ext (MonoidHom.ext fun _ ↦ Subtype.ext rfl)
  rw [heq]
  rfl

/-- $\mathrm{Im}(\mathrm{res}^G_H : \mathrm{Hom}(G, (M^\times)_n) \to^*
\mathrm{Hom}(H, (M^\times)_n)) \simeq^* H G^{[n]} / G^{[n]}$. -/
theorem nonempty_range_domRestrictHom_nTorsion_mulEquiv_map {G M : Type*} [Group G]
    [Finite (Group.Abelianization G)] [CommMonoid M] (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity M n] :
    Nonempty ((domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)).range ≃*
      ↥(H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n)))) := by
  let Q := G ⧸ Subgroup.exponentResidual G n
  let K : Subgroup Q := H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n))
  let cQ : CommGroup Q := { toGroup := inferInstance, mul_comm := IsMulCommutative.is_comm.comm }
  let cK : CommGroup K := @Subgroup.toCommGroup Q cQ K
  have hK_exp : @Monoid.exponent K cK.toMonoid ∣ n :=
    (@Monoid.exponent_submonoid_dvd Q cQ.toMonoid K.toSubmonoid).trans
      (Subgroup.exponent_quotient_exponentResidual_dvd G n)
  have hK_roots : HasEnoughRootsOfUnity M (@Monoid.exponent K cK.toMonoid) :=
    HasEnoughRootsOfUnity.of_dvd M hK_exp
  obtain ⟨eK⟩ := @CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity K M cK _ _ hK_roots
  exact ⟨(rangeDomRestrictHomNTorsionEquiv H n).trans eK⟩

/-- For finite cyclic $C$ of order $n \ne 0$,
$\mathrm{Im}(\mathrm{res}^G_H : \mathrm{Hom}(G, C) \to^* \mathrm{Hom}(H, C)) \simeq^*
H G^{[n]} / G^{[n]}$. -/
theorem nonempty_range_domRestrictHom_cyclic_mulEquiv_map {G C : Type*} [Group G]
    [Finite (Group.Abelianization G)] (H : Subgroup G) {n : ℕ} [NeZero n] [CommGroup C] [IsCyclic C]
    (hC : Nat.card C = n) :
    Nonempty ((domRestrictHom H C).range ≃*
      ↥(H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n)))) := by
  let K := AlgebraicClosure ℚ
  have _ : HasEnoughRootsOfUnity K n := IsSepClosed.hasEnoughRootsOfUnity K n
  have eC : C ≃* ↥(Subgroup.nTorsion Kˣ n) := cyclicEquivAlgebraicClosureNTorsion C hC
  let eG : (G →* C) ≃* (G →* ↥(Subgroup.nTorsion Kˣ n)) := eC.monoidHomCongrRight
  let eH : (H →* C) ≃* (H →* ↥(Subgroup.nTorsion Kˣ n)) := eC.monoidHomCongrRight
  have hcomm : eH.toMonoidHom.comp (domRestrictHom H C) =
      (domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).comp eG.toMonoidHom :=
    MonoidHom.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl
  have hrange : (domRestrictHom H C).range.map eH.toMonoidHom =
      (domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range := by
    rw [MonoidHom.map_range, hcomm, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr eG.surjective, Subgroup.map_top]
  let eRng : (domRestrictHom H C).range ≃*
      (domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range :=
    (Subgroup.equivMapOfInjective _ eH.toMonoidHom eH.injective).trans
      (MulEquiv.subgroupCongr hrange)
  obtain ⟨eMap⟩ := nonempty_range_domRestrictHom_nTorsion_mulEquiv_map (M := K) H n
  exact ⟨eRng.trans eMap⟩

/-- $|\ker(\mathrm{res}^G_H : \mathrm{Hom}(G, (M^\times)_n) \to^* \mathrm{Hom}(H, (M^\times)_n))| =
[G : H G^{[n]}]$. -/
theorem card_ker_domRestrictHom_nTorsion {G M : Type*} [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (H : Subgroup G) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] :
    Nat.card (domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)).ker =
      (H ⊔ Subgroup.exponentResidual G n).index := by
  let _ := normal_sup_exponentResidual H n
  let Q := G ⧸ (H ⊔ Subgroup.exponentResidual G n)
  let cQ : CommGroup Q :=
    { toGroup := inferInstance
      mul_comm := (isMulCommutative_quotient_sup_exponentResidual H n).is_comm.comm }
  have hfin : Finite Q := finite_quotient_sup_exponentResidual H n
  have hroots : @HasEnoughRootsOfUnity M _ (@Monoid.exponent Q cQ.toMonoid) :=
    hasEnoughRootsOfUnity_quotient_sup_exponentResidual H n
  rw [Nat.card_congr (domRestrictHomKerEquivQuotientUnits H n).toEquiv]
  exact @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q M cQ hfin _ hroots

/-- **Generalized Müller fiber cardinality**: for $\psi \in \mathrm{Im}(\mathrm{res}^G_H)$,
$|\{\phi \in \mathrm{Hom}(G, (M^\times)_n) \mid \phi|_H = \psi\}| = [G : H G^{[n]}]$. -/
theorem card_fiber_domRestrictHom_nTorsion {G M : Type*} [Group G] [Finite (Group.Abelianization G)]
    [CommMonoid M] (H : Subgroup G) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n]
    {ψ : H →* ↥(Subgroup.nTorsion Mˣ n)}
    (hψ : ψ ∈ (domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)).range) :
    Nat.card {φ : G →* ↥(Subgroup.nTorsion Mˣ n) // φ.domRestrict H = ψ} =
      (H ⊔ Subgroup.exponentResidual G n).index := by
  obtain ⟨φ₀, rfl⟩ := hψ
  let f := domRestrictHom H ↥(Subgroup.nTorsion Mˣ n)
  change Nat.card {φ : G →* ↥(Subgroup.nTorsion Mˣ n) // f φ = f φ₀} = _
  rw [Nat.card_congr (subtypeFiberEquivKer f φ₀), card_ker_domRestrictHom_nTorsion]

/-- **Generalized Müller fiber cardinality for cyclic targets**: for finite cyclic $C$ of order
$n \ne 0$ and $\psi \in \mathrm{Im}(\mathrm{res}^G_H)$,
$|\{\phi \in \mathrm{Hom}(G, C) \mid \phi|_H = \psi\}| = [G : H G^{[n]}]$. -/
theorem card_fiber_domRestrictHom_cyclic {G C : Type*} [Group G] [Finite (Group.Abelianization G)]
    (H : Subgroup G) {n : ℕ} [NeZero n] [CommGroup C] [IsCyclic C]
    (hC : Nat.card C = n) {ψ : H →* C} (hψ : ψ ∈ (domRestrictHom H C).range) :
    Nat.card {φ : G →* C // φ.domRestrict H = ψ} =
      (H ⊔ Subgroup.exponentResidual G n).index := by
  let K := AlgebraicClosure ℚ
  have _ : HasEnoughRootsOfUnity K n := IsSepClosed.hasEnoughRootsOfUnity K n
  have eC : C ≃* ↥(Subgroup.nTorsion Kˣ n) := cyclicEquivAlgebraicClosureNTorsion C hC
  obtain ⟨φ₀, rfl⟩ := hψ
  let eFib : {φ : G →* C // φ.domRestrict H = (domRestrictHom H C) φ₀} ≃
      {φ : G →* ↥(Subgroup.nTorsion Kˣ n) //
        φ.domRestrict H = (eC.monoidHomCongrRight φ₀).domRestrict H} :=
    { toFun := fun ⟨φ, hφ⟩ ↦ ⟨eC.monoidHomCongrRight φ, MonoidHom.ext fun h ↦
        congrArg eC (DFunLike.congr_fun hφ h)⟩
      invFun := fun ⟨φ, hφ⟩ ↦ ⟨eC.monoidHomCongrRight.symm φ, MonoidHom.ext fun h ↦
        eC.injective (by simpa using DFunLike.congr_fun hφ h)⟩
      left_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ eC.symm_apply_apply _)
      right_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ eC.apply_symm_apply _) }
  rw [Nat.card_congr eFib]
  exact card_fiber_domRestrictHom_nTorsion H n ⟨eC.monoidHomCongrRight φ₀, rfl⟩

section FiberSum

variable {G R : Type*} [Group G] [Finite (Group.Abelianization G)] [CommRing R] [IsDomain R]

private lemma finsum_fiber_domRestrictHom_nTorsion_aux (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] (φ₀ : G →* ↥(Subgroup.nTorsion Rˣ n)) (g : G)
    [Decidable (g ∈ H ⊔ Subgroup.exponentResidual G n)] :
    (∑ᶠ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = φ₀.domRestrict H},
      ((φ.val g : Rˣ) : R)) =
      ((φ₀ g : Rˣ) : R) *
        (if g ∈ H ⊔ Subgroup.exponentResidual G n then
          ((H ⊔ Subgroup.exponentResidual G n).index : R) else 0) := by
  classical
  let _ := normal_sup_exponentResidual H n
  let Q := G ⧸ (H ⊔ Subgroup.exponentResidual G n)
  let cQ : CommGroup Q :=
    { toGroup := inferInstance
      mul_comm := (isMulCommutative_quotient_sup_exponentResidual H n).is_comm.comm }
  have hfin : Finite Q := finite_quotient_sup_exponentResidual H n
  have hroots : @HasEnoughRootsOfUnity R _ (@Monoid.exponent Q cQ.toMonoid) :=
    hasEnoughRootsOfUnity_quotient_sup_exponentResidual H n
  let f := domRestrictHom H ↥(Subgroup.nTorsion Rˣ n)
  let eTotal := (subtypeFiberEquivKer f φ₀).trans
    (domRestrictHomKerEquivQuotientUnits (M := R) H n).toEquiv
  have hfinFib : Finite {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // f φ = f φ₀} :=
    Finite.of_equiv (Q →* Rˣ) eTotal.symm
  let _ : Fintype {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // f φ = f φ₀} := Fintype.ofFinite _
  let _ : Fintype (Q →* Rˣ) := Fintype.ofFinite _
  change (∑ᶠ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // f φ = f φ₀}, ((φ.val g : Rˣ) : R)) = _
  rw [finsum_eq_sum_of_fintype]
  have hsum :
      (∑ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // f φ = f φ₀}, ((φ.val g : Rˣ) : R)) =
        ((φ₀ g : Rˣ) : R) *
          ∑ η : Q →* Rˣ,
            ((η (QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n) g) : Rˣ) : R) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv eTotal _ _ fun φ ↦ ?_
    have hval : eTotal φ (QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n) g) =
        (φ₀ g : Rˣ)⁻¹ * (φ.val g : Rˣ) := rfl
    rw [hval, Units.val_mul, ← mul_assoc, Units.mul_inv_eq_one.mpr rfl, one_mul]
  have hcol := @CommGroup.sum_monoidHom_apply_eq_ite Q hfin R _ _ cQ hroots _
    (QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n) g)
  rw [hsum, hcol]
  have hq : QuotientGroup.mk' (H ⊔ Subgroup.exponentResidual G n) g = 1 ↔
      g ∈ H ⊔ Subgroup.exponentResidual G n := QuotientGroup.eq_one_iff g
  by_cases hg : g ∈ H ⊔ Subgroup.exponentResidual G n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hq.mpr hg) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hg h]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hq.mp h) hg,
      ite_eq_right_iff.mpr fun h ↦ absurd h hg]

/-- **Generalized Müller fiber character sum** ($g \in H G^{[n]}$, `finsum` form):
summing $\phi(g)$ over $\{\phi \mid \phi|_H = \phi_0|_H\}$ equals $[G : H G^{[n]}] \phi_0(g)$. -/
theorem finsum_fiber_domRestrictHom_nTorsion_of_mem (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] (φ₀ : G →* ↥(Subgroup.nTorsion Rˣ n)) {g : G}
    (hg : g ∈ H ⊔ Subgroup.exponentResidual G n) :
    (∑ᶠ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = φ₀.domRestrict H},
      ((φ.val g : Rˣ) : R)) =
      ((H ⊔ Subgroup.exponentResidual G n).index : R) * ((φ₀ g : Rˣ) : R) := by
  classical
  rw [finsum_fiber_domRestrictHom_nTorsion_aux, ite_eq_left_iff.mpr fun h ↦ absurd hg h, mul_comm]

/-- **Generalized Müller fiber character sum** ($g \notin H G^{[n]}$, `finsum` form):
summing $\phi(g)$ over $\{\phi \mid \phi|_H = \phi_0|_H\}$ vanishes. -/
theorem finsum_fiber_domRestrictHom_nTorsion_of_notMem (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] (φ₀ : G →* ↥(Subgroup.nTorsion Rˣ n)) {g : G}
    (hg : g ∉ H ⊔ Subgroup.exponentResidual G n) :
    (∑ᶠ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = φ₀.domRestrict H},
      ((φ.val g : Rˣ) : R)) = 0 := by
  classical
  rw [finsum_fiber_domRestrictHom_nTorsion_aux, ite_eq_right_iff.mpr fun h ↦ absurd h hg,
    mul_zero]

/-- **Generalized Müller fiber character sum** (`Fintype` `if-then-else` form). -/
theorem sum_fiber_domRestrictHom_nTorsion_eq_ite (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] (φ₀ : G →* ↥(Subgroup.nTorsion Rˣ n)) (g : G)
    [Decidable (g ∈ H ⊔ Subgroup.exponentResidual G n)]
    [Fintype {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = φ₀.domRestrict H}] :
    (∑ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = φ₀.domRestrict H},
      ((φ.val g : Rˣ) : R)) =
      if g ∈ H ⊔ Subgroup.exponentResidual G n then
        ((H ⊔ Subgroup.exponentResidual G n).index : R) * ((φ₀ g : Rˣ) : R)
      else 0 := by
  rw [← finsum_eq_sum_of_fintype]
  split_ifs with hg
  · exact finsum_fiber_domRestrictHom_nTorsion_of_mem H n φ₀ hg
  · exact finsum_fiber_domRestrictHom_nTorsion_of_notMem H n φ₀ hg

/-- On $g = h r$ with $h \in H$ and $r \in G^{[n]}$, the fiber sum over
$\{\phi \in \mathrm{Hom}(G, (R^\times)_n) \mid \phi|_H = \psi\}$ for
$\psi \in \mathrm{Im}(\mathrm{res}^G_H)$ equals $[G : H G^{[n]}] \psi(h)$. -/
theorem sum_fiber_domRestrictHom_nTorsion_of_mul (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] {ψ : H →* ↥(Subgroup.nTorsion Rˣ n)}
    (hψ : ψ ∈ (domRestrictHom H ↥(Subgroup.nTorsion Rˣ n)).range)
    (h : H) {r : G} (hr : r ∈ Subgroup.exponentResidual G n)
    [Fintype {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = ψ}] :
    (∑ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = ψ},
      ((φ.val ((h : G) * r) : Rˣ) : R)) =
      ((H ⊔ Subgroup.exponentResidual G n).index : R) * ((ψ h : Rˣ) : R) := by
  obtain ⟨φ₀, rfl⟩ := hψ
  have hmem : (h : G) * r ∈ H ⊔ Subgroup.exponentResidual G n :=
    mul_mem (Subgroup.mem_sup_left h.property) (Subgroup.mem_sup_right hr)
  rw [← finsum_eq_sum_of_fintype]
  change (∑ᶠ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = φ₀.domRestrict H},
      ((φ.val ((h : G) * r) : Rˣ) : R)) = _
  rw [finsum_fiber_domRestrictHom_nTorsion_of_mem H n φ₀ hmem]
  have hφ₀r : (φ₀ r : Rˣ) = 1 := by
    have hker : Subgroup.exponentResidual G n ≤ φ₀.ker :=
      (Subgroup.exponentResidual_le_ker_iff φ₀).mpr fun x ↦
        Subtype.ext (Subgroup.mem_nTorsion_iff.mp (φ₀ x).property)
    exact congrArg Subtype.val (mem_ker.mp (hker hr))
  simp [map_mul, hφ₀r]

/-- On $g \notin H G^{[n]}$, the fiber sum over
$\{\phi \in \mathrm{Hom}(G, (R^\times)_n) \mid \phi|_H = \psi\}$ vanishes. -/
theorem sum_fiber_domRestrictHom_nTorsion_eq_zero_of_notMem (H : Subgroup G) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] (ψ : H →* ↥(Subgroup.nTorsion Rˣ n)) {g : G}
    (hg : g ∉ H ⊔ Subgroup.exponentResidual G n)
    [Fintype {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = ψ}] :
    (∑ φ : {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = ψ},
      ((φ.val g : Rˣ) : R)) = 0 := by
  by_cases hne : Nonempty {φ : G →* ↥(Subgroup.nTorsion Rˣ n) // φ.domRestrict H = ψ}
  · obtain ⟨φ₀, rfl⟩ := hne
    rw [← finsum_eq_sum_of_fintype]
    exact finsum_fiber_domRestrictHom_nTorsion_of_notMem H n φ₀ hg
  · simp [not_nonempty_iff.mp hne]

end FiberSum

end RestrictionFiber

end MonoidHom
