module

public import PaperLib.Algebra.MonoidAlgebra.SplitAbelian
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import PaperLib.Algebra.Algebra.PartitionSubalgebra
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Finsupp.Notation
import Mathlib.GroupTheory.MonoidLocalization.Finite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finitely Generated Abelian Group Algebras, Grothendieck Embeddings, and Affine Component Splitting

This module develops four interconnected structural results on finite-dimensional subalgebras and
product-of-domains decompositions over algebraically closed fields:

1. **Scalar rigidity and finiteness for products of domains (`Pi`, `Subalgebra`)**: every
   finite-dimensional subalgebra of a domain over an algebraically closed field is `⊥`; every
   finite-dimensional subalgebra of a product `∀ i, D i` of domains lies inside the image of
   `Pi.algebraMapAlgHom K D : (ι → K) →ₐ[K] ∀ i, D i`, whence the type of finite-dimensional
   `K`-subalgebras is finite whenever `ι` is finite; and `∀ i, D i` embeds injectively into
   `∀ i, FractionRing (D i)`.
2. **Structure of finitely generated abelian group algebras (`CommGroup`, `MonoidAlgebra`)**: over
   an algebraically closed field `K` of characteristic zero, every finitely generated abelian group
   algebra `MonoidAlgebra K G` decomposes as a finite nonempty product of Laurent polynomial domains
   `Fin m → MonoidAlgebra K (Fin r → Multiplicative ℤ)`, has only finitely many finite-dimensional
   `K`-subalgebras, and embeds injectively into a finite product of field extensions of `K` in the
   same universe as `MonoidAlgebra K G`.
3. **Cancellative commutative monoids via Grothendieck groups (`Algebra.GrothendieckGroup`,
   `MonoidAlgebra`)**: any finitely generated cancellative commutative monoid embeds into its
   finitely generated Grothendieck group, inducing an injective `K`-algebra homomorphism
   `MonoidAlgebra K M →ₐ[K] MonoidAlgebra K (Algebra.GrothendieckGroup M)` and transferring
   finiteness of finite-dimensional subalgebras and finite-field-product embeddings to
   `MonoidAlgebra K M`.
4. **Affine Zariski Chinese Remainder decomposition (`MvPolynomial`)**: over an algebraically
   closed field `K` with finite coordinate type `σ`, if a radical ideal `I` has zero locus covered
   by finitely many pairwise-disjoint Zariski-closed irreducible subsets `V i`, then the vanishing
   ideals `vanishingIdeal K (V i)` are pairwise coprime primes, `MvPolynomial σ K ⧸ I` is
   isomorphic as a `K`-algebra to `∀ i, MvPolynomial σ K ⧸ vanishingIdeal K (V i)`, has only
   finitely many finite-dimensional `K`-subalgebras, and embeds injectively into a finite product of
   field extensions of `K`.
5. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` witnesses on
   `Multiplicative ℤ` and `Multiplicative (ZMod 2)` over `ℂ`, a sharpness counterexample on `ℂ`
   over `ℝ` showing `IsAlgClosed` cannot be omitted, and a two-component affine Zariski witness
   over `ℂ`.

## Main declarations

- **Products of domains (`Pi`, `Subalgebra`)**: `Pi.algebraMapAlgHom`, `Pi.algebraMapAlgHom_def`,
  `Pi.algebraMapAlgHom_apply`, `Pi.algebraMapAlgHom_injective`, `Pi.toFractionRingAlgHom`,
  `Pi.toFractionRingAlgHom_def`, `Pi.toFractionRingAlgHom_apply`,
  `Pi.toFractionRingAlgHom_injective`, `Pi.exists_injective_algHom_pi_fractionRing`,
  `Subalgebra.eq_bot_of_finiteDimensional_of_isDomain`,
  `Subalgebra.le_range_algebraMapAlgHom_of_finiteDimensional_pi_of_isDomain`,
  `Subalgebra.finite_finiteDimensional_pi_of_isDomain`,
  `Subalgebra.finite_finiteDimensional_of_injective`.
- **Finitely generated abelian group algebras (`CommGroup`, `MonoidAlgebra`)**:
  `MonoidAlgebra.piAlgEquiv`, `MonoidAlgebra.piAlgEquiv_def`, `MonoidAlgebra.coeff_piAlgEquiv`,
  `MonoidAlgebra.piAlgEquiv_single`, `MonoidAlgebra.coeff_piAlgEquiv_symm`,
  `CommGroup.exists_mulEquiv_free_prod_finite_of_fg`,
  `MonoidAlgebra.nonempty_algEquiv_pi_fin_of_finite`,
  `MonoidAlgebra.isDomain_pi_multiplicative_int`,
  `MonoidAlgebra.exists_algEquiv_pi_laurent_of_fg`,
  `MonoidAlgebra.finite_finiteDimensional_subalgebra_of_fg`,
  `MonoidAlgebra.exists_injective_algHom_pi_field_of_fg`.
- **Cancellative commutative monoids (`Algebra.GrothendieckGroup`, `MonoidAlgebra`)**:
  `MonoidAlgebra.injective_mapDomainAlgHom_grothendieckGroup`,
  `MonoidAlgebra.finite_finiteDimensional_subalgebra_of_cancel_fg`,
  `MonoidAlgebra.exists_injective_algHom_pi_field_of_cancel_fg`.
- **Affine Zariski Chinese Remainder decomposition (`MvPolynomial`)**:
  `MvPolynomial.isCoprime_vanishingIdeal_of_disjoint`,
  `MvPolynomial.isDomain_quotient_vanishingIdeal_of_isIrreducible`,
  `MvPolynomial.eq_iInf_vanishingIdeal_of_isRadical_of_cover`,
  `MvPolynomial.quotientAlgEquivPiQuotientVanishingIdeal`,
  `MvPolynomial.quotientAlgEquivPiQuotientVanishingIdeal_mk`,
  `MvPolynomial.finite_finiteDimensional_subalgebra_quotient_of_disjoint_components`,
  `MvPolynomial.exists_injective_algHom_pi_field_quotient_of_disjoint_components`.
- **Witnesses**: `MonoidAlgebra.subalgebra_eq_bot_complex_int`,
  `MonoidAlgebra.nonempty_algEquiv_complex_zmod_two_fin_two`,
  `MonoidAlgebra.exists_finiteDimensional_subalgebra_ne_bot_complex_zmod_two`,
  `Subalgebra.exists_finiteDimensional_ne_bot_real_complex`,
  `MvPolynomial.exists_disjoint_components_complex_fin_one`.
-/

@[expose] public section

universe u v

open Function

/-! ### 1. Scalar rigidity and finiteness for products of domains -/

namespace Pi

section AlgebraMapAlgHom

variable (K : Type*) {ι : Type*} (A : ι → Type*) [CommSemiring K]
  [∀ i, Semiring (A i)] [∀ i, Algebra K (A i)]

/-- Componentwise `algebraMap` from `ι → K` into a product of `K`-algebras `∀ i, A i`. -/
def algebraMapAlgHom : (ι → K) →ₐ[K] ∀ i, A i :=
  AlgHom.pi fun i ↦ (Algebra.ofId K (A i)).comp (Pi.evalAlgHom K (fun _ : ι ↦ K) i)

theorem algebraMapAlgHom_def :
    algebraMapAlgHom K A =
      AlgHom.pi fun i ↦ (Algebra.ofId K (A i)).comp (Pi.evalAlgHom K (fun _ : ι ↦ K) i) :=
  rfl

@[simp, grind =]
theorem algebraMapAlgHom_apply (f : ι → K) (i : ι) :
    algebraMapAlgHom K A f i = algebraMap K (A i) (f i) :=
  rfl

/-- Componentwise `algebraMap` into a product of nontrivial `K`-algebras over a field `K` is
injective. -/
theorem algebraMapAlgHom_injective {K : Type*} {ι : Type*} {A : ι → Type*} [Field K]
    [∀ i, Semiring (A i)] [∀ i, Nontrivial (A i)] [∀ i, Algebra K (A i)] :
    Function.Injective (algebraMapAlgHom K A) := by
  intro f g hfg
  ext i
  exact (algebraMap K (A i)).injective (congrFun hfg i)

end AlgebraMapAlgHom

section FractionRingEmbedding

variable (K : Type*) {ι : Type*} (D : ι → Type*) [CommSemiring K]
  [∀ i, CommRing (D i)] [∀ i, Algebra K (D i)]

/-- Canonical componentwise `K`-algebra embedding of a product of commutative rings `∀ i, D i` into
the product of their total fraction rings `∀ i, FractionRing (D i)`. -/
noncomputable def toFractionRingAlgHom : (∀ i, D i) →ₐ[K] ∀ i, FractionRing (D i) :=
  AlgHom.pi fun i ↦
    (IsScalarTower.toAlgHom K (D i) (FractionRing (D i))).comp (Pi.evalAlgHom K D i)

theorem toFractionRingAlgHom_def :
    toFractionRingAlgHom K D =
      AlgHom.pi fun i ↦
        (IsScalarTower.toAlgHom K (D i) (FractionRing (D i))).comp (Pi.evalAlgHom K D i) :=
  rfl

@[simp, grind =]
theorem toFractionRingAlgHom_apply (x : ∀ i, D i) (i : ι) :
    toFractionRingAlgHom K D x i = algebraMap (D i) (FractionRing (D i)) (x i) :=
  rfl

/-- `Pi.toFractionRingAlgHom K D` is injective on any product of commutative rings. -/
theorem toFractionRingAlgHom_injective : Function.Injective (toFractionRingAlgHom K D) := by
  intro x y hxy
  ext i
  exact IsFractionRing.injective (D i) (FractionRing (D i)) (congrFun hxy i)

/-- Every product of commutative rings `∀ i, D i` over a commutative semiring `K` embeds injectively
as a `K`-algebra into `∀ i, FractionRing (D i)`. -/
theorem exists_injective_algHom_pi_fractionRing :
    ∃ f : (∀ i, D i) →ₐ[K] ∀ i, FractionRing (D i), Function.Injective f :=
  ⟨toFractionRingAlgHom K D, toFractionRingAlgHom_injective K D⟩

end FractionRingEmbedding

end Pi

namespace Subalgebra

section ScalarRigidity

/-- Every finite-dimensional `K`-subalgebra of a domain `A` over an algebraically closed field `K`
equals the scalar subalgebra `⊥`. -/
theorem eq_bot_of_finiteDimensional_of_isDomain {K A : Type*} [Field K] [IsAlgClosed K]
    [Ring A] [IsDomain A] [Algebra K A] (S : Subalgebra K A) [FiniteDimensional K S] :
    S = ⊥ := by
  have : Algebra.IsIntegral K S := Algebra.IsIntegral.of_finite K S
  refine bot_unique fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := S)).2 ⟨x, hx⟩
  exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

/-- Every finite-dimensional `K`-subalgebra of a product `∀ i, D i` of domains over an algebraically
closed field `K` is contained in the range of `Pi.algebraMapAlgHom K D`. -/
theorem le_range_algebraMapAlgHom_of_finiteDimensional_pi_of_isDomain {K ι : Type*}
    {D : ι → Type*} [Field K] [IsAlgClosed K] [∀ i, Ring (D i)] [∀ i, IsDomain (D i)]
    [∀ i, Algebra K (D i)] (S : Subalgebra K (∀ i, D i)) [FiniteDimensional K S] :
    S ≤ (Pi.algebraMapAlgHom K D).range := by
  intro x hx
  have hcoord (i : ι) : ∃ c : K, algebraMap K (D i) c = x i := by
    let πi : (∀ j, D j) →ₐ[K] D i := Pi.evalAlgHom K D i
    have hfin : FiniteDimensional K (S.map πi) := by
      have : Module.Finite K (Subalgebra.toSubmodule (S.map πi)) := by
        rw [Subalgebra.map_toSubmodule]
        exact Module.Finite.map S.toSubmodule πi.toLinearMap
      exact this
    have hbot : S.map πi = ⊥ := eq_bot_of_finiteDimensional_of_isDomain (S.map πi)
    have hmem : x i ∈ (⊥ : Subalgebra K (D i)) := hbot ▸ Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
    exact Algebra.mem_bot.mp hmem
  choose c hc using hcoord
  exact ⟨c, funext hc⟩

end ScalarRigidity

section Finiteness

/-- Over an algebraically closed field `K`, any finite product `∀ i, D i` of domains has only
finitely many finite-dimensional `K`-subalgebras. -/
theorem finite_finiteDimensional_pi_of_isDomain {K ι : Type*} {D : ι → Type*} [Field K]
    [IsAlgClosed K] [Finite ι] [∀ i, Ring (D i)] [∀ i, IsDomain (D i)] [∀ i, Algebra K (D i)] :
    Finite {S : Subalgebra K (∀ i, D i) // FiniteDimensional K S} := by
  have : Finite (Subalgebra K (ι → K)) := Subalgebra.finite_pi_of_field K ι
  let φ : (ι → K) →ₐ[K] ∀ i, D i := Pi.algebraMapAlgHom K D
  refine Finite.of_injective (fun S : {S : Subalgebra K (∀ i, D i) // FiniteDimensional K S} ↦
      S.val.comap φ) fun S₁ S₂ hcomap ↦ Subtype.ext ?_
  dsimp only at hcomap
  have hrec (S : {S : Subalgebra K (∀ i, D i) // FiniteDimensional K S}) :
      (S.val.comap φ).map φ = S.val := by
    have : FiniteDimensional K S.val := S.property
    have hle : S.val ≤ φ.range :=
        le_range_algebraMapAlgHom_of_finiteDimensional_pi_of_isDomain S.val
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hle hx
      exact ⟨y, hx, rfl⟩
  rw [← hrec S₁, ← hrec S₂, hcomap]

/-- Finiteness of the set of finite-dimensional `K`-subalgebras transfers backwards along any
injective `K`-algebra homomorphism. -/
theorem finite_finiteDimensional_of_injective {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B} (hf : Function.Injective f)
    [Finite {T : Subalgebra K B // FiniteDimensional K T}] :
    Finite {S : Subalgebra K A // FiniteDimensional K S} := by
  let mapSub : {S : Subalgebra K A // FiniteDimensional K S} →
      {T : Subalgebra K B // FiniteDimensional K T} := fun S ↦
    ⟨S.val.map f, by
      have : FiniteDimensional K S.val := S.property
      have : Module.Finite K (Subalgebra.toSubmodule (S.val.map f)) := by
        rw [Subalgebra.map_toSubmodule]
        exact Module.Finite.map S.val.toSubmodule f.toLinearMap
      exact this⟩
  refine Finite.of_injective mapSub fun S₁ S₂ hmap ↦ Subtype.ext ?_
  have hmap_eq : S₁.val.map f = S₂.val.map f := congrArg Subtype.val hmap
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ :=
      Subalgebra.mem_map.mp (hmap_eq ▸ Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
    exact hf hyx ▸ hy
  · intro hx
    obtain ⟨y, hy, hyx⟩ :=
      Subalgebra.mem_map.mp (hmap_eq.symm ▸ Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
    exact hf hyx ▸ hy

end Finiteness

end Subalgebra

/-! ### 2. Structure of `MonoidAlgebra K G` for finitely generated abelian groups -/

namespace CommGroup

/-- Multiplicative structure theorem for finitely generated abelian groups: every finitely
generated abelian group `G` is isomorphic to `(Fin r → Multiplicative ℤ) × T` for some rank
`r : ℕ` and some finite abelian group `T`. -/
theorem exists_mulEquiv_free_prod_finite_of_fg (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (r : ℕ) (T : Type) (_ : CommGroup T) (_ : Fintype T),
      Nonempty (G ≃* (Fin r → Multiplicative ℤ) × T) := by
  classical
  obtain ⟨ι, j, hι, hj, p, hp, e, ⟨φ⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have hne : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hft : ∀ i : ι, Fintype (Multiplicative (ZMod (p i ^ e i))) := fun i ↦
    have := hne i
    inferInstance
  let T : Type := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  let efree : (j → Multiplicative ℤ) ≃* (Fin (Fintype.card j) → Multiplicative ℤ) :=
    { Equiv.arrowCongr (Fintype.equivFin j) (Equiv.refl (Multiplicative ℤ)) with
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨Fintype.card j, T, inferInstance, Pi.instFintype,
    ⟨φ.trans (efree.prodCongr (MulEquiv.refl T))⟩⟩

end CommGroup

namespace MonoidAlgebra

section PiAlgEquiv

variable (K : Type*) {ι : Type*} (M : Type*) (A : ι → Type*) [CommSemiring K] [Monoid M]
  [Finite ι] [∀ i, Semiring (A i)] [∀ i, Algebra K (A i)]

/-- For a finite index type `ι`, the monoid algebra `(∀ i, A i)[M]` is canonically isomorphic as a
`K`-algebra to `∀ i, (A i)[M]`. -/
noncomputable def piAlgEquiv : MonoidAlgebra (∀ i, A i) M ≃ₐ[K] ∀ i, MonoidAlgebra (A i) M :=
  let _ : Fintype ι := Fintype.ofFinite ι
  AlgEquiv.ofBijective
    (AlgHom.pi fun i ↦ MonoidAlgebra.mapAlgHom M (Pi.evalAlgHom K A i)) <| by
    classical
    refine ⟨fun x y hxy ↦ ?_, fun f ↦ ?_⟩
    · ext m i
      have hi := congrFun hxy i
      simpa using congrArg (fun z : MonoidAlgebra (A i) M ↦ z.coeff m) hi
    · let s : Finset M := Finset.univ.biUnion fun i ↦ (f i).coeff.support
      let c : M →₀ (∀ i, A i) := Finsupp.onFinset s (fun m i ↦ (f i).coeff m) fun m hm ↦ by
        have hex : ∃ i : ι, (f i).coeff m ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hm (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hi⟩
      refine ⟨ofCoeff c, ?_⟩
      ext i m
      simp [c]

theorem piAlgEquiv_def :
    (piAlgEquiv K M A).toAlgHom =
      AlgHom.pi fun i ↦ MonoidAlgebra.mapAlgHom M (Pi.evalAlgHom K A i) :=
  rfl

@[simp, grind =]
theorem coeff_piAlgEquiv (x : MonoidAlgebra (∀ i, A i) M) (i : ι) (m : M) :
    (piAlgEquiv K M A x i).coeff m = x.coeff m i := by
  simp [piAlgEquiv]

@[simp]
theorem piAlgEquiv_single (m : M) (a : ∀ i, A i) (i : ι) :
    piAlgEquiv K M A (single m a) i = single m (a i) := by
  ext n
  classical
  by_cases h : m = n <;> simp [coeff_single, h]

@[simp, grind =]
theorem coeff_piAlgEquiv_symm (f : ∀ i, MonoidAlgebra (A i) M) (m : M) (i : ι) :
    ((piAlgEquiv K M A).symm f).coeff m i = (f i).coeff m := by
  have h := coeff_piAlgEquiv K M A ((piAlgEquiv K M A).symm f) i m
  simpa only [AlgEquiv.apply_symm_apply] using h.symm

end PiAlgEquiv

section FGAbelian

/-- Over an algebraically closed field `K` of characteristic zero, every finite abelian group
algebra `MonoidAlgebra K T` splits as `Fin (Nat.card T) → K` via `fourierAlgEquiv`. -/
theorem nonempty_algEquiv_pi_fin_of_finite (K T : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [CommGroup T] [Finite T] :
    Nonempty (MonoidAlgebra K T ≃ₐ[K] (Fin (Nat.card T) → K)) := by
  obtain ⟨t, ht⟩ := Monoid.exists_orderOf_eq_exponent (G := T) Monoid.ExponentExists.of_finite
  have hexp_ne : Monoid.exponent T ≠ 0 := ht ▸ (orderOf_pos t).ne'
  have : NeZero (Monoid.exponent T : K) := ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
  have : HasEnoughRootsOfUnity K (Monoid.exponent T) := inferInstance
  obtain ⟨eChar⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity T K
  exact ⟨(fourierAlgEquiv K T).trans <|
    AlgEquiv.piCongrLeft' K (fun _ : T →* Kˣ ↦ K) (eChar.toEquiv.trans (Finite.equivFin T))⟩

/-- The Laurent polynomial algebra `MonoidAlgebra K (Fin r → Multiplicative ℤ)` over an integral
domain `K` is an integral domain. -/
theorem isDomain_pi_multiplicative_int (K : Type*) [CommRing K] [IsDomain K] (r : ℕ) :
    IsDomain (MonoidAlgebra K (Fin r → Multiplicative ℤ)) :=
  inferInstance

/-- **Structure theorem for finitely generated abelian group algebras**: over an algebraically
closed field `K` of characteristic zero, `MonoidAlgebra K G` is `K`-algebra isomorphic to a
finite nonempty product of Laurent polynomial domains
`Fin m → MonoidAlgebra K (Fin r → Multiplicative ℤ)`. -/
theorem exists_algEquiv_pi_laurent_of_fg (K G : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [CommGroup G] [Group.FG G] :
    ∃ (r m : ℕ), 0 < m ∧
      Nonempty (MonoidAlgebra K G ≃ₐ[K]
        (Fin m → MonoidAlgebra K (Fin r → Multiplicative ℤ))) := by
  obtain ⟨r, T, _, _, ⟨eG⟩⟩ := CommGroup.exists_mulEquiv_free_prod_finite_of_fg G
  obtain ⟨eT⟩ := nonempty_algEquiv_pi_fin_of_finite K T
  refine ⟨r, Nat.card T, Nat.card_pos, ⟨?_⟩⟩
  let F := Fin r → Multiplicative ℤ
  exact (domCongr K K eG).trans <|
    (curryAlgEquiv K (A := K) (M := F) (N := T)).trans <|
      (mapAlgEquiv K F eT).trans <|
        piAlgEquiv K F (fun _ : Fin (Nat.card T) ↦ K)

/-- Over an algebraically closed field `K` of characteristic zero, the group algebra
`MonoidAlgebra K G` of any finitely generated abelian group `G` has only finitely many
finite-dimensional `K`-subalgebras. -/
theorem finite_finiteDimensional_subalgebra_of_fg (K G : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [CommGroup G] [Group.FG G] :
    Finite {S : Subalgebra K (MonoidAlgebra K G) // FiniteDimensional K S} := by
  obtain ⟨r, m, _, ⟨e⟩⟩ := exists_algEquiv_pi_laurent_of_fg K G
  have : Finite {T : Subalgebra K (Fin m → MonoidAlgebra K (Fin r → Multiplicative ℤ)) //
      FiniteDimensional K T} := Subalgebra.finite_finiteDimensional_pi_of_isDomain
  exact Subalgebra.finite_finiteDimensional_of_injective (f := e.toAlgHom) e.injective

/-- Over an algebraically closed field `K` of characteristic zero, `MonoidAlgebra K G` for any
finitely generated abelian group `G` embeds injectively via a `K`-algebra homomorphism into a
finite product of field extensions of `K` living in the same universe as `MonoidAlgebra K G`. -/
theorem exists_injective_algHom_pi_field_of_fg (K : Type u) (G : Type v) [Field K]
    [IsAlgClosed K] [CharZero K] [CommGroup G] [Group.FG G] :
    ∃ (m : ℕ) (L : Fin m → Type (max u v)) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra K (L i))
      (f : MonoidAlgebra K G →ₐ[K] ∀ i, L i), Function.Injective f := by
  obtain ⟨r, m, _, ⟨e⟩⟩ := exists_algEquiv_pi_laurent_of_fg K G
  let R := MonoidAlgebra K (Fin r → Multiplicative ℤ)
  let L : Fin m → Type (max u v) := fun _ ↦ ULift.{v} (FractionRing R)
  let liftEquiv : (Fin m → FractionRing R) ≃ₐ[K] ∀ i, L i :=
    AlgEquiv.piCongrRight fun _ ↦ (ULift.algEquiv (R := K) (A := FractionRing R)).symm
  let f : MonoidAlgebra K G →ₐ[K] ∀ i, L i :=
    liftEquiv.toAlgHom.comp <| (Pi.toFractionRingAlgHom K (fun _ : Fin m ↦ R)).comp e.toAlgHom
  refine ⟨m, L, fun _ ↦ inferInstance, fun _ ↦ inferInstance, f, ?_⟩
  exact liftEquiv.injective.comp <|
    (Pi.toFractionRingAlgHom_injective K (fun _ : Fin m ↦ R)).comp e.injective

end FGAbelian

/-! ### 3. Cancellative commutative monoids via Grothendieck groups -/

section CancelMonoid

/-- For a cancellative commutative monoid `M`, the canonical `K`-algebra homomorphism
`MonoidAlgebra K M →ₐ[K] MonoidAlgebra K (Algebra.GrothendieckGroup M)` is injective. -/
theorem injective_mapDomainAlgHom_grothendieckGroup (K M : Type*) [CommSemiring K]
    [CommMonoid M] [IsCancelMul M] :
    Function.Injective
      (mapDomainAlgHom K K (Algebra.GrothendieckGroup.of (M := M))) :=
  mapDomain_injective Algebra.GrothendieckGroup.of_injective

/-- Over an algebraically closed field `K` of characteristic zero, the monoid algebra
`MonoidAlgebra K M` of any finitely generated cancellative commutative monoid `M` has only
finitely many finite-dimensional `K`-subalgebras. -/
theorem finite_finiteDimensional_subalgebra_of_cancel_fg (K M : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [CommMonoid M] [IsCancelMul M] (hM : (⊤ : Submonoid M).FG) :
    Finite {S : Subalgebra K (MonoidAlgebra K M) // FiniteDimensional K S} := by
  have : IsMulFG M := Submonoid.isMulFG_top_iff.mp hM
  have : Finite {T : Subalgebra K (MonoidAlgebra K (Algebra.GrothendieckGroup M)) //
      FiniteDimensional K T} :=
    finite_finiteDimensional_subalgebra_of_fg K (Algebra.GrothendieckGroup M)
  exact Subalgebra.finite_finiteDimensional_of_injective
    (injective_mapDomainAlgHom_grothendieckGroup K M)

/-- Over an algebraically closed field `K` of characteristic zero, `MonoidAlgebra K M` for any
finitely generated cancellative commutative monoid `M` embeds injectively via a `K`-algebra
homomorphism into a finite product of field extensions of `K` in the same universe as
`MonoidAlgebra K M`. -/
theorem exists_injective_algHom_pi_field_of_cancel_fg (K : Type u) (M : Type v) [Field K]
    [IsAlgClosed K] [CharZero K] [CommMonoid M] [IsCancelMul M] (hM : (⊤ : Submonoid M).FG) :
    ∃ (m : ℕ) (L : Fin m → Type (max u v)) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra K (L i))
      (f : MonoidAlgebra K M →ₐ[K] ∀ i, L i), Function.Injective f := by
  have : IsMulFG M := Submonoid.isMulFG_top_iff.mp hM
  obtain ⟨m, L, hF, hA, g, hg⟩ :=
    exists_injective_algHom_pi_field_of_fg K (Algebra.GrothendieckGroup M)
  exact ⟨m, L, hF, hA, g.comp (mapDomainAlgHom K K (Algebra.GrothendieckGroup.of (M := M))),
    hg.comp (injective_mapDomainAlgHom_grothendieckGroup K M)⟩

end CancelMonoid

end MonoidAlgebra

/-! ### 4. Affine Zariski Chinese Remainder decomposition for reduced algebras -/

namespace MvPolynomial

section AffineZariskiCRT

/-- Over an algebraically closed field `K` with finite coordinate type `σ`, the vanishing ideals of
two disjoint Zariski-closed subsets `S, T ⊆ σ → K` are coprime. -/
theorem isCoprime_vanishingIdeal_of_disjoint {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {S T : Set (σ → K)}
    (hS : @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S)
    (hT : @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) T)
    (hST : Disjoint S T) :
    IsCoprime (vanishingIdeal K S) (vanishingIdeal K T) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  have hS_eq : zeroLocus K (vanishingIdeal K S) = S := by
    rw [← zariskiClosure_apply]
    exact AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mp hS
  have hT_eq : zeroLocus K (vanishingIdeal K T) = T := by
    rw [← zariskiClosure_apply]
    exact AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mp hT
  have hzero : zeroLocus K (vanishingIdeal K S ⊔ vanishingIdeal K T) = ∅ := by
    rw [zeroLocus_sup, hS_eq, hT_eq, hST.inter_eq]
  have hrad : (vanishingIdeal K S ⊔ vanishingIdeal K T).radical = ⊤ := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hzero, vanishingIdeal_empty]
  have h1 : (1 : MvPolynomial σ K) ∈ (vanishingIdeal K S ⊔ vanishingIdeal K T).radical :=
    hrad ▸ Submodule.mem_top
  obtain ⟨n, hn⟩ := h1
  rw [one_pow] at hn
  exact Ideal.eq_top_of_isUnit_mem _ hn isUnit_one

/-- For any Zariski-irreducible subset `S ⊆ σ → K` over a field `K`, the coordinate quotient
`MvPolynomial σ K ⧸ vanishingIdeal K S` is an integral domain. -/
theorem isDomain_quotient_vanishingIdeal_of_isIrreducible {K σ : Type*} [Field K]
    {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S) :
    IsDomain (MvPolynomial σ K ⧸ vanishingIdeal K S) := by
  have : (vanishingIdeal K S).IsPrime :=
    AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hS
  exact Ideal.Quotient.isDomain (vanishingIdeal K S)

/-- Over an algebraically closed field `K` with finite `σ`, a radical ideal `I` whose zero locus is
covered by `⋃ i, V i` equals the intersection `⨅ i, vanishingIdeal K (V i)`. -/
theorem eq_iInf_vanishingIdeal_of_isRadical_of_cover {K σ ι : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI : I.IsRadical) {V : ι → Set (σ → K)}
    (hcov : zeroLocus K I = ⋃ i, V i) :
    I = ⨅ i, vanishingIdeal K (V i) := by
  rw [← hI.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K) I, hcov, vanishingIdeal_iUnion]

/-- **Affine Zariski Chinese Remainder isomorphism**: for a radical ideal `I` of `MvPolynomial σ K`
(with `K` algebraically closed and `σ` finite) whose zero locus is a finite disjoint union of
Zariski-closed subsets `V i`, the quotient `MvPolynomial σ K ⧸ I` splits as the `K`-algebra product
`∀ i, MvPolynomial σ K ⧸ vanishingIdeal K (V i)`. -/
noncomputable def quotientAlgEquivPiQuotientVanishingIdeal {K σ ι : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] [Finite ι] {I : Ideal (MvPolynomial σ K)} (hI : I.IsRadical)
    {V : ι → Set (σ → K)}
    (hclosed : ∀ i, @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (V i))
    (hdisj : Pairwise (Disjoint on V)) (hcov : zeroLocus K I = ⋃ i, V i) :
    (MvPolynomial σ K ⧸ I) ≃ₐ[K] ∀ i, (MvPolynomial σ K ⧸ vanishingIdeal K (V i)) :=
  let hIeq : I = ⨅ i, vanishingIdeal K (V i) :=
    eq_iInf_vanishingIdeal_of_isRadical_of_cover hI hcov
  let hcop : Pairwise (IsCoprime on fun i ↦ vanishingIdeal K (V i)) := fun _ _ hij ↦
    isCoprime_vanishingIdeal_of_disjoint (hclosed _) (hclosed _) (hdisj hij)
  (Ideal.quotientEquivAlgOfEq K hIeq).trans <|
    AlgEquiv.ofCommutes
      (e := Ideal.quotientInfRingEquivPiQuotient (fun i ↦ vanishingIdeal K (V i)) hcop)
      fun c ↦ by ext i; rfl

@[simp]
theorem quotientAlgEquivPiQuotientVanishingIdeal_mk {K σ ι : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] [Finite ι] {I : Ideal (MvPolynomial σ K)} (hI : I.IsRadical)
    {V : ι → Set (σ → K)}
    (hclosed : ∀ i, @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (V i))
    (hdisj : Pairwise (Disjoint on V)) (hcov : zeroLocus K I = ⋃ i, V i)
    (p : MvPolynomial σ K) (i : ι) :
    quotientAlgEquivPiQuotientVanishingIdeal hI hclosed hdisj hcov (Ideal.Quotient.mk I p) i =
      Ideal.Quotient.mk (vanishingIdeal K (V i)) p :=
  rfl

/-- Over an algebraically closed field `K` with finite `σ`, if `I` is radical and `zeroLocus K I`
is a finite disjoint union of Zariski-closed irreducible components `V i`, then
`MvPolynomial σ K ⧸ I` has only finitely many finite-dimensional `K`-subalgebras. -/
theorem finite_finiteDimensional_subalgebra_quotient_of_disjoint_components {K σ ι : Type*}
    [Field K] [IsAlgClosed K] [Finite σ] [Finite ι] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsRadical) {V : ι → Set (σ → K)}
    (hclosed : ∀ i, @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (V i))
    (hirr : ∀ i, @IsIrreducible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (V i))
    (hdisj : Pairwise (Disjoint on V)) (hcov : zeroLocus K I = ⋃ i, V i) :
    Finite {S : Subalgebra K (MvPolynomial σ K ⧸ I) // FiniteDimensional K S} := by
  have hdom : ∀ i, IsDomain (MvPolynomial σ K ⧸ vanishingIdeal K (V i)) := fun i ↦
    isDomain_quotient_vanishingIdeal_of_isIrreducible (hirr i)
  let e := quotientAlgEquivPiQuotientVanishingIdeal hI hclosed hdisj hcov
  have : Finite {T : Subalgebra K (∀ i, MvPolynomial σ K ⧸ vanishingIdeal K (V i)) //
      FiniteDimensional K T} := Subalgebra.finite_finiteDimensional_pi_of_isDomain
  exact Subalgebra.finite_finiteDimensional_of_injective (f := e.toAlgHom) e.injective

/-- Under the hypotheses of `quotientAlgEquivPiQuotientVanishingIdeal` with irreducible components
`V i`, the reduced coordinate algebra `MvPolynomial σ K ⧸ I` embeds injectively via a `K`-algebra
homomorphism into the finite product of function fields
`∀ i, FractionRing (MvPolynomial σ K ⧸ vanishingIdeal K (V i))`. -/
theorem exists_injective_algHom_pi_field_quotient_of_disjoint_components {K : Type u} {σ : Type v}
    {ι : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite ι] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsRadical) {V : ι → Set (σ → K)}
    (hclosed : ∀ i, @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (V i))
    (hirr : ∀ i, @IsIrreducible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (V i))
    (hdisj : Pairwise (Disjoint on V)) (hcov : zeroLocus K I = ⋃ i, V i) :
    ∃ (L : ι → Type (max u v)) (_ : ∀ i, Field (L i)) (_ : ∀ i, Algebra K (L i))
      (f : (MvPolynomial σ K ⧸ I) →ₐ[K] ∀ i, L i), Function.Injective f := by
  have hdom : ∀ i, IsDomain (MvPolynomial σ K ⧸ vanishingIdeal K (V i)) := fun i ↦
    isDomain_quotient_vanishingIdeal_of_isIrreducible (hirr i)
  let e := quotientAlgEquivPiQuotientVanishingIdeal hI hclosed hdisj hcov
  let g := Pi.toFractionRingAlgHom K (fun i ↦ MvPolynomial σ K ⧸ vanishingIdeal K (V i))
  exact ⟨fun i ↦ FractionRing (MvPolynomial σ K ⧸ vanishingIdeal K (V i)),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, g.comp e.toAlgHom,
    (Pi.toFractionRingAlgHom_injective K _).comp e.injective⟩

end AffineZariskiCRT

end MvPolynomial

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

namespace MonoidAlgebra

/-- Non-vacuity witness on `Multiplicative ℤ` over `ℂ`: `MonoidAlgebra ℂ (Multiplicative ℤ)` is an
integral domain whose unique finite-dimensional `ℂ`-subalgebra is `⊥`. -/
theorem subalgebra_eq_bot_complex_int (S : Subalgebra ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)))
    [FiniteDimensional ℂ S] : S = ⊥ :=
  Subalgebra.eq_bot_of_finiteDimensional_of_isDomain S

/-- Non-vacuity splitting witness on `Multiplicative (ZMod 2)` over `ℂ`:
`MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ≃ₐ[ℂ] (Fin 2 → ℂ)`. -/
theorem nonempty_algEquiv_complex_zmod_two_fin_two :
    Nonempty (MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ≃ₐ[ℂ] (Fin 2 → ℂ)) := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨e⟩ := nonempty_algEquiv_pi_fin_of_finite ℂ (Multiplicative (ZMod 2))
  exact ⟨e.trans (AlgEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) (finCongr hcard))⟩

/-- Torsion separation witness: `MonoidAlgebra ℂ (Multiplicative (ZMod 2))` admits a
finite-dimensional `ℂ`-subalgebra strictly larger than `⊥` (namely `⊤`). -/
theorem exists_finiteDimensional_subalgebra_ne_bot_complex_zmod_two :
    ∃ S : Subalgebra ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))),
      FiniteDimensional ℂ S ∧ S ≠ ⊥ := by
  refine ⟨⊤, ?_, ?_⟩
  · have : FiniteDimensional ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) :=
      Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℂ)
    exact FiniteDimensional.of_injective (Subalgebra.val (⊤ : Subalgebra ℂ _)).toLinearMap
      Subtype.val_injective
  · intro htop
    have hmem : single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℂ) ∈
        (⊥ : Subalgebra ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2)))) :=
      htop ▸ (trivial : single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℂ) ∈
        (⊤ : Subalgebra ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2)))))
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
    have hcoeff := congrArg
      (fun x : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ↦
        x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) hc
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
      decide
    simp [Algebra.algebraMap_eq_smul_one, one_def, coeff_single, hne] at hcoeff

end MonoidAlgebra

namespace Subalgebra

/-- Sharpness witness for `eq_bot_of_finiteDimensional_of_isDomain`: the hypothesis `IsAlgClosed K`
cannot be dropped, because `ℂ` is an integral domain over `ℝ` with `FiniteDimensional ℝ (⊤ :
Subalgebra ℝ ℂ)` yet `(⊤ : Subalgebra ℝ ℂ) ≠ ⊥`. -/
theorem exists_finiteDimensional_ne_bot_real_complex :
    ∃ S : Subalgebra ℝ ℂ, FiniteDimensional ℝ S ∧ S ≠ ⊥ := by
  refine ⟨⊤, ?_, ?_⟩
  · exact FiniteDimensional.of_injective (Subalgebra.val (⊤ : Subalgebra ℝ ℂ)).toLinearMap
      Subtype.val_injective
  · intro htop
    have hI : Complex.I ∈ (⊥ : Subalgebra ℝ ℂ) :=
      htop ▸ (trivial : Complex.I ∈ (⊤ : Subalgebra ℝ ℂ))
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hI
    have him := congrArg Complex.im hr
    simp at him

end Subalgebra

namespace MvPolynomial

/-- Non-vacuity witness for the affine Zariski Chinese Remainder decomposition: the radical ideal
`Ideal.span {X 0 * (X 0 - 1)}` of `MvPolynomial (Fin 1) ℂ` has zero locus covered by the two
disjoint Zariski-closed irreducible singletons `{fun _ ↦ 0}` and `{fun _ ↦ 1}`. -/
theorem exists_disjoint_components_complex_fin_one :
    let I : Ideal (MvPolynomial (Fin 1) ℂ) := Ideal.span {X 0 * (X 0 - 1)}
    let V : Fin 2 → Set (Fin 1 → ℂ) := fun i ↦ if i = 0 then {fun _ ↦ 0} else {fun _ ↦ 1}
    I.IsRadical ∧
      (∀ i, @IsClosed (Fin 1 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) (V i)) ∧
      (∀ i, @IsIrreducible (Fin 1 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) (V i)) ∧
      Pairwise (Disjoint on V) ∧
      zeroLocus ℂ I = ⋃ i, V i := by
  intro I V
  have hcov : zeroLocus ℂ I = ⋃ i, V i := by
    ext x
    simp only [I, V, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_mul,
      map_sub, aeval_X, map_one, mul_eq_zero, sub_eq_zero, Set.mem_iUnion, Fin.exists_fin_two,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    constructor
    · rintro (h0 | h1)
      · exact Or.inl (funext fun i ↦ by fin_cases i; exact h0)
      · exact Or.inr (funext fun i ↦ by fin_cases i; exact h1)
    · rintro (rfl | rfl) <;> simp
  have hclosed : ∀ i, @IsClosed (Fin 1 → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) (V i) := by
    let _ : TopologicalSpace (Fin 1 → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)
    have : T1Space (Fin 1 → ℂ) := AlgebraicGeometry.t1Space_affineZariski
    intro i
    fin_cases i <;> exact isClosed_singleton
  have hirr : ∀ i, @IsIrreducible (Fin 1 → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) (V i) := by
    let _ : TopologicalSpace (Fin 1 → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)
    intro i
    fin_cases i <;> exact isIrreducible_singleton
  have hdisj : Pairwise (Disjoint on V) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 : x = fun _ ↦ 0 := hxi
      have h1 : x = fun _ ↦ 1 := hxj
      exact zero_ne_one (congrFun (h0.symm.trans h1) 0)
    · have h1 : x = fun _ ↦ 1 := hxi
      have h0 : x = fun _ ↦ 0 := hxj
      exact one_ne_zero (congrFun (h1.symm.trans h0) 0)
    · exact hij rfl
  have hrad : I.IsRadical := by
    intro p ⟨n, hpn⟩
    let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ := aeval (fun _ : Fin 1 ↦ Polynomial.X)
    let ψ : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (X (0 : Fin 1))
    have hψφ : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
      ext i; fin_cases i; simp [φ, ψ]
    have heval (c : ℂ) (q : MvPolynomial (Fin 1) ℂ) :
        (φ q).eval c = aeval (fun _ : Fin 1 ↦ c) q := by
      have hc : (Polynomial.aeval c).comp φ = aeval (fun _ : Fin 1 ↦ c) := by
        ext i; simp [φ]
      simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hc q
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hpn
    have hroot0 : (φ p).IsRoot 0 := by
      rw [Polynomial.IsRoot.def, heval 0 p]
      have h0 := congrArg (aeval (fun _ : Fin 1 ↦ (0 : ℂ))) hr
      simp only [map_pow, map_mul, map_sub, aeval_X, map_one, zero_mul] at h0
      exact eq_zero_of_pow_eq_zero h0
    have hroot1 : (φ p).IsRoot 1 := by
      rw [Polynomial.IsRoot.def, heval 1 p]
      have h1 := congrArg (aeval (fun _ : Fin 1 ↦ (1 : ℂ))) hr
      simp only [map_pow, map_mul, map_sub, aeval_X, map_one, sub_self, mul_zero, zero_mul] at h1
      exact eq_zero_of_pow_eq_zero h1
    have hdvd0 : Polynomial.X ∣ φ p := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hroot0
    have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ∣ φ p :=
      Polynomial.dvd_iff_isRoot.mpr hroot1
    have hcop : IsCoprime (Polynomial.X : Polynomial ℂ) (Polynomial.X - Polynomial.C 1) :=
      ⟨1, -1, by simp⟩
    obtain ⟨q, hq⟩ := hcop.mul_dvd hdvd0 hdvd1
    rw [Ideal.mem_span_singleton]
    refine ⟨ψ q, ?_⟩
    have hback := congrArg ψ hq
    have hψφp : ψ (φ p) = p := AlgHom.congr_fun hψφ p
    rw [hψφp, map_mul, map_mul, map_sub] at hback
    simpa [ψ] using hback
  exact ⟨hrad, hclosed, hirr, hdisj, hcov⟩

end MvPolynomial

end Witnesses
