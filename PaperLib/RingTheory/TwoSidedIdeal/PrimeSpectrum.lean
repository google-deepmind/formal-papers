module

public import PaperLib.Algebra.Semiring.TwoSidedPrime
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
public import Mathlib.Topology.Order.HullKernel
public import TauCeti.RingTheory.Spectrum.Primitive.Basic

import Mathlib.RingTheory.Ideal.Int

/-!
# The Noncommutative Prime Spectrum and Hull–Kernel Topology

This module develops the noncommutative prime spectrum `TwoSidedIdeal.PrimeSpectrum R` (`Spec₂(R)`)
of an associative ring `R` equipped with its hull–kernel (Jacobson–Zariski) topology, building on
`PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical`, `PaperLib.Algebra.Semiring.TwoSidedPrime`,
`Mathlib.Topology.Order.HullKernel` (relative `Topology.lower` topology),
`TauCeti.RingTheory.Spectrum.Primitive.Basic`, and `Mathlib.RingTheory.Spectrum.Prime.Topology`:

- `TwoSidedIdeal.PrimeSpectrum R` over `[NonUnitalRing R]`, together with `hull` and `kernel`, the
  antitone Galois connection, identities `kernel (hull I) = I.primeRadical`,
  `hull I.primeRadical = hull I`, and `hull (I * J) = hull (I ⊓ J) = hull I ∪ hull J`, and the
  `T₀` hull–kernel topology (realized as the relative `Topology.lower` topology on prime two-sided
  ideals via `Mathlib.Topology.Order.HullKernel`) with `closure X = hull (kernel X)`.
- Over `[Ring R]`, the order anti-isomorphism `closedsOrderIsoSemiprime` between closed subsets of
  `PrimeSpectrum R` and semiprime two-sided ideals of `R`.
- Topological irreducibility characterizations `isIrreducible_hull_iff` and `irreducibleSpace_iff`,
  showing in particular that `PrimeSpectrum R` is irreducible whenever `R` is a prime ring.
- Functorial bridges: topological embedding `ofPrimitiveSpectrum` from
  `TauCeti.PrimitiveSpectrum R`, continuous central contraction `comapCenter` to
  `_root_.PrimeSpectrum (Subalgebra.center k A)`, closed embedding `comapOfSurjective` with range
  `hull (ker f)`, semiring two-sided prime unification `isPrime_iff_asIdeal_isTwoSidedPrime`,
  `Ideal.isTwoSidedPrime_iff_toTwoSided_isPrime`, and Zariski homeomorphism
  `homeomorphTwoSidedPrimeSpectrum` factoring the commutative Zariski homeomorphism
  `homeomorphPrimeSpectrum` (`homeomorphPrimeSpectrum_eq_trans`), Morita matrix homeomorphism
  `homeomorphMatrix`, and `[Nontrivial]` irreducibility witnesses in `Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

* `TwoSidedIdeal.PrimeSpectrum`, `TwoSidedIdeal.PrimeSpectrum.hull`,
  `TwoSidedIdeal.PrimeSpectrum.kernel`, `TwoSidedIdeal.PrimeSpectrum.gc`,
  `TwoSidedIdeal.PrimeSpectrum.instTopologicalSpace`, `TwoSidedIdeal.PrimeSpectrum.instT0Space`,
  `TwoSidedIdeal.PrimeSpectrum.closedsOrderIsoSemiprime`.
* `TwoSidedIdeal.PrimeSpectrum.isIrreducible_hull_iff`,
  `TwoSidedIdeal.PrimeSpectrum.irreducibleSpace_iff`,
  `TwoSidedIdeal.PrimeSpectrum.instIrreducibleSpaceOfIsPrimeRing`.
* `TwoSidedIdeal.isPrime_iff_asIdeal_isTwoSidedPrime`,
  `Ideal.isTwoSidedPrime_iff_toTwoSided_isPrime`.
* `TwoSidedIdeal.PrimeSpectrum.ofPrimitiveSpectrum`,
  `TwoSidedIdeal.PrimeSpectrum.isEmbedding_ofPrimitiveSpectrum`,
  `TwoSidedIdeal.PrimeSpectrum.comapCenter`,
  `TwoSidedIdeal.PrimeSpectrum.comapOfSurjective`,
  `TwoSidedIdeal.PrimeSpectrum.isClosedEmbedding_comapOfSurjective`,
  `TwoSidedIdeal.PrimeSpectrum.homeomorphTwoSidedPrimeSpectrum`,
  `TwoSidedIdeal.PrimeSpectrum.homeomorphPrimeSpectrum`,
  `TwoSidedIdeal.PrimeSpectrum.homeomorphPrimeSpectrum_eq_trans`,
  `TwoSidedIdeal.PrimeSpectrum.homeomorphMatrix`.
* `TwoSidedIdeal.PrimeSpectrum.instNontrivialMatrixInt`,
  `TwoSidedIdeal.PrimeSpectrum.isIrreducible_hull_matrix_span_four_int`,
  `TwoSidedIdeal.PrimeSpectrum.not_isIrreducible_hull_matrix_span_six_int`.
-/

public section

open scoped Topology

namespace TwoSidedIdeal

/-! ### 1. The noncommutative prime spectrum and hull–kernel Galois calculus -/

/-- The *noncommutative prime spectrum* `TwoSidedIdeal.PrimeSpectrum R` (`Spec₂(R)`) of an
associative ring `R` is the type of all prime two-sided ideals of `R`. -/
@[ext]
structure PrimeSpectrum (R : Type*) [NonUnitalRing R] where
  /-- The underlying two-sided ideal of a point in `PrimeSpectrum R`. -/
  asTwoSidedIdeal : TwoSidedIdeal R
  /-- Proof that the underlying two-sided ideal is prime. -/
  isPrime : asTwoSidedIdeal.IsPrime

attribute [instance] PrimeSpectrum.isPrime

namespace PrimeSpectrum

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R]

private def equivSubtype : PrimeSpectrum R ≃ {I : TwoSidedIdeal R | I.IsPrime} where
  toFun P := ⟨P.asTwoSidedIdeal, P.isPrime⟩
  invFun I := ⟨I.val, I.property⟩

private theorem infPrime (I : TwoSidedIdeal R) (hI : I.IsPrime) : InfPrime I := by
  refine ⟨?_, fun J K h ↦ hI.le_or_le_of_inf_le h⟩
  intro h
  exact hI.ne_top (isMax_iff_eq_top.mp h)

/-- Membership of ring elements in a point of `PrimeSpectrum R`, via `asTwoSidedIdeal`. -/
instance instSetLike : SetLike (PrimeSpectrum R) R where
  coe P := (P.asTwoSidedIdeal : Set R)
  coe_injective _ _ h := PrimeSpectrum.ext (SetLike.coe_injective h)

/-- Definitional coercion of a point in `PrimeSpectrum R` to `Set R`. -/
theorem coe_def (P : PrimeSpectrum R) : (P : Set R) = (P.asTwoSidedIdeal : Set R) := by rfl

/-- Membership of an element `x` in `P : PrimeSpectrum R` means `x ∈ P.asTwoSidedIdeal`. -/
@[simp, grind =]
theorem mem_iff {P : PrimeSpectrum R} {x : R} : x ∈ P ↔ x ∈ P.asTwoSidedIdeal := Iff.rfl

/-- The *hull* of a two-sided ideal `I` is `{P ∈ Spec₂(R) | I ≤ P.asTwoSidedIdeal}`. -/
def hull (I : TwoSidedIdeal R) : Set (PrimeSpectrum R) :=
  equivSubtype ⁻¹' _root_.PrimitiveSpectrum.hull {J : TwoSidedIdeal R | J.IsPrime} I

/-- Definitional expansion of `TwoSidedIdeal.PrimeSpectrum.hull`. -/
theorem hull_def (I : TwoSidedIdeal R) :
    hull I = {P : PrimeSpectrum R | I ≤ P.asTwoSidedIdeal} := by rfl

/-- Membership in `hull I` holds iff `I ≤ P.asTwoSidedIdeal`. -/
@[simp, grind =]
theorem mem_hull {I : TwoSidedIdeal R} {P : PrimeSpectrum R} :
    P ∈ hull I ↔ I ≤ P.asTwoSidedIdeal := Iff.rfl

/-- The *kernel* of a subset `X ⊆ Spec₂(R)` is the intersection `sInf (asTwoSidedIdeal '' X)`
of all prime two-sided ideals in `X`. -/
def kernel (X : Set (PrimeSpectrum R)) : TwoSidedIdeal R :=
  _root_.PrimitiveSpectrum.kernel (equivSubtype '' X)

/-- Definitional expansion of `TwoSidedIdeal.PrimeSpectrum.kernel`. -/
theorem kernel_def (X : Set (PrimeSpectrum R)) :
    kernel X = sInf (asTwoSidedIdeal '' X) := by
  simp only [kernel, _root_.PrimitiveSpectrum.kernel, Set.image_image, equivSubtype]
  rfl

/-- An element `x` lies in `kernel X` iff `x ∈ P.asTwoSidedIdeal` for all `P ∈ X`. -/
@[simp, grind =]
theorem mem_kernel {X : Set (PrimeSpectrum R)} {x : R} :
    x ∈ kernel X ↔ ∀ P ∈ X, x ∈ P.asTwoSidedIdeal := by
  rw [kernel_def, mem_sInf, Set.forall_mem_image]

/-- The kernel of the empty subset of `PrimeSpectrum R` is the improper ideal `⊤`. -/
@[simp]
theorem kernel_empty : kernel (∅ : Set (PrimeSpectrum R)) = ⊤ := by
  ext x; simp

/-- The kernel of a singleton `{P}` in `PrimeSpectrum R` is `P.asTwoSidedIdeal`. -/
@[simp]
theorem kernel_singleton (P : PrimeSpectrum R) : kernel {P} = P.asTwoSidedIdeal := by
  ext x; simp

/-- Antitone adjunction relation `X ⊆ hull I ↔ I ≤ kernel X`. -/
theorem subset_hull_iff_le_kernel {X : Set (PrimeSpectrum R)} {I : TwoSidedIdeal R} :
    X ⊆ hull I ↔ I ≤ kernel X := by
  simpa only [hull, kernel, Set.image_subset_iff, OrderDual.toDual_le_toDual,
    OrderDual.ofDual_toDual] using
    (_root_.PrimitiveSpectrum.gc (equivSubtype '' X) (OrderDual.toDual I)).symm

/-- `hull` and `kernel` form an antitone Galois connection between `TwoSidedIdeal R` and
`Set (PrimeSpectrum R)`. -/
theorem gc : GaloisConnection
    (fun I : TwoSidedIdeal R ↦ OrderDual.toDual (hull I))
    (fun X ↦ kernel (OrderDual.ofDual X)) :=
  fun _ _ ↦ subset_hull_iff_le_kernel

/-- `hull` reverses inclusion of two-sided ideals. -/
theorem hull_anti {I J : TwoSidedIdeal R} (h : I ≤ J) : hull J ⊆ hull I :=
  fun _ hP ↦ h.trans hP

/-- `kernel` reverses inclusion of subsets of `PrimeSpectrum R`. -/
theorem kernel_anti {X Y : Set (PrimeSpectrum R)} (h : X ⊆ Y) : kernel Y ≤ kernel X :=
  fun _ hx ↦ mem_kernel.mpr fun P hP ↦ mem_kernel.mp hx P (h hP)

/-- Every subset `X ⊆ PrimeSpectrum R` is contained in `hull (kernel X)`. -/
theorem subset_hull_kernel (X : Set (PrimeSpectrum R)) : X ⊆ hull (kernel X) :=
  subset_hull_iff_le_kernel.mpr le_rfl

/-- The kernel of `hull I` equals the prime radical `I.primeRadical`. -/
@[simp]
theorem kernel_hull_eq_primeRadical (I : TwoSidedIdeal R) :
    kernel (hull I) = I.primeRadical := by
  ext x
  rw [mem_kernel, mem_primeRadical_iff]
  exact ⟨fun h P hP hIP ↦ h ⟨P, hP⟩ hIP, fun h P hIP ↦ h P.asTwoSidedIdeal P.isPrime hIP⟩

/-- Taking the prime radical of `I` leaves `hull I` unchanged. -/
@[simp]
theorem hull_primeRadical (I : TwoSidedIdeal R) : hull I.primeRadical = hull I := by
  rw [← kernel_hull_eq_primeRadical]
  exact gc.l_u_l_eq_l I

/-- Two two-sided ideals have equal hulls iff they have equal prime radicals. -/
theorem hull_eq_hull_iff {I J : TwoSidedIdeal R} :
    hull I = hull J ↔ I.primeRadical = J.primeRadical :=
  ⟨fun h ↦ by rw [← kernel_hull_eq_primeRadical, h, kernel_hull_eq_primeRadical],
    fun h ↦ by rw [← hull_primeRadical I, h, hull_primeRadical J]⟩

/-- The hull of the zero ideal `⊥` is the entire prime spectrum `Set.univ`. -/
@[simp]
theorem hull_bot : hull (⊥ : TwoSidedIdeal R) = Set.univ := by
  ext P; simp

/-- The hull of the improper ideal `⊤` is empty. -/
@[simp]
theorem hull_top : hull (⊤ : TwoSidedIdeal R) = ∅ := by
  ext P
  simp only [mem_hull, top_le_iff, Set.mem_empty_iff_false, iff_false]
  exact P.isPrime.ne_top

/-- `hull` sends indexed suprema of two-sided ideals to indexed intersections. -/
theorem hull_iSup {ι : Sort*} (I : ι → TwoSidedIdeal R) :
    hull (⨆ i, I i) = ⋂ i, hull (I i) := by
  simpa only [hull, Set.preimage_iInter] using
    congrArg (fun s ↦ equivSubtype ⁻¹' s) (_root_.PrimitiveSpectrum.hull_iSup I)

/-- `hull` sends arbitrary set suprema `sSup S` of two-sided ideals to intersections. -/
theorem hull_sSup (S : Set (TwoSidedIdeal R)) :
    hull (sSup S) = ⋂ I ∈ S, hull I := by
  ext P; simp

/-- `hull` sends ideal multiplication `I * J` to binary union `hull I ∪ hull J`. -/
theorem hull_mul (I J : TwoSidedIdeal R) : hull (I * J) = hull I ∪ hull J := by
  ext P
  simp only [mem_hull, Set.mem_union]
  exact ⟨fun h ↦ P.isPrime.le_or_le h,
    fun h ↦ h.elim (fun hI ↦ (mul_le_inf.trans inf_le_left).trans hI)
      (fun hJ ↦ (mul_le_inf.trans inf_le_right).trans hJ)⟩

/-- `hull` sends binary intersection `I ⊓ J` to binary union `hull I ∪ hull J`. -/
theorem hull_inf (I J : TwoSidedIdeal R) : hull (I ⊓ J) = hull I ∪ hull J :=
  congrArg (fun s ↦ equivSubtype ⁻¹' s) (_root_.PrimitiveSpectrum.hull_inf infPrime I J)

/-- Ideal multiplication and intersection define identical hulls: `hull (I * J) = hull (I ⊓ J)`. -/
theorem hull_mul_eq_hull_inf (I J : TwoSidedIdeal R) : hull (I * J) = hull (I ⊓ J) := by
  rw [hull_mul, hull_inf]

/-! ### 2. Hull–kernel topology, `T₀` separation, and irreducibility -/

private local instance instLowerTopologicalSpaceTwoSidedIdeal :
    TopologicalSpace (TwoSidedIdeal R) := Topology.lower _

private local instance instIsLowerTwoSidedIdeal : Topology.IsLower (TwoSidedIdeal R) := ⟨rfl⟩

/-- The *hull–kernel* (or *Jacobson–Zariski*) topology on `PrimeSpectrum R` is the relative
lower topology (`Topology.lower`) on prime two-sided ideals, whose closed subsets are precisely
`hull I` for two-sided ideals `I : TwoSidedIdeal R`. -/
instance instTopologicalSpace : TopologicalSpace (PrimeSpectrum R) :=
  TopologicalSpace.induced (fun P : PrimeSpectrum R ↦
    (⟨P.asTwoSidedIdeal, P.isPrime⟩ : {I : TwoSidedIdeal R | I.IsPrime}))
    (@TopologicalSpace.induced _ _ Subtype.val (Topology.lower _))

private def homeomorphSubtype : PrimeSpectrum R ≃ₜ {I : TwoSidedIdeal R | I.IsPrime} :=
  equivSubtype.toHomeomorphOfIsInducing ⟨rfl⟩

/-- A subset `U` of `PrimeSpectrum R` is open iff its complement is `hull I` for some
two-sided ideal `I`. -/
theorem isOpen_iff (U : Set (PrimeSpectrum R)) :
    IsOpen U ↔ ∃ I : TwoSidedIdeal R, Uᶜ = hull I := by
  rw [← homeomorphSubtype.isOpen_image, _root_.PrimitiveSpectrum.isOpen_iff infPrime]
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨I, ?_⟩, fun ⟨I, hI⟩ ↦ ⟨I, ?_⟩⟩
  · rw [← compl_inj_iff, compl_compl, hull, ← Set.preimage_compl, ← hI]
    exact (equivSubtype.injective.preimage_image U).symm
  · rw [← compl_inj_iff, compl_compl]
    calc
      (homeomorphSubtype '' U)ᶜ = equivSubtype '' Uᶜ := by
        simpa [homeomorphSubtype] using (equivSubtype.image_compl U).symm
      _ = equivSubtype '' (equivSubtype ⁻¹' _root_.PrimitiveSpectrum.hull _ I) := by
        rw [hI, hull]
      _ = _root_.PrimitiveSpectrum.hull _ I := equivSubtype.surjective.image_preimage _

/-- A subset `Z` of `PrimeSpectrum R` is closed iff `Z = hull I` for some two-sided ideal `I`. -/
theorem isClosed_iff (Z : Set (PrimeSpectrum R)) :
    IsClosed Z ↔ ∃ I : TwoSidedIdeal R, Z = hull I := by
  rw [← homeomorphSubtype.isClosed_image, _root_.PrimitiveSpectrum.isClosed_iff infPrime]
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨I, ?_⟩, fun ⟨I, hI⟩ ↦ ⟨I, ?_⟩⟩
  · simpa only [hull, ← hI, homeomorphSubtype, Equiv.toHomeomorphOfIsInducing_apply] using
      (equivSubtype.injective.preimage_image Z).symm
  · rw [hI]
    simpa only [homeomorphSubtype, Equiv.toHomeomorphOfIsInducing_apply, hull] using
      equivSubtype.surjective.image_preimage (_root_.PrimitiveSpectrum.hull _ I)

/-- For every two-sided ideal `I`, `hull I` is closed in `PrimeSpectrum R`. -/
theorem isClosed_hull (I : TwoSidedIdeal R) : IsClosed (hull I) :=
  (isClosed_iff _).mpr ⟨I, rfl⟩

/-- The topological closure of any subset `X ⊆ PrimeSpectrum R` equals `hull (kernel X)`. -/
theorem closure_eq_hull_kernel (X : Set (PrimeSpectrum R)) :
    closure X = hull (kernel X) := by
  refine Set.Subset.antisymm (closure_minimal (subset_hull_kernel X) (isClosed_hull _)) ?_
  obtain ⟨I, hI⟩ := (isClosed_iff (closure X)).mp isClosed_closure
  rw [hI]
  exact hull_anti (subset_hull_iff_le_kernel.mp (hI ▸ subset_closure))

/-- A subset `X` of `PrimeSpectrum R` is closed iff `hull (kernel X) = X`. -/
theorem isClosed_iff_hull_kernel (X : Set (PrimeSpectrum R)) :
    IsClosed X ↔ hull (kernel X) = X := by
  rw [← closure_eq_hull_kernel, closure_eq_iff_isClosed]

/-- Taking topological closure in `PrimeSpectrum R` leaves `kernel` unchanged. -/
@[simp]
theorem kernel_closure (X : Set (PrimeSpectrum R)) : kernel (closure X) = kernel X := by
  refine le_antisymm (kernel_anti subset_closure) ?_
  rw [closure_eq_hull_kernel]
  exact subset_hull_iff_le_kernel.mp Set.Subset.rfl

/-- The closure of a singleton `{P}` in `PrimeSpectrum R` equals `hull P.asTwoSidedIdeal`. -/
theorem closure_singleton (P : PrimeSpectrum R) :
    closure ({P} : Set (PrimeSpectrum R)) = hull P.asTwoSidedIdeal := by
  rw [closure_eq_hull_kernel, kernel_singleton]

/-- The hull–kernel topology on `PrimeSpectrum R` satisfies the `T₀` separation axiom. -/
instance instT0Space : T0Space (PrimeSpectrum R) :=
  homeomorphSubtype.symm.t0Space

/-- **Irreducibility criterion**: for any two-sided ideal `I`, the closed subset `hull I` is
irreducible in `PrimeSpectrum R` if and only if `I.primeRadical` is a prime two-sided ideal. -/
theorem isIrreducible_hull_iff {I : TwoSidedIdeal R} :
    IsIrreducible (hull I) ↔ I.primeRadical.IsPrime := by
  refine ⟨fun ⟨hne, hpre⟩ ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨P₀, hIP₀⟩ := hne
    refine ⟨fun htop ↦ P₀.isPrime.ne_top
      (eq_top_iff.mpr ((htop ▸ primeRadical_le_of_isPrime P₀.isPrime hIP₀))),
      fun {J₁ J₂} hJ ↦ ?_⟩
    by_contra! hnot
    have hm₁ : (hull I ∩ (hull J₁)ᶜ).Nonempty := by
      by_contra h1
      apply hnot.1
      rw [← kernel_hull_eq_primeRadical, ← subset_hull_iff_le_kernel]
      intro P hPI
      by_contra hPJ₁
      exact h1 ⟨P, hPI, hPJ₁⟩
    have hm₂ : (hull I ∩ (hull J₂)ᶜ).Nonempty := by
      by_contra h2
      apply hnot.2
      rw [← kernel_hull_eq_primeRadical, ← subset_hull_iff_le_kernel]
      intro P hPI
      by_contra hPJ₂
      exact h2 ⟨P, hPI, hPJ₂⟩
    obtain ⟨Q, hQI, hQJ₁, hQJ₂⟩ :=
      hpre (hull J₁)ᶜ (hull J₂)ᶜ (isClosed_hull J₁).isOpen_compl
        (isClosed_hull J₂).isOpen_compl hm₁ hm₂
    have hQrad : I.primeRadical ≤ Q.asTwoSidedIdeal :=
      primeRadical_le_of_isPrime Q.isPrime hQI
    rcases Q.isPrime.le_or_le (hJ.trans hQrad) with h1 | h2
    · exact hQJ₁ h1
    · exact hQJ₂ h2
  · let Q : PrimeSpectrum R := ⟨I.primeRadical, hP⟩
    have hQ : Q ∈ hull I := le_primeRadical I
    refine ⟨⟨Q, hQ⟩, fun U₁ U₂ hU₁ hU₂ ⟨P₁, hP₁I, hP₁U⟩ ⟨P₂, hP₂I, hP₂U⟩ ↦ ?_⟩
    obtain ⟨J₁, hJ₁⟩ := (isOpen_iff U₁).mp hU₁
    obtain ⟨J₂, hJ₂⟩ := (isOpen_iff U₂).mp hU₂
    have hP₁not : P₁ ∉ hull J₁ := by
      rw [← hJ₁, Set.mem_compl_iff, not_not]
      exact hP₁U
    have hP₂not : P₂ ∉ hull J₂ := by
      rw [← hJ₂, Set.mem_compl_iff, not_not]
      exact hP₂U
    refine ⟨Q, hQ, ?_, ?_⟩
    · by_contra hQ1
      exact hP₁not ((hJ₁ ▸ Set.mem_compl hQ1 : Q ∈ hull J₁).trans
        (primeRadical_le_of_isPrime P₁.isPrime hP₁I))
    · by_contra hQ2
      exact hP₂not ((hJ₂ ▸ Set.mem_compl hQ2 : Q ∈ hull J₂).trans
        (primeRadical_le_of_isPrime P₂.isPrime hP₂I))

/-- `PrimeSpectrum R` is an irreducible topological space if and only if
`(⊥ : TwoSidedIdeal R).primeRadical` is prime. -/
theorem irreducibleSpace_iff :
    IrreducibleSpace (PrimeSpectrum R) ↔ (⊥ : TwoSidedIdeal R).primeRadical.IsPrime := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hull_bot, isIrreducible_hull_iff]

/-- Over a prime ring `R`, `PrimeSpectrum R` is an irreducible topological space. -/
instance instIrreducibleSpaceOfIsPrimeRing [IsPrimeRing R] :
    IrreducibleSpace (PrimeSpectrum R) :=
  irreducibleSpace_iff.mpr <| by
    rw [primeRadical_eq_self_of_isPrime (inferInstance : (⊥ : TwoSidedIdeal R).IsPrime)]
    infer_instance

end NonUnitalRing

section ClosedsOrderIso

variable {R : Type*} [Ring R]

/-- Over a unital ring `R`, `kernel` and `hull` establish an order isomorphism between the lattice
of closed subsets of `PrimeSpectrum R` and the order dual of semiprime two-sided ideals of `R`. -/
def closedsOrderIsoSemiprime :
    TopologicalSpace.Closeds (PrimeSpectrum R) ≃o {I : TwoSidedIdeal R // I.IsSemiprime}ᵒᵈ where
  toFun Z := OrderDual.toDual ⟨kernel (Z : Set (PrimeSpectrum R)), by
    obtain ⟨I, hI⟩ := (isClosed_iff (Z : Set (PrimeSpectrum R))).mp Z.isClosed
    rw [hI, kernel_hull_eq_primeRadical]
    infer_instance⟩
  invFun I := ⟨hull (OrderDual.ofDual I).val, isClosed_hull _⟩
  left_inv Z := TopologicalSpace.Closeds.ext ((isClosed_iff_hull_kernel _).mp Z.isClosed)
  right_inv I := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    change kernel (hull (OrderDual.ofDual I).val) = (OrderDual.ofDual I).val
    rw [kernel_hull_eq_primeRadical]
    exact isSemiprime_iff_primeRadical_eq_self.mp (OrderDual.ofDual I).property
  map_rel_iff' {Z₁ Z₂} := by
    change kernel (Z₂ : Set (PrimeSpectrum R)) ≤ kernel (Z₁ : Set (PrimeSpectrum R)) ↔ Z₁ ≤ Z₂
    refine ⟨fun h ↦ ?_, fun h ↦ kernel_anti h⟩
    change (Z₁ : Set (PrimeSpectrum R)) ⊆ (Z₂ : Set (PrimeSpectrum R))
    rw [← (isClosed_iff_hull_kernel _).mp Z₁.isClosed,
      ← (isClosed_iff_hull_kernel _).mp Z₂.isClosed]
    exact hull_anti h

/-- The semiprime ideal underlying `closedsOrderIsoSemiprime Z` is `kernel Z`. -/
@[simp, grind =]
theorem coe_ofDual_closedsOrderIsoSemiprime_apply
    (Z : TopologicalSpace.Closeds (PrimeSpectrum R)) :
    ((OrderDual.ofDual (closedsOrderIsoSemiprime Z)).val : TwoSidedIdeal R) =
      kernel (Z : Set (PrimeSpectrum R)) :=
  by rfl

/-- The underlying closed subset of `closedsOrderIsoSemiprime.symm I` is `hull I`. -/
@[simp, grind =]
theorem coe_closedsOrderIsoSemiprime_symm_apply
    (I : {I : TwoSidedIdeal R // I.IsSemiprime}ᵒᵈ) :
    ((closedsOrderIsoSemiprime.symm I : TopologicalSpace.Closeds (PrimeSpectrum R)) :
      Set (PrimeSpectrum R)) = hull (OrderDual.ofDual I).val :=
  by rfl

end ClosedsOrderIso

/-! ### 3. Functorial bridges, embeddings, and homeomorphisms -/

section PrimitiveBridge

variable {R : Type*} [Ring R]

/-- Canonical inclusion of the primitive spectrum `TauCeti.PrimitiveSpectrum R` into the
two-sided prime spectrum `PrimeSpectrum R`. -/
def ofPrimitiveSpectrum (p : TauCeti.PrimitiveSpectrum R) : PrimeSpectrum R :=
  ⟨p.asTwoSidedIdeal, isPrime_of_isPrimitive p.isPrimitive⟩

/-- Definitional expansion of `TwoSidedIdeal.PrimeSpectrum.ofPrimitiveSpectrum`. -/
theorem ofPrimitiveSpectrum_def (p : TauCeti.PrimitiveSpectrum R) :
    ofPrimitiveSpectrum p = ⟨p.asTwoSidedIdeal, isPrime_of_isPrimitive p.isPrimitive⟩ :=
  by rfl

/-- The underlying two-sided ideal of `ofPrimitiveSpectrum p` is `p.asTwoSidedIdeal`. -/
@[simp, grind =]
theorem ofPrimitiveSpectrum_asTwoSidedIdeal (p : TauCeti.PrimitiveSpectrum R) :
    (ofPrimitiveSpectrum p).asTwoSidedIdeal = p.asTwoSidedIdeal :=
  by rfl

/-- `ofPrimitiveSpectrum` is injective. -/
theorem ofPrimitiveSpectrum_injective :
    Function.Injective (ofPrimitiveSpectrum (R := R)) :=
  fun _ _ h ↦ TauCeti.PrimitiveSpectrum.ext (congrArg asTwoSidedIdeal h)

/-- The preimage of `hull I` along `ofPrimitiveSpectrum` is `TauCeti.PrimitiveSpectrum.hull I`. -/
@[simp]
theorem preimage_ofPrimitiveSpectrum_hull (I : TwoSidedIdeal R) :
    ofPrimitiveSpectrum ⁻¹' hull I = TauCeti.PrimitiveSpectrum.hull I := by
  ext p
  simp only [Set.mem_preimage, mem_hull, ofPrimitiveSpectrum_asTwoSidedIdeal,
    TauCeti.PrimitiveSpectrum.mem_hull]

/-- `ofPrimitiveSpectrum : TauCeti.PrimitiveSpectrum R → PrimeSpectrum R` is continuous. -/
@[fun_prop]
theorem continuous_ofPrimitiveSpectrum :
    Continuous (ofPrimitiveSpectrum (R := R)) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := (isClosed_iff Z).mp hZ
  rw [preimage_ofPrimitiveSpectrum_hull]
  exact TauCeti.PrimitiveSpectrum.isClosed_hull I

/-- Canonical topological embedding `Prim(R) ↪ Spec₂(R)`. -/
theorem isEmbedding_ofPrimitiveSpectrum :
    Topology.IsEmbedding (ofPrimitiveSpectrum (R := R)) := by
  refine ⟨⟨TopologicalSpace.ext_isClosed fun Z ↦ ?_⟩, ofPrimitiveSpectrum_injective⟩
  rw [TauCeti.PrimitiveSpectrum.isClosed_iff, isClosed_induced_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨I, rfl⟩
    exact ⟨hull I, isClosed_hull I, preimage_ofPrimitiveSpectrum_hull I⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨I, rfl⟩ := (isClosed_iff W).mp hW
    exact ⟨I, (preimage_ofPrimitiveSpectrum_hull I).symm⟩

end PrimitiveBridge

section CenterBridge

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k A]

private lemma preimage_comapCenter_zeroLocus_aux (S : Set (Subalgebra.center k A)) :
    (fun P : PrimeSpectrum A ↦
      (⟨P.asTwoSidedIdeal.asIdeal.comap (Subalgebra.center k A).val,
        comap_center_isPrime (k := k) P.asTwoSidedIdeal⟩ :
        _root_.PrimeSpectrum (Subalgebra.center k A))) ⁻¹'
      _root_.PrimeSpectrum.zeroLocus S =
      hull (TwoSidedIdeal.span ((Subalgebra.center k A).val '' S)) := by
  ext P
  simp only [Set.mem_preimage, _root_.PrimeSpectrum.mem_zeroLocus, mem_hull, span_le,
    Set.image_subset_iff]
  rfl

/-- Contraction `P ↦ P ∩ Z(A)` bundled as a continuous map from `PrimeSpectrum A` to the
commutative Zariski prime spectrum `_root_.PrimeSpectrum (Subalgebra.center k A)`. -/
def comapCenter : C(PrimeSpectrum A, _root_.PrimeSpectrum (Subalgebra.center k A)) where
  toFun P := ⟨P.asTwoSidedIdeal.asIdeal.comap (Subalgebra.center k A).val,
    comap_center_isPrime (k := k) P.asTwoSidedIdeal⟩
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨S, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
    rw [preimage_comapCenter_zeroLocus_aux]
    exact isClosed_hull _

/-- Underlying prime ideal of `comapCenter k P`. -/
@[simp, grind =]
theorem comapCenter_apply_asIdeal (P : PrimeSpectrum A) :
    (comapCenter k P).asIdeal = P.asTwoSidedIdeal.asIdeal.comap (Subalgebra.center k A).val :=
  by rfl

/-- The preimage of `_root_.PrimeSpectrum.zeroLocus S` along `comapCenter k` is
`hull (span ((Subalgebra.center k A).val '' S))`. -/
theorem preimage_comapCenter_zeroLocus (S : Set (Subalgebra.center k A)) :
    comapCenter k ⁻¹' _root_.PrimeSpectrum.zeroLocus S =
      hull (TwoSidedIdeal.span ((Subalgebra.center k A).val '' S)) :=
  preimage_comapCenter_zeroLocus_aux k S

/-- Central contraction `comapCenter k` is continuous. -/
@[fun_prop]
theorem continuous_comapCenter : Continuous (comapCenter k (A := A)) :=
  (comapCenter k).continuous

end CenterBridge

section SurjectivePullback

variable {R S F : Type*} [NonUnitalRing R] [NonUnitalRing S]
  [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F)

/-- Pullback of prime two-sided ideals along a surjective non-unital ring homomorphism
`f : R → S`. -/
def comapOfSurjective (hf : Function.Surjective f) (Q : PrimeSpectrum S) : PrimeSpectrum R :=
  ⟨Q.asTwoSidedIdeal.comap f, (comap_isPrime_iff_of_surjective f hf).mpr Q.isPrime⟩

/-- Definitional expansion of `TwoSidedIdeal.PrimeSpectrum.comapOfSurjective`. -/
theorem comapOfSurjective_def (hf : Function.Surjective f) (Q : PrimeSpectrum S) :
    comapOfSurjective f hf Q =
      ⟨Q.asTwoSidedIdeal.comap f, (comap_isPrime_iff_of_surjective f hf).mpr Q.isPrime⟩ :=
  by rfl

/-- The underlying two-sided ideal of `comapOfSurjective f hf Q` is `Q.asTwoSidedIdeal.comap f`. -/
@[simp, grind =]
theorem comapOfSurjective_asTwoSidedIdeal (hf : Function.Surjective f) (Q : PrimeSpectrum S) :
    (comapOfSurjective f hf Q).asTwoSidedIdeal = Q.asTwoSidedIdeal.comap f :=
  by rfl

/-- `comapOfSurjective f hf` is injective for any surjective non-unital ring homomorphism `f`. -/
theorem comapOfSurjective_injective (hf : Function.Surjective f) :
    Function.Injective (comapOfSurjective f hf) := by
  intro Q₁ Q₂ h
  apply PrimeSpectrum.ext
  have h' : Q₁.asTwoSidedIdeal.comap f = Q₂.asTwoSidedIdeal.comap f :=
    congrArg asTwoSidedIdeal h
  rw [← map_comap_of_surjective f hf Q₁.asTwoSidedIdeal,
    ← map_comap_of_surjective f hf Q₂.asTwoSidedIdeal, h']

/-- The preimage of `hull I` along `comapOfSurjective f hf` equals `hull (I.map f)`. -/
@[simp]
theorem preimage_comapOfSurjective_hull (hf : Function.Surjective f) (I : TwoSidedIdeal R) :
    comapOfSurjective f hf ⁻¹' hull I = hull (I.map f) := by
  ext Q
  simp only [Set.mem_preimage, mem_hull, comapOfSurjective_asTwoSidedIdeal]
  rw [map, span_le, Set.image_subset_iff]
  exact ⟨fun h x hx ↦ (mem_comap f).mp (h hx), fun h x hx ↦ (mem_comap f).mpr (h hx)⟩

/-- The image of `hull K` under `comapOfSurjective f hf` equals `hull (K.comap f)`. -/
@[simp]
theorem image_comapOfSurjective_hull (hf : Function.Surjective f) (K : TwoSidedIdeal S) :
    comapOfSurjective f hf '' hull K = hull (K.comap f) := by
  ext P
  simp only [Set.mem_image, mem_hull]
  refine ⟨?_, fun hKP ↦ ?_⟩
  · rintro ⟨Q, hKQ, rfl⟩
    exact comap_le_comap f hKQ
  · have hker : ker f ≤ P.asTwoSidedIdeal := by
      rw [← comap_bot_eq_ker f]
      exact (comap_le_comap f bot_le).trans hKP
    have hPeq : (P.asTwoSidedIdeal.map f).comap f = P.asTwoSidedIdeal :=
      comap_map_eq_self_of_ker_le f hf hker
    have hQprime : (P.asTwoSidedIdeal.map f).IsPrime :=
      (comap_isPrime_iff_of_surjective f hf).mp (hPeq.symm ▸ P.isPrime)
    refine ⟨⟨P.asTwoSidedIdeal.map f, hQprime⟩, ?_, PrimeSpectrum.ext hPeq⟩
    rw [← map_comap_of_surjective f hf K]
    exact map_mono f hKP

/-- The range of `comapOfSurjective f hf` equals `hull (ker f)`. -/
@[simp]
theorem range_comapOfSurjective (hf : Function.Surjective f) :
    Set.range (comapOfSurjective f hf) = hull (ker f) := by
  rw [← Set.image_univ, ← hull_bot, image_comapOfSurjective_hull f hf, comap_bot_eq_ker]

/-- `comapOfSurjective f hf` is continuous. -/
@[fun_prop]
theorem continuous_comapOfSurjective (hf : Function.Surjective f) :
    Continuous (comapOfSurjective f hf) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := (isClosed_iff Z).mp hZ
  rw [preimage_comapOfSurjective_hull]
  exact isClosed_hull _

/-- Pullback along a surjective non-unital ring homomorphism `f : R → S` defines a closed
topological embedding `Spec₂(S) ↪ Spec₂(R)` with range `hull (ker f)`. -/
theorem isClosedEmbedding_comapOfSurjective (hf : Function.Surjective f) :
    Topology.IsClosedEmbedding (comapOfSurjective f hf) := by
  refine .of_continuous_injective_isClosedMap (continuous_comapOfSurjective f hf)
    (comapOfSurjective_injective f hf) fun Z hZ ↦ ?_
  obtain ⟨K, rfl⟩ := (isClosed_iff Z).mp hZ
  rw [image_comapOfSurjective_hull]
  exact isClosed_hull _

end SurjectivePullback

end PrimeSpectrum

section SemiringBridge

variable {R : Type*} [Ring R]

/-- Over any unital ring `R`, a two-sided ideal `P : TwoSidedIdeal R` is prime if and only if its
underlying left ideal `P.asIdeal` is two-sided prime in the sense of
`PaperLib.Algebra.Semiring.TwoSidedPrime`. -/
theorem isPrime_iff_asIdeal_isTwoSidedPrime {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P.asIdeal.IsTwoSidedPrime := by
  rw [isPrime_iff_forall_mul_mul_mem, Ideal.isTwoSidedPrime_iff_forall_mul_mem, ← top_asIdeal,
    asIdeal_injective.ne_iff]
  simp only [mem_asIdeal, true_and, (inferInstance : P.asIdeal.IsTwoSided)]

/-- Over any unital ring `R`, a two-sided left ideal `P : Ideal R` is two-sided prime if and only
if `P.toTwoSided` is prime as a `TwoSidedIdeal R`. -/
theorem _root_.Ideal.isTwoSidedPrime_iff_toTwoSided_isPrime {P : Ideal R} [P.IsTwoSided] :
    P.IsTwoSidedPrime ↔ P.toTwoSided.IsPrime := by
  rw [isPrime_iff_asIdeal_isTwoSidedPrime, Ideal.asIdeal_toTwoSided]

end SemiringBridge

namespace PrimeSpectrum

section Homeomorphisms

/-- Over any unital ring `R`, `P ↦ P.asTwoSidedIdeal.asIdeal` defines a Zariski homeomorphism
between `TwoSidedIdeal.PrimeSpectrum R` and the semiring two-sided prime spectrum
`_root_.TwoSidedPrimeSpectrum R`. -/
def homeomorphTwoSidedPrimeSpectrum (R : Type*) [Ring R] :
    PrimeSpectrum R ≃ₜ _root_.TwoSidedPrimeSpectrum R where
  toFun P := ⟨P.asTwoSidedIdeal.asIdeal, isPrime_iff_asIdeal_isTwoSidedPrime.mp P.isPrime⟩
  invFun P := ⟨P.asIdeal.toTwoSided,
    Ideal.isTwoSidedPrime_iff_toTwoSided_isPrime.mp P.isTwoSidedPrime⟩
  left_inv P := PrimeSpectrum.ext (Ideal.toTwoSided_asIdeal P.asTwoSidedIdeal)
  right_inv P := _root_.TwoSidedPrimeSpectrum.ext (Ideal.asIdeal_toTwoSided P.asIdeal)
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨J, hJ, rfl⟩ := _root_.TwoSidedPrimeSpectrum.isClosed_iff.mp hZ
    have : J.IsTwoSided := hJ
    have hpre : (fun P : PrimeSpectrum R ↦
        (⟨P.asTwoSidedIdeal.asIdeal, isPrime_iff_asIdeal_isTwoSidedPrime.mp P.isPrime⟩ :
          _root_.TwoSidedPrimeSpectrum R)) ⁻¹'
        _root_.TwoSidedPrimeSpectrum.zeroLocus (J : Set R) = hull J.toTwoSided := by
      ext P
      simp only [Set.mem_preimage, _root_.TwoSidedPrimeSpectrum.mem_zeroLocus_iff, mem_hull]
      exact ⟨fun h x hx ↦ mem_asIdeal.mp (h (Ideal.mem_toTwoSided.mp hx)),
        fun h x hx ↦ mem_asIdeal.mpr (h (Ideal.mem_toTwoSided.mpr hx))⟩
    rw [hpre]
    exact isClosed_hull _
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (isClosed_iff Z).mp hZ
    have hpre : (fun P : _root_.TwoSidedPrimeSpectrum R ↦
        (⟨P.asIdeal.toTwoSided,
          Ideal.isTwoSidedPrime_iff_toTwoSided_isPrime.mp P.isTwoSidedPrime⟩ :
          PrimeSpectrum R)) ⁻¹' hull I =
        _root_.TwoSidedPrimeSpectrum.zeroLocus (I.asIdeal : Set R) := by
      ext P
      simp only [Set.mem_preimage, mem_hull, _root_.TwoSidedPrimeSpectrum.mem_zeroLocus_iff]
      exact ⟨fun h x hx ↦ Ideal.mem_toTwoSided.mp (h (mem_asIdeal.mp hx)),
        fun h x hx ↦ Ideal.mem_toTwoSided.mpr (h (mem_asIdeal.mpr hx))⟩
    rw [hpre]
    exact _root_.TwoSidedPrimeSpectrum.isClosed_zeroLocus_of_isTwoSided I.asIdeal

/-- Underlying two-sided prime ideal of `homeomorphTwoSidedPrimeSpectrum R P`. -/
@[simp, grind =]
theorem homeomorphTwoSidedPrimeSpectrum_apply_asIdeal {R : Type*} [Ring R]
    (P : PrimeSpectrum R) :
    (homeomorphTwoSidedPrimeSpectrum R P).asIdeal = P.asTwoSidedIdeal.asIdeal := by
  simp only [homeomorphTwoSidedPrimeSpectrum, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

/-- Underlying two-sided prime ideal of `(homeomorphTwoSidedPrimeSpectrum R).symm P`. -/
@[simp, grind =]
theorem homeomorphTwoSidedPrimeSpectrum_symm_apply_asTwoSidedIdeal {R : Type*} [Ring R]
    (P : _root_.TwoSidedPrimeSpectrum R) :
    ((homeomorphTwoSidedPrimeSpectrum R).symm P).asTwoSidedIdeal = P.asIdeal.toTwoSided := by
  simp only [homeomorphTwoSidedPrimeSpectrum, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.coe_fn_symm_mk]

/-- The preimage of `_root_.TwoSidedPrimeSpectrum.zeroLocus (I.asIdeal : Set R)` along
`homeomorphTwoSidedPrimeSpectrum R` equals `hull I`. -/
theorem homeomorphTwoSidedPrimeSpectrum_preimage_zeroLocus {R : Type*} [Ring R]
    (I : TwoSidedIdeal R) :
    homeomorphTwoSidedPrimeSpectrum R ⁻¹'
      _root_.TwoSidedPrimeSpectrum.zeroLocus (I.asIdeal : Set R) = hull I := by
  ext P
  simp only [Set.mem_preimage, _root_.TwoSidedPrimeSpectrum.mem_zeroLocus_iff,
    homeomorphTwoSidedPrimeSpectrum_apply_asIdeal, mem_hull]
  exact ⟨fun h x hx ↦ mem_asIdeal.mp (h (mem_asIdeal.mpr hx)),
    fun h x hx ↦ mem_asIdeal.mpr (h (mem_asIdeal.mp hx))⟩

/-- The preimage of `hull I` along `(homeomorphTwoSidedPrimeSpectrum R).symm` equals
`_root_.TwoSidedPrimeSpectrum.zeroLocus (I.asIdeal : Set R)`. -/
theorem homeomorphTwoSidedPrimeSpectrum_symm_preimage_hull {R : Type*} [Ring R]
    (I : TwoSidedIdeal R) :
    (homeomorphTwoSidedPrimeSpectrum R).symm ⁻¹' hull I =
      _root_.TwoSidedPrimeSpectrum.zeroLocus (I.asIdeal : Set R) := by
  ext P
  simp only [Set.mem_preimage, mem_hull, homeomorphTwoSidedPrimeSpectrum_symm_apply_asTwoSidedIdeal,
    _root_.TwoSidedPrimeSpectrum.mem_zeroLocus_iff]
  exact ⟨fun h x hx ↦ Ideal.mem_toTwoSided.mp (h (mem_asIdeal.mp hx)),
    fun h x hx ↦ Ideal.mem_toTwoSided.mpr (h (mem_asIdeal.mpr hx))⟩

/-- Over a commutative ring `R`, `P ↦ P.asTwoSidedIdeal.asIdeal` defines a homeomorphism between
`TwoSidedIdeal.PrimeSpectrum R` and Mathlib's Zariski `_root_.PrimeSpectrum R`. -/
def homeomorphPrimeSpectrum (R : Type*) [CommRing R] :
    PrimeSpectrum R ≃ₜ _root_.PrimeSpectrum R where
  toFun P := ⟨P.asTwoSidedIdeal.asIdeal, isPrime_iff_asIdeal_isPrime.mp P.isPrime⟩
  invFun P := ⟨P.asIdeal.toTwoSided,
    isPrime_iff_asIdeal_isPrime.mpr (by simpa using P.isPrime)⟩
  left_inv P := PrimeSpectrum.ext (Ideal.toTwoSided_asIdeal P.asTwoSidedIdeal)
  right_inv P := _root_.PrimeSpectrum.ext (Ideal.asIdeal_toTwoSided P.asIdeal)
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    have hpre : (fun P : PrimeSpectrum R ↦
        (⟨P.asTwoSidedIdeal.asIdeal, isPrime_iff_asIdeal_isPrime.mp P.isPrime⟩ :
          _root_.PrimeSpectrum R)) ⁻¹' _root_.PrimeSpectrum.zeroLocus (I : Set R) =
        hull I.toTwoSided := by
      ext P
      simp only [Set.mem_preimage, _root_.PrimeSpectrum.mem_zeroLocus, mem_hull]
      exact ⟨fun h x hx ↦ mem_asIdeal.mp (h (Ideal.mem_toTwoSided.mp hx)),
        fun h x hx ↦ mem_asIdeal.mpr (h (Ideal.mem_toTwoSided.mpr hx))⟩
    rw [hpre]
    exact isClosed_hull _
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (isClosed_iff Z).mp hZ
    have hpre : (fun P : _root_.PrimeSpectrum R ↦
        (⟨P.asIdeal.toTwoSided, isPrime_iff_asIdeal_isPrime.mpr (by simpa using P.isPrime)⟩ :
          PrimeSpectrum R)) ⁻¹' hull I =
        _root_.PrimeSpectrum.zeroLocus (I.asIdeal : Set R) := by
      ext P
      simp only [Set.mem_preimage, mem_hull, _root_.PrimeSpectrum.mem_zeroLocus]
      exact ⟨fun h x hx ↦ Ideal.mem_toTwoSided.mp (h (mem_asIdeal.mp hx)),
        fun h x hx ↦ Ideal.mem_toTwoSided.mpr (h (mem_asIdeal.mpr hx))⟩
    rw [hpre]
    exact _root_.PrimeSpectrum.isClosed_zeroLocus _

/-- Underlying prime ideal of `homeomorphPrimeSpectrum R P`. -/
@[simp, grind =]
theorem homeomorphPrimeSpectrum_apply_asIdeal {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    (homeomorphPrimeSpectrum R P).asIdeal = P.asTwoSidedIdeal.asIdeal := by
  simp only [homeomorphPrimeSpectrum, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

/-- Underlying two-sided prime ideal of `(homeomorphPrimeSpectrum R).symm P`. -/
@[simp, grind =]
theorem homeomorphPrimeSpectrum_symm_apply_asTwoSidedIdeal {R : Type*} [CommRing R]
    (P : _root_.PrimeSpectrum R) :
    ((homeomorphPrimeSpectrum R).symm P).asTwoSidedIdeal = P.asIdeal.toTwoSided := by
  simp only [homeomorphPrimeSpectrum, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]

/-- Over a commutative ring `R`, the Zariski homeomorphism `homeomorphPrimeSpectrum R` factors
through `homeomorphTwoSidedPrimeSpectrum R` and
`_root_.TwoSidedPrimeSpectrum.homeomorphPrimeSpectrum R`. -/
theorem homeomorphPrimeSpectrum_eq_trans {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    _root_.TwoSidedPrimeSpectrum.homeomorphPrimeSpectrum R (homeomorphTwoSidedPrimeSpectrum R P) =
      homeomorphPrimeSpectrum R P :=
  _root_.PrimeSpectrum.ext <| by
    rw [_root_.TwoSidedPrimeSpectrum.homeomorphPrimeSpectrum_asIdeal,
      homeomorphTwoSidedPrimeSpectrum_apply_asIdeal, homeomorphPrimeSpectrum_apply_asIdeal]

/-- **Morita homeomorphism on prime spectra**: for any unital ring `R` and nonempty finite index
type `n`, `P ↦ P.asTwoSidedIdeal.matrix n` defines a homeomorphism
`PrimeSpectrum R ≃ₜ PrimeSpectrum (Matrix n n R)`. -/
noncomputable def homeomorphMatrix (R : Type*) [Ring R] (n : Type*) [Fintype n] [Nonempty n] :
    PrimeSpectrum R ≃ₜ PrimeSpectrum (Matrix n n R) :=
  let _ : DecidableEq n := Classical.decEq n
  let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := orderIsoMatrix
  { toFun := fun P ↦ ⟨P.asTwoSidedIdeal.matrix n, matrix_isPrime_iff.mpr P.isPrime⟩
    invFun := fun Q ↦ ⟨e.symm Q.asTwoSidedIdeal,
      matrix_isPrime_iff (n := n) |>.mp (by
        change (e (e.symm Q.asTwoSidedIdeal)).IsPrime
        rw [e.apply_symm_apply]
        exact Q.isPrime)⟩
    left_inv := fun P ↦ PrimeSpectrum.ext (e.symm_apply_apply P.asTwoSidedIdeal)
    right_inv := fun Q ↦ PrimeSpectrum.ext (e.apply_symm_apply Q.asTwoSidedIdeal)
    continuous_toFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      obtain ⟨K, rfl⟩ := (isClosed_iff Z).mp hZ
      have hpre : (fun P : PrimeSpectrum R ↦
          (⟨P.asTwoSidedIdeal.matrix n, matrix_isPrime_iff.mpr P.isPrime⟩ :
            PrimeSpectrum (Matrix n n R))) ⁻¹' hull K = hull (e.symm K) := by
        ext P
        simp only [Set.mem_preimage, mem_hull]
        exact e.symm_apply_le.symm
      rw [hpre]
      exact isClosed_hull _
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      obtain ⟨I, rfl⟩ := (isClosed_iff Z).mp hZ
      have hpre : (fun Q : PrimeSpectrum (Matrix n n R) ↦
          (⟨e.symm Q.asTwoSidedIdeal, matrix_isPrime_iff (n := n) |>.mp (by
            change (e (e.symm Q.asTwoSidedIdeal)).IsPrime
            rw [e.apply_symm_apply]
            exact Q.isPrime)⟩ : PrimeSpectrum R)) ⁻¹' hull I = hull (I.matrix n) := by
        ext Q
        simp only [Set.mem_preimage, mem_hull]
        exact e.le_symm_apply
      rw [hpre]
      exact isClosed_hull _ }

/-- Underlying matrix prime ideal of `homeomorphMatrix R n P`. -/
@[simp, grind =]
theorem homeomorphMatrix_apply_asTwoSidedIdeal {R : Type*} [Ring R] (n : Type*) [Fintype n]
    [Nonempty n] (P : PrimeSpectrum R) :
    (homeomorphMatrix R n P).asTwoSidedIdeal = P.asTwoSidedIdeal.matrix n := by
  simp only [homeomorphMatrix, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

/-- Evaluating `(homeomorphMatrix R n).symm` on the matrix prime ideal `P.asTwoSidedIdeal.matrix n`
recovers `P`. -/
@[simp, grind =]
theorem homeomorphMatrix_symm_apply_matrix {R : Type*} [Ring R] (n : Type*) [Fintype n]
    [Nonempty n] (P : PrimeSpectrum R) :
    (homeomorphMatrix R n).symm
        ⟨P.asTwoSidedIdeal.matrix n, matrix_isPrime_iff.mpr P.isPrime⟩ = P := by
  have heq : (⟨P.asTwoSidedIdeal.matrix n, matrix_isPrime_iff.mpr P.isPrime⟩ :
      PrimeSpectrum (Matrix n n R)) = homeomorphMatrix R n P :=
    PrimeSpectrum.ext (homeomorphMatrix_apply_asTwoSidedIdeal n P).symm
  rw [heq, Homeomorph.symm_apply_apply]

end Homeomorphisms

/-! ### 4. Non-vacuity and non-tautology witnesses in `M₂(ℤ)` -/

section Witnesses

private theorem isPrime_matrix_span_two_int :
    ((Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)).IsPrime :=
  isMaximal_matrix_span_two_int.isPrime

private theorem isPrime_matrix_span_three_int :
    ((Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2)).IsPrime := by
  rw [matrix_isPrime_iff, isPrime_iff_asIdeal_isPrime, Ideal.asIdeal_toTwoSided,
    Ideal.span_singleton_prime (by norm_num)]
  exact Int.prime_three

/-- `PrimeSpectrum (Matrix (Fin 2) (Fin 2) ℤ)` is `[Nontrivial]`, witnessed by `M₂(2ℤ)` and
`M₂(3ℤ)`. -/
instance instNontrivialMatrixInt :
    Nontrivial (PrimeSpectrum (Matrix (Fin 2) (Fin 2) ℤ)) := by
  refine ⟨⟨(Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2), isPrime_matrix_span_two_int⟩,
    ⟨(Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2), isPrime_matrix_span_three_int⟩, ?_⟩
  intro hEq
  have hId : (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) =
      (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2) := congrArg asTwoSidedIdeal hEq
  have hmem : Matrix.of (fun _ _ : Fin 2 ↦ (2 : ℤ)) ∈
      (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) := by
    rw [mem_matrix]
    intro _ _
    rw [Matrix.of_apply]
    exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨1, by ring⟩)
  rw [hId, mem_matrix] at hmem
  have h00 := hmem 0 0
  rw [Matrix.of_apply, Ideal.mem_toTwoSided, Ideal.mem_span_singleton] at h00
  obtain ⟨k, hk⟩ := h00
  omega

/-- Positive irreducibility witness in `PrimeSpectrum (Matrix (Fin 2) (Fin 2) ℤ)`:
`hull (M₂(4ℤ))` is irreducible. -/
theorem isIrreducible_hull_matrix_span_four_int :
    IsIrreducible (hull ((Ideal.span {(4 : ℤ)}).toTwoSided.matrix (Fin 2))) := by
  rw [isIrreducible_hull_iff, primeRadical_matrix_span_four_int]
  exact isPrime_matrix_span_two_int

/-- Negative irreducibility witness in `PrimeSpectrum (Matrix (Fin 2) (Fin 2) ℤ)`:
`hull (M₂(6ℤ))` is **not** irreducible because `M₂(6ℤ)` is semiprime (`primeRadical = self`)
and non-prime. -/
theorem not_isIrreducible_hull_matrix_span_six_int :
    ¬ IsIrreducible (hull ((Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2))) := by
  rw [isIrreducible_hull_iff,
    isSemiprime_iff_primeRadical_eq_self.mp isSemiprime_matrix_span_six_int]
  exact not_isPrime_matrix_span_six_int

end Witnesses

end PrimeSpectrum

end TwoSidedIdeal
