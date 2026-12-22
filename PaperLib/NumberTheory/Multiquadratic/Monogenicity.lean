module

public import TauCeti.NumberTheory.Multiquadratic.ResidueDegree
public import TauCeti.NumberTheory.NumberField.Monogenic

import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Multiquadratic.CMField.Basic
import TauCeti.NumberTheory.Multiquadratic.CoprimeSquarefree
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Embedding
import TauCeti.NumberTheory.Multiquadratic.Galois.Exponent
import TauCeti.NumberTheory.Multiquadratic.MultiquadraticSplitting
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# Common Index Divisors and Monogenicity of Multiquadratic Number Fields

Whenever a rational prime $p$ splits completely in a number field $K / \mathbb{Q}$ of degree
$[K : \mathbb{Q}] > p$, all $[K : \mathbb{Q}]$ prime ideals of $\mathcal{O}_K$ above $(p)$ have
residue degree $1$, whereas $\mathbb{F}_p[X]$ contains only $p$ monic linear polynomials. By
Dedekind's index theorem, $p$ divides $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ for every integral
primitive element $\theta \in \mathcal{O}_K$, making $p$ a common index divisor of $K$ and ruling
out monogenicity ($\forall \theta \in \mathcal{O}_K,\, \mathbb{Z}[\theta] \ne \mathcal{O}_K$).

This module establishes isomorphism invariance of `IsCommonIndexDivisor` and `IsMonogenic`, the
general complete-splitting obstruction over arbitrary number fields, odd-prime Legendre-symbol and
dyadic ($d_i \equiv 1 \pmod 8$) splitting criteria for multiquadratic fields, the concrete real
biquadratic non-monogenic witnesses $\mathbb{Q}(\sqrt{7}, \sqrt{13})$ ($p = 3$) and
$\mathbb{Q}(\sqrt{17}, \sqrt{33})$ ($p = 2$), and the cyclotomic biquadratic monogenic witness
$\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$.

## Main declarations

* `TauCeti.NumberField.IntegralPrimitiveElement.mapRingEquiv`,
  `TauCeti.NumberField.isCommonIndexDivisor_congr`,
  `TauCeti.NumberField.isMonogenic_congr`: transport of integral primitive elements, their indices,
  common index divisors, and monogenicity across field ring isomorphisms.
* `TauCeti.NumberField.not_isMonogenic_iff_forall_adjoin_ne_top`,
  `TauCeti.NumberField.primesOverOfInertiaDeg_one_eq_univ_of_ncard_primesOver_eq_finrank`,
  `TauCeti.NumberField.ncard_primesOverOfInertiaDeg_one_eq_finrank`: order-level negation of
  `IsMonogenic` and residue-degree-one prime count under complete splitting.
* `TauCeti.NumberField.isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank`,
  `TauCeti.NumberField.not_isMonogenic_of_lt_finrank_of_ncard_primesOver_eq_finrank`,
  `TauCeti.NumberField.adjoin_ne_top_of_lt_finrank_of_ncard_primesOver_eq_finrank`: general
  splitting obstruction to monogenicity for any number field $K$.
* `TauCeti.Multiquadratic.numberField_adjoin_range_of_sq_int`,
  `TauCeti.Multiquadratic.isCommonIndexDivisor_of_forall_legendreSym_eq_one`,
  `TauCeti.Multiquadratic.not_isMonogenic_of_forall_legendreSym_eq_one`,
  `TauCeti.Multiquadratic.isCommonIndexDivisor_adjoin_range_of_forall_legendreSym_eq_one`,
  `TauCeti.Multiquadratic.not_isMonogenic_adjoin_range_of_forall_legendreSym_eq_one`: odd-prime
  Legendre-symbol common-index-divisor and non-monogenicity theorems for multiquadratic fields.
* `TauCeti.Multiquadratic.isCommonIndexDivisor_two_of_forall_mod_eight_eq_one`,
  `TauCeti.Multiquadratic.not_isMonogenic_of_forall_mod_eight_eq_one`,
  `TauCeti.Multiquadratic.isCommonIndexDivisor_two_adjoin_range_of_forall_mod_eight_eq_one`,
  `TauCeti.Multiquadratic.not_isMonogenic_adjoin_range_of_forall_mod_eight_eq_one`,
  `TauCeti.Multiquadratic.not_isMonogenic_adjoin_range_of_coprime_squarefree_mod_eight_eq_one`:
  dyadic ($p = 2$) common-index-divisor and non-monogenicity theorems for multiquadratic fields
  with $d_i \equiv 1 \pmod 8$.
* `TauCeti.Multiquadratic.isCommonIndexDivisor_three_adjoin_sqrt_seven_thirteen`,
  `TauCeti.Multiquadratic.not_isMonogenic_adjoin_sqrt_seven_thirteen`,
  `TauCeti.Multiquadratic.isCommonIndexDivisor_two_adjoin_sqrt_seventeen_thirtythree`,
  `TauCeti.Multiquadratic.not_isMonogenic_adjoin_sqrt_seventeen_thirtythree`: concrete real
  biquadratic non-monogenicity witnesses $\mathbb{Q}(\sqrt{7}, \sqrt{13})$ and
  $\mathbb{Q}(\sqrt{17}, \sqrt{33})$ (together with model-independent `ℚ⟮r₁, r₂⟯ = ⊤` forms).
* `TauCeti.Multiquadratic.adjoin_I_sqrt_two_eq_adjoin_exp_eight`,
  `TauCeti.Multiquadratic.isCyclotomicExtension_adjoin_I_sqrt_two`,
  `TauCeti.Multiquadratic.isMonogenic_adjoin_I_sqrt_two`,
  `TauCeti.Multiquadratic.exists_biquadratic_isMonogenic`,
  `TauCeti.Multiquadratic.exists_biquadratic_not_isMonogenic`: identification
  $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$, cyclotomic monogenicity, prime-splitting counts
  at $2$ and $3$, and biquadratic monogenicity separation witnesses.
-/

public section

open scoped NumberField Function
open Ideal Module IntermediateField

namespace TauCeti.NumberField

/-! ### Isomorphism invariance and order characterizations -/

section OrderAndTransport

variable {K L : Type*} [Field K] [Field L]

/-- Negating `TauCeti.NumberField.IsMonogenic` expresses that no single algebraic integer generates
$\mathcal{O}_K$ as a $\mathbb{Z}$-algebra: $\forall \theta \in \mathcal{O}_K,\, \mathbb{Z}[\theta]
\ne \mathcal{O}_K$. -/
theorem not_isMonogenic_iff_forall_adjoin_ne_top :
    ¬ IsMonogenic K ↔ ∀ θ : 𝓞 K, Algebra.adjoin ℤ {θ} ≠ ⊤ := by
  rw [isMonogenic_def, not_exists]

/-- Transporting an integral primitive element of $K$ across a ring isomorphism $e : K \simeq+* L$
produces an integral primitive element of $L$. -/
@[expose] def IntegralPrimitiveElement.mapRingEquiv [NumberField K] [NumberField L]
    (e : K ≃+* L) (θ : IntegralPrimitiveElement K) : IntegralPrimitiveElement L :=
  ⟨_root_.NumberField.RingOfIntegers.mapRingEquiv e (θ : 𝓞 K), by
    let φ : K ≃ₐ[ℚ] L := e.toRatAlgEquiv
    have hcoe :
        ((_root_.NumberField.RingOfIntegers.mapRingEquiv e (θ : 𝓞 K) : 𝓞 L) : L) =
          φ ((θ : 𝓞 K) : K) :=
      rfl
    rw [hcoe, eq_top_iff]
    rintro y -
    have hy : φ.symm y ∈ Algebra.adjoin ℚ {((θ : 𝓞 K) : K)} := by
      rw [θ.property]
      exact Algebra.mem_top
    have hmem : φ (φ.symm y) ∈ (Algebra.adjoin ℚ {((θ : 𝓞 K) : K)}).map φ.toAlgHom :=
      ⟨φ.symm y, hy, rfl⟩
    rwa [φ.apply_symm_apply, ← Algebra.adjoin_image, Set.image_singleton] at hmem⟩

/-- Definitional unfolding of `IntegralPrimitiveElement.mapRingEquiv`. -/
@[simp, grind =]
theorem IntegralPrimitiveElement.coe_mapRingEquiv [NumberField K] [NumberField L]
    (e : K ≃+* L) (θ : IntegralPrimitiveElement K) :
    (θ.mapRingEquiv e : 𝓞 L) = _root_.NumberField.RingOfIntegers.mapRingEquiv e (θ : 𝓞 K) :=
  rfl

/-- Transporting an integral primitive element along `RingEquiv.refl K` is the identity. -/
@[simp, grind =]
theorem IntegralPrimitiveElement.mapRingEquiv_refl [NumberField K]
    (θ : IntegralPrimitiveElement K) :
    θ.mapRingEquiv (RingEquiv.refl K) = θ := by
  apply Subtype.ext
  exact _root_.NumberField.RingOfIntegers.mapRingEquiv_refl_apply (θ : 𝓞 K)

/-- Transporting an integral primitive element along composed ring isomorphisms is functorial. -/
@[simp, grind =]
theorem IntegralPrimitiveElement.mapRingEquiv_trans {M : Type*} [Field M]
    [NumberField K] [NumberField L] [NumberField M]
    (e : K ≃+* L) (e' : L ≃+* M) (θ : IntegralPrimitiveElement K) :
    (θ.mapRingEquiv e).mapRingEquiv e' = θ.mapRingEquiv (e.trans e') := by
  apply Subtype.ext
  exact _root_.NumberField.RingOfIntegers.mapRingEquiv_trans_apply e e' (θ : 𝓞 K)

/-- The $\mathbb{Z}$-order generated by `θ.mapRingEquiv e` is the image of `θ.adjoin` under the
induced $\mathbb{Z}$-algebra isomorphism of rings of integers. -/
theorem IntegralPrimitiveElement.adjoin_mapRingEquiv [NumberField K] [NumberField L]
    (e : K ≃+* L) (θ : IntegralPrimitiveElement K) :
    (θ.mapRingEquiv e).adjoin =
      θ.adjoin.map (_root_.NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv.toAlgHom := by
  let ψ : 𝓞 K →ₐ[ℤ] 𝓞 L :=
    (_root_.NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv.toAlgHom
  calc
    (θ.mapRingEquiv e).adjoin = Algebra.adjoin ℤ {(θ.mapRingEquiv e : 𝓞 L)} :=
      (θ.mapRingEquiv e).adjoin_def
    _ = Algebra.adjoin ℤ {ψ (θ : 𝓞 K)} := rfl
    _ = Algebra.adjoin ℤ (ψ '' {(θ : 𝓞 K)}) := by rw [Set.image_singleton]
    _ = (Algebra.adjoin ℤ {(θ : 𝓞 K)}).map ψ := by rw [Algebra.adjoin_image]
    _ = θ.adjoin.map ψ := by rw [← θ.adjoin_def]

/-- Ring isomorphisms of number fields preserve the conductor index $[\mathcal{O}_K :
\mathbb{Z}[\theta]]$. -/
@[simp, grind =]
theorem IntegralPrimitiveElement.index_mapRingEquiv [NumberField K] [NumberField L]
    (e : K ≃+* L) (θ : IntegralPrimitiveElement K) :
    (θ.mapRingEquiv e).index = θ.index := by
  rw [index_def, index_def, adjoin_mapRingEquiv]
  let ψ : 𝓞 K ≃ₗ[ℤ] 𝓞 L :=
    (_root_.NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv.toLinearEquiv
  have hsub :
      (θ.adjoin.map
          (_root_.NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv.toAlgHom).toSubmodule =
        θ.adjoin.toSubmodule.map ψ.toLinearMap :=
    rfl
  rw [hsub]
  exact Nat.card_congr (Submodule.Quotient.equiv θ.adjoin.toSubmodule
    (θ.adjoin.toSubmodule.map ψ.toLinearMap) ψ rfl).symm.toEquiv

/-- Common index divisors are invariant under ring isomorphisms of number fields. -/
theorem isCommonIndexDivisor_congr [NumberField K] [NumberField L] {p : ℕ} (e : K ≃+* L) :
    IsCommonIndexDivisor p K ↔ IsCommonIndexDivisor p L := by
  rw [isCommonIndexDivisor_iff, isCommonIndexDivisor_iff]
  exact ⟨fun h θ => by simpa using h (θ.mapRingEquiv e.symm),
    fun h θ => by simpa using h (θ.mapRingEquiv e)⟩

/-- Common index divisors transfer along $\mathbb{Q}$-algebra isomorphisms of number fields. -/
theorem isCommonIndexDivisor_algEquiv_congr [NumberField K] [NumberField L] {p : ℕ}
    (e : K ≃ₐ[ℚ] L) :
    IsCommonIndexDivisor p K ↔ IsCommonIndexDivisor p L :=
  isCommonIndexDivisor_congr e.toRingEquiv

/-- Monogenicity transfers forward along any ring isomorphism of fields. -/
theorem IsMonogenic.of_ringEquiv (e : K ≃+* L) (h : IsMonogenic K) : IsMonogenic L := by
  rw [isMonogenic_def] at h ⊢
  obtain ⟨θ, hθ⟩ := h
  let ψ : 𝓞 K ≃ₐ[ℤ] 𝓞 L := (_root_.NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv
  refine ⟨ψ θ, eq_top_iff.mpr fun y _ => ?_⟩
  have hy : ψ.symm y ∈ Algebra.adjoin ℤ {θ} := by
    rw [hθ]
    exact Algebra.mem_top
  have hmem : ψ (ψ.symm y) ∈ (Algebra.adjoin ℤ {θ}).map ψ.toAlgHom := ⟨ψ.symm y, hy, rfl⟩
  rwa [ψ.apply_symm_apply, ← Algebra.adjoin_image, Set.image_singleton] at hmem

/-- Monogenicity is invariant under ring isomorphisms of fields. -/
theorem isMonogenic_congr (e : K ≃+* L) : IsMonogenic K ↔ IsMonogenic L :=
  ⟨fun h => h.of_ringEquiv e, fun h => h.of_ringEquiv e.symm⟩

/-- Monogenicity is invariant under $\mathbb{Q}$-algebra isomorphisms of fields. -/
theorem isMonogenic_algEquiv_congr [Algebra ℚ K] [Algebra ℚ L] (e : K ≃ₐ[ℚ] L) :
    IsMonogenic K ↔ IsMonogenic L :=
  isMonogenic_congr e.toRingEquiv

end OrderAndTransport

/-! ### General complete-splitting obstruction to monogenicity -/

section SplittingObstruction

variable {K : Type*} [Field K] [NumberField K]

/-- When an integer $p$ splits into $[K : \mathbb{Q}]$ prime ideals of $\mathcal{O}_K$, every prime
ideal above $(p)$ has residue degree $1$ over $\mathbb{Z}$, so `primesOverOfInertiaDeg K p 1` is
all of `primesOver (span {(p : ℤ)}) (𝓞 K)`. No Galois or primality hypothesis is needed. -/
theorem primesOverOfInertiaDeg_one_eq_univ_of_ncard_primesOver_eq_finrank {p : ℕ}
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    primesOverOfInertiaDeg K p 1 = Set.univ := by
  ext ⟨Q, hQp, hQo⟩
  simp only [mem_primesOverOfInertiaDeg_iff, Set.mem_univ, iff_true]
  exact (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (span {(p : ℤ)}) Q (by rwa [_root_.NumberField.RingOfIntegers.rank])).2

/-- When an integer $p$ splits into $[K : \mathbb{Q}]$ prime ideals of $\mathcal{O}_K$, the number
of prime ideals of $\mathcal{O}_K$ above $(p)$ of residue degree $1$ equals $[K : \mathbb{Q}]$. -/
theorem ncard_primesOverOfInertiaDeg_one_eq_finrank {p : ℕ}
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    (primesOverOfInertiaDeg K p 1).ncard = finrank ℚ K := by
  rw [primesOverOfInertiaDeg_one_eq_univ_of_ncard_primesOver_eq_finrank hsplit,
    Set.ncard_univ, Nat.card_coe_set_eq, hsplit]

/-- **Splitting common-index-divisor theorem.** If a rational prime $p < [K : \mathbb{Q}]$ splits
completely in a number field $K$ (`(primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K`), then
$p$ divides the index $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ of every integral primitive element
$\theta$ of $K$. -/
theorem isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank {p : ℕ}
    (hp : p.Prime) (hlt : p < finrank ℚ K)
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    IsCommonIndexDivisor p K := by
  have : Fact p.Prime := ⟨hp⟩
  refine isCommonIndexDivisor_of_ncard_lt_ncard p (d := 1) ?_
  rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod,
    ncard_primesOverOfInertiaDeg_one_eq_finrank hsplit]
  exact hlt

/-- **Splitting non-monogenicity theorem.** If a rational prime $p < [K : \mathbb{Q}]$ splits
completely in a number field $K$, then $K$ is not monogenic. -/
theorem not_isMonogenic_of_lt_finrank_of_ncard_primesOver_eq_finrank {p : ℕ}
    (hp : p.Prime) (hlt : p < finrank ℚ K)
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    ¬ IsMonogenic K :=
  (isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank hp hlt hsplit).not_isMonogenic
    hp.ne_one

/-- **Order formulation of the splitting obstruction.** If a rational prime $p < [K : \mathbb{Q}]$
splits completely in $K$, then $\mathbb{Z}[\theta] \ne \mathcal{O}_K$ for every algebraic integer
$\theta \in \mathcal{O}_K$. -/
theorem adjoin_ne_top_of_lt_finrank_of_ncard_primesOver_eq_finrank {p : ℕ}
    (hp : p.Prime) (hlt : p < finrank ℚ K)
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) (θ : 𝓞 K) :
    Algebra.adjoin ℤ {θ} ≠ ⊤ :=
  not_isMonogenic_iff_forall_adjoin_ne_top.mp
    (not_isMonogenic_of_lt_finrank_of_ncard_primesOver_eq_finrank hp hlt hsplit) θ

end SplittingObstruction

end TauCeti.NumberField

namespace TauCeti.Multiquadratic

open TauCeti.NumberField

/-! ### Multiquadratic radical splitting criteria for common index divisors -/

section OddPrimeObstruction

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} {d : ι → ℤ} {r : ι → K}

/-- **Odd-prime splitting common-index-divisor criterion for multiquadratic fields.** Let $K$ be a
number field generated over $\mathbb{Q}$ by square roots $r_i$ of integers $d_i$. If $p$ is an odd
prime with $p < [K : \mathbb{Q}]$ dividing none of the $d_i$ such that every $d_i$ is a quadratic
residue modulo $p$ ($\bigl(\frac{d_i}{p}\bigr) = 1$), then $p$ is a common index divisor of $K$. -/
theorem isCommonIndexDivisor_of_forall_legendreSym_eq_one {p : ℕ} [Fact p.Prime]
    (hodd : p ≠ 2) (hlt : p < finrank ℚ K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i)
    (hqr : ∀ i, legendreSym p (d i) = 1) :
    IsCommonIndexDivisor p K :=
  isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank Fact.out hlt
    ((_root_.NumberField.ncard_primesOver_multiquadratic_iff d r hr htop hodd hcop).mpr hqr)

/-- **Odd-prime splitting non-monogenicity criterion for multiquadratic fields.** If $K$ is
generated over $\mathbb{Q}$ by square roots $r_i$ of integers $d_i$, and an odd prime
$p < [K : \mathbb{Q}]$ divides none of the $d_i$ and satisfies $\bigl(\frac{d_i}{p}\bigr) = 1$ for
all $i$, then $\mathcal{O}_K$ is not monogenic. -/
theorem not_isMonogenic_of_forall_legendreSym_eq_one {p : ℕ} [Fact p.Prime]
    (hodd : p ≠ 2) (hlt : p < finrank ℚ K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i)
    (hqr : ∀ i, legendreSym p (d i) = 1) :
    ¬ IsMonogenic K :=
  (isCommonIndexDivisor_of_forall_legendreSym_eq_one hodd hlt hr htop hcop hqr).not_isMonogenic
    (Fact.out : p.Prime).ne_one

/-- **Order formulation of the odd-prime multiquadratic obstruction.** Under the hypotheses of
`not_isMonogenic_of_forall_legendreSym_eq_one`, every $\theta \in \mathcal{O}_K$ satisfies
$\mathbb{Z}[\theta] \ne \mathcal{O}_K$. -/
theorem adjoin_ne_top_of_forall_legendreSym_eq_one {p : ℕ} [Fact p.Prime]
    (hodd : p ≠ 2) (hlt : p < finrank ℚ K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i)
    (hqr : ∀ i, legendreSym p (d i) = 1) (θ : 𝓞 K) :
    Algebra.adjoin ℤ {θ} ≠ ⊤ :=
  not_isMonogenic_iff_forall_adjoin_ne_top.mp
    (not_isMonogenic_of_forall_legendreSym_eq_one hodd hlt hr htop hcop hqr) θ

end OddPrimeObstruction

section OddPrimeAdjoinRange

variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Finite ι]
  {d : ι → ℤ} {root : ι → L}

/-- Every finite multiquadratic subfield `adjoin ℚ (Set.range root)` generated by square roots of
integers inside a characteristic-zero field $L$ is a `NumberField`. -/
theorem numberField_adjoin_range_of_sq_int
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i : ℚ)) :
    NumberField (adjoin ℚ (Set.range root)) := by
  have := finiteDimensional_adjoin_range hroot
  exact NumberField.of_module_finite ℚ _

/-- **Odd-prime common-index-divisor criterion under square-class independence.** For a
multiquadratic field $M = \mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_n}) \subseteq L$ generated by square
roots of square-class independent integers $d_i$, any odd prime $p < 2^{|\iota|}$ dividing none of
the $d_i$ with $\bigl(\frac{d_i}{p}\bigr) = 1$ for all $i$ is a common index divisor of $M$. -/
theorem isCommonIndexDivisor_adjoin_range_of_forall_legendreSym_eq_one
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i : ℚ))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hlt : p < 2 ^ Nat.card ι)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (hqr : ∀ i, legendreSym p (d i) = 1) :
    have : NumberField (adjoin ℚ (Set.range root)) := numberField_adjoin_range_of_sq_int hroot
    IsCommonIndexDivisor p (adjoin ℚ (Set.range root)) := by
  have : NumberField (adjoin ℚ (Set.range root)) := numberField_adjoin_range_of_sq_int hroot
  have hdeg : finrank ℚ (adjoin ℚ (Set.range root)) = 2 ^ Nat.card ι :=
    finrank_adjoin_range hroot hindep
  have hlt' : p < finrank ℚ (adjoin ℚ (Set.range root)) := by omega
  exact isCommonIndexDivisor_of_forall_legendreSym_eq_one hodd hlt'
    (gen_sq_algebraMap_int hroot) adjoin_gen_eq_top hcop hqr

/-- **Odd-prime non-monogenicity criterion under square-class independence.** Under the hypotheses
of `isCommonIndexDivisor_adjoin_range_of_forall_legendreSym_eq_one`, the multiquadratic field
`adjoin ℚ (Set.range root)` is not monogenic. -/
theorem not_isMonogenic_adjoin_range_of_forall_legendreSym_eq_one
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i : ℚ))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hlt : p < 2 ^ Nat.card ι)
    (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (hqr : ∀ i, legendreSym p (d i) = 1) :
    ¬ IsMonogenic (adjoin ℚ (Set.range root)) := by
  have : NumberField (adjoin ℚ (Set.range root)) := numberField_adjoin_range_of_sq_int hroot
  exact (isCommonIndexDivisor_adjoin_range_of_forall_legendreSym_eq_one hroot hindep hodd hlt
    hcop hqr).not_isMonogenic (Fact.out : p.Prime).ne_one

end OddPrimeAdjoinRange

/-! ### Dyadic ($p = 2$) splitting obstruction to monogenicity -/

section DyadicObstruction

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} {d : ι → ℤ} {r : ι → K}

/-- In a number field $K$ generated over $\mathbb{Q}$ by square roots $r_i$ of integers $d_i \equiv
1 \pmod 8$, the prime $2$ splits completely into $[K : \mathbb{Q}]$ prime ideals of $\mathcal{O}_K$.
No squarefreeness hypothesis on the $d_i$ is needed. -/
theorem ncard_primesOver_two_eq_finrank_of_forall_mod_eight_eq_one
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hd8 : ∀ i, d i % 8 = 1) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = finrank ℚ K := by
  have hd4 : ∀ i, d i % 4 = 1 := fun i => by have := hd8 i; omega
  exact (ncard_primesOver_two_eq_finrank_iff hr htop hd4).mpr hd8

/-- **Dyadic common-index-divisor theorem for multiquadratic fields.** If $K$ is generated over
$\mathbb{Q}$ by square roots $r_i$ of integers $d_i \equiv 1 \pmod 8$ and $4 \le [K : \mathbb{Q}]$
(more generally $3 \le [K : \mathbb{Q}]$), then $2$ splits completely in $K$ into $[K : \mathbb{Q}]
> 2$ prime ideals and is therefore a common index divisor of $K$. -/
theorem isCommonIndexDivisor_two_of_forall_mod_eight_eq_one
    (hdeg : 4 ≤ finrank ℚ K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hd8 : ∀ i, d i % 8 = 1) :
    IsCommonIndexDivisor 2 K :=
  isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank Nat.prime_two
    (by omega) (ncard_primesOver_two_eq_finrank_of_forall_mod_eight_eq_one hr htop hd8)

/-- **Dyadic non-monogenicity theorem for multiquadratic fields.** Every multiquadratic number
field $K = \mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_n})$ of degree $[K : \mathbb{Q}] \ge 4$ whose
integer radicands satisfy $d_i \equiv 1 \pmod 8$ is non-monogenic. -/
theorem not_isMonogenic_of_forall_mod_eight_eq_one
    (hdeg : 4 ≤ finrank ℚ K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hd8 : ∀ i, d i % 8 = 1) :
    ¬ IsMonogenic K :=
  (isCommonIndexDivisor_two_of_forall_mod_eight_eq_one hdeg hr htop hd8).not_isMonogenic
    (by norm_num)

/-- **Order formulation of the dyadic multiquadratic obstruction.** When $4 \le [K : \mathbb{Q}]$
and $K$ is generated over $\mathbb{Q}$ by square roots of integers $d_i \equiv 1 \pmod 8$, every
$\theta \in \mathcal{O}_K$ satisfies $\mathbb{Z}[\theta] \ne \mathcal{O}_K$. -/
theorem adjoin_ne_top_of_forall_mod_eight_eq_one
    (hdeg : 4 ≤ finrank ℚ K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤)
    (hd8 : ∀ i, d i % 8 = 1) (θ : 𝓞 K) :
    Algebra.adjoin ℤ {θ} ≠ ⊤ :=
  not_isMonogenic_iff_forall_adjoin_ne_top.mp
    (not_isMonogenic_of_forall_mod_eight_eq_one hdeg hr htop hd8) θ

end DyadicObstruction

section DyadicAdjoinRange

variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Finite ι]
  {d : ι → ℤ} {root : ι → L}

/-- **Dyadic common-index-divisor theorem under square-class independence.** Every multiquadratic
field $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_n}) \subseteq L$ with $2 \le |\iota|$ square-class
independent integer radicands satisfying $d_i \equiv 1 \pmod 8$ has $2$ as a common index
divisor. -/
theorem isCommonIndexDivisor_two_adjoin_range_of_forall_mod_eight_eq_one
    (hcard : 2 ≤ Nat.card ι)
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i : ℚ))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    (hd8 : ∀ i, d i % 8 = 1) :
    have : NumberField (adjoin ℚ (Set.range root)) := numberField_adjoin_range_of_sq_int hroot
    IsCommonIndexDivisor 2 (adjoin ℚ (Set.range root)) := by
  have : NumberField (adjoin ℚ (Set.range root)) := numberField_adjoin_range_of_sq_int hroot
  have hdeg : 4 ≤ finrank ℚ (adjoin ℚ (Set.range root)) := by
    rw [finrank_adjoin_range hroot hindep]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Nat.card ι := Nat.pow_le_pow_right two_pos hcard
  exact isCommonIndexDivisor_two_of_forall_mod_eight_eq_one hdeg
    (gen_sq_algebraMap_int hroot) adjoin_gen_eq_top hd8

/-- **Universal dyadic non-monogenicity of multiquadratic fields with $d_i \equiv 1 \pmod 8$.**
Every multiquadratic field $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_n}) \subseteq L$ generated by at
least two square-class independent integer radicands $d_i \equiv 1 \pmod 8$ is non-monogenic. -/
theorem not_isMonogenic_adjoin_range_of_forall_mod_eight_eq_one
    (hcard : 2 ≤ Nat.card ι)
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i : ℚ))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    (hd8 : ∀ i, d i % 8 = 1) :
    ¬ IsMonogenic (adjoin ℚ (Set.range root)) := by
  have : NumberField (adjoin ℚ (Set.range root)) := numberField_adjoin_range_of_sq_int hroot
  exact (isCommonIndexDivisor_two_adjoin_range_of_forall_mod_eight_eq_one hcard hroot hindep
    hd8).not_isMonogenic (by norm_num)

/-- **Pairwise-coprime squarefree corollary of dyadic non-monogenicity.** If $2 \le |\iota|$ and
$d : \iota \to \mathbb{Z}$ is a family of pairwise coprime squarefree non-unit integers satisfying
$d_i \equiv 1 \pmod 8$, then $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_n}) \subseteq L$ is not
monogenic. -/
theorem not_isMonogenic_adjoin_range_of_coprime_squarefree_mod_eight_eq_one
    (hcard : 2 ≤ Nat.card ι)
    (hroot : ∀ i, root i ^ 2 = algebraMap ℚ L (d i : ℚ))
    (hcop : Pairwise (IsCoprime on d))
    (hsf : ∀ i, Squarefree (d i))
    (hnu : ∀ i, ¬ IsUnit (d i))
    (hd8 : ∀ i, d i % 8 = 1) :
    ¬ IsMonogenic (adjoin ℚ (Set.range root)) :=
  not_isMonogenic_adjoin_range_of_forall_mod_eight_eq_one hcard hroot
    (not_isSquare_prod_of_coprime_squarefree_rat d hcop hsf hnu) hd8

end DyadicAdjoinRange

/-! ### Concrete biquadratic witnesses vs. cyclotomic monogenicity -/

section BiquadraticPlumbing

/-- Packages a biquadratic generating pair `ℚ⟮r₁, r₂⟯ = ⊤` into a `Fin 2`-indexed family. -/
private theorem exists_fin_two_of_adjoin_pair_eq_top {K : Type*} [Field K] [Algebra ℚ K]
    {r₁ r₂ : K} {d₁ d₂ : ℤ}
    (hr₁ : r₁ ^ 2 = algebraMap ℤ K d₁) (hr₂ : r₂ ^ 2 = algebraMap ℤ K d₂)
    (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    ∃ r : Fin 2 → K,
      (∀ i, r i ^ 2 = algebraMap ℤ K ((![d₁, d₂] : Fin 2 → ℤ) i)) ∧
        adjoin ℚ (Set.range r) = ⊤ := by
  refine ⟨![r₁, r₂], fun i => by fin_cases i <;> assumption, ?_⟩
  have hset : Set.range (![r₁, r₂] : Fin 2 → K) = {r₁, r₂} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rwa [hset]

/-- Inside `F := adjoin ℚ ({x, y} : Set ℝ)`, the two canonical generators generate `⊤`. -/
private theorem adjoin_pair_gen_eq_top (x y : ℝ) :
    ℚ⟮(⟨x, mem_adjoin_pair_left ℚ x y⟩ : adjoin ℚ ({x, y} : Set ℝ)),
      (⟨y, mem_adjoin_pair_right ℚ x y⟩ : adjoin ℚ ({x, y} : Set ℝ))⟯ = ⊤ := by
  set F := adjoin ℚ ({x, y} : Set ℝ)
  refine IntermediateField.map_injective F.val ?_
  have hmaptop : (⊤ : IntermediateField ℚ F).map F.val = F := by
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  rw [IntermediateField.adjoin_map, hmaptop]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with rfl | hw
    · exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · rintro hz
    rcases hz with rfl | hz
    · exact ⟨⟨z, mem_adjoin_pair_left ℚ z y⟩, Set.mem_insert _ _, rfl⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨⟨z, mem_adjoin_pair_right ℚ x z⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩

/-- Any subfield `adjoin ℚ ({Real.sqrt a, Real.sqrt b} : Set ℝ)` with `0 ≤ a, 0 ≤ b` is a
`NumberField`. -/
private theorem numberField_adjoin_pair_sqrt {a b : ℕ} :
    NumberField (adjoin ℚ ({Real.sqrt a, Real.sqrt b} : Set ℝ)) := by
  have ha : IsIntegral ℚ (Real.sqrt a) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (a : ℚ),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [Real.sq_sqrt (Nat.cast_nonneg a)]
  have hb : IsIntegral ℚ (Real.sqrt b) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (b : ℚ),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [Real.sq_sqrt (Nat.cast_nonneg b)]
  have := finiteDimensional_adjoin_pair ha hb
  exact NumberField.of_module_finite ℚ _

end BiquadraticPlumbing

/-! #### Witness (i): $\mathbb{Q}(\sqrt{7}, \sqrt{13})$ and the common index divisor $3$ -/

section SqrtSevenThirteen

variable {K : Type*} [Field K] [NumberField K]

/-- Any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 7$ and $r_2^2 = 13$ has degree
$[K : \mathbb{Q}] = 4$. -/
theorem finrank_eq_four_of_sq_seven_thirteen {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 7) (hr₂ : r₂ ^ 2 = 13) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    finrank ℚ K = 4 := by
  obtain ⟨r, hr, hrtop⟩ := exists_fin_two_of_adjoin_pair_eq_top (d₁ := 7) (d₂ := 13)
    (by simpa using hr₁) (by simpa using hr₂) htop
  have hr_rat : ∀ i, r i ^ 2 = algebraMap ℚ K (((![7, 13] : Fin 2 → ℕ) i : ℚ)) := by
    intro i
    fin_cases i
    · simpa using hr 0
    · simpa using hr 1
  have hindep :=
    not_isSquare_prod_primes_of_injective (![7, 13] : Fin 2 → ℕ) (by decide) (by decide)
  have hdeg := finrank_adjoin_range hr_rat hindep
  rw [hrtop, IntermediateField.finrank_top'] at hdeg
  exact hdeg.trans (by simp)

/-- In any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 7$ and $r_2^2 = 13$, the prime
$3$ splits completely into $4$ prime ideals of $\mathcal{O}_K$ (since $7 \equiv 13 \equiv 1
\pmod 3$). -/
theorem ncard_primesOver_three_of_sq_seven_thirteen {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 7) (hr₂ : r₂ ^ 2 = 13) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    (primesOver (span {(3 : ℤ)}) (𝓞 K)).ncard = 4 := by
  obtain ⟨r, hr, hrtop⟩ := exists_fin_two_of_adjoin_pair_eq_top (d₁ := 7) (d₂ := 13)
    (by simpa using hr₁) (by simpa using hr₂) htop
  have hcop : ∀ i : Fin 2, ¬ (3 : ℤ) ∣ (![7, 13] : Fin 2 → ℤ) i := by
    intro i; fin_cases i <;> decide
  have hqr : ∀ i : Fin 2, legendreSym 3 ((![7, 13] : Fin 2 → ℤ) i) = 1 := by
    intro i; fin_cases i <;> decide
  have hsplit := (_root_.NumberField.ncard_primesOver_multiquadratic_iff
    (![7, 13] : Fin 2 → ℤ) r hr hrtop (p := 3) (by decide) hcop).mpr hqr
  exact hsplit.trans (finrank_eq_four_of_sq_seven_thirteen hr₁ hr₂ htop)

/-- In any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 7$ and $r_2^2 = 13$, the prime
$3$ is a common index divisor ($3 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ for every integral
primitive element $\theta$). -/
theorem isCommonIndexDivisor_three_of_sq_seven_thirteen {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 7) (hr₂ : r₂ ^ 2 = 13) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    IsCommonIndexDivisor 3 K := by
  have hdeg := finrank_eq_four_of_sq_seven_thirteen hr₁ hr₂ htop
  exact isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank Nat.prime_three
    (by omega) ((ncard_primesOver_three_of_sq_seven_thirteen hr₁ hr₂ htop).trans hdeg.symm)

/-- Any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 7$ and $r_2^2 = 13$ is not
monogenic. -/
theorem not_isMonogenic_of_sq_seven_thirteen {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 7) (hr₂ : r₂ ^ 2 = 13) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    ¬ IsMonogenic K :=
  (isCommonIndexDivisor_three_of_sq_seven_thirteen hr₁ hr₂ htop).not_isMonogenic (by norm_num)

/-- The concrete real biquadratic field $\mathbb{Q}(\sqrt{7}, \sqrt{13}) \subseteq \mathbb{R}$ is a
number field. -/
noncomputable scoped instance numberField_adjoin_sqrt_seven_thirteen :
    NumberField (adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ)) :=
  numberField_adjoin_pair_sqrt (a := 7) (b := 13)

/-- Concrete degree: $[\mathbb{Q}(\sqrt{7}, \sqrt{13}) : \mathbb{Q}] = 4$. -/
theorem finrank_adjoin_sqrt_seven_thirteen :
    finrank ℚ (adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ)) = 4 := by
  refine finrank_eq_four_of_sq_seven_thirteen
    (r₁ := ⟨Real.sqrt 7, mem_adjoin_pair_left ℚ _ _⟩)
    (r₂ := ⟨Real.sqrt 13, mem_adjoin_pair_right ℚ _ _⟩) ?_ ?_
    (adjoin_pair_gen_eq_top (Real.sqrt 7) (Real.sqrt 13))
  · apply Subtype.ext; change (Real.sqrt 7) ^ 2 = 7; exact Real.sq_sqrt (by norm_num)
  · apply Subtype.ext; change (Real.sqrt 13) ^ 2 = 13; exact Real.sq_sqrt (by norm_num)

/-- Concrete prime count: $3$ splits completely into $4$ prime ideals in
$\mathbb{Q}(\sqrt{7}, \sqrt{13})$. -/
theorem ncard_primesOver_three_adjoin_sqrt_seven_thirteen :
    (primesOver (span {(3 : ℤ)}) (𝓞 (adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ)))).ncard =
      4 := by
  refine ncard_primesOver_three_of_sq_seven_thirteen
    (r₁ := ⟨Real.sqrt 7, mem_adjoin_pair_left ℚ _ _⟩)
    (r₂ := ⟨Real.sqrt 13, mem_adjoin_pair_right ℚ _ _⟩) ?_ ?_
    (adjoin_pair_gen_eq_top (Real.sqrt 7) (Real.sqrt 13))
  · apply Subtype.ext; change (Real.sqrt 7) ^ 2 = 7; exact Real.sq_sqrt (by norm_num)
  · apply Subtype.ext; change (Real.sqrt 13) ^ 2 = 13; exact Real.sq_sqrt (by norm_num)

/-- Concrete common index divisor: $3$ is a common index divisor of
$\mathbb{Q}(\sqrt{7}, \sqrt{13})$. -/
theorem isCommonIndexDivisor_three_adjoin_sqrt_seven_thirteen :
    IsCommonIndexDivisor 3 (adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ)) :=
  isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank Nat.prime_three
    (by rw [finrank_adjoin_sqrt_seven_thirteen]; norm_num)
    (ncard_primesOver_three_adjoin_sqrt_seven_thirteen.trans
      finrank_adjoin_sqrt_seven_thirteen.symm)

/-- Concrete non-monogenicity: $\mathbb{Q}(\sqrt{7}, \sqrt{13})$ is not monogenic. -/
theorem not_isMonogenic_adjoin_sqrt_seven_thirteen :
    ¬ IsMonogenic (adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ)) :=
  isCommonIndexDivisor_three_adjoin_sqrt_seven_thirteen.not_isMonogenic (by norm_num)

/-- Explicit order obstruction on $\mathbb{Q}(\sqrt{7}, \sqrt{13})$: no single algebraic integer
generates its ring of integers over $\mathbb{Z}$. -/
theorem adjoin_ne_top_adjoin_sqrt_seven_thirteen
    (θ : 𝓞 (adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ))) :
    Algebra.adjoin ℤ {θ} ≠ ⊤ :=
  not_isMonogenic_iff_forall_adjoin_ne_top.mp not_isMonogenic_adjoin_sqrt_seven_thirteen θ

end SqrtSevenThirteen

/-! #### Witness (ii): $\mathbb{Q}(\sqrt{17}, \sqrt{33})$ and the dyadic common index divisor $2$ -/

section SqrtSeventeenThirtyThree

variable {K : Type*} [Field K] [NumberField K]

/-- Square-class independence of the composite-inclusive pair $(17, 33)$ over $\mathbb{Q}$. -/
private theorem not_isSquare_prod_seventeen_thirtythree :
    ∀ S : Finset (Fin 2), S.Nonempty →
      ¬ IsSquare (∏ i ∈ S, (((![17, 33] : Fin 2 → ℤ) i : ℤ) : ℚ)) := by
  have hcop : Pairwise (IsCoprime on (![17, 33] : Fin 2 → ℤ)) := by
    have h : IsCoprime (17 : ℤ) 33 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, h.symm]
  have h33 : Squarefree (33 : ℤ) := by
    have : Squarefree ((3 : ℤ) * 11) := squarefree_mul_iff.mpr
      ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime,
        (Int.prime_iff_natAbs_prime.2 (by decide)).squarefree,
        (Int.prime_iff_natAbs_prime.2 (by decide)).squarefree⟩
    simpa using this
  have hsf : ∀ i, Squarefree ((![17, 33] : Fin 2 → ℤ) i) := by
    intro i
    fin_cases i
    · exact (Int.prime_iff_natAbs_prime.2 (by decide)).squarefree
    · exact h33
  have hnu : ∀ i, ¬ IsUnit ((![17, 33] : Fin 2 → ℤ) i) := by
    intro i
    fin_cases i <;> simp [Int.isUnit_iff]
  exact not_isSquare_prod_of_coprime_squarefree_rat ![17, 33] hcop hsf hnu

/-- Any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 17$ and $r_2^2 = 33$ has degree
$[K : \mathbb{Q}] = 4$. -/
theorem finrank_eq_four_of_sq_seventeen_thirtythree {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 17) (hr₂ : r₂ ^ 2 = 33) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    finrank ℚ K = 4 := by
  obtain ⟨r, hr, hrtop⟩ := exists_fin_two_of_adjoin_pair_eq_top (d₁ := 17) (d₂ := 33)
    (by simpa using hr₁) (by simpa using hr₂) htop
  have hr_rat : ∀ i, r i ^ 2 = algebraMap ℚ K (((![17, 33] : Fin 2 → ℤ) i : ℚ)) := by
    intro i
    fin_cases i
    · simpa using hr 0
    · simpa using hr 1
  have hdeg := finrank_adjoin_range hr_rat not_isSquare_prod_seventeen_thirtythree
  rw [hrtop, IntermediateField.finrank_top'] at hdeg
  exact hdeg.trans (by simp)

/-- In any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 17$ and $r_2^2 = 33$, the prime
$2$ splits completely into $4$ prime ideals of $\mathcal{O}_K$ (since $17 \equiv 33 \equiv 1
\pmod 8$). -/
theorem ncard_primesOver_two_of_sq_seventeen_thirtythree {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 17) (hr₂ : r₂ ^ 2 = 33) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    (primesOver (span {(2 : ℤ)}) (𝓞 K)).ncard = 4 := by
  obtain ⟨r, hr, hrtop⟩ := exists_fin_two_of_adjoin_pair_eq_top (d₁ := 17) (d₂ := 33)
    (by simpa using hr₁) (by simpa using hr₂) htop
  have hd8 : ∀ i : Fin 2, (![17, 33] : Fin 2 → ℤ) i % 8 = 1 := by
    intro i; fin_cases i <;> decide
  exact (ncard_primesOver_two_eq_finrank_of_forall_mod_eight_eq_one hr hrtop hd8).trans
    (finrank_eq_four_of_sq_seventeen_thirtythree hr₁ hr₂ htop)

/-- In any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 17$ and $r_2^2 = 33$, the prime
$2$ is a common index divisor ($2 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ for every integral
primitive element $\theta$). -/
theorem isCommonIndexDivisor_two_of_sq_seventeen_thirtythree {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 17) (hr₂ : r₂ ^ 2 = 33) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    IsCommonIndexDivisor 2 K := by
  have hdeg := finrank_eq_four_of_sq_seventeen_thirtythree hr₁ hr₂ htop
  exact isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank Nat.prime_two
    (by omega) ((ncard_primesOver_two_of_sq_seventeen_thirtythree hr₁ hr₂ htop).trans hdeg.symm)

/-- Any number field $K = \mathbb{Q}(r_1, r_2)$ with $r_1^2 = 17$ and $r_2^2 = 33$ is not
monogenic. -/
theorem not_isMonogenic_of_sq_seventeen_thirtythree {r₁ r₂ : K}
    (hr₁ : r₁ ^ 2 = 17) (hr₂ : r₂ ^ 2 = 33) (htop : ℚ⟮r₁, r₂⟯ = ⊤) :
    ¬ IsMonogenic K :=
  (isCommonIndexDivisor_two_of_sq_seventeen_thirtythree hr₁ hr₂ htop).not_isMonogenic (by norm_num)

/-- The concrete real biquadratic field $\mathbb{Q}(\sqrt{17}, \sqrt{33}) \subseteq \mathbb{R}$ is
a number field. -/
noncomputable scoped instance numberField_adjoin_sqrt_seventeen_thirtythree :
    NumberField (adjoin ℚ ({Real.sqrt 17, Real.sqrt 33} : Set ℝ)) :=
  numberField_adjoin_pair_sqrt (a := 17) (b := 33)

/-- Concrete degree: $[\mathbb{Q}(\sqrt{17}, \sqrt{33}) : \mathbb{Q}] = 4$. -/
theorem finrank_adjoin_sqrt_seventeen_thirtythree :
    finrank ℚ (adjoin ℚ ({Real.sqrt 17, Real.sqrt 33} : Set ℝ)) = 4 := by
  refine finrank_eq_four_of_sq_seventeen_thirtythree
    (r₁ := ⟨Real.sqrt 17, mem_adjoin_pair_left ℚ _ _⟩)
    (r₂ := ⟨Real.sqrt 33, mem_adjoin_pair_right ℚ _ _⟩) ?_ ?_
    (adjoin_pair_gen_eq_top (Real.sqrt 17) (Real.sqrt 33))
  · apply Subtype.ext; change (Real.sqrt 17) ^ 2 = 17; exact Real.sq_sqrt (by norm_num)
  · apply Subtype.ext; change (Real.sqrt 33) ^ 2 = 33; exact Real.sq_sqrt (by norm_num)

/-- Concrete prime count: $2$ splits completely into $4$ prime ideals in
$\mathbb{Q}(\sqrt{17}, \sqrt{33})$. -/
theorem ncard_primesOver_two_adjoin_sqrt_seventeen_thirtythree :
    (primesOver (span {(2 : ℤ)}) (𝓞 (adjoin ℚ ({Real.sqrt 17, Real.sqrt 33} : Set ℝ)))).ncard =
      4 := by
  refine ncard_primesOver_two_of_sq_seventeen_thirtythree
    (r₁ := ⟨Real.sqrt 17, mem_adjoin_pair_left ℚ _ _⟩)
    (r₂ := ⟨Real.sqrt 33, mem_adjoin_pair_right ℚ _ _⟩) ?_ ?_
    (adjoin_pair_gen_eq_top (Real.sqrt 17) (Real.sqrt 33))
  · apply Subtype.ext; change (Real.sqrt 17) ^ 2 = 17; exact Real.sq_sqrt (by norm_num)
  · apply Subtype.ext; change (Real.sqrt 33) ^ 2 = 33; exact Real.sq_sqrt (by norm_num)

/-- Concrete common index divisor: $2$ is a common index divisor of
$\mathbb{Q}(\sqrt{17}, \sqrt{33})$. -/
theorem isCommonIndexDivisor_two_adjoin_sqrt_seventeen_thirtythree :
    IsCommonIndexDivisor 2 (adjoin ℚ ({Real.sqrt 17, Real.sqrt 33} : Set ℝ)) :=
  isCommonIndexDivisor_of_lt_finrank_of_ncard_primesOver_eq_finrank Nat.prime_two
    (by rw [finrank_adjoin_sqrt_seventeen_thirtythree]; norm_num)
    (ncard_primesOver_two_adjoin_sqrt_seventeen_thirtythree.trans
      finrank_adjoin_sqrt_seventeen_thirtythree.symm)

/-- Concrete non-monogenicity: $\mathbb{Q}(\sqrt{17}, \sqrt{33})$ is not monogenic. -/
theorem not_isMonogenic_adjoin_sqrt_seventeen_thirtythree :
    ¬ IsMonogenic (adjoin ℚ ({Real.sqrt 17, Real.sqrt 33} : Set ℝ)) :=
  isCommonIndexDivisor_two_adjoin_sqrt_seventeen_thirtythree.not_isMonogenic (by norm_num)

/-- Explicit order obstruction on $\mathbb{Q}(\sqrt{17}, \sqrt{33})$: no single algebraic integer
generates its ring of integers over $\mathbb{Z}$. -/
theorem adjoin_ne_top_adjoin_sqrt_seventeen_thirtythree
    (θ : 𝓞 (adjoin ℚ ({Real.sqrt 17, Real.sqrt 33} : Set ℝ))) :
    Algebra.adjoin ℤ {θ} ≠ ⊤ :=
  not_isMonogenic_iff_forall_adjoin_ne_top.mp
    not_isMonogenic_adjoin_sqrt_seventeen_thirtythree θ

end SqrtSeventeenThirtyThree

/-! #### Witness (iii): $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$ and monogenicity -/

section CyclotomicEightBiquadratic

/-- **Identification $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$ inside $\mathbb{C}$.** The
biquadratic CM field generated over $\mathbb{Q}$ by $i$ and $\sqrt{2}$ coincides with the eighth
cyclotomic field generated by $\zeta_8 = e^{2\pi i / 8}$. -/
theorem adjoin_I_sqrt_two_eq_adjoin_exp_eight :
    adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ) =
      adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 8)} := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
  have hζ : IsPrimitiveRoot ζ 8 := by
    simpa using Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have : IsCyclotomicExtension {8} ℚ (adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ (adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {8} ℚ (adjoin ℚ {ζ})
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact mem_of_sq_eq_intCast (m := -1) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) (by simp [Complex.I_sq])
    · refine mem_of_sq_eq_intCast (m := 2) (by norm_num) hζ
        (mem_adjoin_simple_self ℚ ζ) (by norm_num) ?_
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  · rw [finrank_adjoin_I_sqrt_two, hζ.finrank_adjoin_eq_totient]
    decide

/-- The biquadratic CM field $\mathbb{Q}(i, \sqrt{2})$ is an `IsCyclotomicExtension {8}` of
$\mathbb{Q}$. -/
noncomputable scoped instance isCyclotomicExtension_adjoin_I_sqrt_two :
    IsCyclotomicExtension {8} ℚ (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 := by
    simpa using Complex.isPrimitiveRoot_exp 8 (by norm_num)
  rw [adjoin_I_sqrt_two_eq_adjoin_exp_eight]
  exact hζ.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- The biquadratic CM field $\mathbb{Q}(i, \sqrt{2})$ is a `NumberField`. -/
noncomputable scoped instance numberField_adjoin_I_sqrt_two :
    NumberField (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) :=
  IsCyclotomicExtension.numberField {8} ℚ _

/-- The biquadratic CM field $\mathbb{Q}(i, \sqrt{2})$ is Galois over $\mathbb{Q}$. -/
scoped instance isGalois_adjoin_I_sqrt_two :
    IsGalois ℚ (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) :=
  IsCyclotomicExtension.isGalois {8} ℚ _

/-- **Monogenicity of $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$.** In contrast to
$\mathbb{Q}(\sqrt{7}, \sqrt{13})$ and $\mathbb{Q}(\sqrt{17}, \sqrt{33})$, the biquadratic field
$\mathbb{Q}(i, \sqrt{2})$ has a monogenic ring of integers $\mathcal{O}_K = \mathbb{Z}[\zeta_8]$. -/
theorem isMonogenic_adjoin_I_sqrt_two :
    IsMonogenic (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)) :=
  isMonogenic_of_isCyclotomicExtension 8

/-- In $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$, the prime $2$ is totally ramified with
ramification index $e_2 = \varphi(8) = 4$. -/
theorem ramificationIdxIn_two_adjoin_I_sqrt_two :
    (span {(2 : ℤ)}).ramificationIdxIn
      (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))) = 4 := by
  have h := TauCeti.NumberField.ramificationIdxIn_eq_totient
    (K := adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))
    (n := 8) (p := 2) (k := 3) (m := 1) (by norm_num) (by norm_num)
  exact h.trans (by decide)

/-- In $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$, there is a unique prime ideal above $2$
($g_2 = 1 < 4$, so $2$ does not split completely). -/
theorem ncard_primesOver_two_adjoin_I_sqrt_two :
    (primesOver (span {(2 : ℤ)})
      (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)))).ncard = 1 := by
  have h := TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul
    (K := adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))
    (n := 8) (p := 2) (k := 3) (m := 1) (by norm_num) (by norm_num)
  have hord : orderOf ((2 : ℕ) : ZMod 1) = 1 := by
    rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, orderOf_one]
  rw [hord, mul_one, Nat.totient_one] at h
  exact h

/-- In $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$, the prime $3$ has residue degree $f_3 = 2$.
-/
theorem inertiaDegIn_three_adjoin_I_sqrt_two :
    (span {(3 : ℤ)}).inertiaDegIn
      (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))) = 2 := by
  have h := TauCeti.NumberField.inertiaDegIn_eq_orderOf
    (K := adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))
    (n := 8) (p := 3) (k := 0) (m := 8) (by norm_num) (by norm_num)
  have hord : orderOf ((3 : ℕ) : ZMod 8) = 2 := orderOf_eq_prime (by decide) (by decide)
  exact h.trans hord

/-- In $\mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$, there are exactly $2$ prime ideals above $3$
($g_3 = 2 < 4$, so $3$ does not split completely either). -/
theorem ncard_primesOver_three_adjoin_I_sqrt_two :
    (primesOver (span {(3 : ℤ)})
      (𝓞 (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)))).ncard = 2 := by
  have h := TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient
    (K := adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ))
    (m := 8) 3 (by decide)
  have hord : orderOf ((3 : ℕ) : ZMod 8) = 2 := orderOf_eq_prime (by decide) (by decide)
  have htot : Nat.totient 8 = 4 := by decide
  rw [hord, htot] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) h

/-- The Galois group $\mathrm{Gal}(\mathbb{Q}(i, \sqrt{2}) / \mathbb{Q})$ has exponent $2$. -/
theorem aut_exponent_eq_two_adjoin_I_sqrt_two :
    Monoid.exponent
      ((adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ) : IntermediateField ℚ ℂ) ≃ₐ[ℚ]
        (adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ) : IntermediateField ℚ ℂ)) =
      2 := by
  have h := aut_exponent_eq_two (K := ℚ) (L := ℂ) (d := cmRadicand (fun _ : Unit => 2))
    (root := cmRoot (fun _ : Unit => 2)) (cmRoot_sq _)
    (not_isSquare_prod_cmRadicand _ (fun _ => Nat.prime_two) (fun _ _ _ => Subsingleton.elim _ _))
  rw [range_cmRoot, Set.range_const] at h
  exact h

/-- Positive `[Nontrivial]` separation witness: there exists a biquadratic number field (Galois of
degree $4$ over $\mathbb{Q}$ with Galois group of exponent dividing $2$) that is monogenic. -/
theorem exists_biquadratic_isMonogenic :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : IsGalois ℚ K),
      finrank ℚ K = 4 ∧ Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧ IsMonogenic K :=
  ⟨adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ), inferInstance, inferInstance,
    finrank_adjoin_I_sqrt_two, aut_exponent_eq_two_adjoin_I_sqrt_two ▸ dvd_rfl,
    isMonogenic_adjoin_I_sqrt_two⟩

/-- Negative `[Nontrivial]` separation witness: there exists a biquadratic number field (Galois of
degree $4$ over $\mathbb{Q}$ with Galois group of exponent dividing $2$) that is **not** monogenic.
-/
theorem exists_biquadratic_not_isMonogenic :
    ∃ (K : IntermediateField ℚ ℝ) (_ : NumberField K) (_ : IsGalois ℚ K),
      finrank ℚ K = 4 ∧ Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 ∧ ¬ IsMonogenic K := by
  let K : IntermediateField ℚ ℝ := adjoin ℚ ({Real.sqrt 7, Real.sqrt 13} : Set ℝ)
  let root : Fin 2 → ℝ := fun i => Real.sqrt ((![7, 13] : Fin 2 → ℕ) i)
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ ℝ (((![7, 13] : Fin 2 → ℕ) i : ℚ)) :=
    fun i => sq_sqrt_natCast _
  have hset : Set.range root = {Real.sqrt 7, Real.sqrt 13} := by
    ext x
    simp [root, Fin.exists_fin_two, eq_comm]
  have hK : adjoin ℚ (Set.range root) = K := congrArg (adjoin ℚ) hset
  have hgal : IsGalois ℚ K := hK ▸ isGalois hroot
  have hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := hK ▸ aut_exponent_dvd_two hroot
  exact ⟨K, inferInstance, hgal, finrank_adjoin_sqrt_seven_thirteen, hexp,
    not_isMonogenic_adjoin_sqrt_seven_thirteen⟩

end CyclotomicEightBiquadratic

end TauCeti.Multiquadratic
