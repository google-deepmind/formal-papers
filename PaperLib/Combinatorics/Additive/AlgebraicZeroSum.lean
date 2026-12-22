module

public import PaperLib.GroupTheory.FiniteAbelian.Olson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

import PaperLib.Algebra.MonoidAlgebra.SplitAbelian
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Algebraic Zero-Sum-Free Sequences and the Algebraic Zero-Sum Constant

Develops the algebraic zero-sum-free property `AddCommMonoid.IsAlgZeroSumFree` (and its
multiplicative counterpart `CommMonoid.IsAlgOneProdFree`), the extended and finite algebraic
zero-sum constants `AddCommGroup.enatAlgZeroSumConst` and `AddCommGroup.algZeroSumConst` (with
`CommGroup` counterparts), the universal Davenport lower bound, the greedy splitting-field
character-sieve upper bound and cyclic equality, the van Emde Boas--Kruyswijk logarithmic upper
bound on Davenport's constant, Olson's prime-power characteristic-$p$ group-algebra formula, and
concrete separating witnesses over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{C}$.

## Main declarations

* `AddCommMonoid.IsAlgZeroSumFree`, `AddCommMonoid.isAlgZeroSumFree_iff_sub_single`,
  `AddEquiv.isAlgZeroSumFree_comp_iff`, `CommMonoid.IsAlgOneProdFree`,
  `MulEquiv.isAlgOneProdFree_comp_iff`: algebraic zero-sum-free and one-product-free sequences.
* `AddCommGroup.enatAlgZeroSumConst`, `AddCommGroup.algZeroSumConst`,
  `CommGroup.enatAlgZeroSumConst`, `CommGroup.algZeroSumConst`: extended (`ℕ∞`) and finite (`ℕ`)
  algebraic zero-sum constants and their equivalence and monotonicity APIs.
* `AddCommMonoid.IsZeroSumFree.isAlgZeroSumFree`,
  `AddCommGroup.davenportConstant_le_enatAlgZeroSumConst_add_one`,
  `AddCommGroup.davenportConstant_le_algZeroSumConst_add_one`: universal Davenport lower bound.
* `HasEnoughRootsOfUnity.natCard_pow_eq_one_iff`,
  `AddCommGroup.enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity`,
  `AddCommGroup.algZeroSumConst_le_exp_sub_one_add_mul_log`,
  `IsAddCyclic.algZeroSumConst_eq_card_sub_one`,
  `AddCommGroup.davenportConstant_le_exp_add_mul_log`: splitting-field bound, cyclic equality, and
  van Emde Boas--Kruyswijk logarithmic bound.
* `IsAddPGroup.enatAlgZeroSumConst_lt_top_of_charP`,
  `IsAddPGroup.algZeroSumConst_eq_invariantFactorDavenportBound_sub_one`,
  `IsAddPGroup.enatAlgZeroSumConst_zmod_lt_top`,
  `IsAddPGroup.algZeroSumConst_zmod_eq_invariantFactorDavenportBound_sub_one`: prime-power
  characteristic-$p$ evaluation.
* `AddCommGroup.enatAlgZeroSumConst_zmod_three_zmod_two_eq_top`,
  `AddCommGroup.algZeroSumConst_zmod_four_complex`: separating witnesses.

## References

* Guoqing Wang, *Semigroup rings and algebraically independent sequences with respect to
  idempotents in commutative semigroups*, arXiv:2509.18724 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### 1. Algebraically zero-sum-free and one-product-free finite sequences -/

namespace AddCommMonoid

/-- A finite sequence $g : \mathrm{Fin}\,n \to G$ in an additive commutative monoid $G$ is
*algebraically zero-sum-free* over a commutative ring $R$ if for every choice of nonzero elements
$a_0, \dots, a_{n-1} \in R \setminus \{0\}$,
$\prod_{i=0}^{n-1} (X^{g_i} - a_i X^0) \neq 0$ in $R[G]$. -/
def IsAlgZeroSumFree (R : Type*) [CommRing R] {G : Type*} [AddCommMonoid G] {n : ℕ}
    (g : Fin n → G) : Prop :=
  ∀ a : Fin n → {r : R // r ≠ 0},
    (∏ i : Fin n, (AddMonoidAlgebra.single (g i) (1 : R) -
      AddMonoidAlgebra.single (0 : G) (a i).val)) ≠ 0

section Basic

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- Definitional equality for `AddCommMonoid.IsAlgZeroSumFree`. -/
theorem isAlgZeroSumFree_def (R : Type*) [CommRing R] {n : ℕ} (g : Fin n → G) :
    IsAlgZeroSumFree R g =
      ∀ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (AddMonoidAlgebra.single (g i) (1 : R) -
          AddMonoidAlgebra.single (0 : G) (a i).val)) ≠ 0 := by rfl

/-- Equivalence characterization of `AddCommMonoid.IsAlgZeroSumFree`. -/
@[grind =]
theorem isAlgZeroSumFree_iff {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → G} :
    IsAlgZeroSumFree R g ↔
      ∀ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (AddMonoidAlgebra.single (g i) (1 : R) -
          AddMonoidAlgebra.single (0 : G) (a i).val)) ≠ 0 := Iff.rfl

/-- Reversed-factor characterization: $\prod_i (a_i X^0 - X^{g_i}) \neq 0$ for all $a_i \neq 0$. -/
theorem isAlgZeroSumFree_iff_sub_single {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → G} :
    IsAlgZeroSumFree R g ↔
      ∀ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (AddMonoidAlgebra.single (0 : G) (a i).val -
          AddMonoidAlgebra.single (g i) (1 : R))) ≠ 0 := by
  refine forall_congr' fun a ↦ ?_
  have hneg : ∀ i : Fin n,
      AddMonoidAlgebra.single (0 : G) (a i).val - AddMonoidAlgebra.single (g i) (1 : R) =
        (-1 : AddMonoidAlgebra R G) *
          (AddMonoidAlgebra.single (g i) (1 : R) - AddMonoidAlgebra.single (0 : G) (a i).val) :=
    fun i ↦ by ring
  simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinv : (-1 : AddMonoidAlgebra R G) ^ n * (-1 : AddMonoidAlgebra R G) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  refine not_congr ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have hm := congrArg ((-1 : AddMonoidAlgebra R G) ^ n * ·) h
  rwa [← mul_assoc, hinv, one_mul, mul_zero] at hm

/-- A sequence fails to be algebraically zero-sum-free iff some nonzero tuple yields product `0`. -/
theorem not_isAlgZeroSumFree_iff {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → G} :
    ¬ IsAlgZeroSumFree R g ↔
      ∃ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (AddMonoidAlgebra.single (g i) (1 : R) -
          AddMonoidAlgebra.single (0 : G) (a i).val)) = 0 := by
  simp only [isAlgZeroSumFree_iff]; push Not; rfl

/-- Over a nontrivial commutative ring $R$, the empty sequence is algebraically zero-sum-free. -/
@[simp]
theorem isAlgZeroSumFree_zero (R : Type*) [CommRing R] [Nontrivial R] (g : Fin 0 → G) :
    IsAlgZeroSumFree R g := fun _ h ↦ by
  rw [Finset.univ_eq_empty, Finset.prod_empty] at h
  have h1 : (1 : R) = 0 := by
    simpa [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] using
      congrArg (fun x : AddMonoidAlgebra R G ↦ x.coeff (0 : G)) h
  exact one_ne_zero h1

/-- Over a nontrivial commutative ring $R$, `Fin 1 → G` is algebraically zero-sum-free iff
`g 0 ≠ 0`. -/
@[simp]
theorem isAlgZeroSumFree_one_iff {R : Type*} [CommRing R] [Nontrivial R] {g : Fin 1 → G} :
    IsAlgZeroSumFree R g ↔ g 0 ≠ 0 := by
  classical
  refine ⟨fun hg h0 ↦ hg (fun _ ↦ ⟨1, one_ne_zero⟩) (by simp [h0]), fun hg a hprod ↦ ?_⟩
  rw [Fin.prod_univ_one] at hprod
  have hcoeff := congrArg (fun x : AddMonoidAlgebra R G ↦ x.coeff (g 0)) hprod
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_zero, zero_apply, sub_apply] at hcoeff
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg, sub_zero] at hcoeff
  exact one_ne_zero hcoeff

private lemma comp_injective_of_pos {R : Type*} [CommRing R] {m n : ℕ} (hm : 0 < m)
    {g : Fin n → G} (hg : IsAlgZeroSumFree R g) {f : Fin m → Fin n}
    (hf : Function.Injective f) : IsAlgZeroSumFree R (g ∘ f) := by
  classical
  intro a hprod
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (a ⟨0, hm⟩).property (Subsingleton.elim _ 0)
  let a' : Fin n → {r : R // r ≠ 0} := fun i ↦
    if h : ∃ j : Fin m, f j = i then a h.choose else ⟨1, one_ne_zero⟩
  have ha' : ∀ j : Fin m, (a' (f j)).val = (a j).val := fun j ↦ by
    dsimp only [a']; split_ifs with h
    · exact congrArg (fun j' ↦ (a j').val) (hf h.choose_spec)
    · exact absurd ⟨j, rfl⟩ h
  apply hg a'
  let s : Finset (Fin n) := Finset.univ.image f
  have hmul := Finset.prod_sdiff (s₁ := s) (s₂ := Finset.univ) (Finset.subset_univ s)
    (f := fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) -
      AddMonoidAlgebra.single (0 : G) (a' i).val)
  have hs : (∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : R) -
      AddMonoidAlgebra.single (0 : G) (a' i).val)) = 0 := by
    rw [Finset.prod_image (fun j₁ _ j₂ _ h ↦ hf h)]
    convert hprod using 2 with j; simp [ha' j]
  rw [← hmul, hs, mul_zero]

/-- Precomposing an algebraically zero-sum-free sequence with an injective map preserves it. -/
theorem IsAlgZeroSumFree.comp_injective {R : Type*} [CommRing R] [Nontrivial R] {m n : ℕ}
    {g : Fin n → G} (hg : IsAlgZeroSumFree R g) {f : Fin m → Fin n}
    (hf : Function.Injective f) : IsAlgZeroSumFree R (g ∘ f) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact isAlgZeroSumFree_zero R _
  · exact comp_injective_of_pos hm hg hf

/-- Every term of an algebraically zero-sum-free sequence over a nontrivial ring is nonzero. -/
theorem IsAlgZeroSumFree.ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {g : Fin n → G} (hg : IsAlgZeroSumFree R g) (i : Fin n) : g i ≠ 0 :=
  isAlgZeroSumFree_one_iff.mp
    (hg.comp_injective (f := fun _ : Fin 1 ↦ i) fun x y _ ↦ Subsingleton.elim x y)

/-- Pulling back algebraic zero-sum-freeness along an additive monoid homomorphism. -/
theorem IsAlgZeroSumFree.of_map {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → G} (φ : G →+ H)
    (h : IsAlgZeroSumFree R (φ ∘ g)) : IsAlgZeroSumFree R g := fun a hprod ↦ h a <| by
  have hmap := congrArg (AddMonoidAlgebra.mapDomainRingHom R φ) hprod
  simpa only [map_prod, map_sub, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, map_zero, Function.comp_apply] using hmap

/-- Pushing forward an algebraically zero-sum-free sequence along an injective homomorphism. -/
theorem IsAlgZeroSumFree.map_of_injective {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → G}
    (hg : IsAlgZeroSumFree R g) (φ : G →+ H) (hφ : Function.Injective φ) :
    IsAlgZeroSumFree R (φ ∘ g) := fun a hprod ↦ hg a <| by
  apply AddMonoidAlgebra.mapDomain_injective (R := R) hφ
  rw [AddMonoidAlgebra.mapDomain_zero]
  change AddMonoidAlgebra.mapDomainRingHom R φ _ = 0
  simpa only [map_prod, map_sub, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, map_zero, Function.comp_apply] using hprod

end Basic

end AddCommMonoid

namespace AddEquiv

/-- An additive equivalence preserves algebraic zero-sum-freeness under postcomposition. -/
@[simp]
theorem isAlgZeroSumFree_comp_iff {R G H : Type*} [CommRing R] [AddCommMonoid G]
    [AddCommMonoid H] (e : G ≃+ H) {n : ℕ} {g : Fin n → G} :
    AddCommMonoid.IsAlgZeroSumFree R (e ∘ g) ↔ AddCommMonoid.IsAlgZeroSumFree R g :=
  ⟨fun h ↦ h.of_map e.toAddMonoidHom, fun h ↦ h.map_of_injective e.toAddMonoidHom e.injective⟩

end AddEquiv

namespace CommMonoid

/-- A finite sequence $g : \mathrm{Fin}\,n \to M$ in a commutative monoid $M$ is
*algebraically one-product-free* over a commutative ring $R$ if for every choice of nonzero
elements $a_0, \dots, a_{n-1} \in R \setminus \{0\}$,
$\prod_{i=0}^{n-1} (X^{g_i} - a_i X^1) \neq 0$ in $R[M]$. -/
def IsAlgOneProdFree (R : Type*) [CommRing R] {M : Type*} [CommMonoid M] {n : ℕ}
    (g : Fin n → M) : Prop :=
  ∀ a : Fin n → {r : R // r ≠ 0},
    (∏ i : Fin n, (MonoidAlgebra.single (g i) (1 : R) -
      MonoidAlgebra.single (1 : M) (a i).val)) ≠ 0

section Basic

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

/-- Definitional equality for `CommMonoid.IsAlgOneProdFree`. -/
theorem isAlgOneProdFree_def (R : Type*) [CommRing R] {n : ℕ} (g : Fin n → M) :
    IsAlgOneProdFree R g =
      ∀ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (MonoidAlgebra.single (g i) (1 : R) -
          MonoidAlgebra.single (1 : M) (a i).val)) ≠ 0 := by rfl

/-- Equivalence characterization of `CommMonoid.IsAlgOneProdFree`. -/
@[grind =]
theorem isAlgOneProdFree_iff {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → M} :
    IsAlgOneProdFree R g ↔
      ∀ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (MonoidAlgebra.single (g i) (1 : R) -
          MonoidAlgebra.single (1 : M) (a i).val)) ≠ 0 := Iff.rfl

/-- Transfer of algebraic zero-sum-freeness from `Additive M` to `M`. -/
@[simp]
theorem isAlgZeroSumFree_ofMul_comp_iff {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → M} :
    AddCommMonoid.IsAlgZeroSumFree R (fun i ↦ Additive.ofMul (g i)) ↔ IsAlgOneProdFree R g := by
  refine forall_congr' fun a ↦ not_congr ?_
  have hinj := (MonoidAlgebra.toAdditive R M).injective
  rw [← hinj.eq_iff, map_zero, map_prod]
  simp only [map_sub, MonoidAlgebra.toAdditive_single, ofMul_one]

/-- Transfer of algebraic one-product-freeness from `Multiplicative A` to `A`. -/
@[simp]
theorem isAlgOneProdFree_ofAdd_comp_iff {R A : Type*} [CommRing R] [AddCommMonoid A] {n : ℕ}
    {g : Fin n → A} :
    IsAlgOneProdFree R (fun i ↦ Multiplicative.ofAdd (g i)) ↔
      AddCommMonoid.IsAlgZeroSumFree R g := by
  refine forall_congr' fun a ↦ not_congr ?_
  have hinj := (AddMonoidAlgebra.toMultiplicative R A).injective
  rw [← hinj.eq_iff, map_zero, map_prod]
  simp only [map_sub, AddMonoidAlgebra.toMultiplicative_single, ofAdd_zero]

/-- Reversed-factor characterization of `CommMonoid.IsAlgOneProdFree`. -/
theorem isAlgOneProdFree_iff_sub_single {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → M} :
    IsAlgOneProdFree R g ↔
      ∀ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (MonoidAlgebra.single (1 : M) (a i).val -
          MonoidAlgebra.single (g i) (1 : R))) ≠ 0 := by
  rw [← isAlgZeroSumFree_ofMul_comp_iff, AddCommMonoid.isAlgZeroSumFree_iff_sub_single]
  refine forall_congr' fun a ↦ not_congr ?_
  have hinj := (MonoidAlgebra.toAdditive R M).injective
  rw [← hinj.eq_iff, map_zero, map_prod]
  simp only [map_sub, MonoidAlgebra.toAdditive_single, ofMul_one]

/-- A sequence fails to be algebraically one-product-free iff some nonzero tuple yields `0`. -/
theorem not_isAlgOneProdFree_iff {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → M} :
    ¬ IsAlgOneProdFree R g ↔
      ∃ a : Fin n → {r : R // r ≠ 0},
        (∏ i : Fin n, (MonoidAlgebra.single (g i) (1 : R) -
          MonoidAlgebra.single (1 : M) (a i).val)) = 0 := by
  simp only [isAlgOneProdFree_iff]; push Not; rfl

/-- Over a nontrivial commutative ring $R$, the empty sequence is algebraically
one-product-free. -/
@[simp]
theorem isAlgOneProdFree_zero (R : Type*) [CommRing R] [Nontrivial R] (g : Fin 0 → M) :
    IsAlgOneProdFree R g :=
  isAlgZeroSumFree_ofMul_comp_iff.mp (AddCommMonoid.isAlgZeroSumFree_zero R _)

/-- Over a nontrivial commutative ring $R$, `Fin 1 → M` is algebraically one-product-free iff
`g 0 ≠ 1`. -/
@[simp]
theorem isAlgOneProdFree_one_iff {R : Type*} [CommRing R] [Nontrivial R] {g : Fin 1 → M} :
    IsAlgOneProdFree R g ↔ g 0 ≠ 1 := by
  rw [← isAlgZeroSumFree_ofMul_comp_iff, AddCommMonoid.isAlgZeroSumFree_one_iff, ne_eq,
    ofMul_eq_zero]

/-- Every term of an algebraically one-product-free sequence over a nontrivial ring is `≠ 1`. -/
theorem IsAlgOneProdFree.ne_one {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {g : Fin n → M} (hg : IsAlgOneProdFree R g) (i : Fin n) : g i ≠ 1 :=
  ofMul_eq_zero.not.mp ((isAlgZeroSumFree_ofMul_comp_iff.mpr hg).ne_zero i)

/-- Precomposing an algebraically one-product-free sequence with an injective map preserves it. -/
theorem IsAlgOneProdFree.comp_injective {R : Type*} [CommRing R] [Nontrivial R] {m n : ℕ}
    {g : Fin n → M} (hg : IsAlgOneProdFree R g) {f : Fin m → Fin n}
    (hf : Function.Injective f) : IsAlgOneProdFree R (g ∘ f) :=
  isAlgZeroSumFree_ofMul_comp_iff.mp ((isAlgZeroSumFree_ofMul_comp_iff.mpr hg).comp_injective hf)

/-- Pulling back algebraic one-product-freeness along a monoid homomorphism. -/
theorem IsAlgOneProdFree.of_map {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → M} (φ : M →* N)
    (h : IsAlgOneProdFree R (φ ∘ g)) : IsAlgOneProdFree R g :=
  isAlgZeroSumFree_ofMul_comp_iff.mp
    ((isAlgZeroSumFree_ofMul_comp_iff.mpr h).of_map (MonoidHom.toAdditive φ))

/-- Pushing forward an algebraically one-product-free sequence along an injective homomorphism. -/
theorem IsAlgOneProdFree.map_of_injective {R : Type*} [CommRing R] {n : ℕ} {g : Fin n → M}
    (hg : IsAlgOneProdFree R g) (φ : M →* N) (hφ : Function.Injective φ) :
    IsAlgOneProdFree R (φ ∘ g) :=
  isAlgZeroSumFree_ofMul_comp_iff.mp
    ((isAlgZeroSumFree_ofMul_comp_iff.mpr hg).map_of_injective (MonoidHom.toAdditive φ) hφ)

end Basic

end CommMonoid

namespace MulEquiv

/-- A multiplicative equivalence preserves algebraic one-product-freeness under postcomposition. -/
@[simp]
theorem isAlgOneProdFree_comp_iff {R M N : Type*} [CommRing R] [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) {n : ℕ} {g : Fin n → M} :
    CommMonoid.IsAlgOneProdFree R (e ∘ g) ↔ CommMonoid.IsAlgOneProdFree R g :=
  ⟨fun h ↦ h.of_map e.toMonoidHom, fun h ↦ h.map_of_injective e.toMonoidHom e.injective⟩

end MulEquiv

/-! ### 2. Extended and finite algebraic zero-sum constants -/

namespace AddCommGroup

section Def

variable (G R : Type*) [AddCommGroup G] [CommRing R]

/-- The *extended algebraic zero-sum constant* $\widetilde{S}_R(G) \in \mathbb{N} \cup \{\infty\}$
of an additive abelian group $G$ over $R$: the supremum of all lengths $n$ (including $0$)
admitting an algebraically zero-sum-free sequence in $G$ over $R$. -/
noncomputable def enatAlgZeroSumConst : ℕ∞ :=
  ⨆ (n : ℕ) (_ : n = 0 ∨ ∃ g : Fin n → G, AddCommMonoid.IsAlgZeroSumFree R g), (n : ℕ∞)

/-- Definitional unfolding of `AddCommGroup.enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_def :
    enatAlgZeroSumConst G R =
      ⨆ (n : ℕ) (_ : n = 0 ∨ ∃ g : Fin n → G, AddCommMonoid.IsAlgZeroSumFree R g),
        (n : ℕ∞) := by rfl

/-- The *algebraic zero-sum constant* $S_R(G) \in \mathbb{N}$, defined as
`(enatAlgZeroSumConst G R).toNat` (taking the `ENat.toNat` default $0$ when `= ⊤`). -/
noncomputable def algZeroSumConst : ℕ := (enatAlgZeroSumConst G R).toNat

/-- Definitional unfolding of `AddCommGroup.algZeroSumConst`. -/
theorem algZeroSumConst_def : algZeroSumConst G R = (enatAlgZeroSumConst G R).toNat := by rfl

end Def

section API

variable {G H R : Type*} [AddCommGroup G] [AddCommGroup H] [CommRing R]

/-- Any algebraically zero-sum-free length-$n$ sequence gives `n ≤ enatAlgZeroSumConst G R`. -/
theorem le_enatAlgZeroSumConst_of_isAlgZeroSumFree {n : ℕ} {g : Fin n → G}
    (hg : AddCommMonoid.IsAlgZeroSumFree R g) : (n : ℕ∞) ≤ enatAlgZeroSumConst G R := by
  rw [enatAlgZeroSumConst_def]
  exact le_iSup_of_le n (le_iSup_of_le (Or.inr ⟨g, hg⟩) le_rfl)

/-- $\widetilde{S}_R(G) \le d$ iff no length-$(d + 1)$ sequence in $G$ is algebraically
zero-sum-free over $R$. -/
theorem enatAlgZeroSumConst_le_iff {d : ℕ} :
    enatAlgZeroSumConst G R ≤ (d : ℕ∞) ↔
      ∀ g : Fin (d + 1) → G, ¬ AddCommMonoid.IsAlgZeroSumFree R g := by
  refine ⟨fun hle g hg ↦ ?_, fun hnone ↦ ?_⟩
  · have h1 := (le_enatAlgZeroSumConst_of_isAlgZeroSumFree hg).trans hle
    rw [ENat.natCast_le_natCast] at h1; omega
  · rw [enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_; rw [ENat.natCast_le_natCast]
    rcases hn with rfl | ⟨g, hg⟩
    · exact Nat.zero_le d
    · by_contra hgt; have hle : d + 1 ≤ n := by omega
      exact hnone (g ∘ Fin.castLE hle)
        (AddCommMonoid.comp_injective_of_pos (Nat.succ_pos d) hg (Fin.castLE_injective hle))

/-- $(n : \mathbb{N}\infty) < \widetilde{S}_R(G)$ iff $G$ admits an algebraically zero-sum-free
sequence of length $n + 1$ over $R$. -/
theorem lt_enatAlgZeroSumConst_iff {n : ℕ} :
    (n : ℕ∞) < enatAlgZeroSumConst G R ↔
      ∃ g : Fin (n + 1) → G, AddCommMonoid.IsAlgZeroSumFree R g := by
  rw [← not_le, enatAlgZeroSumConst_le_iff]; push Not; rfl

/-- When `enatAlgZeroSumConst G R ≠ ⊤`, any algebraically zero-sum-free length-$n$ sequence
has $n \le S_R(G)$. -/
theorem le_algZeroSumConst_of_isAlgZeroSumFree (hfin : enatAlgZeroSumConst G R ≠ ⊤) {n : ℕ}
    {g : Fin n → G} (hg : AddCommMonoid.IsAlgZeroSumFree R g) : n ≤ algZeroSumConst G R := by
  have h1 := le_enatAlgZeroSumConst_of_isAlgZeroSumFree hg
  rwa [algZeroSumConst_def, ← ENat.natCast_le_natCast (n := n), ENat.natCast_toNat hfin]

variable (R)

/-- Monotonicity of `AddCommGroup.enatAlgZeroSumConst` along an injective homomorphism. -/
theorem enatAlgZeroSumConst_le_of_injective (f : G →+ H) (hf : Function.Injective f) :
    enatAlgZeroSumConst G R ≤ enatAlgZeroSumConst H R := by
  rw [enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_
  rcases hn with rfl | ⟨g, hg⟩
  · exact zero_le
  · exact le_enatAlgZeroSumConst_of_isAlgZeroSumFree (hg.map_of_injective f hf)

/-- Monotonicity of `AddCommGroup.enatAlgZeroSumConst` along a surjective homomorphism. -/
theorem enatAlgZeroSumConst_le_of_surjective (f : G →+ H) (hf : Function.Surjective f) :
    enatAlgZeroSumConst H R ≤ enatAlgZeroSumConst G R := by
  rw [enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_
  rcases hn with rfl | ⟨h, hh⟩
  · exact zero_le
  · choose g hg using fun i ↦ hf (h i)
    exact le_enatAlgZeroSumConst_of_isAlgZeroSumFree (((funext hg) ▸ hh).of_map f)

/-- Isomorphism invariance of `AddCommGroup.enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_congr (e : G ≃+ H) :
    enatAlgZeroSumConst G R = enatAlgZeroSumConst H R :=
  le_antisymm (enatAlgZeroSumConst_le_of_injective R e.toAddMonoidHom e.injective)
    (enatAlgZeroSumConst_le_of_injective R e.symm.toAddMonoidHom e.symm.injective)

/-- Isomorphism invariance of `AddCommGroup.algZeroSumConst`. -/
theorem algZeroSumConst_congr (e : G ≃+ H) : algZeroSumConst G R = algZeroSumConst H R := by
  simp only [algZeroSumConst_def, enatAlgZeroSumConst_congr R e]

end API

end AddCommGroup

namespace CommGroup

section Def

variable (G R : Type*) [CommGroup G] [CommRing R]

/-- The *extended algebraic zero-sum constant* of a multiplicative abelian group $G$ over $R$. -/
noncomputable def enatAlgZeroSumConst : ℕ∞ := AddCommGroup.enatAlgZeroSumConst (Additive G) R

/-- Definitional unfolding of `CommGroup.enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_def :
    enatAlgZeroSumConst G R = AddCommGroup.enatAlgZeroSumConst (Additive G) R := by rfl

/-- The *algebraic zero-sum constant* of a multiplicative abelian group $G$ over $R$. -/
noncomputable def algZeroSumConst : ℕ := (enatAlgZeroSumConst G R).toNat

/-- Definitional unfolding of `CommGroup.algZeroSumConst`. -/
theorem algZeroSumConst_def : algZeroSumConst G R = (enatAlgZeroSumConst G R).toNat := by rfl

end Def

section API

variable {G H R : Type*} [CommGroup G] [CommGroup H] [CommRing R]

/-- Any algebraically one-product-free length-$n$ sequence gives `n ≤ enatAlgZeroSumConst G R`. -/
theorem le_enatAlgZeroSumConst_of_isAlgOneProdFree {n : ℕ} {g : Fin n → G}
    (hg : CommMonoid.IsAlgOneProdFree R g) : (n : ℕ∞) ≤ enatAlgZeroSumConst G R :=
  AddCommGroup.le_enatAlgZeroSumConst_of_isAlgZeroSumFree
    (CommMonoid.isAlgZeroSumFree_ofMul_comp_iff.mpr hg)

/-- Upper-bound characterization of `CommGroup.enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_le_iff {d : ℕ} :
    enatAlgZeroSumConst G R ≤ (d : ℕ∞) ↔
      ∀ g : Fin (d + 1) → G, ¬ CommMonoid.IsAlgOneProdFree R g := by
  rw [enatAlgZeroSumConst_def, AddCommGroup.enatAlgZeroSumConst_le_iff]
  refine ⟨fun h g hg ↦ h _ (CommMonoid.isAlgZeroSumFree_ofMul_comp_iff.mpr hg), fun h g hg ↦ ?_⟩
  exact h (fun i ↦ Additive.toMul (g i)) (CommMonoid.isAlgZeroSumFree_ofMul_comp_iff.mp hg)

/-- Strict lower-bound characterization of `CommGroup.enatAlgZeroSumConst`. -/
theorem lt_enatAlgZeroSumConst_iff {n : ℕ} :
    (n : ℕ∞) < enatAlgZeroSumConst G R ↔
      ∃ g : Fin (n + 1) → G, CommMonoid.IsAlgOneProdFree R g := by
  rw [← not_le, enatAlgZeroSumConst_le_iff]; push Not; rfl

variable (R)

/-- Isomorphism invariance of `CommGroup.enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_congr (e : G ≃* H) :
    enatAlgZeroSumConst G R = enatAlgZeroSumConst H R :=
  AddCommGroup.enatAlgZeroSumConst_congr R (MulEquiv.toAdditive e)

/-- Isomorphism invariance of `CommGroup.algZeroSumConst`. -/
theorem algZeroSumConst_congr (e : G ≃* H) : algZeroSumConst G R = algZeroSumConst H R :=
  AddCommGroup.algZeroSumConst_congr R (MulEquiv.toAdditive e)

/-- Monotonicity of `CommGroup.enatAlgZeroSumConst` along an injective monoid homomorphism. -/
theorem enatAlgZeroSumConst_le_of_injective (f : G →* H) (hf : Function.Injective f) :
    enatAlgZeroSumConst G R ≤ enatAlgZeroSumConst H R :=
  AddCommGroup.enatAlgZeroSumConst_le_of_injective R (MonoidHom.toAdditive f) hf

/-- Monotonicity of `CommGroup.enatAlgZeroSumConst` along a surjective monoid homomorphism. -/
theorem enatAlgZeroSumConst_le_of_surjective (f : G →* H) (hf : Function.Surjective f) :
    enatAlgZeroSumConst H R ≤ enatAlgZeroSumConst G R :=
  AddCommGroup.enatAlgZeroSumConst_le_of_surjective R (MonoidHom.toAdditive f) hf

end API

end CommGroup

/-! ### 3. Universal Davenport lower bound from zero-sum-free sequences -/

namespace AddCommMonoid

private lemma prod_single_one {ι A R : Type*} [AddCommMonoid A] [CommSemiring R]
    (s : Finset ι) (f : ι → A) :
    (∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : R)) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
      Finset.sum_insert ha]

private lemma prod_single_sub_single_zero {ι A R : Type*} [DecidableEq ι] [AddCommMonoid A]
    [CommRing R] (s : Finset ι) (f : ι → A) (c : ι → R) :
    (∏ i ∈ s, (AddMonoidAlgebra.single (f i) (1 : R) - AddMonoidAlgebra.single (0 : A) (c i))) =
      ∑ S ∈ s.powerset, AddMonoidAlgebra.single (∑ i ∈ S, f i) (∏ j ∈ s \ S, (-c j)) := by
  have hsub : ∀ i : ι,
      AddMonoidAlgebra.single (f i) (1 : R) - AddMonoidAlgebra.single (0 : A) (c i) =
        AddMonoidAlgebra.single (f i) (1 : R) + AddMonoidAlgebra.single (0 : A) (-c i) := fun i ↦ by
    simp [sub_eq_add_neg, AddMonoidAlgebra.single_neg]
  simp_rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hconst : ∀ t : Finset ι, (∏ j ∈ t, AddMonoidAlgebra.single (0 : A) (-c j)) =
      AddMonoidAlgebra.single (0 : A) (∏ j ∈ t, (-c j)) := fun t ↦ by
    induction t using Finset.induction with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, add_zero,
        Finset.prod_insert ha]
  rw [prod_single_one, hconst (s \ S), AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

/-- Over a nontrivial commutative ring $R$, every zero-sum-free finite sequence in a cancellative
additive commutative monoid $G$ is algebraically zero-sum-free over $R$. -/
theorem IsZeroSumFree.isAlgZeroSumFree {R : Type*} [CommRing R] [Nontrivial R] {G : Type*}
    [AddCommMonoid G] [IsCancelAdd G] {n : ℕ} {g : Fin n → G} (hg : IsZeroSumFree g) :
    IsAlgZeroSumFree R g := by
  classical
  intro a hprod; rw [prod_single_sub_single_zero] at hprod
  let tot : G := ∑ i : Fin n, g i
  have hcoeff := congrArg (fun x : AddMonoidAlgebra R G ↦ x.coeff tot) hprod
  simp only [AddMonoidAlgebra.coeff_sum, sum_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
  have huniq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ i ∈ S, g i = tot → S = Finset.univ := fun S _ hS ↦ by
    have hsplit : (∑ i ∈ S, g i) + ∑ i ∈ Finset.univ \ S, g i = ∑ i ∈ S, g i + 0 := by
      have hunion := Finset.sum_union (disjoint_sdiff_self_right : Disjoint S (Finset.univ \ S))
        (f := g)
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ S)] at hunion
      rw [← hunion, hS, add_zero]
    have hempty : Finset.univ \ S = ∅ := by
      by_contra hne
      exact AddCommMonoid.isZeroSumFree_iff.mp hg (Finset.univ \ S)
        (Finset.ne_empty_iff_nonempty.mp hne) (add_left_cancel hsplit)
    exact Finset.Subset.antisymm (Finset.subset_univ S) (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  rw [Finset.sum_eq_single Finset.univ] at hcoeff
  · dsimp only [tot] at hcoeff
    simp only [Finsupp.single_eq_same, Finset.sdiff_self, Finset.prod_empty] at hcoeff
    exact one_ne_zero hcoeff
  · intro S hS hne; apply Finsupp.single_eq_of_ne'; exact fun heq ↦ hne (huniq S hS heq)
  · intro hmem; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) hmem

end AddCommMonoid

namespace CommMonoid

/-- Over a nontrivial commutative ring $R$, every one-product-free sequence in a cancellative
commutative monoid $M$ is algebraically one-product-free over $R$. -/
theorem IsOneProdFree.isAlgOneProdFree {R : Type*} [CommRing R] [Nontrivial R] {M : Type*}
    [CommMonoid M] [IsCancelMul M] {n : ℕ} {g : Fin n → M} (hg : IsOneProdFree g) :
    IsAlgOneProdFree R g :=
  isAlgZeroSumFree_ofMul_comp_iff.mp ((isZeroSumFree_ofMul_comp_iff.mpr hg).isAlgZeroSumFree)

end CommMonoid

namespace AddCommGroup

/-- **Universal Davenport lower bound (`ℕ∞`)**: $D(G) \le \widetilde{S}_R(G) + 1$ for any finite
additive abelian group $G$ and nontrivial commutative ring $R$. -/
theorem davenportConstant_le_enatAlgZeroSumConst_add_one (G R : Type*) [AddCommGroup G]
    [CommRing R] [Nontrivial R] [Finite G] :
    (davenportConstant G : ℕ∞) ≤ enatAlgZeroSumConst G R + 1 := by
  obtain ⟨g, hg⟩ := exists_isZeroSumFree_davenportConstant_sub_one G
  have h1 : ((davenportConstant G - 1 : ℕ) : ℕ∞) ≤ enatAlgZeroSumConst G R :=
    le_enatAlgZeroSumConst_of_isAlgZeroSumFree hg.isAlgZeroSumFree
  have hpos : 1 ≤ davenportConstant G := one_le_davenportConstant G
  calc (davenportConstant G : ℕ∞) = ((davenportConstant G - 1 + 1 : ℕ) : ℕ∞) := by
        congr 1; omega
    _ = ((davenportConstant G - 1 : ℕ) : ℕ∞) + 1 := by norm_cast
    _ ≤ enatAlgZeroSumConst G R + 1 := by gcongr

/-- **Universal Davenport lower bound (`ℕ`)**: when $\widetilde{S}_R(G) < \infty$,
$D(G) \le S_R(G) + 1$. -/
theorem davenportConstant_le_algZeroSumConst_add_one {G R : Type*} [AddCommGroup G] [CommRing R]
    [Nontrivial R] [Finite G] (hfin : enatAlgZeroSumConst G R ≠ ⊤) :
    davenportConstant G ≤ algZeroSumConst G R + 1 := by
  have h := davenportConstant_le_enatAlgZeroSumConst_add_one G R
  rw [← ENat.natCast_toNat hfin, ← algZeroSumConst_def] at h
  exact_mod_cast h

end AddCommGroup

namespace CommGroup

/-- Multiplicative universal Davenport lower bound in `ℕ∞`: $D(G) \le \widetilde{S}_R(G) + 1$. -/
theorem davenportConstant_le_enatAlgZeroSumConst_add_one (G R : Type*) [CommGroup G] [CommRing R]
    [Nontrivial R] [Finite G] :
    (davenportConstant G : ℕ∞) ≤ enatAlgZeroSumConst G R + 1 := by
  rw [davenportConstant_def, enatAlgZeroSumConst_def]
  exact AddCommGroup.davenportConstant_le_enatAlgZeroSumConst_add_one (Additive G) R

/-- Multiplicative universal Davenport lower bound in `ℕ`: when $\widetilde{S}_R(G) < \infty$,
$D(G) \le S_R(G) + 1$. -/
theorem davenportConstant_le_algZeroSumConst_add_one {G R : Type*} [CommGroup G] [CommRing R]
    [Nontrivial R] [Finite G] (hfin : enatAlgZeroSumConst G R ≠ ⊤) :
    davenportConstant G ≤ algZeroSumConst G R + 1 := by
  rw [davenportConstant_def, algZeroSumConst_def, enatAlgZeroSumConst_def]
  exact AddCommGroup.davenportConstant_le_algZeroSumConst_add_one hfin

end CommGroup

/-! ### 4. Splitting-field bound, cyclic equality, and van Emde Boas--Kruyswijk theorem -/

namespace HasEnoughRootsOfUnity

/-- Bridge lemma: for a field $K$ and positive $n$, $K$ has enough $n$-th roots of unity iff
$|\{\zeta \in K \mid \zeta^n = 1\}| = n$. -/
theorem natCard_pow_eq_one_iff {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    Nat.card {ζ : K // ζ ^ n = 1} = n ↔ HasEnoughRootsOfUnity K n := by
  have : NeZero n := ⟨hn.ne'⟩
  let e : rootsOfUnity n K ≃ {ζ : K // ζ ^ n = 1} :=
    { toFun := fun u ↦ ⟨(u.val : K), (mem_rootsOfUnity' n u.val).mp u.property⟩
      invFun := fun z ↦ rootsOfUnity.mkOfPowEq z.val z.property
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_congr e]
  exact ⟨fun hcard ↦ HasEnoughRootsOfUnity.of_card_le hcard.ge,
    fun _ ↦ HasEnoughRootsOfUnity.natCard_rootsOfUnity K n⟩

end HasEnoughRootsOfUnity

namespace AddCommGroup

private lemma exponent_pos (G : Type*) [AddCommGroup G] [Finite G] : 0 < AddMonoid.exponent G :=
  Nat.pos_of_dvd_of_pos (AddGroup.exponent_dvd_nat_card (G := G)) Nat.card_pos

private lemma mem_rootsOfUnity_of_add {G K : Type*} [AddCommGroup G] [Field K]
    (χ : Multiplicative G →* Kˣ) (x : G) :
    χ (Multiplicative.ofAdd x) ∈ rootsOfUnity (AddMonoid.exponent G) K := by
  rw [mem_rootsOfUnity, ← map_pow, ← Monoid.exponent_multiplicative,
    Monoid.pow_exponent_eq_one, map_one]

section Greedy

variable {G : Type*} (K : Type*) [AddCommGroup G] [Finite G] [Field K]
  [HasEnoughRootsOfUnity K (AddMonoid.exponent G)]

private lemma exists_root_greedy_step [DecidableEq K] (x : G)
    (U : Finset (Multiplicative G →* Kˣ)) :
    ∃ ζ : rootsOfUnity (AddMonoid.exponent G) K,
      (U.filter (fun χ : Multiplicative G →* Kˣ ↦
        χ (Multiplicative.ofAdd x) ≠ (ζ : Kˣ))).card ≤ U.card - 1 ∧
      AddMonoid.exponent G * (U.filter (fun χ : Multiplicative G →* Kˣ ↦
        χ (Multiplicative.ofAdd x) ≠ (ζ : Kˣ))).card ≤
          (AddMonoid.exponent G - 1) * U.card := by
  set n := AddMonoid.exponent G; have hn : 0 < n := exponent_pos G; have : NeZero n := ⟨hn.ne'⟩
  let _ : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  have hcard_roots : Fintype.card (rootsOfUnity n K) = n := by
    rw [← Nat.card_eq_fintype_card, HasEnoughRootsOfUnity.natCard_rootsOfUnity K n]
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨1, by simp, by simp⟩
  let f : (Multiplicative G →* Kˣ) → rootsOfUnity n K :=
    fun χ ↦ ⟨χ (Multiplicative.ofAdd x), mem_rootsOfUnity_of_add χ x⟩
  have hsum : ∑ ζ : rootsOfUnity n K,
      (U.filter (fun χ : Multiplicative G →* Kˣ ↦ f χ = ζ)).card = U.card := by
    classical
    rw [← Finset.card_biUnion]
    · congr 1; ext χ; simp [f]
    · exact fun ζ₁ _ ζ₂ _ hne ↦ Finset.disjoint_filter.mpr fun χ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hex : ∃ ζ : rootsOfUnity n K,
      U.card ≤ n * (U.filter (fun χ : Multiplicative G →* Kˣ ↦ f χ = ζ)).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ζ _ ↦ hlt ζ
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, hcard_roots, smul_eq_mul]
      at hsum_lt
    exact hsum_lt.false
  obtain ⟨ζ, hζ⟩ := hex
  let hit := U.filter (fun χ : Multiplicative G →* Kˣ ↦ f χ = ζ)
  let miss := U.filter (fun χ : Multiplicative G →* Kˣ ↦ χ (Multiplicative.ofAdd x) ≠ (ζ : Kˣ))
  have hpart : hit.card + miss.card = U.card := by
    have hmiss : miss = U.filter (fun χ : Multiplicative G →* Kˣ ↦ ¬ f χ = ζ) := by
      ext χ; simp [miss, f, Subtype.ext_iff]
    rw [hmiss]; exact Finset.card_filter_add_card_filter_not _
  have hhit_pos : 0 < hit.card := by
    by_contra h0; have h0' : hit.card = 0 := Nat.eq_zero_of_not_pos h0
    have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
    change U.card ≤ n * hit.card at hζ; rw [h0', mul_zero] at hζ; omega
  refine ⟨ζ, ?_, ?_⟩
  · change miss.card ≤ U.card - 1; omega
  · change n * miss.card ≤ (n - 1) * U.card; change U.card ≤ n * hit.card at hζ
    calc n * miss.card
        = n * U.card - n * hit.card := by rw [← hpart, mul_add, Nat.add_sub_cancel_left]
      _ ≤ n * U.card - U.card := Nat.sub_le_sub_left hζ _
      _ = (n - 1) * U.card := by rw [Nat.sub_mul, one_mul]

private noncomputable def greedyFilter [DecidableEq K] (h : ℕ → G) :
    ℕ → Finset (Multiplicative G →* Kˣ)
  | 0 => Finset.univ
  | k + 1 =>
    let ζ := (exists_root_greedy_step K (h k) (greedyFilter h k)).choose
    (greedyFilter h k).filter
      (fun χ : Multiplicative G →* Kˣ ↦ χ (Multiplicative.ofAdd (h k)) ≠ (ζ : Kˣ))

private noncomputable def greedyRoot [DecidableEq K] (h : ℕ → G) (k : ℕ) :
    rootsOfUnity (AddMonoid.exponent G) K :=
  (exists_root_greedy_step K (h k) (greedyFilter K h k)).choose

variable {K}

private lemma mem_greedyFilter_iff [DecidableEq K] (h : ℕ → G) (k : ℕ)
    (χ : Multiplicative G →* Kˣ) :
    χ ∈ greedyFilter K h k ↔
      ∀ i < k, χ (Multiplicative.ofAdd (h i)) ≠ (greedyRoot K h i : Kˣ) := by
  induction k with
  | zero => simp [greedyFilter]
  | succ k ih =>
    simp only [greedyFilter, Finset.mem_filter, ih, Nat.lt_succ_iff_lt_or_eq]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (fun heq ↦ heq ▸ h2),
      fun h1 ↦ ⟨fun i hi ↦ h1 i (Or.inl hi), h1 k (Or.inr rfl)⟩⟩

private lemma greedyFilter_card_real_le [DecidableEq K] (h : ℕ → G) (k : ℕ) :
    ((greedyFilter K h k).card : ℝ) ≤
      (Nat.card G : ℝ) * (1 - 1 / (AddMonoid.exponent G : ℝ)) ^ k := by
  set n := AddMonoid.exponent G
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (exponent_pos G)
  induction k with
  | zero =>
    simp only [greedyFilter, pow_zero, mul_one]
    have hcard : Fintype.card (Multiplicative G →* Kˣ) = Nat.card G := by
      have hinst : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
        (Monoid.exponent_multiplicative (G := G)).symm ▸ ‹_›
      rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
        Nat.card_congr Multiplicative.toAdd]
    rw [Finset.card_univ, hcard]
  | succ k ih =>
    have hnat := (exists_root_greedy_step K (h k) (greedyFilter K h k)).choose_spec.2
    have hstep : (n : ℝ) * ((greedyFilter K h (k + 1)).card : ℝ) ≤
        ((n : ℝ) - 1) * ((greedyFilter K h k).card : ℝ) := by
      have h1 : (n : ℝ) * ((greedyFilter K h (k + 1)).card : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * ((greedyFilter K h k).card : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub (exponent_pos G), Nat.cast_one] at h1
    have hdiv : ((greedyFilter K h (k + 1)).card : ℝ) ≤
        (1 - 1 / (n : ℝ)) * ((greedyFilter K h k).card : ℝ) := by
      rw [show (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) by field_simp, div_mul_eq_mul_div,
        le_div_iff₀ hn_pos, mul_comm _ (n : ℝ)]; exact hstep
    have hnonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast exponent_pos G
    calc ((greedyFilter K h (k + 1)).card : ℝ)
        ≤ (1 - 1 / (n : ℝ)) * ((greedyFilter K h k).card : ℝ) := hdiv
      _ ≤ (1 - 1 / (n : ℝ)) * ((Nat.card G : ℝ) * (1 - 1 / (n : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left ih hnonneg
      _ = (Nat.card G : ℝ) * (1 - 1 / (n : ℝ)) ^ (k + 1) := by rw [pow_succ']; ring

private lemma greedyFilter_card_lt_exponent [DecidableEq K] (h : ℕ → G) {k : ℕ} (hk_pos : 0 < k)
    (hk_real : (AddMonoid.exponent G : ℝ) *
      Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) < (k : ℝ)) :
    (greedyFilter K h k).card < AddMonoid.exponent G := by
  have hn_pos := exponent_pos G
  have hn_real : (0 : ℝ) < (AddMonoid.exponent G : ℝ) := Nat.cast_pos.mpr hn_pos
  have hG_real : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hbase_lt : 1 - 1 / (AddMonoid.exponent G : ℝ) <
      Real.exp (-1 / (AddMonoid.exponent G : ℝ)) := by
    have hne : (-1 / (AddMonoid.exponent G : ℝ)) ≠ 0 := div_ne_zero (by norm_num) hn_real.ne'
    have hexp := Real.add_one_lt_exp hne
    linarith [show 1 - 1 / (AddMonoid.exponent G : ℝ) = -1 / (AddMonoid.exponent G : ℝ) + 1 by ring]
  have hbase_nonneg : 0 ≤ 1 - 1 / (AddMonoid.exponent G : ℝ) := by
    rw [sub_nonneg, div_le_one hn_real]; exact_mod_cast hn_pos
  have hpow_lt : (1 - 1 / (AddMonoid.exponent G : ℝ)) ^ k <
      Real.exp (-(k : ℝ) / (AddMonoid.exponent G : ℝ)) := by
    calc (1 - 1 / (AddMonoid.exponent G : ℝ)) ^ k
        < (Real.exp (-1 / (AddMonoid.exponent G : ℝ))) ^ k :=
          pow_lt_pow_left₀ hbase_lt hbase_nonneg hk_pos.ne'
      _ = Real.exp ((k : ℝ) * (-1 / (AddMonoid.exponent G : ℝ))) := (Real.exp_natCast_mul k _).symm
      _ = Real.exp (-(k : ℝ) / (AddMonoid.exponent G : ℝ)) := by congr 1; ring
  have hlt_log : -(k : ℝ) / (AddMonoid.exponent G : ℝ) <
      Real.log ((AddMonoid.exponent G : ℝ) / (Nat.card G : ℝ)) := by
    have hdiv : Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) <
        (k : ℝ) / (AddMonoid.exponent G : ℝ) := by rw [lt_div_iff₀ hn_real, mul_comm]; exact hk_real
    rw [Real.log_div hn_real.ne' hG_real.ne', neg_div]
    rw [Real.log_div hG_real.ne' hn_real.ne'] at hdiv; linarith
  have hexp_lt : Real.exp (-(k : ℝ) / (AddMonoid.exponent G : ℝ)) <
      (AddMonoid.exponent G : ℝ) / (Nat.card G : ℝ) :=
    (Real.exp_lt_exp.mpr hlt_log).trans_eq (Real.exp_log (div_pos hn_real hG_real))
  have hreal : ((greedyFilter K h k).card : ℝ) < (AddMonoid.exponent G : ℝ) := by
    calc ((greedyFilter K h k).card : ℝ)
        ≤ (Nat.card G : ℝ) * (1 - 1 / (AddMonoid.exponent G : ℝ)) ^ k :=
          greedyFilter_card_real_le h k
      _ < (Nat.card G : ℝ) * Real.exp (-(k : ℝ) / (AddMonoid.exponent G : ℝ)) :=
          mul_lt_mul_of_pos_left hpow_lt hG_real
      _ < (Nat.card G : ℝ) * ((AddMonoid.exponent G : ℝ) / (Nat.card G : ℝ)) :=
          mul_lt_mul_of_pos_left hexp_lt hG_real
      _ = (AddMonoid.exponent G : ℝ) := mul_div_cancel₀ _ hG_real.ne'
  exact Nat.cast_lt.mp hreal

private lemma not_isAlgZeroSumFree_of_forall_exists_char_eq {ℓ : ℕ} (g : Fin ℓ → G)
    (r : Fin ℓ → Kˣ)
    (hr : ∀ χ : Multiplicative G →* Kˣ, ∃ i : Fin ℓ, χ (Multiplicative.ofAdd (g i)) = r i) :
    ¬ AddCommMonoid.IsAlgZeroSumFree K g := fun hg ↦ by
  apply hg (fun i ↦ ⟨(r i : K), Units.ne_zero _⟩)
  have hinst : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    (Monoid.exponent_multiplicative (G := G)).symm ▸ ‹_›
  let Φ : AddMonoidAlgebra K G ≃ₐ[K] ((Multiplicative G →* Kˣ) → K) :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv K K G).trans
      (@MonoidAlgebra.fourierAlgEquiv K (Multiplicative G) _ _ hinst _)
  apply Φ.injective; rw [map_zero]; ext χ; simp only [Pi.zero_apply]
  obtain ⟨i, hi⟩ := hr χ
  have hzero : Φ (AddMonoidAlgebra.single (g i) (1 : K) -
      AddMonoidAlgebra.single (0 : G) (r i : K)) χ = 0 := by
    simp only [Φ, AlgEquiv.trans_apply, map_sub, Pi.sub_apply,
      AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, ofAdd_zero,
      MonoidAlgebra.fourierAlgEquiv_single, one_mul, map_one, Units.val_one, mul_one]
    rw [hi]; exact sub_self _
  rw [map_prod, Finset.prod_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

private lemma not_isAlgZeroSumFree_of_exp_add_mul_log_lt {ℓ : ℕ}
    (hℓ : ((AddMonoid.exponent G : ℝ) - 1) +
        (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) <
      (ℓ : ℝ))
    (g : Fin ℓ → G) : ¬ AddCommMonoid.IsAlgZeroSumFree K g := by
  classical
  have hn_pos := exponent_pos G
  have hn_real : (0 : ℝ) < (AddMonoid.exponent G : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog_nonneg : 0 ≤ Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) :=
    Real.log_nonneg ((one_le_div hn_real).mpr (by
      exact_mod_cast Nat.le_of_dvd Nat.card_pos AddGroup.exponent_dvd_nat_card))
  have hℓ_gt : AddMonoid.exponent G - 1 < ℓ := by
    have h1 : ((AddMonoid.exponent G - 1 : ℕ) : ℝ) ≤ ((AddMonoid.exponent G : ℝ) - 1) +
        (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith [mul_nonneg hn_real.le hlog_nonneg]
    exact Nat.cast_lt.mp (h1.trans_lt hℓ)
  let k : ℕ := ℓ - (AddMonoid.exponent G - 1)
  have hk_add : k + (AddMonoid.exponent G - 1) = ℓ := Nat.sub_add_cancel hℓ_gt.le
  have hk_real : (AddMonoid.exponent G : ℝ) *
      Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) < (k : ℝ) := by
    have hk' : (k : ℝ) = (ℓ : ℝ) - ((AddMonoid.exponent G : ℝ) - 1) := by
      rw [Nat.cast_sub hℓ_gt.le, Nat.cast_sub hn_pos, Nat.cast_one]
    linarith
  let h : ℕ → G := fun i ↦ if hi : i < ℓ then g ⟨i, hi⟩ else 0
  have hUk_lt := greedyFilter_card_lt_exponent (K := K) h (Nat.sub_pos_of_lt hℓ_gt) hk_real
  have hdec : ∀ j : ℕ, (greedyFilter K h (k + j)).card ≤ (greedyFilter K h k).card - j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      exact (exists_root_greedy_step K (h (k + j)) (greedyFilter K h (k + j))).choose_spec.1.trans
        ((Nat.sub_le_sub_right ih 1).trans_eq (Nat.sub_sub _ j 1))
  have hUℓ_empty : greedyFilter K h ℓ = ∅ := Finset.card_eq_zero.mp <| Nat.eq_zero_of_le_zero <|
    (hk_add ▸ hdec (AddMonoid.exponent G - 1)).trans
      ((Nat.sub_eq_zero_of_le (Nat.le_sub_one_of_lt hUk_lt)).le)
  refine not_isAlgZeroSumFree_of_forall_exists_char_eq g
    (fun i ↦ (greedyRoot K h i.val : Kˣ)) fun χ ↦ ?_
  have hnotmem : χ ∉ greedyFilter K h ℓ := by simp [hUℓ_empty]
  rw [mem_greedyFilter_iff] at hnotmem; push Not at hnotmem
  obtain ⟨i, hi, heq⟩ := hnotmem
  exact ⟨⟨i, hi⟩, by simpa [show h i = g ⟨i, hi⟩ by simp [h, hi]] using heq⟩

end Greedy

private lemma enatAlgZeroSumConst_le_floor_exp_add_mul_log (G K : Type*) [AddCommGroup G] [Finite G]
    [Field K] [HasEnoughRootsOfUnity K (AddMonoid.exponent G)] :
    enatAlgZeroSumConst G K ≤
      ((Nat.floor (((AddMonoid.exponent G : ℝ) - 1) +
        (AddMonoid.exponent G : ℝ) *
          Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ))) : ℕ) : ℕ∞) := by
  rw [enatAlgZeroSumConst_le_iff]
  have hlt := Nat.lt_floor_add_one (((AddMonoid.exponent G : ℝ) - 1) +
    (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)))
  rw [← Nat.cast_add_one] at hlt
  exact not_isAlgZeroSumFree_of_exp_add_mul_log_lt hlt

/-- **Splitting-field finiteness**: over a field $K$ with enough $\mathrm{exp}(G)$-th roots of
unity, the extended algebraic zero-sum constant $\widetilde{S}_K(G)$ is finite. -/
theorem enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity (G K : Type*) [AddCommGroup G]
    [Finite G] [Field K] [HasEnoughRootsOfUnity K (AddMonoid.exponent G)] :
    enatAlgZeroSumConst G K < ⊤ :=
  lt_of_le_of_lt (enatAlgZeroSumConst_le_floor_exp_add_mul_log G K) (ENat.natCast_lt_top _)

/-- **Splitting-field logarithmic upper bound**: for any finite additive abelian group $G$ and
field $K$ with enough $\mathrm{exp}(G)$-th roots of unity,
$S_K(G) \le \mathrm{exp}(G) - 1 + \mathrm{exp}(G)\log(|G| / \mathrm{exp}(G))$. -/
theorem algZeroSumConst_le_exp_sub_one_add_mul_log (G K : Type*) [AddCommGroup G] [Finite G]
    [Field K] [HasEnoughRootsOfUnity K (AddMonoid.exponent G)] :
    (algZeroSumConst G K : ℝ) ≤
      ((AddMonoid.exponent G : ℝ) - 1) +
        (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) := by
  have hB_nonneg : 0 ≤ ((AddMonoid.exponent G : ℝ) - 1) +
      (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) := by
    have hn_pos : (1 : ℝ) ≤ (AddMonoid.exponent G : ℝ) := by exact_mod_cast exponent_pos G
    have hn_le_G : (AddMonoid.exponent G : ℝ) ≤ (Nat.card G : ℝ) := by
      exact_mod_cast Nat.le_of_dvd Nat.card_pos AddGroup.exponent_dvd_nat_card
    have hlog := Real.log_nonneg ((one_le_div (by linarith)).mpr hn_le_G)
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (AddMonoid.exponent G : ℝ)) hlog]
  have hd : algZeroSumConst G K ≤ Nat.floor (((AddMonoid.exponent G : ℝ) - 1) +
      (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ))) := by
    rw [algZeroSumConst_def]
    exact ENat.toNat_le_of_le_natCast (enatAlgZeroSumConst_le_floor_exp_add_mul_log G K)
  exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hB_nonneg)

/-- Convenience specialization of `AddCommGroup.enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity`
taking $|\{\zeta \in K \mid \zeta^{\mathrm{exp}(G)} = 1\}| = \mathrm{exp}(G)$. -/
theorem enatAlgZeroSumConst_lt_top_of_natCard_pow_eq_one (G K : Type*) [AddCommGroup G] [Finite G]
    [Field K] (hroots : Nat.card {ζ : K // ζ ^ AddMonoid.exponent G = 1} = AddMonoid.exponent G) :
    enatAlgZeroSumConst G K < ⊤ := by
  have : HasEnoughRootsOfUnity K (AddMonoid.exponent G) :=
    (HasEnoughRootsOfUnity.natCard_pow_eq_one_iff (exponent_pos G)).mp hroots
  exact enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity G K

/-- Convenience specialization of `AddCommGroup.algZeroSumConst_le_exp_sub_one_add_mul_log` taking
$|\{\zeta \in K \mid \zeta^{\mathrm{exp}(G)} = 1\}| = \mathrm{exp}(G)$. -/
theorem algZeroSumConst_le_exp_sub_one_add_mul_log_of_natCard_pow_eq_one (G K : Type*)
    [AddCommGroup G] [Finite G] [Field K]
    (hroots : Nat.card {ζ : K // ζ ^ AddMonoid.exponent G = 1} = AddMonoid.exponent G) :
    (algZeroSumConst G K : ℝ) ≤
      ((AddMonoid.exponent G : ℝ) - 1) +
        (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) := by
  have : HasEnoughRootsOfUnity K (AddMonoid.exponent G) :=
    (HasEnoughRootsOfUnity.natCard_pow_eq_one_iff (exponent_pos G)).mp hroots
  exact algZeroSumConst_le_exp_sub_one_add_mul_log G K

end AddCommGroup

namespace IsAddCyclic

/-- **Cyclic equality**: for a finite cyclic additive group $G$ and a field $K$ with enough
$|G|$-th roots of unity, $S_K(G) = |G| - 1$. -/
theorem algZeroSumConst_eq_card_sub_one (G K : Type*) [AddCommGroup G] [Finite G]
    [IsAddCyclic G] [Field K] [HasEnoughRootsOfUnity K (AddMonoid.exponent G)] :
    AddCommGroup.algZeroSumConst G K = Nat.card G - 1 := by
  have hup_real := AddCommGroup.algZeroSumConst_le_exp_sub_one_add_mul_log G K
  rw [IsAddCyclic.exponent_eq_card, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    Real.log_one, mul_zero, add_zero] at hup_real
  have hcard_pos : 1 ≤ Nat.card G := Nat.card_pos
  have hup : AddCommGroup.algZeroSumConst G K ≤ Nat.card G - 1 := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hcard_pos, Nat.cast_one]; exact hup_real
  have hne : AddCommGroup.enatAlgZeroSumConst G K ≠ ⊤ :=
    (AddCommGroup.enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity G K).ne
  have hlow := AddCommGroup.davenportConstant_le_algZeroSumConst_add_one hne
  rw [IsAddCyclic.davenportConstant_eq_card G] at hlow
  omega

end IsAddCyclic

namespace AddCommGroup

/-- **van Emde Boas--Kruyswijk logarithmic upper bound**: for every finite additive abelian group
$G$, $D(G) \le \mathrm{exp}(G) + \mathrm{exp}(G) \log(|G| / \mathrm{exp}(G))$. -/
theorem davenportConstant_le_exp_add_mul_log (G : Type*) [AddCommGroup G] [Finite G] :
    (davenportConstant G : ℝ) ≤
      (AddMonoid.exponent G : ℝ) +
        (AddMonoid.exponent G : ℝ) * Real.log ((Nat.card G : ℝ) / (AddMonoid.exponent G : ℝ)) := by
  have : NeZero (AddMonoid.exponent G) := ⟨(exponent_pos G).ne'⟩
  have : HasEnoughRootsOfUnity ℂ (AddMonoid.exponent G) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity (AddMonoid.exponent G)).ge
  have hne : enatAlgZeroSumConst G ℂ ≠ ⊤ :=
    (enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity G ℂ).ne
  have hC1 : (davenportConstant G : ℝ) ≤ (algZeroSumConst G ℂ : ℝ) + 1 := by
    exact_mod_cast davenportConstant_le_algZeroSumConst_add_one hne
  have hC2 := algZeroSumConst_le_exp_sub_one_add_mul_log G ℂ
  linarith

end AddCommGroup

/-! ### 5. Prime-power characteristic-$p$ evaluation -/

namespace IsAddPGroup

private lemma exists_invariantFactors_eq_prime_pow {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    ∃ f : Fin (TauCeti.AddCommGroup.invariantFactors G).length → ℕ,
      ∀ i, (TauCeti.AddCommGroup.invariantFactors G)[i] = p ^ f i := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hcard⟩ := IsAddPGroup.iff_card.mp hG
  set d := TauCeti.AddCommGroup.invariantFactors G
  have hprod : d.prod = p ^ m := TauCeti.AddCommGroup.prod_invariantFactors.trans hcard
  have hdvd : ∀ i : Fin d.length, ∃ k : ℕ, d[i] = p ^ k := fun i ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hprod ▸ List.dvd_prod (List.getElem_mem i.isLt))
    exact ⟨k, hk⟩
  exact ⟨fun i ↦ (hdvd i).choose, fun i ↦ (hdvd i).choose_spec⟩

private lemma prod_one_sub_single_eq_zero_of_charP {p : ℕ} (hp : p.Prime)
    {K : Type*} [CommRing K] [CharP K p] {ι : Type*} [Fintype ι] (e : ι → ℕ)
    {N : ℕ} (hN : ∑ i : ι, (p ^ e i - 1) < N) (g : Fin N → ∀ i : ι, ZMod (p ^ e i)) :
    (∏ t : Fin N, (1 - AddMonoidAlgebra.single (g t) (1 : K))) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ∀ i : ι, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have : CharP (AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i))) p :=
    charP_of_injective_algebraMap AddMonoidAlgebra.single_right_injective p
  let u : ι → AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)) :=
    fun i ↦ 1 - AddMonoidAlgebra.single (Pi.single i 1) 1
  have hu_pow (i : ι) {m : ℕ} (hm : p ^ e i ≤ m) : u i ^ m = 0 := by
    have hpe : u i ^ p ^ e i = 0 := by
      rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
      have h0 : (p ^ e i) • (Pi.single i 1 : ∀ j : ι, ZMod (p ^ e j)) = 0 := by
        ext j; by_cases hji : j = i
        · subst hji; simp [nsmul_eq_mul]
        · simp [hji]
      rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
    rw [← Nat.add_sub_of_le hm, pow_add, hpe, zero_mul]
  let ev : MvPolynomial ι K →+* AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)) :=
    MvPolynomial.eval₂Hom (algebraMap K (AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)))) u
  let P : (∀ i : ι, ZMod (p ^ e i)) → MvPolynomial ι K :=
    fun x ↦ 1 - ∏ i : ι, (1 - MvPolynomial.X i) ^ (x i).val
  have hP_supp (x : ∀ i : ι, ZMod (p ^ e i)) {d : ι →₀ ℕ} (hd : d ∈ (P x).support) :
      1 ≤ ∑ i : ι, d i := by
    have hc0 : (P x).coeff 0 = 0 := by rw [← MvPolynomial.constantCoeff_eq]; simp [P]
    have hd0 : d ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hd (h ▸ hc0)
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by by_contra! hall; exact hd0 (Finsupp.ext hall)
    exact (Nat.pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hP_ev (x : ∀ i : ι, ZMod (p ^ e i)) : ev (P x) = 1 - AddMonoidAlgebra.single x 1 := by
    simp only [ev, P, u, map_sub, map_one, map_prod, map_pow, MvPolynomial.eval₂Hom_X',
      sub_sub_cancel]
    simp_rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1; rw [AddCommMonoid.prod_single_one]; congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdeg (s : Finset (Fin N)) :
      ∀ d ∈ (∏ t ∈ s, P (g t)).support, s.card ≤ ∑ i : ι, d i := by
    induction s using Finset.induction with
    | empty => intro d _; exact Nat.zero_le _
    | insert a s ha ih =>
      intro d hd; rw [Finset.prod_insert ha] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have h1 := hP_supp (g a) hd₁; have h2 := ih d₂ hd₂
      rw [Finset.card_insert_of_notMem ha]
      simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib]; omega
  let Q : MvPolynomial ι K := ∏ t : Fin N, P (g t)
  have hevQ : ev Q = 0 := by
    rw [Q.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hlt : ∑ i : ι, (p ^ e i - 1) < ∑ i : ι, d i :=
      hN.trans_le (by simpa [Q] using hdeg Finset.univ d hd)
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hle : p ^ e i ≤ d i := by have := pow_pos hp.pos (e i); omega
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finset.prod_eq_zero (Finset.mem_univ i) (hu_pow i hle), mul_zero]
  simpa [Q, map_prod, hP_ev] using hevQ

private lemma list_sum_map_sub_one_eq_fin_sum : ∀ (m : List ℕ),
    (m.map (fun d ↦ d - 1)).sum = ∑ i : Fin m.length, (m[i] - 1)
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.sum_cons, list_sum_map_sub_one_eq_fin_sum rest]
    exact (Fin.sum_univ_succ fun i : Fin (rest.length + 1) ↦ (a :: rest)[i] - 1).symm

private lemma enatAlgZeroSumConst_le_invariantFactorDavenportBound_sub_one
    {p : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    (K : Type*) [Field K] [CharP K p] :
    AddCommGroup.enatAlgZeroSumConst G K ≤
      ((AddCommGroup.invariantFactorDavenportBound G - 1 : ℕ) : ℕ∞) := by
  obtain ⟨f, hf⟩ := exists_invariantFactors_eq_prime_pow hp hG
  obtain ⟨eG⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_invariantFactors G
  have : ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, NeZero (p ^ f i) :=
    fun i ↦ ⟨pow_ne_zero (f i) hp.ne_zero⟩
  let eG' : G ≃+ ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, ZMod (p ^ f i) :=
    eG.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hf i)).toAddEquiv)
  rw [AddCommGroup.enatAlgZeroSumConst_congr K eG']
  have hsum : AddCommGroup.invariantFactorDavenportBound G =
      1 + ∑ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, (p ^ f i - 1) := by
    rw [AddCommGroup.invariantFactorDavenportBound_def, list_sum_map_sub_one_eq_fin_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i]
  have hpos := AddCommGroup.one_le_invariantFactorDavenportBound G
  rw [AddCommGroup.enatAlgZeroSumConst_le_iff]
  intro g hg
  have hlt : ∑ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, (p ^ f i - 1) <
      AddCommGroup.invariantFactorDavenportBound G - 1 + 1 := by omega
  have hprod0 := prod_one_sub_single_eq_zero_of_charP (K := K) hp f hlt g
  rw [AddCommMonoid.isAlgZeroSumFree_iff_sub_single] at hg
  apply hg (fun _ ↦ ⟨1, one_ne_zero⟩)
  simp_rw [← AddMonoidAlgebra.one_def]; exact hprod0

/-- **Prime-power characteristic-$p$ finiteness**: for any prime $p$, finite additive abelian
$p$-group $G$, and field $K$ of characteristic $p$, $\widetilde{S}_K(G) < \infty$. -/
theorem enatAlgZeroSumConst_lt_top_of_charP {p : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G]
    [Finite G] (hG : IsAddPGroup p G) (K : Type*) [Field K] [CharP K p] :
    AddCommGroup.enatAlgZeroSumConst G K < ⊤ :=
  lt_of_le_of_lt (enatAlgZeroSumConst_le_invariantFactorDavenportBound_sub_one hp hG K)
    (ENat.natCast_lt_top _)

/-- **Exact prime-power characteristic-$p$ formula**: for any prime $p$, finite additive abelian
$p$-group $G$, and field $K$ of characteristic $p$, $S_K(G) = D^*(G) - 1$. -/
theorem algZeroSumConst_eq_invariantFactorDavenportBound_sub_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) (K : Type*) [Field K]
    [CharP K p] :
    AddCommGroup.algZeroSumConst G K = AddCommGroup.invariantFactorDavenportBound G - 1 := by
  have hup : AddCommGroup.algZeroSumConst G K ≤
      AddCommGroup.invariantFactorDavenportBound G - 1 := by
    rw [AddCommGroup.algZeroSumConst_def]
    exact ENat.toNat_le_of_le_natCast
      (enatAlgZeroSumConst_le_invariantFactorDavenportBound_sub_one hp hG K)
  have hne : AddCommGroup.enatAlgZeroSumConst G K ≠ ⊤ :=
    (enatAlgZeroSumConst_lt_top_of_charP hp hG K).ne
  have hlow := AddCommGroup.davenportConstant_le_algZeroSumConst_add_one hne
  rw [hG.davenportConstant_eq_invariantFactorDavenportBound hp] at hlow
  omega

/-- Prime-field finiteness specialization: $\widetilde{S}_{\mathbb{F}_p}(G) < \infty$. -/
theorem enatAlgZeroSumConst_zmod_lt_top {p : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G]
    [Finite G] (hG : IsAddPGroup p G) :
    AddCommGroup.enatAlgZeroSumConst G (ZMod p) < ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  exact hG.enatAlgZeroSumConst_lt_top_of_charP hp (ZMod p)

/-- Prime-field evaluation specialization: $S_{\mathbb{F}_p}(G) = D^*(G) - 1$. -/
theorem algZeroSumConst_zmod_eq_invariantFactorDavenportBound_sub_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    AddCommGroup.algZeroSumConst G (ZMod p) = AddCommGroup.invariantFactorDavenportBound G - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact hG.algZeroSumConst_eq_invariantFactorDavenportBound_sub_one hp (ZMod p)

end IsAddPGroup

/-! ### 6. Concrete separating witnesses -/

namespace AddCommGroup

/-- Infinite algebraic zero-sum witness: $\widetilde{S}_{\mathbb{F}_2}(\mathbb{Z}/3\mathbb{Z}) =
\infty$, showing the coprime roots-of-unity / matching-characteristic hypothesis in the
splitting-field and prime-characteristic bounds is essential. -/
theorem enatAlgZeroSumConst_zmod_three_zmod_two_eq_top :
    enatAlgZeroSumConst (ZMod 3) (ZMod 2) = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  refine le_enatAlgZeroSumConst_of_isAlgZeroSumFree (g := fun _ : Fin n ↦ (1 : ZMod 3)) ?_
  intro a
  let s0 : AddMonoidAlgebra (ZMod 2) (ZMod 3) := 1
  let s1 : AddMonoidAlgebra (ZMod 2) (ZMod 3) := AddMonoidAlgebra.single 1 1
  let s2 : AddMonoidAlgebra (ZMod 2) (ZMod 3) := AddMonoidAlgebra.single 2 1
  let u : AddMonoidAlgebra (ZMod 2) (ZMod 3) := s1 - s0
  have ha1 : ∀ i : Fin n, (a i).val = 1 := fun i ↦ by
    have hx : (a i).val ≠ 0 := (a i).property; generalize (a i).val = x at hx ⊢
    fin_cases x <;> [exact absurd rfl hx; rfl]
  rw [show (∏ i : Fin n, (AddMonoidAlgebra.single (1 : ZMod 3) (1 : ZMod 2) -
      AddMonoidAlgebra.single (0 : ZMod 3) (a i).val)) = u ^ n by
    simp [u, s0, s1, AddMonoidAlgebra.one_def, ha1]]
  have hs11 : s1 * s1 = s2 := by
    simp only [s1, s2, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [show (1 + 1 : ZMod 3) = 2 by decide]
  have hs12 : s1 * s2 = s0 := by
    simp only [s1, s2, s0, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
    rw [show (1 + 2 : ZMod 3) = 0 by decide]
  have hs22 : s2 * s2 = s1 := by
    simp only [s1, s2, AddMonoidAlgebra.single_mul_single, one_mul]
    rw [show (2 + 2 : ZMod 3) = 1 by decide]
  have hchar : ∀ x : AddMonoidAlgebra (ZMod 2) (ZMod 3), x + x = 0 := fun x ↦ by
    ext k; simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hu1 : u = s1 + s0 := by
    change s1 - s0 = s1 + s0; rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (hchar s0)]
  have hu2 : u ^ 2 = s2 + s0 := by
    calc u ^ 2 = (s1 + s0) * (s1 + s0) := by rw [hu1, sq]
      _ = s1 * s1 + (s1 + s1) + s0 := by simp only [s0]; ring
      _ = s2 + s0 := by rw [hs11, hchar, add_zero]
  have hu3 : u ^ 3 = s2 + s1 := by
    calc u ^ 3 = (s2 + s0) * (s1 + s0) := by rw [pow_succ, hu2, hu1]
      _ = s1 * s2 + (s2 + s1) + s0 := by simp only [s0]; ring
      _ = (s0 + s0) + (s2 + s1) := by rw [hs12]; ring
      _ = s2 + s1 := by rw [hchar, zero_add]
  have hu4 : u ^ 4 = u := by
    calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ = (s2 + s0) * (s2 + s0) := by rw [hu2]
      _ = s2 * s2 + (s2 + s2) + s0 := by simp only [s0]; ring
      _ = u := by rw [hs22, hchar, add_zero, hu1]
  suffices hpow : ∀ m : ℕ, u ^ m ≠ 0 from hpow n
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · intro h0; have hc := congrArg (fun x : AddMonoidAlgebra (ZMod 2) (ZMod 3) ↦ x.coeff 0) h0
      simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hc
    · rw [pow_one, hu1]; intro h0
      have hc := congrArg (fun x : AddMonoidAlgebra (ZMod 2) (ZMod 3) ↦ x.coeff 0) h0
      simp [s0, s1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hc
    · rw [hu2]; intro h0
      have hc := congrArg (fun x : AddMonoidAlgebra (ZMod 2) (ZMod 3) ↦ x.coeff 0) h0
      simp only [s0, s2, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_single, add_apply, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hc
      rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add] at hc
      exact one_ne_zero hc
    · rw [hu3]; intro h0
      have hc := congrArg (fun x : AddMonoidAlgebra (ZMod 2) (ZMod 3) ↦ x.coeff 1) h0
      simp only [s1, s2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
        add_apply, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
      rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add] at hc
      exact one_ne_zero hc
    · rw [show u ^ (k + 4) = u ^ k * u ^ 4 by ring, hu4, show u ^ k * u = u ^ (k + 1) by ring]
      exact ih (k + 1) (by omega)

/-- Complex cyclic evaluation witness: $S_{\mathbb{C}}(\mathbb{Z}/4\mathbb{Z}) = 3$. -/
theorem algZeroSumConst_zmod_four_complex : algZeroSumConst (ZMod 4) ℂ = 3 := by
  have hexp : AddMonoid.exponent (ZMod 4) = 4 := ZMod.exponent 4
  have hroots : HasEnoughRootsOfUnity ℂ (AddMonoid.exponent (ZMod 4)) := by
    rw [hexp]; exact ⟨⟨Complex.I, Complex.isPrimitiveRoot_I⟩, rootsOfUnity.isCyclic ℂ 4⟩
  simpa using IsAddCyclic.algZeroSumConst_eq_card_sub_one (ZMod 4) ℂ

end AddCommGroup

end
