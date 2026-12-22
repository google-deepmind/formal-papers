module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Resolution
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.RingTheory.KoszulComplex.Basis
public import TauCeti.RingTheory.KoszulComplex.Regular

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Weighted Exterior-Power Gradings and Graded Koszul Resolutions

Let `A` be a commutative `k`-algebra equipped with an internal `ℤ`-grading `𝒜 : ℤ → Submodule k A`
(`[GradedAlgebra 𝒜]`), and let `d : Fin n → ℤ` be a tuple of integer weights. This module equips
the exterior powers `⋀[A]^p (Fin n → A)` with their canonical weighted internal `ℤ`-grading,
establishes degree-zero homogeneity of the Koszul differentials and quotient augmentation attached
to homogeneous elements `x i ∈ 𝒜 (d i)`, constructs the graded projective Koszul resolution of a
homogeneous weakly regular sequence together with its projective-dimension bound, minimality, and
`0`-linearity criteria, and specializes the theory to the standard `ℤ`-graded polynomial algebra
`MvPolynomial (Fin n) k`.

## Main declarations

* `TauCeti.koszulSubsetDeg`: internal degree `∑ i ∈ s.val, d i` of the exterior-power basis vector
  indexed by `s : Set.powersetCard (Fin n) p`.
* `TauCeti.koszulExteriorFreeEquiv`: canonical `A`-linear equivalence identifying
  `⋀[A]^p (Fin n → A)` with `DirectSum (Set.powersetCard (Fin n) p) (fun _ ↦ A)` via coordinates
  in `(Pi.basisFun A (Fin n)).exteriorPower p`.
* `TauCeti.koszulExteriorGrading`, `TauCeti.koszulExteriorObj`, `TauCeti.koszulExteriorIsoFree`:
  the weighted internal `ℤ`-grading on `⋀[A]^p (Fin n → A)`, its bundled object in
  `GradedModuleCat 𝒜`, and its graded isomorphism with
  `GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p))`.
* `TauCeti.koszulQuotientGrading`, `TauCeti.koszulQuotientObj`: the canonical quotient internal
  `ℤ`-grading and `GradedModuleCat 𝒜` object on `A ⧸ Ideal.span (Set.range x)` for homogeneous
  generators `x i ∈ 𝒜 (d i)`.
* `TauCeti.koszulAugmentation`, `TauCeti.isHomogeneous_koszulDifferential`,
  `TauCeti.isHomogeneous_koszulAugmentation`,
  `TauCeti.exact_koszulDifferential_koszulAugmentation`: the Koszul augmentation
  `⋀[A]^0 (Fin n → A) →ₗ[A] A ⧸ Ideal.span (Set.range x)`, its surjectivity and exactness with
  `koszulDifferential _ 0`, and degree-zero homogeneity of all differentials and the augmentation.
* `TauCeti.gradedKoszulResolution`, `TauCeti.subsingleton_koszulExterior_of_lt`,
  `TauCeti.hasProjectiveDimensionLT_koszulQuotient`,
  `TauCeti.isMinimal_gradedKoszulResolution_of_pos`,
  `TauCeti.isLinear_gradedKoszulResolution_of_eq_one`,
  `TauCeti.not_isLinear_gradedKoszulResolution_of_two`,
  `TauCeti.exists_isMinimal_not_isLinear_gradedKoszulResolution_mvPolynomial_rat`: graded
  projective Koszul resolution of a homogeneous weakly regular sequence, vanishing of exterior
  terms for `n < p`, ungraded projective dimension bound `< n + 1`, minimality for positive
  weights, `0`-linearity for unit weights, and non-linearity for degree-`2` weights.
* `TauCeti.mvPolynomialIntegerGrade`, `TauCeti.mvPolynomialIntegerGradedAlgebra`,
  `TauCeti.isWeaklyRegular_mvPolynomial_X`, `TauCeti.mvPolynomialQuotientVarsAlgEquiv`,
  `TauCeti.mvPolynomialKoszulResolution`, `TauCeti.isLinear_mvPolynomialKoszulResolution`,
  `TauCeti.isMinimal_mvPolynomialKoszulResolution`,
  `TauCeti.hasProjectiveDimensionLT_mvPolynomialQuotientVars`: minimal `0`-linear graded free
  Koszul resolution of `MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range MvPolynomial.X) ≃ₐ[k] k`
  over standard `ℤ`-graded `MvPolynomial (Fin n) k` with `p`-th term of rank `n.choose p`
  generated in degree `p` and projective dimension `< n + 1`.
-/

public section

open CategoryTheory
open scoped BigOperators DirectSum

universe uk uA

namespace TauCeti

/-! ### 1. Weighted Exterior-Power Grading and Homogeneous Ideal Quotient -/

section SubsetDegree

variable {n : ℕ} (d : Fin n → ℤ)

/-- For a tuple of integer weights `d : Fin n → ℤ` and a `p`-element subset
`s : Set.powersetCard (Fin n) p`, `koszulSubsetDeg d s` is the total weight `∑ i ∈ s.val, d i`
assigned to the corresponding exterior-power basis element `e_{i₁} ∧ ⋯ ∧ e_{i_p}`. -/
def koszulSubsetDeg {p : ℕ} (s : Set.powersetCard (Fin n) p) : ℤ :=
  ∑ i ∈ s.val, d i

/-- Evaluation of `TauCeti.koszulSubsetDeg d s` as the sum of weights over `s.val`. -/
@[simp, grind =]
theorem koszulSubsetDeg_apply {p : ℕ} (s : Set.powersetCard (Fin n) p) :
    koszulSubsetDeg d s = ∑ i ∈ s.val, d i := (rfl)

/-- For `p = 0`, the unique `0`-element subset has total weight `0`. -/
theorem koszulSubsetDeg_zero (s : Set.powersetCard (Fin n) 0) : koszulSubsetDeg d s = 0 := by
  rw [koszulSubsetDeg_apply, Finset.card_eq_zero.mp s.prop, Finset.sum_empty]

/-- When every weight equals a constant `c : ℤ`, every `p`-subset has total weight `p • c`. -/
theorem koszulSubsetDeg_const {p : ℕ} (c : ℤ) (s : Set.powersetCard (Fin n) p) :
    koszulSubsetDeg (fun _ : Fin n ↦ c) s = p • c := by
  rw [koszulSubsetDeg_apply, Finset.sum_const, Set.powersetCard.card_eq]

/-- Removing a member `i ∈ s.val` splits `koszulSubsetDeg d s` into `d i` plus the subset degree
of `s.val.erase i`. -/
theorem koszulSubsetDeg_eq_add_erase {p : ℕ} (s : Set.powersetCard (Fin n) (p + 1))
    {i : Fin n} (hi : i ∈ s.val) :
    koszulSubsetDeg d s =
      d i + koszulSubsetDeg d (Set.powersetCard.ofCard (n := p) (s := s.val.erase i)
        (by simp [Finset.card_erase_of_mem hi, Set.powersetCard.card_eq])) := by
  rw [koszulSubsetDeg_apply, koszulSubsetDeg_apply, Set.powersetCard.val_ofCard,
    ← Finset.add_sum_erase _ _ hi]

end SubsetDegree

section ExteriorFreeEquiv

/-- The canonical `A`-linear equivalence identifying the `p`-th exterior power
`⋀[A]^p (Fin n → A)` with the direct sum `DirectSum (Set.powersetCard (Fin n) p) (fun _ ↦ A)` via
coordinates in the exterior-power basis `(Pi.basisFun A (Fin n)).exteriorPower p`. -/
noncomputable def koszulExteriorFreeEquiv (A : Type uA) [CommRing A] (n p : ℕ) :
    ⋀[A]^p (Fin n → A) ≃ₗ[A] DirectSum (Set.powersetCard (Fin n) p) (fun _ ↦ A) :=
  ((Pi.basisFun A (Fin n)).exteriorPower p).repr ≪≫ₗ
    finsuppLEquivDirectSum A A (Set.powersetCard (Fin n) p)

/-- Definitional factorization of `TauCeti.koszulExteriorFreeEquiv` through exterior-basis
coordinates and `finsuppLEquivDirectSum`. -/
theorem koszulExteriorFreeEquiv_def (A : Type uA) [CommRing A] (n p : ℕ) :
    koszulExteriorFreeEquiv A n p =
      (((Pi.basisFun A (Fin n)).exteriorPower p).repr ≪≫ₗ
        finsuppLEquivDirectSum A A (Set.powersetCard (Fin n) p)) := (rfl)

/-- Evaluating `koszulExteriorFreeEquiv A n p z` at `s` extracts the `s`-th exterior-basis
coordinate of `z`. -/
@[simp, grind =]
theorem koszulExteriorFreeEquiv_apply (A : Type uA) [CommRing A] (n p : ℕ)
    (z : ⋀[A]^p (Fin n → A)) (s : Set.powersetCard (Fin n) p) :
    koszulExteriorFreeEquiv A n p z s = ((Pi.basisFun A (Fin n)).exteriorPower p).repr z s := (rfl)

/-- `koszulExteriorFreeEquiv` maps the `s`-th exterior-power basis vector to the `s`-th unit
direct-sum generator `DirectSum.lof A _ _ s 1`. -/
theorem koszulExteriorFreeEquiv_basis (A : Type uA) [CommRing A] (n p : ℕ)
    (s : Set.powersetCard (Fin n) p) :
    koszulExteriorFreeEquiv A n p (((Pi.basisFun A (Fin n)).exteriorPower p) s) =
      DirectSum.lof A (Set.powersetCard (Fin n) p) (fun _ ↦ A) s 1 := by
  rw [koszulExteriorFreeEquiv_def, LinearEquiv.trans_apply, Module.Basis.repr_self,
    finsuppLEquivDirectSum_single]

/-- The inverse of `koszulExteriorFreeEquiv` sends `DirectSum.lof A _ _ s a` to `a` times the
`s`-th exterior-power basis vector. -/
@[simp, grind =]
theorem koszulExteriorFreeEquiv_symm_lof (A : Type uA) [CommRing A] (n p : ℕ)
    (s : Set.powersetCard (Fin n) p) (a : A) :
    (koszulExteriorFreeEquiv A n p).symm
        (DirectSum.lof A (Set.powersetCard (Fin n) p) (fun _ ↦ A) s a) =
      a • ((Pi.basisFun A (Fin n)).exteriorPower p) s := by
  rw [koszulExteriorFreeEquiv_def, LinearEquiv.symm_trans_apply, finsuppLEquivDirectSum_symm_lof,
    Module.Basis.repr_symm_apply, Finsupp.linearCombination_single]

/-- The index set `Set.powersetCard (Fin n) p` has cardinality `n.choose p`. -/
theorem fintype_card_powersetCard_fin (n p : ℕ) :
    Fintype.card (Set.powersetCard (Fin n) p) = n.choose p := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem isEmpty_powersetCard_fin_of_lt {n p : ℕ} (h : n < p) :
    IsEmpty (Set.powersetCard (Fin n) p) := by
  refine ⟨fun s ↦ ?_⟩
  have hle : s.val.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s.val
  rw [Set.powersetCard.card_eq, Fintype.card_fin] at hle
  omega

/-- For `n < p`, the exterior power `⋀[A]^p (Fin n → A)` is a subsingleton (`0`-module) over any
commutative ring `A`. -/
theorem subsingleton_koszulExterior_of_lt (A : Type uA) [CommRing A] {n p : ℕ} (h : n < p) :
    Subsingleton (⋀[A]^p (Fin n → A)) := by
  have : IsEmpty (Set.powersetCard (Fin n) p) := isEmpty_powersetCard_fin_of_lt h
  exact ((Pi.basisFun A (Fin n)).exteriorPower p).repr.toEquiv.subsingleton

end ExteriorFreeEquiv

section ExteriorAndQuotientGrading

variable {k : Type uk} {A : Type uA} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
variable {n : ℕ} (d : Fin n → ℤ)

/-- The weighted internal `ℤ`-grading on `⋀[A]^p (Fin n → A)` for weights `d : Fin n → ℤ`,
transported from the graded free module `GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p))`
along `koszulExteriorFreeEquiv A n p`. -/
noncomputable def koszulExteriorGrading (p : ℕ) :
    InternalGrading k (⋀[A]^p (Fin n → A)) ℤ :=
  (GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p))).grading.map
    ((koszulExteriorFreeEquiv A n p).symm.restrictScalars k)

/-- Definitional formula for `TauCeti.koszulExteriorGrading` via `InternalGrading.map`. -/
theorem koszulExteriorGrading_def (p : ℕ) :
    koszulExteriorGrading 𝒜 d p =
      (GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p))).grading.map
        ((koszulExteriorFreeEquiv A n p).symm.restrictScalars k) := (rfl)

/-- An element `z : ⋀[A]^p (Fin n → A)` lies in internal degree `q` of `koszulExteriorGrading 𝒜 d p`
if and only if every exterior-basis coordinate `repr z s` belongs to
`𝒜 (q - koszulSubsetDeg d s)`. -/
@[grind =]
theorem mem_koszulExteriorGrading_piece_iff {p : ℕ} {q : ℤ} {z : ⋀[A]^p (Fin n → A)} :
    z ∈ (koszulExteriorGrading 𝒜 d p).piece q ↔
      ∀ s : Set.powersetCard (Fin n) p,
        ((Pi.basisFun A (Fin n)).exteriorPower p).repr z s ∈ 𝒜 (q - koszulSubsetDeg d s) := by
  rw [koszulExteriorGrading_def, InternalGrading.mem_map_piece_iff]
  have hsymm : ((koszulExteriorFreeEquiv A n p).symm.restrictScalars k).symm z =
      koszulExteriorFreeEquiv A n p z := (rfl)
  rw [hsymm, GradedModuleCat.mem_free_piece_iff]
  rfl

/-- Each exterior-power basis element `e_{i₁} ∧ ⋯ ∧ e_{i_p}` indexed by `s` is homogeneous of
internal degree `koszulSubsetDeg d s = ∑ i ∈ s.val, d i`. -/
theorem basis_mem_koszulExteriorGrading_piece (p : ℕ) (s : Set.powersetCard (Fin n) p) :
    ((Pi.basisFun A (Fin n)).exteriorPower p) s ∈
      (koszulExteriorGrading 𝒜 d p).piece (koszulSubsetDeg d s) := by
  rw [mem_koszulExteriorGrading_piece_iff]
  intro t
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with hst
  · subst hst
    simpa only [sub_self] using SetLike.one_mem_graded 𝒜
  · exact Submodule.zero_mem _

/-- Scalar multiplication by `A` is compatible with the weighted internal `ℤ`-grading on
`⋀[A]^p (Fin n → A)`. -/
instance instGradedSMulKoszulExteriorGrading (p : ℕ) :
    SetLike.GradedSMul 𝒜 (koszulExteriorGrading 𝒜 d p).piece where
  smul_mem {i q} a z ha hz := by
    rw [mem_koszulExteriorGrading_piece_iff] at hz ⊢
    intro s
    rw [map_smul, smul_apply, smul_eq_mul, vadd_eq_add, add_sub_assoc]
    exact SetLike.mul_mem_graded ha (hz s)

/-- `⋀[A]^p (Fin n → A)` equipped with `koszulExteriorGrading 𝒜 d p` as an object of
`GradedModuleCat 𝒜`. -/
noncomputable abbrev koszulExteriorObj (p : ℕ) : GradedModuleCat.{uA} 𝒜 where
  carrier := ⋀[A]^p (Fin n → A)
  grading := koszulExteriorGrading 𝒜 d p

/-- The graded isomorphism in `GradedModuleCat 𝒜` identifying `koszulExteriorObj 𝒜 d p` with the
graded free module `GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p))`
(`⨁_{|S|=p} A(-∑_{i∈S} d_i)`). -/
noncomputable def koszulExteriorIsoFree (p : ℕ) :
    koszulExteriorObj 𝒜 d p ≅ GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p)) :=
  GradedModuleCat.isoMk (koszulExteriorFreeEquiv A n p) fun q z ↦ by
    rw [GradedModuleCat.mem_free_piece_iff, mem_koszulExteriorGrading_piece_iff]
    rfl

/-- Applying the forward morphism of `koszulExteriorIsoFree 𝒜 d p` evaluates
`koszulExteriorFreeEquiv A n p`. -/
@[simp]
theorem koszulExteriorIsoFree_hom_apply (p : ℕ) (z : ⋀[A]^p (Fin n → A)) :
    (koszulExteriorIsoFree 𝒜 d p).hom.hom z = koszulExteriorFreeEquiv A n p z := (rfl)

/-- Applying the inverse morphism of `koszulExteriorIsoFree 𝒜 d p` evaluates
`(koszulExteriorFreeEquiv A n p).symm`. -/
@[simp]
theorem koszulExteriorIsoFree_inv_apply (p : ℕ)
    (w : GradedModuleCat.free 𝒜 (koszulSubsetDeg d (p := p))) :
    (koszulExteriorIsoFree 𝒜 d p).inv.hom w = (koszulExteriorFreeEquiv A n p).symm w := (rfl)

/-- Under `koszulExteriorFreeEquiv`, the `s`-th exterior-power basis vector corresponds to the
`s`-th homogeneous generator `GradedModuleCat.freeGenerator s`. -/
theorem koszulExteriorFreeEquiv_eq_freeGenerator (p : ℕ) (s : Set.powersetCard (Fin n) p) :
    koszulExteriorFreeEquiv A n p (((Pi.basisFun A (Fin n)).exteriorPower p) s) =
      GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := koszulSubsetDeg d (p := p)) s := by
  rw [koszulExteriorFreeEquiv_basis, GradedModuleCat.freeGenerator_eq_lof (𝒜 := 𝒜)]

/-- The inverse `(koszulExteriorFreeEquiv A n p).symm` sends `GradedModuleCat.freeGenerator s` to
the `s`-th exterior-power basis vector. -/
@[simp]
theorem koszulExteriorFreeEquiv_symm_freeGenerator (p : ℕ) (s : Set.powersetCard (Fin n) p) :
    (koszulExteriorFreeEquiv A n p).symm
        (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := koszulSubsetDeg d (p := p)) s) =
      ((Pi.basisFun A (Fin n)).exteriorPower p) s := by
  apply (koszulExteriorFreeEquiv A n p).injective
  rw [LinearEquiv.apply_symm_apply, koszulExteriorFreeEquiv_eq_freeGenerator 𝒜 d p s]

/-- When each `x i` is homogeneous of degree `d i`, the ideal `Ideal.span (Set.range x)` is a
homogeneous submodule for `(InternalGrading.ofDecomposition 𝒜).piece`. -/
theorem isHomogeneous_koszulSpan (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) :
    DirectSum.SetLike.IsHomogeneous (InternalGrading.ofDecomposition 𝒜).piece
      (Ideal.span (Set.range x)) := by
  have hI : (Ideal.span (Set.range x)).IsHomogeneous 𝒜 := by
    refine Ideal.homogeneous_span 𝒜 (Set.range x) ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨d i, hx_deg i⟩
  exact (InternalGrading.isHomogeneous_ofDecomposition_piece_iff 𝒜
    ((Ideal.span (Set.range x)).restrictScalars k)).2 hI

/-- The canonical quotient internal `ℤ`-grading on `A ⧸ Ideal.span (Set.range x)` when
`∀ i, x i ∈ 𝒜 (d i)`. -/
noncomputable def koszulQuotientGrading (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) :
    InternalGrading k (A ⧸ Ideal.span (Set.range x)) ℤ :=
  (InternalGrading.ofDecomposition 𝒜).quotient (Ideal.span (Set.range x))
    (isHomogeneous_koszulSpan 𝒜 d x hx_deg)

/-- Definitional formula for `TauCeti.koszulQuotientGrading` via `InternalGrading.quotient`. -/
theorem koszulQuotientGrading_def (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) :
    koszulQuotientGrading 𝒜 d x hx_deg =
      (InternalGrading.ofDecomposition 𝒜).quotient (Ideal.span (Set.range x))
        (isHomogeneous_koszulSpan 𝒜 d x hx_deg) := (rfl)

/-- A residue class in `A ⧸ Ideal.span (Set.range x)` has degree `q` in `koszulQuotientGrading`
if and only if it is represented by an element of `𝒜 q`. -/
@[grind =]
theorem mem_koszulQuotientGrading_piece_iff (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    {q : ℤ} {y : A ⧸ Ideal.span (Set.range x)} :
    y ∈ (koszulQuotientGrading 𝒜 d x hx_deg).piece q ↔
      ∃ a ∈ 𝒜 q, Ideal.Quotient.mk (Ideal.span (Set.range x)) a = y := by
  rw [koszulQuotientGrading_def, InternalGrading.mem_quotient_piece_iff,
    InternalGrading.ofDecomposition_piece]
  rfl

/-- Scalar multiplication by `A` is compatible with the quotient internal `ℤ`-grading on
`A ⧸ Ideal.span (Set.range x)`. -/
instance instGradedSMulKoszulQuotientGrading (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) :
    SetLike.GradedSMul 𝒜 (koszulQuotientGrading 𝒜 d x hx_deg).piece where
  smul_mem {i q} a y ha hy := by
    rw [mem_koszulQuotientGrading_piece_iff] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, rfl⟩

/-- `A ⧸ Ideal.span (Set.range x)` equipped with `koszulQuotientGrading 𝒜 d x hx_deg` as an object
of `GradedModuleCat 𝒜`. -/
noncomputable abbrev koszulQuotientObj (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) :
    GradedModuleCat.{uA} 𝒜 where
  carrier := A ⧸ Ideal.span (Set.range x)
  grading := koszulQuotientGrading 𝒜 d x hx_deg

end ExteriorAndQuotientGrading

/-! ### 2. Koszul Augmentation and Degree-Zero Homogeneity -/

section Augmentation

variable {A : Type uA} [CommRing A] {n : ℕ} (x : Fin n → A)

/-- The Koszul augmentation `⋀[A]^0 (Fin n → A) →ₗ[A] A ⧸ Ideal.span (Set.range x)` sending a
degree-`0` exterior element to the residue class of its scalar value under
`exteriorPower.zeroEquiv`. -/
noncomputable def koszulAugmentation :
    ⋀[A]^0 (Fin n → A) →ₗ[A] A ⧸ Ideal.span (Set.range x) :=
  (Ideal.Quotient.mkₐ A (Ideal.span (Set.range x))).toLinearMap ∘ₗ
    (exteriorPower.zeroEquiv A (Fin n → A)).toLinearMap

/-- Definitional factorization of `TauCeti.koszulAugmentation` through `exteriorPower.zeroEquiv`
and the quotient map. -/
theorem koszulAugmentation_def :
    koszulAugmentation x =
      (Ideal.Quotient.mkₐ A (Ideal.span (Set.range x))).toLinearMap ∘ₗ
        (exteriorPower.zeroEquiv A (Fin n → A)).toLinearMap := (rfl)

/-- Applying `koszulAugmentation x` sends `z` to the residue class of `exteriorPower.zeroEquiv z`.
-/
@[simp, grind =]
theorem koszulAugmentation_apply (z : ⋀[A]^0 (Fin n → A)) :
    koszulAugmentation x z =
      Ideal.Quotient.mk (Ideal.span (Set.range x)) (exteriorPower.zeroEquiv A (Fin n → A) z) :=
  (rfl)

/-- The Koszul augmentation `koszulAugmentation x` onto `A ⧸ Ideal.span (Set.range x)` is
surjective. -/
theorem koszulAugmentation_surjective : Function.Surjective (koszulAugmentation x) :=
  (Ideal.Quotient.mkₐ_surjective A _).comp (exteriorPower.zeroEquiv A (Fin n → A)).surjective

/-- The Koszul differential `d_0 : ⋀[A]^1 (Fin n → A) →ₗ[A] ⋀[A]^0 (Fin n → A)` and the
augmentation `koszulAugmentation x` form an exact pair at `⋀[A]^0 (Fin n → A)` for any sequence
`x : Fin n → A`. -/
theorem exact_koszulDifferential_koszulAugmentation :
    Function.Exact (koszulDifferential (Fintype.linearCombination A x) 0)
      (koszulAugmentation x) := by
  rw [LinearMap.exact_iff]
  have hker : LinearMap.ker (koszulAugmentation x) =
      Submodule.comap (exteriorPower.zeroEquiv A (Fin n → A)).toLinearMap
        (LinearMap.range (Fintype.linearCombination A x)) := by
    rw [Fintype.range_linearCombination]
    ext z
    rw [LinearMap.mem_ker, koszulAugmentation_apply, Ideal.Quotient.eq_zero_iff_mem,
      Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
  rw [hker, ← map_zeroEquiv_range_koszulDifferential_zero (Fintype.linearCombination A x),
    Submodule.comap_map_eq_of_injective (exteriorPower.zeroEquiv A (Fin n → A)).injective]

end Augmentation

section Homogeneity

variable {k : Type uk} {A : Type uA} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
variable {n : ℕ} (d : Fin n → ℤ)

/-- When `x i ∈ 𝒜 (d i)` for every `i`, the Koszul differential
`koszulDifferential (Fintype.linearCombination A x) p` is homogeneous of internal degree `0` from
`koszulExteriorGrading 𝒜 d (p + 1)` to `koszulExteriorGrading 𝒜 d p`. -/
theorem isHomogeneous_koszulDifferential (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) (p : ℕ) :
    LinearMap.IsHomogeneous (koszulDifferential (Fintype.linearCombination A x) p)
      (koszulExteriorGrading 𝒜 d (p + 1)).piece
      (koszulExteriorGrading 𝒜 d p).piece 0 := by
  let b := Pi.basisFun A (Fin n)
  refine LinearMap.isHomogeneous_def.2 fun q z hz ↦ ?_
  rw [add_zero, ← (b.exteriorPower (p + 1)).sum_repr z, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [map_smul, b.koszulDifferential_eq_sum _ p, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases his : i ∈ s.val
  · rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem his]
    have hφ : Fintype.linearCombination A x (b i) = x i := by simp [b]
    rw [hφ]
    have hcoeff : (b.exteriorPower (p + 1)).repr z s ∈ 𝒜 (q - koszulSubsetDeg d s) :=
      (mem_koszulExteriorGrading_piece_iff 𝒜 d).1 hz s
    let t : Set.powersetCard (Fin n) p := Set.powersetCard.eraseOfMem s his
    have ht_mem : (b.exteriorPower p) t ∈
        (koszulExteriorGrading 𝒜 d p).piece (koszulSubsetDeg d t) :=
      basis_mem_koszulExteriorGrading_piece 𝒜 d p t
    have hdeg : (q - koszulSubsetDeg d s) + (d i + koszulSubsetDeg d t) = q := by
      have hs_sum : koszulSubsetDeg d s = d i + koszulSubsetDeg d t := by
        rw [koszulSubsetDeg_apply, koszulSubsetDeg_apply, Set.powersetCard.val_eraseOfMem,
          ← Finset.add_sum_erase _ _ his]
      omega
    rw [← smul_assoc, smul_eq_mul]
    have hprod : (b.exteriorPower (p + 1)).repr z s * x i ∈
        𝒜 ((q - koszulSubsetDeg d s) + d i) :=
      SetLike.mul_mem_graded hcoeff (hx_deg i)
    have hsign : ExteriorAlgebra.basisEraseSign i s.val • (b.exteriorPower p) t ∈
        (koszulExteriorGrading 𝒜 d p).piece (koszulSubsetDeg d t) :=
      zsmul_mem ht_mem _
    have hsmul := SetLike.GradedSMul.smul_mem hprod hsign
    rwa [vadd_eq_add, add_assoc, hdeg] at hsmul
  · rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem his, smul_zero, smul_zero]
    exact Submodule.zero_mem _

/-- When `x i ∈ 𝒜 (d i)` for every `i`, the Koszul augmentation `koszulAugmentation x` is
homogeneous of internal degree `0` from `koszulExteriorGrading 𝒜 d 0` to
`koszulQuotientGrading 𝒜 d x hx_deg`. -/
theorem isHomogeneous_koszulAugmentation (x : Fin n → A) (hx_deg : ∀ i, x i ∈ 𝒜 (d i)) :
    LinearMap.IsHomogeneous (koszulAugmentation x)
      (koszulExteriorGrading 𝒜 d 0).piece
      (koszulQuotientGrading 𝒜 d x hx_deg).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q z hz ↦ ?_
  rw [add_zero, mem_koszulQuotientGrading_piece_iff]
  let s0 : Set.powersetCard (Fin n) 0 := ⟨∅, Finset.card_empty⟩
  have hz0 : ((Pi.basisFun A (Fin n)).exteriorPower 0).repr z s0 ∈ 𝒜 q := by
    have h := (mem_koszulExteriorGrading_piece_iff 𝒜 d).1 hz s0
    rwa [koszulSubsetDeg_zero, sub_zero] at h
  have huniq : ∀ t : Set.powersetCard (Fin n) 0, t = s0 := fun t ↦
    Subtype.ext (Finset.card_eq_zero.mp t.prop)
  have hb0 : exteriorPower.zeroEquiv A (Fin n → A)
      (((Pi.basisFun A (Fin n)).exteriorPower 0) s0) = 1 := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    simp
  have hz_eq : exteriorPower.zeroEquiv A (Fin n → A) z =
      ((Pi.basisFun A (Fin n)).exteriorPower 0).repr z s0 := by
    conv_lhs => rw [← ((Pi.basisFun A (Fin n)).exteriorPower 0).sum_repr z]
    rw [map_sum, Finset.sum_eq_single s0]
    · rw [map_smul, hb0, smul_eq_mul, mul_one]
    · intro t _ hne
      exact absurd (huniq t) hne
    · intro hnot
      exact absurd (Finset.mem_univ s0) hnot
  refine ⟨exteriorPower.zeroEquiv A (Fin n → A) z, ?_, rfl⟩
  rwa [hz_eq]

end Homogeneity

/-! ### 3. Graded Koszul Resolution of a Homogeneous Weakly Regular Sequence -/

section GradedKoszulResolution

variable {k : Type uk} {A : Type uA} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
variable {n : ℕ} (d : Fin n → ℤ) (x : Fin n → A)

/-- For a homogeneous weakly regular sequence `x : Fin n → A` (`x i ∈ 𝒜 (d i)`), the Koszul
complex with weighted exterior-power gradings and quotient augmentation forms a
`GradedProjectiveResolution` of `A ⧸ Ideal.span (Set.range x)`. -/
noncomputable abbrev gradedKoszulResolution (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) :
    GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜 (koszulQuotientGrading 𝒜 d x hx_deg) where
  X p := ⋀[A]^p (Fin n → A)
  grading p := koszulExteriorGrading 𝒜 d p
  projective p := exteriorPower.instProjective p
  d p := koszulDifferential (Fintype.linearCombination A x) p
  «π» := koszulAugmentation x
  isHomogeneous_d p := isHomogeneous_koszulDifferential 𝒜 d x hx_deg p
  isHomogeneous_π := isHomogeneous_koszulAugmentation 𝒜 d x hx_deg
  surjective_π := koszulAugmentation_surjective x
  exact_d_π := exact_koszulDifferential_koszulAugmentation x
  exact_d_d p :=
    (koszulComplex.exactAt_succ_iff (Fintype.linearCombination A x) p).mp
      (koszulComplex.exactAt_of_isWeaklyRegular x hx_reg p)

/-- The `p`-th term carrier of `gradedKoszulResolution` is `⋀[A]^p (Fin n → A)`. -/
@[simp]
theorem gradedKoszulResolution_X (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) (p : ℕ) :
    (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).X p = ⋀[A]^p (Fin n → A) := (rfl)

/-- The `p`-th internal grading of `gradedKoszulResolution` is `koszulExteriorGrading 𝒜 d p`. -/
@[simp]
theorem gradedKoszulResolution_grading (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) (p : ℕ) :
    (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).grading p = koszulExteriorGrading 𝒜 d p := (rfl)

/-- The `p`-th differential of `gradedKoszulResolution` is the Koszul differential. -/
@[simp]
theorem gradedKoszulResolution_d (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) (p : ℕ) :
    (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).d p =
      koszulDifferential (Fintype.linearCombination A x) p := (rfl)

/-- The augmentation of `gradedKoszulResolution` is `koszulAugmentation x`. -/
@[simp]
theorem gradedKoszulResolution_π (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) :
    (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).π = koszulAugmentation x := (rfl)

/-- Above homological degree `n`, the terms of `gradedKoszulResolution` vanish (`Subsingleton`). -/
theorem subsingleton_gradedKoszulResolution_X_of_lt (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) {p : ℕ} (hp : n < p) :
    Subsingleton ((gradedKoszulResolution 𝒜 d x hx_deg hx_reg).X p) :=
  subsingleton_koszulExterior_of_lt A hp

/-- For a homogeneous weakly regular sequence `x : Fin n → A`, the ungraded quotient module
`A ⧸ Ideal.span (Set.range x)` has projective dimension `< n + 1` (i.e., `≤ n`). -/
theorem hasProjectiveDimensionLT_koszulQuotient (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)) :
    HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ Ideal.span (Set.range x))) (n + 1) :=
  (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).hasProjectiveDimensionLT
    (M := koszulQuotientObj 𝒜 d x hx_deg) (n + 1) fun p hp ↦
      subsingleton_koszulExterior_of_lt A (p := p) (Nat.lt_of_succ_le hp)

/-- **Minimality of the graded Koszul resolution**: when every generator weight is strictly
positive (`∀ i, 0 < d i`), every Koszul differential lands in `A₊ • ⊤`, so
`gradedKoszulResolution` is minimal (`IsMinimal`). -/
theorem isMinimal_gradedKoszulResolution_of_pos (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (hd_pos : ∀ i, 0 < d i) :
    (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).IsMinimal := by
  rw [GradedProjectiveResolution.isMinimal_iff]
  intro p z
  let b := Pi.basisFun A (Fin n)
  rw [gradedKoszulResolution_d, b.koszulDifferential_eq_sum _ p]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hφ : Fintype.linearCombination A x (b i) = x i := by simp [b]
  rw [hφ]
  have hxi : x i ∈ ⨆ (j : ℤ) (_ : 0 < j), 𝒜 j :=
    Submodule.mem_iSup_of_mem (d i) (Submodule.mem_iSup_of_mem (hd_pos i) (hx_deg i))
  exact Submodule.smul_mem_smul hxi Submodule.mem_top

/-- When every weight `d i` equals `1`, the `p`-th weighted exterior power
`koszulExteriorGrading 𝒜 d p` is generated over `A` in internal degree `p`. -/
theorem isGeneratedInDegree_koszulExteriorGrading_of_eq_one
    (hd_one : ∀ i, d i = 1) (p : ℕ) :
    (koszulExteriorGrading 𝒜 d p).IsGeneratedInDegree A p := by
  rw [koszulExteriorGrading_def, InternalGrading.isGeneratedInDegree_map_iff]
  refine InternalGrading.isGeneratedInDegree_directSum _ _ fun s ↦ ?_
  rw [InternalGrading.isGeneratedInDegree_shift_iff]
  have hs_deg : koszulSubsetDeg d s = (p : ℤ) := by
    simp [koszulSubsetDeg_apply, hd_one, Set.powersetCard.card_eq]
  rw [hs_deg, add_neg_cancel, InternalGrading.isGeneratedInDegree_iff]
  intro a
  have ha : a = a • (1 : A) := (mul_one a).symm
  rw [ha]
  refine Submodule.smul_mem _ a (Submodule.subset_span ?_)
  rw [InternalGrading.ofDecomposition_piece]
  exact SetLike.one_mem_graded 𝒜

/-- **Linearity of the graded Koszul resolution**: when every generator has degree `1`
(`∀ i, d i = 1`), `gradedKoszulResolution` is `0`-linear (`IsLinear`). -/
theorem isLinear_gradedKoszulResolution_of_eq_one (hx_deg : ∀ i, x i ∈ 𝒜 (d i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (hd_one : ∀ i, d i = 1) :
    (gradedKoszulResolution 𝒜 d x hx_deg hx_reg).IsLinear :=
  GradedProjectiveResolution.isLinear_iff.mpr fun p ↦
    isGeneratedInDegree_koszulExteriorGrading_of_eq_one 𝒜 d hd_one p

/-- Over a nontrivial nonnegatively graded algebra `A`, if the first generator weight satisfies
`d 0 = 2`, then `koszulExteriorGrading 𝒜 d 1` is not generated in internal degree `1`. -/
theorem not_isGeneratedInDegree_koszulExteriorGrading_one_of_two [Nontrivial A]
    (h𝒜 : ∀ q < 0, 𝒜 q = ⊥) {m : ℕ} (d' : Fin (m + 1) → ℤ) (hd0 : d' 0 = 2) :
    ¬ (koszulExteriorGrading 𝒜 d' 1).IsGeneratedInDegree A 1 := by
  intro hgen
  let s0 : Set.powersetCard (Fin (m + 1)) 1 := ⟨{0}, Finset.card_singleton 0⟩
  have hs0_deg : koszulSubsetDeg d' s0 = 2 := by
    simp [koszulSubsetDeg_apply, s0, hd0]
  have hspan := (InternalGrading.isGeneratedInDegree_iff _ _).mp hgen
    (((Pi.basisFun A (Fin (m + 1))).exteriorPower 1) s0)
  have hcoord0 : ∀ z ∈ Submodule.span A ((koszulExteriorGrading 𝒜 d' 1).piece 1 : Set _),
      ((Pi.basisFun A (Fin (m + 1))).exteriorPower 1).repr z s0 = 0 := by
    intro z hz
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv])
      (fun a u _ hu ↦ by simp [hu]) hz
    have hy0 := (mem_koszulExteriorGrading_piece_iff 𝒜 d').mp hy s0
    rw [hs0_deg, show (1 : ℤ) - 2 = -1 by omega, h𝒜 (-1) (by omega), Submodule.mem_bot] at hy0
    exact hy0
  have h1 := hcoord0 _ hspan
  rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- Over a nontrivial nonnegatively graded algebra `A`, if `n = m + 1` and `d 0 = 2`, the graded
Koszul resolution is not `0`-linear (`¬ IsLinear`). -/
theorem not_isLinear_gradedKoszulResolution_of_two [Nontrivial A]
    (h𝒜 : ∀ q < 0, 𝒜 q = ⊥) {m : ℕ} (d' : Fin (m + 1) → ℤ) (x' : Fin (m + 1) → A)
    (hx_deg : ∀ i, x' i ∈ 𝒜 (d' i))
    (hx_reg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x'))
    (hd0 : d' 0 = 2) :
    ¬ (gradedKoszulResolution 𝒜 d' x' hx_deg hx_reg).IsLinear := by
  intro hlin
  exact not_isGeneratedInDegree_koszulExteriorGrading_one_of_two 𝒜 h𝒜 d' hd0
    (GradedProjectiveResolution.isLinear_iff.mp hlin 1)

end GradedKoszulResolution

/-! ### 4. Standard `ℤ`-Graded Polynomial Ring Specialization and Witnesses -/

section MvPolynomialSyzygy

variable (k : Type uk) [CommRing k] (n : ℕ)

/-- The standard internal `ℤ`-grading on `MvPolynomial (Fin n) k`, obtained by extending the
total-degree grading `MvPolynomial.homogeneousSubmodule (Fin n) k` by `⊥` in negative degrees. -/
noncomputable def mvPolynomialIntegerGrade : ℤ → Submodule k (MvPolynomial (Fin n) k) :=
  Graded.extendByZero (MvPolynomial.homogeneousSubmodule (Fin n) k)

/-- Definitional formula for `TauCeti.mvPolynomialIntegerGrade` via `Graded.extendByZero`. -/
theorem mvPolynomialIntegerGrade_def :
    mvPolynomialIntegerGrade k n =
      Graded.extendByZero (MvPolynomial.homogeneousSubmodule (Fin n) k) := (rfl)

/-- In nonnegative integer degree `p : ℕ`, `mvPolynomialIntegerGrade k n p` agrees with
`MvPolynomial.homogeneousSubmodule (Fin n) k p`. -/
@[simp, grind =]
theorem mvPolynomialIntegerGrade_natCast (p : ℕ) :
    mvPolynomialIntegerGrade k n p = MvPolynomial.homogeneousSubmodule (Fin n) k p :=
  Graded.extendByZero_natCast _ p

/-- In every negative integer degree `q < 0`, `mvPolynomialIntegerGrade k n q` is `⊥`. -/
@[simp]
theorem mvPolynomialIntegerGrade_of_neg {q : ℤ} (hq : q < 0) :
    mvPolynomialIntegerGrade k n q = ⊥ :=
  Graded.extendByZero_of_neg _ hq

/-- The induced `ℤ`-indexed `GradedAlgebra` instance on `MvPolynomial (Fin n) k` for the standard
total-degree grading. -/
@[instance_reducible]
noncomputable def mvPolynomialIntegerGradedAlgebra :
    GradedAlgebra (mvPolynomialIntegerGrade k n) :=
  let _ := MvPolynomial.gradedAlgebra (σ := Fin n) (R := k)
  Graded.gradedAlgebraExtendByZero (MvPolynomial.homogeneousSubmodule (Fin n) k)

attribute [local instance] mvPolynomialIntegerGradedAlgebra

/-- Every coordinate variable `MvPolynomial.X i` has degree `1` in the standard `ℤ`-grading on
`MvPolynomial (Fin n) k`. -/
theorem X_mem_mvPolynomialIntegerGrade_one (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ∈ mvPolynomialIntegerGrade k n 1 := by
  rw [← Nat.cast_one, mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X k i

/-- Over any commutative ring `k`, the sequence of coordinate variables `MvPolynomial.X 0, …,
MvPolynomial.X (n - 1)` in `MvPolynomial (Fin n) k` is weakly regular. -/
theorem isWeaklyRegular_mvPolynomial_X :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) k)
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)) := by
  have hl : List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) =
      (List.finRange n).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) :=
    List.ofFn_eq_map
  rw [hl]
  exact MvPolynomial.isWeaklyRegular_map_X (List.finRange n) (List.nodup_finRange n)

private theorem aeval_zero_eq_zero_of_mem_span_X {f : MvPolynomial (Fin n) k}
    (hf : f ∈ Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) :
    (MvPolynomial.aeval (0 : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k) f = 0 := by
  rw [MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]
  exact RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := Fin n) (R := k)).symm ▸ hf)

/-- Canonical `k`-algebra isomorphism identifying the coordinate quotient
`MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range MvPolynomial.X)` with the base ring `k` via the
constant-coefficient augmentation. -/
noncomputable def mvPolynomialQuotientVarsAlgEquiv :
    (MvPolynomial (Fin n) k ⧸
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (0 : Fin n → k))
      fun _ hf ↦ aeval_zero_eq_zero_of_mem_span_X k n hf)
    ((Ideal.Quotient.mkₐ k _).comp (Algebra.ofId k (MvPolynomial (Fin n) k)))
    (AlgHom.ext fun c ↦ by simp)
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
      have hlift : (Ideal.Quotient.liftₐ
            (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)))
            (MvPolynomial.aeval (0 : Fin n → k))
            (fun _ hf ↦ aeval_zero_eq_zero_of_mem_span_X k n hf))
          ((Ideal.Quotient.mkₐ k _) (MvPolynomial.X i)) = 0 := by
        change (MvPolynomial.aeval (0 : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k)
          (MvPolynomial.X i) = 0
        simp
      rw [hlift, map_zero, map_zero, AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self (f := MvPolynomial.X (R := k)) i))).symm))

/-- Applying `mvPolynomialQuotientVarsAlgEquiv k n` to the residue class of `f` extracts its
constant coefficient. -/
@[simp]
theorem mvPolynomialQuotientVarsAlgEquiv_mk (f : MvPolynomial (Fin n) k) :
    mvPolynomialQuotientVarsAlgEquiv k n
        (Ideal.Quotient.mk
          (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) f) =
      MvPolynomial.constantCoeff f :=
  MvPolynomial.aeval_zero f

/-- Applying `(mvPolynomialQuotientVarsAlgEquiv k n).symm` sends `c : k` to the residue class of
`MvPolynomial.C c`. -/
@[simp]
theorem mvPolynomialQuotientVarsAlgEquiv_symm_apply (c : k) :
    (mvPolynomialQuotientVarsAlgEquiv k n).symm c =
      Ideal.Quotient.mk
        (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)))
        (MvPolynomial.C c) := (rfl)

/-- The canonical quotient internal `ℤ`-grading on
`MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range MvPolynomial.X)`. -/
noncomputable abbrev mvPolynomialKoszulQuotientGrading :
    InternalGrading k (MvPolynomial (Fin n) k ⧸
      Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ℤ :=
  koszulQuotientGrading (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) (X_mem_mvPolynomialIntegerGrade_one k n)

/-- **Minimal `0`-linear graded free Koszul resolution of `k` over `k[x₁, …, xₙ]`**: the graded
Koszul resolution of `MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range MvPolynomial.X)` associated to
the unit-weight regular sequence `MvPolynomial.X 0, …, MvPolynomial.X (n - 1)`. -/
noncomputable abbrev mvPolynomialKoszulResolution :
    GradedProjectiveResolution.{uk, uk, uk, uk} (mvPolynomialIntegerGrade k n)
      (mvPolynomialKoszulQuotientGrading k n) :=
  gradedKoszulResolution (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) (X_mem_mvPolynomialIntegerGrade_one k n)
    (isWeaklyRegular_mvPolynomial_X k n)

/-- The `p`-th term of `mvPolynomialKoszulResolution k n` is isomorphic in `GradedModuleCat` to
the graded free module on `Set.powersetCard (Fin n) p` (of rank `n.choose p`) with every basis
generator in internal degree `p`. -/
noncomputable def mvPolynomialKoszulTermIsoFree (p : ℕ) :
    (mvPolynomialKoszulResolution k n).termObj
        (M := koszulQuotientObj (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1)
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)
          (X_mem_mvPolynomialIntegerGrade_one k n)) p ≅
      GradedModuleCat.free (mvPolynomialIntegerGrade k n)
        (fun _ : Set.powersetCard (Fin n) p ↦ (p : ℤ)) := by
  have hdeg : koszulSubsetDeg (fun _ : Fin n ↦ (1 : ℤ)) (p := p) =
      fun _ : Set.powersetCard (Fin n) p ↦ (p : ℤ) := by
    funext s
    simp [koszulSubsetDeg_apply, Set.powersetCard.card_eq]
  exact hdeg ▸ koszulExteriorIsoFree (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1) p

/-- Each `p`-th term of `mvPolynomialKoszulResolution k n` is generated over
`MvPolynomial (Fin n) k` in internal degree `p`. -/
theorem isGeneratedInDegree_mvPolynomialKoszulResolution (p : ℕ) :
    ((mvPolynomialKoszulResolution k n).grading p).IsGeneratedInDegree
      (MvPolynomial (Fin n) k) p :=
  isGeneratedInDegree_koszulExteriorGrading_of_eq_one (mvPolynomialIntegerGrade k n)
    (fun _ : Fin n ↦ 1) (fun _ ↦ rfl) p

/-- The polynomial Koszul resolution `mvPolynomialKoszulResolution k n` is `0`-linear. -/
theorem isLinear_mvPolynomialKoszulResolution : (mvPolynomialKoszulResolution k n).IsLinear :=
  isLinear_gradedKoszulResolution_of_eq_one (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) (X_mem_mvPolynomialIntegerGrade_one k n)
    (isWeaklyRegular_mvPolynomial_X k n) (fun _ ↦ rfl)

/-- The polynomial Koszul resolution `mvPolynomialKoszulResolution k n` is minimal. -/
theorem isMinimal_mvPolynomialKoszulResolution : (mvPolynomialKoszulResolution k n).IsMinimal :=
  isMinimal_gradedKoszulResolution_of_pos (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) (X_mem_mvPolynomialIntegerGrade_one k n)
    (isWeaklyRegular_mvPolynomial_X k n) (fun _ ↦ Int.zero_lt_one)

/-- Over `MvPolynomial (Fin n) k`, the coordinate quotient
`MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range MvPolynomial.X)` has projective dimension
`< n + 1` (i.e., `≤ n`). -/
theorem hasProjectiveDimensionLT_mvPolynomialQuotientVars :
    HasProjectiveDimensionLT (ModuleCat.of (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⧸
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)))) (n + 1) :=
  hasProjectiveDimensionLT_koszulQuotient (mvPolynomialIntegerGrade k n) (fun _ : Fin n ↦ 1)
    (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) (X_mem_mvPolynomialIntegerGrade_one k n)
    (isWeaklyRegular_mvPolynomial_X k n)

end MvPolynomialSyzygy

section NonLinearWitness

/-- Over the standard `ℤ`-graded polynomial ring `MvPolynomial (Fin 1) ℚ`, the quadratic regular
sequence `(X 0 ^ 2)` of internal degree `2` yields a graded Koszul resolution that is minimal
(`IsMinimal`) yet not `0`-linear (`¬ IsLinear`), separating `IsMinimal` from `IsLinear` on a
nontrivial `[Nontrivial]` carrier. -/
theorem exists_isMinimal_not_isLinear_gradedKoszulResolution_mvPolynomial_rat :
    let _ := mvPolynomialIntegerGradedAlgebra ℚ 1
    ∃ (d : Fin 1 → ℤ) (x : Fin 1 → MvPolynomial (Fin 1) ℚ)
      (hx_deg : ∀ i, x i ∈ mvPolynomialIntegerGrade ℚ 1 (d i))
      (hx_reg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 1) ℚ) (List.ofFn x)),
      d 0 = 2 ∧
        (gradedKoszulResolution (mvPolynomialIntegerGrade ℚ 1) d x hx_deg hx_reg).IsMinimal ∧
        ¬ (gradedKoszulResolution (mvPolynomialIntegerGrade ℚ 1) d x hx_deg hx_reg).IsLinear := by
  let _ := mvPolynomialIntegerGradedAlgebra ℚ 1
  let d : Fin 1 → ℤ := fun _ ↦ 2
  let x : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ ↦ MvPolynomial.X 0 ^ 2
  have hx_deg : ∀ i, x i ∈ mvPolynomialIntegerGrade ℚ 1 (d i) := fun j ↦ by
    have h2 : d j = ((2 : ℕ) : ℤ) := rfl
    rw [h2, mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) 2
  have hx_reg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 1) ℚ) (List.ofFn x) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    simpa [x] using
      ((MvPolynomial.isRegular_X (R := ℚ) (n := (0 : Fin 1))).pow 2).left.isSMulRegular
  refine ⟨d, x, hx_deg, hx_reg, rfl, ?_, ?_⟩
  · exact isMinimal_gradedKoszulResolution_of_pos (mvPolynomialIntegerGrade ℚ 1) d x hx_deg hx_reg
      (fun _ ↦ by decide)
  · exact not_isLinear_gradedKoszulResolution_of_two (mvPolynomialIntegerGrade ℚ 1)
      (fun q hq ↦ mvPolynomialIntegerGrade_of_neg ℚ 1 hq) d x hx_deg hx_reg rfl

end NonLinearWitness

end TauCeti
