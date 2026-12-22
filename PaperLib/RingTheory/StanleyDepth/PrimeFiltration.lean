module

public import PaperLib.RingTheory.StanleyDepth.ZGrading
public import Mathlib.RingTheory.KrullDimension.Module

import PaperLib.Algebra.DirectSum.Homogeneous
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Homogeneous Prime Filtrations and Principal Dimension Drop

Standard $\mathbb{Z}$-graded prime-ideal and prime-filtration infrastructure over
$S = K[x_i: i \in \sigma]$ (`MvPolynomial σ K`), formalizing the homogeneous prime-filtration
and principal-dimension-drop steps needed for the Hilbert–Serre numerator theorem
(`Uliczka.tex`, ): proper `ℤ`-homogeneous ideal containment in
`coordVarIdeal K Set.univ`, the graded multiplication-by-`X i` short exact sequence and principal
Krull-dimension drop on homogeneous prime quotients, maximal `ℤ`-homogeneous prime annihilators,
and `ℤ`-homogeneous prime filtrations of finitely generated `ℤ`-graded modules.

## Main declarations

- `MvPolynomial.isHomogeneous_zGradedPiece_coordVarIdeal`,
  `MvPolynomial.le_coordVarIdeal_univ_of_isHomogeneous_ne_top`,
  `MvPolynomial.exists_X_notMem_of_lt_coordVarIdeal_univ`,
  `MvPolynomial.eq_coordVarIdeal_univ_of_isHomogeneous_isPrime_ringKrullDim_le_zero`,
  `MvPolynomial.exists_X_notMem_of_isHomogeneous_isPrime_one_le_ringKrullDim`.
- `MvPolynomial.mulXQuotientMap`, `MvPolynomial.mulXQuotientMap_injective`,
  `MvPolynomial.mulXQuotientMap_mem_quotientZGradedPiece_iff`,
  `MvPolynomial.exact_mulXQuotientMap_factor`, `MvPolynomial.exact_mulXQuotientMap_submoduleFactor`,
  `MvPolynomial.ringKrullDim_quotient_sup_span_X_add_one`.
- `MvPolynomial.exists_maximal_zHomogeneous_annihilator_isPrime`,
  `MvPolynomial.supportDim_eq_iSup_of_filtration`,
  `MvPolynomial.exists_zHomogeneous_prime_filtration`,
  `MvPolynomial.ringKrullDim_quotient_coordVarIdeal_zero_fin_two_rat`,
  `MvPolynomial.exists_zHomogeneous_prime_filtration_fin_two_rat`.

## References

* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

@[expose] public section

open DirectSum
open scoped nonZeroDivisors

namespace MvPolynomial

/-! ### 1. Homogeneous ideals, homogeneous primes, and principal dimension drop -/

section CommSemiring

variable {K σ : Type*} [CommSemiring K]

private lemma coe_decompose_zGradedPiece_zero (p : MvPolynomial σ K) :
    (DirectSum.decompose (zGradedPiece K σ) p 0 : MvPolynomial σ K) = C (p.coeff 0) := by
  induction p using DirectSum.Decomposition.inductionOn (zGradedPiece K σ) with
  | zero => simp
  | add x y hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
      show (x + y).coeff 0 = x.coeff 0 + y.coeff 0 from map_add constantCoeff x y, map_add]
  | @homogeneous d q =>
    rcases q with ⟨q, hq⟩; by_cases hd : d = 0
    · subst hd; rw [DirectSum.decompose_of_mem_same (zGradedPiece K σ) hq]; dsimp only
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (zGradedPiece_zero K σ ▸ hq)
      rw [show c • (1 : MvPolynomial σ K) = C c by rw [Algebra.smul_def, mul_one]; rfl,
        coeff_zero_C]
    · rw [DirectSum.decompose_of_mem_ne (zGradedPiece K σ) hq hd]
      have hc0 : q.coeff 0 = 0 := by
        by_contra hc; have hdeg := mem_zGradedPiece_iff.mp hq hc
        simp [Finsupp.sum] at hdeg; exact hd hdeg.symm
      rw [hc0, map_zero]

/-- For every subset `A : Set σ`, `coordVarIdeal K A` is homogeneous in `zGradedPiece K σ`. -/
theorem isHomogeneous_zGradedPiece_coordVarIdeal (A : Set σ) :
    (coordVarIdeal K A).IsHomogeneous (zGradedPiece K σ) := by
  rw [coordVarIdeal_def K A]; refine Ideal.homogeneous_span (zGradedPiece K σ) _ ?_
  rintro _ ⟨i, _, rfl⟩; exact ⟨1, X_mem_zGradedPiece i⟩

/-- If `I < coordVarIdeal K Set.univ`, some coordinate variable `X i` does not belong to `I`. -/
theorem exists_X_notMem_of_lt_coordVarIdeal_univ {I : Ideal (MvPolynomial σ K)}
    (h : I < coordVarIdeal K (Set.univ : Set σ)) : ∃ i : σ, (X i : MvPolynomial σ K) ∉ I := by
  by_contra! hall; refine h.not_ge ?_
  rw [coordVarIdeal_def K (Set.univ : Set σ), Ideal.span_le]; rintro _ ⟨i, _, rfl⟩; exact hall i

end CommSemiring

section MulXQuotient

variable {K σ : Type*} [CommRing K]

/-- Multiplication by `X i` as an `MvPolynomial σ K`-linear endomorphism of the quotient
`MvPolynomial σ K ⧸ I`. -/
noncomputable def mulXQuotientMap (I : Ideal (MvPolynomial σ K)) (i : σ) :
    (MvPolynomial σ K ⧸ I) →ₗ[MvPolynomial σ K] (MvPolynomial σ K ⧸ I) :=
  LinearMap.lsmul (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) (X i : MvPolynomial σ K)

/-- Definitional unfolding of `MvPolynomial.mulXQuotientMap`. -/
lemma mulXQuotientMap_def (I : Ideal (MvPolynomial σ K)) (i : σ) :
    mulXQuotientMap I i =
      LinearMap.lsmul (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) (X i : MvPolynomial σ K) := rfl

@[simp, grind =]
theorem mulXQuotientMap_apply (I : Ideal (MvPolynomial σ K)) (i : σ) (y : MvPolynomial σ K ⧸ I) :
    mulXQuotientMap I i y = (X i : MvPolynomial σ K) • y := rfl

/-- Action of `mulXQuotientMap I i` on a quotient residue class `Ideal.Quotient.mk I f`. -/
@[grind =]
theorem mulXQuotientMap_mk (I : Ideal (MvPolynomial σ K)) (i : σ) (f : MvPolynomial σ K) :
    mulXQuotientMap I i (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (X i * f) := by
  change (X i : MvPolynomial σ K) • (Submodule.Quotient.mk f : MvPolynomial σ K ⧸ I) =
    Submodule.Quotient.mk (X i * f)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul]

/-- Over a prime ideal `p` not containing `X i`, `mulXQuotientMap p i` is injective. -/
theorem mulXQuotientMap_injective {p : Ideal (MvPolynomial σ K)} [p.IsPrime] {i : σ}
    (hi : (X i : MvPolynomial σ K) ∉ p) : Function.Injective (mulXQuotientMap p i) := by
  intro y₁ y₂ hy
  induction y₁ using Submodule.Quotient.induction_on with | H f₁ => ?_
  induction y₂ using Submodule.Quotient.induction_on with | H f₂ => ?_
  change mulXQuotientMap p i (Ideal.Quotient.mk p f₁) =
    mulXQuotientMap p i (Ideal.Quotient.mk p f₂) at hy
  rw [mulXQuotientMap_mk, mulXQuotientMap_mk, Ideal.Quotient.eq, ← mul_sub] at hy
  exact Ideal.Quotient.eq.mpr ((Ideal.IsPrime.mem_or_mem inferInstance hy).resolve_left hi)

/-- Multiplication by `X i` maps `shiftZGradedPiece (quotientZGradedPiece (zGradedPiece K σ) I) 1 d`
into `quotientZGradedPiece (zGradedPiece K σ) I d`. -/
theorem mulXQuotientMap_mem_quotientZGradedPiece (I : Ideal (MvPolynomial σ K)) (i : σ) {d : ℤ}
    {y : MvPolynomial σ K ⧸ I}
    (hy : y ∈ shiftZGradedPiece (quotientZGradedPiece (zGradedPiece K σ) I) 1 d) :
    mulXQuotientMap I i y ∈ quotientZGradedPiece (zGradedPiece K σ) I d := by
  have hsmul : (X i : MvPolynomial σ K) • y ∈
      quotientZGradedPiece (zGradedPiece K σ) I ((1 : ℤ) +ᵥ (d - 1)) :=
    SetLike.GradedSMul.smul_mem (X_mem_zGradedPiece (K := K) i) (mem_shiftZGradedPiece_iff.mp hy)
  simpa [vadd_eq_add] using hsmul

/-- Over a `ℤ`-homogeneous prime ideal `p` not containing `X i`, `mulXQuotientMap p i y` lies in
degree `d` if and only if `y` lies in the `1`-shifted degree-`d` piece (degree `d - 1`). -/
theorem mulXQuotientMap_mem_quotientZGradedPiece_iff {p : Ideal (MvPolynomial σ K)} [p.IsPrime]
    (hp : p.IsHomogeneous (zGradedPiece K σ)) {i : σ} (hi : (X i : MvPolynomial σ K) ∉ p)
    {d : ℤ} {y : MvPolynomial σ K ⧸ p} :
    mulXQuotientMap p i y ∈ quotientZGradedPiece (zGradedPiece K σ) p d ↔
      y ∈ shiftZGradedPiece (quotientZGradedPiece (zGradedPiece K σ) p) 1 d := by
  refine ⟨fun hmy ↦ ?_, mulXQuotientMap_mem_quotientZGradedPiece p i⟩
  classical
  let 𝒬 := quotientZGradedPiece (zGradedPiece K σ) p
  let _ : DirectSum.Decomposition 𝒬 := quotientZDecomposition hp
  have hcomm : ∀ (z : MvPolynomial σ K ⧸ p) (e : ℤ),
      (DirectSum.decompose 𝒬 (mulXQuotientMap p i z) (e + 1) : MvPolynomial σ K ⧸ p) =
        mulXQuotientMap p i (DirectSum.decompose 𝒬 z e : MvPolynomial σ K ⧸ p) := fun z e ↦ by
    induction z using DirectSum.Decomposition.inductionOn 𝒬 with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hu, hv,
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
    | @homogeneous c q =>
      rcases q with ⟨q, hq⟩
      have hmq : mulXQuotientMap p i q ∈ 𝒬 (c + 1) := mulXQuotientMap_mem_quotientZGradedPiece p i
        (by rw [mem_shiftZGradedPiece_iff, add_sub_cancel_right]; exact hq)
      by_cases hce : c = e
      · subst hce; rw [DirectSum.decompose_of_mem_same 𝒬 hmq, DirectSum.decompose_of_mem_same 𝒬 hq]
      · rw [DirectSum.decompose_of_mem_ne 𝒬 hmq (by omega),
          DirectSum.decompose_of_mem_ne 𝒬 hq hce, map_zero]
  rw [mem_shiftZGradedPiece_iff, ← DirectSum.sum_support_decompose 𝒬 y]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  by_cases he : e = d - 1
  · subst he; exact (DirectSum.decompose 𝒬 y _).property
  · have h0 := (hcomm y e).symm.trans (DirectSum.decompose_of_mem_ne 𝒬 hmy (by omega))
    rw [mulXQuotientMap_injective hi (h0.trans (map_zero _).symm)]; exact Submodule.zero_mem _

/-- Exactness of `S ⧸ I →[mulXQuotientMap I i] S ⧸ I →[Submodule.factor le_sup_left]
S ⧸ (I ⊔ Ideal.span {X i})` as `MvPolynomial σ K`-linear maps. -/
theorem exact_mulXQuotientMap_submoduleFactor (I : Ideal (MvPolynomial σ K)) (i : σ) :
    Function.Exact (mulXQuotientMap I i)
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(X i : MvPolynomial σ K)})) := by
  intro y; induction y using Submodule.Quotient.induction_on with | H f => ?_
  rw [Set.mem_range]
  change (Submodule.Quotient.mk f : MvPolynomial σ K ⧸ (I ⊔ Ideal.span {X i})) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
  refine ⟨fun ⟨u, hu, _, hv, huv⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hv
    refine ⟨Ideal.Quotient.mk I g, ?_⟩; rw [mulXQuotientMap_mk]; apply Ideal.Quotient.eq.mpr
    exact (show X i * g - f = -u by rw [← neg_sub, eq_sub_of_add_eq huv]) ▸ I.neg_mem hu
  · induction z using Submodule.Quotient.induction_on with | H g => ?_
    change mulXQuotientMap I i (Ideal.Quotient.mk I g) = Ideal.Quotient.mk I f at hz
    rw [mulXQuotientMap_mk, Ideal.Quotient.eq] at hz
    exact ⟨f - X i * g, by simpa [sub_eq_add_neg] using I.neg_mem hz,
      X i * g, Ideal.mem_span_singleton.mpr ⟨g, rfl⟩, sub_add_cancel f _⟩

/-- Exactness of `S ⧸ I →[mulXQuotientMap I i] S ⧸ I →[Ideal.Quotient.factor le_sup_left]
S ⧸ (I ⊔ Ideal.span {X i})`. -/
theorem exact_mulXQuotientMap_factor (I : Ideal (MvPolynomial σ K)) (i : σ) :
    Function.Exact (mulXQuotientMap I i)
      (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(X i : MvPolynomial σ K)})) :=
  exact_mulXQuotientMap_submoduleFactor I i

/-- `Submodule.factor le_sup_left` preserves standard `ℤ`-graded pieces in every degree `d : ℤ`. -/
theorem submoduleFactor_mem_quotientZGradedPiece_sup_span_X (I : Ideal (MvPolynomial σ K))
    (i : σ) {d : ℤ} {y : MvPolynomial σ K ⧸ I}
    (hy : y ∈ quotientZGradedPiece (zGradedPiece K σ) I d) :
    Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(X i : MvPolynomial σ K)}) y ∈
      quotientZGradedPiece (zGradedPiece K σ) (I ⊔ Ideal.span {(X i : MvPolynomial σ K)}) d := by
  rcases mem_quotientZGradedPiece_iff.mp hy with ⟨f, hf, rfl⟩
  exact mem_quotientZGradedPiece_iff.mpr ⟨f, hf, rfl⟩

/-- `Submodule.factor le_sup_left` maps `quotientZGradedPiece (zGradedPiece K σ) I d` surjectively
onto `quotientZGradedPiece (zGradedPiece K σ) (I ⊔ Ideal.span {X i}) d` in every degree `d : ℤ`. -/
theorem exists_quotientZGradedPiece_lift_submoduleFactor_sup_span_X
    (I : Ideal (MvPolynomial σ K)) (i : σ) {d : ℤ}
    {z : MvPolynomial σ K ⧸ (I ⊔ Ideal.span {(X i : MvPolynomial σ K)})}
    (hz : z ∈ quotientZGradedPiece (zGradedPiece K σ)
      (I ⊔ Ideal.span {(X i : MvPolynomial σ K)}) d) :
    ∃ y ∈ quotientZGradedPiece (zGradedPiece K σ) I d,
      Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {(X i : MvPolynomial σ K)}) y = z := by
  rcases mem_quotientZGradedPiece_iff.mp hz with ⟨f, hf, rfl⟩
  exact ⟨Submodule.Quotient.mk f, mk_mem_quotientZGradedPiece I hf, rfl⟩

end MulXQuotient

section Field

variable {K σ : Type*} [Field K]

/-- Over a field `K`, every proper `ℤ`-homogeneous ideal of `MvPolynomial σ K` is contained in
`coordVarIdeal K Set.univ`. -/
theorem le_coordVarIdeal_univ_of_isHomogeneous_ne_top {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (zGradedPiece K σ)) (hne : I ≠ ⊤) :
    I ≤ coordVarIdeal K (Set.univ : Set σ) := by
  intro p hp; rw [mem_coordVarIdeal_univ_iff_coeff_zero]; by_contra hc
  have hC : (C (p.coeff 0) : MvPolynomial σ K) ∈ I := coe_decompose_zGradedPiece_zero p ▸ hI 0 hp
  exact hne (Ideal.eq_top_of_isUnit_mem I hC ((IsUnit.mk0 (p.coeff 0) hc).map C))

/-- Over a field `K`, if `p` is a `ℤ`-homogeneous prime ideal of `MvPolynomial σ K` with
`ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 0`, then `p = coordVarIdeal K Set.univ`. -/
theorem eq_coordVarIdeal_univ_of_isHomogeneous_isPrime_ringKrullDim_le_zero
    {p : Ideal (MvPolynomial σ K)} [p.IsPrime] (hp : p.IsHomogeneous (zGradedPiece K σ))
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 0) :
    p = coordVarIdeal K (Set.univ : Set σ) := by
  let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  have hp_le : p ≤ 𝔪 := le_coordVarIdeal_univ_of_isHomogeneous_ne_top hp Ideal.IsPrime.ne_top'
  by_contra hp_ne
  have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_of_ne hp_le hp_ne)
  have hmax : 𝔪.IsMaximal := isMaximal_coordVarIdeal_univ K σ
  let _ : Field (MvPolynomial σ K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  rw [ringKrullDim_eq_zero_of_field, zero_add] at hstep
  exact not_lt_of_ge hdim (lt_of_lt_of_le (by decide : (0 : WithBot ℕ∞) < 1) hstep)

/-- Over a field `K`, if `p` is a `ℤ`-homogeneous prime ideal of `MvPolynomial σ K` with
`1 ≤ ringKrullDim (MvPolynomial σ K ⧸ p)`, then some variable `X i` lies outside `p`. -/
theorem exists_X_notMem_of_isHomogeneous_isPrime_one_le_ringKrullDim
    {p : Ideal (MvPolynomial σ K)} [p.IsPrime] (hp : p.IsHomogeneous (zGradedPiece K σ))
    (hdim : 1 ≤ ringKrullDim (MvPolynomial σ K ⧸ p)) : ∃ i : σ, (X i : MvPolynomial σ K) ∉ p := by
  refine exists_X_notMem_of_lt_coordVarIdeal_univ (lt_of_le_of_ne
    (le_coordVarIdeal_univ_of_isHomogeneous_ne_top hp Ideal.IsPrime.ne_top') ?_)
  rintro rfl
  have hmax : (coordVarIdeal K (Set.univ : Set σ)).IsMaximal := isMaximal_coordVarIdeal_univ K σ
  let _ : Field (MvPolynomial σ K ⧸ coordVarIdeal K (Set.univ : Set σ)) :=
    Ideal.Quotient.field (coordVarIdeal K (Set.univ : Set σ))
  rw [ringKrullDim_eq_zero_of_field] at hdim; exact absurd hdim (by decide)

/-- Principal dimension drop for `ℤ`-homogeneous prime ideals of `MvPolynomial σ K` (`[Finite σ]`):
if `p` is prime and `ℤ`-homogeneous and `X i ∉ p`, then
`ringKrullDim (MvPolynomial σ K ⧸ (p ⊔ Ideal.span {X i})) + 1 =
ringKrullDim (MvPolynomial σ K ⧸ p)`. -/
theorem ringKrullDim_quotient_sup_span_X_add_one [Finite σ]
    {p : Ideal (MvPolynomial σ K)} [p.IsPrime] (hp : p.IsHomogeneous (zGradedPiece K σ))
    {i : σ} (hi : (X i : MvPolynomial σ K) ∉ p) :
    ringKrullDim (MvPolynomial σ K ⧸ (p ⊔ Ideal.span {(X i : MvPolynomial σ K)})) + 1 =
      ringKrullDim (MvPolynomial σ K ⧸ p) := by
  let xbar : MvPolynomial σ K ⧸ p := Ideal.Quotient.mk p (X i)
  have hxbar_reg : xbar ∈ (MvPolynomial σ K ⧸ p)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hi)
  have hmap :
      (Ideal.span {(X i : MvPolynomial σ K)}).map (Ideal.Quotient.mk p) = Ideal.span {xbar} := by
    rw [Ideal.map_span, Set.image_singleton]
  have heq_quot := DoubleQuot.quotQuotEquivQuotSup p (Ideal.span {(X i : MvPolynomial σ K)})
  rw [← ringKrullDim_eq_of_ringEquiv heq_quot, hmap]
  refine le_antisymm (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxbar_reg) ?_
  have hXi_mem : (X i : MvPolynomial σ K) ∈ coordVarIdeal K (Set.univ : Set σ) := by
    rw [mem_coordVarIdeal_univ_iff_coeff_zero]; simp
  have hsup_le : p ⊔ Ideal.span {(X i : MvPolynomial σ K)} ≤ coordVarIdeal K (Set.univ : Set σ) :=
    sup_le (le_coordVarIdeal_univ_of_isHomogeneous_ne_top hp Ideal.IsPrime.ne_top')
      ((Ideal.span_singleton_le_iff_mem _).mpr hXi_mem)
  have hnt_sup : Nontrivial (MvPolynomial σ K ⧸ (p ⊔ Ideal.span {(X i : MvPolynomial σ K)})) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (isMaximal_coordVarIdeal_univ K σ).ne_top hsup_le)
  have hnt_quot : Nontrivial ((MvPolynomial σ K ⧸ p) ⧸ Ideal.span {xbar}) := by
    rw [← hmap]; exact heq_quot.toEquiv.nontrivial
  have hspan_ne_top : Ideal.span {xbar} ≠ (⊤ : Ideal (MvPolynomial σ K ⧸ p)) :=
    (Ideal.Quotient.nontrivial_iff (I := Ideal.span {xbar})).mp hnt_quot
  have : IsNoetherianRing (MvPolynomial σ K ⧸ p) := Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨Q, hQ⟩ := (Ideal.span {xbar}).nonempty_minimalPrimes hspan_ne_top
  have : Q.IsPrime := hQ.isPrime
  have hQ_ht : Q.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {xbar}) Q hQ)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hxbar_reg).trans
      (Ideal.height_mono hQ.1.2))
  have hdimD := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Q
  rw [hQ_ht, WithBot.coe_one, add_comm] at hdimD; rw [← hdimD]; gcongr
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.1.2)
    (Ideal.Quotient.factor_surjective hQ.1.2)

end Field

/-! ### 2. Homogeneous prime filtration of finitely generated `ℤ`-graded modules -/

section AnnihilatorAndFiltration

/-- Support Krull dimension along a finite ascending submodule filtration `⊥ = F 0 ≤ ⋯ ≤ F t = ⊤`
with successive quotients `R`-linearly isomorphic to `R ⧸ p j`. -/
theorem supportDim_eq_iSup_of_filtration {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t : ℕ} (F : Fin (t + 1) → Submodule R M) (p : Fin t → Ideal R)
    (hF0 : F 0 = ⊥) (hFtop : F (Fin.last t) = ⊤) (hF_le : ∀ j : Fin t, F j.castSucc ≤ F j.succ)
    (g : ∀ j : Fin t, ↥(F j.succ) →ₗ[R] (R ⧸ p j))
    (hg_surj : ∀ j : Fin t, Function.Surjective (g j))
    (hg_exact : ∀ j : Fin t, Function.Exact (Submodule.inclusion (hF_le j)) (g j)) :
    Module.supportDim R M = ⨆ j : Fin t, ringKrullDim (R ⧸ p j) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ t), Module.supportDim R ↥(F ⟨k, Nat.lt_succ_of_le hk⟩) =
      ⨆ (j : Fin t) (_ : j.val < k), ringKrullDim (R ⧸ p j) := by
    intro k; induction k with
    | zero =>
      intro _
      have : Subsingleton ↥(F ⟨0, Nat.zero_lt_succ t⟩) := by
        change Subsingleton ↥(F 0); rw [hF0]; infer_instance
      rw [Module.supportDim_eq_bot_of_subsingleton]; simp
    | succ k ih =>
      intro hk; let j₀ : Fin t := ⟨k, hk⟩; have hk' : k ≤ t := Nat.le_of_succ_le hk
      have hex := Module.supportDim_of_exact (hg_exact j₀)
        (Submodule.inclusion_injective (hF_le j₀)) (hg_surj j₀)
      change Module.supportDim R ↥(F j₀.succ) = _
      rw [hex, Module.supportDim_quotient_eq_ringKrullDim]
      change max (Module.supportDim R ↥(F ⟨k, Nat.lt_succ_of_le hk'⟩)) (ringKrullDim (R ⧸ p j₀)) = _
      rw [ih hk']
      refine le_antisymm (max_le (iSup₂_le fun j hj ↦
          le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl)
          (le_iSup₂_of_le j₀ (Nat.lt_succ_self k) le_rfl)) (iSup₂_le fun j hj ↦ ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact le_max_of_le_left (le_iSup₂_of_le j hlt le_rfl)
      · exact (Fin.ext heq : j = j₀) ▸ le_max_right _ _
  let eTop : ↥(F (Fin.last t)) ≃ₗ[R] M := (LinearEquiv.ofEq _ _ hFtop).trans Submodule.topEquiv
  rw [← Module.supportDim_eq_of_equiv eTop]
  exact (hstep t le_rfl).trans (le_antisymm
    (iSup₂_le fun j _ ↦ le_iSup (fun i : Fin t ↦ ringKrullDim (R ⧸ p i)) j)
    (iSup_le fun j ↦ le_iSup₂_of_le j j.isLt le_rfl))

section GradedHelpers

variable {K σ N : Type*} [CommRing K] [AddCommGroup N] [Module K N] [Module (MvPolynomial σ K) N]

private lemma coe_decompose_smul_of_mem {𝒩 : ℤ → Submodule K N} [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul (zGradedPiece K σ) 𝒩] {a₀ : ℤ} {y₀ : N} (hy₀ : y₀ ∈ 𝒩 a₀)
    (f : MvPolynomial σ K) (c : ℤ) : (DirectSum.decompose 𝒩 (f • y₀) (c + a₀) : N) =
      (DirectSum.decompose (zGradedPiece K σ) f c : MvPolynomial σ K) • y₀ := by
  let 𝒜 := zGradedPiece K σ
  induction f using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy =>
    rw [add_smul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
      DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, add_smul]
  | @homogeneous d g =>
    rcases g with ⟨g, hg⟩
    have hmem : g • y₀ ∈ 𝒩 (d + a₀) := by
      change _ ∈ 𝒩 (d +ᵥ a₀); exact SetLike.GradedSMul.smul_mem hg hy₀
    by_cases hdc : d = c
    · subst hdc; rw [DirectSum.decompose_of_mem_same 𝒩 hmem, DirectSum.decompose_of_mem_same 𝒜 hg]
    · rw [DirectSum.decompose_of_mem_ne 𝒩 hmem (by omega),
        DirectSum.decompose_of_mem_ne 𝒜 hg hdc, zero_smul]

private lemma isHomogeneous_ker_toSpanSingleton_of_mem {𝒩 : ℤ → Submodule K N}
    [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul (zGradedPiece K σ) 𝒩] {a₀ : ℤ} {y₀ : N}
    (hy₀ : y₀ ∈ 𝒩 a₀) : Ideal.IsHomogeneous (zGradedPiece K σ)
      (LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₀)) := by
  intro c f hf; rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hf ⊢
  change (DirectSum.decompose (zGradedPiece K σ) f c : MvPolynomial σ K) • y₀ = 0
  rw [← coe_decompose_smul_of_mem hy₀ f c, hf, DirectSum.decompose_zero, DirectSum.zero_apply,
    Submodule.coe_zero]

private lemma isHomogeneous_zSpan_singleton_of_mem {𝒩 : ℤ → Submodule K N}
    [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul (zGradedPiece K σ) 𝒩] {a₀ : ℤ} {x₀ : N}
    (hx₀ : x₀ ∈ 𝒩 a₀) : (Submodule.span (MvPolynomial σ K) {x₀}).IsHomogeneous 𝒩 := by
  intro d y hy; obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change (DirectSum.decompose 𝒩 (f • x₀) d : N) ∈ Submodule.span (MvPolynomial σ K) {x₀}
  rw [show d = (d - a₀) + a₀ from (sub_add_cancel d a₀).symm,
    coe_decompose_smul_of_mem hx₀ f (d - a₀)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x₀))

end GradedHelpers

section PrimeFiltrationMain

variable {K : Type*} (σ : Type*) [Field K] [Finite σ]

/-- Every nontrivial `ℤ`-graded `MvPolynomial σ K`-module `(N, 𝒩)` over `[Field K] [Finite σ]`
contains a nonzero homogeneous element `y₀ ∈ 𝒩 a₀` (`0 ≤ a₀` when `𝒩` vanishes in negative
degrees) whose annihilator is a `ℤ`-homogeneous prime ideal of `MvPolynomial σ K`. -/
theorem exists_maximal_zHomogeneous_annihilator_isPrime {N : Type*}
    [AddCommGroup N] [Module K N] [Module (MvPolynomial σ K) N] [Nontrivial N]
    (𝒩 : ℤ → Submodule K N) [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul (zGradedPiece K σ) 𝒩] :
    ∃ (a₀ : ℤ) (y₀ : N), y₀ ∈ 𝒩 a₀ ∧ y₀ ≠ 0 ∧ ((∀ d < 0, 𝒩 d = ⊥) → 0 ≤ a₀) ∧
      Ideal.IsPrime (LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₀)) ∧
      Ideal.IsHomogeneous (zGradedPiece K σ)
        (LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₀)) := by
  classical
  let S := MvPolynomial σ K
  let annOf : N → Ideal S := fun y ↦ LinearMap.ker (LinearMap.toSpanSingleton S N y)
  let 𝒮 : Set (Submodule S S) :=
    {I : Submodule S S | ∃ (a : ℤ) (y : N), y ∈ 𝒩 a ∧ y ≠ 0 ∧ I = annOf y}
  obtain ⟨z, hz_ne⟩ := exists_ne (0 : N)
  have hz_sum : ∑ a ∈ (DirectSum.decompose 𝒩 z).support, (DirectSum.decompose 𝒩 z a : N) ≠ 0 := by
    rwa [DirectSum.sum_support_decompose 𝒩 z]
  obtain ⟨a_init, _, ha_init_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz_sum
  obtain ⟨p, ⟨a₀, y₀, hy₀_mem, hy₀_ne, rfl⟩, hp_max⟩ :=
    (set_has_maximal_iff_noetherian (R := S) (M := S)).mpr inferInstance 𝒮
      ⟨annOf (DirectSum.decompose 𝒩 z a_init : N), ⟨a_init, (DirectSum.decompose 𝒩 z a_init : N),
        (DirectSum.decompose 𝒩 z a_init).property, ha_init_ne, rfl⟩⟩
  have ha₀_nn : (∀ d < 0, 𝒩 d = ⊥) → 0 ≤ a₀ := fun hneg ↦ by
    by_contra! ha₀_neg; exact hy₀_ne ((Submodule.mem_bot K).mp (hneg a₀ ha₀_neg ▸ hy₀_mem))
  have hp_hom : (annOf y₀).IsHomogeneous (zGradedPiece K σ) :=
    isHomogeneous_ker_toSpanSingleton_of_mem hy₀_mem
  have hp_ne_top : annOf y₀ ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : S) ∈ annOf y₀ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1; exact hy₀_ne h1
  refine ⟨a₀, y₀, hy₀_mem, hy₀_ne, ha₀_nn,
    hp_hom.isPrime_of_homogeneous_mem_or_mem hp_ne_top ?_, hp_hom⟩
  rintro f g ⟨_, _⟩ ⟨c, hgc⟩ hfg
  by_cases hgp : g ∈ annOf y₀
  · exact Or.inr hgp
  · refine Or.inl ?_
    let y₁ : N := g • y₀
    have hy₁_mem : y₁ ∈ 𝒩 (c + a₀) := by
      change _ ∈ 𝒩 (c +ᵥ a₀); exact SetLike.GradedSMul.smul_mem hgc hy₀_mem
    have hle : annOf y₀ ≤ annOf y₁ := fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr ⊢
      change r • (g • y₀) = 0; rw [smul_comm, hr, smul_zero]
    have heq : annOf y₁ = annOf y₀ :=
      (eq_of_le_of_not_lt hle (hp_max (annOf y₁) ⟨c + a₀, y₁, hy₁_mem, hgp, rfl⟩)).symm
    rw [← heq, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change f • (g • y₀) = 0; rw [← mul_smul]; exact hfg

/-- Every finitely generated `ℤ`-graded `MvPolynomial σ K`-module `(M, ℳ)` (`[Field K] [Finite σ]`)
admits a finite `ℤ`-homogeneous prime filtration `⊥ = F 0 ≤ ⋯ ≤ F t = ⊤` with shifts `a j`
(`0 ≤ a j` when `ℳ` is nonnegatively graded), degree-preserving short exact steps
`0 → ↥(F j.castSucc) → ↥(F j.succ) → MvPolynomial σ K ⧸ p j → 0` with homogeneous lifting, and
`Module.supportDim (MvPolynomial σ K) M = ⨆ j : Fin t, ringKrullDim (MvPolynomial σ K ⧸ p j)`. -/
theorem exists_zHomogeneous_prime_filtration {M : Type*} [AddCommGroup M] [Module K M]
    [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    ∃ (t : ℕ) (F : Fin (t + 1) → Submodule (MvPolynomial σ K) M)
      (p : Fin t → Ideal (MvPolynomial σ K)) (a : Fin t → ℤ)
      (hF_le : ∀ j : Fin t, F j.castSucc ≤ F j.succ)
      (g : ∀ j : Fin t, ↥(F j.succ) →ₗ[MvPolynomial σ K] (MvPolynomial σ K ⧸ p j)),
      F 0 = ⊥ ∧ F (Fin.last t) = ⊤ ∧ (∀ k : Fin (t + 1), (F k).IsHomogeneous ℳ) ∧
      (∀ j : Fin t, (p j).IsPrime ∧ (p j).IsHomogeneous (zGradedPiece K σ)) ∧
      ((∀ d < 0, ℳ d = ⊥) → ∀ j : Fin t, 0 ≤ a j) ∧
      (∀ j : Fin t, Function.Injective (Submodule.inclusion (hF_le j)) ∧
        Function.Surjective (g j) ∧ Function.Exact (Submodule.inclusion (hF_le j)) (g j) ∧
        (∀ (d : ℤ) (x : ↥(F j.succ)), x ∈ submoduleZGradedPiece ℳ (F j.succ) d →
          g j x ∈ shiftZGradedPiece (quotientZGradedPiece (zGradedPiece K σ) (p j)) (a j) d) ∧
        (∀ (d : ℤ) (y : MvPolynomial σ K ⧸ p j),
          y ∈ shiftZGradedPiece (quotientZGradedPiece (zGradedPiece K σ) (p j)) (a j) d →
          ∃ x ∈ submoduleZGradedPiece ℳ (F j.succ) d, g j x = y)) ∧
      Module.supportDim (MvPolynomial σ K) M =
        ⨆ j : Fin t, ringKrullDim (MvPolynomial σ K ⧸ p j) := by
  classical
  let S := MvPolynomial σ K; let 𝒜 := zGradedPiece K σ
  have : IsNoetherian S M := isNoetherian_of_isNoetherianRing_of_finite S M
  let P (W : Submodule S M) : Prop :=
    ∃ (t : ℕ) (F : Fin (t + 1) → Submodule S M) (p : Fin t → Ideal S) (a : Fin t → ℤ)
      (hF_le : ∀ j : Fin t, F j.castSucc ≤ F j.succ) (g : ∀ j : Fin t, ↥(F j.succ) →ₗ[S] (S ⧸ p j)),
      F 0 = W ∧ F (Fin.last t) = ⊤ ∧ (∀ k : Fin (t + 1), (F k).IsHomogeneous ℳ) ∧
      (∀ j : Fin t, (p j).IsPrime ∧ (p j).IsHomogeneous 𝒜) ∧
      ((∀ d < 0, ℳ d = ⊥) → ∀ j : Fin t, 0 ≤ a j) ∧
      (∀ j : Fin t, Function.Injective (Submodule.inclusion (hF_le j)) ∧
        Function.Surjective (g j) ∧ Function.Exact (Submodule.inclusion (hF_le j)) (g j) ∧
        (∀ (d : ℤ) (x : ↥(F j.succ)), x ∈ submoduleZGradedPiece ℳ (F j.succ) d →
          g j x ∈ shiftZGradedPiece (quotientZGradedPiece 𝒜 (p j)) (a j) d) ∧
        (∀ (d : ℤ) (y : S ⧸ p j), y ∈ shiftZGradedPiece (quotientZGradedPiece 𝒜 (p j)) (a j) d →
          ∃ x ∈ submoduleZGradedPiece ℳ (F j.succ) d, g j x = y))
  have hwf : ∀ W : Submodule S M, W.IsHomogeneous ℳ → P W := fun W ↦ by
    induction W using (inferInstance : WellFoundedGT (Submodule S M)).induction with
    | ind W ih =>
      intro hW; by_cases htop : W = ⊤
      · subst htop; exact ⟨0, fun _ ↦ ⊤, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
          rfl, rfl, fun _ ↦ Submodule.isHomogeneous_top ℳ, fun j ↦ j.elim0,
          fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
      · let 𝒩 := quotientZGradedPiece ℳ W
        let _ : DirectSum.Decomposition 𝒩 := quotientZDecomposition hW
        have : Nontrivial (M ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr htop
        obtain ⟨a₀, y₀, hy₀_mem, hy₀_ne, ha₀_nn, hp₀_prime, hp₀_hom⟩ :=
          exists_maximal_zHomogeneous_annihilator_isPrime σ 𝒩
        let φ : S →ₗ[S] M ⧸ W := LinearMap.toSpanSingleton S (M ⧸ W) y₀
        let p₀ : Ideal S := LinearMap.ker φ
        obtain ⟨x₀, hx₀_mem, hx₀_mk⟩ := mem_quotientZGradedPiece_iff.mp hy₀_mem
        let W' : Submodule S M := W ⊔ Submodule.span S {x₀}
        have hle₀ : W ≤ W' := le_sup_left
        have hW_lt : W < W' := lt_of_le_of_ne hle₀ fun heq ↦ hy₀_ne (hx₀_mk ▸
          (Submodule.Quotient.mk_eq_zero W).mpr
            (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)))
        have hW'_hom : W'.IsHomogeneous ℳ :=
          Submodule.IsHomogeneous.sup hW (isHomogeneous_zSpan_singleton_of_mem hx₀_mem)
        have hmaps : ∀ z : ↥W', W.mkQ (z : M) ∈ LinearMap.range φ := by
          rintro ⟨z, hz⟩; rcases Submodule.mem_sup.mp hz with ⟨w, hw, _, hu, rfl⟩
          obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hu
          exact ⟨f, by rw [LinearMap.toSpanSingleton_apply, map_add, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add, map_smul, Submodule.mkQ_apply,
            hx₀_mk]⟩
        let qMap : ↥W' →ₗ[S] ↥(LinearMap.range φ) := (W.mkQ.domRestrict W').codRestrict _ hmaps
        let g₀ : ↥W' →ₗ[S] (S ⧸ p₀) := φ.quotKerEquivRange.symm.toLinearMap.comp qMap
        have hg₀_smul : ∀ f : S, g₀ ⟨f • x₀,
            Submodule.mem_sup_right (Submodule.smul_mem _ f (Submodule.subset_span rfl))⟩ =
              Submodule.Quotient.mk f := fun f ↦ by
          have hq : qMap ⟨f • x₀,
              Submodule.mem_sup_right (Submodule.smul_mem _ f (Submodule.subset_span rfl))⟩ =
                φ.quotKerEquivRange (Submodule.Quotient.mk f) := by
            ext; change W.mkQ (f • x₀) = f • y₀; rw [map_smul, Submodule.mkQ_apply, hx₀_mk]
          change φ.quotKerEquivRange.symm (qMap _) = _; rw [hq]
          exact φ.quotKerEquivRange.symm_apply_apply _
        obtain ⟨t', F', p', a', hF'_le, g', hF'0, hF'top, hF'_hom, hp', ha'_nn, hg'⟩ :=
          ih W' hW_lt hW'_hom
        let F : Fin (t' + 1 + 1) → Submodule S M := Fin.cases W F'
        have hF_le : ∀ j : Fin (t' + 1), F j.castSucc ≤ F j.succ :=
          Fin.cases (show W ≤ F' 0 from hF'0.symm ▸ hle₀) hF'_le
        let e0 : ↥(F' 0) ≃ₗ[S] ↥W' := LinearEquiv.ofEq (F' 0) W' hF'0
        refine ⟨t' + 1, F, Fin.cases p₀ p', Fin.cases a₀ a', hF_le,
          Fin.cases (g₀.comp e0.toLinearMap) g', rfl, hF'top, Fin.cases hW hF'_hom,
          Fin.cases ⟨hp₀_prime, hp₀_hom⟩ hp', fun hneg ↦ Fin.cases (ha₀_nn fun d hd ↦ by
            change quotientZGradedPiece ℳ W d = ⊥
            rw [quotientZGradedPiece_apply, hneg d hd, Submodule.map_bot]) (ha'_nn hneg),
          Fin.cases ?_ hg'⟩
        refine ⟨Submodule.inclusion_injective _, ?_, ?_, ?_, ?_⟩
        · intro y; induction y using Submodule.Quotient.induction_on with | H f => ?_
          refine ⟨e0.symm ⟨f • x₀,
            Submodule.mem_sup_right (Submodule.smul_mem _ f (Submodule.subset_span rfl))⟩, ?_⟩
          change g₀ (e0 (e0.symm _)) = Submodule.Quotient.mk f
          rw [LinearEquiv.apply_symm_apply, hg₀_smul f]
        · intro x; rw [Set.mem_range]; change g₀ (e0 x) = 0 ↔ _
          have hker : g₀ (e0 x) = 0 ↔ W.mkQ (x : M) = 0 := by
            change φ.quotKerEquivRange.symm (qMap (e0 x)) = 0 ↔ _
            rw [LinearEquiv.map_eq_zero_iff, Subtype.ext_iff]; rfl
          rw [hker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.property⟩
        · intro d x hx; rw [mem_submoduleZGradedPiece_iff] at hx
          obtain ⟨f, hf_eq⟩ := Submodule.Quotient.mk_surjective p₀ (g₀ (e0 x))
          have hmk_eq : W.mkQ (x : M) = f • y₀ :=
            congrArg Subtype.val ((φ.quotKerEquivRange.apply_symm_apply (qMap (e0 x))).symm.trans
              (congrArg φ.quotKerEquivRange hf_eq.symm))
          have hother : ∀ c : ℤ, c ≠ d - a₀ → (DirectSum.decompose 𝒜 f c : S) ∈ p₀ := fun c _ ↦ by
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
            change (DirectSum.decompose 𝒜 f c : S) • y₀ = 0
            rw [← coe_decompose_smul_of_mem hy₀_mem f c, ← hmk_eq]
            exact DirectSum.decompose_of_mem_ne 𝒩 (mk_mem_quotientZGradedPiece W hx) (by omega)
          have hsum : p₀.mkQ f = ∑ c ∈ (DirectSum.decompose 𝒜 f).support,
              p₀.mkQ (DirectSum.decompose 𝒜 f c : S) := by
            conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 f]
            exact map_sum p₀.mkQ _ _
          change g₀ (e0 x) ∈ shiftZGradedPiece (quotientZGradedPiece 𝒜 p₀) a₀ d
          rw [mem_shiftZGradedPiece_iff, ← hf_eq]; change p₀.mkQ f ∈ _; rw [hsum]
          refine Submodule.sum_mem _ fun c _ ↦ ?_
          by_cases hcd : c = d - a₀
          · subst hcd; exact mk_mem_quotientZGradedPiece p₀ (DirectSum.decompose 𝒜 f (d -
              a₀)).property
          · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p₀).mpr (hother c hcd)]
            exact Submodule.zero_mem _
        · intro d y hy; change y ∈ shiftZGradedPiece (quotientZGradedPiece 𝒜 p₀) a₀ d at hy
          obtain ⟨f, hf, rfl⟩ := mem_quotientZGradedPiece_iff.mp (mem_shiftZGradedPiece_iff.mp hy)
          refine ⟨e0.symm ⟨f • x₀,
            Submodule.mem_sup_right (Submodule.smul_mem _ f (Submodule.subset_span rfl))⟩, ?_, ?_⟩
          · change f • x₀ ∈ ℳ d
            simpa [vadd_eq_add] using (SetLike.GradedSMul.smul_mem hf hx₀_mem :
              f • x₀ ∈ ℳ ((d - a₀) +ᵥ a₀))
          · change g₀ (e0 (e0.symm _)) = Submodule.Quotient.mk f
            rw [LinearEquiv.apply_symm_apply, hg₀_smul f]
  obtain ⟨t, F, p, a, hF_le, g, hF0, hFtop, hF_hom, hp, ha_nn, hg⟩ :=
    hwf ⊥ (Submodule.isHomogeneous_bot ℳ)
  exact ⟨t, F, p, a, hF_le, g, hF0, hFtop, hF_hom, hp, ha_nn, hg,
    supportDim_eq_iSup_of_filtration F p hF0 hFtop hF_le g (fun j ↦ (hg j).2.1)
      (fun j ↦ (hg j).2.2.1)⟩

end PrimeFiltrationMain
end AnnihilatorAndFiltration

/-! ### 3. Concrete witness over `ℚ[X₀, X₁]` -/

section ConcreteWitness

/-- Concrete evaluation via `ringKrullDim_quotient_sup_span_X_add_one`: in `ℚ[X₀, X₁]`, the
quotient by `(X₀)` (`coordVarIdeal ℚ ({0} : Set (Fin 2))`) has Krull dimension `1`. -/
theorem ringKrullDim_quotient_coordVarIdeal_zero_fin_two_rat :
    ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ coordVarIdeal ℚ ({0} : Set (Fin 2))) = 1 := by
  have : (coordVarIdeal ℚ ({0} : Set (Fin 2))).IsPrime := isPrime_coordVarIdeal ℚ ({0} : Set _)
  have hnot : (X 1 : MvPolynomial (Fin 2) ℚ) ∉ coordVarIdeal ℚ ({0} : Set (Fin 2)) := by
    rw [mem_coordVarIdeal_iff]; intro h
    obtain ⟨j, hj, hne⟩ := h (Finsupp.single 1 1) (by rw [mem_support_iff]; simp)
    rw [Set.mem_singleton_iff] at hj; subst hj; simp at hne
  have hdrop := ringKrullDim_quotient_sup_span_X_add_one
    (isHomogeneous_zGradedPiece_coordVarIdeal ({0} : Set (Fin 2))) hnot
  have hsup : coordVarIdeal ℚ ({0} : Set (Fin 2)) ⊔
      Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} = coordVarIdeal ℚ (Set.univ : Set (Fin 2)) := by
    refine le_antisymm (sup_le (le_coordVarIdeal_univ_of_isHomogeneous_ne_top
        (isHomogeneous_zGradedPiece_coordVarIdeal _) Ideal.IsPrime.ne_top') ?_) ?_
    · rw [Ideal.span_singleton_le_iff_mem, mem_coordVarIdeal_univ_iff_coeff_zero]; simp
    · rw [coordVarIdeal_def ℚ, Ideal.span_le]; rintro _ ⟨j, _, rfl⟩
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · refine Ideal.mem_sup_left ?_; rw [coordVarIdeal_def ℚ]
        exact Ideal.subset_span (Set.mem_image_of_mem _ (Set.mem_singleton 0))
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hmax : (coordVarIdeal ℚ (Set.univ : Set (Fin 2))).IsMaximal :=
    isMaximal_coordVarIdeal_univ ℚ (Fin 2)
  let _ : Field (MvPolynomial (Fin 2) ℚ ⧸ coordVarIdeal ℚ (Set.univ : Set (Fin 2))) :=
    Ideal.Quotient.field (coordVarIdeal ℚ (Set.univ : Set (Fin 2)))
  rw [hsup, ringKrullDim_eq_zero_of_field, zero_add] at hdrop; exact hdrop.symm

/-- Concrete `ℚ[X₀, X₁]` witness for `exists_zHomogeneous_prime_filtration` on `ℚ[X₀, X₁]`. -/
theorem exists_zHomogeneous_prime_filtration_fin_two_rat :
    ∃ (t : ℕ) (F : Fin (t + 1) → Ideal (MvPolynomial (Fin 2) ℚ))
      (p : Fin t → Ideal (MvPolynomial (Fin 2) ℚ)) (a : Fin t → ℤ),
      0 < t ∧ F 0 = ⊥ ∧ F (Fin.last t) = ⊤ ∧
      (∀ k : Fin (t + 1), (F k).IsHomogeneous (zGradedPiece ℚ (Fin 2))) ∧
      (∀ j : Fin t, (p j).IsPrime ∧ (p j).IsHomogeneous (zGradedPiece ℚ (Fin 2))) ∧
      (∀ j : Fin t, 0 ≤ a j) ∧ (⨆ j : Fin t, ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ p j)) =
        ringKrullDim (MvPolynomial (Fin 2) ℚ) := by
  obtain ⟨t, F, p, a, _, _, hF0, hFtop, hF_hom, hp, ha_nn, _, hdim⟩ :=
    exists_zHomogeneous_prime_filtration (Fin 2) (zGradedPiece ℚ (Fin 2))
  have ht_pos : 0 < t := by
    by_contra! ht0; obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht0
    exact zero_ne_one ((Submodule.mem_bot (MvPolynomial (Fin 2) ℚ)).mp
      ((hF0.symm.trans hFtop).symm ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 2) ℚ) ∈ ⊥)).symm
  rw [Module.supportDim_self_eq_ringKrullDim] at hdim
  exact ⟨t, F, p, a, ht_pos, hF0, hFtop, hF_hom, hp, ha_nn fun _ hd ↦ zGradedPiece_of_neg hd,
    hdim.symm⟩

end ConcreteWitness

end MvPolynomial
