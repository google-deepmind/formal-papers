module

public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import PaperLib.RingTheory.WeylAlgebra.Presentation

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Faithfulness, Center, and Simplicity of the Weyl Algebra

This module connects the universal Weyl algebra `WeylAlgebra k σ` with the concrete polynomial
differential operator algebra `MvPolynomial.weylAlgebra k σ`, establishing faithfulness of the
polynomial representation, the abstract Poincaré–Birkhoff–Witt (PBW) linear equivalence, center
triviality in characteristic zero vs. positive characteristic, and simplicity over
characteristic-zero fields together with sharp ring and characteristic counterexamples:

- The polynomial operators `MvPolynomial.weylMulX` and `MvPolynomial.weylPderiv` form a Weyl pair
  (`MvPolynomial.isWeylPair_weylMulX_weylPderiv`), inducing the canonical representation
  `WeylAlgebra.toPolynomialEndAlgHom` onto `MvPolynomial.weylAlgebra k σ` and the surjective
  normally ordered PBW map `WeylAlgebra.pbwLinearMap` factoring `MvPolynomial.weylDiffOp`.
- Over any characteristic-zero commutative semiring `K` with cancellative addition and cancellative
  nonzero multiplication, `WeylAlgebra.pbwLinearMap` and `WeylAlgebra.toPolynomialEndAlgHom` are
  injective, yielding the PBW linear isomorphism `WeylAlgebra.pbwLinearEquiv` and the canonical
  algebra isomorphism `WeylAlgebra.toPolynomialWeylAlgEquiv`. Moreover, `WeylAlgebra k σ` is
  nontrivial over every nontrivial commutative semiring `k` (`WeylAlgebra.instNontrivial`).
- Scalar center theorems (`MvPolynomial.center_weylAlgebra_eq_bot`, `WeylAlgebra.center_eq_bot`)
  over characteristic-zero integral domains, contrasted with central $p$-th powers
  (`WeylAlgebra.X_pow_char_mem_center`, `WeylAlgebra.D_pow_char_mem_center`) and non-scalar center
  over $\mathbb{Z}/2\mathbb{Z}$ (`WeylAlgebra.center_zmod_two_ne_bot`).
- Strict total-degree drop under nonzero partial differentiation
  (`MvPolynomial.totalDegree_pderiv_lt`), simplicity of `MvPolynomial.weylAlgebra F σ` and
  `WeylAlgebra F σ` over characteristic-zero fields (`MvPolynomial.instIsSimpleRingWeylAlgebra`,
  `WeylAlgebra.instIsSimpleRing`), automatic injectivity of ring homomorphisms into nontrivial
  semirings (`WeylAlgebra.ringHom_injective_of_charZero`), and sharp non-simplicity of
  `WeylAlgebra ℤ σ` (`WeylAlgebra.not_isSimpleRing_int`) and `WeylAlgebra (ZMod 2) Unit`
  (`WeylAlgebra.not_isSimpleRing_zmod_two`).

## Main declarations

- `MvPolynomial.isWeylPair_weylMulX_weylPderiv`: polynomial coordinate multiplications and partial
  derivatives form a Weyl pair.
- `WeylAlgebra.toPolynomialEndAlgHom`, `WeylAlgebra.toPolynomialWeylAlgHom`: canonical polynomial
  operator representation of `WeylAlgebra k σ` and its codomain restriction onto
  `MvPolynomial.weylAlgebra k σ`.
- `WeylAlgebra.XMonomial`, `WeylAlgebra.ofMvPolynomialX`, `WeylAlgebra.DMonomial`,
  `WeylAlgebra.pbwLinearMap`: coordinate and differential multi-index monomials, coordinate
  polynomial embedding, and universal normally ordered PBW map.
- `WeylAlgebra.pbwLinearEquiv`, `WeylAlgebra.toPolynomialWeylAlgEquiv`: characteristic-zero PBW
  linear equivalence and algebra isomorphism `WeylAlgebra K σ ≃ₐ[K] MvPolynomial.weylAlgebra K σ`.
- `MvPolynomial.center_weylAlgebra_eq_bot`, `WeylAlgebra.center_eq_bot`: characteristic-zero
  center theorems.
- `WeylAlgebra.X_pow_char_mem_center`, `WeylAlgebra.D_pow_char_mem_center`,
  `WeylAlgebra.X_sq_notMem_bot_zmod_two`, `WeylAlgebra.center_zmod_two_ne_bot`:
  positive-characteristic central powers and non-scalar center witness.
- `MvPolynomial.totalDegree_pderiv_lt`, `MvPolynomial.instIsSimpleRingWeylAlgebra`,
  `WeylAlgebra.instIsSimpleRing`, `WeylAlgebra.ringHom_injective_of_charZero`,
  `WeylAlgebra.not_isSimpleRing_int`, `WeylAlgebra.not_isSimpleRing_zmod_two`: simplicity over
  characteristic-zero fields and sharp ring/characteristic counterexamples.

## References

* Dario Beraldo, Kevin Lin, Wyatt Reeves, *Coherent sheaves, sheared D-modules, and Hochschild
  cochains*, arXiv:2410.10692 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Faithfulness of the polynomial representation and abstract PBW isomorphism -/

/-- Over any commutative semiring `k` and index type `σ`, coordinate multiplication operators
`MvPolynomial.weylMulX` and formal partial derivative operators `MvPolynomial.weylPderiv` form a
Weyl pair in `Module.End k (MvPolynomial σ k)`. -/
theorem MvPolynomial.isWeylPair_weylMulX_weylPderiv (k σ : Type*) [CommSemiring k] :
    IsWeylPair (MvPolynomial.weylMulX k (σ := σ)) (MvPolynomial.weylPderiv k (σ := σ)) :=
  isWeylPair_iff.mpr
    ⟨MvPolynomial.weylMulX_comm k,
      MvPolynomial.weylPderiv_comm k,
      fun _ _ hij ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne k hij,
      MvPolynomial.weylPderiv_mul_weylMulX_self k⟩

namespace WeylAlgebra

section RepresentationSemiring

variable (k σ : Type*) [CommSemiring k]

/-- Over a commutative semiring `k`, the canonical $k$-algebra representation of
`WeylAlgebra k σ` by polynomial differential operators in `Module.End k (MvPolynomial σ k)`,
sending $X_i \mapsto M_{k,i}$ and $D_i \mapsto \partial_i$. -/
noncomputable def toPolynomialEndAlgHom :
    WeylAlgebra k σ →ₐ[k] Module.End k (MvPolynomial σ k) :=
  lift k ⟨(MvPolynomial.weylMulX k, MvPolynomial.weylPderiv k),
    MvPolynomial.isWeylPair_weylMulX_weylPderiv k σ⟩

/-- Over a commutative semiring `k`, definitional equality for
`WeylAlgebra.toPolynomialEndAlgHom`. -/
theorem toPolynomialEndAlgHom_def :
    toPolynomialEndAlgHom k σ =
      lift k ⟨(MvPolynomial.weylMulX k, MvPolynomial.weylPderiv k),
        MvPolynomial.isWeylPair_weylMulX_weylPderiv k σ⟩ :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, `toPolynomialEndAlgHom k σ` sends the coordinate generator
`X k i` to the coordinate multiplication operator `MvPolynomial.weylMulX k i`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_X (i : σ) :
    toPolynomialEndAlgHom k σ (X k i) = MvPolynomial.weylMulX k i := by
  rw [toPolynomialEndAlgHom_def, lift_X]

variable {σ} in
/-- Over a commutative semiring `k`, `toPolynomialEndAlgHom k σ` sends the differential generator
`D k i` to the formal partial derivative operator `MvPolynomial.weylPderiv k i`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_D (i : σ) :
    toPolynomialEndAlgHom k σ (D k i) = MvPolynomial.weylPderiv k i := by
  rw [toPolynomialEndAlgHom_def, lift_D]

/-- Over any commutative semiring `k` and index type `σ`, the range of
`toPolynomialEndAlgHom k σ` is the polynomial Weyl subalgebra `MvPolynomial.weylAlgebra k σ`. -/
theorem range_toPolynomialEndAlgHom :
    (toPolynomialEndAlgHom k σ).range = MvPolynomial.weylAlgebra k σ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    change toPolynomialEndAlgHom k σ w ∈ MvPolynomial.weylAlgebra k σ
    induction w using induction_on with
    | halg r =>
      rw [AlgHom.commutes]
      exact (MvPolynomial.weylAlgebra k σ).algebraMap_mem r
    | hX i =>
      rw [toPolynomialEndAlgHom_X]
      exact MvPolynomial.weylMulX_mem_weylAlgebra k i
    | hD i =>
      rw [toPolynomialEndAlgHom_D]
      exact MvPolynomial.weylPderiv_mem_weylAlgebra k i
    | hadd a b ha hb =>
      rw [map_add]
      exact (MvPolynomial.weylAlgebra k σ).add_mem ha hb
    | hmul a b ha hb =>
      rw [map_mul]
      exact (MvPolynomial.weylAlgebra k σ).mul_mem ha hb
  · rw [MvPolynomial.weylAlgebra_def, Algebra.adjoin_le_iff]
    intro T hT
    rcases (MvPolynomial.mem_weylGenerators_iff k).mp hT with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨X k i, toPolynomialEndAlgHom_X k i⟩
    · exact ⟨D k i, toPolynomialEndAlgHom_D k i⟩

/-- Over a commutative semiring `k`, the canonical $k$-algebra homomorphism from
`WeylAlgebra k σ` onto the polynomial Weyl subalgebra `MvPolynomial.weylAlgebra k σ`. -/
noncomputable def toPolynomialWeylAlgHom :
    WeylAlgebra k σ →ₐ[k] MvPolynomial.weylAlgebra k σ :=
  (toPolynomialEndAlgHom k σ).codRestrict (MvPolynomial.weylAlgebra k σ) fun w ↦ by
    rw [← range_toPolynomialEndAlgHom k σ]
    exact ⟨w, rfl⟩

/-- Over a commutative semiring `k`, definitional equality for
`WeylAlgebra.toPolynomialWeylAlgHom`. -/
theorem toPolynomialWeylAlgHom_def :
    toPolynomialWeylAlgHom k σ =
      (toPolynomialEndAlgHom k σ).codRestrict (MvPolynomial.weylAlgebra k σ) fun w ↦ by
        rw [← range_toPolynomialEndAlgHom k σ]
        exact ⟨w, rfl⟩ :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, coercing `toPolynomialWeylAlgHom k σ w` to
`Module.End k (MvPolynomial σ k)` yields `toPolynomialEndAlgHom k σ w`. -/
@[simp, grind =]
theorem coe_toPolynomialWeylAlgHom_apply (w : WeylAlgebra k σ) :
    (toPolynomialWeylAlgHom k σ w : Module.End k (MvPolynomial σ k)) =
      toPolynomialEndAlgHom k σ w :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, evaluating `toPolynomialWeylAlgHom k σ` on `X k i` coerces to
`MvPolynomial.weylMulX k i`. -/
theorem coe_toPolynomialWeylAlgHom_X (i : σ) :
    (toPolynomialWeylAlgHom k σ (X k i) : Module.End k (MvPolynomial σ k)) =
      MvPolynomial.weylMulX k i :=
  toPolynomialEndAlgHom_X k i

variable {σ} in
/-- Over a commutative semiring `k`, evaluating `toPolynomialWeylAlgHom k σ` on `D k i` coerces to
`MvPolynomial.weylPderiv k i`. -/
theorem coe_toPolynomialWeylAlgHom_D (i : σ) :
    (toPolynomialWeylAlgHom k σ (D k i) : Module.End k (MvPolynomial σ k)) =
      MvPolynomial.weylPderiv k i :=
  toPolynomialEndAlgHom_D k i

/-- Over any commutative semiring `k` and index type `σ`, the canonical homomorphism
`toPolynomialWeylAlgHom k σ` onto `MvPolynomial.weylAlgebra k σ` is surjective. -/
theorem toPolynomialWeylAlgHom_surjective :
    Function.Surjective (toPolynomialWeylAlgHom k σ) := by
  rintro ⟨T, hT⟩
  rw [← range_toPolynomialEndAlgHom k σ] at hT
  obtain ⟨w, rfl⟩ := hT
  exact ⟨w, rfl⟩

/-- Over any nontrivial commutative semiring `k` and index type `σ`, the universal Weyl algebra
`WeylAlgebra k σ` is nontrivial. -/
instance instNontrivial [Nontrivial k] : Nontrivial (WeylAlgebra k σ) := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have heval :
      MvPolynomial.constantCoeff (toPolynomialEndAlgHom k σ 1 (1 : MvPolynomial σ k)) =
        MvPolynomial.constantCoeff (toPolynomialEndAlgHom k σ 0 (1 : MvPolynomial σ k)) := by
    rw [h10]
  simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply] at heval
  exact one_ne_zero heval

/-! ### Coordinate polynomial embedding, differential monomials, and universal PBW map -/

private theorem pow_pairwise_commute_finset {M ι : Type*} [Monoid M] {g : ι → M}
    (hg : ∀ i j : ι, Commute (g i) (g j)) (s : Finset ι) (f : ι → ℕ) :
    (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ g i ^ f i) :=
  fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (f i) (f j)

private theorem noncommProd_pow_subset {M ι : Type*} [Monoid M] {g : ι → M}
    (hg : ∀ i j : ι, Commute (g i) (g j)) {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℕ)
    (hf : ∀ i ∈ t, i ∉ s → f i = 0) :
    s.noncommProd (fun i ↦ g i ^ f i) (pow_pairwise_commute_finset hg s f) =
      t.noncommProd (fun i ↦ g i ^ f i) (pow_pairwise_commute_finset hg t f) := by
  classical
  have hunion : s ∪ t \ s = t := Finset.union_sdiff_of_subset hst
  have hcomm_u := pow_pairwise_commute_finset hg (s ∪ t \ s) f
  calc
    s.noncommProd (fun i ↦ g i ^ f i) (pow_pairwise_commute_finset hg s f)
      = s.noncommProd (fun i ↦ g i ^ f i)
          (hcomm_u.mono (Finset.coe_subset.2 Finset.subset_union_left)) *
        (t \ s).noncommProd (fun i ↦ g i ^ f i)
          (hcomm_u.mono (Finset.coe_subset.2 Finset.subset_union_right)) := by
        rw [Finset.noncommProd_eq_pow_card (t \ s) _ _ 1, one_pow, mul_one]
        intro i hi
        rw [Finset.mem_sdiff] at hi
        simp [hf i hi.1 hi.2]
    _ = (s ∪ t \ s).noncommProd (fun i ↦ g i ^ f i) hcomm_u :=
        (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ hcomm_u).symm
    _ = t.noncommProd (fun i ↦ g i ^ f i) (pow_pairwise_commute_finset hg t f) :=
        Finset.noncommProd_congr hunion (fun _ _ ↦ rfl) _

private theorem noncommProd_pow_add {M ι : Type*} [Monoid M] {g : ι → M}
    (hg : ∀ i j : ι, Commute (g i) (g j)) (α β : ι →₀ ℕ) :
    (α + β).support.noncommProd (fun i ↦ g i ^ (α + β) i)
        (pow_pairwise_commute_finset hg (α + β).support fun i ↦ (α + β) i) =
      α.support.noncommProd (fun i ↦ g i ^ α i)
        (pow_pairwise_commute_finset hg α.support α) *
      β.support.noncommProd (fun i ↦ g i ^ β i)
        (pow_pairwise_commute_finset hg β.support β) := by
  classical
  let s : Finset ι := α.support ∪ β.support
  have hαβ := noncommProd_pow_subset hg (t := s) Finsupp.support_add (fun i ↦ (α + β) i)
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  have hα := noncommProd_pow_subset hg (t := s) Finset.subset_union_left α
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  have hβ := noncommProd_pow_subset hg (t := s) Finset.subset_union_right β
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  have hcomm_gf :
      (s : Set ι).Pairwise (fun x y : ι ↦ Commute (g x ^ β x) (g y ^ α y)) :=
    fun i _ j _ _ ↦ Commute.pow_pow (hg i j) (β i) (α j)
  rw [hαβ, hα, hβ, ← Finset.noncommProd_mul_distrib _ _
    (pow_pairwise_commute_finset hg s α)
    (pow_pairwise_commute_finset hg s β) hcomm_gf]
  exact Finset.noncommProd_congr rfl (fun _ _ ↦ by simp [pow_add]) _

variable {σ} in
/-- Over a commutative semiring `k`, powers of coordinate generators `X k i` pairwise commute on
the support of any multi-index `α : σ →₀ ℕ`. -/
theorem X_pow_pairwise_commute (α : σ →₀ ℕ) :
    (α.support : Set σ).Pairwise (Function.onFun Commute fun i : σ ↦ X k i ^ α i) :=
  fun i _ j _ _ ↦ Commute.pow_pow (commute_X i j) (α i) (α j)

variable {σ} in
/-- Over a commutative semiring `k`, the multi-index coordinate monomial
$X^\alpha = \prod_{i \in \mathrm{supp}(\alpha)} X_i^{\alpha_i}$ in `WeylAlgebra k σ` for a finitely
supported multi-index $\alpha : \sigma \to_0 \mathbb{N}$. -/
noncomputable def XMonomial (α : σ →₀ ℕ) : WeylAlgebra k σ :=
  α.support.noncommProd (fun i : σ ↦ X k i ^ α i) (X_pow_pairwise_commute k α)

variable {σ} in
/-- Over a commutative semiring `k`, definitional equality for `WeylAlgebra.XMonomial`. -/
theorem XMonomial_def (α : σ →₀ ℕ) :
    XMonomial k α =
      α.support.noncommProd (fun i : σ ↦ X k i ^ α i) (X_pow_pairwise_commute k α) :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, the zero multi-index coordinate monomial equals `1`. -/
@[simp, grind =]
theorem XMonomial_zero : XMonomial k (0 : σ →₀ ℕ) = 1 :=
  Finset.noncommProd_congr Finsupp.support_zero (fun _ _ ↦ rfl) _

variable {σ} in
/-- Over a commutative semiring `k`, multi-index coordinate monomials convert multi-index addition
into multiplication in `WeylAlgebra k σ`: $X^{\alpha + \beta} = X^\alpha X^\beta$. -/
theorem XMonomial_add (α β : σ →₀ ℕ) :
    XMonomial k (α + β) = XMonomial k α * XMonomial k β :=
  noncommProd_pow_add commute_X α β

variable {σ} in
/-- Over a commutative semiring `k`, on a single-variable multi-index `Finsupp.single i d`,
`XMonomial k` equals `X k i ^ d`. -/
@[simp, grind =]
theorem XMonomial_single (i : σ) (d : ℕ) :
    XMonomial k (Finsupp.single i d) = X k i ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [XMonomial, Finset.noncommProd_congr (Finsupp.support_single i hd) (fun _ _ ↦ rfl),
      Finset.noncommProd_singleton, Finsupp.single_eq_same]

variable {σ} in
/-- Over a commutative semiring `k`, on a unit single multi-index `Finsupp.single i 1`,
`XMonomial k` equals `X k i`. -/
theorem XMonomial_single_one (i : σ) :
    XMonomial k (Finsupp.single i 1) = X k i := by
  rw [XMonomial_single, pow_one]

/-- Over a commutative semiring `k`, the canonical $k$-algebra homomorphism embedding
`MvPolynomial σ k` into `WeylAlgebra k σ` by sending each polynomial indeterminate
`MvPolynomial.X i` to the coordinate generator `X k i`. -/
noncomputable def ofMvPolynomialX : MvPolynomial σ k →ₐ[k] WeylAlgebra k σ :=
  AddMonoidAlgebra.lift k (WeylAlgebra k σ) (σ →₀ ℕ)
    { toFun := fun x ↦ XMonomial k (Multiplicative.toAdd x)
      map_one' := XMonomial_zero k
      map_mul' := fun x y ↦ XMonomial_add k (Multiplicative.toAdd x) (Multiplicative.toAdd y) }

/-- Over a commutative semiring `k`, definitional equality for `WeylAlgebra.ofMvPolynomialX`. -/
theorem ofMvPolynomialX_def :
    ofMvPolynomialX k σ =
      AddMonoidAlgebra.lift k (WeylAlgebra k σ) (σ →₀ ℕ)
        { toFun := fun x ↦ XMonomial k (Multiplicative.toAdd x)
          map_one' := XMonomial_zero k
          map_mul' := fun x y ↦
            XMonomial_add k (Multiplicative.toAdd x) (Multiplicative.toAdd y) } :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, `ofMvPolynomialX k σ` sends a monomial
`MvPolynomial.monomial α r` to `r • XMonomial k α`. -/
@[simp, grind =]
theorem ofMvPolynomialX_monomial (α : σ →₀ ℕ) (r : k) :
    ofMvPolynomialX k σ (MvPolynomial.monomial α r) = r • XMonomial k α :=
  AddMonoidAlgebra.lift_single _ α r

variable {σ} in
/-- Over a commutative semiring `k`, `ofMvPolynomialX k σ` sends the polynomial variable
`MvPolynomial.X i` to the coordinate generator `X k i`. -/
@[simp, grind =]
theorem ofMvPolynomialX_X (i : σ) :
    ofMvPolynomialX k σ (MvPolynomial.X i) = X k i := by
  rw [MvPolynomial.X, ofMvPolynomialX_monomial, one_smul, XMonomial_single_one]

variable {σ} in
/-- Over a commutative semiring `k`, `ofMvPolynomialX k σ` maps constant polynomials
`MvPolynomial.C r` to scalars in `WeylAlgebra k σ`. -/
theorem ofMvPolynomialX_C (r : k) :
    ofMvPolynomialX k σ (MvPolynomial.C r) = algebraMap k (WeylAlgebra k σ) r :=
  (ofMvPolynomialX k σ).commutes r

variable {σ} in
/-- Over a commutative semiring `k`, commutation identity
$D_i p(X) = p(X) D_i + (\partial_i p)(X)$ in `WeylAlgebra k σ` for any polynomial
$p \in k[X_r \mid r \in \sigma]$. -/
theorem D_mul_ofMvPolynomialX (i : σ) (p : MvPolynomial σ k) :
    D k i * ofMvPolynomialX k σ p =
      ofMvPolynomialX k σ p * D k i + ofMvPolynomialX k σ (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [ofMvPolynomialX_C, MvPolynomial.pderiv_C, map_zero, add_zero, Algebra.commutes]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, mul_add, add_mul, hp, hq]
    abel
  | mul_X p j hp =>
    rw [MvPolynomial.pderiv_mul, map_mul, ofMvPolynomialX_X, map_add, map_mul, map_mul,
      ofMvPolynomialX_X]
    rcases eq_or_ne j i with rfl | hji
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, ← mul_assoc, hp, add_mul, mul_assoc,
        D_mul_X_self, mul_add, mul_one, ← mul_assoc]
      abel
    · rw [MvPolynomial.pderiv_X_of_ne hji, map_zero, mul_zero, add_zero, ← mul_assoc, hp, add_mul,
        mul_assoc, D_mul_X_of_ne hji.symm, ← mul_assoc]

variable {σ} in
/-- Over a commutative semiring `k`, `toPolynomialEndAlgHom k σ` sends an embedded coordinate
polynomial `ofMvPolynomialX k σ p` to left multiplication `LinearMap.mulLeft k p`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_ofMvPolynomialX (p : MvPolynomial σ k) :
    toPolynomialEndAlgHom k σ (ofMvPolynomialX k σ p) = LinearMap.mulLeft k p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [ofMvPolynomialX_C, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    apply LinearMap.ext
    intro q
    simp [Algebra.smul_def]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    ext r
    simp [add_mul]
  | mul_X p i hp =>
    rw [map_mul, ofMvPolynomialX_X, map_mul, hp, toPolynomialEndAlgHom_X]
    ext q
    simp

variable {σ} in
/-- Over a commutative semiring `k`, `toPolynomialEndAlgHom k σ` sends a coordinate monomial
`XMonomial k α` to left multiplication by `MvPolynomial.monomial α 1`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_XMonomial (α : σ →₀ ℕ) :
    toPolynomialEndAlgHom k σ (XMonomial k α) =
      LinearMap.mulLeft k (MvPolynomial.monomial α 1) := by
  have hX : XMonomial k α = ofMvPolynomialX k σ (MvPolynomial.monomial α 1) := by
    rw [ofMvPolynomialX_monomial, one_smul]
  rw [hX, toPolynomialEndAlgHom_ofMvPolynomialX]

variable {σ} in
/-- Over a commutative semiring `k`, powers of differential generators `D k i` pairwise commute on
the support of any multi-index `α : σ →₀ ℕ`. -/
theorem D_pow_pairwise_commute (α : σ →₀ ℕ) :
    (α.support : Set σ).Pairwise (Function.onFun Commute fun i : σ ↦ D k i ^ α i) :=
  fun i _ j _ _ ↦ Commute.pow_pow (commute_D i j) (α i) (α j)

variable {σ} in
/-- Over a commutative semiring `k`, the multi-index differential monomial
$D^\alpha = \prod_{i \in \mathrm{supp}(\alpha)} D_i^{\alpha_i}$ in `WeylAlgebra k σ` for a
finitely supported multi-index $\alpha : \sigma \to_0 \mathbb{N}$. -/
noncomputable def DMonomial (α : σ →₀ ℕ) : WeylAlgebra k σ :=
  α.support.noncommProd (fun i : σ ↦ D k i ^ α i) (D_pow_pairwise_commute k α)

variable {σ} in
/-- Over a commutative semiring `k`, definitional equality for `WeylAlgebra.DMonomial`. -/
theorem DMonomial_def (α : σ →₀ ℕ) :
    DMonomial k α =
      α.support.noncommProd (fun i : σ ↦ D k i ^ α i) (D_pow_pairwise_commute k α) :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, the zero multi-index differential monomial equals `1`. -/
@[simp, grind =]
theorem DMonomial_zero : DMonomial k (0 : σ →₀ ℕ) = 1 :=
  Finset.noncommProd_congr Finsupp.support_zero (fun _ _ ↦ rfl) _

variable {σ} in
/-- Over a commutative semiring `k`, multi-index differential monomials convert multi-index
addition into multiplication in `WeylAlgebra k σ`: $D^{\alpha + \beta} = D^\alpha D^\beta$. -/
theorem DMonomial_add (α β : σ →₀ ℕ) :
    DMonomial k (α + β) = DMonomial k α * DMonomial k β :=
  noncommProd_pow_add commute_D α β

variable {σ} in
/-- Over a commutative semiring `k`, on a single-variable multi-index `Finsupp.single i d`,
`DMonomial k` equals `D k i ^ d`. -/
@[simp, grind =]
theorem DMonomial_single (i : σ) (d : ℕ) :
    DMonomial k (Finsupp.single i d) = D k i ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [DMonomial, Finset.noncommProd_congr (Finsupp.support_single i hd) (fun _ _ ↦ rfl),
      Finset.noncommProd_singleton, Finsupp.single_eq_same]

variable {σ} in
/-- Over a commutative semiring `k`, on a unit single multi-index `Finsupp.single i 1`,
`DMonomial k` equals `D k i`. -/
theorem DMonomial_single_one (i : σ) :
    DMonomial k (Finsupp.single i 1) = D k i := by
  rw [DMonomial_single, pow_one]

variable {σ} in
/-- Over a commutative semiring `k`, `toPolynomialEndAlgHom k σ` sends a differential monomial
`DMonomial k α` to the multi-index partial derivative operator
`MvPolynomial.weylPderivMonomial k α`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_DMonomial (α : σ →₀ ℕ) :
    toPolynomialEndAlgHom k σ (DMonomial k α) = MvPolynomial.weylPderivMonomial k α := by
  classical
  induction α using Finsupp.induction with
  | zero =>
    rw [DMonomial_zero, map_one, MvPolynomial.weylPderivMonomial_zero]
  | single_add i d α _ _ ih =>
    rw [DMonomial_add, map_mul, DMonomial_single, map_pow, toPolynomialEndAlgHom_D, ih,
      MvPolynomial.weylPderivMonomial_add, MvPolynomial.weylPderivMonomial_single]

/-- Over a commutative semiring `k`, the universal normally ordered PBW $k$-linear map sending a
polynomial symbol
$\sum_\alpha c_\alpha(X) \xi^\alpha \in (\mathrm{MvPolynomial}\,\sigma\,k)[\xi_i : i \in \sigma]$ to
$\sum_\alpha c_\alpha(X) D^\alpha \in W_\sigma(k)$. -/
noncomputable def pbwLinearMap :
    MvPolynomial σ (MvPolynomial σ k) →ₗ[k] WeylAlgebra k σ :=
  (Finsupp.lsum k fun α : σ →₀ ℕ ↦
      (LinearMap.mulRight k (DMonomial k α)).comp (ofMvPolynomialX k σ).toLinearMap).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- Over a commutative semiring `k`, definitional equality for `WeylAlgebra.pbwLinearMap`. -/
theorem pbwLinearMap_def :
    pbwLinearMap k σ =
      (Finsupp.lsum k fun α : σ →₀ ℕ ↦
          (LinearMap.mulRight k (DMonomial k α)).comp (ofMvPolynomialX k σ).toLinearMap).comp
        (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap :=
  rfl

variable {σ} in
/-- Over a commutative semiring `k`, `pbwLinearMap k σ` maps a symbol monomial `monomial α p` to
`ofMvPolynomialX k σ p * DMonomial k α`. -/
@[simp, grind =]
theorem pbwLinearMap_monomial (α : σ →₀ ℕ) (p : MvPolynomial σ k) :
    pbwLinearMap k σ (MvPolynomial.monomial α p) = ofMvPolynomialX k σ p * DMonomial k α := by
  rw [pbwLinearMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum k fun β : σ →₀ ℕ ↦ (LinearMap.mulRight k (DMonomial k β)).comp
    (ofMvPolynomialX k σ).toLinearMap) (Finsupp.single α p) = _
  rw [Finsupp.lsum_single, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply]

variable {σ} in
/-- Over a commutative semiring `k`, `pbwLinearMap k σ` maps a constant PBW symbol
`MvPolynomial.C p` to `ofMvPolynomialX k σ p`. -/
@[simp, grind =]
theorem pbwLinearMap_C (p : MvPolynomial σ k) :
    pbwLinearMap k σ (MvPolynomial.C p) = ofMvPolynomialX k σ p := by
  rw [MvPolynomial.C_apply, pbwLinearMap_monomial, DMonomial_zero, mul_one]

variable {σ} in
/-- Over a commutative semiring `k`, `pbwLinearMap k σ` maps a momentum variable
`MvPolynomial.X i` to the differential generator `D k i`. -/
@[simp, grind =]
theorem pbwLinearMap_X (i : σ) :
    pbwLinearMap k σ (MvPolynomial.X i) = D k i := by
  rw [MvPolynomial.X, pbwLinearMap_monomial, map_one, one_mul, DMonomial_single_one]

variable {σ} in
/-- Over a commutative semiring `k`, `pbwLinearMap k σ` maps the identity PBW symbol `1` to `1`. -/
@[simp, grind =]
theorem pbwLinearMap_one : pbwLinearMap k σ 1 = 1 := by
  rw [← MvPolynomial.C_1, pbwLinearMap_C, map_one]

/-- Over any commutative semiring `k` and index type `σ`, composing the polynomial representation
`toPolynomialEndAlgHom k σ` with the universal PBW map `pbwLinearMap k σ` yields the concrete
differential operator map `MvPolynomial.weylDiffOp k σ`. -/
theorem toPolynomialEndAlgHom_comp_pbwLinearMap :
    (toPolynomialEndAlgHom k σ).toLinearMap.comp (pbwLinearMap k σ) =
      MvPolynomial.weylDiffOp k σ := by
  apply LinearMap.ext
  intro c
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, pbwLinearMap_monomial, map_mul,
      toPolynomialEndAlgHom_ofMvPolynomialX, toPolynomialEndAlgHom_DMonomial,
      MvPolynomial.weylDiffOp_monomial]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

variable {σ} in
/-- Over a commutative semiring `k`, evaluating `toPolynomialEndAlgHom k σ` on `pbwLinearMap k σ c`
yields `MvPolynomial.weylDiffOp k σ c`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_pbwLinearMap (c : MvPolynomial σ (MvPolynomial σ k)) :
    toPolynomialEndAlgHom k σ (pbwLinearMap k σ c) = MvPolynomial.weylDiffOp k σ c :=
  LinearMap.congr_fun (toPolynomialEndAlgHom_comp_pbwLinearMap k σ) c

variable {σ} in
private theorem X_mul_pbwLinearMap (i : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    X k i * pbwLinearMap k σ c = pbwLinearMap k σ (MvPolynomial.C (MvPolynomial.X i) * c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.C_mul_monomial, pbwLinearMap_monomial, pbwLinearMap_monomial, map_mul,
      ofMvPolynomialX_X, mul_assoc]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add, mul_add, mul_add, map_add, ih₁, ih₂]

variable {σ} in
private theorem D_mul_pbwLinearMap (i : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    D k i * pbwLinearMap k σ c =
      pbwLinearMap k σ (MvPolynomial.X i * c + MvPolynomial.weylSymbolMapPDeriv k i c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.weylSymbolMapPDeriv_monomial, map_add, pbwLinearMap_monomial,
      pbwLinearMap_monomial, pbwLinearMap_monomial, ← mul_assoc, D_mul_ofMvPolynomialX, add_mul,
      mul_assoc, ← DMonomial_single_one k i, ← DMonomial_add]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add (pbwLinearMap k σ), mul_add, ih₁, ih₂, ← map_add (pbwLinearMap k σ)]
    congr 1
    rw [mul_add, map_add (MvPolynomial.weylSymbolMapPDeriv k i)]
    abel

/-- Over any commutative semiring `k` and index type `σ`, the universal normally ordered PBW map
`pbwLinearMap k σ` is surjective onto `WeylAlgebra k σ`. -/
theorem pbwLinearMap_surjective :
    Function.Surjective (pbwLinearMap k σ) := by
  have hclosed :
      ∀ w : WeylAlgebra k σ, ∀ c : MvPolynomial σ (MvPolynomial σ k),
        w * pbwLinearMap k σ c ∈ LinearMap.range (pbwLinearMap k σ) := by
    intro w
    induction w using induction_on with
    | halg r =>
      intro c
      refine ⟨r • c, ?_⟩
      rw [LinearMap.map_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    | hX i =>
      exact fun c ↦ ⟨MvPolynomial.C (MvPolynomial.X i) * c, (X_mul_pbwLinearMap k i c).symm⟩
    | hD i =>
      exact fun c ↦ ⟨MvPolynomial.X i * c + MvPolynomial.weylSymbolMapPDeriv k i c,
        (D_mul_pbwLinearMap k i c).symm⟩
    | hadd a b iha ihb =>
      intro c
      rw [add_mul]
      exact Submodule.add_mem _ (iha c) (ihb c)
    | hmul a b iha ihb =>
      intro c
      obtain ⟨c', hc'⟩ := ihb c
      rw [mul_assoc, ← hc']
      exact iha c'
  intro w
  have hw : w ∈ LinearMap.range (pbwLinearMap k σ) := by
    simpa only [pbwLinearMap_one, mul_one] using hclosed w 1
  exact hw

end RepresentationSemiring

section FaithfulnessCharZero

variable (K σ : Type*) [CommSemiring K] [IsCancelAdd K] [IsCancelMulZero K] [CharZero K]

/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, the universal PBW map `pbwLinearMap K σ` is injective. -/
theorem pbwLinearMap_injective :
    Function.Injective (pbwLinearMap K σ) := by
  intro c₁ c₂ heq
  apply MvPolynomial.weylDiffOp_injective K σ
  rw [← toPolynomialEndAlgHom_pbwLinearMap, ← toPolynomialEndAlgHom_pbwLinearMap, heq]

/-- **Faithfulness of the polynomial representation**: over any characteristic-zero commutative
semiring `K` with cancellative addition and cancellative nonzero multiplication, the canonical
polynomial representation `toPolynomialEndAlgHom K σ` of `WeylAlgebra K σ` is injective. -/
theorem toPolynomialEndAlgHom_injective :
    Function.Injective (toPolynomialEndAlgHom K σ) := by
  intro w₁ w₂ heq
  obtain ⟨c₁, rfl⟩ := pbwLinearMap_surjective K σ w₁
  obtain ⟨c₂, rfl⟩ := pbwLinearMap_surjective K σ w₂
  rw [toPolynomialEndAlgHom_pbwLinearMap, toPolynomialEndAlgHom_pbwLinearMap] at heq
  rw [MvPolynomial.weylDiffOp_injective K σ heq]

/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, `toPolynomialWeylAlgHom K σ` is injective. -/
theorem toPolynomialWeylAlgHom_injective :
    Function.Injective (toPolynomialWeylAlgHom K σ) := by
  intro w₁ w₂ heq
  exact toPolynomialEndAlgHom_injective K σ (congrArg Subtype.val heq)

/-- **Abstract PBW linear isomorphism**: over any characteristic-zero commutative semiring `K` with
cancellative addition and cancellative nonzero multiplication, `pbwLinearMap K σ` upgrades to a
`K`-linear equivalence `MvPolynomial σ (MvPolynomial σ K) ≃ₗ[K] WeylAlgebra K σ` for every index
type `σ`. -/
noncomputable def pbwLinearEquiv :
    MvPolynomial σ (MvPolynomial σ K) ≃ₗ[K] WeylAlgebra K σ :=
  LinearEquiv.ofBijective (pbwLinearMap K σ)
    ⟨pbwLinearMap_injective K σ, pbwLinearMap_surjective K σ⟩

/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, definitional equality for `WeylAlgebra.pbwLinearEquiv`. -/
theorem pbwLinearEquiv_def :
    pbwLinearEquiv K σ =
      LinearEquiv.ofBijective (pbwLinearMap K σ)
        ⟨pbwLinearMap_injective K σ, pbwLinearMap_surjective K σ⟩ :=
  rfl

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, applying `pbwLinearEquiv K σ` coincides with
`pbwLinearMap K σ`. -/
@[simp, grind =]
theorem pbwLinearEquiv_apply (c : MvPolynomial σ (MvPolynomial σ K)) :
    pbwLinearEquiv K σ c = pbwLinearMap K σ c :=
  rfl

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, applying `pbwLinearMap K σ` to `(pbwLinearEquiv K σ).symm w`
recovers `w`. -/
@[simp, grind =]
theorem pbwLinearMap_pbwLinearEquiv_symm_apply (w : WeylAlgebra K σ) :
    pbwLinearMap K σ ((pbwLinearEquiv K σ).symm w) = w :=
  (pbwLinearEquiv K σ).apply_symm_apply w

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, applying `(pbwLinearEquiv K σ).symm` to `pbwLinearMap K σ c`
recovers `c`. -/
@[simp, grind =]
theorem pbwLinearEquiv_symm_pbwLinearMap_apply (c : MvPolynomial σ (MvPolynomial σ K)) :
    (pbwLinearEquiv K σ).symm (pbwLinearMap K σ c) = c :=
  (pbwLinearEquiv K σ).symm_apply_apply c

/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, the canonical $K$-algebra isomorphism between the universal
Weyl algebra `WeylAlgebra K σ` and the polynomial differential operator algebra
`MvPolynomial.weylAlgebra K σ` for every index type `σ`. -/
noncomputable def toPolynomialWeylAlgEquiv :
    WeylAlgebra K σ ≃ₐ[K] MvPolynomial.weylAlgebra K σ :=
  AlgEquiv.ofBijective (toPolynomialWeylAlgHom K σ)
    ⟨toPolynomialWeylAlgHom_injective K σ, toPolynomialWeylAlgHom_surjective K σ⟩

/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, definitional equality for
`WeylAlgebra.toPolynomialWeylAlgEquiv`. -/
theorem toPolynomialWeylAlgEquiv_def :
    toPolynomialWeylAlgEquiv K σ =
      AlgEquiv.ofBijective (toPolynomialWeylAlgHom K σ)
        ⟨toPolynomialWeylAlgHom_injective K σ, toPolynomialWeylAlgHom_surjective K σ⟩ :=
  rfl

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, coercing `toPolynomialWeylAlgEquiv K σ w` to
`Module.End K (MvPolynomial σ K)` yields `toPolynomialEndAlgHom K σ w`. -/
@[grind =]
theorem coe_toPolynomialWeylAlgEquiv_apply (w : WeylAlgebra K σ) :
    (toPolynomialWeylAlgEquiv K σ w : Module.End K (MvPolynomial σ K)) =
      toPolynomialEndAlgHom K σ w :=
  rfl

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, applying `toPolynomialWeylAlgEquiv K σ` coincides with
`toPolynomialWeylAlgHom K σ`. -/
@[simp, grind =]
theorem toPolynomialWeylAlgEquiv_apply (w : WeylAlgebra K σ) :
    toPolynomialWeylAlgEquiv K σ w = toPolynomialWeylAlgHom K σ w :=
  rfl

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, applying `toPolynomialWeylAlgHom K σ` to
`(toPolynomialWeylAlgEquiv K σ).symm T` recovers `T`. -/
@[simp, grind =]
theorem toPolynomialWeylAlgHom_toPolynomialWeylAlgEquiv_symm_apply
    (T : MvPolynomial.weylAlgebra K σ) :
    toPolynomialWeylAlgHom K σ ((toPolynomialWeylAlgEquiv K σ).symm T) = T :=
  (toPolynomialWeylAlgEquiv K σ).apply_symm_apply T

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, applying `(toPolynomialWeylAlgEquiv K σ).symm` to
`toPolynomialWeylAlgHom K σ w` recovers `w`. -/
@[simp, grind =]
theorem toPolynomialWeylAlgEquiv_symm_toPolynomialWeylAlgHom_apply (w : WeylAlgebra K σ) :
    (toPolynomialWeylAlgEquiv K σ).symm (toPolynomialWeylAlgHom K σ w) = w :=
  (toPolynomialWeylAlgEquiv K σ).symm_apply_apply w

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, `(toPolynomialWeylAlgEquiv K σ).symm` maps the bundled
coordinate multiplication operator `MvPolynomial.weylMulX K i` back to `X K i`. -/
@[simp, grind =]
theorem toPolynomialWeylAlgEquiv_symm_mk_X (i : σ)
    (h : MvPolynomial.weylMulX K i ∈ MvPolynomial.weylAlgebra K σ) :
    (toPolynomialWeylAlgEquiv K σ).symm ⟨MvPolynomial.weylMulX K i, h⟩ = X K i :=
  (toPolynomialWeylAlgEquiv K σ).injective <| Subtype.ext <| by simp

variable {σ} in
/-- Over any characteristic-zero commutative semiring `K` with cancellative addition and
cancellative nonzero multiplication, `(toPolynomialWeylAlgEquiv K σ).symm` maps the bundled
formal partial derivative operator `MvPolynomial.weylPderiv K i` back to `D K i`. -/
@[simp, grind =]
theorem toPolynomialWeylAlgEquiv_symm_mk_D (i : σ)
    (h : MvPolynomial.weylPderiv K i ∈ MvPolynomial.weylAlgebra K σ) :
    (toPolynomialWeylAlgEquiv K σ).symm ⟨MvPolynomial.weylPderiv K i, h⟩ = D K i :=
  (toPolynomialWeylAlgEquiv K σ).injective <| Subtype.ext <| by simp

end FaithfulnessCharZero

end WeylAlgebra

/-! ### Center of the Weyl algebra in characteristic zero and positive characteristic -/

/-- Over any characteristic-zero commutative ring `K` with no zero divisors (i.e., any
characteristic-zero integral domain) and any index type `σ`, the center of the polynomial Weyl
algebra `MvPolynomial.weylAlgebra K σ` is the scalar subalgebra `⊥`. -/
theorem MvPolynomial.center_weylAlgebra_eq_bot (K σ : Type*) [CommRing K] [NoZeroDivisors K]
    [CharZero K] :
    Subalgebra.center K (MvPolynomial.weylAlgebra K σ) = ⊥ := by
  refine le_antisymm (fun T hT ↦ ?_) bot_le
  rw [Subalgebra.mem_center_iff] at hT
  let c : MvPolynomial σ (MvPolynomial σ K) :=
    (MvPolynomial.weylDiffOpLinearEquiv K σ).symm T
  have hcT : MvPolynomial.weylDiffOp K σ c = (T : Module.End K (MvPolynomial σ K)) :=
    MvPolynomial.weylDiffOp_weylDiffOpLinearEquiv_symm_apply K T
  have hpderiv_c : ∀ i : σ, MvPolynomial.pderiv i c = 0 := by
    intro i
    apply MvPolynomial.weylDiffOp_injective K σ
    rw [map_zero, ← MvPolynomial.weylDiffOp_mul_weylMulX_sub_weylMulX_mul, hcT]
    have hcomm := congrArg Subtype.val
      (hT ⟨MvPolynomial.weylMulX K i, MvPolynomial.weylMulX_mem_weylAlgebra K i⟩)
    exact sub_eq_zero.mpr hcomm.symm
  obtain ⟨p, hp⟩ := MvPolynomial.forall_pderiv_eq_zero_iff.mp hpderiv_c
  have hTp : (T : Module.End K (MvPolynomial σ K)) = LinearMap.mulLeft K p := by
    rw [← hcT, hp, MvPolynomial.weylDiffOp_C]
  have hpderiv_p : ∀ i : σ, MvPolynomial.pderiv i p = 0 := by
    intro i
    have hcomm := congrArg Subtype.val
      (hT ⟨MvPolynomial.weylPderiv K i, MvPolynomial.weylPderiv_mem_weylAlgebra K i⟩)
    change MvPolynomial.weylPderiv K i * (T : Module.End K (MvPolynomial σ K)) =
      (T : Module.End K (MvPolynomial σ K)) * MvPolynomial.weylPderiv K i at hcomm
    rw [hTp, MvPolynomial.weylPderiv_mul_mulLeft] at hcomm
    have hzero : LinearMap.mulLeft K (MvPolynomial.pderiv i p) = 0 :=
      add_eq_left.mp hcomm
    simpa only [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] using
      LinearMap.congr_fun hzero 1
  obtain ⟨r, rfl⟩ := MvPolynomial.forall_pderiv_eq_zero_iff.mp hpderiv_p
  rw [Algebra.mem_bot]
  refine ⟨r, Subtype.ext ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one, hTp]
  ext q
  simp [Algebra.smul_def]

/-- Over any characteristic-zero commutative ring `K` with no zero divisors (i.e., any
characteristic-zero integral domain) and any index type `σ`, the center of the universal Weyl
algebra `WeylAlgebra K σ` is the scalar subalgebra `⊥`. -/
theorem WeylAlgebra.center_eq_bot (K σ : Type*) [CommRing K] [NoZeroDivisors K] [CharZero K] :
    Subalgebra.center K (WeylAlgebra K σ) = ⊥ := by
  have hmap := Subalgebra.map_center_eq (WeylAlgebra.toPolynomialWeylAlgEquiv K σ)
  rw [MvPolynomial.center_weylAlgebra_eq_bot K σ] at hmap
  refine le_antisymm (fun w hw ↦ ?_) bot_le
  have hmem :
      WeylAlgebra.toPolynomialWeylAlgEquiv K σ w ∈
        (⊥ : Subalgebra K (MvPolynomial.weylAlgebra K σ)) := by
    rw [← hmap]
    exact Subalgebra.mem_map.mpr ⟨w, hw, rfl⟩
  rw [Algebra.mem_bot] at hmem ⊢
  obtain ⟨r, hr⟩ := hmem
  refine ⟨r, (WeylAlgebra.toPolynomialWeylAlgEquiv K σ).injective ?_⟩
  rwa [AlgEquiv.commutes]

/-- Over any commutative ring `R` of characteristic `p`, every $p$-th power $X_i^p$ of a coordinate
generator belongs to the center of `WeylAlgebra R σ`. -/
theorem WeylAlgebra.X_pow_char_mem_center (R : Type*) [CommRing R] (p : ℕ) [CharP R p]
    {σ : Type*} (i : σ) :
    WeylAlgebra.X R i ^ p ∈ Subalgebra.center R (WeylAlgebra R σ) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  change Commute w (WeylAlgebra.X R i ^ p)
  induction w using WeylAlgebra.induction_on with
  | halg r =>
    exact Algebra.commutes r _
  | hX j =>
    exact (WeylAlgebra.commute_X j i).pow_right p
  | hD j =>
    rcases eq_or_ne j i with rfl | hji
    · change WeylAlgebra.D R j * WeylAlgebra.X R j ^ p = WeylAlgebra.X R j ^ p * WeylAlgebra.D R j
      rw [WeylAlgebra.D_mul_X_pow_self, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero,
        zero_smul, add_zero]
    · exact (WeylAlgebra.commute_D_X_of_ne hji).pow_right p
  | hadd a b iha ihb =>
    exact iha.add_left ihb
  | hmul a b iha ihb =>
    exact iha.mul_left ihb

/-- Over any commutative ring `R` of characteristic `p`, every $p$-th power $D_i^p$ of a
differential generator belongs to the center of `WeylAlgebra R σ`. -/
theorem WeylAlgebra.D_pow_char_mem_center (R : Type*) [CommRing R] (p : ℕ) [CharP R p]
    {σ : Type*} (i : σ) :
    WeylAlgebra.D R i ^ p ∈ Subalgebra.center R (WeylAlgebra R σ) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  change Commute w (WeylAlgebra.D R i ^ p)
  induction w using WeylAlgebra.induction_on with
  | halg r =>
    exact Algebra.commutes r _
  | hX j =>
    rcases eq_or_ne j i with rfl | hji
    · change WeylAlgebra.X R j * WeylAlgebra.D R j ^ p = WeylAlgebra.D R j ^ p * WeylAlgebra.X R j
      rw [WeylAlgebra.D_pow_mul_X_self, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero,
        zero_smul, add_zero]
    · exact ((WeylAlgebra.commute_D_X_of_ne hji.symm).symm).pow_right p
  | hD j =>
    exact (WeylAlgebra.commute_D j i).pow_right p
  | hadd a b iha ihb =>
    exact iha.add_left ihb
  | hmul a b iha ihb =>
    exact iha.mul_left ihb

/-- Over $\mathbb{Z}/2\mathbb{Z}$ on a singleton index type `Unit`, the central element $X^2$ does
not lie in the scalar subalgebra `⊥` of `WeylAlgebra (ZMod 2) Unit`. -/
theorem WeylAlgebra.X_sq_notMem_bot_zmod_two :
    WeylAlgebra.X (ZMod 2) () ^ 2 ∉
      (⊥ : Subalgebra (ZMod 2) (WeylAlgebra (ZMod 2) Unit)) := by
  rw [Algebra.mem_bot]
  rintro ⟨r, hr⟩
  have heval := LinearMap.congr_fun
    (congrArg (WeylAlgebra.toPolynomialEndAlgHom (ZMod 2) Unit) hr) 1
  rw [AlgHom.commutes, map_pow, WeylAlgebra.toPolynomialEndAlgHom_X, sq,
    mul_apply_eq_comp, MvPolynomial.weylMulX_apply, MvPolynomial.weylMulX_apply, mul_one,
    ← sq] at heval
  have hcoeff :=
    congrArg (fun q : MvPolynomial Unit (ZMod 2) ↦ q.coeff (Finsupp.single () 2)) heval
  have hleft :
      ((algebraMap (ZMod 2) (Module.End (ZMod 2) (MvPolynomial Unit (ZMod 2))) r 1).coeff
        (Finsupp.single () 2)) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    simp
  have hright :
      ((MvPolynomial.X () : MvPolynomial Unit (ZMod 2)) ^ 2).coeff (Finsupp.single () 2) = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  rw [hleft, hright] at hcoeff
  exact zero_ne_one hcoeff

/-- Over $\mathbb{Z}/2\mathbb{Z}$ on `Unit`, the center of `WeylAlgebra (ZMod 2) Unit` is strictly
larger than the scalar subalgebra `⊥`. -/
theorem WeylAlgebra.center_zmod_two_ne_bot :
    Subalgebra.center (ZMod 2) (WeylAlgebra (ZMod 2) Unit) ≠ ⊥ := by
  intro hbot
  have hmem := WeylAlgebra.X_pow_char_mem_center (ZMod 2) 2 ()
  rw [hbot] at hmem
  exact WeylAlgebra.X_sq_notMem_bot_zmod_two hmem

/-! ### Simplicity of the Weyl algebra over characteristic-zero fields and sharpness -/

/-- Over any commutative semiring `R`, whenever a formal partial derivative
`MvPolynomial.pderiv i f` of `f : MvPolynomial σ R` is nonzero, its total degree is strictly
smaller than the total degree of `f`. -/
theorem MvPolynomial.totalDegree_pderiv_lt {R σ : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {i : σ} (hf : MvPolynomial.pderiv i f ≠ 0) :
    (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
  have hpos : 0 < f.totalDegree := by
    by_contra! hle
    have hzero : f.totalDegree = 0 := Nat.eq_zero_of_le_zero hle
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero, MvPolynomial.pderiv_C] at hf
    exact hf rfl
  exact (MvPolynomial.totalDegree_pderiv_le i f).trans_lt (Nat.sub_lt hpos zero_lt_one)

section SimplicityCharZero

private theorem MvPolynomial.exists_ne_zero_mulLeft_mem_ideal {F σ : Type*} [Field F] [CharZero F]
    {I : TwoSidedIdeal (MvPolynomial.weylAlgebra F σ)}
    (d : ℕ) :
    ∀ {c : MvPolynomial σ (MvPolynomial σ F)},
      c ≠ 0 → c.totalDegree = d →
      (⟨MvPolynomial.weylDiffOp F σ c, MvPolynomial.weylDiffOp_mem_weylAlgebra F c⟩ :
        MvPolynomial.weylAlgebra F σ) ∈ I →
      ∃ p : MvPolynomial σ F, p ≠ 0 ∧
        (⟨LinearMap.mulLeft F p, MvPolynomial.mulLeft_mem_weylAlgebra F p⟩ :
          MvPolynomial.weylAlgebra F σ) ∈ I := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro c hc0 hdeg hcI
    rcases eq_or_ne d 0 with rfl | hd
    · have hcC : c = MvPolynomial.C (c.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
      have hp0 : c.coeff 0 ≠ 0 := by
        intro h0
        rw [hcC, h0, map_zero] at hc0
        exact hc0 rfl
      refine ⟨c.coeff 0, hp0, ?_⟩
      have heq :
          (⟨LinearMap.mulLeft F (c.coeff 0), MvPolynomial.mulLeft_mem_weylAlgebra F (c.coeff 0)⟩ :
            MvPolynomial.weylAlgebra F σ) =
          ⟨MvPolynomial.weylDiffOp F σ c, MvPolynomial.weylDiffOp_mem_weylAlgebra F c⟩ := by
        apply Subtype.ext
        change LinearMap.mulLeft F (c.coeff 0) = MvPolynomial.weylDiffOp F σ c
        conv_rhs => rw [hcC, MvPolynomial.weylDiffOp_C]
      rwa [heq]
    · have hnotC : ¬ ∃ p : MvPolynomial σ F, c = MvPolynomial.C p := by
        rintro ⟨p, rfl⟩
        rw [MvPolynomial.totalDegree_C] at hdeg
        exact hd hdeg.symm
      have hex : ∃ i : σ, MvPolynomial.pderiv i c ≠ 0 := by
        by_contra! hall
        exact hnotC (MvPolynomial.forall_pderiv_eq_zero_iff.mp hall)
      obtain ⟨i, hi⟩ := hex
      have hlt : (MvPolynomial.pderiv i c).totalDegree < d :=
        hdeg ▸ MvPolynomial.totalDegree_pderiv_lt hi
      let xi : MvPolynomial.weylAlgebra F σ :=
        ⟨MvPolynomial.weylMulX F i, MvPolynomial.weylMulX_mem_weylAlgebra F i⟩
      let Tc : MvPolynomial.weylAlgebra F σ :=
        ⟨MvPolynomial.weylDiffOp F σ c, MvPolynomial.weylDiffOp_mem_weylAlgebra F c⟩
      have hcomm_mem : Tc * xi - xi * Tc ∈ I :=
        I.sub_mem (I.mul_mem_right Tc xi hcI) (I.mul_mem_left xi Tc hcI)
      have hcomm_eq :
          (⟨MvPolynomial.weylDiffOp F σ (MvPolynomial.pderiv i c),
            MvPolynomial.weylDiffOp_mem_weylAlgebra F (MvPolynomial.pderiv i c)⟩ :
              MvPolynomial.weylAlgebra F σ) = Tc * xi - xi * Tc := by
        apply Subtype.ext
        exact (MvPolynomial.weylDiffOp_mul_weylMulX_sub_weylMulX_mul F i c).symm
      rw [← hcomm_eq] at hcomm_mem
      exact ih _ hlt hi rfl hcomm_mem

private theorem MvPolynomial.exists_ne_zero_scalar_mem_ideal {F σ : Type*} [Field F] [CharZero F]
    {I : TwoSidedIdeal (MvPolynomial.weylAlgebra F σ)}
    (m : ℕ) :
    ∀ {p : MvPolynomial σ F},
      p ≠ 0 → p.totalDegree = m →
      (⟨LinearMap.mulLeft F p, MvPolynomial.mulLeft_mem_weylAlgebra F p⟩ :
        MvPolynomial.weylAlgebra F σ) ∈ I →
      ∃ r : F, r ≠ 0 ∧ algebraMap F (MvPolynomial.weylAlgebra F σ) r ∈ I := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp0 hdeg hpI
    rcases eq_or_ne m 0 with rfl | hm
    · have hpC : p = MvPolynomial.C (p.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
      have hr0 : p.coeff 0 ≠ 0 := by
        intro h0
        rw [hpC, h0, map_zero] at hp0
        exact hp0 rfl
      refine ⟨p.coeff 0, hr0, ?_⟩
      have heq :
          algebraMap F (MvPolynomial.weylAlgebra F σ) (p.coeff 0) =
            ⟨LinearMap.mulLeft F p, MvPolynomial.mulLeft_mem_weylAlgebra F p⟩ := by
        apply Subtype.ext
        rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one, hpC]
        apply LinearMap.ext
        intro q
        simp [Algebra.smul_def]
      rwa [heq]
    · have hnotC : ¬ ∃ r : F, p = MvPolynomial.C r := by
        rintro ⟨r, rfl⟩
        rw [MvPolynomial.totalDegree_C] at hdeg
        exact hm hdeg.symm
      have hex : ∃ i : σ, MvPolynomial.pderiv i p ≠ 0 := by
        by_contra! hall
        exact hnotC (MvPolynomial.forall_pderiv_eq_zero_iff.mp hall)
      obtain ⟨i, hi⟩ := hex
      have hlt : (MvPolynomial.pderiv i p).totalDegree < m :=
        hdeg ▸ MvPolynomial.totalDegree_pderiv_lt hi
      let di : MvPolynomial.weylAlgebra F σ :=
        ⟨MvPolynomial.weylPderiv F i, MvPolynomial.weylPderiv_mem_weylAlgebra F i⟩
      let Lp : MvPolynomial.weylAlgebra F σ :=
        ⟨LinearMap.mulLeft F p, MvPolynomial.mulLeft_mem_weylAlgebra F p⟩
      have hcomm_mem : di * Lp - Lp * di ∈ I :=
        I.sub_mem (I.mul_mem_left di Lp hpI) (I.mul_mem_right Lp di hpI)
      have hcomm_eq :
          (⟨LinearMap.mulLeft F (MvPolynomial.pderiv i p),
            MvPolynomial.mulLeft_mem_weylAlgebra F (MvPolynomial.pderiv i p)⟩ :
              MvPolynomial.weylAlgebra F σ) = di * Lp - Lp * di := by
        apply Subtype.ext
        change LinearMap.mulLeft F (MvPolynomial.pderiv i p) =
          MvPolynomial.weylPderiv F i * LinearMap.mulLeft F p -
            LinearMap.mulLeft F p * MvPolynomial.weylPderiv F i
        rw [MvPolynomial.weylPderiv_mul_mulLeft, add_sub_cancel_left]
      rw [← hcomm_eq] at hcomm_mem
      exact ih _ hlt hi rfl hcomm_mem

/-- Over any characteristic-zero field `F` and index type `σ`, the polynomial Weyl algebra
`MvPolynomial.weylAlgebra F σ` is a simple ring. -/
instance MvPolynomial.instIsSimpleRingWeylAlgebra (F σ : Type*) [Field F] [CharZero F] :
    IsSimpleRing (MvPolynomial.weylAlgebra F σ) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨T, hTI, hT0 : T ≠ 0⟩ :=
    exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  let c : MvPolynomial σ (MvPolynomial σ F) :=
    (MvPolynomial.weylDiffOpLinearEquiv F σ).symm T
  have hc0 : c ≠ 0 := by
    intro h0
    apply hT0
    apply (MvPolynomial.weylDiffOpLinearEquiv F σ).symm.injective
    rwa [map_zero]
  have hcT :
      (⟨MvPolynomial.weylDiffOp F σ c, MvPolynomial.weylDiffOp_mem_weylAlgebra F c⟩ :
        MvPolynomial.weylAlgebra F σ) = T := by
    apply Subtype.ext
    exact MvPolynomial.weylDiffOp_weylDiffOpLinearEquiv_symm_apply F T
  rw [← hcT] at hTI
  obtain ⟨p, hp0, hpI⟩ :=
    MvPolynomial.exists_ne_zero_mulLeft_mem_ideal c.totalDegree hc0 rfl hTI
  obtain ⟨r, hr0, hrI⟩ :=
    MvPolynomial.exists_ne_zero_scalar_mem_ideal p.totalDegree hp0 rfl hpI
  have hinv :=
    I.mul_mem_left (algebraMap F (MvPolynomial.weylAlgebra F σ) r⁻¹)
      (algebraMap F (MvPolynomial.weylAlgebra F σ) r) hrI
  rwa [← map_mul, inv_mul_cancel₀ hr0, map_one] at hinv

/-- **Simplicity of the Weyl algebra**: over any characteristic-zero field `F` and index type `σ`,
the universal Weyl algebra `WeylAlgebra F σ` is a simple ring. -/
instance WeylAlgebra.instIsSimpleRing (F σ : Type*) [Field F] [CharZero F] :
    IsSimpleRing (WeylAlgebra F σ) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨w, hwI, hw0 : w ≠ 0⟩ :=
    exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  let e := WeylAlgebra.toPolynomialWeylAlgEquiv F σ
  let J : TwoSidedIdeal (MvPolynomial.weylAlgebra F σ) := I.comap e.symm.toRingHom
  have hewI : e w ∈ J := by
    rw [TwoSidedIdeal.mem_comap]
    change e.symm (e w) ∈ I
    rwa [e.symm_apply_apply]
  have hew0 : e w ≠ 0 := fun h0 ↦ hw0 (e.injective (h0.trans (map_zero e).symm))
  have h1J : (1 : MvPolynomial.weylAlgebra F σ) ∈ J :=
    IsSimpleRing.one_mem_of_ne_zero_mem J hew0 hewI
  rwa [TwoSidedIdeal.mem_comap, map_one] at h1J

/-- Over any characteristic-zero field `F` and index type `σ`, every unital ring homomorphism from
`WeylAlgebra F σ` into a nontrivial non-associative semiring `S` is injective. -/
theorem WeylAlgebra.ringHom_injective_of_charZero (F σ S : Type*) [Field F] [CharZero F]
    [NonAssocSemiring S] [Nontrivial S] (f : WeylAlgebra F σ →+* S) :
    Function.Injective f :=
  f.injective

end SimplicityCharZero

section SimplicityCounterexamples

/-- Sharpness of the field hypothesis in `WeylAlgebra.instIsSimpleRing`: over the integers `ℤ`,
`WeylAlgebra ℤ σ` is not a simple ring for any index type `σ`. -/
theorem WeylAlgebra.not_isSimpleRing_int (σ : Type*) :
    ¬ IsSimpleRing (WeylAlgebra ℤ σ) := by
  intro hsimple
  let q : WeylAlgebra ℤ σ →ₐ[ℤ] WeylAlgebra (ZMod 2) σ :=
    WeylAlgebra.lift ℤ ⟨(WeylAlgebra.X (ZMod 2), WeylAlgebra.D (ZMod 2)),
      WeylAlgebra.isWeylPair_X_D (ZMod 2) σ⟩
  have hinj : Function.Injective q.toRingHom := q.toRingHom.injective
  have hq2 : q.toRingHom 2 = q.toRingHom 0 := by
    rw [map_ofNat, map_zero]
    rw [show (2 : WeylAlgebra (ZMod 2) σ) = algebraMap (ZMod 2) (WeylAlgebra (ZMod 2) σ) 2 by
      rw [map_ofNat]]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, map_zero]
  have h2ne0 : (2 : WeylAlgebra ℤ σ) ≠ 0 := by
    intro h20
    have heval :
        MvPolynomial.constantCoeff
          (WeylAlgebra.toPolynomialEndAlgHom ℤ σ 2 (1 : MvPolynomial σ ℤ)) =
        MvPolynomial.constantCoeff
          (WeylAlgebra.toPolynomialEndAlgHom ℤ σ 0 (1 : MvPolynomial σ ℤ)) := by
      rw [h20]
    simp only [map_ofNat, map_zero, LinearMap.zero_apply] at heval
    have htwo :
        MvPolynomial.constantCoeff
          ((2 : Module.End ℤ (MvPolynomial σ ℤ)) (1 : MvPolynomial σ ℤ)) = 2 := by
      have h21 : (2 : Module.End ℤ (MvPolynomial σ ℤ)) 1 = (2 : MvPolynomial σ ℤ) := by
        rw [show (2 : Module.End ℤ (MvPolynomial σ ℤ)) = 1 + 1 from one_add_one_eq_two.symm,
          LinearMap.add_apply, one_apply_eq_self, one_add_one_eq_two]
      rw [h21, show (2 : MvPolynomial σ ℤ) = MvPolynomial.C 2 by simp,
        MvPolynomial.constantCoeff_C]
    rw [htwo] at heval
    exact (by decide : (2 : ℤ) ≠ 0) heval
  exact h2ne0 (hinj hq2)

/-- Sharpness of the characteristic-zero hypothesis in `WeylAlgebra.instIsSimpleRing`: over the
field `ZMod 2` on `Unit`, `WeylAlgebra (ZMod 2) Unit` is not a simple ring. -/
theorem WeylAlgebra.not_isSimpleRing_zmod_two :
    ¬ IsSimpleRing (WeylAlgebra (ZMod 2) Unit) := by
  intro hsimple
  let μ : WeylAlgebra (ZMod 2) Unit →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    WeylAlgebra.lift (ZMod 2) ⟨(charTwoMatrixX, charTwoMatrixD), isWeylPair_charTwoMatrix⟩
  have hinj : Function.Injective μ.toRingHom := μ.toRingHom.injective
  have hμX2 : μ.toRingHom (WeylAlgebra.X (ZMod 2) () ^ 2) = μ.toRingHom 0 := by
    change μ (WeylAlgebra.X (ZMod 2) () ^ 2) = μ 0
    rw [map_pow, map_zero, WeylAlgebra.lift_X, charTwoMatrixX_sq]
  have hX2ne0 : WeylAlgebra.X (ZMod 2) () ^ 2 ≠ 0 := by
    intro h0
    apply WeylAlgebra.X_sq_notMem_bot_zmod_two
    rw [h0]
    exact (⊥ : Subalgebra (ZMod 2) (WeylAlgebra (ZMod 2) Unit)).zero_mem
  exact hX2ne0 (hinj hμX2)

end SimplicityCounterexamples
