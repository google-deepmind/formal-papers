module

public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.CharP.Lemmas

import PaperLib.Algebra.CharP.GeometricPower
import TauCeti.Algebra.Lie.Restricted.Jacobson

/-!
# Universal PBW Basis, Base Change, Total Degree Filtration, and Jacobson Commutator Powers

This module upgrades the Poincaré–Birkhoff–Witt (PBW) theory of `WeylAlgebra k σ` to arbitrary
commutative semirings and commutative rings (including positive characteristic and mixed/nilpotent
base rings such as truncated Witt vectors), develops functorial ring-homomorphism base change,
introduces the PBW total degree filtration together with its commutator degree drop and integral
domain consequences, and establishes the iterated adjoint binomial expansion and Jacobson's
$p$-th power commutator formula in prime characteristic.

## Main declarations

- `WeylAlgebra.symbolMulX`, `WeylAlgebra.symbolDeriv`, `WeylAlgebra.isWeylPair_symbol`,
  `WeylAlgebra.symbolEndAlgHom`: characteristic-free Weyl pair and $k$-algebra representation on
  the PBW symbol space `MvPolynomial σ (MvPolynomial σ k)`.
- `WeylAlgebra.pbwLinearMap_injective_of_commSemiring`, `WeylAlgebra.pbwLinearMap_bijective`,
  `WeylAlgebra.universalPbwLinearEquiv`, `WeylAlgebra.pbwCoordsLinearEquiv`,
  `WeylAlgebra.universalPbwBasis`, `WeylAlgebra.instModuleFree`,
  `WeylAlgebra.ofMvPolynomialX_injective`, `WeylAlgebra.algebraMap_injective`,
  `WeylAlgebra.instCharP`: characteristic-free PBW isomorphism, monomial basis, freeness, and
  characteristic preservation over any commutative semiring `k`.
- `WeylAlgebra.gen`, `WeylAlgebra.symplecticScalar`, `WeylAlgebra.lie_gen_gen`,
  `WeylAlgebra.algHomOfGen`, `WeylAlgebra.ringHom_ext`: unified symplectic generators and universal
  lift / extensionality principles.
- `WeylAlgebra.mapRingHom`, `WeylAlgebra.mapRingEquiv`,
  `WeylAlgebra.repr_universalPbwBasis_mapRingHom`, `WeylAlgebra.mapRingHom_surjective`,
  `WeylAlgebra.mapRingHom_injective_iff`, `WeylAlgebra.mem_ker_mapRingHom_iff`: functorial scalar
  base change along ring homomorphisms and PBW coordinate compatibility.
- `WeylAlgebra.totalDegree`, `WeylAlgebra.pbwDegreeLE`, `WeylAlgebra.mul_mem_pbwDegreeLE`,
  `WeylAlgebra.universalPbwBasis_mul_sub_mem_pbwDegreeLE`, `WeylAlgebra.lie_mem_pbwDegreeLE`,
  `WeylAlgebra.totalDegree_lie_le`, `WeylAlgebra.homogeneousSlice`, `WeylAlgebra.totalDegree_mul`,
  `WeylAlgebra.totalDegree_pow`, `WeylAlgebra.instNoZeroDivisors`,
  `WeylAlgebra.instIsDomainUniversal`: PBW total degree filtration, normal-ordering congruence,
  commutator degree drop by `2`, exact degree additivity, and integral domain structure.
- `Ring.lie_iterate_expChar_pow_sub_one`, `Ring.lie_iterate_char_sub_one`,
  `Ring.add_pow_char_of_commute_lie_iterate`, `Ring.add_pow_char_of_commute_ad`: iterated adjoint
  geometric expansion and Jacobson's $p$-th power commutator formula, together with
  positive-characteristic witnesses on `WeylAlgebra (ZMod 2) Unit`.

## References

* K. R. W. Jones, *On Quantization, the Generalized Schr\"odinger Equation and Classical
  Mechanics*, arXiv:1212.6784 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace WeylAlgebra
section UniversalPBW
variable (k σ : Type*) [CommSemiring k]
/-- Over a commutative semiring `k`, the coordinate operator on `MvPolynomial σ (MvPolynomial σ k)`
acting by left multiplication by `MvPolynomial.C (MvPolynomial.X i)`. -/
noncomputable def symbolMulX (i : σ) : Module.End k (MvPolynomial σ (MvPolynomial σ k)) :=
  LinearMap.mulLeft k (MvPolynomial.C (MvPolynomial.X i))

/-- Definitional equality for `WeylAlgebra.symbolMulX`. -/
theorem symbolMulX_def (i : σ) :
    symbolMulX k σ i = LinearMap.mulLeft k (MvPolynomial.C (MvPolynomial.X i)) := rfl

variable {σ} in
@[simp, grind =] theorem symbolMulX_apply (i : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    symbolMulX k σ i c = MvPolynomial.C (MvPolynomial.X i) * c := rfl

/-- Over a commutative semiring `k`, the differential operator on
`MvPolynomial σ (MvPolynomial σ k)` combining left multiplication by `MvPolynomial.X i` with
coefficientwise partial differentiation `MvPolynomial.weylSymbolMapPDeriv k i`. -/
noncomputable def symbolDeriv (i : σ) : Module.End k (MvPolynomial σ (MvPolynomial σ k)) :=
  LinearMap.mulLeft k (MvPolynomial.X i) + MvPolynomial.weylSymbolMapPDeriv k i

/-- Definitional equality for `WeylAlgebra.symbolDeriv`. -/
theorem symbolDeriv_def (i : σ) :
    symbolDeriv k σ i =
      LinearMap.mulLeft k (MvPolynomial.X i) + MvPolynomial.weylSymbolMapPDeriv k i := rfl

variable {σ} in
@[simp, grind =] theorem symbolDeriv_apply (i : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    symbolDeriv k σ i c = MvPolynomial.X i * c + MvPolynomial.weylSymbolMapPDeriv k i c := rfl

variable {k σ} in
private lemma weylSymbolMapPDeriv_X_mul (i j : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.X j * c) =
      MvPolynomial.X j * MvPolynomial.weylSymbolMapPDeriv k i c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.weylSymbolMapPDeriv_monomial, MvPolynomial.weylSymbolMapPDeriv_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  | add c₁ c₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]

variable {k σ} in
private lemma weylSymbolMapPDeriv_comm (i j : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.weylSymbolMapPDeriv k j c) =
      MvPolynomial.weylSymbolMapPDeriv k j (MvPolynomial.weylSymbolMapPDeriv k i c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p => simp [MvPolynomial.pderiv_comm i j p]
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]

variable {k σ} in
private lemma weylSymbolMapPDeriv_C_X_mul_of_ne {i j : σ} (hij : i ≠ j)
    (c : MvPolynomial σ (MvPolynomial σ k)) :
    MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.C (MvPolynomial.X j) * c) =
      MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.weylSymbolMapPDeriv k i c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.C_mul_monomial, MvPolynomial.weylSymbolMapPDeriv_monomial,
      MvPolynomial.weylSymbolMapPDeriv_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hij.symm, zero_mul, zero_add]
  | add c₁ c₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]

variable {k σ} in
private lemma weylSymbolMapPDeriv_C_X_mul_self (i : σ) (c : MvPolynomial σ (MvPolynomial σ k)) :
    MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.C (MvPolynomial.X i) * c) =
      MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.weylSymbolMapPDeriv k i c + c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [MvPolynomial.C_mul_monomial, MvPolynomial.weylSymbolMapPDeriv_monomial,
      MvPolynomial.weylSymbolMapPDeriv_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, map_add, add_comm]
  | add c₁ c₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]; abel

/-- Over any commutative semiring `k` and index type `σ`, `symbolMulX k σ` and `symbolDeriv k σ`
form a Weyl pair in `Module.End k (MvPolynomial σ (MvPolynomial σ k))`. -/
theorem isWeylPair_symbol : IsWeylPair (symbolMulX k σ) (symbolDeriv k σ) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;>
    apply LinearMap.ext <;> intro c
  · simp [mul_left_comm]
  · simp only [mul_apply_eq_comp, symbolDeriv_apply, map_add, weylSymbolMapPDeriv_X_mul,
      weylSymbolMapPDeriv_comm i j, mul_left_comm (MvPolynomial.X i)]; abel
  · simp only [mul_apply_eq_comp, symbolMulX_apply, symbolDeriv_apply,
      weylSymbolMapPDeriv_C_X_mul_of_ne hij, mul_add, mul_left_comm]
  · simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, symbolMulX_apply,
      symbolDeriv_apply, weylSymbolMapPDeriv_C_X_mul_self, mul_add, mul_left_comm]; abel

/-- Over any commutative semiring `k` and index type `σ`, the characteristic-free $k$-algebra
representation of `WeylAlgebra k σ` on `MvPolynomial σ (MvPolynomial σ k)`. -/
noncomputable def symbolEndAlgHom :
    WeylAlgebra k σ →ₐ[k] Module.End k (MvPolynomial σ (MvPolynomial σ k)) :=
  lift k ⟨(symbolMulX k σ, symbolDeriv k σ), isWeylPair_symbol k σ⟩

/-- Definitional equality for `WeylAlgebra.symbolEndAlgHom`. -/
theorem symbolEndAlgHom_def :
    symbolEndAlgHom k σ = lift k ⟨(symbolMulX k σ, symbolDeriv k σ), isWeylPair_symbol k σ⟩ := rfl

variable {σ} in
@[simp, grind =] theorem symbolEndAlgHom_X (i : σ) :
    symbolEndAlgHom k σ (X k i) = symbolMulX k σ i := lift_X _ i

variable {σ} in
@[simp, grind =] theorem symbolEndAlgHom_D (i : σ) :
    symbolEndAlgHom k σ (D k i) = symbolDeriv k σ i := lift_D _ i

variable {σ} in
@[simp, grind =] theorem symbolEndAlgHom_ofMvPolynomialX (p : MvPolynomial σ k) :
    symbolEndAlgHom k σ (ofMvPolynomialX k σ p) = LinearMap.mulLeft k (MvPolynomial.C p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [ofMvPolynomialX_C, AlgHom.commutes]; ext c; simp [Algebra.smul_def]
  | add p q hp hq => rw [map_add, map_add, hp, hq]; ext c; simp [add_mul]
  | mul_X p i hp => rw [map_mul, ofMvPolynomialX_X, map_mul, hp, symbolEndAlgHom_X]; ext c; simp

variable {σ} in
private lemma symbolDeriv_pow_monomial_one (i : σ) (d : ℕ) (α : σ →₀ ℕ) :
    (symbolDeriv k σ i ^ d) (MvPolynomial.monomial α 1) =
      MvPolynomial.monomial (α + Finsupp.single i d) 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, symbolDeriv_apply,
      MvPolynomial.weylSymbolMapPDeriv_monomial, Derivation.map_one_eq_zero, map_zero, add_zero,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      add_comm (Finsupp.single i 1), add_assoc, Finsupp.single_add]

variable {σ} in
@[simp, grind =] theorem symbolEndAlgHom_DMonomial_one (α : σ →₀ ℕ) :
    symbolEndAlgHom k σ (DMonomial k α) 1 = MvPolynomial.monomial α 1 := by
  classical
  induction α using Finsupp.induction with
  | zero =>
    rw [DMonomial_zero, map_one (symbolEndAlgHom k σ), one_apply_eq_self,
      MvPolynomial.monomial_zero', MvPolynomial.C_1]
  | single_add i d α _ _ ih =>
    rw [DMonomial_add, map_mul, mul_apply_eq_comp, ih, DMonomial_single, map_pow,
      symbolEndAlgHom_D, symbolDeriv_pow_monomial_one, add_comm α]

/-- Evaluating `symbolEndAlgHom k σ (pbwLinearMap k σ c)` on `1` recovers `c` over any commutative
semiring `k`. -/
@[simp, grind =] theorem symbolEndAlgHom_pbwLinearMap_one (c : MvPolynomial σ (MvPolynomial σ k)) :
    symbolEndAlgHom k σ (pbwLinearMap k σ c) 1 = c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [pbwLinearMap_monomial, map_mul, mul_apply_eq_comp, symbolEndAlgHom_DMonomial_one,
      symbolEndAlgHom_ofMvPolynomialX, LinearMap.mulLeft_apply, MvPolynomial.C_mul_monomial,
      mul_one]
  | add c₁ c₂ ih₁ ih₂ => rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂]

/-- **Characteristic-free PBW injectivity**: over any commutative semiring `k` and index type `σ`,
`pbwLinearMap k σ` is injective. -/
theorem pbwLinearMap_injective_of_commSemiring : Function.Injective (pbwLinearMap k σ) :=
  Function.LeftInverse.injective (g := fun w ↦ symbolEndAlgHom k σ w 1)
    (symbolEndAlgHom_pbwLinearMap_one k σ)

/-- **Characteristic-free PBW bijectivity**: over any commutative semiring `k` and index type `σ`,
`pbwLinearMap k σ` is bijective. -/
theorem pbwLinearMap_bijective : Function.Bijective (pbwLinearMap k σ) :=
  ⟨pbwLinearMap_injective_of_commSemiring k σ, pbwLinearMap_surjective k σ⟩

/-- **Characteristic-free universal PBW linear equivalence**: over any commutative semiring `k` and
index type `σ`, `pbwLinearMap k σ` upgrades to `MvPolynomial σ (MvPolynomial σ k) ≃ₗ[k]
WeylAlgebra k σ`. -/
noncomputable def universalPbwLinearEquiv :
    MvPolynomial σ (MvPolynomial σ k) ≃ₗ[k] WeylAlgebra k σ :=
  LinearEquiv.ofBijective (pbwLinearMap k σ) (pbwLinearMap_bijective k σ)

/-- Definitional equality for `WeylAlgebra.universalPbwLinearEquiv`. -/
theorem universalPbwLinearEquiv_def :
    universalPbwLinearEquiv k σ =
      LinearEquiv.ofBijective (pbwLinearMap k σ) (pbwLinearMap_bijective k σ) := rfl

variable {σ} in
@[simp, grind =] theorem universalPbwLinearEquiv_apply (c : MvPolynomial σ (MvPolynomial σ k)) :
    universalPbwLinearEquiv k σ c = pbwLinearMap k σ c := rfl

variable {σ} in
@[simp, grind =] theorem pbwLinearMap_universalPbwLinearEquiv_symm_apply (w : WeylAlgebra k σ) :
    pbwLinearMap k σ ((universalPbwLinearEquiv k σ).symm w) = w :=
  (universalPbwLinearEquiv k σ).apply_symm_apply w

variable {σ} in
@[simp, grind =]
theorem universalPbwLinearEquiv_symm_pbwLinearMap_apply (c : MvPolynomial σ (MvPolynomial σ k)) :
    (universalPbwLinearEquiv k σ).symm (pbwLinearMap k σ c) = c :=
  (universalPbwLinearEquiv k σ).symm_apply_apply c

/-- Explicit inverse formula for `universalPbwLinearEquiv`: `(universalPbwLinearEquiv k σ).symm w`
equals `symbolEndAlgHom k σ w 1`. -/
theorem universalPbwLinearEquiv_symm_eq_symbolEndAlgHom_one (w : WeylAlgebra k σ) :
    (universalPbwLinearEquiv k σ).symm w = symbolEndAlgHom k σ w 1 := by
  conv_rhs => rw [← pbwLinearMap_universalPbwLinearEquiv_symm_apply k w,
    symbolEndAlgHom_pbwLinearMap_one]

/-- Over any commutative semiring `k`, `ofMvPolynomialX k σ` is injective. -/
theorem ofMvPolynomialX_injective : Function.Injective (ofMvPolynomialX k σ) := fun _ _ hpq ↦
  MvPolynomial.C_injective σ (MvPolynomial σ k) <|
    pbwLinearMap_injective_of_commSemiring k σ (by simpa only [pbwLinearMap_C] using hpq)

/-- Over any commutative semiring `k`, `algebraMap k (WeylAlgebra k σ)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (WeylAlgebra k σ)) := fun _ _ hrs ↦
  MvPolynomial.C_injective σ k <|
    ofMvPolynomialX_injective k σ (by simpa only [ofMvPolynomialX_C] using hrs)

/-- Over any commutative semiring `k` of characteristic `p`, `WeylAlgebra k σ` has characteristic
`p`. -/
instance instCharP (p : ℕ) [CharP k p] : CharP (WeylAlgebra k σ) p where
  cast_eq_zero_iff n := by
    rw [← map_natCast (algebraMap k (WeylAlgebra k σ)),
      ← map_zero (algebraMap k (WeylAlgebra k σ)),
      (algebraMap_injective k σ).eq_iff, CharP.cast_eq_zero_iff k p n]

/-- Coordinate $k$-linear isomorphism identifying `WeylAlgebra k σ` with
`((σ →₀ ℕ) × (σ →₀ ℕ)) →₀ k`. -/
noncomputable def pbwCoordsLinearEquiv :
    WeylAlgebra k σ ≃ₗ[k] (((σ →₀ ℕ) × (σ →₀ ℕ)) →₀ k) :=
  (universalPbwLinearEquiv k σ).symm.trans <|
    (AddMonoidAlgebra.coeffLinearEquiv k).trans <|
      (Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv k)).trans <|
        (Finsupp.curryLinearEquiv k).symm.trans
          (Finsupp.domLCongr (Equiv.prodComm (σ →₀ ℕ) (σ →₀ ℕ)))

/-- Definitional equality for `WeylAlgebra.pbwCoordsLinearEquiv`. -/
theorem pbwCoordsLinearEquiv_def :
    pbwCoordsLinearEquiv k σ =
      (universalPbwLinearEquiv k σ).symm.trans
        ((AddMonoidAlgebra.coeffLinearEquiv k).trans
          ((Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv k)).trans
            ((Finsupp.curryLinearEquiv k).symm.trans
              (Finsupp.domLCongr (Equiv.prodComm (σ →₀ ℕ) (σ →₀ ℕ)))))) := rfl

/-- **Universal PBW basis**: over any commutative semiring `k` and index type `σ`, the normally
ordered monomials `XMonomial k α * DMonomial k β` form a $k$-basis of `WeylAlgebra k σ`. -/
noncomputable def universalPbwBasis :
    Module.Basis ((σ →₀ ℕ) × (σ →₀ ℕ)) k (WeylAlgebra k σ) :=
  Module.Basis.ofRepr (pbwCoordsLinearEquiv k σ)

/-- Definitional equality for `WeylAlgebra.universalPbwBasis`. -/
theorem universalPbwBasis_def :
    universalPbwBasis k σ = Module.Basis.ofRepr (pbwCoordsLinearEquiv k σ) := rfl

variable {σ} in
@[simp, grind =] theorem repr_universalPbwBasis_pbwLinearMap (c : MvPolynomial σ (MvPolynomial σ k))
    (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    (universalPbwBasis k σ).repr (pbwLinearMap k σ c) p = (c.coeff p.2).coeff p.1 := by
  rcases p with ⟨α, β⟩
  change pbwCoordsLinearEquiv k σ (pbwLinearMap k σ c) (α, β) = (c.coeff β).coeff α
  rw [pbwCoordsLinearEquiv_def]
  simp only [LinearEquiv.trans_apply, universalPbwLinearEquiv_symm_pbwLinearMap_apply,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.curryLinearEquiv_symm_apply]; rfl

variable {σ} in
@[simp, grind =] theorem universalPbwBasis_apply (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    universalPbwBasis k σ p = XMonomial k p.1 * DMonomial k p.2 := by
  rcases p with ⟨α, β⟩; apply (universalPbwBasis k σ).repr.injective; ext ⟨γ, δ⟩
  have hmon : XMonomial k α * DMonomial k β =
      pbwLinearMap k σ (MvPolynomial.monomial β (MvPolynomial.monomial α 1)) := by
    rw [pbwLinearMap_monomial, ofMvPolynomialX_monomial, one_smul]
  rw [Module.Basis.repr_self, hmon, repr_universalPbwBasis_pbwLinearMap]
  classical
  rcases eq_or_ne δ β with rfl | hδβ
  · rcases eq_or_ne γ α with rfl | hγα <;> simp [*]
  · simp [hδβ]

/-- Over any commutative semiring `k` and index type `σ`, `WeylAlgebra k σ` is a free $k$-module. -/
instance instModuleFree : Module.Free k (WeylAlgebra k σ) :=
  Module.Free.of_basis (universalPbwBasis k σ)

end UniversalPBW

section SymplecticSemiring
variable (k : Type*) [CommSemiring k] {σ : Type*}
/-- Unified symplectic generator family `σ ⊕ σ → WeylAlgebra k σ` over `[CommSemiring k]`, sending
`Sum.inl i` to `X k i` and `Sum.inr i` to `D k i`. -/
def gen : σ ⊕ σ → WeylAlgebra k σ := Sum.elim (X k) (D k)

/-- Definitional equality for `WeylAlgebra.gen`. -/
theorem gen_def : gen k (σ := σ) = Sum.elim (X k) (D k) := rfl

@[simp, grind =] theorem gen_inl (i : σ) : gen k (Sum.inl i) = X k i := rfl

@[simp, grind =] theorem gen_inr (i : σ) : gen k (Sum.inr i) = D k i := rfl

/-- The range of `WeylAlgebra.gen k` coincides with `WeylAlgebra.generators k σ`. -/
theorem range_gen (σ : Type*) : Set.range (gen k (σ := σ)) = generators k σ :=
  Set.Sum.elim_range (X k) (D k)

variable {k} in
/-- Two $k$-algebra homomorphisms out of `WeylAlgebra k σ` agree if they agree on `gen k`. -/
theorem algHom_ext_gen {A : Type*} [Semiring A] [Algebra k A]
    {f g : WeylAlgebra k σ →ₐ[k] A} (h : ∀ s : σ ⊕ σ, f (gen k s) = g (gen k s)) : f = g :=
  algHom_ext (fun i ↦ h (Sum.inl i)) (fun i ↦ h (Sum.inr i))

variable {k} in
/-- Two ring homomorphisms out of `WeylAlgebra k σ` agree if they agree on base scalars and on all
unified generators `gen k s`. -/
@[ext (iff := false)]
theorem ringHom_ext {A : Type*} [Semiring A] {f g : WeylAlgebra k σ →+* A}
    (halg : ∀ r : k, f (algebraMap k (WeylAlgebra k σ) r) = g (algebraMap k (WeylAlgebra k σ) r))
    (hgen : ∀ s : σ ⊕ σ, f (gen k s) = g (gen k s)) : f = g := by
  ext w; induction w using induction_on with
  | halg r => exact halg r
  | hX i => exact hgen (Sum.inl i)
  | hD i => exact hgen (Sum.inr i)
  | hadd _ _ iha ihb => simp [iha, ihb]
  | hmul _ _ iha ihb => simp [iha, ihb]

end SymplecticSemiring

section SymplecticRing
variable (R : Type*) [CommRing R] {σ : Type*}
/-- Standard symplectic matrix scalar $\omega_{i,j} \in R$ on $\sigma \oplus \sigma$ over a
commutative ring `R`, equal to `-1` on `(Sum.inl l, Sum.inr l)`, `1` on `(Sum.inr l, Sum.inl l)`,
and `0` otherwise. -/
noncomputable def symplecticScalar (i j : σ ⊕ σ) : R := by
  classical
  exact match i, j with
  | Sum.inl l₁, Sum.inr l₂ => if l₁ = l₂ then -1 else 0
  | Sum.inr l₁, Sum.inl l₂ => if l₁ = l₂ then 1 else 0
  | _, _ => 0

/-- Explicit formula for `WeylAlgebra.symplecticScalar` when `[DecidableEq σ]`. -/
theorem symplecticScalar_def [DecidableEq σ] (i j : σ ⊕ σ) :
    symplecticScalar R i j =
      match i, j with
      | Sum.inl l₁, Sum.inr l₂ => if l₁ = l₂ then -1 else 0
      | Sum.inr l₁, Sum.inl l₂ => if l₁ = l₂ then 1 else 0
      | _, _ => 0 := by
  rcases i with l₁ | l₁ <;> rcases j with l₂ | l₂ <;> simp [symplecticScalar]

@[simp, grind =] theorem symplecticScalar_inl_inl (l₁ l₂ : σ) :
    symplecticScalar R (Sum.inl l₁) (Sum.inl l₂) = 0 := rfl

@[simp, grind =] theorem symplecticScalar_inr_inr (l₁ l₂ : σ) :
    symplecticScalar R (Sum.inr l₁) (Sum.inr l₂) = 0 := rfl

@[simp, grind =] theorem symplecticScalar_inl_inr_self (l : σ) :
    symplecticScalar R (Sum.inl l) (Sum.inr l) = -1 := by simp [symplecticScalar]

@[simp, grind =] theorem symplecticScalar_inr_inl_self (l : σ) :
    symplecticScalar R (Sum.inr l) (Sum.inl l) = 1 := by simp [symplecticScalar]

@[simp, grind =] theorem symplecticScalar_self (i : σ ⊕ σ) : symplecticScalar R i i = 0 := by
  rcases i with l | l <;> simp

/-- Off-diagonal vanishing of `symplecticScalar` on `(Sum.inl l₁, Sum.inr l₂)` for `l₁ ≠ l₂`. -/
theorem symplecticScalar_inl_inr_of_ne {l₁ l₂ : σ} (h : l₁ ≠ l₂) :
    symplecticScalar R (Sum.inl l₁) (Sum.inr l₂) = 0 := by simp [symplecticScalar, h]

/-- Off-diagonal vanishing of `symplecticScalar` on `(Sum.inr l₁, Sum.inl l₂)` for `l₁ ≠ l₂`. -/
theorem symplecticScalar_inr_inl_of_ne {l₁ l₂ : σ} (h : l₁ ≠ l₂) :
    symplecticScalar R (Sum.inr l₁) (Sum.inl l₂) = 0 := by simp [symplecticScalar, h]

/-- Skew-symmetry $\omega_{j,i} = -\omega_{i,j}$ of `WeylAlgebra.symplecticScalar`. -/
theorem symplecticScalar_swap (i j : σ ⊕ σ) :
    symplecticScalar R j i = -symplecticScalar R i j := by
  rcases i with l₁ | l₁ <;> rcases j with l₂ | l₂
  · simp
  · rcases eq_or_ne l₁ l₂ with rfl | h <;>
      simp [*, symplecticScalar_inl_inr_of_ne, symplecticScalar_inr_inl_of_ne, Ne.symm]
  · rcases eq_or_ne l₁ l₂ with rfl | h <;>
      simp [*, symplecticScalar_inl_inr_of_ne, symplecticScalar_inr_inl_of_ne, Ne.symm]
  · simp

/-- Symplectic commutator relation `[gen R i, gen R j] = algebraMap R _ (symplecticScalar R i j)`
in `WeylAlgebra R σ` over `[CommRing R]`. -/
@[simp, grind =] theorem lie_gen_gen (i j : σ ⊕ σ) :
    ⁅gen R i, gen R j⁆ = algebraMap R (WeylAlgebra R σ) (symplecticScalar R i j) := by
  rcases i with l₁ | l₁ <;> rcases j with l₂ | l₂
  · simp [Ring.lie_def, X_mul_X]
  · rcases eq_or_ne l₁ l₂ with rfl | h
    · simp only [gen_inl, gen_inr, symplecticScalar_inl_inr_self, map_neg, map_one, Ring.lie_def,
        D_mul_X_self]; abel
    · simp [Ring.lie_def, symplecticScalar_inl_inr_of_ne R h, (D_mul_X_of_ne h.symm).symm]
  · rcases eq_or_ne l₁ l₂ with rfl | h
    · simp [Ring.lie_def, D_mul_X_sub_X_mul_D_self]
    · simp [Ring.lie_def, symplecticScalar_inr_inl_of_ne R h, D_mul_X_of_ne h]
  · simp [Ring.lie_def, D_mul_D]

/-- Over a commutative ring `R`, a family `z : σ ⊕ σ → A` in an $R$-algebra `A` splits into a Weyl
pair `(z ∘ Sum.inl, z ∘ Sum.inr)` if and only if its commutators match `symplecticScalar R`. -/
theorem isWeylPair_iff_lie_eq_symplecticScalar {A : Type*} [Ring A] [Algebra R A]
    {z : σ ⊕ σ → A} :
    IsWeylPair (z ∘ Sum.inl) (z ∘ Sum.inr) ↔
      ∀ i j : σ ⊕ σ, ⁅z i, z j⁆ = algebraMap R A (symplecticScalar R i j) := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun l₁ l₂ ↦ ?_, fun l₁ l₂ ↦ ?_, fun l₁ l₂ hne ↦ ?_, fun l ↦ ?_⟩⟩
  · rcases i with l₁ | l₁ <;> rcases j with l₂ | l₂
    · simpa [Ring.lie_def] using sub_eq_zero.mpr (h.x_mul_x l₁ l₂)
    · rcases eq_or_ne l₁ l₂ with rfl | hne
      · simp only [symplecticScalar_inl_inr_self, map_neg, map_one, Ring.lie_def]
        have hd := h.d_mul_x_self l₁; simp only [Function.comp_apply] at hd; rw [hd]; abel
      · simpa [Ring.lie_def, symplecticScalar_inl_inr_of_ne R hne] using
          sub_eq_zero.mpr (h.d_mul_x_of_ne hne.symm).symm
    · rcases eq_or_ne l₁ l₂ with rfl | hne
      · simpa [Ring.lie_def] using h.d_mul_x_sub_x_mul_d_self l₁
      · simpa [Ring.lie_def, symplecticScalar_inr_inl_of_ne R hne] using
          sub_eq_zero.mpr (h.d_mul_x_of_ne hne)
    · simpa [Ring.lie_def] using sub_eq_zero.mpr (h.d_mul_d l₁ l₂)
  · exact sub_eq_zero.mp (by simpa [Ring.lie_def] using h (Sum.inl l₁) (Sum.inl l₂))
  · exact sub_eq_zero.mp (by simpa [Ring.lie_def] using h (Sum.inr l₁) (Sum.inr l₂))
  · exact sub_eq_zero.mp (by
      simpa [Ring.lie_def, symplecticScalar_inr_inl_of_ne R hne] using h (Sum.inr l₁) (Sum.inl l₂))
  · exact eq_add_of_sub_eq' (by simpa [Ring.lie_def] using h (Sum.inr l) (Sum.inl l))

/-- Universal $R$-algebra lift out of `WeylAlgebra R σ` induced by `z : σ ⊕ σ → A` satisfying
`[z i, z j] = algebraMap R A (symplecticScalar R i j)`. -/
def algHomOfGen {A : Type*} [Ring A] [Algebra R A] (z : σ ⊕ σ → A)
    (hz : ∀ i j : σ ⊕ σ, ⁅z i, z j⁆ = algebraMap R A (symplecticScalar R i j)) :
    WeylAlgebra R σ →ₐ[R] A :=
  lift R ⟨(z ∘ Sum.inl, z ∘ Sum.inr), (isWeylPair_iff_lie_eq_symplecticScalar R).mpr hz⟩

/-- Definitional equality for `WeylAlgebra.algHomOfGen`. -/
theorem algHomOfGen_def {A : Type*} [Ring A] [Algebra R A] (z : σ ⊕ σ → A)
    (hz : ∀ i j : σ ⊕ σ, ⁅z i, z j⁆ = algebraMap R A (symplecticScalar R i j)) :
    algHomOfGen R z hz =
      lift R ⟨(z ∘ Sum.inl, z ∘ Sum.inr), (isWeylPair_iff_lie_eq_symplecticScalar R).mpr hz⟩ := rfl

@[simp, grind =] theorem algHomOfGen_gen {A : Type*} [Ring A] [Algebra R A] (z : σ ⊕ σ → A)
    (hz : ∀ i j : σ ⊕ σ, ⁅z i, z j⁆ = algebraMap R A (symplecticScalar R i j)) (i : σ ⊕ σ) :
    algHomOfGen R z hz (gen R i) = z i := by rcases i with l | l <;> simp [algHomOfGen_def]

@[simp, grind =] theorem algHomOfGen_X {A : Type*} [Ring A] [Algebra R A] (z : σ ⊕ σ → A)
    (hz : ∀ i j : σ ⊕ σ, ⁅z i, z j⁆ = algebraMap R A (symplecticScalar R i j)) (i : σ) :
    algHomOfGen R z hz (X R i) = z (Sum.inl i) := algHomOfGen_gen R z hz (Sum.inl i)

@[simp, grind =] theorem algHomOfGen_D {A : Type*} [Ring A] [Algebra R A] (z : σ ⊕ σ → A)
    (hz : ∀ i j : σ ⊕ σ, ⁅z i, z j⁆ = algebraMap R A (symplecticScalar R i j)) (i : σ) :
    algHomOfGen R z hz (D R i) = z (Sum.inr i) := algHomOfGen_gen R z hz (Sum.inr i)

end SymplecticRing

section BaseChangeSemiring
variable {R S T σ : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
/-- Functorial base-change ring homomorphism `WeylAlgebra R σ →+* WeylAlgebra S σ` induced by a
ring homomorphism `f : R →+* S` between commutative semirings. -/
def mapRingHom (f : R →+* S) : WeylAlgebra R σ →+* WeylAlgebra S σ :=
  let _ : Algebra R (WeylAlgebra S σ) :=
    ((algebraMap S (WeylAlgebra S σ)).comp f).toAlgebra' fun r w ↦ Algebra.commutes (f r) w
  (lift R ⟨(X S, D S), isWeylPair_X_D S σ⟩).toRingHom

/-- Definitional equality for `WeylAlgebra.mapRingHom`. -/
theorem mapRingHom_def (f : R →+* S) :
    mapRingHom (σ := σ) f =
      (let _ : Algebra R (WeylAlgebra S σ) :=
        ((algebraMap S (WeylAlgebra S σ)).comp f).toAlgebra' fun r w ↦ Algebra.commutes (f r) w
      (lift R ⟨(X S, D S), isWeylPair_X_D S σ⟩).toRingHom) := rfl

@[simp, grind =] theorem mapRingHom_algebraMap (f : R →+* S) (r : R) :
    mapRingHom (σ := σ) f (algebraMap R (WeylAlgebra R σ) r) =
      algebraMap S (WeylAlgebra S σ) (f r) := by
  let _ : Algebra R (WeylAlgebra S σ) :=
    ((algebraMap S (WeylAlgebra S σ)).comp f).toAlgebra' fun r w ↦ Algebra.commutes (f r) w
  exact (lift R (A := WeylAlgebra S σ) ⟨(X S, D S), isWeylPair_X_D S σ⟩).commutes r

@[simp, grind =] theorem mapRingHom_X (f : R →+* S) (i : σ) : mapRingHom f (X R i) = X S i := by
  let _ : Algebra R (WeylAlgebra S σ) :=
    ((algebraMap S (WeylAlgebra S σ)).comp f).toAlgebra' fun r w ↦ Algebra.commutes (f r) w
  exact lift_X (k := R) (A := WeylAlgebra S σ) ⟨(X S, D S), isWeylPair_X_D S σ⟩ i

@[simp, grind =] theorem mapRingHom_D (f : R →+* S) (i : σ) : mapRingHom f (D R i) = D S i := by
  let _ : Algebra R (WeylAlgebra S σ) :=
    ((algebraMap S (WeylAlgebra S σ)).comp f).toAlgebra' fun r w ↦ Algebra.commutes (f r) w
  exact lift_D (k := R) (A := WeylAlgebra S σ) ⟨(X S, D S), isWeylPair_X_D S σ⟩ i

@[simp, grind =] theorem mapRingHom_gen (f : R →+* S) (s : σ ⊕ σ) :
    mapRingHom f (gen R s) = gen S s := by rcases s with i | i <;> simp

/-- Compatibility of `mapRingHom` with scalar multiplication. -/
theorem mapRingHom_smul (f : R →+* S) (r : R) (w : WeylAlgebra R σ) :
    mapRingHom f (r • w) = f r • mapRingHom f w := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, ← Algebra.smul_def]

variable (R σ) in
@[simp] theorem mapRingHom_id :
    mapRingHom (σ := σ) (RingHom.id R) = RingHom.id (WeylAlgebra R σ) := by ext <;> simp

/-- Functoriality of `WeylAlgebra.mapRingHom` under composition of ring homomorphisms. -/
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) :
    mapRingHom (σ := σ) (g.comp f) = (mapRingHom g).comp (mapRingHom f) := by ext <;> simp

@[simp] theorem mapRingHom_mapRingHom (g : S →+* T) (f : R →+* S) (w : WeylAlgebra R σ) :
    mapRingHom g (mapRingHom f w) = mapRingHom (g.comp f) w :=
  (RingHom.congr_fun (mapRingHom_comp g f) w).symm

@[simp, grind =] theorem mapRingHom_XMonomial (f : R →+* S) (α : σ →₀ ℕ) :
    mapRingHom f (XMonomial R α) = XMonomial S α := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i d α _ _ ih =>
    rw [XMonomial_add, map_mul, XMonomial_single, map_pow, mapRingHom_X, ih, ← XMonomial_single,
      ← XMonomial_add]

@[simp, grind =] theorem mapRingHom_ofMvPolynomialX (f : R →+* S) (p : MvPolynomial σ R) :
    mapRingHom f (ofMvPolynomialX R σ p) = ofMvPolynomialX S σ (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ihp ihq => simp [ihp, ihq] | mul_X _ _ ihp => simp [ihp]

@[simp, grind =] theorem mapRingHom_DMonomial (f : R →+* S) (β : σ →₀ ℕ) :
    mapRingHom f (DMonomial R β) = DMonomial S β := by
  classical
  induction β using Finsupp.induction with
  | zero => simp
  | single_add i d β _ _ ih =>
    rw [DMonomial_add, map_mul, DMonomial_single, map_pow, mapRingHom_D, ih, ← DMonomial_single,
      ← DMonomial_add]

/-- `WeylAlgebra.mapRingHom` sends `universalPbwBasis R σ p` to `universalPbwBasis S σ p`. -/
@[grind =] theorem mapRingHom_universalPbwBasis (f : R →+* S) (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    mapRingHom f (universalPbwBasis R σ p) = universalPbwBasis S σ p := by simp

/-- Coordinate compatibility of `WeylAlgebra.mapRingHom` with `WeylAlgebra.universalPbwBasis`. -/
@[simp, grind =] theorem repr_universalPbwBasis_mapRingHom (f : R →+* S) (w : WeylAlgebra R σ)
    (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    (universalPbwBasis S σ).repr (mapRingHom f w) p = f ((universalPbwBasis R σ).repr w p) := by
  classical
  let c := (universalPbwBasis R σ).repr w
  have hw : w = ∑ q ∈ c.support, c q • universalPbwBasis R σ q := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((universalPbwBasis R σ).linearCombination_repr w).symm
  conv_lhs => rw [hw]
  rw [map_sum, map_sum, sum_apply]
  rw [Finset.sum_congr rfl fun q _ ↦ by
      rw [mapRingHom_smul, mapRingHom_universalPbwBasis, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single_one, Finsupp.single_apply], Finset.sum_ite_eq]
  split_ifs with hp
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hp, map_zero]

/-- If `f : R →+* S` is surjective, then `mapRingHom f` is surjective. -/
theorem mapRingHom_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (mapRingHom (σ := σ) f) := by
  classical
  intro u; let c := (universalPbwBasis S σ).repr u
  refine ⟨∑ q ∈ c.support, Function.surjInv hf (c q) • universalPbwBasis R σ q, ?_⟩
  calc
    mapRingHom f (∑ q ∈ c.support, Function.surjInv hf (c q) • universalPbwBasis R σ q)
      = ∑ q ∈ c.support, c q • universalPbwBasis S σ q := by
          rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by
            rw [mapRingHom_smul, Function.surjInv_eq hf, mapRingHom_universalPbwBasis]
    _ = u := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (universalPbwBasis S σ).linearCombination_repr u

/-- `mapRingHom f` is injective if and only if `f` is injective. -/
@[simp] theorem mapRingHom_injective_iff {f : R →+* S} :
    Function.Injective (mapRingHom (σ := σ) f) ↔ Function.Injective f :=
  ⟨fun hinj _ _ hr ↦ algebraMap_injective R σ <| hinj (by simp [hr]), fun hinj _ _ hw ↦
    (universalPbwBasis R σ).repr.injective <| Finsupp.ext fun p ↦
      hinj (by simpa using congrArg (fun u ↦ (universalPbwBasis S σ).repr u p) hw)⟩

/-- Functorial ring isomorphism `WeylAlgebra R σ ≃+* WeylAlgebra S σ` induced by `e : R ≃+* S`. -/
def mapRingEquiv (e : R ≃+* S) : WeylAlgebra R σ ≃+* WeylAlgebra S σ :=
  RingEquiv.ofRingHom (mapRingHom e.toRingHom) (mapRingHom e.symm.toRingHom)
    (by ext <;> simp) (by ext <;> simp)

/-- Definitional equality for `WeylAlgebra.mapRingEquiv`. -/
theorem mapRingEquiv_def (e : R ≃+* S) :
    mapRingEquiv (σ := σ) e =
      RingEquiv.ofRingHom (mapRingHom e.toRingHom) (mapRingHom e.symm.toRingHom)
        (by ext <;> simp) (by ext <;> simp) := rfl

@[simp, grind =] theorem mapRingEquiv_apply (e : R ≃+* S) (w : WeylAlgebra R σ) :
    mapRingEquiv e w = mapRingHom e.toRingHom w := rfl

@[simp, grind =] theorem mapRingEquiv_symm (e : R ≃+* S) :
    (mapRingEquiv (σ := σ) e).symm = mapRingEquiv e.symm := rfl

end BaseChangeSemiring

section BaseChangeRing

/-- Over commutative rings, `w ∈ RingHom.ker (mapRingHom f)` iff every PBW coordinate of `w` lies
in `RingHom.ker f`. -/
theorem mem_ker_mapRingHom_iff {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : WeylAlgebra R σ) :
    w ∈ RingHom.ker (mapRingHom f) ↔
      ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), (universalPbwBasis R σ).repr w p ∈ RingHom.ker f := by
  rw [RingHom.mem_ker, ← (universalPbwBasis S σ).repr.map_eq_zero_iff, Finsupp.ext_iff]
  simp [RingHom.mem_ker]

end BaseChangeRing

section DegreeHelpers

private lemma finsupp_eq_zero_of_sum_eq_zero {σ : Type*} {α : σ →₀ ℕ}
    (h : (α.sum fun _ n ↦ n) = 0) : α = 0 :=
  Finsupp.ext fun i ↦ by
    simp only [FunLike.coe_zero, Pi.zero_apply]; by_contra hi
    have hle := Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)
    have hpos : 0 < α i := Nat.pos_of_ne_zero hi
    rw [Finsupp.sum] at h; omega

private lemma sum_finsupp_add {σ : Type*} (α β : σ →₀ ℕ) :
    ((α + β).sum fun _ n ↦ n) = (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma sum_finsupp_sub_single_one {σ : Type*} {γ : σ →₀ ℕ} {i : σ} (hi : 1 ≤ γ i) :
    ((γ - Finsupp.single i 1).sum fun _ n ↦ n) + 1 = (γ.sum fun _ n ↦ n) := by
  have hcancel : γ - Finsupp.single i 1 + Finsupp.single i 1 = γ :=
    Finsupp.sub_add_single_one_cancel (by omega)
  calc
    ((γ - Finsupp.single i 1).sum fun _ n ↦ n) + 1
      = ((γ - Finsupp.single i 1).sum fun _ n ↦ n) +
          ((Finsupp.single i 1 : σ →₀ ℕ).sum fun _ n ↦ n) := by simp
    _ = (γ.sum fun _ n ↦ n) := by rw [← sum_finsupp_add, hcancel]

end DegreeHelpers

section TotalDegreeSemiring
variable {k σ : Type*} [CommSemiring k]
/-- Total PBW degree of `w : WeylAlgebra k σ` over `[CommSemiring k]`, defined as the supremum of
`|α| + |β|` over the support of `(universalPbwBasis k σ).repr w` (with `0` having degree `0`). -/
noncomputable def totalDegree (w : WeylAlgebra k σ) : ℕ :=
  ((universalPbwBasis k σ).repr w).support.sup fun p ↦ (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n)

/-- Definitional equality for `WeylAlgebra.totalDegree`. -/
theorem totalDegree_def (w : WeylAlgebra k σ) :
    w.totalDegree = ((universalPbwBasis k σ).repr w).support.sup
      fun p ↦ (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) := rfl

@[simp, grind =] theorem totalDegree_zero : (0 : WeylAlgebra k σ).totalDegree = 0 := by
  simp [totalDegree_def]

theorem totalDegree_le_iff {w : WeylAlgebra k σ} {d : ℕ} :
    w.totalDegree ≤ d ↔
      ∀ p ∈ ((universalPbwBasis k σ).repr w).support,
        (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) ≤ d := Finset.sup_le_iff

/-- Total PBW degree of a basis element `universalPbwBasis k σ p` is bounded by `|p.1| + |p.2|`. -/
theorem totalDegree_universalPbwBasis_le (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    (universalPbwBasis k σ p).totalDegree ≤ (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) := by
  classical
  rw [totalDegree_le_iff]; intro q hq; rw [Module.Basis.repr_self] at hq
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); exact le_rfl

/-- Over `[Nontrivial k]`, `totalDegree` of `universalPbwBasis k σ p` equals `|p.1| + |p.2|`. -/
@[grind =] theorem totalDegree_universalPbwBasis [Nontrivial k] (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    (universalPbwBasis k σ p).totalDegree = (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) :=
  le_antisymm (totalDegree_universalPbwBasis_le p) <|
    Finset.le_sup (f := fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
      (q.1.sum fun _ n ↦ n) + (q.2.sum fun _ n ↦ n))
      (by rw [Finsupp.mem_support_iff, Module.Basis.repr_self, Finsupp.single_eq_same]
          exact one_ne_zero)

/-- Ultrametric inequality `(u + v).totalDegree ≤ max u.totalDegree v.totalDegree`. -/
theorem totalDegree_add_le (u v : WeylAlgebra k σ) :
    (u + v).totalDegree ≤ max u.totalDegree v.totalDegree := by
  classical
  rw [totalDegree_le_iff]; intro p hp
  rcases Finset.mem_union.mp
      (Finsupp.support_add (g₁ := (universalPbwBasis k σ).repr u)
        (g₂ := (universalPbwBasis k σ).repr v) (by simpa only [map_add] using hp)) with hpu | hpv
  · exact (Finset.le_sup (f := fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
      (q.1.sum fun _ n ↦ n) + (q.2.sum fun _ n ↦ n)) hpu).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := fun q : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
      (q.1.sum fun _ n ↦ n) + (q.2.sum fun _ n ↦ n)) hpv).trans (le_max_right _ _)

/-- Scalar multiplication does not increase `totalDegree`. -/
theorem totalDegree_smul_le (r : k) (w : WeylAlgebra k σ) :
    (r • w).totalDegree ≤ w.totalDegree := by
  rw [totalDegree_def, map_smul]; exact Finset.sup_mono Finsupp.support_smul

@[simp, grind =] theorem totalDegree_algebraMap (r : k) :
    (algebraMap k (WeylAlgebra k σ) r).totalDegree = 0 := by
  have h1 : algebraMap k (WeylAlgebra k σ) r = r • universalPbwBasis k σ (0, 0) := by
    simp [Algebra.algebraMap_eq_smul_one]
  refine Nat.eq_zero_of_le_zero ((h1 ▸ totalDegree_smul_le r _).trans ?_)
  simpa using totalDegree_universalPbwBasis_le (k := k) (0, 0)

@[simp, grind =] theorem totalDegree_one : (1 : WeylAlgebra k σ).totalDegree = 0 := by
  rw [← map_one (algebraMap k (WeylAlgebra k σ)), totalDegree_algebraMap]

/-- Coordinate generators `X k i` have `totalDegree ≤ 1`. -/
theorem totalDegree_X_le (i : σ) : (X k i).totalDegree ≤ 1 := by
  have hX : X k i = universalPbwBasis k σ (Finsupp.single i 1, 0) := by simp
  rw [hX]; simpa using totalDegree_universalPbwBasis_le (k := k) (Finsupp.single i 1, (0 : σ →₀ ℕ))

/-- Differential generators `D k i` have `totalDegree ≤ 1`. -/
theorem totalDegree_D_le (i : σ) : (D k i).totalDegree ≤ 1 := by
  have hD : D k i = universalPbwBasis k σ (0, Finsupp.single i 1) := by simp
  rw [hD]; simpa using totalDegree_universalPbwBasis_le (k := k) ((0 : σ →₀ ℕ), Finsupp.single i 1)

/-- Unified generators `gen k s` have `totalDegree ≤ 1`. -/
theorem totalDegree_gen_le (s : σ ⊕ σ) : (gen k s).totalDegree ≤ 1 := by
  rcases s with i | i; · exact totalDegree_X_le i
  · exact totalDegree_D_le i

@[simp, grind =] theorem totalDegree_X [Nontrivial k] (i : σ) : (X k i).totalDegree = 1 := by
  have hX : X k i = universalPbwBasis k σ (Finsupp.single i 1, 0) := by simp
  rw [hX, totalDegree_universalPbwBasis]; simp

@[simp, grind =] theorem totalDegree_D [Nontrivial k] (i : σ) : (D k i).totalDegree = 1 := by
  have hD : D k i = universalPbwBasis k σ (0, Finsupp.single i 1) := by simp
  rw [hD, totalDegree_universalPbwBasis]; simp

@[simp, grind =] theorem totalDegree_gen [Nontrivial k] (s : σ ⊕ σ) :
    (gen k s).totalDegree = 1 := by rcases s with i | i <;> simp

/-- Base change along `f : k →+* S` does not increase `totalDegree`. -/
theorem totalDegree_mapRingHom_le {S : Type*} [CommSemiring S] (f : k →+* S)
    (w : WeylAlgebra k σ) : (mapRingHom f w).totalDegree ≤ w.totalDegree := by
  refine Finset.sup_mono fun p hp ↦ ?_
  rw [Finsupp.mem_support_iff, repr_universalPbwBasis_mapRingHom] at hp
  exact Finsupp.mem_support_iff.mpr fun h0 ↦ hp (by rw [h0, map_zero])

@[simp] theorem totalDegree_mapRingHom_of_injective {S : Type*} [CommSemiring S] {f : k →+* S}
    (hf : Function.Injective f) (w : WeylAlgebra k σ) :
    (mapRingHom f w).totalDegree = w.totalDegree := by
  have hsupp : ((universalPbwBasis S σ).repr (mapRingHom f w)).support =
      ((universalPbwBasis k σ).repr w).support := by
    ext p; simp [Finsupp.mem_support_iff, map_eq_zero_iff f hf]
  rw [totalDegree_def, hsupp, ← totalDegree_def]

variable (k σ) in
/-- The `d`-th PBW total-degree filtration step `pbwDegreeLE k σ d` of `WeylAlgebra k σ` over
`[CommSemiring k]`, consisting of elements of `totalDegree ≤ d`. -/
noncomputable def pbwDegreeLE (d : ℕ) : Submodule k (WeylAlgebra k σ) where
  carrier := {w : WeylAlgebra k σ | w.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' ha hb := (totalDegree_add_le _ _).trans (max_le ha hb)
  smul_mem' r _ hw := (totalDegree_smul_le r _).trans hw

variable (k σ) in
/-- Definitional carrier characterization of `WeylAlgebra.pbwDegreeLE`. -/
theorem pbwDegreeLE_def (d : ℕ) :
    (pbwDegreeLE k σ d : Set (WeylAlgebra k σ)) = {w | w.totalDegree ≤ d} := rfl

@[simp, grind =] theorem mem_pbwDegreeLE {w : WeylAlgebra k σ} {d : ℕ} :
    w ∈ pbwDegreeLE k σ d ↔ w.totalDegree ≤ d := Iff.rfl

/-- Monotonicity of `pbwDegreeLE` in the filtration degree. -/
@[gcongr, mono] theorem pbwDegreeLE_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    pbwDegreeLE k σ d₁ ≤ pbwDegreeLE k σ d₂ := fun _ hw ↦ hw.trans h

variable (k σ) in
/-- `pbwDegreeLE k σ` is monotone as a filtration `ℕ → Submodule k (WeylAlgebra k σ)`. -/
theorem monotone_pbwDegreeLE : Monotone (pbwDegreeLE k σ) := fun _ _ h ↦ pbwDegreeLE_mono h

variable (k σ) in
/-- `1` lies in degree `0` of the PBW filtration. -/
theorem one_mem_pbwDegreeLE_zero : (1 : WeylAlgebra k σ) ∈ pbwDegreeLE k σ 0 := by simp

variable (k σ) in
/-- Base scalars `algebraMap k (WeylAlgebra k σ) r` lie in degree `0` of the PBW filtration. -/
theorem algebraMap_mem_pbwDegreeLE_zero (r : k) :
    algebraMap k (WeylAlgebra k σ) r ∈ pbwDegreeLE k σ 0 := by simp

variable (k) in
/-- Coordinate generators `X k i` lie in `pbwDegreeLE k σ 1`. -/
theorem X_mem_pbwDegreeLE_one (i : σ) : X k i ∈ pbwDegreeLE k σ 1 := totalDegree_X_le i

variable (k) in
/-- Differential generators `D k i` lie in `pbwDegreeLE k σ 1`. -/
theorem D_mem_pbwDegreeLE_one (i : σ) : D k i ∈ pbwDegreeLE k σ 1 := totalDegree_D_le i

variable (k) in
/-- Unified generators `gen k s` lie in `pbwDegreeLE k σ 1`. -/
theorem gen_mem_pbwDegreeLE_one (s : σ ⊕ σ) : gen k s ∈ pbwDegreeLE k σ 1 := totalDegree_gen_le s

/-- `mapRingHom f` preserves `pbwDegreeLE`. -/
theorem mapRingHom_mem_pbwDegreeLE {S : Type*} [CommSemiring S] (f : k →+* S)
    {w : WeylAlgebra k σ} {d : ℕ} (hw : w ∈ pbwDegreeLE k σ d) :
    mapRingHom f w ∈ pbwDegreeLE S σ d := (totalDegree_mapRingHom_le f w).trans hw

/-- Elements of `pbwDegreeLE k σ 0` are precisely the base scalars. -/
theorem mem_pbwDegreeLE_zero_iff {w : WeylAlgebra k σ} :
    w ∈ pbwDegreeLE k σ 0 ↔ ∃ r : k, algebraMap k (WeylAlgebra k σ) r = w := by
  classical
  refine ⟨fun hw ↦ ?_, by rintro ⟨r, rfl⟩; simp⟩
  let c := (universalPbwBasis k σ).repr w
  refine ⟨c (0, 0), (universalPbwBasis k σ).repr.injective <| Finsupp.ext fun p ↦ ?_⟩
  have halg : algebraMap k (WeylAlgebra k σ) (c (0, 0)) =
      c (0, 0) • universalPbwBasis k σ (0, 0) := by simp [Algebra.algebraMap_eq_smul_one]
  rw [halg, map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_apply]
  rcases eq_or_ne p (0, 0) with rfl | hp
  · rfl
  · simp only [hp, ↓reduceIte]; symm; by_contra hcp
    have hdeg := totalDegree_le_iff.mp hw p (Finsupp.mem_support_iff.mpr hcp)
    exact hp (Prod.ext (finsupp_eq_zero_of_sum_eq_zero (by omega))
      (finsupp_eq_zero_of_sum_eq_zero (by omega)))

variable (k σ) in
/-- `pbwDegreeLE k σ d` equals the $k$-linear span of all PBW basis monomials of total degree at
most `d`. -/
theorem pbwDegreeLE_eq_span (d : ℕ) :
    pbwDegreeLE k σ d =
      Submodule.span k {w | ∃ p : (σ →₀ ℕ) × (σ →₀ ℕ),
        (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) ≤ d ∧ universalPbwBasis k σ p = w} := by
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
  · classical
    let c := (universalPbwBasis k σ).repr w
    have hw_sum : w = ∑ p ∈ c.support, c p • universalPbwBasis k σ p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((universalPbwBasis k σ).linearCombination_repr w).symm
    rw [hw_sum]
    exact Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨p, totalDegree_le_iff.mp hw p hp, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩; exact (totalDegree_universalPbwBasis_le p).trans hp

private lemma XMonomial_mul_mem_pbwDegreeLE (α : σ →₀ ℕ) {u : WeylAlgebra k σ} {d : ℕ}
    (hu : u ∈ pbwDegreeLE k σ d) :
    XMonomial k α * u ∈ pbwDegreeLE k σ ((α.sum fun _ n ↦ n) + d) := by
  rw [pbwDegreeLE_eq_span] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [mul_add]; exact add_mem ihx ihy)
    (fun r x _ ih ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih) hu
  rintro _ ⟨⟨α', β'⟩, hdeg, rfl⟩; dsimp only at hdeg
  have hmul : XMonomial k α * universalPbwBasis k σ (α', β') =
      universalPbwBasis k σ (α + α', β') := by simp [← mul_assoc, ← XMonomial_add]
  rw [hmul, mem_pbwDegreeLE]
  exact (totalDegree_universalPbwBasis_le _).trans (by dsimp only; rw [sum_finsupp_add]; omega)

private lemma mul_DMonomial_mem_pbwDegreeLE (δ : σ →₀ ℕ) {u : WeylAlgebra k σ} {d : ℕ}
    (hu : u ∈ pbwDegreeLE k σ d) :
    u * DMonomial k δ ∈ pbwDegreeLE k σ (d + (δ.sum fun _ n ↦ n)) := by
  rw [pbwDegreeLE_eq_span] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [add_mul]; exact add_mem ihx ihy)
    (fun r x _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih) hu
  rintro _ ⟨⟨α', β'⟩, hdeg, rfl⟩; dsimp only at hdeg
  have hmul : universalPbwBasis k σ (α', β') * DMonomial k δ =
      universalPbwBasis k σ (α', β' + δ) := by simp [mul_assoc, ← DMonomial_add]
  rw [hmul, mem_pbwDegreeLE]
  exact (totalDegree_universalPbwBasis_le _).trans (by dsimp only; rw [sum_finsupp_add]; omega)

private lemma D_mul_XMonomial (i : σ) (γ : σ →₀ ℕ) :
    D k i * XMonomial k γ =
      XMonomial k γ * D k i + (γ i) • XMonomial k (γ - Finsupp.single i 1) := by
  conv_lhs =>
    rw [← one_smul k (XMonomial k γ), ← ofMvPolynomialX_monomial, D_mul_ofMvPolynomialX,
      MvPolynomial.pderiv_monomial, one_mul, ofMvPolynomialX_monomial, ofMvPolynomialX_monomial,
      one_smul, Nat.cast_smul_eq_nsmul]

private lemma exists_DMonomial_mul_XMonomial_eq_add (m : ℕ) :
    ∀ (β γ : σ →₀ ℕ), (β.sum fun _ n ↦ n) = m →
      ∃ rem ∈ pbwDegreeLE k σ ((β.sum fun _ n ↦ n) + (γ.sum fun _ n ↦ n) - 2),
        DMonomial k β * XMonomial k γ = XMonomial k γ * DMonomial k β + rem := by
  induction m with
  | zero =>
    intro β γ hm; obtain rfl := finsupp_eq_zero_of_sum_eq_zero hm; exact ⟨0, zero_mem _, by simp⟩
  | succ m ih =>
    intro β γ hm
    have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβ_ne
    have hβi : 1 ≤ β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let β' := β - Finsupp.single i 1
    have hβ_split : β = β' + Finsupp.single i 1 :=
      (Finsupp.sub_add_single_one_cancel (by omega)).symm
    have hm' : (β'.sum fun _ n ↦ n) = m := by
      have hsub := sum_finsupp_sub_single_one hβi; dsimp only [β']; omega
    rcases eq_or_ne γ 0 with rfl | hγ_ne
    · exact ⟨0, zero_mem _, by simp⟩
    · have hγ_pos : 1 ≤ (γ.sum fun _ n ↦ n) := by
        by_contra! h0; exact hγ_ne (finsupp_eq_zero_of_sum_eq_zero (by omega))
      have hstep : DMonomial k β * XMonomial k γ =
          (DMonomial k β' * XMonomial k γ) * D k i +
            (γ i) • (DMonomial k β' * XMonomial k (γ - Finsupp.single i 1)) := by
        conv_lhs => rw [hβ_split, DMonomial_add, DMonomial_single_one, mul_assoc, D_mul_XMonomial]
        rw [mul_add, ← mul_assoc, mul_smul_comm]
      have hpart1 : ∃ r₁ ∈ pbwDegreeLE k σ (m + 1 + (γ.sum fun _ n ↦ n) - 2),
          (DMonomial k β' * XMonomial k γ) * D k i = XMonomial k γ * DMonomial k β + r₁ := by
        rcases eq_or_ne m 0 with rfl | hm_pos
        · have hβ'0 := finsupp_eq_zero_of_sum_eq_zero hm'
          refine ⟨0, zero_mem _, ?_⟩; rw [hβ_split, hβ'0]; simp
        · obtain ⟨r₀, hr₀, heq₀⟩ := ih β' γ hm'
          refine ⟨r₀ * D k i, ?_, ?_⟩
          · have hD1 : r₀ * DMonomial k (Finsupp.single i 1) ∈
                pbwDegreeLE k σ ((m + (γ.sum fun _ n ↦ n) - 2) + 1) := by
              simpa using mul_DMonomial_mem_pbwDegreeLE (Finsupp.single i 1)
                (hm' ▸ hr₀ : r₀ ∈ pbwDegreeLE k σ (m + (γ.sum fun _ n ↦ n) - 2))
            rw [DMonomial_single_one] at hD1; exact pbwDegreeLE_mono (by omega) hD1
          · rw [heq₀, add_mul, mul_assoc, ← DMonomial_single_one k i, ← DMonomial_add, ← hβ_split]
      have hpart2 : (γ i) • (DMonomial k β' * XMonomial k (γ - Finsupp.single i 1)) ∈
          pbwDegreeLE k σ (m + 1 + (γ.sum fun _ n ↦ n) - 2) := by
        rcases eq_or_ne (γ i) 0 with hγi0 | hγi_pos
        · simp [hγi0]
        · have hγ'_sum : ((γ - Finsupp.single i 1).sum fun _ n ↦ n) =
              (γ.sum fun _ n ↦ n) - 1 := by
            have := sum_finsupp_sub_single_one (Nat.pos_of_ne_zero hγi_pos); omega
          obtain ⟨r₂, hr₂, heq₂⟩ := ih β' (γ - Finsupp.single i 1) hm'
          rw [heq₂]
          have hlead : XMonomial k (γ - Finsupp.single i 1) * DMonomial k β' ∈
              pbwDegreeLE k σ (m + 1 + (γ.sum fun _ n ↦ n) - 2) := by
            rw [← universalPbwBasis_apply (k := k) (p := (γ - Finsupp.single i 1, β')),
              mem_pbwDegreeLE]
            exact (totalDegree_universalPbwBasis_le _).trans (by dsimp only; omega)
          exact nsmul_mem (add_mem hlead (pbwDegreeLE_mono (by omega) hr₂)) (γ i)
      obtain ⟨r₁, hr₁, heq₁⟩ := hpart1
      exact ⟨r₁ + (γ i) • (DMonomial k β' * XMonomial k (γ - Finsupp.single i 1)),
        hm ▸ add_mem hr₁ hpart2, by rw [hstep, heq₁, add_assoc]⟩

/-- When `β = 0` or `γ = 0`, multiplying `universalPbwBasis k σ (α, β)` by
`universalPbwBasis k σ (γ, δ)` strictly adds multi-indices without lower-degree remainder. -/
theorem universalPbwBasis_mul_eq_of_zero (α β γ δ : σ →₀ ℕ) (h : β = 0 ∨ γ = 0) :
    universalPbwBasis k σ (α, β) * universalPbwBasis k σ (γ, δ) =
      universalPbwBasis k σ (α + γ, β + δ) := by
  rcases h with rfl | rfl <;> simp [XMonomial_add, DMonomial_add, mul_assoc]

/-- Characteristic-free semiring normal-ordering decomposition of a product of two PBW basis
elements. -/
theorem exists_universalPbwBasis_mul_eq_add (α β γ δ : σ →₀ ℕ) {d₁ d₂ : ℕ}
    (hd₁ : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) ≤ d₁)
    (hd₂ : (γ.sum fun _ n ↦ n) + (δ.sum fun _ n ↦ n) ≤ d₂) :
    ∃ rem ∈ pbwDegreeLE k σ (d₁ + d₂ - 2),
      universalPbwBasis k σ (α, β) * universalPbwBasis k σ (γ, δ) =
        universalPbwBasis k σ (α + γ, β + δ) + rem := by
  by_cases h0 : β = 0 ∨ γ = 0
  · exact ⟨0, zero_mem _, by rw [universalPbwBasis_mul_eq_of_zero α β γ δ h0, add_zero]⟩
  · push Not at h0
    have hβ_pos : 1 ≤ (β.sum fun _ n ↦ n) := by
      by_contra! h; exact h0.1 (finsupp_eq_zero_of_sum_eq_zero (by omega))
    have hγ_pos : 1 ≤ (γ.sum fun _ n ↦ n) := by
      by_contra! h; exact h0.2 (finsupp_eq_zero_of_sum_eq_zero (by omega))
    obtain ⟨r₀, hr₀, heq₀⟩ := exists_DMonomial_mul_XMonomial_eq_add (k := k) _ β γ rfl
    refine ⟨XMonomial k α * r₀ * DMonomial k δ, pbwDegreeLE_mono (by omega)
      (mul_DMonomial_mem_pbwDegreeLE δ (XMonomial_mul_mem_pbwDegreeLE α hr₀)), ?_⟩
    calc
      universalPbwBasis k σ (α, β) * universalPbwBasis k σ (γ, δ)
        = XMonomial k α * (DMonomial k β * XMonomial k γ) * DMonomial k δ := by simp [mul_assoc]
      _ = universalPbwBasis k σ (α + γ, β + δ) + XMonomial k α * r₀ * DMonomial k δ := by
            rw [heq₀, mul_add, add_mul, universalPbwBasis_apply, XMonomial_add, DMonomial_add]
            simp only [mul_assoc]

/-- `pbwDegreeLE` is a multiplicative filtration over any commutative semiring `k`. -/
theorem mul_mem_pbwDegreeLE {u v : WeylAlgebra k σ} {d₁ d₂ : ℕ}
    (hu : u ∈ pbwDegreeLE k σ d₁) (hv : v ∈ pbwDegreeLE k σ d₂) :
    u * v ∈ pbwDegreeLE k σ (d₁ + d₂) := by
  rw [pbwDegreeLE_eq_span] at hu hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [add_mul]; exact add_mem ihx ihy)
    (fun r x _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih) hu
  rintro _ ⟨⟨α, β⟩, hd₁, rfl⟩; dsimp only at hd₁
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [mul_add]; exact add_mem ihx ihy)
    (fun r x _ ih ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih) hv
  rintro _ ⟨⟨γ, δ⟩, hd₂, rfl⟩; dsimp only at hd₂
  obtain ⟨rem, hrem, heq⟩ := exists_universalPbwBasis_mul_eq_add (k := k) α β γ δ hd₁ hd₂
  rw [heq]; refine add_mem ?_ (pbwDegreeLE_mono (Nat.sub_le _ _) hrem)
  rw [mem_pbwDegreeLE]
  exact (totalDegree_universalPbwBasis_le _).trans
    (by dsimp only; rw [sum_finsupp_add, sum_finsupp_add]; omega)

/-- Subadditivity of `totalDegree` under multiplication over any commutative semiring `k`. -/
theorem totalDegree_mul_le (u v : WeylAlgebra k σ) :
    (u * v).totalDegree ≤ u.totalDegree + v.totalDegree :=
  mul_mem_pbwDegreeLE (mem_pbwDegreeLE.mpr le_rfl) (mem_pbwDegreeLE.mpr le_rfl)

/-- Upper bound `(u ^ n).totalDegree ≤ n * u.totalDegree` over any commutative semiring `k`. -/
theorem totalDegree_pow_le (u : WeylAlgebra k σ) (n : ℕ) :
    (u ^ n).totalDegree ≤ n * u.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.succ_mul, add_comm]
    exact (totalDegree_mul_le u (u ^ n)).trans (Nat.add_le_add_left ih _)

end TotalDegreeSemiring

section TotalDegreeRing
variable {R σ : Type*} [CommRing R]
@[simp, grind =] theorem totalDegree_neg (w : WeylAlgebra R σ) :
    (-w).totalDegree = w.totalDegree := by
  rw [totalDegree_def, map_neg, Finsupp.support_neg, ← totalDegree_def]

/-- Ultrametric inequality `(u - v).totalDegree ≤ max u.totalDegree v.totalDegree`. -/
theorem totalDegree_sub_le (u v : WeylAlgebra R σ) :
    (u - v).totalDegree ≤ max u.totalDegree v.totalDegree := by
  simpa only [sub_eq_add_neg, totalDegree_neg] using totalDegree_add_le u (-v)

/-- **Normal-ordering leading-term congruence** over any commutative ring `R`: multiplying PBW
basis elements of degrees `≤ d₁` and `≤ d₂` agrees with `universalPbwBasis R σ (α + γ, β + δ)`
modulo `pbwDegreeLE R σ (d₁ + d₂ - 2)`. -/
theorem universalPbwBasis_mul_sub_mem_pbwDegreeLE (α β γ δ : σ →₀ ℕ) {d₁ d₂ : ℕ}
    (hd₁ : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) ≤ d₁)
    (hd₂ : (γ.sum fun _ n ↦ n) + (δ.sum fun _ n ↦ n) ≤ d₂) :
    universalPbwBasis R σ (α, β) * universalPbwBasis R σ (γ, δ) -
      universalPbwBasis R σ (α + γ, β + δ) ∈ pbwDegreeLE R σ (d₁ + d₂ - 2) := by
  obtain ⟨rem, hrem, heq⟩ := exists_universalPbwBasis_mul_eq_add (k := R) α β γ δ hd₁ hd₂
  rwa [heq, add_sub_cancel_left]

/-- When `d₁ = 0` or `d₂ = 0`, the normal-ordering difference vanishes identically. -/
theorem universalPbwBasis_mul_sub_eq_zero_of_zero (α β γ δ : σ →₀ ℕ) {d₁ d₂ : ℕ}
    (hd₁ : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) ≤ d₁)
    (hd₂ : (γ.sum fun _ n ↦ n) + (δ.sum fun _ n ↦ n) ≤ d₂) (h0 : d₁ = 0 ∨ d₂ = 0) :
    universalPbwBasis R σ (α, β) * universalPbwBasis R σ (γ, δ) -
      universalPbwBasis R σ (α + γ, β + δ) = 0 := by
  apply sub_eq_zero.mpr (universalPbwBasis_mul_eq_of_zero α β γ δ ?_)
  rcases h0 with rfl | rfl
  · exact Or.inl (finsupp_eq_zero_of_sum_eq_zero (by omega))
  · exact Or.inr (finsupp_eq_zero_of_sum_eq_zero (by omega))

/-- **Commutator degree drop** over any commutative ring `R`: if `u ∈ pbwDegreeLE R σ d₁` and
`v ∈ pbwDegreeLE R σ d₂`, then `⁅u, v⁆ ∈ pbwDegreeLE R σ (d₁ + d₂ - 2)`. -/
theorem lie_mem_pbwDegreeLE {u v : WeylAlgebra R σ} {d₁ d₂ : ℕ}
    (hu : u ∈ pbwDegreeLE R σ d₁) (hv : v ∈ pbwDegreeLE R σ d₂) :
    ⁅u, v⁆ ∈ pbwDegreeLE R σ (d₁ + d₂ - 2) := by
  rw [pbwDegreeLE_eq_span] at hu hv
  refine Submodule.span_induction ?_ (by simp [Ring.lie_def])
    (fun x y _ _ ihx ihy ↦ by
      rw [show ⁅x + y, v⁆ = ⁅x, v⁆ + ⁅y, v⁆ by
        rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add]; abel]
      exact add_mem ihx ihy)
    (fun r x _ ih ↦ by
      rw [show ⁅r • x, v⁆ = r • ⁅x, v⁆ by
        rw [Ring.lie_def, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]]
      exact Submodule.smul_mem _ r ih) hu
  rintro _ ⟨⟨α, β⟩, hd₁, rfl⟩; dsimp only at hd₁
  refine Submodule.span_induction ?_ (by simp [Ring.lie_def])
    (fun x y _ _ ihx ihy ↦ by
      rw [show ⁅universalPbwBasis R σ (α, β), x + y⁆ =
          ⁅universalPbwBasis R σ (α, β), x⁆ + ⁅universalPbwBasis R σ (α, β), y⁆ by
        rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, mul_add, add_mul]; abel]
      exact add_mem ihx ihy)
    (fun r x _ ih ↦ by
      rw [show ⁅universalPbwBasis R σ (α, β), r • x⁆ =
          r • ⁅universalPbwBasis R σ (α, β), x⁆ by
        rw [Ring.lie_def, Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc]]
      exact Submodule.smul_mem _ r ih) hv
  rintro _ ⟨⟨γ, δ⟩, hd₂, rfl⟩; dsimp only at hd₂
  have h1 := universalPbwBasis_mul_sub_mem_pbwDegreeLE (R := R) α β γ δ hd₁ hd₂
  have h2 := universalPbwBasis_mul_sub_mem_pbwDegreeLE (R := R) γ δ α β hd₂ hd₁
  rw [add_comm d₂ d₁, add_comm γ α, add_comm δ β] at h2
  rw [show ⁅universalPbwBasis R σ (α, β), universalPbwBasis R σ (γ, δ)⁆ =
      (universalPbwBasis R σ (α, β) * universalPbwBasis R σ (γ, δ) -
        universalPbwBasis R σ (α + γ, β + δ)) -
      (universalPbwBasis R σ (γ, δ) * universalPbwBasis R σ (α, β) -
        universalPbwBasis R σ (α + γ, β + δ)) by rw [Ring.lie_def]; abel]
  exact sub_mem h1 h2

/-- If `d₁ = 0` or `d₂ = 0`, any `u ∈ pbwDegreeLE R σ d₁` and `v ∈ pbwDegreeLE R σ d₂` commute. -/
theorem lie_eq_zero_of_mem_pbwDegreeLE_zero {u v : WeylAlgebra R σ} {d₁ d₂ : ℕ}
    (hu : u ∈ pbwDegreeLE R σ d₁) (hv : v ∈ pbwDegreeLE R σ d₂) (h0 : d₁ = 0 ∨ d₂ = 0) :
    ⁅u, v⁆ = 0 := by
  rcases h0 with rfl | rfl
  · obtain ⟨r, rfl⟩ := mem_pbwDegreeLE_zero_iff.mp hu; exact sub_eq_zero.mpr (Algebra.commutes r v)
  · obtain ⟨r, rfl⟩ := mem_pbwDegreeLE_zero_iff.mp hv
    exact sub_eq_zero.mpr (Algebra.commutes r u).symm

/-- Over any commutative ring `R`, `(⁅u, v⁆).totalDegree ≤ u.totalDegree + v.totalDegree - 2`. -/
theorem totalDegree_lie_le (u v : WeylAlgebra R σ) :
    (⁅u, v⁆).totalDegree ≤ u.totalDegree + v.totalDegree - 2 :=
  lie_mem_pbwDegreeLE (mem_pbwDegreeLE.mpr le_rfl) (mem_pbwDegreeLE.mpr le_rfl)

/-- Whenever `⁅u, v⁆ ≠ 0`, `(⁅u, v⁆).totalDegree + 2 ≤ u.totalDegree + v.totalDegree`. -/
theorem totalDegree_lie_add_two_le_of_ne_zero {u v : WeylAlgebra R σ} (h : ⁅u, v⁆ ≠ 0) :
    (⁅u, v⁆).totalDegree + 2 ≤ u.totalDegree + v.totalDegree := by
  have hu : u.totalDegree ≠ 0 := fun hu0 ↦ h <|
    lie_eq_zero_of_mem_pbwDegreeLE_zero (mem_pbwDegreeLE.mpr (le_of_eq hu0))
      (mem_pbwDegreeLE.mpr le_rfl) (Or.inl rfl)
  have hv : v.totalDegree ≠ 0 := fun hv0 ↦ h <|
    lie_eq_zero_of_mem_pbwDegreeLE_zero (mem_pbwDegreeLE.mpr le_rfl)
      (mem_pbwDegreeLE.mpr (le_of_eq hv0)) (Or.inr rfl)
  have hle := totalDegree_lie_le u v; omega

variable (R σ) in
/-- Homogeneous degree-`d` symbol projection
`WeylAlgebra R σ →ₗ[R] MvPolynomial σ (MvPolynomial σ R)` extracting PBW basis terms of total
degree `d`. -/
noncomputable def homogeneousSlice (d : ℕ) :
    WeylAlgebra R σ →ₗ[R] MvPolynomial σ (MvPolynomial σ R) :=
  (Finsupp.lsum R fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
      if (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) = d then
        LinearMap.toSpanSingleton R (MvPolynomial σ (MvPolynomial σ R))
          (MvPolynomial.monomial p.2 (MvPolynomial.monomial p.1 1))
      else 0).comp
    (universalPbwBasis R σ).repr.toLinearMap

variable (R σ) in
/-- Definitional equality for `WeylAlgebra.homogeneousSlice`. -/
theorem homogeneousSlice_def (d : ℕ) :
    homogeneousSlice R σ d =
      (Finsupp.lsum R fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
          if (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) = d then
            LinearMap.toSpanSingleton R (MvPolynomial σ (MvPolynomial σ R))
              (MvPolynomial.monomial p.2 (MvPolynomial.monomial p.1 1))
          else 0).comp
        (universalPbwBasis R σ).repr.toLinearMap := rfl

/-- Action of `homogeneousSlice R σ d` on a PBW basis element `universalPbwBasis R σ p`. -/
@[grind =] theorem homogeneousSlice_universalPbwBasis (d : ℕ) (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    homogeneousSlice R σ d (universalPbwBasis R σ p) =
      if (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) = d then
        MvPolynomial.monomial p.2 (MvPolynomial.monomial p.1 1)
      else 0 := by
  rw [homogeneousSlice_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.repr_self, Finsupp.lsum_single]; split_ifs <;> simp

/-- `homogeneousSlice R σ d` vanishes on `pbwDegreeLE R σ m` whenever `m < d`. -/
theorem homogeneousSlice_eq_zero_of_mem_pbwDegreeLE {w : WeylAlgebra R σ} {m d : ℕ} (hm : m < d)
    (hw : w ∈ pbwDegreeLE R σ m) : homogeneousSlice R σ d w = 0 := by
  rw [pbwDegreeLE_eq_span] at hw
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ ihx ihy ↦ by rw [map_add, ihx, ihy, add_zero])
    (fun r _ _ ih ↦ by rw [map_smul, ih, smul_zero]) hw
  rintro _ ⟨p, hp, rfl⟩; rw [homogeneousSlice_universalPbwBasis]
  exact ite_eq_right_iff.mpr fun hd ↦ absurd hd (by omega)

private lemma coeff_pbwLinearMap_homogeneousSlice (d : ℕ) (w : WeylAlgebra R σ)
    (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    (universalPbwBasis R σ).repr (pbwLinearMap R σ (homogeneousSlice R σ d w)) p =
      if (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n) = d then
        (universalPbwBasis R σ).repr w p
      else 0 := by
  classical
  let d₀ := w.totalDegree
  have hmem : w ∈ pbwDegreeLE R σ d₀ := mem_pbwDegreeLE.mpr le_rfl
  rw [pbwDegreeLE_eq_span] at hmem
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by simp only [map_add, add_apply, ihx, ihy]; split_ifs <;> abel)
    (fun r x _ ih ↦ by simp only [map_smul, smul_apply, ih]; split_ifs <;> simp) hmem
  rintro _ ⟨⟨α, β⟩, _, rfl⟩
  have hmon : pbwLinearMap R σ (MvPolynomial.monomial β (MvPolynomial.monomial α 1)) =
      universalPbwBasis R σ (α, β) := by
    rw [pbwLinearMap_monomial, ofMvPolynomialX_monomial, one_smul, universalPbwBasis_apply]
  rw [homogeneousSlice_universalPbwBasis]; dsimp only
  by_cases hdeg : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) = d
  · simp only [hdeg, ↓reduceIte, hmon, Module.Basis.repr_self, Finsupp.single_apply]
    rcases eq_or_ne p (α, β) with rfl | hne <;> simp [*]
  · simp only [hdeg, ↓reduceIte, map_zero, zero_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    rcases eq_or_ne p (α, β) with rfl | hne <;> simp [*]

/-- For any nonzero `w : WeylAlgebra R σ`, its top homogeneous symbol slice is nonzero. -/
theorem homogeneousSlice_totalDegree_ne_zero {w : WeylAlgebra R σ} (hw : w ≠ 0) :
    homogeneousSlice R σ w.totalDegree w ≠ 0 := by
  let c := (universalPbwBasis R σ).repr w
  have hc_ne : c ≠ 0 := (universalPbwBasis R σ).repr.map_ne_zero_iff.mpr hw
  obtain ⟨p₀, hp₀, hsup⟩ := Finset.exists_mem_eq_sup c.support
    (Finsupp.support_nonempty_iff.mpr hc_ne)
    (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n))
  have hp₀_deg : (p₀.1.sum fun _ n ↦ n) + (p₀.2.sum fun _ n ↦ n) = w.totalDegree := hsup.symm
  intro hzero; have hval := coeff_pbwLinearMap_homogeneousSlice w.totalDegree w p₀
  simp only [hzero, map_zero, zero_apply, hp₀_deg, ↓reduceIte] at hval
  exact Finsupp.mem_support_iff.mp hp₀ hval.symm

/-- Multiplicativity of `homogeneousSlice` on filtered products over any commutative ring `R`. -/
theorem homogeneousSlice_mul {u v : WeylAlgebra R σ} {d₁ d₂ : ℕ}
    (hu : u ∈ pbwDegreeLE R σ d₁) (hv : v ∈ pbwDegreeLE R σ d₂) :
    homogeneousSlice R σ (d₁ + d₂) (u * v) =
      homogeneousSlice R σ d₁ u * homogeneousSlice R σ d₂ v := by
  rw [pbwDegreeLE_eq_span] at hu hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [add_mul, map_add, map_add, add_mul, ihx, ihy])
    (fun r x _ ih ↦ by rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ih]) hu
  rintro _ ⟨⟨α, β⟩, hd₁, rfl⟩; dsimp only at hd₁
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [mul_add, map_add, map_add, mul_add, ihx, ihy])
    (fun r x _ ih ↦ by rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, ih]) hv
  rintro _ ⟨⟨γ, δ⟩, hd₂, rfl⟩; dsimp only at hd₂
  have hrem_zero : homogeneousSlice R σ (d₁ + d₂)
      (universalPbwBasis R σ (α, β) * universalPbwBasis R σ (γ, δ) -
        universalPbwBasis R σ (α + γ, β + δ)) = 0 := by
    by_cases h0 : d₁ = 0 ∨ d₂ = 0
    · rw [universalPbwBasis_mul_sub_eq_zero_of_zero α β γ δ hd₁ hd₂ h0, map_zero]
    · push Not at h0
      exact homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (m := d₁ + d₂ - 2) (by omega)
        (universalPbwBasis_mul_sub_mem_pbwDegreeLE α β γ δ hd₁ hd₂)
  have hlead_eq : homogeneousSlice R σ (d₁ + d₂)
      (universalPbwBasis R σ (α, β) * universalPbwBasis R σ (γ, δ)) =
      homogeneousSlice R σ (d₁ + d₂) (universalPbwBasis R σ (α + γ, β + δ)) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hrem_zero)
  rw [hlead_eq, homogeneousSlice_universalPbwBasis, homogeneousSlice_universalPbwBasis,
    homogeneousSlice_universalPbwBasis]; dsimp only
  have hiff : ((α + γ).sum fun _ n ↦ n) + ((β + δ).sum fun _ n ↦ n) = d₁ + d₂ ↔
      ((α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) = d₁) ∧
      ((γ.sum fun _ n ↦ n) + (δ.sum fun _ n ↦ n) = d₂) := by
    rw [sum_finsupp_add, sum_finsupp_add]; omega
  by_cases h : ((α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) = d₁) ∧
      ((γ.sum fun _ n ↦ n) + (δ.sum fun _ n ↦ n) = d₂)
  · simp only [hiff.mpr h, h.1, h.2, ↓reduceIte, MvPolynomial.monomial_mul_monomial, mul_one]
  · simp only [mt hiff.mp h, ↓reduceIte]; rcases not_and_or.mp h with h1 | h2
    · simp [h1]
    · simp [h2]

/-- **Exact degree additivity**: over an integral domain `R`, `(u * v).totalDegree =
u.totalDegree + v.totalDegree` for all nonzero `u, v : WeylAlgebra R σ`. -/
theorem totalDegree_mul [IsDomain R] {u v : WeylAlgebra R σ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u * v).totalDegree = u.totalDegree + v.totalDegree := by
  have hprod_ne : homogeneousSlice R σ (u.totalDegree + v.totalDegree) (u * v) ≠ 0 := by
    rw [homogeneousSlice_mul (mem_pbwDegreeLE.mpr le_rfl) (mem_pbwDegreeLE.mpr le_rfl)]
    exact mul_ne_zero (homogeneousSlice_totalDegree_ne_zero hu)
      (homogeneousSlice_totalDegree_ne_zero hv)
  refine le_antisymm (totalDegree_mul_le u v) ?_; by_contra! hlt
  exact hprod_ne (homogeneousSlice_eq_zero_of_mem_pbwDegreeLE hlt (mem_pbwDegreeLE.mpr le_rfl))

/-- Over any integral domain `R`, `WeylAlgebra R σ` has no zero divisors. -/
instance instNoZeroDivisors [IsDomain R] : NoZeroDivisors (WeylAlgebra R σ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {u v} huv := by
    by_contra! hne
    have hprod_ne : homogeneousSlice R σ (u.totalDegree + v.totalDegree) (u * v) ≠ 0 := by
      rw [homogeneousSlice_mul (mem_pbwDegreeLE.mpr le_rfl) (mem_pbwDegreeLE.mpr le_rfl)]
      exact mul_ne_zero (homogeneousSlice_totalDegree_ne_zero hne.1)
        (homogeneousSlice_totalDegree_ne_zero hne.2)
    rw [huv, map_zero] at hprod_ne; exact hprod_ne rfl

/-- Over any integral domain `R` (of any characteristic), `WeylAlgebra R σ` is a domain. -/
instance instIsDomainUniversal [IsDomain R] : IsDomain (WeylAlgebra R σ) :=
  NoZeroDivisors.to_isDomain (WeylAlgebra R σ)

/-- Over an integral domain `R`, `(u ^ n).totalDegree = n * u.totalDegree` for all `u` and `n`. -/
@[simp, grind =] theorem totalDegree_pow [IsDomain R] (u : WeylAlgebra R σ) (n : ℕ) :
    (u ^ n).totalDegree = n * u.totalDegree := by
  rcases eq_or_ne u 0 with rfl | hu
  · rcases eq_or_ne n 0 with rfl | hn; · simp
    · simp [zero_pow hn]
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', totalDegree_mul hu (pow_ne_zero n hu), ih, Nat.succ_mul, add_comm]

end TotalDegreeRing
end WeylAlgebra

section JacobsonCommutatorPower
namespace Ring

private lemma addMonoidEnd_mulLeft_pow_apply {A : Type*} [Ring A] (u : A) (i : ℕ) (x : A) :
    ((AddMonoid.End.mulLeft u ^ i : AddMonoid.End A)) x = u ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']; change u * ((AddMonoid.End.mulLeft u ^ i) x) = u ^ (i + 1) * x
    rw [ih, pow_succ', mul_assoc]

private lemma addMonoidEnd_mulRight_pow_apply {A : Type*} [Ring A] (u : A) (j : ℕ) (x : A) :
    ((AddMonoid.End.mulRight u ^ j : AddMonoid.End A)) x = x * u ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']; change ((AddMonoid.End.mulRight u ^ j) x) * u = x * u ^ (j + 1)
    rw [ih, pow_succ, mul_assoc]

private lemma addMonoidEnd_sum_apply {A ι : Type*} [Ring A] (s : Finset ι)
    (f : ι → AddMonoid.End A) (w : A) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (f a w + ·) ih

private lemma expChar_addMonoidEnd {A : Type*} [Ring A] (p : ℕ) [ExpChar A p] :
    ExpChar (AddMonoid.End A) p := by
  have hcast : ∀ (n : ℕ) (x : A), ((n : AddMonoid.End A)) x = (n : A) * x := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add_one]
      change ((n : AddMonoid.End A)) x + (1 : AddMonoid.End A) x = ((n + 1 : ℕ) : A) * x
      rw [ih, AddMonoid.End.one_apply, Nat.cast_add_one, add_one_mul]
  have hchar : ∀ q : ℕ, CharP A q → CharP (AddMonoid.End A) q := fun q _ ↦
    ⟨fun n ↦ ⟨fun hn ↦ (CharP.cast_eq_zero_iff A q n).mp <| by
        have h1 := DFunLike.congr_fun hn 1; rw [hcast, mul_one] at h1; exact h1,
      fun hq ↦ by
        ext x; change ((n : AddMonoid.End A)) x = 0
        rw [hcast, (CharP.cast_eq_zero_iff A q n).mpr hq, zero_mul]⟩⟩
  rcases ‹ExpChar A p› with h0 | hp
  · have : CharP (AddMonoid.End A) 0 := hchar 0 (CharP.ofCharZero A)
    have : CharZero (AddMonoid.End A) := CharP.charP_to_charZero (AddMonoid.End A)
    exact ExpChar.zero
  · have : CharP (AddMonoid.End A) p := hchar p inferInstance; exact ExpChar.prime hp

/-- **Iterated adjoint geometric expansion** in exponential characteristic `p`: in any associative
ring `A` with `[ExpChar A p]`, iterating `x ↦ ⁅u, x⁆` `p ^ k - 1` times yields
`∑ i ∈ Finset.range (p ^ k), u ^ i * w * u ^ (p ^ k - 1 - i)`. -/
theorem lie_iterate_expChar_pow_sub_one {A : Type*} [Ring A] (p k : ℕ) [ExpChar A p] (u w : A) :
    (fun x ↦ ⁅u, x⁆)^[p ^ k - 1] w =
      ∑ i ∈ Finset.range (p ^ k), u ^ i * w * u ^ (p ^ k - 1 - i) := by
  have _ : ExpChar (AddMonoid.End A) p := expChar_addMonoidEnd p
  let L : AddMonoid.End A := AddMonoid.End.mulLeft u
  let R : AddMonoid.End A := AddMonoid.End.mulRight u
  have hcomm : Commute L R := by ext x; exact (mul_assoc u x u).symm
  have hfn : (⇑(L - R) : A → A) = fun x ↦ ⁅u, x⁆ := funext fun x ↦ (Ring.lie_def u x).symm
  have hpow := DFunLike.congr_fun (ExpChar.commute_sub_pow_expChar_pow_sub_one p k hcomm) w
  rw [AddMonoid.End.coe_pow, hfn, addMonoidEnd_sum_apply] at hpow
  refine hpow.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (L ^ i) ((R ^ (p ^ k - 1 - i)) w) = u ^ i * w * u ^ (p ^ k - 1 - i)
  rw [addMonoidEnd_mulRight_pow_apply, addMonoidEnd_mulLeft_pow_apply, mul_assoc]

/-- **Iterated adjoint binomial identity in prime characteristic `p`**: in any associative ring `A`
of prime characteristic `p`, `(fun x ↦ ⁅u, x⁆)^[p - 1] w = ∑ i ∈ Finset.range p,
u ^ i * w * u ^ (p - 1 - i)`. -/
theorem lie_iterate_char_sub_one {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (u w : A) :
    (fun x ↦ ⁅u, x⁆)^[p - 1] w = ∑ i ∈ Finset.range p, u ^ i * w * u ^ (p - 1 - i) := by
  have : ExpChar A p := ExpChar.prime Fact.out
  simpa only [pow_one] using lie_iterate_expChar_pow_sub_one p 1 u w

end Ring

namespace Ring
section JacobsonPower
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Jacobson's $p$-th power commutator formula (iterated-commutativity form)**: in any associative
ring `A` of prime characteristic `p`, if `b` commutes with `(fun x ↦ ⁅a, x⁆)^[m] b` for every
`m < p - 1`, then `(a + b) ^ p = a ^ p + b ^ p + (fun x ↦ ⁅a, x⁆)^[p - 1] b`. -/
theorem add_pow_char_of_commute_lie_iterate {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {a b : A} (hcomm : ∀ m < p - 1, Commute b ((fun x ↦ ⁅a, x⁆)^[m] b)) :
    (a + b) ^ p = a ^ p + b ^ p + (fun x ↦ ⁅a, x⁆)^[p - 1] b := by
  have hp : p.Prime := Fact.out
  have : ExpChar A p := ExpChar.prime hp
  have hiter : ∀ m : ℕ, (LieAlgebra.ad ℤ A a ^ m) b = (fun x ↦ ⁅a, x⁆)^[m] b := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply', LieAlgebra.ad_apply]
  rw [add_comm a b, TauCeti.LieAlgebra.add_pow_eq_jacobson p b a, add_comm (b ^ p) (a ^ p),
    TauCeti.LieAlgebra.jacobson_eq_ad_pow_of_lie_ad_pow_eq_zero (R := ℤ) hp.one_lt
      (fun k hk ↦ by rw [hiter k]; exact sub_eq_zero.mpr (hcomm k hk)),
    hiter (p - 1)]

/-- **Jacobson's $p$-th power commutator identity**: in any associative ring `A` of prime
characteristic `p`, if `s : Set A` is a pairwise commuting subset containing `b` and stable under
`⁅a, ·⁆`, then `(a + b) ^ p = a ^ p + b ^ p + (fun x ↦ ⁅a, x⁆)^[p - 1] b`. -/
theorem add_pow_char_of_commute_ad {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {s : Set A} (hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y) {a b : A} (hb : b ∈ s)
    (had : ∀ x ∈ s, ⁅a, x⁆ ∈ s) :
    (a + b) ^ p = a ^ p + b ^ p + (fun x ↦ ⁅a, x⁆)^[p - 1] b := by
  have hmem : ∀ m : ℕ, (fun x ↦ ⁅a, x⁆)^[m] b ∈ s := fun m ↦ by
    induction m with
    | zero => exact hb
    | succ m ih => rw [Function.iterate_succ_apply']; exact had _ ih
  exact add_pow_char_of_commute_lie_iterate p fun m _ ↦ hs b hb _ (hmem m)

end JacobsonPower
end Ring
end JacobsonCommutatorPower

namespace WeylAlgebra
section Witnesses

/-- In `WeylAlgebra (ZMod 2) Unit`, `D ^ 2 ≠ 0` (witnessing the characteristic-free PBW basis in
positive characteristic, in contrast to `MvPolynomial.weylPderiv (ZMod 2) () ^ 2 = 0`). -/
theorem D_sq_ne_zero_zmod_two :
    D (ZMod 2) () ^ 2 ≠ (0 : WeylAlgebra (ZMod 2) Unit) := by
  have hD : D (ZMod 2) () ^ 2 = universalPbwBasis (ZMod 2) Unit (0, Finsupp.single () 2) := by simp
  rw [hD]; exact (universalPbwBasis (ZMod 2) Unit).ne_zero _

/-- In `WeylAlgebra (ZMod 2) Unit`, `(D + X ^ 2) ^ 2 = D ^ 2 + X ^ 4` via Jacobson's $p$-th power
formula, since `⁅D, X ^ 2⁆ = 2 • X = 0` in characteristic `2`. -/
theorem add_sq_D_X_sq_zmod_two :
    (D (ZMod 2) () + X (ZMod 2) () ^ 2) ^ 2 =
      D (ZMod 2) () ^ 2 + X (ZMod 2) () ^ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Ring.add_pow_char_of_commute_lie_iterate 2 (fun m hm ↦ by
    obtain rfl : m = 0 := by omega
    exact Commute.refl _)]
  have hlie : ⁅D (ZMod 2) (), X (ZMod 2) () ^ 2⁆ = 0 := by
    rw [Ring.lie_def, D_mul_X_pow_self]
    simp only [Nat.reduceSub, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_smul, add_zero, sub_self]
  simp [hlie, ← pow_mul]

/-- In `WeylAlgebra (ZMod 2) Unit`, `(D + X) ^ 2 = D ^ 2 + X ^ 2 + 1`, with nonvanishing Jacobson
commutator correction `⁅D, X⁆ = 1 ≠ 0` of total degree `0 = 1 + 1 - 2`. -/
theorem add_sq_D_X_zmod_two :
    (D (ZMod 2) () + X (ZMod 2) ()) ^ 2 =
      D (ZMod 2) () ^ 2 + X (ZMod 2) () ^ 2 + 1 ∧
      (D (ZMod 2) () + X (ZMod 2) ()) ^ 2 ≠ D (ZMod 2) () ^ 2 + X (ZMod 2) () ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq : (D (ZMod 2) () + X (ZMod 2) ()) ^ 2 =
      D (ZMod 2) () ^ 2 + X (ZMod 2) () ^ 2 + 1 := by
    rw [Ring.add_pow_char_of_commute_lie_iterate 2 (fun m hm ↦ by
      obtain rfl : m = 0 := by omega
      exact Commute.refl _)]
    simp [Ring.lie_def, D_mul_X_sub_X_mul_D_self]
  refine ⟨heq, fun hbad ↦ one_ne_zero (α := WeylAlgebra (ZMod 2) Unit) ?_⟩
  exact add_left_cancel (a := D (ZMod 2) () ^ 2 + X (ZMod 2) () ^ 2)
    (by rw [add_zero]; exact heq.symm.trans hbad)

end Witnesses
end WeylAlgebra
