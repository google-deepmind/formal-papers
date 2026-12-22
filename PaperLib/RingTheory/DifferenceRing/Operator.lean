module

public import PaperLib.ModelTheory.Geometric.DifferenceField.Casorati
public import PaperLib.ModelTheory.Geometric.DifferenceField.InversiveHull
public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Algebra.OreExtension.SkewPolynomial

/-!
# Forward Difference Operators, Shift Ore Algebras, and Sequence Germs

This module develops the operator-algebraic and sequence-germ foundations of difference algebra
over canonical Mathlib and `TauCeti` carriers:

- **Forward difference skew derivations (`AlgHom.diffLinearMap`, `AlgHom.diffSigmaDerivation`)**:
  for a `k`-algebra endomorphism $\sigma : R \to R$ of a not-necessarily-commutative ring $R$,
  the forward difference $\Delta_\sigma(a) = \sigma(a) - a$ is a $k$-linear map and a
  $\sigma$-derivation (`TauCeti.SigmaDerivation σ`) satisfying the discrete Leibniz identity
  $\Delta_\sigma(ab) = \sigma(a)\Delta_\sigma(b) + \Delta_\sigma(a)b$ (and its symmetric form
  $a\Delta_\sigma(b) + \Delta_\sigma(a)\sigma(b)$), with kernel equal to the $\sigma$-fixed locus.
- **Newton forward-difference expansion and binomial inversion
  (`AlgHom.iterate_apply_eq_sum_diffLinearMap`, `AlgHom.diffLinearMap_pow_apply_eq_sum`)**:
  evaluating powers in the noncommutative endomorphism algebra $\mathrm{End}_k(R)$ expands
  $\sigma^n(a) = \sum_{j=0}^n \binom{n}{j} \Delta_\sigma^j(a)$ and inverts via
  $\Delta_\sigma^n(a) = \sum_{j=0}^n (-1)^{n-j} \binom{n}{j} \sigma^j(a)$.
- **Difference-to-shift Ore isomorphism (`AlgHom.diffOreAlgEquivShiftOre`,
  `AlgHom.diffOreAlgEquivSkewPolynomial`) and operator representations (`AlgHom.shiftEndAlgHom`,
  `AlgHom.diffEndAlgHom`, `RingHom.monicShiftOreOp`)**:
  the variable change $X \mapsto X - 1$ identifies the difference Ore algebra
  $R[X; \sigma, \Delta_\sigma]$ with the pure shift Ore algebra $R[X; \sigma, 0]$ (and with
  `SkewPolynomial R`), intertwining their canonical left-operator representations into
  $\mathrm{End}_k(R)$ and recovering `RingHom.linearDiffKer` over difference fields.
- **Sequence shifts and tail germs (`Pi.seqShiftEndo`, `Filter.Germ.shiftEquiv`,
  `Pi.seqShiftInversiveHullEquiv`, `Pi.seqShiftInversiveHullEquiv_toRingHom`)**:
  the unilateral shift $(f_n) \mapsto (f_{n+1})$ on $\mathbb{N} \to R$ is surjective, fails to be
  injective (hence is non-inversive) whenever $R$ is nontrivial, and has inversive hull canonically
  isomorphic as a difference ring to the ring of sequence germs `Filter.Germ Filter.atTop R` under
  the shift automorphism `Filter.Germ.shiftEquiv R`, whose fixed locus consists precisely of
  eventually constant germs.

## Main declarations

- `AlgHom.diffLinearMap`, `AlgHom.diffSigmaDerivation`: forward difference linear operator and
  skew derivation $\Delta_\sigma(a) = \sigma(a) - a$.
- `AlgHom.diffSigmaDerivation_mul`, `AlgHom.diffSigmaDerivation_mul'`,
  `AlgHom.mem_ker_diffLinearMap_iff`: discrete Leibniz rules and fixed-locus kernel description.
- `AlgHom.iterate_apply_eq_sum_diffLinearMap`, `AlgHom.diffLinearMap_pow_apply_eq_sum`:
  Newton forward-difference series and alternating binomial inversion.
- `AlgHom.diffOreToShiftOre`, `AlgHom.shiftOreToDiffOre`, `AlgHom.diffOreAlgEquivShiftOre`,
  `AlgHom.diffOreAlgEquivSkewPolynomial`: $k$-algebra isomorphism
  $R[X; \sigma, \Delta_\sigma] \simeq_k R[X; \sigma, 0] \simeq_k R[X; \sigma]$.
- `AlgHom.shiftEndAlgHom`, `AlgHom.diffEndAlgHom`,
  `AlgHom.shiftEndAlgHom_comp_diffOreAlgEquivShiftOre`, `RingHom.toEqLocusFieldAlgHom`,
  `RingHom.monicShiftOreOp`, `RingHom.ker_shiftEndAlgHom_monicShiftOreOp`: action representations
  into `Module.End k R` and bridge to `RingHom.linearDiffKer`.
- `Pi.seqShiftEndo`, `Filter.Germ.shiftEquiv`, `Filter.Germ.shiftEquiv_eq_self_iff_isConstant`,
  `Pi.seqShiftInversiveHullEquiv`: unilateral sequence shift, germ shift automorphism, fixed-locus
  characterization, and inversive hull identification with `Filter.Germ Filter.atTop R`.
-/

@[expose] public section

open TauCeti

/-! ### Forward difference operators, discrete Leibniz rules, and Newton expansions -/

namespace AlgHom

section ForwardDifference

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The forward difference operator $\Delta_\sigma = \sigma - \mathrm{id}_R$ associated to a
$k$-algebra endomorphism $\sigma : R \to R$, viewed as a $k$-linear endomorphism of $R$. -/
def diffLinearMap (σ : R →ₐ[k] R) : R →ₗ[k] R :=
  σ.toLinearMap - LinearMap.id

/-- Operator-level unfolding of `AlgHom.diffLinearMap` as `σ.toLinearMap - LinearMap.id`. -/
theorem diffLinearMap_def (σ : R →ₐ[k] R) : σ.diffLinearMap = σ.toLinearMap - LinearMap.id := rfl

/-- Evaluation of `AlgHom.diffLinearMap` at $a \in R$ equals $\sigma(a) - a$. -/
@[simp, grind =]
theorem diffLinearMap_apply (σ : R →ₐ[k] R) (a : R) : σ.diffLinearMap a = σ a - a := rfl

/-- The forward difference operator vanishes on the multiplicative identity $1 \in R$. -/
theorem diffLinearMap_one (σ : R →ₐ[k] R) : σ.diffLinearMap 1 = 0 := by simp

@[simp]
theorem diffLinearMap_id : (AlgHom.id k R).diffLinearMap = 0 := by ext a; simp

/-- An element $a \in R$ lies in the kernel of the forward difference operator $\Delta_\sigma$ if
and only if $a$ is fixed by $\sigma$. -/
theorem mem_ker_diffLinearMap_iff (σ : R →ₐ[k] R) {a : R} :
    a ∈ LinearMap.ker σ.diffLinearMap ↔ σ a = a := by
  rw [LinearMap.mem_ker, diffLinearMap_apply, sub_eq_zero]

/-- The forward difference operator $\Delta_\sigma(a) = \sigma(a) - a$ bundled as a skew
derivation `TauCeti.SigmaDerivation σ` satisfying
$\Delta_\sigma(ab) = \sigma(a)\Delta_\sigma(b) + \Delta_\sigma(a)b$. -/
def diffSigmaDerivation (σ : R →ₐ[k] R) : SigmaDerivation σ where
  toLinearMap := σ.diffLinearMap
  leibniz' a b := by
    simp only [diffLinearMap_apply, map_mul, mul_sub, sub_mul]
    abel
  map_one' := σ.diffLinearMap_one

/-- Underlying linear map characterization of `AlgHom.diffSigmaDerivation`. -/
theorem diffSigmaDerivation_def (σ : R →ₐ[k] R) :
    σ.diffSigmaDerivation.toLinearMap = σ.diffLinearMap := rfl

/-- Evaluation of `AlgHom.diffSigmaDerivation` at $a \in R$ equals $\sigma(a) - a$. -/
@[simp, grind =]
theorem diffSigmaDerivation_apply (σ : R →ₐ[k] R) (a : R) :
    σ.diffSigmaDerivation a = σ a - a := rfl

/-- Coercion of `AlgHom.diffSigmaDerivation` to a function agrees with `AlgHom.diffLinearMap`. -/
@[simp]
theorem coe_diffSigmaDerivation (σ : R →ₐ[k] R) :
    ⇑σ.diffSigmaDerivation = ⇑σ.diffLinearMap := rfl

@[simp]
theorem diffSigmaDerivation_id :
    (AlgHom.id k R).diffSigmaDerivation = 0 := by ext a; simp

/-- Left-twisted discrete Leibniz formula for the forward difference skew derivation:
$\Delta_\sigma(ab) = \sigma(a)\Delta_\sigma(b) + \Delta_\sigma(a)b$. -/
theorem diffSigmaDerivation_mul (σ : R →ₐ[k] R) (a b : R) :
    σ.diffSigmaDerivation (a * b) =
      σ a * σ.diffSigmaDerivation b + σ.diffSigmaDerivation a * b :=
  σ.diffSigmaDerivation.leibniz a b

/-- Right-twisted symmetric discrete Leibniz formula for the forward difference skew derivation:
$\Delta_\sigma(ab) = a\Delta_\sigma(b) + \Delta_\sigma(a)\sigma(b)$. -/
theorem diffSigmaDerivation_mul' (σ : R →ₐ[k] R) (a b : R) :
    σ.diffSigmaDerivation (a * b) =
      a * σ.diffSigmaDerivation b + σ.diffSigmaDerivation a * σ b := by
  simp only [diffSigmaDerivation_apply, map_mul, mul_sub, sub_mul]
  abel

private lemma toLinearMap_pow_apply (σ : R →ₐ[k] R) (n : ℕ) (a : R) :
    ((σ.toLinearMap : Module.End k R) ^ n) a = (σ^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, AlgHom.toLinearMap_apply, Function.iterate_succ_apply']

private lemma neg_one_end_pow_apply (n : ℕ) (a : R) :
    ((-1 : Module.End k R) ^ n) a = ((-1 : ℤ) ^ n) • a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.neg_apply, one_apply_eq_self, pow_succ',
      mul_smul, neg_one_smul]

/-- Newton forward-difference expansion of iterates: for any $k$-algebra endomorphism
$\sigma : R \to R$ and $n \in \mathbb{N}$,
$\sigma^n(a) = \sum_{j=0}^n \binom{n}{j} \Delta_\sigma^j(a)$. -/
theorem iterate_apply_eq_sum_diffLinearMap (σ : R →ₐ[k] R) (n : ℕ) (a : R) :
    (σ^[n]) a = ∑ j ∈ Finset.range (n + 1), n.choose j • ((σ.diffLinearMap ^ j) a) := by
  have hadd : (σ.toLinearMap : Module.End k R) = σ.diffLinearMap + 1 := by
    ext x
    simp [diffLinearMap_def]
  have hcomm : Commute (σ.diffLinearMap : Module.End k R) 1 := Commute.one_right _
  have hpow := hcomm.add_pow n
  rw [← hadd] at hpow
  have happ := LinearMap.congr_fun hpow a
  rw [toLinearMap_pow_apply, LinearMap.sum_apply] at happ
  refine happ.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply]

/-- Alternating binomial inversion for iterated forward differences: for any $k$-algebra
endomorphism $\sigma : R \to R$ and $n \in \mathbb{N}$,
$\Delta_\sigma^n(a) = \sum_{j=0}^n (-1)^{n-j} \binom{n}{j} \sigma^j(a)$. -/
theorem diffLinearMap_pow_apply_eq_sum (σ : R →ₐ[k] R) (n : ℕ) (a : R) :
    (σ.diffLinearMap ^ n) a =
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - j)) • (n.choose j • (σ^[j]) a) := by
  have hsub : (σ.diffLinearMap : Module.End k R) = σ.toLinearMap + (-1 : Module.End k R) := by
    ext x
    simp [diffLinearMap_def, sub_eq_add_neg]
  have hcomm : Commute (σ.toLinearMap : Module.End k R) (-1 : Module.End k R) :=
    (Commute.one_right (σ.toLinearMap : Module.End k R)).neg_right
  have hpow := hcomm.add_pow n
  rw [← hsub] at hpow
  have happ := LinearMap.congr_fun hpow a
  rw [LinearMap.sum_apply] at happ
  refine happ.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply, mul_apply_eq_comp,
    neg_one_end_pow_apply, map_zsmul, toLinearMap_pow_apply, smul_comm]

end ForwardDifference

/-! ### Difference-to-shift Ore algebra isomorphism and endomorphism representations -/

section OreEquiv

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The canonical $k$-algebra homomorphism $R[X; \sigma, \Delta_\sigma] \to R[X; \sigma, 0]$
fixing left coefficients $C(a)$ and mapping the difference indeterminate $X$ to $X - 1$. -/
noncomputable def diffOreToShiftOre (σ : R →ₐ[k] R) :
    OreExtension σ σ.diffSigmaDerivation →ₐ[k] OreExtension σ 0 :=
  OreExtension.liftAlgHom OreExtension.CAlgHom (OreExtension.X - 1) fun a ↦ by
    simp only [OreExtension.CAlgHom_eq_C, diffSigmaDerivation_apply, map_sub, sub_mul, one_mul,
      mul_sub, mul_one, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
      add_zero]
    abel

/-- Definitional presentation of `AlgHom.diffOreToShiftOre` via `OreExtension.liftAlgHom`. -/
theorem diffOreToShiftOre_def (σ : R →ₐ[k] R) :
    σ.diffOreToShiftOre =
      OreExtension.liftAlgHom OreExtension.CAlgHom (OreExtension.X - 1) (fun a ↦ by
        simp only [OreExtension.CAlgHom_eq_C, diffSigmaDerivation_apply, map_sub, sub_mul, one_mul,
          mul_sub, mul_one, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply,
          map_zero, add_zero]
        abel) :=
  rfl

@[simp, grind =]
theorem diffOreToShiftOre_C (σ : R →ₐ[k] R) (a : R) :
    σ.diffOreToShiftOre (OreExtension.C a) = OreExtension.C a := by
  rw [diffOreToShiftOre_def, OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C]

@[simp, grind =]
theorem diffOreToShiftOre_X (σ : R →ₐ[k] R) :
    σ.diffOreToShiftOre OreExtension.X = OreExtension.X - 1 := by
  rw [diffOreToShiftOre_def, OreExtension.liftAlgHom_X]

/-- The canonical $k$-algebra homomorphism $R[X; \sigma, 0] \to R[X; \sigma, \Delta_\sigma]$
fixing left coefficients $C(a)$ and mapping the shift indeterminate $X$ to $X + 1$. -/
noncomputable def shiftOreToDiffOre (σ : R →ₐ[k] R) :
    OreExtension σ 0 →ₐ[k] OreExtension σ σ.diffSigmaDerivation :=
  OreExtension.liftAlgHom OreExtension.CAlgHom (OreExtension.X + 1) fun a ↦ by
    simp only [OreExtension.CAlgHom_eq_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
      add_zero, add_mul, one_mul, mul_add, mul_one, OreExtension.X_mul_C,
      diffSigmaDerivation_apply, map_sub]
    abel

/-- Definitional presentation of `AlgHom.shiftOreToDiffOre` via `OreExtension.liftAlgHom`. -/
theorem shiftOreToDiffOre_def (σ : R →ₐ[k] R) :
    σ.shiftOreToDiffOre =
      OreExtension.liftAlgHom OreExtension.CAlgHom (OreExtension.X + 1) (fun a ↦ by
        simp only [OreExtension.CAlgHom_eq_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
          add_zero, add_mul, one_mul, mul_add, mul_one, OreExtension.X_mul_C,
          diffSigmaDerivation_apply, map_sub]
        abel) :=
  rfl

@[simp, grind =]
theorem shiftOreToDiffOre_C (σ : R →ₐ[k] R) (a : R) :
    σ.shiftOreToDiffOre (OreExtension.C a) = OreExtension.C a := by
  rw [shiftOreToDiffOre_def, OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C]

@[simp, grind =]
theorem shiftOreToDiffOre_X (σ : R →ₐ[k] R) :
    σ.shiftOreToDiffOre OreExtension.X = OreExtension.X + 1 := by
  rw [shiftOreToDiffOre_def, OreExtension.liftAlgHom_X]

@[simp]
theorem shiftOreToDiffOre_comp_diffOreToShiftOre (σ : R →ₐ[k] R) :
    σ.shiftOreToDiffOre.comp σ.diffOreToShiftOre =
      AlgHom.id k (OreExtension σ σ.diffSigmaDerivation) :=
  OreExtension.algHom_ext (by simp) (by simp)

@[simp]
theorem diffOreToShiftOre_comp_shiftOreToDiffOre (σ : R →ₐ[k] R) :
    σ.diffOreToShiftOre.comp σ.shiftOreToDiffOre =
      AlgHom.id k (OreExtension σ 0) :=
  OreExtension.algHom_ext (by simp) (by simp)

/-- The canonical $k$-algebra isomorphism $R[X; \sigma, \Delta_\sigma] \simeq_k R[X; \sigma, 0]$
between the forward-difference Ore extension and the pure shift Ore extension, fixing left
coefficients $C(a)$ and sending $X \mapsto X - 1$ with inverse $X \mapsto X + 1$. -/
noncomputable def diffOreAlgEquivShiftOre (σ : R →ₐ[k] R) :
    OreExtension σ σ.diffSigmaDerivation ≃ₐ[k] OreExtension σ 0 :=
  AlgEquiv.ofAlgHom σ.diffOreToShiftOre σ.shiftOreToDiffOre
    σ.diffOreToShiftOre_comp_shiftOreToDiffOre
    σ.shiftOreToDiffOre_comp_diffOreToShiftOre

/-- Forward underlying `AlgHom` of `AlgHom.diffOreAlgEquivShiftOre`. -/
theorem diffOreAlgEquivShiftOre_def (σ : R →ₐ[k] R) :
    (σ.diffOreAlgEquivShiftOre :
      OreExtension σ σ.diffSigmaDerivation →ₐ[k] OreExtension σ 0) = σ.diffOreToShiftOre :=
  rfl

/-- Underlying forward map of `AlgHom.diffOreAlgEquivShiftOre`. -/
theorem coe_diffOreAlgEquivShiftOre (σ : R →ₐ[k] R) :
    ⇑σ.diffOreAlgEquivShiftOre = ⇑σ.diffOreToShiftOre :=
  rfl

/-- Underlying inverse map of `AlgHom.diffOreAlgEquivShiftOre`. -/
theorem coe_diffOreAlgEquivShiftOre_symm (σ : R →ₐ[k] R) :
    ⇑σ.diffOreAlgEquivShiftOre.symm = ⇑σ.shiftOreToDiffOre :=
  rfl

/-- `AlgHom.diffOreAlgEquivShiftOre` fixes every left constant $C(a)$. -/
@[simp, grind =]
theorem diffOreAlgEquivShiftOre_C (σ : R →ₐ[k] R) (a : R) :
    σ.diffOreAlgEquivShiftOre (OreExtension.C a) = OreExtension.C a :=
  σ.diffOreToShiftOre_C a

/-- `AlgHom.diffOreAlgEquivShiftOre` maps the difference variable $X$ to $X - 1$. -/
@[simp, grind =]
theorem diffOreAlgEquivShiftOre_X (σ : R →ₐ[k] R) :
    σ.diffOreAlgEquivShiftOre OreExtension.X = OreExtension.X - 1 :=
  σ.diffOreToShiftOre_X

/-- The inverse of `AlgHom.diffOreAlgEquivShiftOre` fixes every left constant $C(a)$. -/
@[simp, grind =]
theorem diffOreAlgEquivShiftOre_symm_C (σ : R →ₐ[k] R) (a : R) :
    σ.diffOreAlgEquivShiftOre.symm (OreExtension.C a) = OreExtension.C a :=
  σ.shiftOreToDiffOre_C a

/-- The inverse of `AlgHom.diffOreAlgEquivShiftOre` maps the shift variable $X$ to $X + 1$. -/
@[simp, grind =]
theorem diffOreAlgEquivShiftOre_symm_X (σ : R →ₐ[k] R) :
    σ.diffOreAlgEquivShiftOre.symm OreExtension.X = OreExtension.X + 1 :=
  σ.shiftOreToDiffOre_X

/-- Uniqueness of the difference-to-shift Ore isomorphism: any $k$-algebra homomorphism
$f : R[X; \sigma, \Delta_\sigma] \to R[X; \sigma, 0]$ fixing every constant $C(a)$ and sending
$X$ to $X - 1$ coincides with `AlgHom.diffOreAlgEquivShiftOre`. -/
theorem eq_diffOreAlgEquivShiftOre_of_map_C_map_X (σ : R →ₐ[k] R)
    {f : OreExtension σ σ.diffSigmaDerivation →ₐ[k] OreExtension σ 0}
    (hC : ∀ a : R, f (OreExtension.C a) = OreExtension.C a)
    (hX : f OreExtension.X = OreExtension.X - 1) :
    f = (σ.diffOreAlgEquivShiftOre :
      OreExtension σ σ.diffSigmaDerivation →ₐ[k] OreExtension σ 0) :=
  OreExtension.algHom_ext
    (fun a ↦ (hC a).trans (σ.diffOreAlgEquivShiftOre_C a).symm)
    (hX.trans σ.diffOreAlgEquivShiftOre_X.symm)

section SkewPolynomialBridge

variable [MulSemiringAction (Multiplicative ℕ) R] [SMulCommClass (Multiplicative ℕ) k R]

/-- When an action of `Multiplicative ℕ` on $R$ commutes with $k$ and its generator acts as
$\sigma$, composing `AlgHom.diffOreAlgEquivShiftOre` with `OreExtension.skewPolynomialAlgEquiv`
yields a $k$-algebra isomorphism $R[X; \sigma, \Delta_\sigma] \simeq_k \mathrm{SkewPolynomial}\, R$
fixing constants and mapping $X \mapsto X - 1$. -/
noncomputable def diffOreAlgEquivSkewPolynomial (σ : R →ₐ[k] R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a) :
    OreExtension σ σ.diffSigmaDerivation ≃ₐ[k] SkewPolynomial R :=
  σ.diffOreAlgEquivShiftOre.trans (OreExtension.skewPolynomialAlgEquiv hσ)

/-- Decomposition of `AlgHom.diffOreAlgEquivSkewPolynomial` as the composite of
`AlgHom.diffOreAlgEquivShiftOre` and `OreExtension.skewPolynomialAlgEquiv`. -/
theorem diffOreAlgEquivSkewPolynomial_def (σ : R →ₐ[k] R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a) :
    σ.diffOreAlgEquivSkewPolynomial hσ =
      σ.diffOreAlgEquivShiftOre.trans (OreExtension.skewPolynomialAlgEquiv hσ) :=
  rfl

/-- `AlgHom.diffOreAlgEquivSkewPolynomial` maps $C(a)$ to `SkewPolynomial.C a`. -/
@[simp, grind =]
theorem diffOreAlgEquivSkewPolynomial_C (σ : R →ₐ[k] R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a) (a : R) :
    σ.diffOreAlgEquivSkewPolynomial hσ (OreExtension.C a) = SkewPolynomial.C a := by
  simp [diffOreAlgEquivSkewPolynomial_def]

/-- `AlgHom.diffOreAlgEquivSkewPolynomial` maps $X$ to `SkewPolynomial.X - 1`. -/
@[simp, grind =]
theorem diffOreAlgEquivSkewPolynomial_X (σ : R →ₐ[k] R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a) :
    σ.diffOreAlgEquivSkewPolynomial hσ OreExtension.X = SkewPolynomial.X - 1 := by
  simp [diffOreAlgEquivSkewPolynomial_def, map_sub]

@[simp, grind =]
theorem diffOreAlgEquivSkewPolynomial_symm_C (σ : R →ₐ[k] R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a) (a : R) :
    (σ.diffOreAlgEquivSkewPolynomial hσ).symm (SkewPolynomial.C a) = OreExtension.C a := by
  simp [diffOreAlgEquivSkewPolynomial_def]

@[simp, grind =]
theorem diffOreAlgEquivSkewPolynomial_symm_X (σ : R →ₐ[k] R)
    (hσ : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a) :
    (σ.diffOreAlgEquivSkewPolynomial hσ).symm SkewPolynomial.X = OreExtension.X + 1 := by
  simp [diffOreAlgEquivSkewPolynomial_def]

end SkewPolynomialBridge

/-- Canonical operator representation of the shift Ore algebra $R[X; \sigma, 0]$ into
$\mathrm{End}_k(R)$, sending $C(a)$ to left multiplication by $a$ and $X$ to $\sigma$. -/
noncomputable def shiftEndAlgHom (σ : R →ₐ[k] R) :
    OreExtension σ 0 →ₐ[k] Module.End k R :=
  OreExtension.liftAlgHom (Algebra.lmul k R) σ.toLinearMap fun a ↦ by
    ext b
    simp [map_mul]

/-- Definitional presentation of `AlgHom.shiftEndAlgHom` via `OreExtension.liftAlgHom`. -/
theorem shiftEndAlgHom_def (σ : R →ₐ[k] R) :
    σ.shiftEndAlgHom =
      OreExtension.liftAlgHom (Algebra.lmul k R) σ.toLinearMap (fun a ↦ by
        ext b
        simp [map_mul]) :=
  rfl

@[simp, grind =]
theorem shiftEndAlgHom_C (σ : R →ₐ[k] R) (a : R) :
    σ.shiftEndAlgHom (OreExtension.C a) = LinearMap.mulLeft k a :=
  LinearMap.ext fun b ↦ by simp [shiftEndAlgHom_def]

@[simp, grind =]
theorem shiftEndAlgHom_X (σ : R →ₐ[k] R) :
    σ.shiftEndAlgHom OreExtension.X = σ.toLinearMap := by
  rw [shiftEndAlgHom_def, OreExtension.liftAlgHom_X]

/-- Canonical operator representation of the forward-difference Ore algebra
$R[X; \sigma, \Delta_\sigma]$ into $\mathrm{End}_k(R)$, sending $C(a)$ to left multiplication by
$a$ and $X$ to $\Delta_\sigma$. -/
noncomputable def diffEndAlgHom (σ : R →ₐ[k] R) :
    OreExtension σ σ.diffSigmaDerivation →ₐ[k] Module.End k R :=
  OreExtension.liftAlgHom (Algebra.lmul k R) σ.diffLinearMap fun a ↦ by
    ext b
    simp only [mul_apply_eq_comp, LinearMap.add_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', diffLinearMap_apply, diffSigmaDerivation_apply, map_mul, sub_mul,
      mul_sub]
    abel

/-- Definitional presentation of `AlgHom.diffEndAlgHom` via `OreExtension.liftAlgHom`. -/
theorem diffEndAlgHom_def (σ : R →ₐ[k] R) :
    σ.diffEndAlgHom =
      OreExtension.liftAlgHom (Algebra.lmul k R) σ.diffLinearMap (fun a ↦ by
        ext b
        simp only [mul_apply_eq_comp, LinearMap.add_apply, Algebra.coe_lmul_eq_mul,
          LinearMap.mul_apply', diffLinearMap_apply, diffSigmaDerivation_apply, map_mul, sub_mul,
          mul_sub]
        abel) :=
  rfl

@[simp, grind =]
theorem diffEndAlgHom_C (σ : R →ₐ[k] R) (a : R) :
    σ.diffEndAlgHom (OreExtension.C a) = LinearMap.mulLeft k a :=
  LinearMap.ext fun b ↦ by simp [diffEndAlgHom_def]

@[simp, grind =]
theorem diffEndAlgHom_X (σ : R →ₐ[k] R) :
    σ.diffEndAlgHom OreExtension.X = σ.diffLinearMap := by
  rw [diffEndAlgHom_def, OreExtension.liftAlgHom_X]

/-- The difference-to-shift Ore isomorphism `AlgHom.diffOreAlgEquivShiftOre` intertwines the
canonical action representations `AlgHom.diffEndAlgHom` and `AlgHom.shiftEndAlgHom` on $R$. -/
theorem shiftEndAlgHom_comp_diffOreAlgEquivShiftOre (σ : R →ₐ[k] R) :
    σ.shiftEndAlgHom.comp
      (σ.diffOreAlgEquivShiftOre :
        OreExtension σ σ.diffSigmaDerivation →ₐ[k] OreExtension σ 0) =
      σ.diffEndAlgHom :=
  OreExtension.algHom_ext (by simp) (LinearMap.ext fun b ↦ by simp [map_sub])

@[simp]
theorem shiftEndAlgHom_diffOreAlgEquivShiftOre_apply (σ : R →ₐ[k] R)
    (P : OreExtension σ σ.diffSigmaDerivation) :
    σ.shiftEndAlgHom (σ.diffOreAlgEquivShiftOre P) = σ.diffEndAlgHom P :=
  AlgHom.congr_fun σ.shiftEndAlgHom_comp_diffOreAlgEquivShiftOre P

@[simp]
theorem shiftEndAlgHom_diffOreToShiftOre_apply (σ : R →ₐ[k] R)
    (P : OreExtension σ σ.diffSigmaDerivation) :
    σ.shiftEndAlgHom (σ.diffOreToShiftOre P) = σ.diffEndAlgHom P :=
  σ.shiftEndAlgHom_diffOreAlgEquivShiftOre_apply P

end OreEquiv

end AlgHom

/-! ### Monic linear difference operators over difference fields -/

namespace RingHom

section DifferenceFieldOperators

variable {K : Type*} [Field K]

/-- Promotion of a field endomorphism $\sigma : K \to K$ to a $K^\sigma$-algebra endomorphism over
its canonical fixed subfield `σ.eqLocusField (RingHom.id K)`. -/
def toEqLocusFieldAlgHom (σ : K →+* K) :
    K →ₐ[σ.eqLocusField (RingHom.id K)] K where
  __ := σ
  commutes' c := c.property

/-- Underlying ring homomorphism of `RingHom.toEqLocusFieldAlgHom`. -/
theorem toEqLocusFieldAlgHom_def (σ : K →+* K) : (σ.toEqLocusFieldAlgHom : K →+* K) = σ := rfl

@[simp, grind =]
theorem toEqLocusFieldAlgHom_apply (σ : K →+* K) (x : K) : σ.toEqLocusFieldAlgHom x = σ x := rfl

@[simp]
theorem coe_toEqLocusFieldAlgHom (σ : K →+* K) : ⇑σ.toEqLocusFieldAlgHom = ⇑σ := rfl

/-- The monic order-$m$ shift Ore polynomial $X^m + \sum_{r < m} C(a_r) X^r$ in
$K[X; \sigma, 0]$ over the fixed subfield $K^\sigma$. -/
noncomputable def monicShiftOreOp (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    OreExtension σ.toEqLocusFieldAlgHom 0 :=
  OreExtension.X ^ m + ∑ r : Fin m, OreExtension.C (a r) * OreExtension.X ^ r.val

/-- Definitional expansion of `RingHom.monicShiftOreOp`. -/
theorem monicShiftOreOp_def (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    σ.monicShiftOreOp a =
      OreExtension.X ^ m + ∑ r : Fin m, OreExtension.C (a r) * OreExtension.X ^ r.val :=
  rfl

private lemma toEqLocusFieldAlgHom_pow_apply (σ : K →+* K) (k : ℕ) (y : K) :
    ((σ.toEqLocusFieldAlgHom.toLinearMap :
      Module.End (σ.eqLocusField (RingHom.id K)) K) ^ k) y = (σ^[k]) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, AlgHom.toLinearMap_apply, toEqLocusFieldAlgHom_apply,
      Function.iterate_succ_apply']

@[simp]
theorem shiftEndAlgHom_monicShiftOreOp_apply (σ : K →+* K) {m : ℕ} (a : Fin m → K) (y : K) :
    σ.toEqLocusFieldAlgHom.shiftEndAlgHom (σ.monicShiftOreOp a) y =
      (σ^[m]) y + ∑ r : Fin m, a r * (σ^[r.val]) y := by
  simp only [monicShiftOreOp_def, map_add, map_pow, map_sum, map_mul, AlgHom.shiftEndAlgHom_X,
    AlgHom.shiftEndAlgHom_C, LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, toEqLocusFieldAlgHom_pow_apply]

/-- Under the canonical action representation `AlgHom.shiftEndAlgHom` of $K[X; \sigma, 0]$ on $K$,
the kernel of the monic operator `σ.monicShiftOreOp a` coincides with the $K^\sigma$-submodule of
solutions `σ.linearDiffKer a` to $\sigma^m(y) + \sum_{r < m} a_r \sigma^r(y) = 0$. -/
theorem ker_shiftEndAlgHom_monicShiftOreOp (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    LinearMap.ker (σ.toEqLocusFieldAlgHom.shiftEndAlgHom (σ.monicShiftOreOp a)) =
      σ.linearDiffKer a := by
  ext y
  rw [LinearMap.mem_ker, shiftEndAlgHom_monicShiftOreOp_apply, σ.mem_linearDiffKer_iff]

end DifferenceFieldOperators

end RingHom

/-! ### Unilateral sequence shift, sequence tail germs, and the inversive hull isomorphism -/

namespace Pi

section SeqShiftSemiring

variable (R : Type*) [Semiring R]

/-- The unilateral left-shift ring endomorphism $(f_n)_{n \ge 0} \mapsto (f_{n+1})_{n \ge 0}$ on
the sequence semiring $\mathbb{N} \to R$. -/
def seqShiftEndo : (ℕ → R) →+* (ℕ → R) where
  toFun f n := f (n + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Function-level unfolding of `Pi.seqShiftEndo`. -/
theorem seqShiftEndo_def : ⇑(seqShiftEndo R) = fun (f : ℕ → R) (n : ℕ) ↦ f (n + 1) := rfl

/-- Evaluation of `Pi.seqShiftEndo` shifts the sequence index by $1$. -/
@[simp, grind =]
theorem seqShiftEndo_apply (f : ℕ → R) (n : ℕ) : seqShiftEndo R f n = f (n + 1) := rfl

/-- Iterating `Pi.seqShiftEndo` $k$ times translates sequence indices forward by $k$. -/
theorem seqShiftEndo_iterate_apply (k : ℕ) (f : ℕ → R) (n : ℕ) :
    ((seqShiftEndo R)^[k]) f n = f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', seqShiftEndo_apply, ih, Nat.add_assoc, Nat.add_comm 1 k]

/-- The unilateral sequence shift `Pi.seqShiftEndo R` is surjective on $\mathbb{N} \to R$: every
sequence $g$ is the left shift of $(0, g_0, g_1, \dots)$. -/
theorem surjective_seqShiftEndo : Function.Surjective (seqShiftEndo R) := fun g ↦
  ⟨fun n ↦ match n with | 0 => 0 | k + 1 => g k, funext fun _ ↦ rfl⟩

/-- Over any nontrivial semiring $R$, the unilateral shift `Pi.seqShiftEndo R` is not injective
because sequences differing only at index $0$ have identical shifts. -/
theorem not_injective_seqShiftEndo [Nontrivial R] :
    ¬ Function.Injective (seqShiftEndo R) := by
  intro hinj
  have heq : seqShiftEndo R (fun n ↦ if n = 0 then (1 : R) else 0) = seqShiftEndo R 0 := by
    ext n
    simp
  have h0 := congrFun (hinj heq) 0
  simp at h0

/-- Over any nontrivial semiring $R$, the unilateral shift `Pi.seqShiftEndo R` is not inversive. -/
theorem not_isInversive_seqShiftEndo [Nontrivial R] :
    ¬ (seqShiftEndo R).IsInversive := fun hinv ↦
  not_injective_seqShiftEndo R hinv.injective

end SeqShiftSemiring

end Pi

namespace Filter.Germ

section ShiftEquiv

variable (R : Type*) [Semiring R]

/-- The canonical shift ring automorphism on the semiring of sequence tail germs
`Filter.Germ Filter.atTop R`, mapping the germ of $(f_n)$ to the germ of $(f_{n+1})$ with explicit
inverse represented by $0$ at $0$ and $f_k$ at $k + 1$. -/
def shiftEquiv :
    Filter.Germ (Filter.atTop : Filter ℕ) R ≃+* Filter.Germ (Filter.atTop : Filter ℕ) R where
  toFun := map' (fun f n ↦ f (n + 1)) fun _ _ hfg ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfg
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (Nat.le_succ_of_le hn)⟩
  invFun := map' (fun f n ↦ match n with | 0 => 0 | k + 1 => f k) fun _ _ hfg ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfg
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    cases n with
    | zero => omega
    | succ k => exact hN k (Nat.le_of_succ_le_succ hn)
  left_inv g := inductionOn g fun f ↦ by
    change ofFun (fun n ↦ match n with | 0 => 0 | k + 1 => f (k + 1)) = ofFun f
    refine coe_eq.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    cases n <;> first | omega | rfl
  right_inv g := inductionOn g fun _ ↦ rfl
  map_mul' f g := inductionOn₂ f g fun _ _ ↦ rfl
  map_add' f g := inductionOn₂ f g fun _ _ ↦ rfl

/-- Underlying forward map of `Filter.Germ.shiftEquiv` via `Filter.Germ.map'`. -/
theorem shiftEquiv_def :
    ⇑(shiftEquiv R) = map' (fun (f : ℕ → R) n ↦ f (n + 1)) (fun _ _ hfg ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfg
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (Nat.le_succ_of_le hn)⟩) :=
  rfl

/-- `Filter.Germ.shiftEquiv` acts on a sequence representative by shifting indices by $1$. -/
@[simp, grind =]
theorem shiftEquiv_coe (f : ℕ → R) :
    shiftEquiv R (f : Filter.Germ Filter.atTop R) =
      (fun n ↦ f (n + 1) : Filter.Germ Filter.atTop R) :=
  rfl

/-- The inverse of `Filter.Germ.shiftEquiv` prepends $0$ at index $0$ to a representative. -/
@[simp, grind =]
theorem shiftEquiv_symm_coe (f : ℕ → R) :
    (shiftEquiv R).symm (f : Filter.Germ Filter.atTop R) =
      (fun n ↦ (match n with | 0 => 0 | k + 1 => f k) : Filter.Germ Filter.atTop R) :=
  rfl

/-- Constant sequence germs are fixed by `Filter.Germ.shiftEquiv`. -/
@[simp]
theorem shiftEquiv_const (r : R) :
    shiftEquiv R (r : Filter.Germ Filter.atTop R) = (r : Filter.Germ Filter.atTop R) :=
  rfl

@[simp]
theorem shiftEquiv_symm_const (r : R) :
    (shiftEquiv R).symm (r : Filter.Germ Filter.atTop R) = (r : Filter.Germ Filter.atTop R) := by
  apply (shiftEquiv R).injective
  simp

variable {R}

/-- A sequence tail germ $g \in \mathrm{Germ}(\mathrm{atTop}, R)$ is fixed by
`Filter.Germ.shiftEquiv R` if and only if $g$ is eventually constant (`g.IsConstant`). -/
theorem shiftEquiv_eq_self_iff_isConstant {g : Filter.Germ (Filter.atTop : Filter ℕ) R} :
    shiftEquiv R g = g ↔ g.IsConstant := by
  induction g using inductionOn with | h f =>
  rw [shiftEquiv_coe, coe_eq]
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    refine ⟨f N, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk : f (N + k + 1) = f (N + k) := hN (N + k) (Nat.le_add_right N k)
      rw [← Nat.add_assoc]
      exact hk.trans (ih (Nat.le_add_right N k))
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
      (hN (n + 1) (Nat.le_succ_of_le hn)).trans (hN n hn).symm⟩

/-- A sequence tail germ $g \in \mathrm{Germ}(\mathrm{atTop}, R)$ is fixed by
`Filter.Germ.shiftEquiv R` if and only if it is the constant germ of some element $r \in R$. -/
theorem shiftEquiv_eq_self_iff_exists_const {g : Filter.Germ (Filter.atTop : Filter ℕ) R} :
    shiftEquiv R g = g ↔ ∃ r : R, (r : Filter.Germ Filter.atTop R) = g := by
  rw [shiftEquiv_eq_self_iff_isConstant]
  induction g using inductionOn with | h f =>
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, coe_eq.mpr hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, (coe_eq.mp hr).symm⟩⟩

end ShiftEquiv

end Filter.Germ

namespace Pi

section SeqShiftInversiveHull

variable (R : Type*) [CommRing R]

private lemma shiftEquiv_symm_iterate_coe (m : ℕ) (f : ℕ → R) :
    (((Filter.Germ.shiftEquiv R).symm)^[m]) (f : Filter.Germ Filter.atTop R) =
      (fun n ↦ if m ≤ n then f (n - m) else 0 : Filter.Germ Filter.atTop R) := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply, Filter.Germ.coe_eq]
    exact Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Filter.Germ.shiftEquiv_symm_coe, Filter.Germ.coe_eq]
    refine Filter.eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      have h1 : m ≤ k := Nat.le_of_succ_le_succ hn
      simp [h1, hn, Nat.succ_sub_succ_eq_sub]

/-- Canonical difference-ring isomorphism from the inversive hull
`(Pi.seqShiftEndo R).InversiveHull` of the unilateral sequence shift on $\mathbb{N} \to R$ onto the
ring of sequence tail germs `Filter.Germ Filter.atTop R`, induced via `RingHom.inversiveHullLift`
by the germ quotient map. -/
@[no_expose] noncomputable def seqShiftInversiveHullEquiv :
    (seqShiftEndo R).InversiveHull ≃+* Filter.Germ (Filter.atTop : Filter ℕ) R :=
  RingEquiv.ofBijective
    ((seqShiftEndo R).inversiveHullLift (Filter.Germ.shiftEquiv R)
      (Filter.Germ.coeRingHom Filter.atTop) (by ext f; rfl))
    ⟨fun x y hxy ↦ by
      rcases RingHom.InversiveHull.exists_rep x with ⟨a, m, rfl⟩
      rcases RingHom.InversiveHull.exists_rep y with ⟨b, n, rfl⟩
      rw [RingHom.inversiveHullLift_mk, RingHom.inversiveHullLift_mk] at hxy
      change (((Filter.Germ.shiftEquiv R).symm)^[m]) (a : Filter.Germ Filter.atTop R) =
        (((Filter.Germ.shiftEquiv R).symm)^[n]) (b : Filter.Germ Filter.atTop R) at hxy
      rw [shiftEquiv_symm_iterate_coe, shiftEquiv_symm_iterate_coe, Filter.Germ.coe_eq] at hxy
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hxy
      rw [RingHom.InversiveHull.mk_eq_mk_iff]
      refine ⟨N, ?_⟩
      ext i
      have hi : (if m ≤ m + n + N + i then a (m + n + N + i - m) else 0) =
          if n ≤ m + n + N + i then b (m + n + N + i - n) else 0 :=
        hN (m + n + N + i) (by omega)
      have hm : m ≤ m + n + N + i := by omega
      have hn : n ≤ m + n + N + i := by omega
      simp only [hm, hn, ↓reduceIte] at hi
      rw [seqShiftEndo_iterate_apply, seqShiftEndo_iterate_apply]
      have ea : m + n + N + i - m = i + (n + N) := by omega
      have eb : m + n + N + i - n = i + (m + N) := by omega
      rwa [ea, eb] at hi,
    fun g ↦ by
      induction g using Filter.Germ.inductionOn with | h f =>
      exact ⟨(seqShiftEndo R).toInversiveHull f,
        (seqShiftEndo R).inversiveHullLift_toInversiveHull _ _ _ f⟩⟩

/-- Underlying `RingHom` of `Pi.seqShiftInversiveHullEquiv` in terms of
`RingHom.inversiveHullLift`. -/
theorem seqShiftInversiveHullEquiv_toRingHom :
    (seqShiftInversiveHullEquiv R :
      (seqShiftEndo R).InversiveHull →+* Filter.Germ (Filter.atTop : Filter ℕ) R) =
      (seqShiftEndo R).inversiveHullLift (Filter.Germ.shiftEquiv R)
        (Filter.Germ.coeRingHom Filter.atTop) (by ext f; rfl) := by
  rfl

@[simp, grind =]
theorem seqShiftInversiveHullEquiv_mk (f : ℕ → R) (m : ℕ) :
    seqShiftInversiveHullEquiv R (RingHom.InversiveHull.mk (seqShiftEndo R) f m) =
      (((Filter.Germ.shiftEquiv R).symm)^[m]) (f : Filter.Germ Filter.atTop R) := by
  rfl

/-- `Pi.seqShiftInversiveHullEquiv R` sends the image of a sequence $f : \mathbb{N} \to R$ in the
inversive hull to its tail germ `(f : Filter.Germ Filter.atTop R)`. -/
@[simp]
theorem seqShiftInversiveHullEquiv_toInversiveHull (f : ℕ → R) :
    seqShiftInversiveHullEquiv R ((seqShiftEndo R).toInversiveHull f) =
      (f : Filter.Germ Filter.atTop R) := by
  rfl

@[simp]
theorem seqShiftInversiveHullEquiv_symm_coe (f : ℕ → R) :
    (seqShiftInversiveHullEquiv R).symm (f : Filter.Germ Filter.atTop R) =
      (seqShiftEndo R).toInversiveHull f :=
  (seqShiftInversiveHullEquiv R).symm_apply_eq.mpr
    (seqShiftInversiveHullEquiv_toInversiveHull R f).symm

/-- `Pi.seqShiftInversiveHullEquiv R` intertwines the canonical inversive-hull automorphism
`(Pi.seqShiftEndo R).inversiveHullAut` with `Filter.Germ.shiftEquiv R`. -/
@[simp]
theorem seqShiftInversiveHullEquiv_inversiveHullAut (x : (seqShiftEndo R).InversiveHull) :
    seqShiftInversiveHullEquiv R ((seqShiftEndo R).inversiveHullAut x) =
      Filter.Germ.shiftEquiv R (seqShiftInversiveHullEquiv R x) := by
  have hcomp := (seqShiftEndo R).inversiveHullLift_comp_inversiveHullAut
    (Filter.Germ.shiftEquiv R) (Filter.Germ.coeRingHom Filter.atTop) (by ext f; rfl)
  rw [← seqShiftInversiveHullEquiv_toRingHom R] at hcomp
  exact RingHom.congr_fun hcomp x

@[simp]
theorem seqShiftInversiveHullEquiv_symm_shiftEquiv
    (g : Filter.Germ (Filter.atTop : Filter ℕ) R) :
    (seqShiftInversiveHullEquiv R).symm (Filter.Germ.shiftEquiv R g) =
      (seqShiftEndo R).inversiveHullAut ((seqShiftInversiveHullEquiv R).symm g) := by
  apply (seqShiftInversiveHullEquiv R).injective
  rw [RingEquiv.apply_symm_apply, seqShiftInversiveHullEquiv_inversiveHullAut,
    RingEquiv.apply_symm_apply]

end SeqShiftInversiveHull

end Pi

/-! ### Concrete non-vacuity and separation witnesses on integer sequences -/

namespace Pi

section SeparationWitnesses

/-- The unit impulse sequence $\delta_{n, 0}$ in $\mathbb{N} \to \mathbb{Z}$, equal to $1$ at
$n = 0$ and $0$ for all $n \ge 1$. -/
def intImpulseSeq : ℕ → ℤ :=
  fun n ↦ if n = 0 then 1 else 0

/-- Function-level unfolding of `Pi.intImpulseSeq`. -/
theorem intImpulseSeq_def : intImpulseSeq = fun n : ℕ ↦ if n = 0 then (1 : ℤ) else 0 := rfl

@[simp, grind =]
theorem intImpulseSeq_apply (n : ℕ) : intImpulseSeq n = if n = 0 then 1 else 0 := rfl

/-- The unit impulse sequence `Pi.intImpulseSeq` is nonzero in $\mathbb{N} \to \mathbb{Z}$. -/
theorem intImpulseSeq_ne_zero : intImpulseSeq ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The unit impulse sequence `Pi.intImpulseSeq` lies in the kernel of `Pi.seqShiftEndo ℤ`. -/
theorem intImpulseSeq_mem_ker_seqShiftEndo :
    intImpulseSeq ∈ RingHom.ker (seqShiftEndo ℤ) := by
  rw [RingHom.mem_ker]
  ext n
  simp

/-- Because `Pi.intImpulseSeq` vanishes for all $n \ge 1$, its tail germ in
`Filter.Germ Filter.atTop ℤ` (and hence in `(Pi.seqShiftEndo ℤ).InversiveHull`) is zero. -/
theorem coe_intImpulseSeq_germ_eq_zero :
    (intImpulseSeq : Filter.Germ (Filter.atTop : Filter ℕ) ℤ) = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega⟩

/-- The canonical sequence `Nat.cast : ℕ → ℤ` defines a tail germ in
`Filter.Germ Filter.atTop ℤ` that is not fixed by `Filter.Germ.shiftEquiv ℤ`. -/
theorem shiftEquiv_natCast_germ_ne_self :
    Filter.Germ.shiftEquiv ℤ ((Nat.cast : ℕ → ℤ) : Filter.Germ Filter.atTop ℤ) ≠
      ((Nat.cast : ℕ → ℤ) : Filter.Germ Filter.atTop ℤ) := by
  intro h
  rw [Filter.Germ.shiftEquiv_coe, Filter.Germ.coe_eq] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have hNN : ((N + 1 : ℕ) : ℤ) = (N : ℤ) := hN N le_rfl
  push_cast at hNN
  omega

end SeparationWitnesses

end Pi
