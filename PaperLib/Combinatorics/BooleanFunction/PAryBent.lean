module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# $p$-ary Bent Functions and Kumar–Scholtz–Welch (KSW) Dual Characterization

This module develops the foundational theory of $p$-ary bent functions over odd primes $p$ on
finite-dimensional $\mathbb{F}_p$-vector spaces $(V, B)$ equipped with a bilinear form:

1. **Primitive $p$-th roots of unity and quadratic Gauss sum bridge**:
   `BooleanFunction.pRootOfUnity` ($\zeta_p = \exp(2\pi i / p)$),
   `BooleanFunction.pRootOfUnityZMod`, additive character arithmetic, character orthogonality
   (`BooleanFunction.sum_pRootOfUnityZMod`), and the quadratic Gauss sum evaluation
   `BooleanFunction.sum_legendreSym_mul_pRootOfUnityZMod`.
2. **Walsh transform, Parseval identity, and Walsh inversion on $(V, B)$**:
   `BooleanFunction.paryWalshTransform`, dot-product specialization
   `BooleanFunction.paryWalshTransform_dotProductBilin`, bilinear character orthogonality
   (`BooleanFunction.sum_pRootOfUnityZMod_bilin`), Parseval's identity
   (`BooleanFunction.sum_normSq_paryWalshTransform`), and the inverse Walsh transform
   (`BooleanFunction.sum_pRootOfUnityZMod_mul_paryWalshTransform`).
3. **Bent functions and Kumar–Scholtz–Welch (KSW) dual characterization**:
   `BooleanFunction.IsPAryBent`, `BooleanFunction.kswBaseFactor`, the KSW cyclotomic
   characterization `BooleanFunction.exists_ksw_dual_and_sign` and uniqueness
   `BooleanFunction.ksw_rep_unique` proved in Lean with standard axioms via `CyclotomicField p ℚ`,
   canonical dual `BooleanFunction.paryBentDual` ($f^*$), sign `BooleanFunction.paryBentSign`,
   sign-level sets `BooleanFunction.paryBentPosSet` ($B_+(f)$) and
   `BooleanFunction.paryBentNegSet` ($B_-(f)$), and regularity/type predicates
   `BooleanFunction.IsPAryDualBent`, `BooleanFunction.IsWeaklyRegularBent`,
   `BooleanFunction.IsNonWeaklyRegularBent`, `BooleanFunction.IsBentTypePlus`, and
   `BooleanFunction.IsBentTypeMinus`.

## Main declarations

- `BooleanFunction.pRootOfUnity`, `BooleanFunction.pRootOfUnityZMod`,
  `BooleanFunction.sum_pRootOfUnityZMod`, `BooleanFunction.sum_legendreSym_mul_pRootOfUnityZMod`:
  primitive $p$-th roots of unity and quadratic Gauss sums.
- `BooleanFunction.paryWalshTransform`, `BooleanFunction.paryWalshTransform_dotProductBilin`,
  `BooleanFunction.sum_pRootOfUnityZMod_bilin`, `BooleanFunction.sum_normSq_paryWalshTransform`,
  `BooleanFunction.sum_pRootOfUnityZMod_mul_paryWalshTransform`: Walsh transform, orthogonality,
  Parseval, and inversion on $(V, B)$.
- `BooleanFunction.IsPAryBent`, `BooleanFunction.kswBaseFactor`,
  `BooleanFunction.exists_ksw_dual_and_sign`, `BooleanFunction.ksw_rep_unique`,
  `BooleanFunction.paryBentDual`, `BooleanFunction.paryBentSign`,
  `BooleanFunction.paryBentPosSet`, `BooleanFunction.paryBentNegSet`,
  `BooleanFunction.IsPAryDualBent`, `BooleanFunction.IsWeaklyRegularBent`,
  `BooleanFunction.IsNonWeaklyRegularBent`, `BooleanFunction.IsBentTypePlus`,
  `BooleanFunction.IsBentTypeMinus`: $p$-ary bent functions, KSW representation, and dual/sign
  classification.

## References

* Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*,
  arXiv:2201.07113 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open Finset

/-! ### Primitive $p$-th Roots of Unity and Quadratic Gauss Sum Bridge -/

section PRootOfUnity

/-- Canonical primitive $p$-th root of unity $\zeta_p := \exp(2\pi i / p) \in \mathbb{C}$. -/
noncomputable def pRootOfUnity (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

/-- Definitional unfolding of `BooleanFunction.pRootOfUnity`. -/
lemma pRootOfUnity_def (p : ℕ) :
    pRootOfUnity p = Complex.exp (2 * Real.pi * Complex.I / p) :=
  rfl

/-- Raising `BooleanFunction.pRootOfUnity p` to the $p$-th power yields $1$ whenever $p \ne 0$. -/
lemma pRootOfUnity_pow (p : ℕ) (hp : p ≠ 0) :
    pRootOfUnity p ^ p = 1 := by
  rw [pRootOfUnity_def, ← Complex.exp_natCast_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [hmul, Complex.exp_two_pi_mul_I]

/-- For $p \ne 0$, `BooleanFunction.pRootOfUnity p` is a primitive $p$-th root of unity in
$\mathbb{C}$. -/
lemma isPrimitiveRoot_pRootOfUnity (p : ℕ) (hp : p ≠ 0) :
    IsPrimitiveRoot (pRootOfUnity p) p :=
  Complex.isPrimitiveRoot_exp p hp

/-- `BooleanFunction.pRootOfUnity p` has unit norm in $\mathbb{C}$. -/
lemma norm_pRootOfUnity (p : ℕ) : ‖pRootOfUnity p‖ = 1 := by
  rw [pRootOfUnity_def]
  have harg : 2 * Real.pi * Complex.I / p = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- `BooleanFunction.pRootOfUnity p` is nonzero in $\mathbb{C}$. -/
lemma pRootOfUnity_ne_zero (p : ℕ) : pRootOfUnity p ≠ 0 :=
  Complex.exp_ne_zero _

/-- Complex conjugation inverts `BooleanFunction.pRootOfUnity p`. -/
lemma star_pRootOfUnity (p : ℕ) : star (pRootOfUnity p) = (pRootOfUnity p)⁻¹ := by
  rw [pRootOfUnity_def, ← starRingEnd_apply, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofNat]
  ring

/-- Additive character evaluation $\zeta_p^a := (\mathrm{pRootOfUnity}\ p)^{a.\mathrm{val}}$ for
$a \in \mathrm{ZMod}\ p$. -/
noncomputable def pRootOfUnityZMod (p : ℕ) (a : ZMod p) : ℂ :=
  pRootOfUnity p ^ a.val

/-- Definitional unfolding of `BooleanFunction.pRootOfUnityZMod`. -/
lemma pRootOfUnityZMod_def (p : ℕ) (a : ZMod p) :
    pRootOfUnityZMod p a = pRootOfUnity p ^ a.val :=
  rfl

/-- For nonzero modulus $p$, `BooleanFunction.pRootOfUnityZMod p` agrees with `ZMod.stdAddChar`. -/
lemma pRootOfUnityZMod_eq_stdAddChar (p : ℕ) [NeZero p] (a : ZMod p) :
    pRootOfUnityZMod p a = ZMod.stdAddChar a := by
  have ha : a = ((a.val : ℤ) : ZMod p) := by simp
  conv_rhs => rw [ha, ZMod.stdAddChar_coe]
  rw [pRootOfUnityZMod_def, pRootOfUnity_def, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Evaluating `BooleanFunction.pRootOfUnityZMod` at $0$ gives $1$. -/
@[simp]
lemma pRootOfUnityZMod_zero (p : ℕ) : pRootOfUnityZMod p 0 = 1 := by
  simp [pRootOfUnityZMod_def]

/-- `BooleanFunction.pRootOfUnityZMod` maps addition in $\mathrm{ZMod}\ p$ to multiplication in
$\mathbb{C}$. -/
@[simp]
lemma pRootOfUnityZMod_add (p : ℕ) (a b : ZMod p) :
    pRootOfUnityZMod p (a + b) = pRootOfUnityZMod p a * pRootOfUnityZMod p b := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [pRootOfUnityZMod_def, pRootOfUnity_def]
  · have hne : NeZero p := ⟨hp⟩
    simp only [pRootOfUnityZMod_eq_stdAddChar, AddChar.map_add_eq_mul]

/-- `BooleanFunction.pRootOfUnityZMod` maps negation in $\mathrm{ZMod}\ p$ to inversion in
$\mathbb{C}$. -/
@[simp]
lemma pRootOfUnityZMod_neg (p : ℕ) (a : ZMod p) :
    pRootOfUnityZMod p (-a) = (pRootOfUnityZMod p a)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [pRootOfUnityZMod_def, pRootOfUnity_def]
  · have hne : NeZero p := ⟨hp⟩
    simp only [pRootOfUnityZMod_eq_stdAddChar, AddChar.map_neg_eq_inv]

/-- `BooleanFunction.pRootOfUnityZMod` on a difference $a - b$. -/
lemma pRootOfUnityZMod_sub (p : ℕ) (a b : ZMod p) :
    pRootOfUnityZMod p (a - b) = pRootOfUnityZMod p a * (pRootOfUnityZMod p b)⁻¹ := by
  rw [sub_eq_add_neg, pRootOfUnityZMod_add, pRootOfUnityZMod_neg]

/-- Complex conjugation inverts `BooleanFunction.pRootOfUnityZMod p a`. -/
@[simp]
lemma star_pRootOfUnityZMod (p : ℕ) (a : ZMod p) :
    star (pRootOfUnityZMod p a) = (pRootOfUnityZMod p a)⁻¹ := by
  rw [pRootOfUnityZMod_def, star_pow, star_pRootOfUnity, inv_pow]

/-- Complex conjugation negates the argument of `BooleanFunction.pRootOfUnityZMod`. -/
lemma star_pRootOfUnityZMod_eq_neg (p : ℕ) (a : ZMod p) :
    star (pRootOfUnityZMod p a) = pRootOfUnityZMod p (-a) := by
  rw [star_pRootOfUnityZMod, pRootOfUnityZMod_neg]

/-- Every value of `BooleanFunction.pRootOfUnityZMod` has unit norm in $\mathbb{C}$. -/
@[simp]
lemma norm_pRootOfUnityZMod (p : ℕ) (a : ZMod p) : ‖pRootOfUnityZMod p a‖ = 1 := by
  rw [pRootOfUnityZMod_def, norm_pow, norm_pRootOfUnity, one_pow]

/-- Every value of `BooleanFunction.pRootOfUnityZMod` is nonzero in $\mathbb{C}$. -/
@[simp]
lemma pRootOfUnityZMod_ne_zero (p : ℕ) (a : ZMod p) : pRootOfUnityZMod p a ≠ 0 := by
  rw [pRootOfUnityZMod_def]
  exact pow_ne_zero _ (pRootOfUnity_ne_zero p)

/-- Raising `BooleanFunction.pRootOfUnityZMod p a` to the $p$-th power yields $1$ for $p \ne 0$. -/
lemma pRootOfUnityZMod_pow_card (p : ℕ) (hp : p ≠ 0) (a : ZMod p) :
    pRootOfUnityZMod p a ^ p = 1 := by
  rw [pRootOfUnityZMod_def, ← pow_mul, mul_comm, pow_mul, pRootOfUnity_pow p hp, one_pow]

/-- `BooleanFunction.pRootOfUnityZMod` is injective for nonzero $p$. -/
lemma injective_pRootOfUnityZMod (p : ℕ) [NeZero p] :
    Function.Injective (pRootOfUnityZMod p) := by
  intro a b h
  simp only [pRootOfUnityZMod_eq_stdAddChar] at h
  exact ZMod.injective_stdAddChar h

/-- Character orthogonality on $\mathrm{ZMod}\ p$: $\sum_{a : \mathrm{ZMod}\ p} \zeta_p^a = 0$ for
$1 < p$. -/
@[simp]
lemma sum_pRootOfUnityZMod (p : ℕ) [NeZero p] (hp : 1 < p) :
    ∑ a : ZMod p, pRootOfUnityZMod p a = 0 := by
  simp_rw [pRootOfUnityZMod_eq_stdAddChar]
  have hp1 : Fact (1 < p) := ⟨hp⟩
  simpa using AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)

/-- **Quadratic Gauss sum evaluation**: for an odd prime $p$,
$\sum_{a : \mathrm{ZMod}\ p} \left(\frac{a}{p}\right) \zeta_p^a$ equals $\sqrt{p}$ when
$p \equiv 1 \pmod 4$ and $i\sqrt{p}$ when $p \equiv 3 \pmod 4$. -/
theorem sum_legendreSym_mul_pRootOfUnityZMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ a : ZMod p, (legendreSym p a.val : ℂ) * pRootOfUnityZMod p a =
      if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by simp
  have hsum := ZMod.sum_legendreSym_mul_stdAddChar_prime_eq hp2 h1
  simp only [Int.cast_one, one_mul, legendreSym.at_one] at hsum
  have hbridge :
      (∑ a : ZMod p, (legendreSym p a.val : ℂ) * pRootOfUnityZMod p a) =
        ∑ a : ZMod p, (legendreSym p a.val : ℂ) * ZMod.stdAddChar a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pRootOfUnityZMod_eq_stdAddChar]
  rw [hbridge, hsum]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  by_cases hmod4 : p % 4 = 1
  · have heven : (p - 1) / 2 % 2 = 0 := by omega
    simp [hmod4, heven]
  · have hodd2 : (p - 1) / 2 % 2 = 1 := by omega
    simp [hmod4, hodd2]

/-- Quadratic exponential sum over $\mathrm{ZMod}\ p$ with nonzero coefficient $c$:
$\sum_{x : \mathrm{ZMod}\ p} \zeta_p^{c x^2} = \left(\frac{c}{p}\right) \sum_{x} \zeta_p^{x^2}$. -/
lemma sum_pRootOfUnityZMod_mul_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) :
    ∑ x : ZMod p, pRootOfUnityZMod p (c * x ^ 2) =
      (legendreSym p c.val : ℂ) *
        (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p) := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hc_int : ((c.val : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hc
  have hq := ZMod.quadGaussSum_prime hp2 hc_int
  have hq_eq :
      ZMod.quadGaussSum (c.val : ℤ) p = ∑ x : ZMod p, pRootOfUnityZMod p (c * x ^ 2) := by
    rw [ZMod.quadGaussSum_eq_sum_stdAddChar]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, pRootOfUnityZMod_eq_stdAddChar]
  rw [← hq_eq, hq, mul_assoc]
  congr 1
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  by_cases hmod4 : p % 4 = 1
  · have heven : (p - 1) / 2 % 2 = 0 := by omega
    simp [hmod4, heven]
  · have hodd2 : (p - 1) / 2 % 2 = 1 := by omega
    simp [hmod4, hodd2]

end PRootOfUnity

/-! ### Walsh Transform, Character Orthogonality, Parseval, and Inversion -/

section WalshTransform

/-- The unnormalized $p$-ary Walsh transform of $f : V \to \mathrm{ZMod}\ p$ with respect to a
bilinear form $B : \mathrm{BilinForm}\ (\mathrm{ZMod}\ p)\ V$ at $\alpha \in V$:
$W_f(\alpha) := \sum_{x \in V} \zeta_p^{f(x) - B(\alpha, x)}$. -/
noncomputable def paryWalshTransform {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (α : V) : ℂ :=
  ∑ x : V, pRootOfUnityZMod p (f x - B α x)

/-- Definitional unfolding of `BooleanFunction.paryWalshTransform`. -/
lemma paryWalshTransform_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (α : V) :
    paryWalshTransform B f α = ∑ x : V, pRootOfUnityZMod p (f x - B α x) :=
  rfl

/-- Specialization of `BooleanFunction.paryWalshTransform` to the standard dot-product bilinear
form `dotProductBilin (ZMod p) (ZMod p)` on `ι → ZMod p`. -/
lemma paryWalshTransform_dotProductBilin {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → ZMod p) → ZMod p) (α : ι → ZMod p) :
    paryWalshTransform (dotProductBilin (ZMod p) (ZMod p)) f α =
      ∑ x : ι → ZMod p, pRootOfUnityZMod p (f x - dotProduct α x) :=
  rfl

/-- Symmetry of the dot-product bilinear form on `ι → ZMod p`. -/
lemma isSymm_dotProductBilin (p : ℕ) (ι : Type*) [Fintype ι] :
    (dotProductBilin (ZMod p) (ZMod p) : LinearMap.BilinForm (ZMod p) (ι → ZMod p)).IsSymm where
  eq x y := dotProduct_comm x y

/-- Nondegeneracy of the dot-product bilinear form on `ι → ZMod p` for prime $p$. -/
lemma nondegenerate_dotProductBilin (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    (dotProductBilin (ZMod p) (ZMod p) :
      LinearMap.BilinForm (ZMod p) (ι → ZMod p)).Nondegenerate := by
  classical
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext i
    simpa [dotProductBilin_apply_apply] using hx (Pi.single i 1)
  · ext i
    simpa [dotProductBilin_apply_apply] using hy (Pi.single i 1)

/-- Cardinality of a finite-dimensional $\mathrm{ZMod}\ p$-vector space equals $p^{\dim V}$. -/
lemma card_eq_pow_finrank {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Fintype V] :
    Fintype.card V = p ^ Module.finrank (ZMod p) V := by
  have hne : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simpa [ZMod.card] using Module.card_fintype (Module.finBasis (ZMod p) V)

/-- Vanishing of the character sum of a nonzero $\mathrm{ZMod}\ p$-linear form
$\ell : V \to_{\mathrm{ZMod}\ p} \mathrm{ZMod}\ p$. -/
lemma sum_pRootOfUnityZMod_linearMap_of_ne_zero {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] {ℓ : V →ₗ[ZMod p] ZMod p} (hℓ : ℓ ≠ 0) :
    (∑ x : V, pRootOfUnityZMod p (ℓ x)) = 0 := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨v, hv⟩ : ∃ v : V, ℓ v ≠ 0 := by
    by_contra! hall
    exact hℓ (LinearMap.ext hall)
  have hshift (c : ZMod p) :
      (∑ x : V, pRootOfUnityZMod p (ℓ x)) =
        ∑ x : V, pRootOfUnityZMod p (ℓ x + c * ℓ v) := by
    rw [← Equiv.sum_comp (Equiv.addRight (c • v))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [map_add, map_smul, smul_eq_mul]
  have hsum_c : (p : ℂ) * (∑ x : V, pRootOfUnityZMod p (ℓ x)) = 0 := by
    calc (p : ℂ) * (∑ x : V, pRootOfUnityZMod p (ℓ x))
      _ = ∑ _c : ZMod p, ∑ x : V, pRootOfUnityZMod p (ℓ x) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ c : ZMod p, ∑ x : V, pRootOfUnityZMod p (ℓ x + c * ℓ v) :=
        Finset.sum_congr rfl fun c _ ↦ hshift c
      _ = ∑ x : V, pRootOfUnityZMod p (ℓ x) * ∑ c : ZMod p, pRootOfUnityZMod p (c * ℓ v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [pRootOfUnityZMod_add]
      _ = 0 := by
        have hbij :
            (∑ c : ZMod p, pRootOfUnityZMod p (c * ℓ v)) =
              ∑ a : ZMod p, pRootOfUnityZMod p a :=
          Equiv.sum_comp (Equiv.mulRight₀ (ℓ v) hv) (pRootOfUnityZMod p)
        simp_rw [hbij, sum_pRootOfUnityZMod p hp.one_lt, mul_zero, Finset.sum_const_zero]
  exact (mul_eq_zero.mp hsum_c).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- Bilinear character orthogonality on $(V, B)$ when $B$ is nondegenerate:
$\sum_{x \in V} \zeta_p^{B(\alpha, x) - B(\beta, x)} = |V| \cdot \mathbf{1}_{\alpha = \beta}$. -/
theorem sum_pRootOfUnityZMod_bilin {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB : B.Nondegenerate) (α β : V) :
    (∑ x : V, pRootOfUnityZMod p (B α x - B β x)) =
      if α = β then (Fintype.card V : ℂ) else 0 := by
  by_cases hαβ : α = β
  · subst hαβ
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ]
    have heq : (∑ x : V, pRootOfUnityZMod p (B α x - B β x)) =
        ∑ x : V, pRootOfUnityZMod p ((B (α - β)) x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_sub, LinearMap.sub_apply]
    rw [heq]
    refine sum_pRootOfUnityZMod_linearMap_of_ne_zero
      fun h0 ↦ hαβ (sub_eq_zero.mp (hB.1 _ fun y ↦ ?_))
    rw [h0, LinearMap.zero_apply]

/-- Right-argument bilinear character orthogonality on $(V, B)$ when $B$ is nondegenerate:
$\sum_{\alpha \in V} \zeta_p^{B(\alpha, x) - B(\alpha, y)} = |V| \cdot \mathbf{1}_{x = y}$. -/
theorem sum_pRootOfUnityZMod_bilin_right {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB : B.Nondegenerate) (x y : V) :
    (∑ α : V, pRootOfUnityZMod p (B α x - B α y)) =
      if x = y then (Fintype.card V : ℂ) else 0 := by
  simpa using sum_pRootOfUnityZMod_bilin hB.flip x y

/-- **Parseval's identity** for the $p$-ary Walsh transform on $(V, B)$:
$\sum_{\alpha \in V} \|W_f(\alpha)\|^2 = |V|^2$. -/
theorem sum_normSq_paryWalshTransform {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB : B.Nondegenerate) (f : V → ZMod p) :
    (∑ α : V, ‖paryWalshTransform B f α‖ ^ 2) = (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hne : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  suffices hC :
      ((∑ α : V, ‖paryWalshTransform B f α‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card V : ℝ) ^ 2 : ℂ) by
    exact_mod_cast hC
  push_cast
  have hterm (α : V) :
      (‖paryWalshTransform B f α‖ : ℂ) ^ 2 =
        paryWalshTransform B f α * star (paryWalshTransform B f α) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      starRingEnd_apply, mul_comm]
  simp_rw [hterm, paryWalshTransform_def, star_sum, star_pRootOfUnityZMod_eq_neg,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x : V, ∑ α : V, ∑ y : V,
          pRootOfUnityZMod p (f x - B α x) * pRootOfUnityZMod p (-(f y - B α y))) =
        ∑ x : V, ∑ y : V,
          pRootOfUnityZMod p (f x - f y) *
            ∑ α : V, pRootOfUnityZMod p (B α y - B α x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← pRootOfUnityZMod_add, ← pRootOfUnityZMod_add]
    congr 1
    ring
  rw [hswap]
  simp_rw [sum_pRootOfUnityZMod_bilin_right hB, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, pRootOfUnityZMod_zero,
    one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]

/-- **Inverse $p$-ary Walsh transform** on $(V, B)$ when $B$ is symmetric and nondegenerate:
$\sum_{\alpha \in V} \zeta_p^{B(\alpha, y)} W_f(\alpha) = |V| \cdot \zeta_p^{f(y)}$. -/
theorem sum_pRootOfUnityZMod_mul_paryWalshTransform {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    (f : V → ZMod p) (y : V) :
    (∑ α : V, pRootOfUnityZMod p (B α y) * paryWalshTransform B f α) =
      (Fintype.card V : ℂ) * pRootOfUnityZMod p (f y) := by
  classical
  simp_rw [paryWalshTransform_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (x : V) :
      (∑ α : V, pRootOfUnityZMod p (B α y) * pRootOfUnityZMod p (f x - B α x)) =
        pRootOfUnityZMod p (f x) * ∑ α : V, pRootOfUnityZMod p (B y α - B x α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← pRootOfUnityZMod_add, ← pRootOfUnityZMod_add, hB_symm.eq α y, hB_symm.eq α x]
    congr 1
    ring
  simp_rw [hinner, sum_pRootOfUnityZMod_bilin hB_nd]
  simp [mul_comm]

end WalshTransform

/-! ### Bent Functions and Kumar–Scholtz–Welch (KSW) Dual Characterization -/

section KSW

/-- A function $f : V \to \mathrm{ZMod}\ p$ on an $n$-dimensional $\mathrm{ZMod}\ p$-vector space
$(V, B)$ is **$p$-ary bent** if $\|W_f(\alpha)\| = p^{n/2}$ for every $\alpha \in V$. -/
def IsPAryBent {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Prop :=
  ∀ α : V, ‖paryWalshTransform B f α‖ = (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)

/-- Definitional unfolding of `BooleanFunction.IsPAryBent`. -/
lemma isPAryBent_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    IsPAryBent B f =
      ∀ α : V, ‖paryWalshTransform B f α‖ = (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsPAryBent`. -/
@[simp, grind =]
lemma isPAryBent_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsPAryBent B f ↔
      ∀ α : V, ‖paryWalshTransform B f α‖ = (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2) :=
  Iff.rfl

/-- Base unimodular factor $\epsilon_{p, n} \in \{1, i\}$ in the Kumar–Scholtz–Welch theorem:
$1$ if $p^n \equiv 1 \pmod 4$ and $i$ otherwise (i.e. $p^n \equiv 3 \pmod 4$ for odd $p$). -/
noncomputable def kswBaseFactor (p n : ℕ) : ℂ :=
  if p ^ n % 4 = 1 then 1 else Complex.I

/-- Definitional unfolding of `BooleanFunction.kswBaseFactor`. -/
lemma kswBaseFactor_def (p n : ℕ) :
    kswBaseFactor p n = if p ^ n % 4 = 1 then 1 else Complex.I :=
  rfl

/-- `BooleanFunction.kswBaseFactor p n` is nonzero for all $p, n$. -/
@[simp]
lemma kswBaseFactor_ne_zero (p n : ℕ) : kswBaseFactor p n ≠ 0 := by
  rw [kswBaseFactor_def]
  split_ifs
  · exact one_ne_zero
  · exact Complex.I_ne_zero

/-- `BooleanFunction.kswBaseFactor p n` has unit norm for all $p, n$. -/
@[simp]
lemma norm_kswBaseFactor (p n : ℕ) : ‖kswBaseFactor p n‖ = 1 := by
  rw [kswBaseFactor_def]
  split_ifs
  · exact norm_one
  · exact Complex.norm_I

/-- Complex conjugation inverts `BooleanFunction.kswBaseFactor p n`. -/
@[simp]
lemma star_kswBaseFactor (p n : ℕ) : star (kswBaseFactor p n) = (kswBaseFactor p n)⁻¹ := by
  rw [kswBaseFactor_def]
  split_ifs
  · simp
  · simp [← starRingEnd_apply]

/-- For odd $p$, `(kswBaseFactor p n) ^ 2` equals `1` if `p ^ n % 4 = 1` and `-1` otherwise. -/
lemma kswBaseFactor_sq (p n : ℕ) :
    kswBaseFactor p n ^ 2 = if p ^ n % 4 = 1 then 1 else -1 := by
  rw [kswBaseFactor_def]
  split_ifs <;> simp

/-- For odd $p$ and any $n, m$, `kswBaseFactor p (n + 2 * m) = kswBaseFactor p n`. -/
lemma kswBaseFactor_add_two_mul {p : ℕ} (hp2 : p % 2 = 1) (n m : ℕ) :
    kswBaseFactor p (n + 2 * m) = kswBaseFactor p n := by
  rw [kswBaseFactor_def, kswBaseFactor_def]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases hp4 with h | h <;> rw [h]
  have hmod : p ^ (n + 2 * m) % 4 = p ^ n % 4 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2) m 4, hsq, one_pow, Nat.one_mod,
      mul_one, Nat.mod_mod]
  rw [hmod]

/-- Power of `I ^ ((p - 1) / 2 % 2)` raised to $n$ expressed via `kswBaseFactor p n`. -/
lemma I_pow_pred_div_two_mod_two_pow {p : ℕ} (hp2 : p % 2 = 1) (n : ℕ) :
    (Complex.I ^ ((p - 1) / 2 % 2)) ^ n =
      (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n := by
  rw [kswBaseFactor_def]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h1 | h3
  · have hev : (p - 1) / 2 % 2 = 0 := by omega
    have hev2 : Even ((p - 1) / 2) := Nat.even_iff.mpr (by omega)
    have hpow1 : p ^ n % 4 = 1 := by
      rw [Nat.pow_mod, h1, one_pow, Nat.one_mod]
    rw [hev, pow_zero, one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd hpow1 h),
      (hev2.mul_right (n / 2)).neg_one_pow, one_mul]
  · have hodd : (p - 1) / 2 % 2 = 1 := by omega
    obtain ⟨m, hm⟩ := Nat.odd_iff.mpr hodd
    rw [hodd, pow_one]
    have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hpow : p ^ n % 4 = 3 ^ (n % 4) % 4 := by
      rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 4) (n / 4) 4,
        Nat.pow_mod p 4 4, h3, Nat.pow_mod p (n % 4) 4, h3]
      norm_num
    have hIpow : Complex.I ^ n = Complex.I ^ (n % 4) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, show Complex.I ^ 4 = 1 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num, one_pow, one_mul]
    rw [hpow, hIpow]
    have hmod4 : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hdiv2 : n / 2 = 2 * (n / 4) + (n % 4) / 2 := by omega
    rw [hdiv2, mul_add, pow_add,
      show (-1 : ℂ) ^ ((p - 1) / 2 * (2 * (n / 4))) = 1 by
        rw [show (p - 1) / 2 * (2 * (n / 4)) = 2 * ((p - 1) / 2 * (n / 4)) by ring, pow_mul]
        norm_num,
      one_mul]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have hodd_half : Odd ((p - 1) / 2) := ⟨m, by omega⟩
    rcases hr with hr | hr | hr | hr <;> rw [hr]
    · simp
    · simp
    · rw [show 2 / 2 = 1 from rfl, mul_one, hodd_half.neg_one_pow]
      norm_num
    · rw [show 3 / 2 = 1 from rfl, mul_one, hodd_half.neg_one_pow,
        show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]
      norm_num

/-- Uniqueness of the Kumar–Scholtz–Welch representation for an odd prime $p$. -/
theorem ksw_rep_unique {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ)
    {s₁ s₂ : Bool} {c₁ c₂ : ZMod p}
    (h : (if s₁ then (1 : ℂ) else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p c₁ =
        (if s₂ then (1 : ℂ) else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p c₂) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  have hp : p.Prime := Fact.out
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hbase : kswBaseFactor p n ≠ 0 := kswBaseFactor_ne_zero p n
  have hrpow : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
  let u₁ : ℂ := if s₁ then 1 else -1
  let u₂ : ℂ := if s₂ then 1 else -1
  let z₁ : ℂ := pRootOfUnityZMod p c₁
  let z₂ : ℂ := pRootOfUnityZMod p c₂
  have hcancel : u₁ * z₁ = u₂ * z₂ := by
    have h1 : (u₁ * z₁) * (kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) =
        (u₂ * z₂) * (kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) := by
      dsimp only [u₁, u₂, z₁, z₂]
      linear_combination h
    exact mul_right_cancel₀ (mul_ne_zero hbase hrpow) h1
  have hu₁_sq : u₁ * u₁ = 1 := by dsimp only [u₁]; cases s₁ <;> norm_num
  have hu₂_sq : u₂ * u₂ = 1 := by dsimp only [u₂]; cases s₂ <;> norm_num
  have hz₂_inv : z₂ * z₂⁻¹ = 1 := mul_inv_cancel₀ (pRootOfUnityZMod_ne_zero p c₂)
  have hprod_one : (u₁ * u₂) * (z₁ * z₂⁻¹) = 1 := by
    calc (u₁ * u₂) * (z₁ * z₂⁻¹)
      _ = u₂ * (u₁ * z₁) * z₂⁻¹ := by ring
      _ = u₂ * (u₂ * z₂) * z₂⁻¹ := by rw [hcancel]
      _ = (u₂ * u₂) * (z₂ * z₂⁻¹) := by ring
      _ = 1 := by rw [hu₂_sq, hz₂_inv, one_mul]
  have hratio : pRootOfUnityZMod p (c₁ - c₂) = u₁ * u₂ := by
    rw [pRootOfUnityZMod_sub]
    change z₁ * z₂⁻¹ = u₁ * u₂
    calc z₁ * z₂⁻¹
      _ = ((u₁ * u₁) * (u₂ * u₂)) * (z₁ * z₂⁻¹) := by rw [hu₁_sq, hu₂_sq, one_mul, one_mul]
      _ = (u₁ * u₂) * ((u₁ * u₂) * (z₁ * z₂⁻¹)) := by ring
      _ = u₁ * u₂ := by rw [hprod_one, mul_one]
  have hs_eq : s₁ = s₂ := by
    by_contra hne_s
    have hneg : u₁ * u₂ = -1 := by
      dsimp only [u₁, u₂]
      cases s₁ <;> cases s₂ <;> simp_all
    rw [hneg] at hratio
    have hpow := congrArg (· ^ p) hratio
    rw [pRootOfUnityZMod_pow_card p hp.ne_zero, (hp.odd_of_ne_two hp2).neg_one_pow] at hpow
    norm_num at hpow
  refine ⟨hs_eq, ?_⟩
  subst hs_eq
  rw [hu₁_sq] at hratio
  have h0 : pRootOfUnityZMod p (c₁ - c₂) = pRootOfUnityZMod p 0 := by
    rw [hratio, pRootOfUnityZMod_zero]
  exact sub_eq_zero.mp (injective_pRootOfUnityZMod p h0)

section CyclotomicKSW

open NumberField

private lemma ringHom_eq_of_map_zeta {p : ℕ} [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    {f g : CyclotomicField p ℚ →+* ℂ}
    (h : f (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
      g (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))) :
    ∀ x, f x = g x := by
  have hp : p.Prime := Fact.out
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  let f' : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
    { f with commutes' := fun q ↦ f.map_rat_algebraMap q }
  let g' : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
    { g with commutes' := fun q ↦ g.map_rat_algebraMap q }
  have heq :
      hζ.embeddingsEquivPrimitiveRoots ℂ hirr f' = hζ.embeddingsEquivPrimitiveRoots ℂ hirr g' := by
    ext
    exact h
  have hfg : f' = g' := (hζ.embeddingsEquivPrimitiveRoots ℂ hirr).injective heq
  intro x
  exact DFunLike.congr_fun hfg x

/-- Cyclotomic integer realization of the quadratic Gauss sum and KSW factorization inside
$\mathcal{O}(\mathrm{CyclotomicField}\ p\ \mathbb{Q})$. -/
private theorem exists_cyclotomic_ksw_and_parity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    ∃ (s : Bool) (c : ZMod p),
      paryWalshTransform B f α =
        (if s then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p c := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsCyclotomicExtension {p} ℚ K := this
  have hnf : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  let ζ : K := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  have hζ₀ : IsPrimitiveRoot ζ₀ p := hζ.toInteger_isPrimitiveRoot
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hprimC : IsPrimitiveRoot (pRootOfUnity p) p := isPrimitiveRoot_pRootOfUnity p hp.ne_zero
  let φ₀ : K →+* ℂ :=
    ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
      ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩).toRingHom
  have hφ₀_ζ : φ₀ ζ = pRootOfUnity p := by
    have h1 := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr
      ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
        ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  let evalC : 𝓞 K →+* ℂ := φ₀.comp (algebraMap (𝓞 K) K)
  have hevalC_inj : Function.Injective evalC :=
    φ₀.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hevalC_ζ₀ : evalC ζ₀ = pRootOfUnity p := hφ₀_ζ
  have hevalC_pow (a : ZMod p) : evalC (ζ₀ ^ a.val) = pRootOfUnityZMod p a := by
    rw [map_pow, hevalC_ζ₀, pRootOfUnityZMod_def]
  let τ_alg : K →ₐ[ℚ] K :=
    (hζ.embeddingsEquivPrimitiveRoots K hirr).symm
      ⟨ζ⁻¹, (mem_primitiveRoots hp.pos).mpr hζ.inv⟩
  have hτ_ζ : τ_alg ζ = ζ⁻¹ := by
    have h1 := hζ.embeddingsEquivPrimitiveRoots_apply_coe K hirr
      ((hζ.embeddingsEquivPrimitiveRoots K hirr).symm
        ⟨ζ⁻¹, (mem_primitiveRoots hp.pos).mpr hζ.inv⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  let τ₀ : 𝓞 K →+* 𝓞 K :=
    { toFun := fun x ↦ ⟨τ_alg (x : K), IsIntegral.map τ_alg x.property⟩
      map_one' := Subtype.ext (map_one τ_alg)
      map_mul' := fun x y ↦ Subtype.ext (map_mul τ_alg (x : K) (y : K))
      map_zero' := Subtype.ext (map_zero τ_alg)
      map_add' := fun x y ↦ Subtype.ext (map_add τ_alg (x : K) (y : K)) }
  have hτ₀_inv : ∀ x : 𝓞 K, τ₀ (τ₀ x) = x := by
    intro x
    apply hevalC_inj
    have hmap : ∀ y : 𝓞 K, evalC (τ₀ y) = star (evalC y) := by
      intro y
      have hring : ∀ z : K, φ₀ (τ_alg z) = star (φ₀ z) := by
        refine ringHom_eq_of_map_zeta (f := φ₀.comp τ_alg.toRingHom)
          (g := (starRingEnd ℂ).comp φ₀) ?_
        change φ₀ (τ_alg ζ) = star (φ₀ ζ)
        rw [hτ_ζ, map_inv₀, hφ₀_ζ, star_pRootOfUnity]
      exact hring (y : K)
    rw [hmap, hmap, star_star]
  have hφ_conj : ∀ (φ : K →+* ℂ) (x : 𝓞 K),
      φ (algebraMap (𝓞 K) K (τ₀ x)) = star (φ (algebraMap (𝓞 K) K x)) := by
    intro φ x
    have hring : ∀ z : K, φ (τ_alg z) = star (φ z) := by
      refine ringHom_eq_of_map_zeta (f := φ.comp τ_alg.toRingHom) (g := (starRingEnd ℂ).comp φ) ?_
      change φ (τ_alg ζ) = star (φ ζ)
      rw [hτ_ζ, map_inv₀]
      have hpow : (φ ζ) ^ p = 1 := by
        rw [← map_pow, hζ.pow_eq_one, map_one]
      have hnorm : ‖φ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hp.ne_zero
      have hφζ_ne : φ ζ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
      have hmul : star (φ ζ) * φ ζ = 1 := by
        rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
      exact (mul_eq_one_iff_eq_inv₀ hφζ_ne).mp hmul |>.symm
    exact hring (x : K)
  have hevalC_conj (x : 𝓞 K) : evalC (τ₀ x) = star (evalC x) := hφ_conj φ₀ x
  have hτ₀_ζ₀ : ζ₀ * τ₀ ζ₀ = 1 := by
    apply hevalC_inj
    rw [map_mul, map_one, hevalC_conj ζ₀, hevalC_ζ₀, star_pRootOfUnity,
      mul_inv_cancel₀ (pRootOfUnity_ne_zero p)]
  have hτ₀_pi : Associated (τ₀ (ζ₀ - 1)) (ζ₀ - 1) := by
    have hdvd1 : ζ₀ - 1 ∣ τ₀ (ζ₀ - 1) := by
      have heq : τ₀ ζ₀ = ζ₀ ^ (p - 1) := by
        have h1 : ζ₀ * ζ₀ ^ (p - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hp.pos, hζ₀.pow_eq_one]
        exact mul_left_cancel₀ (hζ₀.ne_zero hp.ne_zero) (hτ₀_ζ₀.trans h1.symm)
      rw [map_sub, map_one, heq]
      refine ⟨∑ i ∈ Finset.range (p - 1), ζ₀ ^ i, ?_⟩
      have hgeom := geom_sum_mul ζ₀ (p - 1)
      linear_combination -hgeom
    have hdvd2 : τ₀ (ζ₀ - 1) ∣ ζ₀ - 1 := by
      conv_rhs => rw [← hτ₀_inv (ζ₀ - 1)]
      exact map_dvd τ₀ hdvd1
    exact associated_of_dvd_dvd hdvd2 hdvd1
  let n := Module.finrank (ZMod p) V
  let W : 𝓞 K := ∑ x : V, ζ₀ ^ (f x - B α x).val
  have hevalC_W : evalC W = paryWalshTransform B f α := by
    rw [map_sum, paryWalshTransform_def]
    refine Finset.sum_congr rfl fun x _ ↦ hevalC_pow (f x - B α x)
  have hW_norm : W * τ₀ W = (p : 𝓞 K) ^ n := by
    apply hevalC_inj
    rw [map_mul, map_pow, map_natCast, hevalC_conj W]
    change evalC W * star (evalC W) = (p : ℂ) ^ n
    rw [hevalC_W, ← starRingEnd_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hf α]
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg p)]
    have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  let G : 𝓞 K := ∑ a : ZMod p, (legendreSym p a.val : 𝓞 K) * ζ₀ ^ a.val
  have hevalC_G :
      evalC G = if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p := by
    rw [map_sum, ← sum_legendreSym_mul_pRootOfUnityZMod hp2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_intCast, hevalC_pow a]
  have hG_sq : G ^ 2 = if p % 4 = 1 then (p : 𝓞 K) else -(p : 𝓞 K) := by
    apply hevalC_inj
    rw [map_pow, hevalC_G]
    split_ifs with hmod
    · rw [map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
        Complex.ofReal_natCast]
    · rw [map_neg, map_natCast, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
      ring
  have hG_norm : G * τ₀ G = (p : 𝓞 K) := by
    apply hevalC_inj
    rw [map_mul, map_natCast, hevalC_conj G]
    change evalC G * star (evalC G) = (p : ℂ)
    rw [hevalC_G]
    split_ifs
    · rw [← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    · rw [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hI : Complex.I * Real.sqrt p * (-Complex.I * Real.sqrt p) =
          -(Complex.I ^ 2) * ((Real.sqrt p : ℂ) ^ 2) := by ring
      rw [hI, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
        Complex.ofReal_natCast]
      ring
  let 𝔭 : Ideal (𝓞 K) := Ideal.span {ζ₀ - 1}
  have h𝔭_prime : Prime 𝔭 := Ideal.prime_span_singleton_iff.mpr hζ.zeta_sub_one_prime'
  have hp_ideal : Ideal.span {(p : 𝓞 K)} = 𝔭 ^ (p - 1) := by
    change Ideal.span {(p : 𝓞 K)} = Ideal.span {ζ₀ - 1} ^ (p - 1)
    rw [Ideal.span_singleton_pow]
    exact (Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ)).symm
  have hG_ideal : Ideal.span {G} = 𝔭 ^ ((p - 1) / 2) := by
    have hG2 : Ideal.span {G} ^ 2 = 𝔭 ^ (p - 1) := by
      rw [Ideal.span_singleton_pow, hG_sq]
      split_ifs
      · exact hp_ideal
      · rw [Ideal.span_singleton_neg]
        exact hp_ideal
    have hdvd : Ideal.span {G} ∣ 𝔭 ^ (p - 1) := ⟨Ideal.span {G}, by rw [← sq, hG2]⟩
    obtain ⟨m, _, hm⟩ := (dvd_prime_pow h𝔭_prime (p - 1)).mp hdvd
    rw [associated_iff_eq] at hm
    rw [hm]
    have heq_pow : 𝔭 ^ (2 * m) = 𝔭 ^ (p - 1) := by rw [pow_mul', ← hm, hG2]
    have hem := congrArg (emultiplicity 𝔭) heq_pow
    rw [emultiplicity_pow_self_of_prime h𝔭_prime,
      emultiplicity_pow_self_of_prime h𝔭_prime] at hem
    have hm_eq : 2 * m = p - 1 := Nat.cast_injective hem
    obtain ⟨r, hr⟩ := hodd
    have hm_val : m = (p - 1) / 2 := by omega
    rw [hm_val]
  have hW_ideal : Ideal.span {W} = Ideal.span {G ^ n} := by
    have hW2 : Ideal.span {W} * Ideal.span {τ₀ W} = 𝔭 ^ (n * (p - 1)) := by
      rw [Ideal.span_singleton_mul_span_singleton, hW_norm, ← Ideal.span_singleton_pow,
        hp_ideal, ← pow_mul, mul_comm]
    have hdvd : Ideal.span {W} ∣ 𝔭 ^ (n * (p - 1)) := ⟨Ideal.span {τ₀ W}, hW2.symm⟩
    obtain ⟨k, _, hk⟩ := (dvd_prime_pow h𝔭_prime (n * (p - 1))).mp hdvd
    rw [associated_iff_eq] at hk
    have hτW : Ideal.span {τ₀ W} = 𝔭 ^ k := by
      have hmap : Ideal.map τ₀ (Ideal.span {W}) = Ideal.span {τ₀ W} := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [← hmap, hk]
      change Ideal.map τ₀ (Ideal.span {ζ₀ - 1} ^ k) = Ideal.span {ζ₀ - 1} ^ k
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_span_singleton.mpr hτ₀_pi]
    have heq_pow : 𝔭 ^ (2 * k) = 𝔭 ^ (n * (p - 1)) := by
      calc 𝔭 ^ (2 * k)
        _ = 𝔭 ^ k * 𝔭 ^ k := by rw [two_mul, pow_add]
        _ = Ideal.span {W} * Ideal.span {τ₀ W} := by rw [hk, hτW]
        _ = 𝔭 ^ (n * (p - 1)) := hW2
    have hem := congrArg (emultiplicity 𝔭) heq_pow
    rw [emultiplicity_pow_self_of_prime h𝔭_prime,
      emultiplicity_pow_self_of_prime h𝔭_prime] at hem
    have hk_eq : 2 * k = n * (p - 1) := Nat.cast_injective hem
    obtain ⟨r, hr⟩ := hodd
    have hrp : p - 1 = 2 * r := by omega
    have hdiv_r : (p - 1) / 2 = r := by omega
    have hk_val : k = n * ((p - 1) / 2) := by
      rw [hdiv_r]
      rw [hrp] at hk_eq
      linarith
    rw [hk, hk_val, ← Ideal.span_singleton_pow, hG_ideal, ← pow_mul, mul_comm]
  obtain ⟨u, hu_eq⟩ := Ideal.span_singleton_eq_span_singleton.mp hW_ideal
  have hu_tor : u ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion K]
    intro w
    let φ : K →+* ℂ := w.embedding
    rw [← NumberField.InfinitePlace.norm_embedding_eq w (u : K)]
    let φ_int : 𝓞 K →+* ℂ := φ.comp (algebraMap (𝓞 K) K)
    have hφ_int_τ : ∀ x : 𝓞 K, φ_int (τ₀ x) = star (φ_int x) := hφ_conj φ
    have hφW_sq : ‖φ_int W‖ ^ 2 = (p : ℝ) ^ n := by
      have hre : ‖φ_int W‖ ^ 2 = (φ_int W * star (φ_int W)).re := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
      rw [hre, ← hφ_int_τ W, ← map_mul, hW_norm, map_pow, map_natCast]
      norm_cast
    have hφG_sq : ‖φ_int G‖ ^ 2 = (p : ℝ) := by
      have hre : ‖φ_int G‖ ^ 2 = (φ_int G * star (φ_int G)).re := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
      rw [hre, ← hφ_int_τ G, ← map_mul, hG_norm, map_natCast]
      norm_cast
    have hφGn : ‖φ_int (G ^ n)‖ ^ 2 = (p : ℝ) ^ n := by
      rw [map_pow, norm_pow, ← pow_mul, mul_comm, pow_mul, hφG_sq]
    have hprod_norm : ‖φ_int W‖ * ‖φ_int (u : 𝓞 K)‖ = ‖φ_int (G ^ n)‖ := by
      rw [← norm_mul, ← map_mul, hu_eq]
    have hpos : 0 < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp.pos) n
    have hW_pos : 0 < ‖φ_int W‖ := by
      by_contra! hle
      have h0 : ‖φ_int W‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hφW_sq
      linarith
    have hsq_eq : ‖φ_int W‖ ^ 2 * ‖φ_int (u : 𝓞 K)‖ ^ 2 = ‖φ_int W‖ ^ 2 * 1 := by
      rw [← mul_pow, hprod_norm, hφGn, hφW_sq, mul_one]
    have hu_sq : ‖φ_int (u : 𝓞 K)‖ ^ 2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 hW_pos.ne') hsq_eq
    change ‖φ_int (u : 𝓞 K)‖ = 1
    nlinarith [norm_nonneg (φ_int (u : 𝓞 K))]
  have hu_pow : u ^ NumberField.Units.torsionOrder K = 1 :=
    NumberField.Units.pow_torsionOrder_eq_one K hu_tor
  have htor_ord : NumberField.Units.torsionOrder K = 2 * p := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p) (K := K)]
    have hnot_even : ¬ Even p := hp.even_iff.not.mpr hp2
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even
  rw [htor_ord] at hu_pow
  have hu_val_pow : ((u : 𝓞 K) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
  have hu_cases : (u : 𝓞 K) ^ p = 1 ∨ (u : 𝓞 K) ^ p = -1 := by
    have hfac : ((u : 𝓞 K) ^ p - 1) * ((u : 𝓞 K) ^ p + 1) = 0 := by
      linear_combination hu_val_pow
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  obtain ⟨s₀, c₀, hu_form⟩ :
      ∃ (s₀ : Bool) (c₀ : ZMod p), (u⁻¹ : (𝓞 K)ˣ).val = (if s₀ then 1 else -1) * ζ₀ ^ c₀.val := by
    rcases hu_cases with h1 | hneg1
    · have hinv1 : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ p = 1 := by
        have hmul : (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
          exact_mod_cast Units.mul_inv u
        have hpow_mul := congrArg (· ^ p) hmul
        rw [mul_pow, h1, one_mul, one_pow] at hpow_mul
        exact hpow_mul
      obtain ⟨i, hi, hζi⟩ := hζ₀.eq_pow_of_pow_eq_one hinv1
      refine ⟨true, (i : ZMod p), ?_⟩
      simp [ZMod.val_natCast_of_lt hi, hζi]
    · have hinv_neg1 : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ p = -1 := by
        have hmul : (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
          exact_mod_cast Units.mul_inv u
        have hpow_mul := congrArg (· ^ p) hmul
        rw [mul_pow, hneg1, one_pow] at hpow_mul
        linear_combination -hpow_mul
      have hneg_pow : (-((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) ^ p = 1 := by
        rw [hodd.neg_pow, hinv_neg1, neg_neg]
      obtain ⟨i, hi, hζi⟩ := hζ₀.eq_pow_of_pow_eq_one hneg_pow
      refine ⟨false, (i : ZMod p), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ZMod.val_natCast_of_lt hi, hζi,
        neg_neg]
  have hW_eq : W = G ^ n * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
    calc W = W * ((u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) := by
          have hmul : (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
            exact_mod_cast Units.mul_inv u
          rw [hmul, mul_one]
      _ = (W * (u : 𝓞 K)) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by ring
      _ = G ^ n * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by rw [hu_eq]
  have hGn_eval :
      evalC (G ^ n) =
        (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
    rw [map_pow, hevalC_G]
    obtain ⟨r, hr⟩ := hodd
    have hsplit :
        (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * Real.sqrt p) =
          (Complex.I ^ ((p - 1) / 2 % 2)) * (Real.sqrt p : ℂ) := by
      by_cases hmod4 : p % 4 = 1
      · have hev : (p - 1) / 2 % 2 = 0 := by omega
        simp [hmod4, hev]
      · have hodd2 : (p - 1) / 2 % 2 = 1 := by omega
        simp [hmod4, hodd2]
    have hmod_p : p % 2 = 1 := by omega
    rw [hsplit, mul_pow, I_pow_pred_div_two_mod_two_pow hmod_p n]
    congr 1
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast (Real.sqrt p) n,
      Real.sqrt_eq_rpow (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 2
    ring
  let bFlip : Bool := decide (Even (((p - 1) / 2) * (n / 2)))
  have hbFlip :
      (-1 : ℂ) ^ (((p - 1) / 2) * (n / 2)) = if bFlip then 1 else -1 := by
    dsimp only [bFlip]
    by_cases hev : Even (((p - 1) / 2) * (n / 2))
    · simp [hev, hev.neg_one_pow]
    · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
  refine ⟨s₀ == bFlip, c₀, ?_⟩
  rw [← hevalC_W, hW_eq, map_mul, hu_form, map_mul, hevalC_pow c₀, hGn_eval, hbFlip]
  have hs_mul :
      (if bFlip then (1 : ℂ) else -1) * (if s₀ then (1 : ℂ) else -1) =
        if (s₀ == bFlip) then 1 else -1 := by
    cases s₀ <;> cases bFlip <;> norm_num
  have hcast_ite :
      evalC (if s₀ then 1 else -1) = if s₀ then (1 : ℂ) else -1 := by
    cases s₀ <;> simp
  rw [hcast_ite]
  linear_combination
    (kswBaseFactor p n * Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p c₀) *
      hs_mul

end CyclotomicKSW

/-- **Kumar–Scholtz–Welch (KSW) dual characterization**: for an odd prime $p$ and any $p$-ary bent
function $f : V \to \mathrm{ZMod}\ p$ on an $n$-dimensional space $(V, B)$, every $\alpha \in V$
admits a sign $s \in \mathrm{Bool}$ and dual value $c \in \mathrm{ZMod}\ p$ such that
$W_f(\alpha) = (\pm 1)\,\epsilon_{p, n}\,p^{n/2}\,\zeta_p^c$. -/
theorem exists_ksw_dual_and_sign {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    ∃ (s : Bool) (c : ZMod p),
      paryWalshTransform B f α =
        (if s then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p c :=
  exists_cyclotomic_ksw_and_parity hp2 hf α

/-- The canonical $p$-ary dual function $f^* : V \to \mathrm{ZMod}\ p$ extracted from the KSW
representation of $W_f(\alpha)$ (defaulting to $0$ off bent spectra). -/
noncomputable def paryBentDual {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (α : V) : ZMod p := by
  classical
  exact if h : ∃ (s : Bool) (c : ZMod p),
      paryWalshTransform B f α =
        (if s then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p c then
    Classical.choose (Classical.choose_spec h)
  else 0

/-- The canonical $p$-ary Walsh sign function $s_f : V \to \mathrm{Bool}$ extracted from the KSW
representation of $W_f(\alpha)$ (defaulting to `true` off bent spectra). -/
noncomputable def paryBentSign {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (α : V) : Bool := by
  classical
  exact if h : ∃ (s : Bool) (c : ZMod p),
      paryWalshTransform B f α =
        (if s then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p c then
    Classical.choose h
  else true

/-- KSW spectral identity satisfied by `BooleanFunction.paryBentSign` and
`BooleanFunction.paryBentDual` for any $p$-ary bent function $f$. -/
theorem paryWalshTransform_eq_ksw {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    paryWalshTransform B f α =
      (if paryBentSign B f α then 1 else -1) *
        kswBaseFactor p (Module.finrank (ZMod p) V) *
        Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
        pRootOfUnityZMod p (paryBentDual B f α) := by
  classical
  have hex : ∃ (s : Bool) (c : ZMod p),
      paryWalshTransform B f α =
        (if s then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p c :=
    exists_ksw_dual_and_sign hp2 hf α
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hs : paryBentSign B f α = Classical.choose hex :=
    dite_eq_left_of_eq_true (eq_true hex)
  have hc : paryBentDual B f α = Classical.choose (Classical.choose_spec hex) :=
    dite_eq_left_of_eq_true (eq_true hex)
  rw [hs, hc]
  exact hspec

/-- Uniqueness identification: any `(s, c)` matching the KSW formula equals
`(paryBentSign B f α, paryBentDual B f α)`. -/
theorem eq_paryBentSign_and_paryBentDual_of_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} {α : V} {s : Bool} {c : ZMod p}
    (h : paryWalshTransform B f α =
      (if s then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
        Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
        pRootOfUnityZMod p c) :
    paryBentSign B f α = s ∧ paryBentDual B f α = c := by
  classical
  have hex : ∃ (s' : Bool) (c' : ZMod p),
      paryWalshTransform B f α =
        (if s' then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p c' := ⟨s, c, h⟩
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hs : paryBentSign B f α = Classical.choose hex :=
    dite_eq_left_of_eq_true (eq_true hex)
  have hc : paryBentDual B f α = Classical.choose (Classical.choose_spec hex) :=
    dite_eq_left_of_eq_true (eq_true hex)
  rw [hs, hc]
  exact ksw_rep_unique hp2 (Module.finrank (ZMod p) V) (hspec.symm.trans h)

/-- The positive KSW sign set $B_+(f) := \{\alpha \in V \mid s_f(\alpha) = \mathrm{true}\}$. -/
def paryBentPosSet {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Set V :=
  {α : V | paryBentSign B f α = true}

/-- Definitional unfolding of `BooleanFunction.paryBentPosSet`. -/
lemma paryBentPosSet_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    paryBentPosSet B f = {α : V | paryBentSign B f α = true} :=
  rfl

/-- Membership characterization of `BooleanFunction.paryBentPosSet`. -/
@[simp, grind =]
lemma mem_paryBentPosSet_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} {α : V} :
    α ∈ paryBentPosSet B f ↔ paryBentSign B f α = true :=
  Iff.rfl

noncomputable instance instDecidablePredMemParyBentPosSet {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    DecidablePred (· ∈ paryBentPosSet B f) :=
  fun α ↦ inferInstanceAs (Decidable (paryBentSign B f α = true))

/-- The negative KSW sign set $B_-(f) := \{\alpha \in V \mid s_f(\alpha) = \mathrm{false}\}$. -/
def paryBentNegSet {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Set V :=
  {α : V | paryBentSign B f α = false}

/-- Definitional unfolding of `BooleanFunction.paryBentNegSet`. -/
lemma paryBentNegSet_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    paryBentNegSet B f = {α : V | paryBentSign B f α = false} :=
  rfl

/-- Membership characterization of `BooleanFunction.paryBentNegSet`. -/
@[simp, grind =]
lemma mem_paryBentNegSet_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} {α : V} :
    α ∈ paryBentNegSet B f ↔ paryBentSign B f α = false :=
  Iff.rfl

noncomputable instance instDecidablePredMemParyBentNegSet {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    DecidablePred (· ∈ paryBentNegSet B f) :=
  fun α ↦ inferInstanceAs (Decidable (paryBentSign B f α = false))

/-- $B_+(f)$ and $B_-(f)$ cover the entire space $V$. -/
@[simp]
lemma paryBentPosSet_union_negSet {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    paryBentPosSet B f ∪ paryBentNegSet B f = Set.univ := by
  ext α
  simp only [Set.mem_union, mem_paryBentPosSet_iff, mem_paryBentNegSet_iff, Set.mem_univ, iff_true]
  cases paryBentSign B f α <;> simp

/-- $B_+(f)$ and $B_-(f)$ are disjoint. -/
lemma disjoint_paryBentPosSet_negSet {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    Disjoint (paryBentPosSet B f) (paryBentNegSet B f) := by
  rw [Set.disjoint_left]
  intro α hpos hneg
  rw [mem_paryBentPosSet_iff] at hpos
  rw [mem_paryBentNegSet_iff] at hneg
  rw [hpos] at hneg
  exact Bool.noConfusion hneg

/-- Spectral characterization of membership in $B_+(f)$ for a $p$-ary bent function $f$. -/
lemma mem_paryBentPosSet_iff_walsh {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    α ∈ paryBentPosSet B f ↔
      paryWalshTransform B f α =
        kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B f α) := by
  refine ⟨fun hα ↦ ?_, fun hwalsh ↦ ?_⟩
  · rw [mem_paryBentPosSet_iff] at hα
    rw [paryWalshTransform_eq_ksw hp2 hf α, hα]
    simp
  · have h := (eq_paryBentSign_and_paryBentDual_of_eq hp2 (s := true)
      (c := paryBentDual B f α) (by simpa using hwalsh)).1
    exact h

/-- Spectral characterization of membership in $B_-(f)$ for a $p$-ary bent function $f$. -/
lemma mem_paryBentNegSet_iff_walsh {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    α ∈ paryBentNegSet B f ↔
      paryWalshTransform B f α =
        -kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B f α) := by
  refine ⟨fun hα ↦ ?_, fun hwalsh ↦ ?_⟩
  · rw [mem_paryBentNegSet_iff] at hα
    rw [paryWalshTransform_eq_ksw hp2 hf α, hα]
    simp
  · have h := (eq_paryBentSign_and_paryBentDual_of_eq hp2 (s := false)
      (c := paryBentDual B f α) (by simpa using hwalsh)).1
    exact h

/-- A $p$-ary bent function $f$ is **dual-bent** if its KSW dual $f^* = \mathrm{paryBentDual}\ B\ f$
is also $p$-ary bent. -/
def IsPAryDualBent {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Prop :=
  IsPAryBent B f ∧ IsPAryBent B (paryBentDual B f)

/-- Definitional unfolding of `BooleanFunction.IsPAryDualBent`. -/
lemma isPAryDualBent_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    IsPAryDualBent B f = (IsPAryBent B f ∧ IsPAryBent B (paryBentDual B f)) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsPAryDualBent`. -/
@[simp, grind =]
lemma isPAryDualBent_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsPAryDualBent B f ↔ IsPAryBent B f ∧ IsPAryBent B (paryBentDual B f) :=
  Iff.rfl

/-- A $p$-ary bent function $f$ is **weakly regular** if its KSW sign $s_f(\alpha)$ is constant
across all $\alpha \in V$. -/
def IsWeaklyRegularBent {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Prop :=
  IsPAryBent B f ∧ ∃ s : Bool, ∀ α : V, paryBentSign B f α = s

/-- Definitional unfolding of `BooleanFunction.IsWeaklyRegularBent`. -/
lemma isWeaklyRegularBent_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    IsWeaklyRegularBent B f =
      (IsPAryBent B f ∧ ∃ s : Bool, ∀ α : V, paryBentSign B f α = s) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsWeaklyRegularBent`. -/
@[simp, grind =]
lemma isWeaklyRegularBent_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsWeaklyRegularBent B f ↔ IsPAryBent B f ∧ ∃ s : Bool, ∀ α : V, paryBentSign B f α = s :=
  Iff.rfl

/-- A $p$-ary bent function $f$ is **non-weakly regular** if it is $p$-ary bent and not weakly
regular. -/
def IsNonWeaklyRegularBent {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Prop :=
  IsPAryBent B f ∧ ¬ IsWeaklyRegularBent B f

/-- Definitional unfolding of `BooleanFunction.IsNonWeaklyRegularBent`. -/
lemma isNonWeaklyRegularBent_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    IsNonWeaklyRegularBent B f = (IsPAryBent B f ∧ ¬ IsWeaklyRegularBent B f) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsNonWeaklyRegularBent`. -/
@[simp, grind =]
lemma isNonWeaklyRegularBent_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsNonWeaklyRegularBent B f ↔ IsPAryBent B f ∧ ¬ IsWeaklyRegularBent B f :=
  Iff.rfl

/-- A $p$-ary bent function is non-weakly regular if and only if both $B_+(f)$ and $B_-(f)$ are
nonempty. -/
lemma isNonWeaklyRegularBent_iff_nonempty_pos_neg {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsNonWeaklyRegularBent B f ↔
      IsPAryBent B f ∧ (paryBentPosSet B f).Nonempty ∧ (paryBentNegSet B f).Nonempty := by
  rw [isNonWeaklyRegularBent_iff, isWeaklyRegularBent_iff]
  refine ⟨fun ⟨hf, hnot⟩ ↦ ?_, fun ⟨hf, ⟨α, hα⟩, ⟨β, hβ⟩⟩ ↦ ⟨hf, ?_⟩⟩
  · by_cases hpos : (paryBentPosSet B f).Nonempty
    · by_cases hneg : (paryBentNegSet B f).Nonempty
      · exact ⟨hf, hpos, hneg⟩
      · exfalso
        refine hnot ⟨hf, true, fun α ↦ ?_⟩
        cases hs : paryBentSign B f α
        · exact absurd ⟨α, hs⟩ hneg
        · rfl
    · exfalso
      refine hnot ⟨hf, false, fun α ↦ ?_⟩
      cases hs : paryBentSign B f α
      · rfl
      · exact absurd ⟨α, hs⟩ hpos
  · rintro ⟨_, s, hs⟩
    have h1 := hs α
    have h2 := hs β
    rw [mem_paryBentPosSet_iff] at hα
    rw [mem_paryBentNegSet_iff] at hβ
    rw [hα] at h1
    rw [hβ] at h2
    rw [← h1] at h2
    exact Bool.noConfusion h2

/-- A $p$-ary bent function $f$ is of **type $(+)$** if $W_f(0) = +\epsilon_{p, n} p^{n/2}
\zeta_p^{f^*(0)}$, i.e., $0 \in B_+(f)$. -/
def IsBentTypePlus {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Prop :=
  IsPAryBent B f ∧ paryBentSign B f 0 = true

/-- Definitional unfolding of `BooleanFunction.IsBentTypePlus`. -/
lemma isBentTypePlus_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    IsBentTypePlus B f = (IsPAryBent B f ∧ paryBentSign B f 0 = true) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsBentTypePlus`. -/
@[simp, grind =]
lemma isBentTypePlus_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsBentTypePlus B f ↔ IsPAryBent B f ∧ paryBentSign B f 0 = true :=
  Iff.rfl

/-- A $p$-ary bent function $f$ is of **type $(-)$** if $W_f(0) = -\epsilon_{p, n} p^{n/2}
\zeta_p^{f^*(0)}$, i.e., $0 \in B_-(f)$. -/
def IsBentTypeMinus {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Prop :=
  IsPAryBent B f ∧ paryBentSign B f 0 = false

/-- Definitional unfolding of `BooleanFunction.IsBentTypeMinus`. -/
lemma isBentTypeMinus_def {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    IsBentTypeMinus B f = (IsPAryBent B f ∧ paryBentSign B f 0 = false) :=
  rfl

/-- Logical characterization of `BooleanFunction.IsBentTypeMinus`. -/
@[simp, grind =]
lemma isBentTypeMinus_iff {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsBentTypeMinus B f ↔ IsPAryBent B f ∧ paryBentSign B f 0 = false :=
  Iff.rfl

/-- Spectral characterization of `BooleanFunction.IsBentTypePlus`. -/
lemma isBentTypePlus_iff_walsh {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsBentTypePlus B f ↔
      IsPAryBent B f ∧
        paryWalshTransform B f 0 =
          kswBaseFactor p (Module.finrank (ZMod p) V) *
            Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B f 0) := by
  refine ⟨fun ⟨hf, hs⟩ ↦ ⟨hf, (mem_paryBentPosSet_iff_walsh hp2 hf 0).mp hs⟩,
    fun ⟨hf, hw⟩ ↦ ⟨hf, (mem_paryBentPosSet_iff_walsh hp2 hf 0).mpr hw⟩⟩

/-- Spectral characterization of `BooleanFunction.IsBentTypeMinus`. -/
lemma isBentTypeMinus_iff_walsh {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} :
    IsBentTypeMinus B f ↔
      IsPAryBent B f ∧
        paryWalshTransform B f 0 =
          -kswBaseFactor p (Module.finrank (ZMod p) V) *
            Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B f 0) := by
  refine ⟨fun ⟨hf, hs⟩ ↦ ⟨hf, (mem_paryBentNegSet_iff_walsh hp2 hf 0).mp hs⟩,
    fun ⟨hf, hw⟩ ↦ ⟨hf, (mem_paryBentNegSet_iff_walsh hp2 hf 0).mpr hw⟩⟩

/-- Every $p$-ary bent function is either of type $(+)$ or of type $(-)$. -/
lemma isBentTypePlus_or_isBentTypeMinus {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p}
    (hf : IsPAryBent B f) :
    IsBentTypePlus B f ∨ IsBentTypeMinus B f := by
  cases hs : paryBentSign B f 0
  · exact Or.inr ⟨hf, hs⟩
  · exact Or.inl ⟨hf, hs⟩

/-- For a $p$-ary bent function, type $(+)$ is the negation of type $(-)$. -/
lemma isBentTypePlus_iff_not_isBentTypeMinus {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p}
    (hf : IsPAryBent B f) :
    IsBentTypePlus B f ↔ ¬ IsBentTypeMinus B f := by
  dsimp only [IsBentTypePlus, IsBentTypeMinus]
  cases hs : paryBentSign B f 0
  · exact iff_of_false (fun h ↦ Bool.noConfusion h.2) (fun h ↦ h ⟨hf, rfl⟩)
  · exact iff_of_true ⟨hf, rfl⟩ (fun h ↦ Bool.noConfusion h.2)

end KSW

end BooleanFunction
