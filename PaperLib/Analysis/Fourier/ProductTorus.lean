module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Harmonic Analysis on Finite Product Tori with Arbitrary Moduli

On a finite product torus $G = \prod_{i \in \iota} \mathbb{Z}/M_i\mathbb{Z}$
(`(i : ι) → ZMod (M i)` with `[Fintype ι] [DecidableEq ι]` and `[∀ i, NeZero (M i)]`), the
coordinatewise standard additive characters `ZMod.stdAddChar` identify the Pontryagin dual
`AddChar ((i : ι) → ZMod (M i)) ℂ` canonically with `(i : ι) → ZMod (M i)` via
`ZMod.piVarAddCharEquiv`. Building on `PaperLib.Analysis.Fourier.CyclicPlancherel` and
`Mathlib.LinearAlgebra.Matrix.Circulant`, this module develops multi-axis `ZMod.piVarDFT` and
`ZMod.piVarIDFT` with inversion, Plancherel–Parseval identities, convolution theorem, and real
even-symmetry; separable axis-by-axis 1D `ZMod.axisTransform` / `ZMod.axisDFT` / `ZMod.axisIDFT`
commutation and sequential `List.finRange d` factorizations; multilevel circulant operators
`Matrix.multiCirculant` and their Fourier diagonalization; and concrete nontrivial witnesses on
the anisotropic $2 \times 3$ product torus (`M := ![2, 3]`).

## Main declarations

* `ZMod.piVarAddChar`, `ZMod.piVarAddCharEquiv`: characters and Pontryagin self-duality.
* `ZMod.piVarDFT`, `ZMod.piVarIDFT`, `ZMod.piVarDFTLinearEquiv`, `ZMod.piVarIDFT_piVarDFT`,
  `ZMod.piVarDFT_piVarIDFT`, `ZMod.inner_piVarDFT_eq`, `ZMod.sum_norm_piVarDFT_sq_eq`,
  `ZMod.piVarDFT_discreteConv`, `ZMod.piVarIDFT_piVarDFT_mul`: multi-axis DFT, IDFT, inversion,
  Plancherel–Parseval, and convolution.
* `ZMod.piVarDFT_ofReal_neg`, `ZMod.piVarDFT_ofReal_eq_star_of_even`,
  `ZMod.piVarDFT_ofReal_im_eq_zero_of_even`, `ZMod.piVarDFT_ofReal_eq_ofReal_re_of_even`:
  real conjugate symmetry and real spectrum for even real inputs.
* `ZMod.axisTransform`, `ZMod.axisDFT`, `ZMod.axisIDFT`, `ZMod.axisDFT_comm`, `ZMod.axisIDFT_comm`,
  `ZMod.foldl_axisDFT_eq_piVarDFT`, `ZMod.foldl_axisIDFT_eq_piVarIDFT`,
  `ZMod.foldl_axisTransform_eq_piVarDFT`, `ZMod.foldl_axisTransform_eq_piVarIDFT`: separable 1D
  axis-wise factorization.
* `Matrix.multiCirculant`, `Matrix.multiCirculant_mulVec_eq_discreteConv`,
  `Matrix.multiCirculant_mulVec_eq_piVarIDFT`, `Matrix.multiCirculant_mulVec_piVarAddChar`:
  multilevel circulant operators and Fourier diagonalization.
* `ZMod.twoThreeMod`, `ZMod.evenWitnessTwoThree`, `ZMod.nonEvenWitnessTwoThree`,
  `Matrix.multiCirculant_twoThree_witness`, `Matrix.multiCirculant_twoThree_witness_eval`: $2 \times
  3$ torus witnesses.

## References

* Nils Wildt, Wolfgang Nowak, *Fast Karhunen-Loève Expansions via FFT-Accelerated Toeplitz
  Operators*, arXiv:2609.26459 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace ZMod

/-! ### Characters and Pontryagin Self-Duality on `(i : ι) → ZMod (M i)` -/

section Characters

variable {ι : Type*} [Fintype ι]

/-- Canonical additive character on `(i : ι) → ZMod (M i)` indexed by `m`, mapping
`s ↦ ∏ i : ι, ZMod.stdAddChar (m i * s i)`. -/
noncomputable def piVarAddChar (M : ι → ℕ) [∀ i, NeZero (M i)] (m : (i : ι) → ZMod (M i)) :
    AddChar ((i : ι) → ZMod (M i)) ℂ where
  toFun s := ∏ i : ι, ZMod.stdAddChar (m i * s i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' s t := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Function-level definitional formula for `ZMod.piVarAddChar`. -/
theorem piVarAddChar_def (M : ι → ℕ) [∀ i, NeZero (M i)] (m : (i : ι) → ZMod (M i)) :
    (piVarAddChar M m : ((i : ι) → ZMod (M i)) → ℂ) =
      fun s ↦ ∏ i : ι, ZMod.stdAddChar (m i * s i) := by rfl

/-- Pointwise evaluation formula for `ZMod.piVarAddChar`. -/
@[simp, grind =] theorem piVarAddChar_apply (M : ι → ℕ) [∀ i, NeZero (M i)]
    (m s : (i : ι) → ZMod (M i)) : piVarAddChar M m s = ∏ i : ι, ZMod.stdAddChar (m i * s i) := by
  rfl

/-- The zero frequency induces the trivial character `0` on `(i : ι) → ZMod (M i)`. -/
@[simp] theorem piVarAddChar_zero_left (M : ι → ℕ) [∀ i, NeZero (M i)] :
    piVarAddChar M 0 = 0 := by ext s; simp

/-- Every product torus character evaluates to `1` at `0`. -/
theorem piVarAddChar_zero_right (M : ι → ℕ) [∀ i, NeZero (M i)] (m : (i : ι) → ZMod (M i)) :
    piVarAddChar M m 0 = 1 := by simp

/-- Symmetry of `ZMod.piVarAddChar`: `piVarAddChar M m s = piVarAddChar M s m`. -/
theorem piVarAddChar_symm (M : ι → ℕ) [∀ i, NeZero (M i)] (m s : (i : ι) → ZMod (M i)) :
    piVarAddChar M m s = piVarAddChar M s m := by
  simp only [piVarAddChar_apply]; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Additivity of `ZMod.piVarAddChar` in the frequency argument. -/
theorem piVarAddChar_add_left (M : ι → ℕ) [∀ i, NeZero (M i)] (m₁ m₂ : (i : ι) → ZMod (M i)) :
    piVarAddChar M (m₁ + m₂) = piVarAddChar M m₁ + piVarAddChar M m₂ := by
  ext s; simp only [AddChar.add_apply, piVarAddChar_apply, Pi.add_apply, add_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Negation equivariance of `ZMod.piVarAddChar` in the frequency argument. -/
theorem piVarAddChar_neg_left (M : ι → ℕ) [∀ i, NeZero (M i)] (m : (i : ι) → ZMod (M i)) :
    piVarAddChar M (-m) = -piVarAddChar M m := by
  ext s; simp only [AddChar.neg_apply, piVarAddChar_apply, Pi.neg_apply, neg_mul, mul_neg]

/-- Every value of `ZMod.piVarAddChar` lies on the unit circle. -/
theorem norm_piVarAddChar (M : ι → ℕ) [∀ i, NeZero (M i)] (m s : (i : ι) → ZMod (M i)) :
    ‖piVarAddChar M m s‖ = 1 := (piVarAddChar M m).norm_apply s

/-- Complex conjugation negates the frequency argument of `ZMod.piVarAddChar`. -/
theorem star_piVarAddChar (M : ι → ℕ) [∀ i, NeZero (M i)] (m s : (i : ι) → ZMod (M i)) :
    star (piVarAddChar M m s) = piVarAddChar M (-m) s := by
  rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
    piVarAddChar_apply, piVarAddChar_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [Pi.neg_apply, mul_neg, neg_mul]

/-- Injectivity of the frequency-to-character map `ZMod.piVarAddChar M`. -/
theorem piVarAddChar_injective (M : ι → ℕ) [∀ i, NeZero (M i)] :
    Function.Injective (piVarAddChar M) := by
  classical
  intro m₁ m₂ h; ext i
  have hi := DFunLike.congr_fun h (Pi.single i (1 : ZMod (M i)))
  simp only [piVarAddChar_apply] at hi
  have hprod (m : (j : ι) → ZMod (M j)) :
      ∏ j : ι, ZMod.stdAddChar (m j * (Pi.single i (1 : ZMod (M i)) : (j : ι) → ZMod (M j)) j) =
        ZMod.stdAddChar (m i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hprod m₁, hprod m₂] at hi; exact ZMod.injective_stdAddChar hi

end Characters

section CharactersEquiv

private noncomputable def piVarAddCharHom (ι : Type*) [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)] :
    ((i : ι) → ZMod (M i)) →+ AddChar ((i : ι) → ZMod (M i)) ℂ where
  toFun := piVarAddChar M
  map_zero' := piVarAddChar_zero_left M
  map_add' := piVarAddChar_add_left M

private lemma piVarAddCharHom_bijective (ι : Type*) [Fintype ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] : Function.Bijective (piVarAddCharHom ι M) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨piVarAddChar_injective M, AddChar.card_eq.symm⟩

/-- Canonical Pontryagin self-duality isomorphism
`((i : ι) → ZMod (M i)) ≃+ AddChar ((i : ι) → ZMod (M i)) ℂ`. -/
noncomputable def piVarAddCharEquiv (ι : Type*) [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)] :
    ((i : ι) → ZMod (M i)) ≃+ AddChar ((i : ι) → ZMod (M i)) ℂ :=
  AddEquiv.ofBijective (piVarAddCharHom ι M) (piVarAddCharHom_bijective ι M)

/-- Function-level definitional formula for `ZMod.piVarAddCharEquiv`. -/
theorem piVarAddCharEquiv_def (ι : Type*) [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)] :
    (piVarAddCharEquiv ι M :
      ((i : ι) → ZMod (M i)) → AddChar ((i : ι) → ZMod (M i)) ℂ) = piVarAddChar M := by rfl

/-- Evaluation of `ZMod.piVarAddCharEquiv` agrees with `ZMod.piVarAddChar`. -/
@[simp, grind =] theorem piVarAddCharEquiv_apply (ι : Type*) [Fintype ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (m : (i : ι) → ZMod (M i)) :
    piVarAddCharEquiv ι M m = piVarAddChar M m := by rfl

/-- Left cancellation of `(ZMod.piVarAddCharEquiv ι M).symm` on `ZMod.piVarAddChar`. -/
@[simp] theorem piVarAddCharEquiv_symm_piVarAddChar {ι : Type*} [Fintype ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (m : (i : ι) → ZMod (M i)) :
    (piVarAddCharEquiv ι M).symm (piVarAddChar M m) = m :=
  (piVarAddCharEquiv ι M).symm_apply_apply m

/-- Right cancellation of `ZMod.piVarAddChar` on `(ZMod.piVarAddCharEquiv ι M).symm`. -/
@[simp] theorem piVarAddChar_piVarAddCharEquiv_symm {ι : Type*} [Fintype ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (χ : AddChar ((i : ι) → ZMod (M i)) ℂ) :
    piVarAddChar M ((piVarAddCharEquiv ι M).symm χ) = χ :=
  (piVarAddCharEquiv ι M).apply_symm_apply χ

end CharactersEquiv

/-! ### Multi-Axis DFT, IDFT, Plancherel, Convolution, and Real Even-Symmetry -/

section MultiAxisDFT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multi-axis discrete Fourier transform on `(i : ι) → ZMod (M i)` via `AddChar.dft`. -/
noncomputable def piVarDFT (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℂ) (m : (i : ι) → ZMod (M i)) : ℂ :=
  AddChar.dft f (piVarAddChar M m)

/-- Multi-axis inverse discrete Fourier transform on `(i : ι) → ZMod (M i)` via
`AddChar.dftInv` and `ZMod.piVarAddCharEquiv`. -/
noncomputable def piVarIDFT (M : ι → ℕ) [∀ i, NeZero (M i)]
    (g : ((i : ι) → ZMod (M i)) → ℂ) (x : (i : ι) → ZMod (M i)) : ℂ :=
  AddChar.dftInv (fun χ ↦ g ((piVarAddCharEquiv ι M).symm χ)) x

/-- Function-level definitional formula for `ZMod.piVarDFT`. -/
theorem piVarDFT_def (M : ι → ℕ) [∀ i, NeZero (M i)] (f : ((i : ι) → ZMod (M i)) → ℂ) :
    piVarDFT M f = fun m ↦ AddChar.dft f (piVarAddChar M m) := by rfl

/-- Pointwise evaluation formula for `ZMod.piVarDFT`. -/
@[simp, grind =] theorem piVarDFT_apply (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℂ) (m : (i : ι) → ZMod (M i)) :
    piVarDFT M f m = ∑ s : (i : ι) → ZMod (M i), star (piVarAddChar M m s) * f s := by
  change AddChar.dft f (piVarAddChar M m) = _
  rw [AddChar.dft_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, star_piVarAddChar, piVarAddChar_apply, piVarAddChar_apply]
  exact congrArg (· * f s) (Finset.prod_congr rfl fun i _ ↦ by
    simp only [Pi.neg_apply, mul_neg, neg_mul])

/-- Pointwise evaluation of `ZMod.piVarDFT` in terms of `ZMod.stdAddChar`. -/
theorem piVarDFT_apply_stdAddChar (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℂ) (m : (i : ι) → ZMod (M i)) :
    piVarDFT M f m =
      ∑ s : (i : ι) → ZMod (M i), (∏ i : ι, ZMod.stdAddChar (-(m i * s i))) * f s := by
  rw [piVarDFT_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_piVarAddChar, piVarAddChar_apply]
  exact congrArg (· * f s) (Finset.prod_congr rfl fun i _ ↦ by rw [Pi.neg_apply, neg_mul])

/-- Function-level definitional formula for `ZMod.piVarIDFT`. -/
theorem piVarIDFT_def (M : ι → ℕ) [∀ i, NeZero (M i)] (g : ((i : ι) → ZMod (M i)) → ℂ) :
    piVarIDFT M g = AddChar.dftInv (fun χ ↦ g ((piVarAddCharEquiv ι M).symm χ)) := by rfl

/-- Explicit character-sum evaluation formula for `ZMod.piVarIDFT`. -/
@[simp, grind =] theorem piVarIDFT_apply_sum (M : ι → ℕ) [∀ i, NeZero (M i)]
    (g : ((i : ι) → ZMod (M i)) → ℂ) (x : (i : ι) → ZMod (M i)) :
    piVarIDFT M g x =
      (∏ i : ι, (M i : ℂ))⁻¹ * ∑ l : (i : ι) → ZMod (M i), g l * piVarAddChar M x l := by
  rw [piVarIDFT_def, AddChar.dftInv_apply, smul_eq_mul, Fintype.card_pi]
  simp_rw [ZMod.card, Nat.cast_prod]
  congr 1
  refine (Fintype.sum_equiv (piVarAddCharEquiv ι M).toEquiv _ _ fun l ↦ ?_).symm
  change g l * piVarAddChar M x l =
    (piVarAddCharEquiv ι M l) x • g ((piVarAddCharEquiv ι M).symm (piVarAddCharEquiv ι M l))
  rw [piVarAddCharEquiv_apply, piVarAddCharEquiv_symm_piVarAddChar, smul_eq_mul, mul_comm,
    piVarAddChar_symm]

/-- The multi-axis DFT of the zero function vanishes. -/
@[simp] theorem piVarDFT_zero (M : ι → ℕ) [∀ i, NeZero (M i)] : piVarDFT M 0 = 0 := by
  ext m; simp

/-- Additivity of `ZMod.piVarDFT`. -/
theorem piVarDFT_add (M : ι → ℕ) [∀ i, NeZero (M i)] (f g : ((i : ι) → ZMod (M i)) → ℂ) :
    piVarDFT M (f + g) = piVarDFT M f + piVarDFT M g := by
  ext m; change AddChar.dft (f + g) (piVarAddChar M m) =
    AddChar.dft f (piVarAddChar M m) + AddChar.dft g (piVarAddChar M m)
  rw [AddChar.dft_add, Pi.add_apply]

/-- Complex scalar homogeneity of `ZMod.piVarDFT`. -/
theorem piVarDFT_smul (M : ι → ℕ) [∀ i, NeZero (M i)] (c : ℂ)
    (f : ((i : ι) → ZMod (M i)) → ℂ) : piVarDFT M (c • f) = c • piVarDFT M f := by
  ext m; change AddChar.dft (c • f) (piVarAddChar M m) = c • AddChar.dft f (piVarAddChar M m)
  rw [AddChar.dft_smul, Pi.smul_apply]

/-- The inverse multi-axis DFT of the zero function vanishes. -/
@[simp] theorem piVarIDFT_zero (M : ι → ℕ) [∀ i, NeZero (M i)] : piVarIDFT M 0 = 0 := by
  ext x; simp

/-- Additivity of `ZMod.piVarIDFT`. -/
theorem piVarIDFT_add (M : ι → ℕ) [∀ i, NeZero (M i)] (g₁ g₂ : ((i : ι) → ZMod (M i)) → ℂ) :
    piVarIDFT M (g₁ + g₂) = piVarIDFT M g₁ + piVarIDFT M g₂ := by
  ext x; simp only [Pi.add_apply, piVarIDFT_apply_sum, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `ZMod.piVarIDFT`. -/
theorem piVarIDFT_smul (M : ι → ℕ) [∀ i, NeZero (M i)] (c : ℂ)
    (g : ((i : ι) → ZMod (M i)) → ℂ) : piVarIDFT M (c • g) = c • piVarIDFT M g := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, piVarIDFT_apply_sum, mul_assoc, ← Finset.mul_sum]
  ring

/-- Exact left Fourier inversion on the product torus: `piVarIDFT M (piVarDFT M f) = f`. -/
@[simp] theorem piVarIDFT_piVarDFT (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℂ) : piVarIDFT M (piVarDFT M f) = f := by
  ext x; rw [piVarIDFT_def]
  have hfun : (fun χ : AddChar ((i : ι) → ZMod (M i)) ℂ ↦
      piVarDFT M f ((piVarAddCharEquiv ι M).symm χ)) = AddChar.dft f := by
    ext χ; change AddChar.dft f (piVarAddChar M ((piVarAddCharEquiv ι M).symm χ)) = _
    rw [piVarAddChar_piVarAddCharEquiv_symm]
  rw [hfun, AddChar.dftInv_dft_apply]

/-- Exact right Fourier inversion on the product torus: `piVarDFT M (piVarIDFT M g) = g`. -/
@[simp] theorem piVarDFT_piVarIDFT (M : ι → ℕ) [∀ i, NeZero (M i)]
    (g : ((i : ι) → ZMod (M i)) → ℂ) : piVarDFT M (piVarIDFT M g) = g := by
  ext m
  change AddChar.dft (AddChar.dftInv (fun χ ↦ g ((piVarAddCharEquiv ι M).symm χ)))
    (piVarAddChar M m) = g m
  rw [AddChar.dft_dftInv_apply, piVarAddCharEquiv_symm_piVarAddChar]

/-- The multi-axis discrete Fourier transform bundled as a $\mathbb{C}$-linear equivalence with
explicit inverse `ZMod.piVarIDFT M`. -/
noncomputable def piVarDFTLinearEquiv (M : ι → ℕ) [∀ i, NeZero (M i)] :
    (((i : ι) → ZMod (M i)) → ℂ) ≃ₗ[ℂ] (((i : ι) → ZMod (M i)) → ℂ) where
  toFun := piVarDFT M
  map_add' := piVarDFT_add M
  map_smul' := piVarDFT_smul M
  invFun := piVarIDFT M
  left_inv := piVarIDFT_piVarDFT M
  right_inv := piVarDFT_piVarIDFT M

/-- Function-level definitional formula for `ZMod.piVarDFTLinearEquiv`. -/
theorem piVarDFTLinearEquiv_def (M : ι → ℕ) [∀ i, NeZero (M i)] :
    (piVarDFTLinearEquiv M :
      (((i : ι) → ZMod (M i)) → ℂ) → (((i : ι) → ZMod (M i)) → ℂ)) = piVarDFT M := by rfl

/-- Forward evaluation of `ZMod.piVarDFTLinearEquiv` agrees with `ZMod.piVarDFT`. -/
@[simp, grind =] theorem piVarDFTLinearEquiv_apply (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℂ) : piVarDFTLinearEquiv M f = piVarDFT M f := by rfl

/-- Inverse evaluation of `ZMod.piVarDFTLinearEquiv` agrees with `ZMod.piVarIDFT`. -/
@[simp, grind =] theorem piVarDFTLinearEquiv_symm_apply (M : ι → ℕ) [∀ i, NeZero (M i)]
    (g : ((i : ι) → ZMod (M i)) → ℂ) : (piVarDFTLinearEquiv M).symm g = piVarIDFT M g := by rfl

/-- Sesquilinear Plancherel–Parseval identity on `EuclideanSpace ℂ ((i : ι) → ZMod (M i))`. -/
theorem inner_piVarDFT_eq (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f g : EuclideanSpace ℂ ((i : ι) → ZMod (M i))) :
    inner ℂ (WithLp.toLp 2 (piVarDFT M (⇑g))) (WithLp.toLp 2 (piVarDFT M (⇑f))) =
      (∏ i : ι, (M i : ℂ)) * inner ℂ g f := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsum : ∑ m : (i : ι) → ZMod (M i),
        ⟪WithLp.toLp 2 (piVarDFT M (⇑g)) m, WithLp.toLp 2 (piVarDFT M (⇑f)) m⟫_ℂ =
      ∑ χ : AddChar ((i : ι) → ZMod (M i)) ℂ, ⟪AddChar.dft (⇑g) χ, AddChar.dft (⇑f) χ⟫_ℂ :=
    Fintype.sum_equiv (piVarAddCharEquiv ι M).toEquiv _ _ fun _ ↦ rfl
  rw [hsum, AddChar.sum_inner_dft_eq (⇑g) (⇑f), Fintype.card_pi]; simp_rw [ZMod.card, Nat.cast_prod]

/-- Norm-square Plancherel identity on `EuclideanSpace ℂ ((i : ι) → ZMod (M i))`. -/
theorem sum_norm_piVarDFT_sq_eq (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : EuclideanSpace ℂ ((i : ι) → ZMod (M i))) :
    ∑ m : (i : ι) → ZMod (M i), ‖piVarDFT M (⇑f) m‖ ^ 2 = (∏ i : ι, (M i : ℝ)) * ‖f‖ ^ 2 := by
  have hsum : ∑ m : (i : ι) → ZMod (M i), ‖piVarDFT M (⇑f) m‖ ^ 2 =
      ∑ χ : AddChar ((i : ι) → ZMod (M i)) ℂ, ‖AddChar.dft (⇑f) χ‖ ^ 2 :=
    Fintype.sum_equiv (piVarAddCharEquiv ι M).toEquiv _ _ fun _ ↦ rfl
  rw [hsum, AddChar.sum_norm_dft_sq_eq (⇑f), EuclideanSpace.norm_sq_eq f, Fintype.card_pi]
  simp_rw [ZMod.card, Nat.cast_prod]

/-- Pointwise convolution theorem for `ZMod.piVarDFT`. -/
theorem piVarDFT_discreteConv_apply (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f g : ((i : ι) → ZMod (M i)) → ℂ) (m : (i : ι) → ZMod (M i)) :
    piVarDFT M (AddChar.discreteConv f g) m = piVarDFT M f m * piVarDFT M g m :=
  AddChar.dft_discreteConv_apply f g (piVarAddChar M m)

/-- Function-level convolution theorem for `ZMod.piVarDFT`. -/
@[simp] theorem piVarDFT_discreteConv (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f g : ((i : ι) → ZMod (M i)) → ℂ) :
    piVarDFT M (AddChar.discreteConv f g) = piVarDFT M f * piVarDFT M g :=
  funext (piVarDFT_discreteConv_apply M f g)

/-- Inverse-transform convolution formula:
`piVarIDFT M (piVarDFT M f * piVarDFT M g) = AddChar.discreteConv f g`. -/
theorem piVarIDFT_piVarDFT_mul (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f g : ((i : ι) → ZMod (M i)) → ℂ) :
    piVarIDFT M (piVarDFT M f * piVarDFT M g) = AddChar.discreteConv f g := by
  rw [← piVarDFT_discreteConv, piVarIDFT_piVarDFT]

/-- Conjugate symmetry of `ZMod.piVarDFT` for real-valued product-torus signals. -/
theorem piVarDFT_ofReal_neg (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℝ) (m : (i : ι) → ZMod (M i)) :
    piVarDFT M (fun s ↦ (f s : ℂ)) (-m) = star (piVarDFT M (fun s ↦ (f s : ℂ)) m) := by
  rw [piVarDFT_apply, piVarDFT_apply, star_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_mul', star_star, star_piVarAddChar, neg_neg, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- For an even real-valued signal, `ZMod.piVarDFT` equals its own complex conjugate. -/
theorem piVarDFT_ofReal_eq_star_of_even (M : ι → ℕ) [∀ i, NeZero (M i)]
    {f : ((i : ι) → ZMod (M i)) → ℝ} (hf : Function.Even f) (m : (i : ι) → ZMod (M i)) :
    piVarDFT M (fun s ↦ (f s : ℂ)) m = star (piVarDFT M (fun s ↦ (f s : ℂ)) m) := by
  rw [← piVarDFT_ofReal_neg, piVarDFT_apply, piVarDFT_apply]
  refine Fintype.sum_equiv (Equiv.neg ((i : ι) → ZMod (M i))) _ _ fun s ↦ ?_
  rw [Equiv.neg_apply, hf s, star_piVarAddChar, star_piVarAddChar, neg_neg,
    piVarAddChar_apply, piVarAddChar_apply]
  exact congrArg (· * (f s : ℂ)) (Finset.prod_congr rfl fun i _ ↦ by
    simp only [Pi.neg_apply, mul_neg, neg_mul])

/-- For an even real-valued signal, every Fourier mode under `ZMod.piVarDFT` has zero imaginary
part. -/
theorem piVarDFT_ofReal_im_eq_zero_of_even (M : ι → ℕ) [∀ i, NeZero (M i)]
    {f : ((i : ι) → ZMod (M i)) → ℝ} (hf : Function.Even f) (m : (i : ι) → ZMod (M i)) :
    (piVarDFT M (fun s ↦ (f s : ℂ)) m).im = 0 := by
  have him := congrArg Complex.im (piVarDFT_ofReal_eq_star_of_even M hf m)
  rw [Complex.star_def, Complex.conj_im] at him; linarith

/-- For an even real-valued signal, `ZMod.piVarDFT` equals the complex cast of its real part. -/
theorem piVarDFT_ofReal_eq_ofReal_re_of_even (M : ι → ℕ) [∀ i, NeZero (M i)]
    {f : ((i : ι) → ZMod (M i)) → ℝ} (hf : Function.Even f) (m : (i : ι) → ZMod (M i)) :
    piVarDFT M (fun s ↦ (f s : ℂ)) m = ((piVarDFT M (fun s ↦ (f s : ℂ)) m).re : ℂ) :=
  Complex.ext rfl (piVarDFT_ofReal_im_eq_zero_of_even M hf m)

end MultiAxisDFT

/-! ### Separable Axis-by-Axis 1D Transform Factorization -/

section AxisTransform

variable {ι : Type*} [DecidableEq ι]

/-- Apply a one-dimensional transform `T` along axis `k : ι`, holding coordinates `i ≠ k` fixed. -/
def axisTransform (M : ι → ℕ) (k : ι) (T : (ZMod (M k) → ℂ) → (ZMod (M k) → ℂ))
    (f : ((i : ι) → ZMod (M i)) → ℂ) (x : (i : ι) → ZMod (M i)) : ℂ :=
  T (fun s ↦ f (Function.update x k s)) (x k)

/-- Function-level definitional formula for `ZMod.axisTransform`. -/
theorem axisTransform_def (M : ι → ℕ) (k : ι)
    (T : (ZMod (M k) → ℂ) → (ZMod (M k) → ℂ)) (f : ((i : ι) → ZMod (M i)) → ℂ) :
    axisTransform M k T f = fun x ↦ T (fun s ↦ f (Function.update x k s)) (x k) := by rfl

/-- Pointwise evaluation formula for `ZMod.axisTransform`. -/
@[simp, grind =] theorem axisTransform_apply (M : ι → ℕ) (k : ι)
    (T : (ZMod (M k) → ℂ) → (ZMod (M k) → ℂ)) (f : ((i : ι) → ZMod (M i)) → ℂ)
    (x : (i : ι) → ZMod (M i)) :
    axisTransform M k T f x = T (fun s ↦ f (Function.update x k s)) (x k) := by rfl

/-- One-dimensional discrete Fourier transform along axis `k : ι`. -/
noncomputable def axisDFT (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι) :
    (((i : ι) → ZMod (M i)) → ℂ) → (((i : ι) → ZMod (M i)) → ℂ) :=
  axisTransform M k ZMod.dft

/-- Function-level definitional formula for `ZMod.axisDFT`. -/
theorem axisDFT_def (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι) :
    axisDFT M k = axisTransform M k ZMod.dft := by rfl

/-- Pointwise evaluation formula for `ZMod.axisDFT`. -/
@[simp, grind =] theorem axisDFT_apply (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι)
    (f : ((i : ι) → ZMod (M i)) → ℂ) (x : (i : ι) → ZMod (M i)) :
    axisDFT M k f x = 𝓕 (fun s ↦ f (Function.update x k s)) (x k) := by rfl

/-- One-dimensional inverse discrete Fourier transform along axis `k : ι`. -/
noncomputable def axisIDFT (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι) :
    (((i : ι) → ZMod (M i)) → ℂ) → (((i : ι) → ZMod (M i)) → ℂ) :=
  axisTransform M k ZMod.dft.symm

/-- Function-level definitional formula for `ZMod.axisIDFT`. -/
theorem axisIDFT_def (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι) :
    axisIDFT M k = axisTransform M k ZMod.dft.symm := by rfl

/-- Pointwise evaluation formula for `ZMod.axisIDFT`. -/
@[simp, grind =] theorem axisIDFT_apply (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι)
    (g : ((i : ι) → ZMod (M i)) → ℂ) (x : (i : ι) → ZMod (M i)) :
    axisIDFT M k g x = 𝓕⁻ (fun s ↦ g (Function.update x k s)) (x k) := by rfl

/-- Left inverse along a single axis: `axisIDFT M k (axisDFT M k f) = f`. -/
@[simp] theorem axisIDFT_axisDFT (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι)
    (f : ((i : ι) → ZMod (M i)) → ℂ) : axisIDFT M k (axisDFT M k f) = f := by
  ext x; rw [axisIDFT_apply]
  rw [show (fun s : ZMod (M k) ↦ axisDFT M k f (Function.update x k s)) =
      𝓕 (fun t ↦ f (Function.update x k t)) from funext fun s ↦ by
        rw [axisDFT_apply, Function.update_self]
        exact congrArg (𝓕 · s) (funext fun t ↦ by rw [Function.update_idem])]
  simpa only [Function.update_eq_self] using
    congrFun (ZMod.dft.symm_apply_apply (fun t ↦ f (Function.update x k t))) (x k)

/-- Right inverse along a single axis: `axisDFT M k (axisIDFT M k g) = g`. -/
@[simp] theorem axisDFT_axisIDFT (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι)
    (g : ((i : ι) → ZMod (M i)) → ℂ) : axisDFT M k (axisIDFT M k g) = g := by
  ext x; rw [axisDFT_apply]
  rw [show (fun s : ZMod (M k) ↦ axisIDFT M k g (Function.update x k s)) =
      𝓕⁻ (fun t ↦ g (Function.update x k t)) from funext fun s ↦ by
        rw [axisIDFT_apply, Function.update_self]
        exact congrArg (𝓕⁻ · s) (funext fun t ↦ by rw [Function.update_idem])]
  simpa only [Function.update_eq_self] using
    congrFun (ZMod.dft.apply_symm_apply (fun t ↦ g (Function.update x k t))) (x k)

/-- Commutativity of 1D axis DFTs along axes `j` and `k`. -/
theorem axisDFT_comm (M : ι → ℕ) [∀ i, NeZero (M i)] (j k : ι)
    (f : ((i : ι) → ZMod (M i)) → ℂ) :
    axisDFT M j (axisDFT M k f) = axisDFT M k (axisDFT M j f) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  ext x; simp only [axisDFT_apply, dft_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Function.update_of_ne (Ne.symm hjk), Function.update_of_ne hjk, Function.update_comm hjk]
  ring

/-- Commutativity of 1D axis IDFTs along axes `j` and `k`. -/
theorem axisIDFT_comm (M : ι → ℕ) [∀ i, NeZero (M i)] (j k : ι)
    (g : ((i : ι) → ZMod (M i)) → ℂ) :
    axisIDFT M j (axisIDFT M k g) = axisIDFT M k (axisIDFT M j g) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  ext x; simp only [axisIDFT_apply, invDFT_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Function.update_of_ne (Ne.symm hjk), Function.update_of_ne hjk, Function.update_comm hjk]
  ring

private lemma forall_not_mem_update_iff {M : ι → ℕ} {l : List ι} {a : ι} (ha : a ∉ l)
    (x u : (i : ι) → ZMod (M i)) (s : ZMod (M a)) :
    (∀ i, i ∉ l → u i = Function.update x a s i) ↔
      (∀ i, i ∉ l ++ [a] → u i = x i) ∧ u a = s := by
  simp only [List.mem_append, List.mem_singleton, not_or]
  constructor
  · intro h; refine ⟨fun i ⟨hil, hia⟩ ↦ ?_, by simpa using h a ha⟩
    rw [h i hil, Function.update_of_ne hia]
  · rintro ⟨hrest, hua⟩ i hil
    by_cases hia : i = a
    · subst hia; simp [hua]
    · rw [Function.update_of_ne hia]; exact hrest i ⟨hil, hia⟩

private lemma foldl_axisDFT_of_nodup [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : ι) → ZMod (M i)) → ℂ) {l : List ι} (hl : l.Nodup) (x : (i : ι) → ZMod (M i)) :
    l.foldl (fun acc k ↦ axisDFT M k acc) f x =
      ∑ u ∈ Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦ ∀ i, i ∉ l → u i = x i),
        (∏ k ∈ l.toFinset, stdAddChar (-(u k * x k))) * f u := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    simp only [List.foldl_nil, List.toFinset_nil, Finset.prod_empty, one_mul]
    rw [show Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦ ∀ i, i ∉ [] → u i = x i) = {x}
      by ext u; simp [funext_iff], Finset.sum_singleton]
  | append_singleton l a ih =>
    rw [List.nodup_append] at hl; rcases hl with ⟨hl_nodup, _, hdisj⟩
    have ha_not_mem : a ∉ l := fun ha ↦ hdisj a ha a (List.mem_singleton_self a) rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, axisDFT_apply, dft_apply]
    have hstep (s : ZMod (M a)) :
        stdAddChar (-(s * x a)) •
            l.foldl (fun acc k ↦ axisDFT M k acc) f (Function.update x a s) =
          stdAddChar (-(s * x a)) *
            ∑ u ∈ (Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦
                ∀ i, i ∉ l ++ [a] → u i = x i)).filter (fun u ↦ u a = s),
              (∏ k ∈ l.toFinset, stdAddChar (-(u k * x k))) * f u := by
      rw [smul_eq_mul, ih hl_nodup (Function.update x a s),
        show Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦
            ∀ i, i ∉ l → u i = Function.update x a s i) =
          (Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦
            ∀ i, i ∉ l ++ [a] → u i = x i)).filter (fun u ↦ u a = s) by
          ext u; simp [forall_not_mem_update_iff ha_not_mem]]
      refine congrArg (stdAddChar (-(s * x a)) * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
      refine congrArg (· * f u) (Finset.prod_congr rfl fun k hk ↦ ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem (List.mem_toFinset.mp hk) ha_not_mem)]
    simp_rw [hstep, Finset.mul_sum]
    let S : Finset ((i : ι) → ZMod (M i)) :=
      Finset.univ.filter (fun u ↦ ∀ i, i ∉ l ++ [a] → u i = x i)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := fun u ↦ u a)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u ↦ (∏ k ∈ (l ++ [a]).toFinset, stdAddChar (-(u k * x k))) * f u)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    rw [show (l ++ [a]).toFinset = insert a l.toFinset by ext k; simp,
      Finset.prod_insert (by simpa [List.mem_toFinset] using ha_not_mem),
      (Finset.mem_filter.mp hu).2, mul_assoc]

private lemma foldl_axisIDFT_of_nodup [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (g : ((i : ι) → ZMod (M i)) → ℂ) {l : List ι} (hl : l.Nodup) (x : (i : ι) → ZMod (M i)) :
    l.foldl (fun acc k ↦ axisIDFT M k acc) g x =
      (∏ k ∈ l.toFinset, (M k : ℂ))⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦ ∀ i, i ∉ l → u i = x i),
          g u * (∏ k ∈ l.toFinset, stdAddChar (x k * u k)) := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    simp only [List.foldl_nil, List.toFinset_nil, Finset.prod_empty, inv_one, one_mul, mul_one]
    rw [show Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦ ∀ i, i ∉ [] → u i = x i) = {x}
      by ext u; simp [funext_iff], Finset.sum_singleton]
  | append_singleton l a ih =>
    rw [List.nodup_append] at hl; rcases hl with ⟨hl_nodup, _, hdisj⟩
    have ha_not_mem : a ∉ l := fun ha ↦ hdisj a ha a (List.mem_singleton_self a) rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, axisIDFT_apply, invDFT_apply,
      smul_eq_mul]
    have hstep (s : ZMod (M a)) :
        stdAddChar (s * x a) •
            l.foldl (fun acc k ↦ axisIDFT M k acc) g (Function.update x a s) =
          (∏ k ∈ l.toFinset, (M k : ℂ))⁻¹ *
            ∑ u ∈ (Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦
                ∀ i, i ∉ l ++ [a] → u i = x i)).filter (fun u ↦ u a = s),
              stdAddChar (s * x a) * (g u * (∏ k ∈ l.toFinset, stdAddChar (x k * u k))) := by
      rw [smul_eq_mul, ih hl_nodup (Function.update x a s),
        show Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦
            ∀ i, i ∉ l → u i = Function.update x a s i) =
          (Finset.univ.filter (fun u : (i : ι) → ZMod (M i) ↦
            ∀ i, i ∉ l ++ [a] → u i = x i)).filter (fun u ↦ u a = s) by
          ext u; simp [forall_not_mem_update_iff ha_not_mem],
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hprod : ∏ k ∈ l.toFinset, stdAddChar (Function.update x a s k * u k) =
          ∏ k ∈ l.toFinset, stdAddChar (x k * u k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem (List.mem_toFinset.mp hk) ha_not_mem)]
      rw [hprod]; ring
    simp_rw [hstep, ← Finset.mul_sum]
    have htoFinset : (l ++ [a]).toFinset = insert a l.toFinset := by ext k; simp
    have ha_notin : a ∉ l.toFinset := by simpa [List.mem_toFinset] using ha_not_mem
    rw [← mul_assoc, show (M a : ℂ)⁻¹ * (∏ k ∈ l.toFinset, (M k : ℂ))⁻¹ =
        (∏ k ∈ (l ++ [a]).toFinset, (M k : ℂ))⁻¹ by
      rw [htoFinset, Finset.prod_insert ha_notin, mul_inv]]
    congr 1; simp_rw [Finset.mul_sum]
    let S : Finset ((i : ι) → ZMod (M i)) :=
      Finset.univ.filter (fun u ↦ ∀ i, i ∉ l ++ [a] → u i = x i)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := fun u ↦ u a)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u ↦ g u * (∏ k ∈ (l ++ [a]).toFinset, stdAddChar (x k * u k)))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    rw [htoFinset, Finset.prod_insert ha_notin, (Finset.mem_filter.mp hu).2, mul_comm s (x a)]; ring

private lemma filter_finRange_eq_univ {d : ℕ} (M : Fin d → ℕ) [∀ i, NeZero (M i)]
    (x : (i : Fin d) → ZMod (M i))
    (dP : DecidablePred (fun u : (i : Fin d) → ZMod (M i) ↦
      ∀ i, i ∉ List.finRange d → u i = x i)) :
    @Finset.filter _ _ dP Finset.univ = Finset.univ := by ext u; simp

/-- Sequential axis-by-axis 1D DFT along `List.finRange d` coincides with `ZMod.piVarDFT M`. -/
theorem foldl_axisDFT_eq_piVarDFT {d : ℕ} (M : Fin d → ℕ) [∀ i, NeZero (M i)]
    (f : ((i : Fin d) → ZMod (M i)) → ℂ) :
    (List.finRange d).foldl (fun acc k ↦ axisDFT M k acc) f = piVarDFT M f := by
  ext x
  rw [foldl_axisDFT_of_nodup M f (List.nodup_finRange d) x, piVarDFT_apply_stdAddChar,
    filter_finRange_eq_univ, show (List.finRange d).toFinset = Finset.univ by ext k; simp]
  exact Finset.sum_congr rfl fun u _ ↦
    congrArg (· * f u) (Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm])

/-- Sequential axis-by-axis 1D IDFT along `List.finRange d` coincides with
`ZMod.piVarIDFT M`. -/
theorem foldl_axisIDFT_eq_piVarIDFT {d : ℕ} (M : Fin d → ℕ) [∀ i, NeZero (M i)]
    (g : ((i : Fin d) → ZMod (M i)) → ℂ) :
    (List.finRange d).foldl (fun acc k ↦ axisIDFT M k acc) g = piVarIDFT M g := by
  ext x
  rw [foldl_axisIDFT_of_nodup M g (List.nodup_finRange d) x, piVarIDFT_apply_sum,
    filter_finRange_eq_univ, show (List.finRange d).toFinset = Finset.univ by ext k; simp]
  congr 1

/-- Generalized axis-transform factorization for the forward DFT: any family `T k` agreeing with
`ZMod.dft` factors `ZMod.piVarDFT M` via `List.finRange d`. -/
theorem foldl_axisTransform_eq_piVarDFT {d : ℕ} (M : Fin d → ℕ) [∀ i, NeZero (M i)]
    (T : ∀ k : Fin d, (ZMod (M k) → ℂ) → (ZMod (M k) → ℂ))
    (hT : ∀ (k : Fin d) (g : ZMod (M k) → ℂ), T k g = 𝓕 g)
    (f : ((i : Fin d) → ZMod (M i)) → ℂ) :
    (List.finRange d).foldl (fun acc k ↦ axisTransform M k (T k) acc) f = piVarDFT M f := by
  rw [show (fun acc (k : Fin d) ↦ axisTransform M k (T k) acc) =
      (fun acc (k : Fin d) ↦ axisDFT M k acc) from
        funext fun acc ↦ funext fun k ↦ funext fun x ↦ by
          rw [axisTransform_apply, hT, axisDFT_apply],
    foldl_axisDFT_eq_piVarDFT]

/-- Generalized axis-transform factorization for the inverse DFT: any family `T k` agreeing with
`ZMod.dft.symm` factors `ZMod.piVarIDFT M` via `List.finRange d`. -/
theorem foldl_axisTransform_eq_piVarIDFT {d : ℕ} (M : Fin d → ℕ) [∀ i, NeZero (M i)]
    (T : ∀ k : Fin d, (ZMod (M k) → ℂ) → (ZMod (M k) → ℂ))
    (hT : ∀ (k : Fin d) (g : ZMod (M k) → ℂ), T k g = 𝓕⁻ g)
    (g : ((i : Fin d) → ZMod (M i)) → ℂ) :
    (List.finRange d).foldl (fun acc k ↦ axisTransform M k (T k) acc) g = piVarIDFT M g := by
  rw [show (fun acc (k : Fin d) ↦ axisTransform M k (T k) acc) =
      (fun acc (k : Fin d) ↦ axisIDFT M k acc) from
        funext fun acc ↦ funext fun k ↦ funext fun x ↦ by
          rw [axisTransform_apply, hT, axisIDFT_apply],
    foldl_axisIDFT_eq_piVarIDFT]

end AxisTransform

end ZMod

/-! ### Multilevel Circulant Operators -/

namespace Matrix

section MultiCirculant

/-- The multilevel circulant matrix on `(i : ι) → ZMod (M i)` generated by kernel `a`, with
`(x, y)`-entry `a (x - y)`. -/
def multiCirculant {ι R : Type*} (M : ι → ℕ) (a : ((i : ι) → ZMod (M i)) → R) :
    Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R := Matrix.circulant a

/-- Definitional formula for `Matrix.multiCirculant`. -/
theorem multiCirculant_def {ι R : Type*} (M : ι → ℕ) (a : ((i : ι) → ZMod (M i)) → R) :
    multiCirculant M a = Matrix.circulant a := by rfl

/-- Pointwise evaluation formula for `Matrix.multiCirculant`. -/
@[simp, grind =] theorem multiCirculant_apply {ι R : Type*} (M : ι → ℕ)
    (a : ((i : ι) → ZMod (M i)) → R) (x y : (i : ι) → ZMod (M i)) :
    multiCirculant M a x y = a (x - y) := by rfl

/-- Matrix-vector multiplication by `Matrix.multiCirculant M a` equals discrete convolution. -/
theorem multiCirculant_mulVec_eq_discreteConv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (a x : ((i : ι) → ZMod (M i)) → ℂ) :
    multiCirculant M a *ᵥ x = AddChar.discreteConv a x := by
  rw [AddChar.discreteConv_comm]; ext p
  simp only [mulVec, dotProduct, multiCirculant_apply, AddChar.discreteConv_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]

/-- Character eigenvector law: `ZMod.piVarAddChar M m` is an eigenvector of
`Matrix.multiCirculant M a` with eigenvalue `ZMod.piVarDFT M a m`. -/
theorem multiCirculant_mulVec_piVarAddChar {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (a : ((i : ι) → ZMod (M i)) → ℂ) (m : (i : ι) → ZMod (M i)) :
    multiCirculant M a *ᵥ (fun x ↦ ZMod.piVarAddChar M m x) =
      ZMod.piVarDFT M a m • (fun x ↦ ZMod.piVarAddChar M m x) := by
  ext p
  simp only [mulVec, dotProduct, multiCirculant_apply, Pi.smul_apply, smul_eq_mul,
    ZMod.piVarDFT_apply]
  rw [Finset.sum_mul]
  refine (Fintype.sum_equiv (Equiv.subLeft p) _ _ fun r ↦ ?_).symm
  rw [Equiv.subLeft_apply, sub_sub_cancel, ZMod.star_piVarAddChar, sub_eq_add_neg,
    AddChar.map_add_eq_mul, ZMod.piVarAddChar_neg_left, AddChar.neg_apply]
  ring

/-- Fourier diagonalization of multilevel circulant matrix-vector multiplication. -/
theorem multiCirculant_mulVec_eq_piVarIDFT {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (a x : ((i : ι) → ZMod (M i)) → ℂ) :
    multiCirculant M a *ᵥ x =
      ZMod.piVarIDFT M (fun m ↦ ZMod.piVarDFT M a m * ZMod.piVarDFT M x m) := by
  rw [multiCirculant_mulVec_eq_discreteConv]; exact (ZMod.piVarIDFT_piVarDFT_mul M a x).symm

end MultiCirculant

end Matrix

/-! ### Concrete Witnesses on the Anisotropic $2 \times 3$ Product Torus -/

namespace ZMod

section Witnesses

/-- Anisotropic two-axis modulus vector `![2, 3]` on `Fin 2`. -/
@[expose] def twoThreeMod : Fin 2 → ℕ := ![2, 3]

theorem twoThreeMod_def : twoThreeMod = ![2, 3] := by rfl

@[simp, grind =] theorem twoThreeMod_apply (i : Fin 2) : twoThreeMod i = ![2, 3] i := by rfl

/-- `NeZero` instance for every coordinate of `ZMod.twoThreeMod`. -/
instance instNeZeroTwoThreeMod (i : Fin 2) : NeZero (twoThreeMod i) := by
  fin_cases i <;> exact ⟨by decide⟩

private def twoThreePt (a : ZMod 2) (b : ZMod 3) : (i : Fin 2) → ZMod (twoThreeMod i) :=
  fun i ↦ match i with | 0 => a | 1 => b

/-- Even real-valued signal on `(i : Fin 2) → ZMod (twoThreeMod i)`: `5` at `0`, `2` at
`(1, 1)` and `(1, 2)`, and `0` elsewhere. -/
def evenWitnessTwoThree (x : (i : Fin 2) → ZMod (twoThreeMod i)) : ℝ :=
  if x 0 = 0 ∧ x 1 = 0 then 5 else if x 0 = 1 ∧ (x 1 = 1 ∨ x 1 = 2) then 2 else 0

theorem evenWitnessTwoThree_def :
    evenWitnessTwoThree = fun x : (i : Fin 2) → ZMod (twoThreeMod i) ↦
      if x 0 = 0 ∧ x 1 = 0 then 5 else if x 0 = 1 ∧ (x 1 = 1 ∨ x 1 = 2) then 2 else 0 := by rfl

@[simp, grind =] theorem evenWitnessTwoThree_apply (x : (i : Fin 2) → ZMod (twoThreeMod i)) :
    evenWitnessTwoThree x =
      if x 0 = 0 ∧ x 1 = 0 then 5 else if x 0 = 1 ∧ (x 1 = 1 ∨ x 1 = 2) then 2 else 0 := by rfl

/-- `ZMod.evenWitnessTwoThree` is an even function on the $2 \times 3$ product torus. -/
theorem evenWitnessTwoThree_even : Function.Even evenWitnessTwoThree := by
  intro x
  have hx0 : -(x 0) = x 0 := (by decide : ∀ a : ZMod 2, -a = a) (x 0)
  have hx1_0 : -(x 1) = 0 ↔ x 1 = 0 := neg_eq_zero
  have hx1_12 : (-(x 1) = 1 ∨ -(x 1) = 2) ↔ (x 1 = 1 ∨ x 1 = 2) :=
    (by decide : ∀ a : ZMod 3, (-a = 1 ∨ -a = 2) ↔ (a = 1 ∨ a = 2)) (x 1)
  simp only [evenWitnessTwoThree_apply, Pi.neg_apply, hx0, hx1_0, hx1_12]

/-- Every Fourier mode of `ZMod.evenWitnessTwoThree` under `ZMod.piVarDFT` has zero imaginary
part. -/
theorem piVarDFT_evenWitnessTwoThree_im (m : (i : Fin 2) → ZMod (twoThreeMod i)) :
    (piVarDFT twoThreeMod (fun s ↦ (evenWitnessTwoThree s : ℂ)) m).im = 0 :=
  piVarDFT_ofReal_im_eq_zero_of_even twoThreeMod evenWitnessTwoThree_even m

/-- Non-even real-valued indicator on `(i : Fin 2) → ZMod (twoThreeMod i)` supported at `(1, 1)`.
-/
def nonEvenWitnessTwoThree (x : (i : Fin 2) → ZMod (twoThreeMod i)) : ℝ :=
  if x 0 = 1 ∧ x 1 = 1 then 1 else 0

theorem nonEvenWitnessTwoThree_def : nonEvenWitnessTwoThree =
    fun x : (i : Fin 2) → ZMod (twoThreeMod i) ↦ if x 0 = 1 ∧ x 1 = 1 then 1 else 0 := by rfl

@[simp, grind =] theorem nonEvenWitnessTwoThree_apply (x : (i : Fin 2) → ZMod (twoThreeMod i)) :
    nonEvenWitnessTwoThree x = if x 0 = 1 ∧ x 1 = 1 then 1 else 0 := by rfl

/-- `ZMod.nonEvenWitnessTwoThree` is not even on the $2 \times 3$ product torus. -/
theorem not_even_nonEvenWitnessTwoThree : ¬ Function.Even nonEvenWitnessTwoThree := by
  intro hev
  have h1 : nonEvenWitnessTwoThree (twoThreePt 1 1) = 1 := by
    rw [nonEvenWitnessTwoThree_apply]; split_ifs with ha
    · rfl
    · exact absurd (by decide : twoThreePt 1 1 0 = 1 ∧ twoThreePt 1 1 1 = 1) ha
  have h0 : nonEvenWitnessTwoThree (-twoThreePt 1 1) = 0 := by
    rw [nonEvenWitnessTwoThree_apply]; split_ifs with ha
    · exact absurd ha (by decide)
    · rfl
  have h := hev (twoThreePt 1 1)
  rw [h0, h1] at h; norm_num at h

/-- At frequency `(0, 1)`, the `ZMod.piVarDFT` of `ZMod.nonEvenWitnessTwoThree` has nonzero
imaginary part ($-\sin(2\pi/3) < 0$). -/
theorem piVarDFT_nonEvenWitnessTwoThree_im_ne_zero :
    (piVarDFT twoThreeMod (fun s ↦ (nonEvenWitnessTwoThree s : ℂ))
      (fun i ↦ match i with | 0 => 0 | 1 => 1)).im ≠ 0 := by
  let s₁ := twoThreePt 1 1; let m₁ := twoThreePt 0 1
  have hs₁ : nonEvenWitnessTwoThree s₁ = 1 := by
    rw [nonEvenWitnessTwoThree_apply]; split_ifs with ha
    · rfl
    · exact absurd (by decide : s₁ 0 = 1 ∧ s₁ 1 = 1) ha
  rw [piVarDFT_apply_stdAddChar]
  have hsum : ∑ s : (i : Fin 2) → ZMod (twoThreeMod i),
      (∏ i : Fin 2, ZMod.stdAddChar (-(m₁ i * s i))) * (nonEvenWitnessTwoThree s : ℂ) =
      ZMod.stdAddChar (-1 : ZMod 3) := by
    rw [Finset.sum_eq_single s₁]
    · have h0 : -(m₁ 0 * s₁ 0) = 0 := by decide
      have h1 : -(m₁ 1 * s₁ 1) = -1 := by decide
      rw [hs₁, Fin.prod_univ_two, h0, h1, AddChar.map_zero_eq_one, one_mul, Complex.ofReal_one,
        mul_one]; rfl
    · intro s _ hs
      have hne : ¬ (s 0 = 1 ∧ s 1 = 1) := by
        rintro ⟨h0, h1⟩; apply hs; ext i; fin_cases i <;> [exact h0; exact h1]
      simp [nonEvenWitnessTwoThree_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ s₁) hmem
  change (∑ s : (i : Fin 2) → ZMod (twoThreeMod i),
    (∏ i : Fin 2, ZMod.stdAddChar (-(m₁ i * s i))) * (nonEvenWitnessTwoThree s : ℂ)).im ≠ 0
  rw [hsum, show ZMod.stdAddChar (-1 : ZMod 3) =
      Complex.exp (((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
      rw [show (-1 : ZMod 3) = ((-1 : ℤ) : ZMod 3) by rfl, ZMod.stdAddChar_coe]
      congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_im, show (-2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring,
    Real.sin_neg]
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

end Witnesses

end ZMod

namespace Matrix

section Witnesses

/-- Anisotropic $2 \times 3$ convolution kernel (`2` at `(0, 0)`, `-1` at `(1, 1)`). -/
def twoThreeKernel (s : (i : Fin 2) → ZMod (ZMod.twoThreeMod i)) : ℂ :=
  if s 0 = 0 ∧ s 1 = 0 then 2 else if s 0 = 1 ∧ s 1 = 1 then -1 else 0

theorem twoThreeKernel_def : twoThreeKernel = fun s : (i : Fin 2) → ZMod (ZMod.twoThreeMod i) ↦
    if s 0 = 0 ∧ s 1 = 0 then 2 else if s 0 = 1 ∧ s 1 = 1 then -1 else 0 := by rfl

@[simp, grind =] theorem twoThreeKernel_apply (s : (i : Fin 2) → ZMod (ZMod.twoThreeMod i)) :
    twoThreeKernel s =
      if s 0 = 0 ∧ s 1 = 0 then 2 else if s 0 = 1 ∧ s 1 = 1 then -1 else 0 := by rfl

/-- Anisotropic $2 \times 3$ input signal (`1` at `(0, 1)`, `3` at `(1, 0)`). -/
def twoThreeInput (s : (i : Fin 2) → ZMod (ZMod.twoThreeMod i)) : ℂ :=
  if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then 3 else 0

theorem twoThreeInput_def : twoThreeInput = fun s : (i : Fin 2) → ZMod (ZMod.twoThreeMod i) ↦
    if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then 3 else 0 := by rfl

@[simp, grind =] theorem twoThreeInput_apply (s : (i : Fin 2) → ZMod (ZMod.twoThreeMod i)) :
    twoThreeInput s =
      if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then 3 else 0 := by rfl

/-- Multilevel circulant matvec vs. DFT diagonalization witness on `Fin 2 → ZMod (![2, 3] i)`. -/
theorem multiCirculant_twoThree_witness :
    multiCirculant ZMod.twoThreeMod twoThreeKernel *ᵥ twoThreeInput =
      ZMod.piVarIDFT ZMod.twoThreeMod
        (fun m ↦ ZMod.piVarDFT ZMod.twoThreeMod twoThreeKernel m *
          ZMod.piVarDFT ZMod.twoThreeMod twoThreeInput m) :=
  multiCirculant_mulVec_eq_piVarIDFT ZMod.twoThreeMod twoThreeKernel twoThreeInput

private def pt23 (a : ZMod 2) (b : ZMod 3) : (i : Fin 2) → ZMod (ZMod.twoThreeMod i) :=
  fun i ↦ match i with | 0 => a | 1 => b

private lemma multiCirculant_twoThree_sum_eq (p : (i : Fin 2) → ZMod (ZMod.twoThreeMod i)) :
    (multiCirculant ZMod.twoThreeMod twoThreeKernel *ᵥ twoThreeInput) p =
      twoThreeKernel (p - pt23 0 1) * 1 + twoThreeKernel (p - pt23 1 0) * 3 := by
  let q₀₁ := pt23 0 1; let q₁₀ := pt23 1 0
  have hne : q₀₁ ≠ q₁₀ := fun heq ↦ (by decide : (0 : ZMod 2) ≠ 1) (congrFun heq 0)
  have h01 : twoThreeInput q₀₁ = 1 := by
    rw [twoThreeInput_apply]; split_ifs with h1
    · rfl
    all_goals exact absurd (by decide : q₀₁ 0 = 0 ∧ q₀₁ 1 = 1) h1
  have h10 : twoThreeInput q₁₀ = 3 := by
    rw [twoThreeInput_apply]
    split_ifs with h1 h2 <;>
      [exact absurd h1 (by decide); rfl; exact absurd (by decide : q₁₀ 0 = 1 ∧ q₁₀ 1 = 0) h2]
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({q₀₁, q₁₀} : Finset _))]
  · rw [Finset.sum_pair hne, multiCirculant_apply, multiCirculant_apply, h01, h10]
  · intro q _ hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    have hnot01 : ¬ (q 0 = 0 ∧ q 1 = 1) := by
      rintro ⟨h0, h1⟩; exact hq.1 (by ext i; fin_cases i <;> [exact h0; exact h1])
    have hnot10 : ¬ (q 0 = 1 ∧ q 1 = 0) := by
      rintro ⟨h0, h1⟩; exact hq.2 (by ext i; fin_cases i <;> [exact h0; exact h1])
    simp [twoThreeInput_apply, hnot01, hnot10]

/-- Explicit numerical verification of both the multilevel circulant matvec and its Fourier-side
IDFT evaluation at coordinates `(0, 1)` (`-1`) and `(1, 0)` (`6`). -/
theorem multiCirculant_twoThree_witness_eval :
    (multiCirculant ZMod.twoThreeMod twoThreeKernel *ᵥ twoThreeInput)
        (fun i ↦ match i with | 0 => 0 | 1 => 1) = -1 ∧
      ZMod.piVarIDFT ZMod.twoThreeMod
        (fun m ↦ ZMod.piVarDFT ZMod.twoThreeMod twoThreeKernel m *
          ZMod.piVarDFT ZMod.twoThreeMod twoThreeInput m)
        (fun i ↦ match i with | 0 => 0 | 1 => 1) = -1 ∧
      (multiCirculant ZMod.twoThreeMod twoThreeKernel *ᵥ twoThreeInput)
        (fun i ↦ match i with | 0 => 1 | 1 => 0) = 6 := by
  let p₀₁ := pt23 0 1; let p₁₀ := pt23 1 0
  have hk0 : twoThreeKernel (0 : (i : Fin 2) → ZMod (ZMod.twoThreeMod i)) = 2 := by
    simp [twoThreeKernel_apply]
  have hk11 : twoThreeKernel (pt23 1 1) = -1 := by
    rw [twoThreeKernel_apply]
    split_ifs with h1 h2 <;>
      [exact absurd h1 (by decide); rfl;
        exact absurd (by decide : pt23 1 1 0 = 1 ∧ pt23 1 1 1 = 1) h2]
  have hk12 : twoThreeKernel (pt23 1 2) = 0 := by
    rw [twoThreeKernel_apply]
    split_ifs with h1 h2 <;> [exact absurd h1 (by decide); exact absurd h2 (by decide); rfl]
  have h01 : (multiCirculant ZMod.twoThreeMod twoThreeKernel *ᵥ twoThreeInput) p₀₁ = -1 := by
    rw [multiCirculant_twoThree_sum_eq p₀₁, sub_self,
      show p₀₁ - pt23 1 0 = pt23 1 1 by ext i; fin_cases i <;> decide, hk0, hk11]; norm_num
  have h10 : (multiCirculant ZMod.twoThreeMod twoThreeKernel *ᵥ twoThreeInput) p₁₀ = 6 := by
    rw [multiCirculant_twoThree_sum_eq p₁₀,
      show p₁₀ - pt23 0 1 = pt23 1 2 by ext i; fin_cases i <;> decide, sub_self, hk12, hk0]
    norm_num
  exact ⟨h01, (congrFun multiCirculant_twoThree_witness p₀₁).symm.trans h01, h10⟩

end Witnesses

end Matrix
