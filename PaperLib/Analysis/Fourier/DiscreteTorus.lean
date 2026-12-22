module

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Multi-Dimensional Discrete Torus Fourier Analysis and Shift-Invariant Orthonormal Bases

On the finite discrete torus $(\mathbb{Z}/N\mathbb{Z})^\iota$ (for an arbitrary finite index type
$\iota$ and modulus $N \ge 1$), the standard additive character `ZMod.stdAddChar` pairs
$(\mathbb{Z}/N\mathbb{Z})^\iota$ with itself via $m \mapsto (s \mapsto e^{2\pi i (m \cdot s)/N})$,
identifying the Pontryagin dual `AddChar (ι → ZMod N) ℂ` canonically with `ι → ZMod N`. Building
on `PaperLib.Analysis.Fourier.FiniteAbelian`, `PaperLib.LinearAlgebra.Matrix.IntegerLattice`,
`ZMod.stdAddChar`, and `EuclideanSpace ℂ`, this module develops:

1. **Canonical additive characters and Pontryagin self-duality on `ι → ZMod N`**:
   `ZMod.piAddChar`, its explicit exponential formula `ZMod.piAddChar_eq_exp`, algebraic and
   unit-modulus identities, and the additive isomorphism `ZMod.piAddCharEquiv`.
2. **Multi-dimensional discrete torus DFT, IDFT, Plancherel, and translations**:
   `ZMod.piDFT`, `ZMod.piIDFT`, linearity and exact inversion (`ZMod.piIDFT_piDFT`,
   `ZMod.piDFT_piIDFT`), Plancherel–Parseval identities on `EuclideanSpace ℂ (ι → ZMod N)`
   (`ZMod.inner_piDFT_eq`, `ZMod.inner_eq_inv_mul_sum_piDFT`, `ZMod.sum_norm_piDFT_sq_eq`), and the
   unitary translation equivalences `ZMod.piTranslate` with their Fourier modulation law
   `ZMod.piDFT_piTranslate` and action on standard basis vectors.
3. **Canonical Fourier orthonormal basis and single-generator shift-invariant orthonormal bases**:
   `ZMod.piFourierBasis` (with its 2D specialization `ZMod.piFourierBasis_finTwo_apply`), the exact
   spectral characterization of shift-orthonormality
   (`ZMod.orthonormal_piTranslate_iff_norm_piDFT_sq_eq_one`,
   `ZMod.orthonormal_piTranslate_iff_norm_piDFT_eq_one`), the induced orthonormal basis
   `ZMod.singleGenOrthonormalBasis`, constant-modulus full-support consequences, and positive and
   negative witnesses on `Fin 2 → ZMod 2`.
4. **Modular subgroup Pontryagin annihilators and dual exponential orthonormal bases**:
   for scaled-inverse integer matrices $A B = N I$, character annihilation between
   `Matrix.modSubgroup N A` and `Matrix.modSubgroup N Bᵀ`, exact Pontryagin annihilator
   identification `Matrix.orthogonalAnnihilator_modSubgroup`, dual-transversal character
   orthogonality `Matrix.sum_piAddChar_dualTransversal`, and the dual exponential orthonormal basis
   `Matrix.dualExpOrthonormalBasis` on `EuclideanSpace ℂ Dstar`.

## Main declarations

* `ZMod.piAddChar`, `ZMod.piAddChar_eq_exp`, `ZMod.piAddCharEquiv`: canonical additive characters
  and Pontryagin self-duality on `ι → ZMod N`.
* `ZMod.piDFT`, `ZMod.piIDFT`, `ZMod.piIDFT_piDFT`, `ZMod.piDFT_piIDFT`, `ZMod.inner_piDFT_eq`,
  `ZMod.inner_eq_inv_mul_sum_piDFT`, `ZMod.sum_norm_piDFT_sq_eq`: multi-dimensional discrete torus
  Fourier transform, inversion, and Plancherel–Parseval identities.
* `ZMod.piTranslate`, `ZMod.piDFT_piTranslate`, `ZMod.piTranslate_basisFun`: unitary translation
  operators and Fourier modulation on `EuclideanSpace ℂ (ι → ZMod N)`.
* `ZMod.piFourierBasis`, `ZMod.piFourierBasis_apply`, `ZMod.piFourierBasis_finTwo_apply`,
  `ZMod.piFourierBasis_repr_apply`: canonical Fourier orthonormal basis of
  `EuclideanSpace ℂ (ι → ZMod N)`.
* `ZMod.orthonormal_piTranslate_iff_norm_piDFT_sq_eq_one`,
  `ZMod.orthonormal_piTranslate_iff_norm_piDFT_eq_one`, `ZMod.singleGenOrthonormalBasis`,
  `ZMod.norm_piDFT_piTranslate_eq_one_of_orthonormal`,
  `ZMod.support_piDFT_piTranslate_eq_univ_of_orthonormal`,
  `ZMod.orthonormal_piTranslate_basisFun_zero_finTwo_zmodTwo`,
  `ZMod.not_orthonormal_piTranslate_zero_finTwo_zmodTwo`: single-generator shift-invariant
  orthonormal basis characterization and witnesses on `Fin 2 → ZMod 2`.
* `Matrix.piAddChar_eq_one_of_mem_modSubgroup`, `Matrix.orthogonalAnnihilator_modSubgroup`,
  `Matrix.sum_piAddChar_dualTransversal`, `Matrix.dualExpOrthonormalBasis`: modular subgroup
  annihilator duality and dual exponential orthonormal basis.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace ZMod

/-! ### Canonical Additive Characters and Pontryagin Self-Duality on `ι → ZMod N` -/

section Characters

variable {ι : Type*} [Fintype ι]

/-- The canonical additive character on the discrete torus `ι → ZMod N` indexed by frequency
`m : ι → ZMod N`, mapping `s ↦ ZMod.stdAddChar (m ⬝ᵥ s)`. -/
noncomputable def piAddChar (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    AddChar (ι → ZMod N) ℂ where
  toFun s := ZMod.stdAddChar (m ⬝ᵥ s)
  map_zero_eq_one' := by simp
  map_add_eq_mul' s t := by rw [dotProduct_add, AddChar.map_add_eq_mul]

/-- Function-level definitional formula for `ZMod.piAddChar`. -/
theorem piAddChar_def (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    (piAddChar N m : (ι → ZMod N) → ℂ) = fun s ↦ ZMod.stdAddChar (m ⬝ᵥ s) := by rfl

/-- Pointwise evaluation formula for `ZMod.piAddChar`. -/
@[simp, grind =]
theorem piAddChar_apply (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    piAddChar N m s = ZMod.stdAddChar (m ⬝ᵥ s) := by rfl

/-- Explicit complex exponential formula for `ZMod.piAddChar` in terms of canonical `ZMod.val`
representatives. -/
theorem piAddChar_eq_exp (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    piAddChar N m s =
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i : ι, (m i).val * (s i).val : ℕ) : ℂ) / (N : ℂ)) := by
  have hdot : m ⬝ᵥ s = (((∑ i : ι, (m i).val * (s i).val : ℕ) : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    simp only [dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [piAddChar_apply, hdot, ZMod.stdAddChar_coe, Int.cast_natCast]

/-- The zero frequency induces the trivial character `0` on `ι → ZMod N`. -/
@[simp] theorem piAddChar_zero_left (N : ℕ) [NeZero N] : piAddChar (ι := ι) N 0 = 0 := by
  ext s; simp

/-- Every discrete torus character evaluates to `1` at `0`. -/
theorem piAddChar_zero_right (N : ℕ) [NeZero N] (m : ι → ZMod N) : piAddChar N m 0 = 1 := by simp

/-- Symmetry of the discrete torus character pairing: `piAddChar N m s = piAddChar N s m`. -/
theorem piAddChar_symm (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    piAddChar N m s = piAddChar N s m := by
  rw [piAddChar_apply, piAddChar_apply, dotProduct_comm]

/-- Additivity of `ZMod.piAddChar` in the frequency argument. -/
theorem piAddChar_add_left (N : ℕ) [NeZero N] (m₁ m₂ : ι → ZMod N) :
    piAddChar N (m₁ + m₂) = piAddChar N m₁ + piAddChar N m₂ := by
  ext s
  rw [AddChar.add_apply, piAddChar_apply, piAddChar_apply, piAddChar_apply, add_dotProduct,
    AddChar.map_add_eq_mul]

/-- Negation equivariance of `ZMod.piAddChar` in the frequency argument. -/
theorem piAddChar_neg_left (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    piAddChar N (-m) = -piAddChar N m := by
  ext s
  rw [AddChar.neg_apply, piAddChar_apply, piAddChar_apply, neg_dotProduct, dotProduct_neg]

/-- Every value of `ZMod.piAddChar` lies on the unit circle. -/
theorem norm_piAddChar (N : ℕ) [NeZero N] (m s : ι → ZMod N) : ‖piAddChar N m s‖ = 1 :=
  (piAddChar N m).norm_apply s

/-- Complex conjugation negates the argument of `ZMod.piAddChar`. -/
theorem star_piAddChar (N : ℕ) [NeZero N] (m s : ι → ZMod N) :
    star (piAddChar N m s) = piAddChar N (-m) s := by
  rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, piAddChar_apply,
    piAddChar_apply, dotProduct_neg, neg_dotProduct]

/-- Injectivity of the frequency-to-character map `ZMod.piAddChar N`. -/
theorem piAddChar_injective (N : ℕ) [NeZero N] : Function.Injective (piAddChar (ι := ι) N) := by
  classical
  intro m₁ m₂ h
  ext i
  have hi := DFunLike.congr_fun h (Pi.single i 1)
  simp only [piAddChar_apply, dotProduct_single, mul_one] at hi
  exact ZMod.injective_stdAddChar hi

end Characters

section CharactersEquiv

private noncomputable def piAddCharHom (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (ι → ZMod N) →+ AddChar (ι → ZMod N) ℂ where
  toFun := piAddChar N
  map_zero' := piAddChar_zero_left N
  map_add' := piAddChar_add_left N

private lemma piAddCharHom_bijective (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    Function.Bijective (piAddCharHom ι N) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨piAddChar_injective N, AddChar.card_eq.symm⟩

/-- Canonical Pontryagin self-duality isomorphism `(ι → ZMod N) ≃+ AddChar (ι → ZMod N) ℂ`
identifying frequency vectors with additive characters on the discrete torus. -/
noncomputable def piAddCharEquiv (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (ι → ZMod N) ≃+ AddChar (ι → ZMod N) ℂ :=
  AddEquiv.ofBijective (piAddCharHom ι N) (piAddCharHom_bijective ι N)

/-- Function-level definitional formula for `ZMod.piAddCharEquiv`. -/
theorem piAddCharEquiv_def (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (piAddCharEquiv ι N : (ι → ZMod N) → AddChar (ι → ZMod N) ℂ) = piAddChar N := by rfl

/-- Evaluation of `ZMod.piAddCharEquiv` agrees with `ZMod.piAddChar`. -/
@[simp, grind =]
theorem piAddCharEquiv_apply (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] (m : ι → ZMod N) :
    piAddCharEquiv ι N m = piAddChar N m := by rfl

/-- Left cancellation of `ZMod.piAddCharEquiv.symm` on `ZMod.piAddChar`. -/
@[simp] theorem piAddCharEquiv_symm_piAddChar {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (m : ι → ZMod N) : (piAddCharEquiv ι N).symm (piAddChar N m) = m :=
  (piAddCharEquiv ι N).symm_apply_apply m

/-- Right cancellation of `ZMod.piAddChar` on `ZMod.piAddCharEquiv.symm`. -/
@[simp] theorem piAddChar_piAddCharEquiv_symm {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (χ : AddChar (ι → ZMod N) ℂ) : piAddChar N ((piAddCharEquiv ι N).symm χ) = χ :=
  (piAddCharEquiv ι N).apply_symm_apply χ

end CharactersEquiv

/-! ### Multi-Dimensional Discrete Torus DFT, IDFT, Plancherel, and Translations -/

section DiscreteFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- The multi-dimensional discrete Fourier transform on `ι → ZMod N`, defined via `AddChar.dft`
and the canonical character family `ZMod.piAddChar`. -/
noncomputable def piDFT (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) : ℂ :=
  AddChar.dft f (piAddChar N m)

/-- The multi-dimensional inverse discrete Fourier transform on `ι → ZMod N`, defined via
`AddChar.dftInv` and the Pontryagin self-duality isomorphism `ZMod.piAddCharEquiv`. -/
noncomputable def piIDFT (g : (ι → ZMod N) → ℂ) (n : ι → ZMod N) : ℂ :=
  AddChar.dftInv (fun χ ↦ g ((piAddCharEquiv ι N).symm χ)) n

/-- Function-level definitional formula for `ZMod.piDFT`. -/
theorem piDFT_def (f : (ι → ZMod N) → ℂ) :
    piDFT f = fun m ↦ AddChar.dft f (piAddChar N m) := by rfl

/-- Pointwise evaluation formula for `ZMod.piDFT` in terms of `star (ZMod.piAddChar N m s)`. -/
@[simp, grind =]
theorem piDFT_apply (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) :
    piDFT f m = ∑ s : ι → ZMod N, star (piAddChar N m s) * f s := by
  change AddChar.dft f (piAddChar N m) = _
  rw [AddChar.dft_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, star_piAddChar, piAddChar_apply, piAddChar_apply, neg_dotProduct, dotProduct_neg]

/-- Pointwise evaluation of `ZMod.piDFT` in terms of `ZMod.stdAddChar`. -/
theorem piDFT_apply_stdAddChar (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) :
    piDFT f m = ∑ s : ι → ZMod N, ZMod.stdAddChar (-(m ⬝ᵥ s)) * f s := by
  rw [piDFT_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_piAddChar, piAddChar_apply, neg_dotProduct]

/-- Explicit complex exponential sum formula for `ZMod.piDFT`. -/
theorem piDFT_apply_exp (f : (ι → ZMod N) → ℂ) (m : ι → ZMod N) :
    piDFT f m =
      ∑ s : ι → ZMod N,
        f s * Complex.exp (-2 * Real.pi * Complex.I *
          ((∑ i : ι, (m i).val * (s i).val : ℕ) : ℂ) / (N : ℂ)) := by
  rw [piDFT_apply_stdAddChar]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : -(m ⬝ᵥ s) = ((-((∑ i : ι, (m i).val * (s i).val : ℕ) : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_neg, Int.cast_natCast]
    simp only [dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hneg, ZMod.stdAddChar_coe, mul_comm]
  congr 2
  push_cast
  ring

/-- Function-level definitional formula for `ZMod.piIDFT`. -/
theorem piIDFT_def (g : (ι → ZMod N) → ℂ) :
    piIDFT g = AddChar.dftInv (fun χ ↦ g ((piAddCharEquiv ι N).symm χ)) := by rfl

/-- Explicit character-sum evaluation formula for `ZMod.piIDFT`. -/
@[simp, grind =]
theorem piIDFT_apply_sum (g : (ι → ZMod N) → ℂ) (n : ι → ZMod N) :
    piIDFT g n = ((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ l : ι → ZMod N, g l * piAddChar N n l := by
  rw [piIDFT_def, AddChar.dftInv_apply, smul_eq_mul, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  congr 1
  refine (Fintype.sum_equiv (piAddCharEquiv ι N).toEquiv _ _ fun l ↦ ?_).symm
  change g l * piAddChar N n l =
    (piAddCharEquiv ι N l) n • g ((piAddCharEquiv ι N).symm (piAddCharEquiv ι N l))
  rw [piAddCharEquiv_apply, piAddCharEquiv_symm_piAddChar, smul_eq_mul, mul_comm, piAddChar_symm]

/-- Explicit complex exponential sum formula for `ZMod.piIDFT`. -/
theorem piIDFT_apply_exp (g : (ι → ZMod N) → ℂ) (n : ι → ZMod N) :
    piIDFT g n =
      ((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ l : ι → ZMod N,
          g l * Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : ι, (n i).val * (l i).val : ℕ) : ℂ) / (N : ℂ)) := by
  rw [piIDFT_apply_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [piAddChar_eq_exp]

/-- The discrete torus Fourier transform of the zero function vanishes. -/
@[simp] theorem piDFT_zero : piDFT (ι := ι) (N := N) 0 = 0 := by ext m; simp

/-- Additivity of `ZMod.piDFT`. -/
theorem piDFT_add (f g : (ι → ZMod N) → ℂ) : piDFT (f + g) = piDFT f + piDFT g := by
  ext m
  change AddChar.dft (f + g) (piAddChar N m) =
    AddChar.dft f (piAddChar N m) + AddChar.dft g (piAddChar N m)
  rw [AddChar.dft_add, Pi.add_apply]

/-- Complex scalar homogeneity of `ZMod.piDFT`. -/
theorem piDFT_smul (c : ℂ) (f : (ι → ZMod N) → ℂ) : piDFT (c • f) = c • piDFT f := by
  ext m
  change AddChar.dft (c • f) (piAddChar N m) = c • AddChar.dft f (piAddChar N m)
  rw [AddChar.dft_smul, Pi.smul_apply]

/-- The inverse discrete torus Fourier transform of the zero function vanishes. -/
@[simp] theorem piIDFT_zero : piIDFT (ι := ι) (N := N) 0 = 0 := by ext n; simp

/-- Additivity of `ZMod.piIDFT`. -/
theorem piIDFT_add (g₁ g₂ : (ι → ZMod N) → ℂ) : piIDFT (g₁ + g₂) = piIDFT g₁ + piIDFT g₂ := by
  ext n; simp only [Pi.add_apply, piIDFT_apply_sum, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `ZMod.piIDFT`. -/
theorem piIDFT_smul (c : ℂ) (g : (ι → ZMod N) → ℂ) : piIDFT (c • g) = c • piIDFT g := by
  ext n; simp only [Pi.smul_apply, smul_eq_mul, piIDFT_apply_sum, mul_assoc, ← Finset.mul_sum]; ring

/-- Exact left Fourier inversion on the discrete torus: `piIDFT (piDFT f) = f`. -/
@[simp] theorem piIDFT_piDFT (f : (ι → ZMod N) → ℂ) : piIDFT (piDFT f) = f := by
  ext n
  rw [piIDFT_def]
  have hfun : (fun χ : AddChar (ι → ZMod N) ℂ ↦ piDFT f ((piAddCharEquiv ι N).symm χ)) =
      AddChar.dft f := by
    ext χ
    change AddChar.dft f (piAddChar N ((piAddCharEquiv ι N).symm χ)) = AddChar.dft f χ
    rw [piAddChar_piAddCharEquiv_symm]
  rw [hfun, AddChar.dftInv_dft_apply]

/-- Exact right Fourier inversion on the discrete torus: `piDFT (piIDFT g) = g`. -/
@[simp] theorem piDFT_piIDFT (g : (ι → ZMod N) → ℂ) : piDFT (piIDFT g) = g := by
  ext m
  change AddChar.dft (AddChar.dftInv (fun χ ↦ g ((piAddCharEquiv ι N).symm χ)))
    (piAddChar N m) = g m
  rw [AddChar.dft_dftInv_apply, piAddCharEquiv_symm_piAddChar]

/-- Sesquilinear Plancherel–Parseval identity on `EuclideanSpace ℂ (ι → ZMod N)`. -/
theorem inner_piDFT_eq (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ (WithLp.toLp 2 (piDFT (⇑g))) (WithLp.toLp 2 (piDFT (⇑f))) =
      (N : ℂ) ^ Fintype.card ι * inner ℂ g f := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsum :
      ∑ m : ι → ZMod N, ⟪WithLp.toLp 2 (piDFT (⇑g)) m, WithLp.toLp 2 (piDFT (⇑f)) m⟫_ℂ =
        ∑ χ : AddChar (ι → ZMod N) ℂ, ⟪AddChar.dft (⇑g) χ, AddChar.dft (⇑f) χ⟫_ℂ := by
    refine Fintype.sum_equiv (piAddCharEquiv ι N).toEquiv _ _ fun m ↦ ?_
    rfl
  rw [hsum, AddChar.sum_inner_dft_eq (⇑g) (⇑f), Fintype.card_fun, ZMod.card, Nat.cast_pow]

/-- Normalized Plancherel inner-product formula expressing `⟪g, f⟫_ℂ` as `N^{-|ι|}` times the
frequency-domain inner product of `piDFT g` and `piDFT f`. -/
theorem inner_eq_inv_mul_sum_piDFT (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ g f =
      ((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ m : ι → ZMod N, piDFT (⇑f) m * star (piDFT (⇑g) m) := by
  have hN : (N : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero (Fintype.card ι) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h := inner_piDFT_eq f g
  rw [PiLp.inner_apply] at h
  have hinner :
      ∑ m : ι → ZMod N, ⟪WithLp.toLp 2 (piDFT (⇑g)) m, WithLp.toLp 2 (piDFT (⇑f)) m⟫_ℂ =
        ∑ m : ι → ZMod N, piDFT (⇑f) m * star (piDFT (⇑g) m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiLp.toLp_apply, PiLp.toLp_apply, RCLike.inner_apply, RCLike.star_def]
  rw [hinner] at h
  rw [h, inv_mul_cancel_left₀ hN]

/-- Norm-square Plancherel identity on `EuclideanSpace ℂ (ι → ZMod N)`:
$\sum_m |(\mathcal{F} f)(m)|^2 = N^{|\iota|} \|f\|_2^2$. -/
theorem sum_norm_piDFT_sq_eq (f : EuclideanSpace ℂ (ι → ZMod N)) :
    ∑ m : ι → ZMod N, ‖piDFT (⇑f) m‖ ^ 2 = (N : ℝ) ^ Fintype.card ι * ‖f‖ ^ 2 := by
  have hsum :
      ∑ m : ι → ZMod N, ‖piDFT (⇑f) m‖ ^ 2 =
        ∑ χ : AddChar (ι → ZMod N) ℂ, ‖AddChar.dft (⇑f) χ‖ ^ 2 := by
    refine Fintype.sum_equiv (piAddCharEquiv ι N).toEquiv _ _ fun m ↦ ?_
    rfl
  rw [hsum, AddChar.sum_norm_dft_sq_eq (⇑f), EuclideanSpace.norm_sq_eq f, Fintype.card_fun,
    ZMod.card, Nat.cast_pow]

/-- The unitary translation operator on `EuclideanSpace ℂ (ι → ZMod N)` shifting a signal `f` by
`k : ι → ZMod N` via `(piTranslate k f) m = f (m - k)`. -/
noncomputable def piTranslate (k : ι → ZMod N) :
    EuclideanSpace ℂ (ι → ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → ZMod N) where
  toFun f := WithLp.toLp 2 fun m ↦ f (m - k)
  invFun f := WithLp.toLp 2 fun m ↦ f (m + k)
  map_add' f g := by ext m; rfl
  map_smul' c f := by ext m; rfl
  left_inv f := by ext m; simp
  right_inv f := by ext m; simp
  norm_map' f := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight k) _ _ fun m ↦ rfl

/-- Definitional formula for `ZMod.piTranslate`. -/
theorem piTranslate_def (k : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) :
    piTranslate k f = WithLp.toLp 2 (fun m ↦ f (m - k)) := by rfl

/-- Pointwise evaluation formula for `ZMod.piTranslate`. -/
@[simp, grind =]
theorem piTranslate_apply (k : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) (m : ι → ZMod N) :
    piTranslate k f m = f (m - k) := by rfl

/-- Translation by `0` is the identity linear isometry. -/
@[simp] theorem piTranslate_zero :
    piTranslate (ι := ι) (N := N) 0 =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ι → ZMod N)) := by ext f m; simp

/-- Composition of two translations adds their shift vectors. -/
theorem piTranslate_trans (k₁ k₂ : ι → ZMod N) :
    (piTranslate k₁).trans (piTranslate k₂) = piTranslate (k₁ + k₂) := by
  ext f m; simp only [LinearIsometryEquiv.trans_apply, piTranslate_apply, sub_sub, add_comm]

/-- Action of a sum-shift translation `piTranslate (k₁ + k₂)` as iterated translation. -/
theorem piTranslate_add (k₁ k₂ : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) :
    piTranslate (k₁ + k₂) f = piTranslate k₂ (piTranslate k₁ f) := by
  rw [← piTranslate_trans, LinearIsometryEquiv.trans_apply]

/-- The inverse of `piTranslate k` is `piTranslate (-k)`. -/
@[simp] theorem piTranslate_symm (k : ι → ZMod N) : (piTranslate k).symm = piTranslate (-k) := by
  ext f m; change f (m + k) = f (m - -k); rw [sub_neg_eq_add]

/-- Moving a translation from the left slot to the right slot of the inner product negates the
shift. -/
theorem inner_piTranslate_left (k : ι → ZMod N) (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ (piTranslate k f) g = inner ℂ f (piTranslate (-k) g) := by
  rw [← (piTranslate k).inner_map_map f (piTranslate (-k) g), ← piTranslate_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- Inner product of two translates depends only on the difference of their shifts. -/
theorem inner_piTranslate_right (k₁ k₂ : ι → ZMod N) (f g : EuclideanSpace ℂ (ι → ZMod N)) :
    inner ℂ (piTranslate k₁ f) (piTranslate k₂ g) = inner ℂ f (piTranslate (k₂ - k₁) g) := by
  rw [inner_piTranslate_left, ← LinearIsometryEquiv.trans_apply, piTranslate_trans, sub_eq_add_neg]

/-- Translating a signal by `k` modulates its discrete torus Fourier transform by
`star (ZMod.piAddChar N m k)`. -/
theorem piDFT_piTranslate (k : ι → ZMod N) (f : EuclideanSpace ℂ (ι → ZMod N)) (m : ι → ZMod N) :
    piDFT (⇑(piTranslate k f)) m = star (piAddChar N m k) * piDFT (⇑f) m := by
  have hcoe : (⇑(piTranslate k f) : (ι → ZMod N) → ℂ) = fun s ↦ f (s - k) := by
    ext s
    exact piTranslate_apply k f s
  change AddChar.dft (⇑(piTranslate k f)) (piAddChar N m) =
    star (piAddChar N m k) * AddChar.dft (⇑f) (piAddChar N m)
  rw [hcoe, AddChar.dft_translate (⇑f) k (piAddChar N m), smul_eq_mul, star_piAddChar,
    piAddChar_apply, piAddChar_apply, dotProduct_neg, neg_dotProduct]

/-- Translating a standard basis vector `EuclideanSpace.basisFun _ ℂ j` by `k` yields the basis
vector at `j + k`. -/
theorem piTranslate_basisFun (k j : ι → ZMod N) :
    piTranslate k (EuclideanSpace.basisFun (ι → ZMod N) ℂ j) =
      EuclideanSpace.basisFun (ι → ZMod N) ℂ (j + k) := by
  ext m
  simp only [piTranslate_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, sub_eq_iff_eq_add]

/-- The discrete torus Fourier transform of the `j`-th standard basis vector evaluates to
`star (ZMod.piAddChar N m j)`. -/
theorem piDFT_basisFun (j m : ι → ZMod N) :
    piDFT (⇑(EuclideanSpace.basisFun (ι → ZMod N) ℂ j)) m = star (piAddChar N m j) := by
  rw [piDFT_apply]
  have hsum :
      ∑ s : ι → ZMod N, star (piAddChar N m s) * EuclideanSpace.basisFun (ι → ZMod N) ℂ j s =
        ∑ s : ι → ZMod N, if s = j then star (piAddChar N m s) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- The discrete torus Fourier transform of the origin basis vector is identically `1`. -/
theorem piDFT_basisFun_zero (m : ι → ZMod N) :
    piDFT (⇑(EuclideanSpace.basisFun (ι → ZMod N) ℂ 0)) m = 1 := by
  rw [piDFT_basisFun, piAddChar_zero_right, star_one]

end DiscreteFourier

/-! ### Canonical Fourier Orthonormal Basis and Shift-Invariant Orthonormal Bases -/

section FourierBasisDefs

private lemma card_pi_zmod_pos (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N] :
    (0 : ℝ) < Fintype.card (ι → ZMod N) := by
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]
  exact pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _

private lemma sqrt_card_pi_zmod_ne_zero (ι : Type*) [Fintype ι] [DecidableEq ι]
    (N : ℕ) [NeZero N] :
    ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (card_pi_zmod_pos ι N)).ne'

private noncomputable def piFourierRepr (ι : Type*) [Fintype ι] [DecidableEq ι]
    (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (ι → ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → ZMod N) where
  toFun f := WithLp.toLp 2 fun v ↦
    ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑f) v
  invFun g := WithLp.toLp 2 fun n ↦
    ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) * piIDFT (⇑g) n
  map_add' f₁ f₂ := by
    ext v
    have hcoe : (⇑(f₁ + f₂) : (ι → ZMod N) → ℂ) = ⇑f₁ + ⇑f₂ := rfl
    change ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑(f₁ + f₂)) v =
      ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑f₁) v +
        ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑f₂) v
    rw [hcoe, piDFT_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext v
    have hcoe : (⇑(c • f) : (ι → ZMod N) → ℂ) = c • ⇑f := rfl
    simp only [hcoe, piDFT_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring
  left_inv f := by
    ext n
    have hne := sqrt_card_pi_zmod_ne_zero ι N
    change ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) *
      piIDFT (((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ • piDFT (⇑f)) n = f n
    rw [piIDFT_smul, piIDFT_piDFT, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
  right_inv g := by
    ext v
    have hne := sqrt_card_pi_zmod_ne_zero ι N
    change ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ *
      piDFT (((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) • piIDFT (⇑g)) v = g v
    rw [piDFT_smul, piDFT_piIDFT, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hne]
  norm_map' f := by
    have hpos : (0 : ℝ) < Fintype.card (ι → ZMod N) := card_pi_zmod_pos ι N
    have hsq :
        ‖WithLp.toLp 2 (fun v ↦
          ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑f) v)‖ ^ 2 =
          ‖f‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm :
          ∑ v : ι → ZMod N,
              ‖((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑f) v‖ ^ 2 =
            (Fintype.card (ι → ZMod N) : ℝ)⁻¹ * ∑ v : ι → ZMod N, ‖piDFT (⇑f) v‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      rw [hterm, sum_norm_piDFT_sq_eq f, Fintype.card_fun, ZMod.card, Nat.cast_pow,
        inv_mul_cancel_left₀ (by simpa [Fintype.card_fun, ZMod.card] using hpos.ne')]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The canonical normalized Fourier orthonormal basis of `EuclideanSpace ℂ (ι → ZMod N)`, whose
`v`-th basis vector is `n ↦ (√(N^|ι|))⁻¹ * piAddChar N n v`. -/
noncomputable def piFourierBasis (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N] :
    OrthonormalBasis (ι → ZMod N) ℂ (EuclideanSpace ℂ (ι → ZMod N)) :=
  OrthonormalBasis.ofRepr (piFourierRepr ι N)

end FourierBasisDefs

section FourierBasisAndShifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- Coordinates of `f` in `ZMod.piFourierBasis` are the normalized discrete torus Fourier
transform `((√(N^|ι|)) : ℂ)⁻¹ * piDFT f v`. -/
theorem piFourierBasis_repr_apply (f : EuclideanSpace ℂ (ι → ZMod N)) (v : ι → ZMod N) :
    (piFourierBasis ι N).repr f v =
      ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piDFT (⇑f) v := by rfl

/-- Pointwise evaluation of the `v`-th vector of `ZMod.piFourierBasis`. -/
theorem piFourierBasis_apply (v n : ι → ZMod N) :
    (piFourierBasis ι N v) n =
      ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * piAddChar N n v := by
  have hpos : (0 : ℝ) < Fintype.card (ι → ZMod N) := card_pi_zmod_pos ι N
  have hne := sqrt_card_pi_zmod_ne_zero ι N
  rw [← (piFourierBasis ι N).repr_symm_single v]
  change ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) *
      piIDFT (⇑(EuclideanSpace.single v (1 : ℂ))) n = _
  rw [piIDFT_apply_sum]
  have hsum :
      ∑ l : ι → ZMod N, (EuclideanSpace.single v (1 : ℂ) l) * piAddChar N n l =
        piAddChar N n v := by
    have hite :
        ∑ l : ι → ZMod N, (EuclideanSpace.single v (1 : ℂ) l) * piAddChar N n l =
          ∑ l : ι → ZMod N, if l = v then piAddChar N n l else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [PiLp.single_apply]
      split_ifs <;> simp
    rw [hite, Finset.sum_ite_eq']
    simp
  rw [hsum]
  have hpow : (N : ℂ) ^ Fintype.card ι =
      ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Fintype.card_fun, ZMod.card,
      Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel_left₀ hne]

/-- Two-dimensional specialization of `ZMod.piFourierBasis_apply`: on `Fin 2 → ZMod N`, the
normalization factor `√(N²)` simplifies to `N`. -/
theorem piFourierBasis_finTwo_apply (v n : Fin 2 → ZMod N) :
    (piFourierBasis (Fin 2) N v) n = (N : ℂ)⁻¹ * piAddChar N n v := by
  rw [piFourierBasis_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg N), Complex.ofReal_natCast]

/-- Spectral characterization of single-generator shift-orthonormality on `ι → ZMod N` (squared
modulus form): the translates `{piTranslate k φ₀}` are orthonormal if and only if
`‖piDFT φ₀ m‖ ^ 2 = 1` for every frequency `m`. -/
theorem orthonormal_piTranslate_iff_norm_piDFT_sq_eq_one (φ₀ : EuclideanSpace ℂ (ι → ZMod N)) :
    Orthonormal ℂ (fun k : ι → ZMod N ↦ piTranslate k φ₀) ↔
      ∀ m : ι → ZMod N, ‖piDFT (⇑φ₀) m‖ ^ 2 = 1 := by
  let g : (ι → ZMod N) → ℂ := fun m ↦ ((‖piDFT (⇑φ₀) m‖ ^ 2 : ℝ) : ℂ)
  have hinner (k : ι → ZMod N) :
      inner ℂ φ₀ (piTranslate k φ₀) = piIDFT g (-k) := by
    rw [inner_eq_inv_mul_sum_piDFT (piTranslate k φ₀) φ₀, piIDFT_apply_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [piDFT_piTranslate, mul_assoc, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← RCLike.star_def, star_piAddChar, piAddChar_apply,
      piAddChar_apply, neg_dotProduct, neg_dotProduct, dotProduct_comm, mul_comm]
  have hunit (k : ι → ZMod N) :
      piIDFT (fun _ : ι → ZMod N ↦ (1 : ℂ)) (-k) = if k = 0 then (1 : ℂ) else 0 := by
    have h1 : (fun _ : ι → ZMod N ↦ (1 : ℂ)) =
        piDFT (⇑(EuclideanSpace.basisFun (ι → ZMod N) ℂ 0)) := by
      ext m
      exact (piDFT_basisFun_zero m).symm
    rw [h1, piIDFT_piDFT, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    simp [neg_eq_zero]
  rw [orthonormal_iff_ite]
  constructor
  · intro horth m
    have hidft : piIDFT g = piIDFT (fun _ : ι → ZMod N ↦ (1 : ℂ)) := by
      ext k
      have hk := horth 0 (-k)
      rw [piTranslate_zero, LinearIsometryEquiv.coe_refl, id_eq, hinner (-k), neg_neg] at hk
      have hunitk := hunit (-k)
      rw [neg_neg] at hunitk
      rw [hk, hunitk]
      simp [eq_comm]
    have hgeq := congrArg piDFT hidft
    rw [piDFT_piIDFT, piDFT_piIDFT] at hgeq
    exact Complex.ofReal_injective (by simpa [g] using congrFun hgeq m)
  · intro hnorm k₁ k₂
    rw [inner_piTranslate_right, hinner (k₂ - k₁)]
    have hg : g = fun _ : ι → ZMod N ↦ (1 : ℂ) := by
      ext m
      change ((‖piDFT (⇑φ₀) m‖ ^ 2 : ℝ) : ℂ) = 1
      rw [hnorm m, Complex.ofReal_one]
    rw [hg, hunit (k₂ - k₁)]
    simp [sub_eq_zero, eq_comm]

/-- Spectral characterization of single-generator shift-orthonormality on `ι → ZMod N`:
the translates `{piTranslate k φ₀}` are orthonormal if and only if `‖piDFT φ₀ m‖ = 1` for every
frequency `m`. -/
theorem orthonormal_piTranslate_iff_norm_piDFT_eq_one (φ₀ : EuclideanSpace ℂ (ι → ZMod N)) :
    Orthonormal ℂ (fun k : ι → ZMod N ↦ piTranslate k φ₀) ↔
      ∀ m : ι → ZMod N, ‖piDFT (⇑φ₀) m‖ = 1 := by
  rw [orthonormal_piTranslate_iff_norm_piDFT_sq_eq_one]
  refine forall_congr' fun m ↦ ?_
  constructor
  · intro hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (piDFT (⇑φ₀) m)])
  · intro h
    rw [h, one_pow]

/-- The single-generator shift-invariant orthonormal basis of `EuclideanSpace ℂ (ι → ZMod N)`
formed by all translates `{piTranslate k φ₀}` of a unit-spectrum generator `φ₀`. -/
noncomputable def singleGenOrthonormalBasis (φ₀ : EuclideanSpace ℂ (ι → ZMod N))
    (h : ∀ m : ι → ZMod N, ‖piDFT (⇑φ₀) m‖ = 1) :
    OrthonormalBasis (ι → ZMod N) ℂ (EuclideanSpace ℂ (ι → ZMod N)) :=
  (basisOfLinearIndependentOfCardEqFinrank
    ((orthonormal_piTranslate_iff_norm_piDFT_eq_one φ₀).mpr h).linearIndependent
    (by rw [finrank_euclideanSpace])).toOrthonormalBasis
    (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      exact (orthonormal_piTranslate_iff_norm_piDFT_eq_one φ₀).mpr h)

/-- Function-level definitional formula for `ZMod.singleGenOrthonormalBasis`. -/
theorem singleGenOrthonormalBasis_def (φ₀ : EuclideanSpace ℂ (ι → ZMod N))
    (h : ∀ m : ι → ZMod N, ‖piDFT (⇑φ₀) m‖ = 1) :
    ⇑(singleGenOrthonormalBasis φ₀ h) = fun k : ι → ZMod N ↦ piTranslate k φ₀ := by
  rw [singleGenOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Pointwise evaluation of `ZMod.singleGenOrthonormalBasis` at shift `k`. -/
@[simp]
theorem singleGenOrthonormalBasis_apply (φ₀ : EuclideanSpace ℂ (ι → ZMod N))
    (h : ∀ m : ι → ZMod N, ‖piDFT (⇑φ₀) m‖ = 1) (k : ι → ZMod N) :
    singleGenOrthonormalBasis φ₀ h k = piTranslate k φ₀ :=
  congrFun (singleGenOrthonormalBasis_def φ₀ h) k

/-- Constant-modulus spectral property: if the translates of `φ₀` are orthonormal, then every
translate `piTranslate k φ₀` has unit-modulus discrete torus Fourier transform at every
frequency `m`. -/
theorem norm_piDFT_piTranslate_eq_one_of_orthonormal {φ₀ : EuclideanSpace ℂ (ι → ZMod N)}
    (h : Orthonormal ℂ (fun k : ι → ZMod N ↦ piTranslate k φ₀)) (k m : ι → ZMod N) :
    ‖piDFT (⇑(piTranslate k φ₀)) m‖ = 1 := by
  rw [piDFT_piTranslate, norm_mul, norm_star, norm_piAddChar, one_mul,
    (orthonormal_piTranslate_iff_norm_piDFT_eq_one φ₀).mp h m]

/-- Full-support spectral consequence: if the translates of `φ₀` are orthonormal, then the discrete
torus Fourier transform of every translate `piTranslate k φ₀` is everywhere nonzero. -/
theorem support_piDFT_piTranslate_eq_univ_of_orthonormal {φ₀ : EuclideanSpace ℂ (ι → ZMod N)}
    (h : Orthonormal ℂ (fun k : ι → ZMod N ↦ piTranslate k φ₀)) (k : ι → ZMod N) :
    Function.support (piDFT (⇑(piTranslate k φ₀))) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun m ↦ norm_ne_zero_iff.mp <| by
    rw [norm_piDFT_piTranslate_eq_one_of_orthonormal h k m]
    exact one_ne_zero

/-- Positive witness on `Fin 2 → ZMod 2`: the translates of `EuclideanSpace.basisFun _ ℂ 0` form
an orthonormal family. -/
theorem orthonormal_piTranslate_basisFun_zero_finTwo_zmodTwo :
    Orthonormal ℂ
      (fun k : Fin 2 → ZMod 2 ↦ piTranslate k (EuclideanSpace.basisFun (Fin 2 → ZMod 2) ℂ 0)) :=
  (orthonormal_piTranslate_iff_norm_piDFT_eq_one _).mpr fun m ↦ by
    rw [piDFT_basisFun_zero, norm_one]

/-- Negative witness on `Fin 2 → ZMod 2`: the translates of `0` are not orthonormal. -/
theorem not_orthonormal_piTranslate_zero_finTwo_zmodTwo :
    ¬ Orthonormal ℂ
      (fun k : Fin 2 → ZMod 2 ↦ piTranslate k (0 : EuclideanSpace ℂ (Fin 2 → ZMod 2))) := by
  intro h
  have h0 := (orthonormal_piTranslate_iff_norm_piDFT_eq_one _).mp h 0
  have hcoe : (⇑(0 : EuclideanSpace ℂ (Fin 2 → ZMod 2)) : (Fin 2 → ZMod 2) → ℂ) = 0 := rfl
  rw [hcoe, piDFT_zero, Pi.zero_apply, norm_zero] at h0
  exact zero_ne_one h0

end FourierBasisAndShifts

end ZMod

/-! ### Modular Subgroup Pontryagin Annihilators and Dual Exponential Orthonormal Bases -/

namespace Matrix

section ModularAnnihilatorHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma transpose_mul_transpose_of_mul_eq_smul_one {N : ℕ} {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) :
    Bᵀ * Aᵀ = (N : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [← Matrix.transpose_mul, hAB, Matrix.transpose_smul, Matrix.transpose_one]

private noncomputable def modSubgroupCharRestrict (N : ℕ) [NeZero N] (A : Matrix ι ι ℤ) :
    (ι → ZMod N) →+ AddChar (modSubgroup N A) ℂ where
  toFun m := (ZMod.piAddChar N m).compAddMonoidHom (modSubgroup N A).subtype
  map_zero' := by ext α; simp [ZMod.piAddChar_zero_left]
  map_add' m₁ m₂ := by ext α; simp [ZMod.piAddChar_add_left]

private noncomputable def dualExpVec (N : ℕ) [NeZero N] (A : Matrix ι ι ℤ)
    (D Dstar : Finset (ι → ZMod N)) (k : D) : EuclideanSpace ℂ Dstar :=
  WithLp.toLp 2 fun m : Dstar ↦
    ((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ * ZMod.piAddChar N m.val (modMulVec N A k.val)

end ModularAnnihilatorHelpers

section ModularAnnihilatorAndDualBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

private lemma transpose_mul_transpose_comm_of_mul_eq_smul_one {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) :
    Aᵀ * Bᵀ = (N : ℤ) • (1 : Matrix ι ι ℤ) :=
  transpose_mul_transpose_of_mul_eq_smul_one (mul_comm_of_mul_eq_smul_one hAB)

/-- If `A * B = (N : ℤ) • 1` with `[NeZero N]`, then every character indexed by
`β ∈ modSubgroup N Bᵀ` evaluates to `1` on every `α ∈ modSubgroup N A`. -/
theorem piAddChar_eq_one_of_mem_modSubgroup {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {α β : ι → ZMod N}
    (hα : α ∈ modSubgroup N A) (hβ : β ∈ modSubgroup N Bᵀ) :
    ZMod.piAddChar N β α = 1 := by
  rw [ZMod.piAddChar_apply, dotProduct_comm,
    dotProduct_eq_zero_of_mem_modSubgroup hAB hα hβ, AddChar.map_zero_eq_one]

/-- Symmetric form of modular character annihilation: `ZMod.piAddChar N α β = 1` for
`α ∈ modSubgroup N A` and `β ∈ modSubgroup N Bᵀ`. -/
theorem piAddChar_eq_one_of_mem_modSubgroup_symm {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {α β : ι → ZMod N}
    (hα : α ∈ modSubgroup N A) (hβ : β ∈ modSubgroup N Bᵀ) :
    ZMod.piAddChar N α β = 1 := by
  rw [ZMod.piAddChar_symm]
  exact piAddChar_eq_one_of_mem_modSubgroup hAB hα hβ

/-- Pontryagin annihilator identification for scaled-inverse modular subgroups: when
`A * B = (N : ℤ) • 1`, the orthogonal annihilator `(modSubgroup N A).orthogonalAnnihilator` is
precisely the image of `modSubgroup N Bᵀ` under `ZMod.piAddCharEquiv ι N`. -/
theorem orthogonalAnnihilator_modSubgroup {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) :
    (modSubgroup N A).orthogonalAnnihilator =
      (modSubgroup N Bᵀ).map (ZMod.piAddCharEquiv ι N).toAddMonoidHom := by
  have hle :
      (modSubgroup N Bᵀ).map (ZMod.piAddCharEquiv ι N).toAddMonoidHom ≤
        (modSubgroup N A).orthogonalAnnihilator := by
    rintro χ ⟨β, hβ, rfl⟩
    rw [AddSubgroup.mem_orthogonalAnnihilator_iff]
    intro α hα
    exact piAddChar_eq_one_of_mem_modSubgroup hAB hα hβ
  have hBtAt : Bᵀ * Aᵀ = (N : ℤ) • (1 : Matrix ι ι ℤ) :=
    transpose_mul_transpose_of_mul_eq_smul_one hAB
  have hcard_map :
      Nat.card ((modSubgroup N Bᵀ).map (ZMod.piAddCharEquiv ι N).toAddMonoidHom) =
        A.det.natAbs := by
    have heq :
        Nat.card ((modSubgroup N Bᵀ).map (ZMod.piAddCharEquiv ι N).toAddMonoidHom) =
          Nat.card (modSubgroup N Bᵀ) :=
      Nat.card_congr
        (AddSubgroup.equivMapOfInjective (modSubgroup N Bᵀ)
          (ZMod.piAddCharEquiv ι N).toAddMonoidHom (ZMod.piAddCharEquiv ι N).injective).symm.toEquiv
    rw [heq, natCard_modSubgroup_eq_natAbs_det hBtAt, Matrix.det_transpose]
  have hcard_ann :
      Nat.card (modSubgroup N A).orthogonalAnnihilator = A.det.natAbs := by
    have hlag := (modSubgroup N A).card_mul_card_orthogonalAnnihilator
    rw [natCard_modSubgroup_eq_natAbs_det hAB, Fintype.card_fun, ZMod.card] at hlag
    have hprod : B.det.natAbs * A.det.natAbs = N ^ Fintype.card ι := by
      have h := congrArg Int.natAbs (det_mul_det_of_mul_eq_smul_one hAB)
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm] using h
    have hBne : B.det.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (det_right_ne_zero_of_mul_eq_smul_one hAB)
    exact mul_left_cancel₀ hBne (hlag.trans hprod.symm)
  exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_map, hcard_ann])).symm

private lemma ker_modSubgroupCharRestrict {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) :
    (modSubgroupCharRestrict N A).ker = (modMulVec N Aᵀ).ker := by
  have hAtBt : Aᵀ * Bᵀ = (N : ℤ) • (1 : Matrix ι ι ℤ) :=
    transpose_mul_transpose_comm_of_mul_eq_smul_one hAB
  rw [ker_modMulVec_eq_modSubgroup hAtBt]
  ext m
  rw [AddMonoidHom.mem_ker]
  have hmem :
      modSubgroupCharRestrict N A m = 0 ↔
        ZMod.piAddCharEquiv ι N m ∈ (modSubgroup N A).orthogonalAnnihilator := by
    rw [DFunLike.ext_iff, AddSubgroup.mem_orthogonalAnnihilator_iff]
    exact ⟨fun hm α hα ↦ by simpa [modSubgroupCharRestrict] using hm ⟨α, hα⟩,
      fun hm ⟨α, hα⟩ ↦ by simpa [modSubgroupCharRestrict] using hm α hα⟩
  rw [hmem, orthogonalAnnihilator_modSubgroup hAB]
  exact ⟨fun ⟨β, hβ, hEq⟩ ↦ by rwa [← (ZMod.piAddCharEquiv ι N).injective hEq],
    fun hm ↦ ⟨m, hm, rfl⟩⟩

/-- Character orthogonality over a dual coset transversal `Dstar` of `modSubgroup N Bᵀ`: for any
`α ∈ modSubgroup N A`, summing `ZMod.piAddChar N m α` over `m ∈ Dstar` gives `Dstar.card` if
`α = 0` and `0` otherwise. -/
theorem sum_piAddChar_dualTransversal_of_mem_modSubgroup {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {Dstar : Finset (ι → ZMod N)}
    (hDstar_inj : Set.InjOn (modMulVec N Aᵀ) (Dstar : Set (ι → ZMod N)))
    (hDstar_card : Dstar.card = Nat.card (modSubgroup N Aᵀ))
    {α : ι → ZMod N} (hα : α ∈ modSubgroup N A) :
    ∑ m ∈ Dstar, ZMod.piAddChar N m α = if α = 0 then (Dstar.card : ℂ) else 0 := by
  classical
  have hAtBt : Aᵀ * Bᵀ = (N : ℤ) • (1 : Matrix ι ι ℤ) :=
    transpose_mul_transpose_comm_of_mul_eq_smul_one hAB
  have hcard_eq : Fintype.card Dstar = Fintype.card (AddChar (modSubgroup N A) ℂ) := by
    rw [Fintype.card_coe, hDstar_card, natCard_modSubgroup_eq_natAbs_det hAtBt,
      Matrix.det_transpose, AddChar.card_eq, ← Nat.card_eq_fintype_card,
      natCard_modSubgroup_eq_natAbs_det hAB]
  let f : Dstar → AddChar (modSubgroup N A) ℂ := fun m ↦ modSubgroupCharRestrict N A m.val
  have hfinj : Function.Injective f := by
    intro m₁ m₂ hEq
    have hsub : m₁.val - m₂.val ∈ (modSubgroupCharRestrict N A).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact hEq
    rw [ker_modSubgroupCharRestrict hAB, AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact Subtype.ext (hDstar_inj m₁.property m₂.property hsub)
  let e : Dstar ≃ AddChar (modSubgroup N A) ℂ :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
  have hsum :
      ∑ m ∈ Dstar, ZMod.piAddChar N m α =
        ∑ ψ : AddChar (modSubgroup N A) ℂ, ψ ⟨α, hα⟩ := by
    rw [← Finset.sum_coe_sort Dstar (fun m ↦ ZMod.piAddChar N m α)]
    exact Fintype.sum_equiv e _ _ fun m ↦ rfl
  rw [hsum, AddChar.sum_apply_eq_ite]
  have hzero : (⟨α, hα⟩ : modSubgroup N A) = 0 ↔ α = 0 := Subtype.ext_iff
  have hcard_sub : Fintype.card (modSubgroup N A) = Dstar.card := by
    rw [← AddChar.card_eq, ← hcard_eq, Fintype.card_coe]
  simp only [hzero, hcard_sub]

/-- Dual-transversal character orthogonality: for coset transversals `D` of `modSubgroup N B` and
`Dstar` of `modSubgroup N Bᵀ` and elements `k₁, k₂ ∈ D`,
`∑ m ∈ Dstar, ZMod.piAddChar N m (modMulVec N A k₁ - modMulVec N A k₂)` equals `Dstar.card` when
`k₁ = k₂` and `0` otherwise. -/
theorem sum_piAddChar_dualTransversal {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {D Dstar : Finset (ι → ZMod N)}
    (hD_inj : Set.InjOn (modMulVec N A) (D : Set (ι → ZMod N)))
    (hDstar_inj : Set.InjOn (modMulVec N Aᵀ) (Dstar : Set (ι → ZMod N)))
    (hDstar_card : Dstar.card = Nat.card (modSubgroup N Aᵀ))
    {k₁ k₂ : ι → ZMod N} (hk₁ : k₁ ∈ D) (hk₂ : k₂ ∈ D) :
    ∑ m ∈ Dstar, ZMod.piAddChar N m (modMulVec N A k₁ - modMulVec N A k₂) =
      if k₁ = k₂ then (Dstar.card : ℂ) else 0 := by
  have hmem : modMulVec N A k₁ - modMulVec N A k₂ ∈ modSubgroup N A := by
    rw [← map_sub]; exact ⟨k₁ - k₂, rfl⟩
  rw [sum_piAddChar_dualTransversal_of_mem_modSubgroup hAB hDstar_inj hDstar_card hmem]
  have heq : modMulVec N A k₁ - modMulVec N A k₂ = 0 ↔ k₁ = k₂ := by
    rw [sub_eq_zero]
    exact ⟨fun h ↦ hD_inj hk₁ hk₂ h, fun h ↦ by rw [h]⟩
  simp only [heq]

private lemma orthonormal_dualExpVec {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {D Dstar : Finset (ι → ZMod N)}
    (hD_inj : Set.InjOn (modMulVec N A) (D : Set (ι → ZMod N)))
    (hDstar_inj : Set.InjOn (modMulVec N Aᵀ) (Dstar : Set (ι → ZMod N)))
    (hDstar_card : Dstar.card = Nat.card (modSubgroup N Aᵀ)) :
    Orthonormal ℂ (dualExpVec N A D Dstar) := by
  have hAtBt : Aᵀ * Bᵀ = (N : ℤ) • (1 : Matrix ι ι ℤ) :=
    transpose_mul_transpose_comm_of_mul_eq_smul_one hAB
  have hcard_ne : (Dstar.card : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, hDstar_card, natCard_modSubgroup_eq_natAbs_det hAtBt,
      Matrix.det_transpose]
    exact Int.natAbs_ne_zero.mpr (det_right_ne_zero_of_mul_eq_smul_one hAB)
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  rw [PiLp.inner_apply]
  have hscale :
      ((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ * ((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ =
        (Dstar.card : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have hsum :
      ∑ m : Dstar, ⟪dualExpVec N A D Dstar k₁ m, dualExpVec N A D Dstar k₂ m⟫_ℂ =
        (Dstar.card : ℂ)⁻¹ *
          ∑ m ∈ Dstar, ZMod.piAddChar N m (modMulVec N A k₂.val - modMulVec N A k₁.val) := by
    rw [← Finset.sum_coe_sort Dstar
      (fun m ↦ ZMod.piAddChar N m (modMulVec N A k₂.val - modMulVec N A k₁.val)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ * ZMod.piAddChar N m.val (modMulVec N A k₂.val)) *
        star (((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ * ZMod.piAddChar N m.val
            (modMulVec N A k₁.val)) = _
    rw [star_mul, star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
      ZMod.star_piAddChar]
    have hchar :
        ZMod.piAddChar N m.val (modMulVec N A k₂.val) * ZMod.piAddChar N (-m.val)
            (modMulVec N A k₁.val) =
          ZMod.piAddChar N m.val (modMulVec N A k₂.val - modMulVec N A k₁.val) := by
      rw [ZMod.piAddChar_apply, ZMod.piAddChar_apply, ZMod.piAddChar_apply,
        ← AddChar.map_add_eq_mul, neg_dotProduct, ← dotProduct_neg, ← dotProduct_add,
        sub_eq_add_neg]
    rw [← hscale, ← hchar]
    ring
  rw [hsum, sum_piAddChar_dualTransversal hAB hD_inj hDstar_inj hDstar_card k₂.property k₁.property]
  by_cases h : k₁ = k₂
  · subst h; simp [inv_mul_cancel₀ hcard_ne]
  · have hne : k₂.val ≠ k₁.val := fun hEq ↦ h (Subtype.ext hEq.symm)
    simp [h, hne]

/-- The dual exponential orthonormal basis of `EuclideanSpace ℂ Dstar` indexed by a coset
transversal `D` of `modSubgroup N B`, sending `k : D` to
`m ↦ (√Dstar.card)⁻¹ * ZMod.piAddChar N m.1 (modMulVec N A k.1)`. -/
noncomputable def dualExpOrthonormalBasis {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {D Dstar : Finset (ι → ZMod N)}
    (hD_inj : Set.InjOn (modMulVec N A) (D : Set (ι → ZMod N)))
    (hD_card : D.card = Nat.card (modSubgroup N A))
    (hDstar_inj : Set.InjOn (modMulVec N Aᵀ) (Dstar : Set (ι → ZMod N)))
    (hDstar_card : Dstar.card = Nat.card (modSubgroup N Aᵀ)) :
    OrthonormalBasis D ℂ (EuclideanSpace ℂ Dstar) := by
  have hD_pos : 0 < D.card := by
    rw [hD_card, natCard_modSubgroup_eq_natAbs_det hAB]
    exact Int.natAbs_pos.mpr (det_right_ne_zero_of_mul_eq_smul_one hAB)
  have _ : Nonempty D := Finset.card_pos.mp hD_pos |>.to_subtype
  exact (basisOfLinearIndependentOfCardEqFinrank
    (orthonormal_dualExpVec hAB hD_inj hDstar_inj hDstar_card).linearIndependent
    (by
      have hAtBt := transpose_mul_transpose_comm_of_mul_eq_smul_one hAB
      rw [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_coe, hD_card, hDstar_card,
        natCard_modSubgroup_eq_natAbs_det hAB, natCard_modSubgroup_eq_natAbs_det hAtBt,
        Matrix.det_transpose])).toOrthonormalBasis
    (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      exact orthonormal_dualExpVec hAB hD_inj hDstar_inj hDstar_card)

/-- Definitional vector-level formula for `Matrix.dualExpOrthonormalBasis`. -/
theorem dualExpOrthonormalBasis_def {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {D Dstar : Finset (ι → ZMod N)}
    (hD_inj : Set.InjOn (modMulVec N A) (D : Set (ι → ZMod N)))
    (hD_card : D.card = Nat.card (modSubgroup N A))
    (hDstar_inj : Set.InjOn (modMulVec N Aᵀ) (Dstar : Set (ι → ZMod N)))
    (hDstar_card : Dstar.card = Nat.card (modSubgroup N Aᵀ)) (k : D) :
    dualExpOrthonormalBasis hAB hD_inj hD_card hDstar_inj hDstar_card k =
      WithLp.toLp 2 (fun m : Dstar ↦
        ((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ * ZMod.piAddChar N m.val (modMulVec N A k.val)) := by
  have _ : Nonempty D := ⟨k⟩
  rw [dualExpOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- Coordinatewise evaluation of `Matrix.dualExpOrthonormalBasis`. -/
@[simp]
theorem dualExpOrthonormalBasis_apply {A B : Matrix ι ι ℤ}
    (hAB : A * B = (N : ℤ) • (1 : Matrix ι ι ℤ)) {D Dstar : Finset (ι → ZMod N)}
    (hD_inj : Set.InjOn (modMulVec N A) (D : Set (ι → ZMod N)))
    (hD_card : D.card = Nat.card (modSubgroup N A))
    (hDstar_inj : Set.InjOn (modMulVec N Aᵀ) (Dstar : Set (ι → ZMod N)))
    (hDstar_card : Dstar.card = Nat.card (modSubgroup N Aᵀ)) (k : D) (m : Dstar) :
    (dualExpOrthonormalBasis hAB hD_inj hD_card hDstar_inj hDstar_card k) m =
      ((Real.sqrt Dstar.card : ℝ) : ℂ)⁻¹ * ZMod.piAddChar N m.val (modMulVec N A k.val) := by
  rw [dualExpOrthonormalBasis_def, PiLp.toLp_apply]

end ModularAnnihilatorAndDualBasis

end Matrix
