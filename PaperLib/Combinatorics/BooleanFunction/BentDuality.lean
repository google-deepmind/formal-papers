module

public import PaperLib.Combinatorics.BooleanFunction.BentFunction

/-!
# Bent Boolean Function Duality, Walsh–Hadamard Involutivity, and Recursive Constructions

This module extends `PaperLib.Combinatorics.BooleanFunction.BentFunction` with real-valued
Walsh–Hadamard duality, character orthogonality and block factorization, the dual characterization
of bent Boolean functions, and explicit recursive bent constructions in every even dimension:

1. **Walsh character orthogonality, block factorization, and real-valued Walsh–Hadamard transform**:
   evaluation on the all-`false` vector (`BooleanFunction.walshChar_boolSupport_zero`), block
   factorization across `Fin (n₁ + n₂)` (`BooleanFunction.walshChar_boolSupport_add`,
   `BooleanFunction.walshChar_boolSupport_addCases`), character orthogonality
   (`BooleanFunction.sum_walshChar_boolSupport_mul`), the normalized real-valued Walsh–Hadamard
   transform `BooleanFunction.walshHadamardTransformReal`, Plancherel and Parseval identities
   (`BooleanFunction.sum_walshHadamardTransformReal_mul`,
   `BooleanFunction.sum_walshHadamardTransformReal_sq`,
   `BooleanFunction.sum_walshHadamardTransform_mul`), and pointwise involutivity
   (`BooleanFunction.walshHadamardTransformReal_involutive`).
2. **Bent function duality and unnormalized spectral flatness**:
   the unit-magnitude sign characterization (`BooleanFunction.abs_eq_one_iff_exists_boolSign`),
   existence of a Boolean Walsh–Hadamard dual (`BooleanFunction.isBentFunction_iff_exists_dual`),
   duality reciprocity and closure under duality
   (`BooleanFunction.walshHadamardTransform_dual_of_dual`,
   `BooleanFunction.isBentFunction_dual_of_dual`), and unnormalized spectral flatness
   (`BooleanFunction.abs_sum_boolSign_mul_walshChar_of_isBentFunction`).
3. **Canonical bent constructions, direct sums, and even-dimension existence**:
   the self-dual $2$-variable conjunction `BooleanFunction.andTwoBent`, direct sums of Boolean
   functions (`BooleanFunction.directSumBent`) with multiplicativity of the normalized
   Walsh–Hadamard transform (`BooleanFunction.walshHadamardTransform_directSumBent`) and closure of
   bentness (`BooleanFunction.isBentFunction_directSumBent`), the recursive quadratic inner-product
   family `BooleanFunction.innerProdBent`, and existence of bent Boolean functions in every even
   dimension $2m$ (`BooleanFunction.exists_isBentFunction`).

## Main declarations

- `BooleanFunction.walshChar_boolSupport_zero`, `BooleanFunction.walshChar_boolSupport_add`,
  `BooleanFunction.walshChar_boolSupport_addCases`,
  `BooleanFunction.sum_walshChar_boolSupport_mul`: Walsh character evaluation on zero, block
  factorization across `Fin (n₁ + n₂)`, and orthogonality.
- `BooleanFunction.walshHadamardTransformReal`,
  `BooleanFunction.sum_walshHadamardTransformReal_mul`,
  `BooleanFunction.sum_walshHadamardTransformReal_sq`,
  `BooleanFunction.sum_walshHadamardTransform_mul`,
  `BooleanFunction.walshHadamardTransformReal_involutive`: real-valued normalized Walsh–Hadamard
  transform, Plancherel and Parseval identities, and involutivity.
- `BooleanFunction.abs_eq_one_iff_exists_boolSign`,
  `BooleanFunction.isBentFunction_iff_exists_dual`,
  `BooleanFunction.walshHadamardTransform_dual_of_dual`,
  `BooleanFunction.isBentFunction_dual_of_dual`,
  `BooleanFunction.abs_sum_boolSign_mul_walshChar_of_isBentFunction`: dual bent function
  characterization, reciprocity, and unnormalized spectral flatness.
- `BooleanFunction.andTwoBent`, `BooleanFunction.walshHadamardTransform_andTwoBent`,
  `BooleanFunction.isBentFunction_andTwoBent`, `BooleanFunction.directSumBent`,
  `BooleanFunction.walshHadamardTransform_directSumBent`,
  `BooleanFunction.isBentFunction_directSumBent`, `BooleanFunction.innerProdBent`,
  `BooleanFunction.isBentFunction_innerProdBent`, `BooleanFunction.exists_isBentFunction`:
  canonical $2$-variable bent function, direct sums, inner-product bent functions, and
  even-dimension existence.

## References

* Xiwang Cao, Gaojun Luo, *Fractional revival on abelian Cayley graphs*, arXiv:2208.05107 (2022)
  (source licensed under CC0 1.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Walsh Character Orthogonality, Block Factorization, and Real Walsh–Hadamard Transform -/

section RealWalshHadamard

variable {n : ℕ}

/-- Evaluating `CommunicationComplexity.walshChar` on the support of the all-`false` vector yields
$1$. -/
lemma walshChar_boolSupport_zero (ω : Fin n → Bool) :
    CommunicationComplexity.walshChar (boolSupport (fun _ : Fin n ↦ false)) ω = 1 := by
  rw [boolSupport_const_false, CommunicationComplexity.walshChar_empty]

/-- Block factorization of `CommunicationComplexity.walshChar` across `Fin (n₁ + n₂)` into the
product of Walsh characters on `Fin n₁` and `Fin n₂`. -/
lemma walshChar_boolSupport_add {n₁ n₂ : ℕ} (x ω : Fin (n₁ + n₂) → Bool) :
    CommunicationComplexity.walshChar (boolSupport x) ω =
      CommunicationComplexity.walshChar
          (boolSupport (fun i ↦ x (Fin.castAdd n₂ i))) (fun i ↦ ω (Fin.castAdd n₂ i)) *
        CommunicationComplexity.walshChar
          (boolSupport (fun j ↦ x (Fin.natAdd n₁ j))) (fun j ↦ ω (Fin.natAdd n₁ j)) := by
  simp_rw [walshChar_boolSupport_eq_prod]
  exact Fin.prod_univ_add (fun i ↦ CommunicationComplexity.boolSign (x i && ω i))

/-- Block factorization of `CommunicationComplexity.walshChar` on concatenated vectors formed via
`Fin.addCases`. -/
lemma walshChar_boolSupport_addCases {n₁ n₂ : ℕ}
    (x₁ ω₁ : Fin n₁ → Bool) (x₂ ω₂ : Fin n₂ → Bool) :
    CommunicationComplexity.walshChar (boolSupport (Fin.addCases x₁ x₂)) (Fin.addCases ω₁ ω₂) =
      CommunicationComplexity.walshChar (boolSupport x₁) ω₁ *
        CommunicationComplexity.walshChar (boolSupport x₂) ω₂ := by
  rw [walshChar_boolSupport_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- Orthogonality of Walsh characters over $\Omega_n$:
$\sum_{\omega \in \Omega_n} \chi_{S(x)}(\omega)\,\chi_{S(y)}(\omega) = 2^n\,\mathbf{1}_{x = y}$. -/
theorem sum_walshChar_boolSupport_mul (x y : Fin n → Bool) :
    (∑ ω : Fin n → Bool,
        CommunicationComplexity.walshChar (boolSupport x) ω *
          CommunicationComplexity.walshChar (boolSupport y) ω) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  simp only [CommunicationComplexity.sum_univ_walshChar_mul_walshChar, boolSupport_inj]

/-- Normalized Walsh–Hadamard transform
$\mathcal{W}_f(\omega) := 2^{-n/2} \sum_{x \in \Omega_n} f(x)\,\chi_{S(x)}(\omega)$
of a real-valued function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ at frequency
$\omega : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def walshHadamardTransformReal (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ) / 2) *
    ∑ x : Fin n → Bool, f x * CommunicationComplexity.walshChar (boolSupport x) ω

/-- Definitional unfolding of `BooleanFunction.walshHadamardTransformReal`. -/
lemma walshHadamardTransformReal_def (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    walshHadamardTransformReal f ω =
      (2 : ℝ) ^ (-(n : ℝ) / 2) *
        ∑ x : Fin n → Bool, f x * CommunicationComplexity.walshChar (boolSupport x) ω :=
  rfl

/-- Applying `BooleanFunction.walshHadamardTransformReal` to the $\pm 1$ sign encoding
$x \mapsto \sigma(\xi(x))$ of a Boolean function $\xi$ agrees with
`BooleanFunction.walshHadamardTransform`. -/
@[simp]
lemma walshHadamardTransformReal_boolSign_eq (ξ : (Fin n → Bool) → Bool) (ω : Fin n → Bool) :
    walshHadamardTransformReal (fun x ↦ CommunicationComplexity.boolSign (ξ x)) ω =
      walshHadamardTransform ξ ω :=
  rfl

/-- `BooleanFunction.walshHadamardTransformReal` at $\omega$ equals $2^{-n/2}$ times the
unnormalized Walsh–Fourier coefficient `CommunicationComplexity.walshCoeff` of $f$ at
`BooleanFunction.boolSupport` of $\omega$. -/
lemma walshHadamardTransformReal_eq_mul_walshCoeff (f : (Fin n → Bool) → ℝ) (ω : Fin n → Bool) :
    walshHadamardTransformReal f ω =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * CommunicationComplexity.walshCoeff f (boolSupport ω) := by
  rw [walshHadamardTransformReal_def, CommunicationComplexity.walshCoeff_def]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [walshChar_boolSupport_comm]

private lemma two_rpow_neg_half_mul_self (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Plancherel identity for `BooleanFunction.walshHadamardTransformReal`:
$\sum_{\omega \in \Omega_n} \mathcal{W}_f(\omega)\,\mathcal{W}_g(\omega) =
\sum_{x \in \Omega_n} f(x)\,g(x)$. -/
theorem sum_walshHadamardTransformReal_mul (f g : (Fin n → Bool) → ℝ) :
    (∑ ω : Fin n → Bool, walshHadamardTransformReal f ω * walshHadamardTransformReal g ω) =
      ∑ x : Fin n → Bool, f x * g x := by
  simp_rw [walshHadamardTransformReal_eq_mul_walshCoeff]
  have hfactor :
      (∑ ω : Fin n → Bool,
          ((2 : ℝ) ^ (-(n : ℝ) / 2) * CommunicationComplexity.walshCoeff f (boolSupport ω)) *
            ((2 : ℝ) ^ (-(n : ℝ) / 2) * CommunicationComplexity.walshCoeff g (boolSupport ω))) =
        ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) *
          ∑ ω : Fin n → Bool,
            CommunicationComplexity.walshCoeff f (boolSupport ω) *
              CommunicationComplexity.walshCoeff g (boolSupport ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  have hbij :
      (∑ ω : Fin n → Bool,
          CommunicationComplexity.walshCoeff f (boolSupport ω) *
            CommunicationComplexity.walshCoeff g (boolSupport ω)) =
        ∑ S : Finset (Fin n),
          CommunicationComplexity.walshCoeff f S * CommunicationComplexity.walshCoeff g S :=
    (boolSupportOrderIso (Fin n)).toEquiv.sum_comp
      (fun S ↦ CommunicationComplexity.walshCoeff f S * CommunicationComplexity.walshCoeff g S)
  rw [hfactor, hbij, CommunicationComplexity.walsh_plancherel, two_rpow_neg_half_mul_self,
    inv_mul_cancel_left₀ (by positivity)]

/-- Parseval identity for `BooleanFunction.walshHadamardTransformReal`:
$\sum_{\omega \in \Omega_n} \mathcal{W}_f(\omega)^2 = \sum_{x \in \Omega_n} f(x)^2$. -/
theorem sum_walshHadamardTransformReal_sq (f : (Fin n → Bool) → ℝ) :
    (∑ ω : Fin n → Bool, (walshHadamardTransformReal f ω) ^ 2) =
      ∑ x : Fin n → Bool, (f x) ^ 2 := by
  simp_rw [sq]
  exact sum_walshHadamardTransformReal_mul f f

/-- Plancherel identity for `BooleanFunction.walshHadamardTransform` on Boolean functions:
$\sum_{\omega \in \Omega_n} \mathcal{W}_f(\omega)\,\mathcal{W}_g(\omega) =
\sum_{x \in \Omega_n} \sigma(f(x))\,\sigma(g(x))$. -/
theorem sum_walshHadamardTransform_mul (f g : (Fin n → Bool) → Bool) :
    (∑ ω : Fin n → Bool, walshHadamardTransform f ω * walshHadamardTransform g ω) =
      ∑ x : Fin n → Bool,
        CommunicationComplexity.boolSign (f x) * CommunicationComplexity.boolSign (g x) := by
  simpa only [walshHadamardTransformReal_boolSign_eq] using
    sum_walshHadamardTransformReal_mul
      (fun x ↦ CommunicationComplexity.boolSign (f x))
      (fun x ↦ CommunicationComplexity.boolSign (g x))

/-- Pointwise involutivity of `BooleanFunction.walshHadamardTransformReal`:
$\mathcal{W}_{\mathcal{W}_f}(x) = f(x)$ for every $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ and $x : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
@[simp, grind =]
theorem walshHadamardTransformReal_involutive (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    walshHadamardTransformReal (walshHadamardTransformReal f) x = f x := by
  rw [walshHadamardTransformReal_def]
  simp_rw [walshHadamardTransformReal_eq_mul_walshCoeff, mul_assoc, ← Finset.mul_sum]
  have hbij :
      (∑ ω : Fin n → Bool,
          CommunicationComplexity.walshCoeff f (boolSupport ω) *
            CommunicationComplexity.walshChar (boolSupport ω) x) =
        ∑ S : Finset (Fin n),
          CommunicationComplexity.walshCoeff f S * CommunicationComplexity.walshChar S x :=
    (boolSupportOrderIso (Fin n)).toEquiv.sum_comp
      (fun S ↦ CommunicationComplexity.walshCoeff f S * CommunicationComplexity.walshChar S x)
  rw [hbij, ← mul_assoc, two_rpow_neg_half_mul_self, ← CommunicationComplexity.walsh_inversion f x]

end RealWalshHadamard

/-! ### Bent Function Duality and Unnormalized Spectral Flatness -/

section BentDuality

variable {n : ℕ}

/-- A real number $r$ has unit absolute value if and only if $r = \sigma(b)$ for some
$b : \mathrm{Bool}$. -/
lemma abs_eq_one_iff_exists_boolSign {r : ℝ} :
    |r| = 1 ↔ ∃ b : Bool, r = CommunicationComplexity.boolSign b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ by subst hb; exact CommunicationComplexity.abs_boolSign b⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- A Boolean function $\xi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$ is bent if
and only if there exists a dual Boolean function $\eta : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathrm{Bool}$ satisfying $\mathcal{W}_\xi(\omega) = \sigma(\eta(\omega))$ for all
$\omega : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
theorem isBentFunction_iff_exists_dual (ξ : (Fin n → Bool) → Bool) :
    IsBentFunction ξ ↔
      ∃ η : (Fin n → Bool) → Bool,
        ∀ ω : Fin n → Bool,
          walshHadamardTransform ξ ω = CommunicationComplexity.boolSign (η ω) := by
  simp_rw [isBentFunction_iff, abs_eq_one_iff_exists_boolSign, Classical.skolem]

/-- Reciprocity of bent function duality: if $\mathcal{W}_\xi(\omega) = \sigma(\eta(\omega))$ for
all $\omega$, then $\mathcal{W}_\eta(x) = \sigma(\xi(x))$ for all $x$. -/
theorem walshHadamardTransform_dual_of_dual {ξ η : (Fin n → Bool) → Bool}
    (h : ∀ ω : Fin n → Bool, walshHadamardTransform ξ ω = CommunicationComplexity.boolSign (η ω))
    (x : Fin n → Bool) :
    walshHadamardTransform η x = CommunicationComplexity.boolSign (ξ x) := by
  rw [← walshHadamardTransformReal_boolSign_eq]
  have hfun : (fun ω ↦ CommunicationComplexity.boolSign (η ω)) =
      walshHadamardTransformReal (fun y ↦ CommunicationComplexity.boolSign (ξ y)) :=
    funext fun ω ↦ (h ω).symm
  rw [hfun, walshHadamardTransformReal_involutive]

/-- If $\eta$ is the Walsh–Hadamard dual of a bent Boolean function $\xi$, then $\eta$ is itself
bent. -/
theorem isBentFunction_dual_of_dual {ξ η : (Fin n → Bool) → Bool}
    (h : ∀ ω : Fin n → Bool, walshHadamardTransform ξ ω = CommunicationComplexity.boolSign (η ω)) :
    IsBentFunction η := fun x ↦ by
  rw [walshHadamardTransform_dual_of_dual h x, CommunicationComplexity.abs_boolSign]

/-- For a bent Boolean function $\xi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$,
the unnormalized Walsh character sum has uniform magnitude $2^{n/2}$ at every frequency $\omega$. -/
theorem abs_sum_boolSign_mul_walshChar_of_isBentFunction {ξ : (Fin n → Bool) → Bool}
    (hξ : IsBentFunction ξ) (ω : Fin n → Bool) :
    |∑ x : Fin n → Bool,
        CommunicationComplexity.boolSign (ξ x) *
          CommunicationComplexity.walshChar (boolSupport x) ω| =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have h1 := hξ ω
  rw [walshHadamardTransform_def, abs_mul, abs_of_pos (by positivity)] at h1
  have hinv : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc
    |∑ x : Fin n → Bool,
        CommunicationComplexity.boolSign (ξ x) *
          CommunicationComplexity.walshChar (boolSupport x) ω|
      = ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) *
          |∑ x : Fin n → Bool,
            CommunicationComplexity.boolSign (ξ x) *
              CommunicationComplexity.walshChar (boolSupport x) ω| := by
        rw [hinv, one_mul]
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ (-(n : ℝ) / 2) *
          |∑ x : Fin n → Bool,
            CommunicationComplexity.boolSign (ξ x) *
              CommunicationComplexity.walshChar (boolSupport x) ω|) := by ring
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) := by rw [h1, mul_one]

end BentDuality

/-! ### Canonical Bent Constructions, Direct Sums, and Even-Dimension Existence -/

section BentConstructions

/-- The canonical $2$-variable quadratic bent function $\xi(x_0, x_1) = x_0 \wedge x_1$ on
$\mathrm{Fin}\,2 \to \mathrm{Bool}$. -/
def andTwoBent (x : Fin 2 → Bool) : Bool :=
  x 0 && x 1

/-- Definitional unfolding of `BooleanFunction.andTwoBent`. -/
lemma andTwoBent_def (x : Fin 2 → Bool) :
    andTwoBent x = (x 0 && x 1) :=
  rfl

/-- `BooleanFunction.andTwoBent` is self-dual under the normalized Walsh–Hadamard transform:
$\mathcal{W}_{\mathrm{andTwoBent}}(\omega) = \sigma(\omega_0 \wedge \omega_1)$. -/
theorem walshHadamardTransform_andTwoBent (ω : Fin 2 → Bool) :
    walshHadamardTransform andTwoBent ω = CommunicationComplexity.boolSign (andTwoBent ω) := by
  rw [walshHadamardTransform_def]
  simp_rw [andTwoBent_def, walshChar_boolSupport_eq_prod]
  have hrpow : (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = 1 / 2 := by
    rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  rw [hrpow]
  simp only [Fin.prod_univ_two]
  have hsum :
      (∑ x : Fin 2 → Bool,
          CommunicationComplexity.boolSign (x 0 && x 1) *
            (CommunicationComplexity.boolSign (x 0 && ω 0) *
              CommunicationComplexity.boolSign (x 1 && ω 1))) =
        ∑ b0 : Bool, ∑ b1 : Bool,
          CommunicationComplexity.boolSign (b0 && b1) *
            (CommunicationComplexity.boolSign (b0 && ω 0) *
              CommunicationComplexity.boolSign (b1 && ω 1)) := by
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hsum]
  generalize ω 0 = c0
  generalize ω 1 = c1
  cases c0 <;> cases c1 <;>
    norm_num [Fintype.sum_bool, CommunicationComplexity.boolSign_false,
      CommunicationComplexity.boolSign_true]

/-- The $2$-variable conjunction `BooleanFunction.andTwoBent` is a bent Boolean function. -/
theorem isBentFunction_andTwoBent : IsBentFunction andTwoBent := fun ω ↦ by
  rw [walshHadamardTransform_andTwoBent ω, CommunicationComplexity.abs_boolSign]

/-- Direct sum $\xi_1 \oplus \xi_2 : (\mathrm{Fin}\,(n_1 + n_2) \to \mathrm{Bool}) \to
\mathrm{Bool}$ of two Boolean functions $\xi_1$ on $\mathrm{Fin}\,n_1 \to \mathrm{Bool}$ and
$\xi_2$ on $\mathrm{Fin}\,n_2 \to \mathrm{Bool}$. -/
def directSumBent {n₁ n₂ : ℕ} (ξ₁ : (Fin n₁ → Bool) → Bool) (ξ₂ : (Fin n₂ → Bool) → Bool)
    (x : Fin (n₁ + n₂) → Bool) : Bool :=
  xor (ξ₁ (fun i ↦ x (Fin.castAdd n₂ i))) (ξ₂ (fun j ↦ x (Fin.natAdd n₁ j)))

/-- Definitional unfolding of `BooleanFunction.directSumBent`. -/
lemma directSumBent_def {n₁ n₂ : ℕ} (ξ₁ : (Fin n₁ → Bool) → Bool) (ξ₂ : (Fin n₂ → Bool) → Bool)
    (x : Fin (n₁ + n₂) → Bool) :
    directSumBent ξ₁ ξ₂ x =
      xor (ξ₁ (fun i ↦ x (Fin.castAdd n₂ i))) (ξ₂ (fun j ↦ x (Fin.natAdd n₁ j))) :=
  rfl

/-- The normalized Walsh–Hadamard transform of `BooleanFunction.directSumBent` factors as the
product of the normalized Walsh–Hadamard transforms of its two summands. -/
theorem walshHadamardTransform_directSumBent {n₁ n₂ : ℕ}
    (ξ₁ : (Fin n₁ → Bool) → Bool) (ξ₂ : (Fin n₂ → Bool) → Bool) (ω : Fin (n₁ + n₂) → Bool) :
    walshHadamardTransform (directSumBent ξ₁ ξ₂) ω =
      walshHadamardTransform ξ₁ (fun i ↦ ω (Fin.castAdd n₂ i)) *
        walshHadamardTransform ξ₂ (fun j ↦ ω (Fin.natAdd n₁ j)) := by
  simp_rw [walshHadamardTransform_def, directSumBent_def]
  have hrpow : (2 : ℝ) ^ (-((n₁ + n₂ : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (-(n₁ : ℝ) / 2) * (2 : ℝ) ^ (-(n₂ : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hxor (a b : Bool) :
      CommunicationComplexity.boolSign (xor a b) =
        CommunicationComplexity.boolSign a * CommunicationComplexity.boolSign b := by
    cases a <;> cases b <;>
      norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]
  set ω₁ : Fin n₁ → Bool := fun i ↦ ω (Fin.castAdd n₂ i)
  set ω₂ : Fin n₂ → Bool := fun j ↦ ω (Fin.natAdd n₁ j)
  let e : ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ (Fin (n₁ + n₂) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) Bool).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))
  have he1 (p : (Fin n₁ → Bool) × (Fin n₂ → Bool)) :
      (fun i ↦ e p (Fin.castAdd n₂ i)) = p.1 := by
    ext i
    simp [e, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  have he2 (p : (Fin n₁ → Bool) × (Fin n₂ → Bool)) :
      (fun j ↦ e p (Fin.natAdd n₁ j)) = p.2 := by
    ext j
    simp [e, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  have hsum :
      (∑ x : Fin (n₁ + n₂) → Bool,
          CommunicationComplexity.boolSign
              (xor (ξ₁ (fun i ↦ x (Fin.castAdd n₂ i))) (ξ₂ (fun j ↦ x (Fin.natAdd n₁ j)))) *
            CommunicationComplexity.walshChar (boolSupport x) ω) =
        (∑ x₁ : Fin n₁ → Bool,
            CommunicationComplexity.boolSign (ξ₁ x₁) *
              CommunicationComplexity.walshChar (boolSupport x₁) ω₁) *
          (∑ x₂ : Fin n₂ → Bool,
            CommunicationComplexity.boolSign (ξ₂ x₂) *
              CommunicationComplexity.walshChar (boolSupport x₂) ω₂) := by
    rw [← Equiv.sum_comp e]
    simp_rw [walshChar_boolSupport_add, he1, he2, hxor]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
  rw [hrpow, hsum]
  ring

/-- The direct sum `BooleanFunction.directSumBent` of two bent Boolean functions is bent. -/
theorem isBentFunction_directSumBent {n₁ n₂ : ℕ}
    {ξ₁ : (Fin n₁ → Bool) → Bool} {ξ₂ : (Fin n₂ → Bool) → Bool}
    (h₁ : IsBentFunction ξ₁) (h₂ : IsBentFunction ξ₂) :
    IsBentFunction (directSumBent ξ₁ ξ₂) := fun ω ↦ by
  rw [walshHadamardTransform_directSumBent, abs_mul, h₁ _, h₂ _, mul_one]

/-- The quadratic inner-product bent function on $\mathrm{Fin}\,(2m) \to \mathrm{Bool}$, defined
recursively as the iterated direct sum of $m$ copies of `BooleanFunction.andTwoBent`. -/
def innerProdBent : (m : ℕ) → (Fin (2 * m) → Bool) → Bool
  | 0 => fun _ ↦ false
  | m + 1 =>
    fun x ↦
      directSumBent (innerProdBent m) andTwoBent
        (x ∘ finCongr (by ring : 2 * m + 2 = 2 * (m + 1)))

/-- Base case: on zero variables, `BooleanFunction.innerProdBent 0` is identically `false`. -/
@[simp, grind =]
lemma innerProdBent_zero (x : Fin (2 * 0) → Bool) :
    innerProdBent 0 x = false :=
  rfl

/-- Recursive step: `BooleanFunction.innerProdBent (m + 1)` splits via
`BooleanFunction.directSumBent` into `BooleanFunction.innerProdBent m` and
`BooleanFunction.andTwoBent`. -/
@[simp, grind =]
lemma innerProdBent_succ (m : ℕ) (x : Fin (2 * (m + 1)) → Bool) :
    innerProdBent (m + 1) x =
      directSumBent (innerProdBent m) andTwoBent
        (x ∘ finCongr (by ring : 2 * m + 2 = 2 * (m + 1))) :=
  rfl

/-- For every $m \in \mathbb{N}$, `BooleanFunction.innerProdBent m` is a bent Boolean function on
$\mathrm{Fin}\,(2m) \to \mathrm{Bool}$. -/
theorem isBentFunction_innerProdBent (m : ℕ) : IsBentFunction (innerProdBent m) := by
  have hCongr {n₁ n₂ : ℕ} (h : n₁ = n₂) {ξ : (Fin n₁ → Bool) → Bool}
      (hξ : IsBentFunction ξ) :
      IsBentFunction (fun x : Fin n₂ → Bool ↦ ξ (x ∘ finCongr h)) := by
    subst h
    exact hξ
  induction m with
  | zero =>
    intro ω
    rw [walshHadamardTransform_def]
    simp [innerProdBent_zero, Finset.univ_unique]
  | succ m ih =>
    exact hCongr (by ring : 2 * m + 2 = 2 * (m + 1))
      (isBentFunction_directSumBent ih isBentFunction_andTwoBent)

/-- For every $m \in \mathbb{N}$ (including $m = 0$), there exists a bent Boolean function on
$\mathrm{Fin}\,(2m) \to \mathrm{Bool}$. -/
theorem exists_isBentFunction (m : ℕ) :
    ∃ ξ : (Fin (2 * m) → Bool) → Bool, IsBentFunction ξ :=
  ⟨innerProdBent m, isBentFunction_innerProdBent m⟩

end BentConstructions

end BooleanFunction
