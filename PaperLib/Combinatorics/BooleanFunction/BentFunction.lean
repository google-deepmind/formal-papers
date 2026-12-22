module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.BooleanFunction.SymplecticForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Walsh–Hadamard Transform, Quadratic Bent Functions, and Hyperbolic Block Splitting

This module formalizes the normalized Walsh–Hadamard transform and bent Boolean functions on the
$m$-dimensional Boolean hypercube, the recursive hyperbolic-plane block decomposition over
$\mathbb{F}_2^{n+2}$, the level-set recurrence of quadratic-plus-linear forms, and the affine
Hamming weight distributions and Walsh–Hadamard bentness of Rifà–Zinoviev weight-modulo-$4$ Boolean
functions:

1. **Normalized Walsh–Hadamard transform and bent Boolean functions**:
   `BooleanFunction.walshHadamardTransform`, symmetry of `CommunicationComplexity.walshChar` across
   `BooleanFunction.boolSupport`, the unnormalized `CommunicationComplexity.walshCoeff` bridge, the
   Parseval identity `BooleanFunction.sum_walshHadamardTransform_sq`, the bentness predicate
   `BooleanFunction.IsBentFunction`, and non-bentness of constant functions for $m \ge 1$.
2. **Hyperbolic plane block splitting and quadratic-plus-linear forms**:
   the linear isomorphism `BooleanFunction.symplecticBlockSplit`
   ($\Phi_n : \mathbb{F}_2^{n+2} \simeq_{\mathbb{F}_2} \mathbb{F}_2^n \times \mathbb{F}_2^2$),
   orthogonal block splitting of `BooleanFunction.offDiagSymplecticForm`, the quadratic-plus-linear
   form `BooleanFunction.quadLinearForm` ($q_c(x) = q_{\mathrm{up}}(x) + c\,\ell_m(x)$), and its
   level-set cardinality recurrence and even-dimension spectrum $2^{m-1} \pm 2^{m/2 - 1}$.
3. **Affine Hamming weight distributions and Walsh–Hadamard bentness**:
   exact affine Hamming weight spectra of $f_{i_1, i_2}(x) + a \cdot x + b$ for odd-difference
   residue pairs ($2^{m-1} \pm 2^{m/2 - 1}$) and degree-$1$ pairs $f_{1, 3}$ and $f_{0, 2}$
   ($\{0, 2^{m-1}\}$ and $\{2^{m-1}, 2^m\}$), the coordinate encoding equivalence
   `BooleanFunction.boolVecEquivZMod2`, the unnormalized Walsh–Hamming weight identity
   `BooleanFunction.sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm`, and bentness of
   weight-modulo-$4$ Boolean functions `BooleanFunction.isBentFunction_weightModFourBool` alongside
   nontrivial witnesses on $\mathrm{Fin}\,2 \to \mathrm{Bool}$.

## Main declarations

- `BooleanFunction.walshHadamardTransform`, `BooleanFunction.sum_walshHadamardTransform_sq`,
  `BooleanFunction.IsBentFunction`, `BooleanFunction.not_isBentFunction_const`: normalized
  Walsh–Hadamard transform, Parseval identity, bent Boolean functions, and non-bentness of constant
  functions.
- `BooleanFunction.symplecticBlockSplit`,
  `BooleanFunction.offDiagSymplecticForm_symplecticBlockSplit_symm`,
  `BooleanFunction.offDiagSymplecticForm_symplecticBlockSplit`, `BooleanFunction.quadLinearForm`,
  `BooleanFunction.quadLinearForm_symplecticBlockSplit_symm`,
  `BooleanFunction.card_filter_quadLinearForm_add_two`,
  `BooleanFunction.card_filter_quadLinearForm_even_eq`: hyperbolic-plane block decomposition and
  quadratic-plus-linear level-set recurrences.
- `BooleanFunction.hammingNorm_weightModFourBool_add_dotProduct_add_const_eq`,
  `BooleanFunction.exists_hammingNorm_weightModFourBool_add_dotProduct_eq_sub`,
  `BooleanFunction.exists_hammingNorm_weightModFourBool_add_dotProduct_eq_add`,
  `BooleanFunction.hammingNorm_weightModFourBool_one_three_add_dotProduct_eq_ite`,
  `BooleanFunction.hammingNorm_weightModFourBool_zero_two_add_dotProduct_eq_ite`: affine Hamming
  weight distributions of weight-modulo-$4$ functions.
- `BooleanFunction.boolVecEquivZMod2`,
  `BooleanFunction.sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm`,
  `BooleanFunction.sum_boolSign_weightModFourBool_mul_walshChar_eq`,
  `BooleanFunction.isBentFunction_weightModFourBool`,
  `BooleanFunction.exists_isBentFunction_fin_two`,
  `BooleanFunction.exists_not_isBentFunction_fin_two`: coordinate encoding bijection, Walsh–Hamming
  weight bridge, bentness of weight-modulo-$4$ functions, and $\mathrm{Fin}\,2 \to \mathrm{Bool}$
  witnesses.

## References

* Aniruddha Biswas, Palash Sarkar, *Influence of a Set of Variables on a Boolean Function*,
  arXiv:2107.08676 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open Finset

/-! ### Normalized Walsh–Hadamard Transform and Bent Boolean Functions -/

section WalshHadamardAndBent

variable {m : ℕ}

/-- Normalized Walsh–Hadamard transform
$\mathcal{W}_f(\omega) := 2^{-m/2} \sum_{x \in \Omega_m} \sigma(f(x))\,\chi_{S(x)}(\omega)$
of a Boolean function $f : (\mathrm{Fin}\,m \to \mathrm{Bool}) \to \mathrm{Bool}$ at frequency
$\omega : \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
noncomputable def walshHadamardTransform (f : (Fin m → Bool) → Bool) (ω : Fin m → Bool) : ℝ :=
  (2 : ℝ) ^ (-(m : ℝ) / 2) *
    ∑ x : Fin m → Bool,
      CommunicationComplexity.boolSign (f x) * CommunicationComplexity.walshChar (boolSupport x) ω

/-- Definitional unfolding of `BooleanFunction.walshHadamardTransform`. -/
lemma walshHadamardTransform_def (f : (Fin m → Bool) → Bool) (ω : Fin m → Bool) :
    walshHadamardTransform f ω =
      (2 : ℝ) ^ (-(m : ℝ) / 2) *
        ∑ x : Fin m → Bool,
          CommunicationComplexity.boolSign (f x) *
            CommunicationComplexity.walshChar (boolSupport x) ω :=
  rfl

/-- Evaluating `CommunicationComplexity.walshChar` on `BooleanFunction.boolSupport` of $x$ at
$\omega$ factors over all coordinates as $\prod_i \sigma(x_i \wedge \omega_i)$. -/
lemma walshChar_boolSupport_eq_prod (x ω : Fin m → Bool) :
    CommunicationComplexity.walshChar (boolSupport x) ω =
      ∏ i : Fin m, CommunicationComplexity.boolSign (x i && ω i) := by
  rw [CommunicationComplexity.walshChar_eq_prod_boolSign,
    ← Finset.prod_subset (Finset.subset_univ (boolSupport x))]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [mem_boolSupport_iff] at hi
    rw [hi, Bool.true_and]
  · intro i _ hi
    rw [mem_boolSupport_iff, Bool.not_eq_true] at hi
    rw [hi, Bool.false_and, CommunicationComplexity.boolSign_false]

/-- Symmetry of Walsh–Fourier characters across `BooleanFunction.boolSupport`:
$\chi_{S(x)}(\omega) = \chi_{S(\omega)}(x)$. -/
lemma walshChar_boolSupport_comm (x ω : Fin m → Bool) :
    CommunicationComplexity.walshChar (boolSupport x) ω =
      CommunicationComplexity.walshChar (boolSupport ω) x := by
  rw [walshChar_boolSupport_eq_prod, walshChar_boolSupport_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]

/-- `BooleanFunction.walshHadamardTransform` at $\omega$ equals $2^{-m/2}$ times the unnormalized
Walsh–Fourier coefficient `CommunicationComplexity.walshCoeff` of $\sigma \circ f$ at
`BooleanFunction.boolSupport` of $\omega$. -/
lemma walshHadamardTransform_eq_mul_walshCoeff (f : (Fin m → Bool) → Bool) (ω : Fin m → Bool) :
    walshHadamardTransform f ω =
      (2 : ℝ) ^ (-(m : ℝ) / 2) *
        CommunicationComplexity.walshCoeff (fun x ↦ CommunicationComplexity.boolSign (f x))
          (boolSupport ω) := by
  rw [walshHadamardTransform_def, CommunicationComplexity.walshCoeff_def]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [walshChar_boolSupport_comm]

/-- Parseval identity for `BooleanFunction.walshHadamardTransform`:
$\sum_{\omega \in \Omega_m} \mathcal{W}_f(\omega)^2 = 2^m$. -/
theorem sum_walshHadamardTransform_sq (f : (Fin m → Bool) → Bool) :
    (∑ ω : Fin m → Bool, (walshHadamardTransform f ω) ^ 2) = (2 : ℝ) ^ m := by
  simp_rw [walshHadamardTransform_eq_mul_walshCoeff, mul_pow, ← Finset.mul_sum]
  have hbij :
      (∑ ω : Fin m → Bool,
          (CommunicationComplexity.walshCoeff
            (fun x ↦ CommunicationComplexity.boolSign (f x)) (boolSupport ω)) ^ 2) =
        ∑ S : Finset (Fin m),
          (CommunicationComplexity.walshCoeff
            (fun x ↦ CommunicationComplexity.boolSign (f x)) S) ^ 2 :=
    (boolSupportOrderIso (Fin m)).toEquiv.sum_comp
      (fun S ↦ (CommunicationComplexity.walshCoeff
        (fun x ↦ CommunicationComplexity.boolSign (f x)) S) ^ 2)
  rw [hbij, CommunicationComplexity.walsh_parseval]
  have hsum_one :
      (∑ x : Fin m → Bool, (CommunicationComplexity.boolSign (f x)) ^ 2) = (2 : ℝ) ^ m := by
    simp [CommunicationComplexity.boolSign_sq]
  rw [hsum_one, ← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ) / 2)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  have hexp : -(m : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(m : ℝ) := by push_cast; ring
  rw [hexp, ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul]

/-- A Boolean function $f : (\mathrm{Fin}\,m \to \mathrm{Bool}) \to \mathrm{Bool}$ is *bent* if its
normalized Walsh–Hadamard transform has unit magnitude $|\mathcal{W}_f(\omega)| = 1$ at every
frequency $\omega$. -/
def IsBentFunction (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ ω : Fin m → Bool, |walshHadamardTransform f ω| = 1

/-- Definitional unfolding of `BooleanFunction.IsBentFunction`. -/
lemma isBentFunction_def (f : (Fin m → Bool) → Bool) :
    IsBentFunction f = ∀ ω : Fin m → Bool, |walshHadamardTransform f ω| = 1 :=
  rfl

/-- Logical characterization of `BooleanFunction.IsBentFunction`. -/
@[simp, grind =]
lemma isBentFunction_iff {f : (Fin m → Bool) → Bool} :
    IsBentFunction f ↔ ∀ ω : Fin m → Bool, |walshHadamardTransform f ω| = 1 :=
  Iff.rfl

/-- For $m \ge 1$, no constant Boolean function on $\mathrm{Fin}\,m \to \mathrm{Bool}$ satisfies
`BooleanFunction.IsBentFunction`. -/
theorem not_isBentFunction_const (hm : 1 ≤ m) (b : Bool) :
    ¬ IsBentFunction (fun _ : Fin m → Bool ↦ b) := by
  intro hbent
  have h0 := hbent (fun _ ↦ false)
  rw [walshHadamardTransform_eq_mul_walshCoeff, boolSupport_const_false,
    CommunicationComplexity.walshCoeff_def] at h0
  simp only [CommunicationComplexity.walshChar_empty, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h0
  rw [abs_mul, abs_mul, CommunicationComplexity.abs_boolSign, mul_one,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
    ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h0
  have hexp : (0 : ℝ) < -(m : ℝ) / 2 + (m : ℝ) := by
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / 2 + (m : ℝ)) :=
    Real.one_lt_rpow (by norm_num) hexp
  linarith

end WalshHadamardAndBent

/-! ### Hyperbolic Plane Block Splitting and Quadratic-Plus-Linear Forms -/

section SymplecticBlockSplit

variable {m : ℕ}

/-- Recursive symplectic block decomposition
$\Phi_n : \mathbb{F}_2^{n+2} \simeq_{\mathbb{F}_2} \mathbb{F}_2^n \times \mathbb{F}_2^2$ splitting
off a $2$-dimensional hyperbolic plane by shifting the last two coordinates by
`BooleanFunction.allOnesForm` of the first $n$ coordinates. -/
def symplecticBlockSplit (n : ℕ) :
    (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) × (Fin 2 → ZMod 2) where
  toFun u := (fun i ↦ u (Fin.castAdd 2 i),
    fun j ↦ u (Fin.natAdd n j) + allOnesForm (fun i ↦ u (Fin.castAdd 2 i)))
  map_add' u v := by
    refine Prod.ext (funext fun _ ↦ rfl) (funext fun j ↦ ?_)
    have hcomp :
        allOnesForm (fun i : Fin n ↦ (u + v) (Fin.castAdd 2 i)) =
          allOnesForm (fun i ↦ u (Fin.castAdd 2 i)) +
            allOnesForm (fun i ↦ v (Fin.castAdd 2 i)) :=
      allOnesForm_add (fun i ↦ u (Fin.castAdd 2 i)) (fun i ↦ v (Fin.castAdd 2 i))
    change (u + v) (Fin.natAdd n j) + allOnesForm (fun i ↦ (u + v) (Fin.castAdd 2 i)) =
      (u (Fin.natAdd n j) + allOnesForm (fun i ↦ u (Fin.castAdd 2 i))) +
        (v (Fin.natAdd n j) + allOnesForm (fun i ↦ v (Fin.castAdd 2 i)))
    rw [hcomp, Pi.add_apply]
    ring
  map_smul' c u := by
    refine Prod.ext (funext fun _ ↦ rfl) (funext fun j ↦ ?_)
    have hcomp :
        allOnesForm (fun i : Fin n ↦ (c • u) (Fin.castAdd 2 i)) =
          c * allOnesForm (fun i ↦ u (Fin.castAdd 2 i)) :=
      allOnesForm_smul c (fun i ↦ u (Fin.castAdd 2 i))
    change (c • u) (Fin.natAdd n j) + allOnesForm (fun i ↦ (c • u) (Fin.castAdd 2 i)) =
      c * (u (Fin.natAdd n j) + allOnesForm (fun i ↦ u (Fin.castAdd 2 i)))
    rw [hcomp, Pi.smul_apply, smul_eq_mul]
    ring
  invFun p := Fin.addCases p.1 (fun j ↦ p.2 j + allOnesForm p.1)
  left_inv u := by
    ext i
    refine Fin.addCases (fun j ↦ by simp) (fun j ↦ ?_) i
    simp only [Fin.addCases_right]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv p := by
    rcases p with ⟨x, y⟩
    refine Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ ?_)
    simp only [Fin.addCases_left, Fin.addCases_right, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]

/-- Evaluating `BooleanFunction.symplecticBlockSplit` on $u \in \mathbb{F}_2^{n+2}$. -/
@[simp, grind =]
lemma symplecticBlockSplit_apply {n : ℕ} (u : Fin (n + 2) → ZMod 2) :
    symplecticBlockSplit n u =
      (fun i ↦ u (Fin.castAdd 2 i),
        fun j ↦ u (Fin.natAdd n j) + allOnesForm (fun i ↦ u (Fin.castAdd 2 i))) :=
  rfl

/-- Evaluating the inverse of `BooleanFunction.symplecticBlockSplit` on
$(x, y) \in \mathbb{F}_2^n \times \mathbb{F}_2^2$. -/
@[simp, grind =]
lemma symplecticBlockSplit_symm_apply {n : ℕ} (p : (Fin n → ZMod 2) × (Fin 2 → ZMod 2)) :
    (symplecticBlockSplit n).symm p = Fin.addCases p.1 (fun j ↦ p.2 j + allOnesForm p.1) :=
  rfl

private lemma allOnesForm_addCases {n : ℕ} (x : Fin n → ZMod 2) (y : Fin 2 → ZMod 2) :
    allOnesForm (Fin.addCases x y) = allOnesForm x + (y 0 + y 1) := by
  rw [allOnesForm_def, allOnesForm_def, Fin.sum_univ_add, Fin.sum_univ_two]
  simp

/-- Under the inverse of `BooleanFunction.symplecticBlockSplit`, the off-diagonal symplectic form on
$\mathbb{F}_2^{n+2}$ decomposes into the orthogonal direct sum of
`BooleanFunction.offDiagSymplecticForm` on $\mathbb{F}_2^n$ and the hyperbolic plane form
$y_0 y'_1 + y_1 y'_0$ on $\mathbb{F}_2^2$. -/
theorem offDiagSymplecticForm_symplecticBlockSplit_symm {n : ℕ}
    (p q : (Fin n → ZMod 2) × (Fin 2 → ZMod 2)) :
    offDiagSymplecticForm (n + 2) ((symplecticBlockSplit n).symm p)
        ((symplecticBlockSplit n).symm q) =
      offDiagSymplecticForm n p.1 q.1 + (p.2 0 * q.2 1 + p.2 1 * q.2 0) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  rw [symplecticBlockSplit_symm_apply, symplecticBlockSplit_symm_apply,
    offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct,
    offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct]
  dsimp only
  have hdot (u u' : Fin n → ZMod 2) (v v' : Fin 2 → ZMod 2) :
      dotProduct (Fin.addCases u v) (Fin.addCases u' v') =
        dotProduct u u' + (v 0 * v' 0 + v 1 * v' 1) := by
    simp [dotProduct, Fin.sum_univ_add, Fin.sum_univ_two]
  rw [allOnesForm_addCases, allOnesForm_addCases, hdot]
  generalize allOnesForm x = a, allOnesForm x' = a', dotProduct x x' = d,
    y 0 = y0, y 1 = y1, y' 0 = y0', y' 1 = y1'
  fin_cases a <;> fin_cases a' <;> fin_cases d <;>
    fin_cases y0 <;> fin_cases y1 <;> fin_cases y0' <;> fin_cases y1' <;> rfl

/-- Evaluating `BooleanFunction.offDiagSymplecticForm` on $\mathbb{F}_2^{n+2}$ decomposes via
`BooleanFunction.symplecticBlockSplit` into `BooleanFunction.offDiagSymplecticForm` on the first
$n$ coordinates plus the hyperbolic plane form on the last two coordinates. -/
theorem offDiagSymplecticForm_symplecticBlockSplit {n : ℕ} (u v : Fin (n + 2) → ZMod 2) :
    offDiagSymplecticForm (n + 2) u v =
      offDiagSymplecticForm n (symplecticBlockSplit n u).1 (symplecticBlockSplit n v).1 +
        ((symplecticBlockSplit n u).2 0 * (symplecticBlockSplit n v).2 1 +
         (symplecticBlockSplit n u).2 1 * (symplecticBlockSplit n v).2 0) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    offDiagSymplecticForm_symplecticBlockSplit_symm
      (symplecticBlockSplit n u) (symplecticBlockSplit n v)

/-- The quadratic-plus-linear Boolean form $q_c(x) := q_{\mathrm{up}}(x) + c\,\ell_m(x)$ on
$\mathbb{F}_2^m$. -/
def quadLinearForm {m : ℕ} (c : ZMod 2) (x : Fin m → ZMod 2) : ZMod 2 :=
  quadUpperForm x + c * allOnesForm x

/-- Evaluating `BooleanFunction.quadLinearForm` at $c$ and $x$. -/
@[simp, grind =]
lemma quadLinearForm_apply {m : ℕ} (c : ZMod 2) (x : Fin m → ZMod 2) :
    quadLinearForm c x = quadUpperForm x + c * allOnesForm x :=
  rfl

private lemma quadLinearForm_add (c : ZMod 2) (u v : Fin m → ZMod 2) :
    quadLinearForm c (u + v) =
      quadLinearForm c u + quadLinearForm c v + offDiagSymplecticForm m u v := by
  rw [quadLinearForm_apply, quadLinearForm_apply, quadLinearForm_apply, quadUpperForm_add,
    allOnesForm_add]
  ring

private lemma addCases_castSucc_castSucc {n : ℕ} (x : Fin n → ZMod 2) (y : Fin 2 → ZMod 2) :
    ((Fin.addCases x y : Fin (n + 2) → ZMod 2) ∘ Fin.castSucc) ∘ Fin.castSucc = x := by
  ext i
  exact @Fin.addCases_left n 2 (fun _ ↦ ZMod 2) x y i

private lemma addCases_castSucc_last {n : ℕ} (x : Fin n → ZMod 2) (y : Fin 2 → ZMod 2) :
    ((Fin.addCases x y : Fin (n + 2) → ZMod 2) ∘ Fin.castSucc) (Fin.last n) = y 0 := by
  have h : Fin.castSucc (Fin.last n) = Fin.natAdd n (0 : Fin 2) := by ext; simp
  rw [Function.comp_apply, h, Fin.addCases_right]

private lemma addCases_last_add_one {n : ℕ} (x : Fin n → ZMod 2) (y : Fin 2 → ZMod 2) :
    @Fin.addCases n 2 (fun _ ↦ ZMod 2) x y (Fin.last (n + 1)) = y 1 := by
  have h : Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) := by ext; simp
  rw [h, Fin.addCases_right]

private lemma quadUpperForm_addCases {n : ℕ} (x : Fin n → ZMod 2) (y : Fin 2 → ZMod 2) :
    quadUpperForm (Fin.addCases x y) =
      quadUpperForm x + allOnesForm x * (y 0 + y 1) + y 0 * y 1 := by
  rw [quadUpperForm_snoc (Fin.addCases x y : Fin (n + 2) → ZMod 2),
    quadUpperForm_snoc ((Fin.addCases x y : Fin (n + 2) → ZMod 2) ∘ Fin.castSucc),
    allOnesForm_snoc ((Fin.addCases x y : Fin (n + 2) → ZMod 2) ∘ Fin.castSucc),
    addCases_castSucc_castSucc, addCases_castSucc_last, addCases_last_add_one]
  ring

/-- Under the inverse of `BooleanFunction.symplecticBlockSplit`, `BooleanFunction.quadLinearForm`
at $c$ on $\mathbb{F}_2^{n+2}$ decomposes into `BooleanFunction.quadLinearForm` at $c + 1$ on
$\mathbb{F}_2^n$ plus the plane quadratic form $y_0 y_1 + c(y_0 + y_1)$. -/
theorem quadLinearForm_symplecticBlockSplit_symm {n : ℕ} (c : ZMod 2)
    (x : Fin n → ZMod 2) (y : Fin 2 → ZMod 2) :
    quadLinearForm c ((symplecticBlockSplit n).symm (x, y)) =
      quadLinearForm (c + 1) x + (y 0 * y 1 + c * (y 0 + y 1)) := by
  rw [symplecticBlockSplit_symm_apply, quadLinearForm_apply, quadLinearForm_apply]
  dsimp only
  rw [quadUpperForm_addCases, allOnesForm_addCases]
  generalize quadUpperForm x = q, allOnesForm x = a, y 0 = y0, y 1 = y1
  fin_cases q <;> fin_cases a <;> fin_cases y0 <;> fin_cases y1 <;> fin_cases c <;> rfl

private lemma card_filter_plane_quadLinearForm (a c b : ZMod 2) :
    #{y : Fin 2 → ZMod 2 | a + (y 0 * y 1 + c * (y 0 + y 1)) = b} =
      1 + (if a = b + c then 2 else 0) := by
  fin_cases a <;> fin_cases c <;> fin_cases b <;> decide

/-- Exact recurrence for the level-set cardinalities of `BooleanFunction.quadLinearForm` on
$\mathbb{F}_2^{n+2}$:
$|\{u \in \mathbb{F}_2^{n+2} \mid q_c(u) = b\}| =
2^n + 2\,|\{x \in \mathbb{F}_2^n \mid q_{c+1}(x) = b + c\}|$. -/
theorem card_filter_quadLinearForm_add_two (n : ℕ) (c b : ZMod 2) :
    #{u : Fin (n + 2) → ZMod 2 | quadLinearForm c u = b} =
      2 ^ n + 2 * #{x : Fin n → ZMod 2 | quadLinearForm (c + 1) x = b + c} := by
  rw [Finset.card_filter,
    ← Equiv.sum_comp (symplecticBlockSplit n).symm.toEquiv
      (fun u ↦ if quadLinearForm c u = b then 1 else 0), Fintype.sum_prod_type]
  have hinner (x : Fin n → ZMod 2) :
      (∑ y : Fin 2 → ZMod 2,
          if quadLinearForm c ((symplecticBlockSplit n).symm.toEquiv (x, y)) = b then 1 else 0) =
        1 + (if quadLinearForm (c + 1) x = b + c then 2 else 0) := by
    simp only [LinearEquiv.coe_toEquiv, quadLinearForm_symplecticBlockSplit_symm,
      ← Finset.card_filter]
    exact card_filter_plane_quadLinearForm (quadLinearForm (c + 1) x) c b
  have htwo (x : Fin n → ZMod 2) :
      (if quadLinearForm (c + 1) x = b + c then 2 else 0) =
        2 * (if quadLinearForm (c + 1) x = b + c then 1 else 0) := by
    split_ifs <;> rfl
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, smul_eq_mul, mul_one, htwo, ← Finset.mul_sum,
    ← Finset.card_filter]

private lemma card_filter_quadLinearForm_two (c b : ZMod 2) :
    #{x : Fin 2 → ZMod 2 | quadLinearForm c x = b} = if b = c then 3 else 1 := by
  have h0 := card_filter_quadLinearForm_add_two 0 c b
  have hzero (c' b' : ZMod 2) :
      #{x : Fin 0 → ZMod 2 | quadLinearForm c' x = b'} = if b' = 0 then 1 else 0 := by
    have hq0 : ∀ x : Fin 0 → ZMod 2, quadLinearForm c' x = 0 := fun x ↦ by
      rw [Subsingleton.elim x 0, quadLinearForm_apply, quadUpperForm_zero, allOnesForm_zero,
        mul_zero, add_zero]
    simp_rw [hq0]
    fin_cases b' <;> decide
  rw [h0, hzero]
  fin_cases c <;> fin_cases b <;> decide

private lemma quadLinearForm_card_rec_sub {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) + 2 * (2 ^ (2 * k - 1) - 2 ^ (k - 1)) =
      2 ^ (2 * (k + 1) - 1) - 2 ^ (k + 1 - 1) := by
  have h1 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), pow_succ']
  have h2 : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
    rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add, mul_comm]
    rfl
  have h3 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  have h4 : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma quadLinearForm_card_rec_add {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) + 2 * (2 ^ (2 * k - 1) + 2 ^ (k - 1)) =
      2 ^ (2 * (k + 1) - 1) + 2 ^ (k + 1 - 1) := by
  have h1 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), pow_succ']
  have h2 : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
    rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add, mul_comm]
    rfl
  have h3 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  omega

private lemma card_filter_quadLinearForm_two_mul_eq {k : ℕ} (hk : 1 ≤ k) (c b : ZMod 2) :
    #{x : Fin (2 * k) → ZMod 2 | quadLinearForm c x = b} = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∨
      #{x : Fin (2 * k) → ZMod 2 | quadLinearForm c x = b} = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  induction k generalizing c b with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [card_filter_quadLinearForm_two]
      by_cases hbc : b = c <;> simp [hbc]
    · have hk1 : 1 ≤ k := by omega
      have hrec : #{u : Fin (2 * (k + 1)) → ZMod 2 | quadLinearForm c u = b} =
          2 ^ (2 * k) + 2 * #{x : Fin (2 * k) → ZMod 2 | quadLinearForm (c + 1) x = b + c} :=
        card_filter_quadLinearForm_add_two (2 * k) c b
      rcases ih hk1 (c + 1) (b + c) with hsub | hadd
      · exact Or.inl (by rw [hrec, hsub, quadLinearForm_card_rec_sub hk1])
      · exact Or.inr (by rw [hrec, hadd, quadLinearForm_card_rec_add hk1])

private lemma exists_card_filter_quadLinearForm_two_mul_eq_sub {k : ℕ} (hk : 1 ≤ k) (c : ZMod 2) :
    ∃ b : ZMod 2,
      #{x : Fin (2 * k) → ZMod 2 | quadLinearForm c x = b} = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  induction k generalizing c with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨c + 1, ?_⟩
      rw [card_filter_quadLinearForm_two]
      fin_cases c <;> decide
    · have hk1 : 1 ≤ k := by omega
      rcases ih hk1 (c + 1) with ⟨b', hb'⟩
      have hrec : #{u : Fin (2 * (k + 1)) → ZMod 2 | quadLinearForm c u = b' + c} =
          2 ^ (2 * k) + 2 * #{x : Fin (2 * k) → ZMod 2 | quadLinearForm (c + 1) x = b' + c + c} :=
        card_filter_quadLinearForm_add_two (2 * k) c (b' + c)
      exact ⟨b' + c, by
        rw [hrec, add_assoc, CharTwo.add_self_eq_zero, add_zero, hb',
          quadLinearForm_card_rec_sub hk1]⟩

private lemma exists_card_filter_quadLinearForm_two_mul_eq_add {k : ℕ} (hk : 1 ≤ k) (c : ZMod 2) :
    ∃ b : ZMod 2,
      #{x : Fin (2 * k) → ZMod 2 | quadLinearForm c x = b} = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  induction k generalizing c with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨c, ?_⟩
      rw [card_filter_quadLinearForm_two]
      simp
    · have hk1 : 1 ≤ k := by omega
      rcases ih hk1 (c + 1) with ⟨b', hb'⟩
      have hrec : #{u : Fin (2 * (k + 1)) → ZMod 2 | quadLinearForm c u = b' + c} =
          2 ^ (2 * k) + 2 * #{x : Fin (2 * k) → ZMod 2 | quadLinearForm (c + 1) x = b' + c + c} :=
        card_filter_quadLinearForm_add_two (2 * k) c (b' + c)
      exact ⟨b' + c, by
        rw [hrec, add_assoc, CharTwo.add_self_eq_zero, add_zero, hb',
          quadLinearForm_card_rec_add hk1]⟩

/-- For even $m \ge 2$ and any $c, b \in \mathbb{F}_2$, the cardinality of
$\{x \in \mathbb{F}_2^m \mid q_c(x) = b\}$ is either $2^{m-1} - 2^{m/2 - 1}$ or
$2^{m-1} + 2^{m/2 - 1}$. -/
theorem card_filter_quadLinearForm_even_eq (hm : Even m) (hm2 : 2 ≤ m) (c b : ZMod 2) :
    #{x : Fin m → ZMod 2 | quadLinearForm c x = b} = 2 ^ (m - 1) - 2 ^ (m / 2 - 1) ∨
      #{x : Fin m → ZMod 2 | quadLinearForm c x = b} = 2 ^ (m - 1) + 2 ^ (m / 2 - 1) := by
  rcases hm with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  have hmul : k + k = 2 * k := by omega
  rw [hdiv, hmul]
  exact card_filter_quadLinearForm_two_mul_eq (by omega) c b

/-- For even $m \ge 2$ and any $c, b \in \mathbb{F}_2$, the level set
$\{v \in \mathbb{F}_2^m \mid q_c(v) = b\}$ is nonempty. -/
theorem exists_quadLinearForm_eq (hm : Even m) (hm2 : 2 ≤ m) (c b : ZMod 2) :
    ∃ v : Fin m → ZMod 2, quadLinearForm c v = b := by
  have hpos : 0 < #{x : Fin m → ZMod 2 | quadLinearForm c x = b} := by
    have hpos0 : 0 < 2 ^ (m / 2 - 1) := Nat.pos_of_ne_zero (by positivity)
    have hlt : 2 ^ (m / 2 - 1) < 2 ^ (m - 1) :=
      (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
    rcases card_filter_quadLinearForm_even_eq hm hm2 c b with hsub | hadd <;> omega
  rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-! ### Affine Hamming Weight Distributions and Walsh–Hadamard Bentness -/

private lemma weightModFourBool_eq_quadLinearForm_add {i₁ i₂ : ZMod 4}
    (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) (x : Fin m → ZMod 2) :
    weightModFourBool i₁ i₂ x =
      quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) x + weightModFourConst i₁ i₂ := by
  rw [weightModFourBool_eq_quadUpperForm_add hi x, quadLinearForm_apply]
  split_ifs <;> ring

private lemma hammingNorm_weightModFourBool_add_dotProduct_add_const_eq_card_filter
    (hm : Even m) {i₁ i₂ : ZMod 4} (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3)
    (a : Fin m → ZMod 2) (b : ZMod 2) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool i₁ i₂ x + dotProduct a x + b) =
      #{x : Fin m → ZMod 2 | quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) x =
        quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) (symplecticDualVec a) +
          weightModFourConst i₁ i₂ + b + 1} := by
  have hshift (x : Fin m → ZMod 2) :
      (weightModFourBool i₁ i₂ x + dotProduct a x + b ≠ 0) ↔
        quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) (x + symplecticDualVec a) =
          quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) (symplecticDualVec a) +
            weightModFourConst i₁ i₂ + b + 1 := by
    rw [weightModFourBool_eq_quadLinearForm_add hi x,
      ← offDiagSymplecticForm_symplecticDualVec_right hm x a,
      quadLinearForm_add (if i₁ + i₂ = 3 then 1 else 0) x (symplecticDualVec a)]
    generalize quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) x = qx,
      quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) (symplecticDualVec a) = qv,
      offDiagSymplecticForm m x (symplecticDualVec a) = s, weightModFourConst i₁ i₂ = w
    fin_cases qx <;> fin_cases qv <;> fin_cases s <;> fin_cases w <;> fin_cases b <;> decide
  rw [hammingNorm, Finset.card_filter, Finset.card_filter]
  simp_rw [hshift]
  exact Equiv.sum_comp (Equiv.addRight (symplecticDualVec a)) (fun u ↦
    if quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) u =
      quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) (symplecticDualVec a) +
        weightModFourConst i₁ i₂ + b + 1 then 1 else 0)

/-- For even $m \ge 2$ and $i_1 - i_2 \in \{1, 3\} \subseteq \mathrm{ZMod}\,4$, the Hamming weight
of $x \mapsto f_{i_1, i_2}(x) + a \cdot x + b$ on $\mathbb{F}_2^m$ is always either
$2^{m-1} - 2^{m/2 - 1}$ or $2^{m-1} + 2^{m/2 - 1}$. -/
theorem hammingNorm_weightModFourBool_add_dotProduct_add_const_eq
    (hm : Even m) (hm2 : 2 ≤ m) {i₁ i₂ : ZMod 4} (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3)
    (a : Fin m → ZMod 2) (b : ZMod 2) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool i₁ i₂ x + dotProduct a x + b) =
        2 ^ (m - 1) - 2 ^ (m / 2 - 1) ∨
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool i₁ i₂ x + dotProduct a x + b) =
        2 ^ (m - 1) + 2 ^ (m / 2 - 1) := by
  rw [hammingNorm_weightModFourBool_add_dotProduct_add_const_eq_card_filter hm hi a b]
  exact card_filter_quadLinearForm_even_eq hm hm2 _ _

private lemma zmod_two_add_const_cancel_one (d w : ZMod 2) : d + w + 1 + w + 0 + 1 = d := by
  fin_cases d <;> fin_cases w <;> rfl

private lemma exists_hammingNorm_weightModFourBool_add_dotProduct_eq_of_card_filter
    (hm : Even m) (hm2 : 2 ≤ m) {i₁ i₂ : ZMod 4} (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) {N : ℕ}
    (hex : ∃ d : ZMod 2,
      #{x : Fin m → ZMod 2 | quadLinearForm (if i₁ + i₂ = 3 then 1 else 0) x = d} = N) :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool i₁ i₂ x + dotProduct a x) = N := by
  rcases hex with ⟨d, hd⟩
  rcases exists_quadLinearForm_eq hm hm2 (if i₁ + i₂ = 3 then 1 else 0)
    (d + weightModFourConst i₁ i₂ + 1) with ⟨v, hv⟩
  have h0 : (fun x : Fin m → ZMod 2 ↦
      weightModFourBool i₁ i₂ x + dotProduct (symplecticDualVec v) x) =
    (fun x : Fin m → ZMod 2 ↦
      weightModFourBool i₁ i₂ x + dotProduct (symplecticDualVec v) x + 0) := by
    ext x
    simp
  exact ⟨symplecticDualVec v, by
    rw [h0, hammingNorm_weightModFourBool_add_dotProduct_add_const_eq_card_filter hm hi,
      symplecticDualVec_symplecticDualVec hm, hv, zmod_two_add_const_cancel_one, hd]⟩

/-- For even $m \ge 2$ and $i_1 - i_2 \in \{1, 3\} \subseteq \mathrm{ZMod}\,4$, there exists
$a \in \mathbb{F}_2^m$ such that $x \mapsto f_{i_1, i_2}(x) + a \cdot x$ has Hamming weight
$2^{m-1} - 2^{m/2 - 1}$. -/
theorem exists_hammingNorm_weightModFourBool_add_dotProduct_eq_sub
    (hm : Even m) (hm2 : 2 ≤ m) {i₁ i₂ : ZMod 4} (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool i₁ i₂ x + dotProduct a x) =
        2 ^ (m - 1) - 2 ^ (m / 2 - 1) := by
  refine exists_hammingNorm_weightModFourBool_add_dotProduct_eq_of_card_filter hm hm2 hi ?_
  rcases hm with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  have hmul : k + k = 2 * k := by omega
  rw [hdiv, hmul]
  exact exists_card_filter_quadLinearForm_two_mul_eq_sub (by omega) _

/-- For even $m \ge 2$ and $i_1 - i_2 \in \{1, 3\} \subseteq \mathrm{ZMod}\,4$, there exists
$a \in \mathbb{F}_2^m$ such that $x \mapsto f_{i_1, i_2}(x) + a \cdot x$ has Hamming weight
$2^{m-1} + 2^{m/2 - 1}$. -/
theorem exists_hammingNorm_weightModFourBool_add_dotProduct_eq_add
    (hm : Even m) (hm2 : 2 ≤ m) {i₁ i₂ : ZMod 4} (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool i₁ i₂ x + dotProduct a x) =
        2 ^ (m - 1) + 2 ^ (m / 2 - 1) := by
  refine exists_hammingNorm_weightModFourBool_add_dotProduct_eq_of_card_filter hm hm2 hi ?_
  rcases hm with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  have hmul : k + k = 2 * k := by omega
  rw [hdiv, hmul]
  exact exists_card_filter_quadLinearForm_two_mul_eq_add (by omega) _

private lemma hammingNorm_dotProduct_add_const_of_ne_zero {u : Fin m → ZMod 2} (hu : u ≠ 0)
    (b : ZMod 2) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ dotProduct u x + b) = 2 ^ (m - 1) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ hu (by subst h; exact Subsingleton.elim _ _)
  have hex : ∃ j : Fin m, u j = 1 := by
    by_contra! h
    apply hu
    ext j
    have hj : u j ≠ 1 := h j
    rw [Pi.zero_apply]
    generalize u j = a at hj ⊢
    fin_cases a
    · rfl
    · exact absurd rfl hj
  rcases hex with ⟨j, hj⟩
  let e : Fin m → ZMod 2 := Pi.single j 1
  have hue : dotProduct u e = 1 := by simp [e, hj]
  have hbij : #{x : Fin m → ZMod 2 | dotProduct u x + b = 0} =
      #{x : Fin m → ZMod 2 | ¬ (dotProduct u x + b = 0)} := by
    refine Finset.card_bij (fun x _ ↦ x + e) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun y hy ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [dotProduct_add, hue]
      generalize dotProduct u x = a at hx ⊢
      fin_cases a <;> fin_cases b <;> revert hx <;> decide
    · simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨y + e, ?_, by ext i; simp [add_assoc, CharTwo.add_self_eq_zero]⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [dotProduct_add, hue]
      generalize dotProduct u y = a at hy ⊢
      fin_cases a <;> fin_cases b <;> revert hy <;> decide
  have hsum := Finset.card_filter_add_card_filter_not
    (fun x : Fin m → ZMod 2 ↦ dotProduct u x + b = 0) (s := (univ : Finset (Fin m → ZMod 2)))
  rw [hammingNorm]
  dsimp only [ne_eq]
  rw [hbij, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ, mul_two]
  omega

private lemma add_ones_ne_zero_of_ne {a : Fin m → ZMod 2} (ha : a ≠ fun _ ↦ 1) :
    (a + fun _ ↦ 1) ≠ 0 := by
  intro h0
  apply ha
  ext j
  have hj := congr_fun h0 j
  simp only [Pi.add_apply, Pi.zero_apply] at hj
  generalize a j = z at hj ⊢
  fin_cases z
  · exact absurd hj one_ne_zero
  · rfl

/-- Exact Hamming weight of $x \mapsto f_{1, 3}(x) + a \cdot x$ on $\mathbb{F}_2^m$: equal to $0$
when $a = \mathbf{1}_m$ and $2^{m-1}$ when $a \ne \mathbf{1}_m$. -/
theorem hammingNorm_weightModFourBool_one_three_add_dotProduct_eq_ite (a : Fin m → ZMod 2) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool 1 3 x + dotProduct a x) =
      if a = (fun _ ↦ 1) then 0 else 2 ^ (m - 1) := by
  have hfun : (fun x : Fin m → ZMod 2 ↦ weightModFourBool 1 3 x + dotProduct a x) =
      (fun x : Fin m → ZMod 2 ↦ dotProduct (a + fun _ ↦ 1) x + 0) := by
    ext x
    rw [weightModFourBool_one_three, allOnesForm_eq_dotProduct_ones, add_dotProduct,
      add_comm (dotProduct a x), add_zero]
  rw [hfun]
  by_cases ha : a = fun _ ↦ 1
  · subst ha
    simp [CharTwo.add_self_eq_zero, dotProduct, hammingNorm]
  · simp only [ha, ↓reduceIte]
    exact hammingNorm_dotProduct_add_const_of_ne_zero (add_ones_ne_zero_of_ne ha) 0

/-- Exact Hamming weight of $x \mapsto f_{0, 2}(x) + a \cdot x$ on $\mathbb{F}_2^m$: equal to $2^m$
when $a = \mathbf{1}_m$ and $2^{m-1}$ when $a \ne \mathbf{1}_m$. -/
theorem hammingNorm_weightModFourBool_zero_two_add_dotProduct_eq_ite (a : Fin m → ZMod 2) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool 0 2 x + dotProduct a x) =
      if a = (fun _ ↦ 1) then 2 ^ m else 2 ^ (m - 1) := by
  have hfun : (fun x : Fin m → ZMod 2 ↦ weightModFourBool 0 2 x + dotProduct a x) =
      (fun x : Fin m → ZMod 2 ↦ dotProduct (a + fun _ ↦ 1) x + 1) := by
    ext x
    rw [weightModFourBool_zero_two, allOnesForm_eq_dotProduct_ones, add_dotProduct]
    ring
  rw [hfun]
  by_cases ha : a = fun _ ↦ 1
  · subst ha
    simp [CharTwo.add_self_eq_zero, dotProduct, hammingNorm]
  · simp only [ha, ↓reduceIte]
    exact hammingNorm_dotProduct_add_const_of_ne_zero (add_ones_ne_zero_of_ne ha) 1

/-- The Hamming weight $0$ is achieved by $x \mapsto f_{1, 3}(x) + a \cdot x$ at
$a = \mathbf{1}_m$. -/
theorem exists_hammingNorm_weightModFourBool_one_three_eq_zero :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool 1 3 x + dotProduct a x) = 0 :=
  ⟨fun _ ↦ 1, by rw [hammingNorm_weightModFourBool_one_three_add_dotProduct_eq_ite]; simp⟩

private lemma zero_ne_allOnes_of_pos (hm : 1 ≤ m) : (0 : Fin m → ZMod 2) ≠ (fun _ ↦ 1) :=
  fun h0 ↦ zero_ne_one (congr_fun h0 ⟨0, hm⟩)

/-- For $m \ge 1$, the Hamming weight $2^{m-1}$ is achieved by $x \mapsto f_{1, 3}(x) + a \cdot x$
at $a = 0$. -/
theorem exists_hammingNorm_weightModFourBool_one_three_eq_two_pow (hm : 1 ≤ m) :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool 1 3 x + dotProduct a x) =
        2 ^ (m - 1) :=
  ⟨0, by
    rw [hammingNorm_weightModFourBool_one_three_add_dotProduct_eq_ite, ite_eq_right_iff]
    exact fun h0 ↦ False.elim (zero_ne_allOnes_of_pos hm h0)⟩

/-- For $m \ge 1$, the Hamming weight $2^{m-1}$ is achieved by $x \mapsto f_{0, 2}(x) + a \cdot x$
at $a = 0$. -/
theorem exists_hammingNorm_weightModFourBool_zero_two_eq_two_pow (hm : 1 ≤ m) :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool 0 2 x + dotProduct a x) =
        2 ^ (m - 1) :=
  ⟨0, by
    rw [hammingNorm_weightModFourBool_zero_two_add_dotProduct_eq_ite, ite_eq_right_iff]
    exact fun h0 ↦ False.elim (zero_ne_allOnes_of_pos hm h0)⟩

/-- The Hamming weight $2^m$ is achieved by $x \mapsto f_{0, 2}(x) + a \cdot x$ at
$a = \mathbf{1}_m$. -/
theorem exists_hammingNorm_weightModFourBool_zero_two_eq_two_pow_full :
    ∃ a : Fin m → ZMod 2,
      hammingNorm (fun x : Fin m → ZMod 2 ↦ weightModFourBool 0 2 x + dotProduct a x) = 2 ^ m :=
  ⟨fun _ ↦ 1, by rw [hammingNorm_weightModFourBool_zero_two_add_dotProduct_eq_ite]; simp⟩

/-- Coordinate encoding equivalence
$\iota_m : (\mathrm{Fin}\,m \to \mathrm{Bool}) \simeq (\mathrm{Fin}\,m \to \mathrm{ZMod}\,2)$
mapping `true` to $1$ and `false` to $0$. -/
def boolVecEquivZMod2 (m : ℕ) : (Fin m → Bool) ≃ (Fin m → ZMod 2) where
  toFun x i := if x i then 1 else 0
  invFun u i := u i == 1
  left_inv x := by
    ext i
    dsimp only
    cases x i <;> rfl
  right_inv u := by
    ext i
    dsimp only
    have hz : ∀ z : ZMod 2, (if (z == 1) = true then (1 : ZMod 2) else 0) = z := by decide
    exact hz (u i)

/-- Evaluating `BooleanFunction.boolVecEquivZMod2` at coordinate $i$. -/
@[simp, grind =]
lemma boolVecEquivZMod2_apply (x : Fin m → Bool) (i : Fin m) :
    boolVecEquivZMod2 m x i = if x i then 1 else 0 :=
  rfl

/-- Evaluating the inverse of `BooleanFunction.boolVecEquivZMod2` at coordinate $i$. -/
@[simp, grind =]
lemma boolVecEquivZMod2_symm_apply (u : Fin m → ZMod 2) (i : Fin m) :
    (boolVecEquivZMod2 m).symm u i = (u i == 1) :=
  rfl

/-- Under `BooleanFunction.boolVecEquivZMod2`, the unnormalized Walsh character sum of
$\xi_g(x) = (g(\iota_m(x)) == 1)$ at $\omega \in \{0, 1\}^m$ equals
$2^m - 2\,\mathrm{wt}_H(u \mapsto g(u) + \iota_m(\omega) \cdot u)$. -/
theorem sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm
    (g : (Fin m → ZMod 2) → ZMod 2) (ω : Fin m → Bool) :
    (∑ x : Fin m → Bool,
        CommunicationComplexity.boolSign (g (boolVecEquivZMod2 m x) == 1) *
          CommunicationComplexity.walshChar (boolSupport x) ω) =
      (2 : ℝ) ^ m -
        2 * (hammingNorm (fun u ↦ g u + dotProduct (boolVecEquivZMod2 m ω) u) : ℝ) := by
  have hxor : ∀ a b : ZMod 2, bne (a == 1) (b == 1) = ((a + b) == 1) := by decide
  have hprod : ∀ (s : Finset (Fin m)) (f : Fin m → ZMod 2),
      (∏ i ∈ s, CommunicationComplexity.boolSign (f i == 1)) =
        CommunicationComplexity.boolSign ((∑ i ∈ s, f i) == 1) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, show ((0 : ZMod 2) == 1) = false by decide,
        CommunicationComplexity.boolSign_false]
    | @insert j t hjt ih =>
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih,
        ← CommunicationComplexity.boolSign_bne, hxor]
  have hsum : (∑ x : Fin m → Bool,
      CommunicationComplexity.boolSign (g (boolVecEquivZMod2 m x) == 1) *
        CommunicationComplexity.walshChar (boolSupport x) ω) =
      ∑ u : Fin m → ZMod 2,
        CommunicationComplexity.boolSign ((g u + dotProduct (boolVecEquivZMod2 m ω) u) == 1) := by
    rw [← (boolVecEquivZMod2 m).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hwc : CommunicationComplexity.walshChar (boolSupport x) ω =
        CommunicationComplexity.boolSign
          (dotProduct (boolVecEquivZMod2 m ω) (boolVecEquivZMod2 m x) == 1) := by
      rw [walshChar_boolSupport_eq_prod, dotProduct, ← hprod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      rw [boolVecEquivZMod2_apply, boolVecEquivZMod2_apply]
      cases x i <;> cases ω i <;> rfl
    rw [hwc, ← CommunicationComplexity.boolSign_bne, hxor]
  have hneq : ∀ z : ZMod 2, (z == 1) = decide (z ≠ 0) := by decide
  have hpt : ∀ b : Bool,
      CommunicationComplexity.boolSign b =
        (1 : ℝ) - 2 * ((if b = true then 1 else 0 : ℕ) : ℝ) := by
    intro b
    cases b <;> norm_num [CommunicationComplexity.boolSign_false,
      CommunicationComplexity.boolSign_true]
  rw [hsum]
  simp_rw [fun u ↦ hneq (g u + dotProduct (boolVecEquivZMod2 m ω) u),
    fun u ↦ hpt (decide (g u + dotProduct (boolVecEquivZMod2 m ω) u ≠ 0)), decide_eq_true_eq,
    Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Nat.cast_sum,
    ← Finset.card_filter, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- For even $m \ge 2$ and $i_1 - i_2 \in \{1, 3\} \subseteq \mathrm{ZMod}\,4$, the unnormalized
Walsh transform of $\xi_{f_{i_1, i_2}}$ at every $\omega \in \{0, 1\}^m$ equals $\pm 2^{m/2}$. -/
theorem sum_boolSign_weightModFourBool_mul_walshChar_eq (hm : Even m) (hm2 : 2 ≤ m)
    {i₁ i₂ : ZMod 4} (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) (ω : Fin m → Bool) :
    (∑ x : Fin m → Bool,
        CommunicationComplexity.boolSign
          (weightModFourBool i₁ i₂ (boolVecEquivZMod2 m x) == 1) *
          CommunicationComplexity.walshChar (boolSupport x) ω) = (2 : ℝ) ^ (m / 2) ∨
      (∑ x : Fin m → Bool,
        CommunicationComplexity.boolSign
          (weightModFourBool i₁ i₂ (boolVecEquivZMod2 m x) == 1) *
          CommunicationComplexity.walshChar (boolSupport x) ω) = -(2 : ℝ) ^ (m / 2) := by
  rw [sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm]
  have h0 : (fun u : Fin m → ZMod 2 ↦
      weightModFourBool i₁ i₂ u + dotProduct (boolVecEquivZMod2 m ω) u) =
      (fun u ↦ weightModFourBool i₁ i₂ u + dotProduct (boolVecEquivZMod2 m ω) u + 0) := by
    ext u
    simp
  have hwt := hammingNorm_weightModFourBool_add_dotProduct_add_const_eq hm hm2 hi
    (boolVecEquivZMod2 m ω) 0
  rw [← h0] at hwt
  have hle : 2 ^ (m / 2 - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm1 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  have hm2' : 2 * (2 : ℝ) ^ (m / 2 - 1) = (2 : ℝ) ^ (m / 2) := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m / 2), pow_succ']
  rcases hwt with hsub | hadd
  · left
    rw [hsub, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hm1]
    linarith [hm2']
  · right
    rw [hadd, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hm1]
    linarith [hm2']

/-- For even $m \ge 2$ and $i_1 - i_2 \in \{1, 3\} \subseteq \mathrm{ZMod}\,4$, the Boolean
function $x \mapsto (f_{i_1, i_2}(\iota_m(x)) == 1)$ on $\mathrm{Fin}\,m \to \mathrm{Bool}$
satisfies `BooleanFunction.IsBentFunction`. -/
theorem isBentFunction_weightModFourBool (hm : Even m) (hm2 : 2 ≤ m) {i₁ i₂ : ZMod 4}
    (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) :
    IsBentFunction (fun x : Fin m → Bool ↦
      weightModFourBool i₁ i₂ (boolVecEquivZMod2 m x) == 1) := by
  intro ω
  rw [walshHadamardTransform_def]
  have hinv : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (m / 2) = 1 := by
    rcases hm with ⟨k, rfl⟩
    have hk : (k + k) / 2 = k := by omega
    have hkr : -((↑(k + k) : ℝ)) / 2 = -(k : ℝ) := by push_cast; ring
    rw [hk, hkr, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  rcases sum_boolSign_weightModFourBool_mul_walshChar_eq hm hm2 hi ω with hpos | hneg
  · rw [hpos, hinv, abs_one]
  · rw [hneg, mul_neg, hinv, abs_neg, abs_one]

/-- Positive non-vacuity witness on the nontrivial hypercube $\mathrm{Fin}\,2 \to \mathrm{Bool}$:
there exists a bent Boolean function. -/
theorem exists_isBentFunction_fin_two :
    ∃ f : (Fin 2 → Bool) → Bool, IsBentFunction f :=
  ⟨fun x ↦ weightModFourBool 2 3 (boolVecEquivZMod2 2 x) == 1,
    isBentFunction_weightModFourBool (by decide) (by decide) (by decide)⟩

/-- Negative separation witness on the nontrivial hypercube $\mathrm{Fin}\,2 \to \mathrm{Bool}$:
there exists a Boolean function that is not bent. -/
theorem exists_not_isBentFunction_fin_two :
    ∃ f : (Fin 2 → Bool) → Bool, ¬ IsBentFunction f :=
  ⟨fun _ ↦ false, not_isBentFunction_const (by decide) false⟩

end SymplecticBlockSplit

end BooleanFunction
