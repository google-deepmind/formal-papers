module

public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Walsh–Fourier Analysis, Approximate Degree, and Linear Programming Duality

This module develops Walsh–Fourier analysis on the Boolean hypercube $\Omega_n = \{0, 1\}^n$,
uniform polynomial approximation via bounded Fourier degree, and strong linear programming duality
between $\varepsilon$-approximate degree and pure high-degree dual witnesses:

1. **Boolean hypercube, sign character, coordinate flips, and XOR shifts**: `Hypercube`,
   the $\pm 1$ character `boolSign`, coordinate involutions `flipCoord` and `flipCoordEquiv`, and
   coordinatewise XOR translations `xorVec` and `xorEquiv`.
2. **Walsh–Fourier characters, orthogonality, inversion, Parseval, and Fourier degree**:
   characters `walshChar`, vertex and subset orthogonality, unnormalized and normalized Fourier
   coefficients (`walshCoeff`, `fourierCoeff`), Fourier inversion, Plancherel and Parseval
   identities, and bounded-degree subspaces (`HasDegreeLE`, `degreeLESubmodule`).
3. **Supremum norm, approximate degree, dual witnesses, and strong LP duality**: the finite-domain
   $\ell_\infty$ norm `linfNorm`, uniform $\varepsilon$-approximation `IsEpsApproxAtDegree`, dual
   witnesses `IsDualWitness`, $\varepsilon$-approximate degree `approxDegree`, and the Hahn–Banach
   duality theorems `succ_le_approxDegree_iff_exists_isDualWitness` and
   `exists_dual_witness_of_le_approxDegree`.

## Main declarations

- `CommunicationComplexity.Hypercube`, `CommunicationComplexity.boolSign`,
  `CommunicationComplexity.flipCoord`, `CommunicationComplexity.flipCoordEquiv`,
  `CommunicationComplexity.xorVec`, `CommunicationComplexity.xorEquiv`: Boolean hypercube, $\pm 1$
  character, coordinate flip involution, and XOR shift equivalence.
- `CommunicationComplexity.walshChar`, `CommunicationComplexity.walshCoeff`,
  `CommunicationComplexity.fourierCoeff`, `CommunicationComplexity.HasDegreeLE`,
  `CommunicationComplexity.degreeLESubmodule`: Walsh–Fourier characters, Fourier transforms, and
  bounded-degree submodule.
- `CommunicationComplexity.linfNorm`, `CommunicationComplexity.IsEpsApproxAtDegree`,
  `CommunicationComplexity.IsDualWitness`, `CommunicationComplexity.approxDegree`: supremum norm,
  uniform $\varepsilon$-approximation, dual witnesses, and $\varepsilon$-approximate degree.
- `CommunicationComplexity.succ_le_approxDegree_iff_exists_isDualWitness`,
  `CommunicationComplexity.exists_dual_witness_of_le_approxDegree`: strong LP duality for
  $\varepsilon$-approximate degree.
-/

@[expose] public section

namespace CommunicationComplexity

/-! ### Boolean Hypercube, Sign Character, Coordinate Flips, and XOR Translations -/

section HypercubeAndShifts

/-- The $n$-dimensional Boolean hypercube $\Omega_n := \{0, 1\}^n$, modeled as functions
$\mathrm{Fin}\,n \to \mathrm{Bool}$. -/
abbrev Hypercube (n : ℕ) : Type := Fin n → Bool

/-- The $n$-dimensional Boolean hypercube $\Omega_n$ has cardinality $2^n$. -/
lemma card_hypercube (n : ℕ) : Fintype.card (Hypercube n) = 2 ^ n := by simp

/-- The multiplicative $\pm 1$ Boolean sign character $\sigma : \mathrm{Bool} \to \mathbb{R}$
sending `false` to $1$ and `true` to $-1$. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Definitional equality unfolding `boolSign`. -/
lemma boolSign_def (b : Bool) : boolSign b = if b then -1 else 1 := rfl

/-- Evaluation of `boolSign` at `false` is $1$. -/
@[simp, grind =]
lemma boolSign_false : boolSign false = 1 := rfl

/-- Evaluation of `boolSign` at `true` is $-1$. -/
@[simp, grind =]
lemma boolSign_true : boolSign true = -1 := rfl

/-- Negating a Boolean bit negates its $\pm 1$ sign character: $\sigma(\neg b) = -\sigma(b)$. -/
@[simp, grind =]
lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign_def]

/-- Exclusive-or on `Bool` corresponds to multiplication under `boolSign`:
$\sigma(a \oplus b) = \sigma(a)\,\sigma(b)$. -/
@[simp]
lemma boolSign_bne (a b : Bool) : boolSign (bne a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign_def]

/-- Every value of `boolSign` has unit absolute value $|\sigma(b)| = 1$. -/
@[simp, grind =]
lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> simp

/-- Self-multiplication identity $\sigma(b)\,\sigma(b) = 1$. -/
@[simp, grind =]
lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> simp

/-- Unit-square identity $\sigma(b)^2 = 1$. -/
@[simp, grind =]
lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by cases b <;> simp

/-- Every value of `boolSign` is either $1$ or $-1$. -/
lemma boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp

section FixedDim

variable {n : ℕ}

/-- Coordinate flip on $\Omega_n$ negating coordinate $i$ and fixing all other coordinates. -/
def flipCoord (i : Fin n) (x : Hypercube n) : Hypercube n := Function.update x i (!x i)

/-- Definitional equality unfolding `flipCoord`. -/
lemma flipCoord_def (i : Fin n) (x : Hypercube n) :
    flipCoord i x = Function.update x i (!x i) := rfl

/-- Evaluating `flipCoord i x` at coordinate $i$ negates $x_i$. -/
@[simp, grind =]
lemma flipCoord_same (i : Fin n) (x : Hypercube n) : flipCoord i x i = !x i := by
  simp [flipCoord_def]

/-- Flipping coordinate $i$ leaves coordinate $j \ne i$ unchanged. -/
lemma flipCoord_ne {i j : Fin n} (h : j ≠ i) (x : Hypercube n) : flipCoord i x j = x j := by
  simp [flipCoord_def, h]

/-- Flipping the same coordinate $i$ twice is the identity on $\Omega_n$. -/
@[simp]
lemma flipCoord_flipCoord (i : Fin n) (x : Hypercube n) : flipCoord i (flipCoord i x) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · rw [flipCoord_ne h, flipCoord_ne h]

/-- Single-coordinate flip on $\Omega_n$ packaged as a self-inverse bijection. -/
def flipCoordEquiv (i : Fin n) : Hypercube n ≃ Hypercube n where
  toFun := flipCoord i
  invFun := flipCoord i
  left_inv := flipCoord_flipCoord i
  right_inv := flipCoord_flipCoord i

/-- Coercion of `flipCoordEquiv i` to a function equals `flipCoord i`. -/
lemma flipCoordEquiv_def (i : Fin n) : ⇑(flipCoordEquiv i) = flipCoord i := rfl

/-- Forward application of `flipCoordEquiv i`. -/
@[simp, grind =]
lemma flipCoordEquiv_apply (i : Fin n) (x : Hypercube n) : flipCoordEquiv i x = flipCoord i x := rfl

/-- Inverse application of `flipCoordEquiv i`. -/
@[simp, grind =]
lemma flipCoordEquiv_symm_apply (i : Fin n) (x : Hypercube n) :
    (flipCoordEquiv i).symm x = flipCoord i x := rfl

/-- Coordinatewise exclusive-or $(u \oplus w)(i) := \mathrm{xor}(u(i), w(i))$ on $\Omega_n$. -/
def xorVec (u w : Hypercube n) : Hypercube n := fun i ↦ bne (u i) (w i)

/-- Definitional equality unfolding `xorVec`. -/
lemma xorVec_def (u w : Hypercube n) : xorVec u w = fun i ↦ bne (u i) (w i) := rfl

/-- Coordinatewise evaluation of `xorVec`. -/
@[simp, grind =]
lemma xorVec_apply (u w : Hypercube n) (i : Fin n) : xorVec u w i = bne (u i) (w i) := rfl

/-- Commutativity of coordinatewise exclusive-or on $\Omega_n$. -/
lemma xorVec_comm (u w : Hypercube n) : xorVec u w = xorVec w u := by
  ext i
  simp only [xorVec_apply]
  cases u i <;> cases w i <;> rfl

/-- Associativity of coordinatewise exclusive-or on $\Omega_n$. -/
lemma xorVec_assoc (u v w : Hypercube n) : xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  ext i
  exact Bool.bne_assoc (u i) (v i) (w i)

/-- Left self-cancellation of coordinatewise exclusive-or: $u \oplus (u \oplus w) = w$. -/
@[simp]
lemma xorVec_cancel_left (u w : Hypercube n) : xorVec u (xorVec u w) = w := by ext i; simp

/-- Right self-cancellation of coordinatewise exclusive-or: $(w \oplus u) \oplus u = w$. -/
@[simp]
lemma xorVec_cancel_right (w u : Hypercube n) : xorVec (xorVec w u) u = w := by
  rw [xorVec_comm (xorVec w u) u, xorVec_comm w u, xorVec_cancel_left]

/-- Coordinatewise exclusive-or of $u \in \Omega_n$ with itself is the all-`false` vector. -/
@[simp]
lemma xorVec_self (u : Hypercube n) : xorVec u u = fun _ ↦ false := by ext i; simp

/-- The all-`false` vector is a right identity for coordinatewise exclusive-or on $\Omega_n$. -/
@[simp]
lemma xorVec_false_right (u : Hypercube n) : xorVec u (fun _ ↦ false) = u := by ext i; simp

private lemma xorVec_eq_false_iff (u w : Hypercube n) : (xorVec u w = fun _ ↦ false) ↔ u = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ xorVec_self u⟩
  calc
    u = xorVec u (fun _ ↦ false) := (xorVec_false_right u).symm
    _ = xorVec u (xorVec u w) := by rw [h]
    _ = w := xorVec_cancel_left u w

/-- Translation by $u \in \Omega_n$ via coordinatewise XOR as a self-inverse equivalence. -/
def xorEquiv (u : Hypercube n) : Hypercube n ≃ Hypercube n where
  toFun := xorVec u
  invFun := xorVec u
  left_inv := xorVec_cancel_left u
  right_inv := xorVec_cancel_left u

/-- Coercion of `xorEquiv u` to a function equals `xorVec u`. -/
lemma xorEquiv_def (u : Hypercube n) : ⇑(xorEquiv u) = xorVec u := rfl

/-- Forward application of `xorEquiv u`. -/
@[simp, grind =]
lemma xorEquiv_apply (u w : Hypercube n) : xorEquiv u w = xorVec u w := rfl

/-- Inverse application of `xorEquiv u`. -/
@[simp, grind =]
lemma xorEquiv_symm_apply (u w : Hypercube n) : (xorEquiv u).symm w = xorVec u w := rfl

end FixedDim

end HypercubeAndShifts

/-! ### Walsh–Fourier Characters, Orthogonality, Inversion, Parseval, and Fourier Degree -/

section WalshFourier

variable {n : ℕ}

/-- The Walsh–Fourier character $\chi_S : \Omega_n \to \mathbb{R}$ associated to a subset
$S \subseteq \{0, \dots, n - 1\}$, defined by $\chi_S(x) := \prod_{i \in S} \sigma(x_i)$. -/
def walshChar (S : Finset (Fin n)) (x : Hypercube n) : ℝ := ∏ i ∈ S, boolSign (x i)

/-- Explicit product formula $\chi_S(x) = \prod_{i \in S} \sigma(x_i)$ for `walshChar`. -/
lemma walshChar_eq_prod_boolSign (S : Finset (Fin n)) (x : Hypercube n) :
    walshChar S x = ∏ i ∈ S, boolSign (x i) := rfl

/-- The empty Walsh–Fourier character $\chi_\emptyset$ is identically $1$. -/
@[simp, grind =]
lemma walshChar_empty (x : Hypercube n) : walshChar ∅ x = 1 := by
  simp [walshChar_eq_prod_boolSign]

/-- Singleton character evaluation $\chi_{\{i\}}(x) = \sigma(x_i)$. -/
@[simp]
lemma walshChar_singleton (i : Fin n) (x : Hypercube n) : walshChar {i} x = boolSign (x i) := by
  simp [walshChar_eq_prod_boolSign]

/-- Walsh–Fourier characters factor multiplicatively across coordinatewise XOR translations:
$\chi_S(u \oplus w) = \chi_S(u)\,\chi_S(w)$. -/
lemma walshChar_xorVec (S : Finset (Fin n)) (u w : Hypercube n) :
    walshChar S (xorVec u w) = walshChar S u * walshChar S w := by
  simp only [walshChar_eq_prod_boolSign, ← Finset.prod_mul_distrib, xorVec_apply, boolSign_bne]

/-- Self-product identity $\chi_S(x)\,\chi_S(x) = 1$. -/
@[simp]
lemma walshChar_mul_self (S : Finset (Fin n)) (x : Hypercube n) :
    walshChar S x * walshChar S x = 1 := by
  simp only [walshChar_eq_prod_boolSign, ← Finset.prod_mul_distrib, boolSign_mul_self,
    Finset.prod_const_one]

/-- Unit-square identity $\chi_S(x)^2 = 1$. -/
@[simp]
lemma walshChar_sq (S : Finset (Fin n)) (x : Hypercube n) : (walshChar S x) ^ 2 = 1 := by
  rw [sq, walshChar_mul_self]

/-- Unit absolute value $|\chi_S(x)| = 1$ for every Walsh–Fourier character. -/
@[simp]
lemma abs_walshChar (S : Finset (Fin n)) (x : Hypercube n) : |walshChar S x| = 1 := by
  rw [walshChar_eq_prod_boolSign, Finset.abs_prod]
  simp

/-- Every Walsh–Fourier character takes values in $\{1, -1\}$. -/
lemma walshChar_eq_one_or_neg_one (S : Finset (Fin n)) (x : Hypercube n) :
    walshChar S x = 1 ∨ walshChar S x = -1 :=
  sq_eq_one_iff.mp (walshChar_sq S x)

/-- Flipping a coordinate $i \in S$ negates $\chi_S(x)$. -/
lemma walshChar_flipCoord_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (x : Hypercube n) : walshChar S (flipCoord i x) = -walshChar S x := by
  rw [walshChar_eq_prod_boolSign, ← Finset.mul_prod_erase S _ hi, walshChar_eq_prod_boolSign,
    ← Finset.mul_prod_erase S _ hi, flipCoord_same, boolSign_not, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by rw [flipCoord_ne (Finset.ne_of_mem_erase hj)]

/-- Flipping a coordinate $i \notin S$ leaves $\chi_S(x)$ invariant. -/
lemma walshChar_flipCoord_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (x : Hypercube n) : walshChar S (flipCoord i x) = walshChar S x := by
  simp only [walshChar_eq_prod_boolSign]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun h : j = i ↦ hi (h ▸ hj)
  rw [flipCoord_ne hji]

/-- Symmetric-difference character law $\chi_{S \triangle T}(x) = \chi_S(x)\,\chi_T(x)$. -/
lemma walshChar_symmDiff (S T : Finset (Fin n)) (x : Hypercube n) :
    walshChar (symmDiff S T) x = walshChar S x * walshChar T x := by
  have hdT : Disjoint (T \ S) (S ∩ T) :=
    Finset.inter_comm T S ▸ Finset.disjoint_sdiff_inter T S
  have hS : walshChar S x =
      (∏ i ∈ S \ T, boolSign (x i)) * ∏ i ∈ S ∩ T, boolSign (x i) := by
    rw [walshChar_eq_prod_boolSign, ← Finset.prod_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  have hT : walshChar T x =
      (∏ i ∈ T \ S, boolSign (x i)) * ∏ i ∈ S ∩ T, boolSign (x i) := by
    rw [walshChar_eq_prod_boolSign, ← Finset.prod_union hdT, Finset.inter_comm,
      Finset.sdiff_union_inter]
  have hST : walshChar (symmDiff S T) x =
      (∏ i ∈ S \ T, boolSign (x i)) * ∏ i ∈ T \ S, boolSign (x i) := by
    rw [walshChar_eq_prod_boolSign, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  have hsq : (∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) = 1 :=
    walshChar_mul_self (S ∩ T) x
  rw [hST, hS, hT]
  linear_combination -(∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) * hsq

/-- Character sum $\sum_{x \in \Omega_n} \chi_S(x) = 2^n\,\mathbf{1}_{S = \emptyset}$. -/
theorem sum_univ_walshChar_eq (S : Finset (Fin n)) :
    (∑ x : Hypercube n, walshChar S x) = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have hflip := (flipCoordEquiv i).sum_comp (walshChar S)
    simp only [flipCoordEquiv_apply, walshChar_flipCoord_of_mem hi,
      Finset.sum_neg_distrib] at hflip
    linarith

/-- Orthogonality of Walsh–Fourier characters over $\Omega_n$:
$\sum_{x \in \Omega_n} \chi_S(x)\,\chi_T(x) = 2^n\,\mathbf{1}_{S = T}$. -/
theorem sum_univ_walshChar_mul_walshChar (S T : Finset (Fin n)) :
    (∑ x : Hypercube n, walshChar S x * walshChar T x) = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [← walshChar_symmDiff]
  rw [sum_univ_walshChar_eq]
  have hiff : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  simp only [hiff]

private lemma sum_powerset_walshChar_eq (x : Hypercube n) :
    (∑ S : Finset (Fin n), walshChar S x) = if (x = fun _ ↦ false) then (2 : ℝ) ^ n else 0 := by
  have hprod : (∑ S : Finset (Fin n), walshChar S x) = ∏ i : Fin n, (1 + boolSign (x i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]; rfl
  rw [hprod]
  split_ifs with hx
  · subst hx; norm_num
  · have hex : ∃ i : Fin n, x i = true := by
      by_contra! hall
      exact hx (funext fun i ↦ by simpa using hall i)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi, boolSign_true]; ring

/-- Dual orthogonality of Walsh–Fourier characters across subsets:
$\sum_{S \subseteq [n]} \chi_S(x)\,\chi_S(y) = 2^n\,\mathbf{1}_{x = y}$. -/
theorem sum_powerset_walshChar_mul_walshChar (x y : Hypercube n) :
    (∑ S : Finset (Fin n), walshChar S x * walshChar S y) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  simp_rw [← walshChar_xorVec, sum_powerset_walshChar_eq, xorVec_eq_false_iff]

/-- Unnormalized Walsh–Fourier coefficient $\tilde{g}(S) := \sum_{x \in \Omega_n} g(x)\,\chi_S(x)$
of $g : \Omega_n \to \mathbb{R}$ at frequency subset $S$. -/
def walshCoeff (g : Hypercube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x : Hypercube n, g x * walshChar S x

/-- Definitional equality unfolding `walshCoeff`. -/
lemma walshCoeff_def (g : Hypercube n → ℝ) (S : Finset (Fin n)) :
    walshCoeff g S = ∑ x : Hypercube n, g x * walshChar S x := rfl

/-- Unnormalized Walsh–Fourier coefficient of the zero function vanishes. -/
@[simp]
lemma walshCoeff_zero (S : Finset (Fin n)) : walshCoeff (0 : Hypercube n → ℝ) S = 0 := by
  simp [walshCoeff_def]

/-- Additivity of unnormalized Walsh–Fourier coefficients. -/
lemma walshCoeff_add (g h : Hypercube n → ℝ) (S : Finset (Fin n)) :
    walshCoeff (g + h) S = walshCoeff g S + walshCoeff h S := by
  simp only [walshCoeff_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of unnormalized Walsh–Fourier coefficients. -/
lemma walshCoeff_smul (c : ℝ) (g : Hypercube n → ℝ) (S : Finset (Fin n)) :
    walshCoeff (c • g) S = c * walshCoeff g S := by
  simp only [walshCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Unnormalized Walsh–Fourier coefficient $\widetilde{\chi_S}(T) = 2^n\,\mathbf{1}_{S = T}$. -/
lemma walshCoeff_walshChar (S T : Finset (Fin n)) :
    walshCoeff (walshChar S) T = if S = T then (2 : ℝ) ^ n else 0 := by
  rw [walshCoeff_def, sum_univ_walshChar_mul_walshChar]

/-- Coefficient $\ell_1$ bound $|\tilde{g}(S)| \le \sum_{x \in \Omega_n} |g(x)|$. -/
lemma abs_walshCoeff_le_sum_abs (g : Hypercube n → ℝ) (S : Finset (Fin n)) :
    |walshCoeff g S| ≤ ∑ x : Hypercube n, |g x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_walshChar, mul_one]

/-- Unnormalized Walsh–Fourier inversion formula on $\Omega_n$:
$g(x) = 2^{-n} \sum_{S \subseteq [n]} \tilde{g}(S)\,\chi_S(x)$. -/
theorem walsh_inversion (g : Hypercube n → ℝ) (x : Hypercube n) :
    g x = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), walshCoeff g S * walshChar S x := by
  have hsum : (∑ S : Finset (Fin n), walshCoeff g S * walshChar S x) = (2 : ℝ) ^ n * g x := by
    simp_rw [walshCoeff_def, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_powerset_walshChar_mul_walshChar]
    rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · exact fun y _ hyx ↦ by simp [hyx]
    · exact fun hx ↦ absurd (Finset.mem_univ x) hx
  rw [hsum, inv_mul_cancel_left₀ (by positivity)]

/-- Unnormalized Plancherel identity on $\Omega_n$:
$\sum_{S \subseteq [n]} \tilde{g}(S)\,\tilde{h}(S) = 2^n \sum_{x \in \Omega_n} g(x)\,h(x)$. -/
theorem walsh_plancherel (g h : Hypercube n → ℝ) :
    (∑ S : Finset (Fin n), walshCoeff g S * walshCoeff h S) =
      (2 : ℝ) ^ n * ∑ x : Hypercube n, g x * h x := by
  have hexp : ∀ S : Finset (Fin n),
      walshCoeff g S * walshCoeff h S =
        ∑ x : Hypercube n, ∑ y : Hypercube n,
          g x * h y * (walshChar S x * walshChar S y) := fun S ↦ by
    rw [walshCoeff_def, walshCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_powerset_walshChar_mul_walshChar]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · exact fun y _ hyx ↦ by simp [hyx.symm]
  · exact fun hx ↦ absurd (Finset.mem_univ x) hx

/-- Unnormalized Parseval identity on $\Omega_n$:
$\sum_{S \subseteq [n]} \tilde{g}(S)^2 = 2^n \sum_{x \in \Omega_n} g(x)^2$. -/
theorem walsh_parseval (g : Hypercube n → ℝ) :
    (∑ S : Finset (Fin n), (walshCoeff g S) ^ 2) =
      (2 : ℝ) ^ n * ∑ x : Hypercube n, (g x) ^ 2 := by
  simp_rw [sq]
  exact walsh_plancherel g g

/-- Normalized Walsh–Fourier coefficient
$\widehat{g}(S) := 2^{-n} \sum_{x \in \Omega_n} g(x)\,\chi_S(x) = 2^{-n} \tilde{g}(S)$. -/
noncomputable def fourierCoeff (g : Hypercube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * walshCoeff g S

/-- Definitional equality relating `fourierCoeff` to `walshCoeff`. -/
lemma fourierCoeff_def (g : Hypercube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff g S = ((2 : ℝ) ^ n)⁻¹ * walshCoeff g S := rfl

/-- Normalized Walsh–Fourier coefficient of the zero function vanishes. -/
@[simp]
lemma fourierCoeff_zero (S : Finset (Fin n)) : fourierCoeff (0 : Hypercube n → ℝ) S = 0 := by
  simp [fourierCoeff_def]

/-- Additivity of normalized Walsh–Fourier coefficients. -/
lemma fourierCoeff_add (g h : Hypercube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (g + h) S = fourierCoeff g S + fourierCoeff h S := by
  rw [fourierCoeff_def, fourierCoeff_def, fourierCoeff_def, walshCoeff_add, mul_add]

/-- Scalar-multiplication linearity of normalized Walsh–Fourier coefficients. -/
lemma fourierCoeff_smul (c : ℝ) (g : Hypercube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (c • g) S = c * fourierCoeff g S := by
  rw [fourierCoeff_def, fourierCoeff_def, walshCoeff_smul, mul_left_comm]

/-- Vanishing equivalence between normalized and unnormalized Walsh–Fourier coefficients. -/
@[simp, grind =]
lemma fourierCoeff_eq_zero_iff (g : Hypercube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff g S = 0 ↔ walshCoeff g S = 0 := by
  rw [fourierCoeff_def, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (by positivity))

/-- Normalized Walsh–Fourier expansion $g(x) = \sum_{S \subseteq [n]} \widehat{g}(S)\,\chi_S(x)$. -/
theorem fourier_inversion (g : Hypercube n → ℝ) (x : Hypercube n) :
    g x = ∑ S : Finset (Fin n), fourierCoeff g S * walshChar S x := by
  simp_rw [fourierCoeff_def, mul_assoc, ← Finset.mul_sum]
  exact walsh_inversion g x

/-- Normalized Parseval identity on $\Omega_n$:
$\sum_{S \subseteq [n]} \widehat{g}(S)^2 = 2^{-n} \sum_{x \in \Omega_n} g(x)^2$. -/
theorem fourier_parseval (g : Hypercube n → ℝ) :
    (∑ S : Finset (Fin n), (fourierCoeff g S) ^ 2) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Hypercube n, (g x) ^ 2 := by
  simp_rw [fourierCoeff_def, mul_pow, ← Finset.mul_sum, walsh_parseval]
  rw [sq (((2 : ℝ) ^ n)⁻¹), mul_assoc, inv_mul_cancel_left₀ (by positivity)]

/-- A function $g : \Omega_n \to \mathbb{R}$ has Fourier degree at most $d$ if $\tilde{g}(S) = 0$
for every subset $S \subseteq \{0, \dots, n - 1\}$ with $|S| > d$. -/
def HasDegreeLE (g : Hypercube n → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → walshCoeff g S = 0

/-- Definitional equality unfolding `HasDegreeLE`. -/
lemma hasDegreeLE_def (g : Hypercube n → ℝ) (d : ℕ) :
    HasDegreeLE g d = (∀ S : Finset (Fin n), d < S.card → walshCoeff g S = 0) := rfl

/-- Characterization of `HasDegreeLE` by vanishing of high-degree Walsh–Fourier coefficients. -/
@[simp, grind =]
lemma hasDegreeLE_iff (g : Hypercube n → ℝ) (d : ℕ) :
    HasDegreeLE g d ↔ ∀ S : Finset (Fin n), d < S.card → walshCoeff g S = 0 := Iff.rfl

/-- Monotonicity of bounded Fourier degree in the degree bound $d$. -/
lemma HasDegreeLE.mono {g : Hypercube n → ℝ} {d₁ d₂ : ℕ} (hg : HasDegreeLE g d₁)
    (hd : d₁ ≤ d₂) : HasDegreeLE g d₂ :=
  fun S hS ↦ hg S (hd.trans_lt hS)

/-- Every function $g : \Omega_n \to \mathbb{R}$ has Fourier degree at most $n$. -/
lemma hasDegreeLE_card (g : Hypercube n → ℝ) : HasDegreeLE g n :=
  fun S hS ↦ absurd (S.card_le_univ.trans_eq (Fintype.card_fin n)) (not_le_of_gt hS)

/-- Every Walsh–Fourier character $\chi_S$ with $|S| \le d$ has Fourier degree at most $d$. -/
lemma hasDegreeLE_walshChar {S : Finset (Fin n)} {d : ℕ} (hS : S.card ≤ d) :
    HasDegreeLE (walshChar S) d := by
  intro T hT
  rw [walshCoeff_walshChar]
  split_ifs with hST
  · subst hST; exact absurd hT (not_lt_of_ge hS)
  · rfl

/-- Every constant function on $\Omega_n$ has Fourier degree at most $d$. -/
lemma hasDegreeLE_const (c : ℝ) (d : ℕ) : HasDegreeLE (fun _ : Hypercube n ↦ c) d := by
  intro S hS
  have hne : S ≠ ∅ := (Finset.card_pos.mp ((Nat.zero_le d).trans_lt hS)).ne_empty
  simp only [walshCoeff_def, ← Finset.mul_sum, sum_univ_walshChar_eq, hne, ↓reduceIte, mul_zero]

/-- The zero function on $\Omega_n$ has Fourier degree at most $d$. -/
lemma hasDegreeLE_zero (d : ℕ) : HasDegreeLE (0 : Hypercube n → ℝ) d := fun S _ ↦ walshCoeff_zero S

/-- Closure of bounded Fourier degree under pointwise addition. -/
lemma HasDegreeLE.add {d : ℕ} {g h : Hypercube n → ℝ} (hg : HasDegreeLE g d)
    (hh : HasDegreeLE h d) : HasDegreeLE (g + h) d :=
  fun S hS ↦ by rw [walshCoeff_add, hg S hS, hh S hS, add_zero]

/-- Closure of bounded Fourier degree under real scalar multiplication. -/
lemma HasDegreeLE.smul {d : ℕ} {g : Hypercube n → ℝ} (c : ℝ) (hg : HasDegreeLE g d) :
    HasDegreeLE (c • g) d :=
  fun S hS ↦ by rw [walshCoeff_smul, hg S hS, mul_zero]

variable (n) in
/-- The real linear subspace of functions $g : \Omega_n \to \mathbb{R}$ of Fourier degree at
most $d$. -/
def degreeLESubmodule (d : ℕ) : Submodule ℝ (Hypercube n → ℝ) where
  carrier := {g | HasDegreeLE g d}
  zero_mem' := hasDegreeLE_zero d
  add_mem' hg hh := hg.add hh
  smul_mem' c _ hg := hg.smul c

variable (n) in
/-- Carrier-set definitional equality for `degreeLESubmodule`. -/
lemma degreeLESubmodule_def (d : ℕ) :
    (degreeLESubmodule n d : Set (Hypercube n → ℝ)) = {g | HasDegreeLE g d} := rfl

/-- Membership characterization of `degreeLESubmodule`. -/
@[simp, grind =]
lemma mem_degreeLESubmodule_iff {d : ℕ} {g : Hypercube n → ℝ} :
    g ∈ degreeLESubmodule n d ↔ HasDegreeLE g d := Iff.rfl

/-- Monotonicity of the bounded-degree subspace $\mathcal{P}_{\le d}(\Omega_n)$ in $d$. -/
lemma degreeLESubmodule_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    degreeLESubmodule n d₁ ≤ degreeLESubmodule n d₂ :=
  fun _ hg ↦ hg.mono hd

variable (n) in
/-- The degree-$n$ subspace $\mathcal{P}_{\le n}(\Omega_n)$ is the entire function space. -/
@[simp]
lemma degreeLESubmodule_self : degreeLESubmodule n n = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ hasDegreeLE_card g

/-- Orthogonality between low-degree polynomials and pure high-degree functions: if $p$ has
Fourier degree at most $d$ and $\tilde{\psi}(S) = 0$ for all $|S| \le d$, then
$\sum_{x \in \Omega_n} \psi(x)\,p(x) = 0$. -/
lemma sum_mul_eq_zero_of_hasDegreeLE {d : ℕ} {p ψ : Hypercube n → ℝ} (hp : HasDegreeLE p d)
    (hψ : ∀ S : Finset (Fin n), S.card ≤ d → walshCoeff ψ S = 0) :
    ∑ x : Hypercube n, ψ x * p x = 0 := by
  have hplan := walsh_plancherel ψ p
  have hzero : (∑ S : Finset (Fin n), walshCoeff ψ S * walshCoeff p S) = 0 :=
    Finset.sum_eq_zero fun S _ ↦ by
      by_cases hS : S.card ≤ d
      · rw [hψ S hS, zero_mul]
      · rw [hp S (lt_of_not_ge hS), mul_zero]
  rw [hzero] at hplan
  exact (mul_eq_zero.mp hplan.symm).resolve_left (by positivity)

/-- Non-vacuity witness: a non-constant function on $\Omega_2$ of Fourier degree at most $1$. -/
lemma exists_hasDegreeLE :
    ∃ g : Hypercube 2 → ℝ, (∃ x y, g x ≠ g y) ∧ HasDegreeLE g 1 := by
  refine ⟨walshChar {0}, ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩, hasDegreeLE_walshChar (by simp)⟩
  norm_num [walshChar_singleton, boolSign_false, boolSign_true]

/-- Non-tautology witness: the parity character $\chi_{\{0, 1\}}$ on $\Omega_2$ does not have
Fourier degree at most $1$. -/
lemma exists_not_hasDegreeLE : ∃ g : Hypercube 2 → ℝ, ¬ HasDegreeLE g 1 := by
  refine ⟨walshChar Finset.univ, fun h ↦ ?_⟩
  have h0 := h Finset.univ (by simp)
  rw [walshCoeff_walshChar] at h0
  norm_num at h0

end WalshFourier

/-! ### Supremum Norm, Uniform Approximation, Dual Witnesses, and Strong LP Duality -/

section ApproxDegreeAndDuality

/-- The finite-domain $\ell_\infty$ supremum norm $\|g\|_\infty := \sup_{x \in \alpha} |g(x)|$ on
a finite domain $\alpha$ (equal to $0$ when $\alpha$ is empty and $\max_{x \in \alpha} |g(x)|$
when $\alpha$ is nonempty), defined as the fold of `max` with $0$ over `Finset.univ`. -/
noncomputable def linfNorm {α : Type*} [Fintype α] (g : α → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun x ↦ |g x|)

/-- Explicit fold representation of `CommunicationComplexity.linfNorm`. -/
lemma linfNorm_eq_fold {α : Type*} [Fintype α] (g : α → ℝ) :
    linfNorm g = Finset.univ.fold max 0 (fun x ↦ |g x|) := rfl

/-- Non-negativity of the $\ell_\infty$ norm $\|g\|_\infty \ge 0$. -/
lemma linfNorm_nonneg {α : Type*} [Fintype α] (g : α → ℝ) : 0 ≤ linfNorm g := by
  rw [linfNorm_eq_fold, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every entry $|g(x)|$ is bounded above by $\|g\|_\infty$. -/
lemma abs_le_linfNorm {α : Type*} [Fintype α] (g : α → ℝ) (x : α) : |g x| ≤ linfNorm g := by
  rw [linfNorm_eq_fold, Finset.le_fold_max]
  exact Or.inr ⟨x, Finset.mem_univ x, le_rfl⟩

/-- For $\varepsilon \ge 0$, $\|g\|_\infty \le \varepsilon$ holds if and only if
$|g(x)| \le \varepsilon$ for every $x \in \alpha$. -/
lemma linfNorm_le_iff {α : Type*} [Fintype α] {g : α → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    linfNorm g ≤ ε ↔ ∀ x : α, |g x| ≤ ε := by
  rw [linfNorm_eq_fold, Finset.fold_max_le]
  exact ⟨fun h x ↦ h.2 x (Finset.mem_univ x), fun h ↦ ⟨hε, fun x _ ↦ h x⟩⟩

/-- On any finite domain $\alpha$, `CommunicationComplexity.linfNorm` coincides with the uniform
product norm $\|g\|$ on $\alpha \to \mathbb{R}$. -/
@[simp]
lemma linfNorm_eq_norm {α : Type*} [Fintype α] (g : α → ℝ) : linfNorm g = ‖g‖ := by
  apply le_antisymm
  · rw [linfNorm_le_iff (norm_nonneg g)]
    exact fun x ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm g x
  · rw [pi_norm_le_iff_of_nonneg (linfNorm_nonneg g)]
    exact fun x ↦ by simpa only [Real.norm_eq_abs] using abs_le_linfNorm g x

/-- Any upper bound $\varepsilon$ on $\|g\|_\infty$ is non-negative. -/
lemma nonneg_of_linfNorm_le {α : Type*} [Fintype α] {g : α → ℝ} {ε : ℝ}
    (h : linfNorm g ≤ ε) : 0 ≤ ε :=
  (linfNorm_nonneg g).trans h

section HypercubeApprox

variable {n : ℕ}

/-- A function $p : \Omega_n \to \mathbb{R}$ uniformly $\varepsilon$-approximates
$f : \Omega_n \to \mathbb{R}$ at degree $d$ if $p$ has Fourier degree at most $d$ and
$\|f - p\|_\infty \le \varepsilon$. -/
def IsEpsApproxAtDegree (f p : Hypercube n → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  HasDegreeLE p d ∧ linfNorm (f - p) ≤ ε

/-- Definitional equality unfolding `IsEpsApproxAtDegree`. -/
lemma isEpsApproxAtDegree_def (f p : Hypercube n → ℝ) (d : ℕ) (ε : ℝ) :
    IsEpsApproxAtDegree f p d ε = (HasDegreeLE p d ∧ linfNorm (f - p) ≤ ε) := rfl

/-- Characterization of `IsEpsApproxAtDegree` via bounded Fourier degree and $\ell_\infty$ error. -/
@[simp, grind =]
lemma isEpsApproxAtDegree_iff (f p : Hypercube n → ℝ) (d : ℕ) (ε : ℝ) :
    IsEpsApproxAtDegree f p d ε ↔ HasDegreeLE p d ∧ linfNorm (f - p) ≤ ε := Iff.rfl

/-- Non-negativity $\varepsilon \ge 0$ of any feasible uniform approximation error. -/
lemma IsEpsApproxAtDegree.eps_nonneg {f p : Hypercube n → ℝ} {d : ℕ} {ε : ℝ}
    (h : IsEpsApproxAtDegree f p d ε) : 0 ≤ ε :=
  nonneg_of_linfNorm_le h.2

/-- Pointwise error bound $|f(x) - p(x)| \le \varepsilon$ from `IsEpsApproxAtDegree`. -/
lemma IsEpsApproxAtDegree.abs_sub_le {f p : Hypercube n → ℝ} {d : ℕ} {ε : ℝ}
    (h : IsEpsApproxAtDegree f p d ε) (x : Hypercube n) : |f x - p x| ≤ ε :=
  (abs_le_linfNorm (f - p) x).trans h.2

/-- Pointwise characterization of `IsEpsApproxAtDegree` when $\varepsilon \ge 0$. -/
lemma isEpsApproxAtDegree_iff_forall_abs_sub_le {f p : Hypercube n → ℝ} {d : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsEpsApproxAtDegree f p d ε ↔ HasDegreeLE p d ∧ ∀ x : Hypercube n, |f x - p x| ≤ ε := by
  rw [isEpsApproxAtDegree_iff, linfNorm_le_iff hε]
  rfl

/-- Every function $f : \Omega_n \to \mathbb{R}$ $\varepsilon$-approximates itself at degree $n$
whenever $\varepsilon \ge 0$. -/
lemma isEpsApproxAtDegree_self {ε : ℝ} (hε : 0 ≤ ε) (f : Hypercube n → ℝ) :
    IsEpsApproxAtDegree f f n ε := by
  rw [isEpsApproxAtDegree_iff_forall_abs_sub_le hε]
  exact ⟨hasDegreeLE_card f, fun x ↦ by simpa only [sub_self, abs_zero] using hε⟩

/-- Monotonicity of `IsEpsApproxAtDegree` in both degree $d$ and error tolerance $\varepsilon$. -/
lemma IsEpsApproxAtDegree.mono {f p : Hypercube n → ℝ} {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ}
    (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) (h : IsEpsApproxAtDegree f p d₁ ε₁) :
    IsEpsApproxAtDegree f p d₂ ε₂ :=
  ⟨h.1.mono hd, h.2.trans hε⟩

/-- A function $\psi : \Omega_n \to \mathbb{R}$ is a degree-$d$ dual witness with correlation
threshold $\gamma$ for $f : \Omega_n \to \mathbb{R}$ if $\sum_{x \in \Omega_n} |\psi(x)| = 1$,
$\sum_{x \in \Omega_n} \psi(x)\,\chi_S(x) = 0$ for all $|S| \le d$, and
$\sum_{x \in \Omega_n} \psi(x)\,f(x) > \gamma$. -/
def IsDualWitness (f ψ : Hypercube n → ℝ) (d : ℕ) (γ : ℝ) : Prop :=
  (∑ x : Hypercube n, |ψ x| = 1) ∧
  (∀ S : Finset (Fin n), S.card ≤ d → ∑ x : Hypercube n, ψ x * walshChar S x = 0) ∧
  γ < ∑ x : Hypercube n, ψ x * f x

/-- Definitional equality unfolding `IsDualWitness`. -/
lemma isDualWitness_def (f ψ : Hypercube n → ℝ) (d : ℕ) (γ : ℝ) :
    IsDualWitness f ψ d γ =
      ((∑ x : Hypercube n, |ψ x| = 1) ∧
        (∀ S : Finset (Fin n), S.card ≤ d → ∑ x : Hypercube n, ψ x * walshChar S x = 0) ∧
        γ < ∑ x : Hypercube n, ψ x * f x) := rfl

/-- Characterization of `IsDualWitness` by unit $\ell_1$ norm, low-degree orthogonality, and
correlation exceeding $\gamma$. -/
@[simp, grind =]
lemma isDualWitness_iff (f ψ : Hypercube n → ℝ) (d : ℕ) (γ : ℝ) :
    IsDualWitness f ψ d γ ↔
      (∑ x : Hypercube n, |ψ x| = 1) ∧
      (∀ S : Finset (Fin n), S.card ≤ d → ∑ x : Hypercube n, ψ x * walshChar S x = 0) ∧
      γ < ∑ x : Hypercube n, ψ x * f x := Iff.rfl

/-- A dual witness $\psi$ has unit $\ell_1$ norm $\sum_{x \in \Omega_n} |\psi(x)| = 1$. -/
lemma IsDualWitness.sum_abs_eq_one {f ψ : Hypercube n → ℝ} {d : ℕ} {γ : ℝ}
    (h : IsDualWitness f ψ d γ) : ∑ x : Hypercube n, |ψ x| = 1 := h.1

/-- A degree-$d$ dual witness $\psi$ is orthogonal to every Walsh–Fourier character $\chi_S$ of
degree $|S| \le d$. -/
lemma IsDualWitness.sum_mul_walshChar_eq_zero {f ψ : Hypercube n → ℝ} {d : ℕ} {γ : ℝ}
    (h : IsDualWitness f ψ d γ) {S : Finset (Fin n)} (hS : S.card ≤ d) :
    ∑ x : Hypercube n, ψ x * walshChar S x = 0 := h.2.1 S hS

/-- A degree-$d$ dual witness $\psi$ has vanishing Walsh–Fourier coefficients $\tilde{\psi}(S) = 0$
for all $|S| \le d$. -/
lemma IsDualWitness.walshCoeff_eq_zero {f ψ : Hypercube n → ℝ} {d : ℕ} {γ : ℝ}
    (h : IsDualWitness f ψ d γ) {S : Finset (Fin n)} (hS : S.card ≤ d) :
    walshCoeff ψ S = 0 := h.2.1 S hS

/-- Correlation inequality $\sum_{x \in \Omega_n} \psi(x)\,f(x) > \gamma$ for a dual witness. -/
lemma IsDualWitness.lt_sum_mul {f ψ : Hypercube n → ℝ} {d : ℕ} {γ : ℝ}
    (h : IsDualWitness f ψ d γ) : γ < ∑ x : Hypercube n, ψ x * f x := h.2.2

/-- Weak LP duality: a degree-$d$ dual witness at threshold $\varepsilon$ rules out any degree-$d$
uniform $\varepsilon$-approximation of $f$. -/
lemma IsDualWitness.not_isEpsApproxAtDegree {f p ψ : Hypercube n → ℝ} {d : ℕ} {ε : ℝ}
    (hψ : IsDualWitness f ψ d ε) (hp : IsEpsApproxAtDegree f p d ε) : False := by
  have horth : ∑ x : Hypercube n, ψ x * p x = 0 :=
    sum_mul_eq_zero_of_hasDegreeLE hp.1 fun S hS ↦ hψ.walshCoeff_eq_zero hS
  have hcorr : ∑ x : Hypercube n, ψ x * f x ≤ ε := by
    calc
      ∑ x : Hypercube n, ψ x * f x = ∑ x : Hypercube n, ψ x * (f x - p x) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, horth, sub_zero]
      _ ≤ ∑ x : Hypercube n, |ψ x * (f x - p x)| := Finset.sum_le_sum fun x _ ↦ le_abs_self _
      _ ≤ ∑ x : Hypercube n, |ψ x| * ε :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hp.abs_sub_le x) (abs_nonneg _)
      _ = ε := by rw [← Finset.sum_mul, hψ.sum_abs_eq_one, one_mul]
  exact not_lt_of_ge hcorr hψ.lt_sum_mul

/-- The $\varepsilon$-approximate degree $\widetilde{\deg}_\varepsilon(f)$ of
$f : \Omega_n \to \mathbb{R}$, defined as the minimum degree $d \in \mathbb{N}$ admitting a
uniform $\varepsilon$-approximating polynomial for $f$ (equal to $0$ when $\varepsilon < 0$ by the
convention $\inf \emptyset = 0$ in $\mathbb{N}$). -/
noncomputable def approxDegree (ε : ℝ) (f : Hypercube n → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : Hypercube n → ℝ, IsEpsApproxAtDegree f p d ε}

/-- Infimum characterization of `CommunicationComplexity.approxDegree`. -/
lemma approxDegree_eq_sInf (ε : ℝ) (f : Hypercube n → ℝ) :
    approxDegree ε f = sInf {d : ℕ | ∃ p : Hypercube n → ℝ, IsEpsApproxAtDegree f p d ε} := rfl

/-- Any degree $d$ admitting an $\varepsilon$-approximation of $f$ bounds
$\widetilde{\deg}_\varepsilon(f)$ from above. -/
lemma approxDegree_le_of_isEpsApproxAtDegree {f p : Hypercube n → ℝ} {d : ℕ} {ε : ℝ}
    (h : IsEpsApproxAtDegree f p d ε) : approxDegree ε f ≤ d :=
  Nat.sInf_le ⟨p, h⟩

/-- For $\varepsilon < 0$, no $\varepsilon$-approximation exists and
$\widetilde{\deg}_\varepsilon(f) = 0$ by $\inf \emptyset = 0$ in $\mathbb{N}$. -/
lemma approxDegree_eq_zero_of_lt_zero {ε : ℝ} (hε : ε < 0) (f : Hypercube n → ℝ) :
    approxDegree ε f = 0 := by
  rw [approxDegree_eq_sInf, (_ : {d : ℕ | ∃ p, IsEpsApproxAtDegree f p d ε} = ∅), Nat.sInf_empty]
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun _ hp ↦ hε.not_ge hp.eps_nonneg

/-- For $\varepsilon \ge 0$, $\widetilde{\deg}_\varepsilon(f)$ is the least element of the set of
degrees admitting a uniform $\varepsilon$-approximation of $f$. -/
lemma isLeast_approxDegree {ε : ℝ} (hε : 0 ≤ ε) (f : Hypercube n → ℝ) :
    IsLeast {d : ℕ | ∃ p : Hypercube n → ℝ, IsEpsApproxAtDegree f p d ε} (approxDegree ε f) :=
  ⟨Nat.sInf_mem ⟨n, f, isEpsApproxAtDegree_self hε f⟩, fun _ hd ↦ Nat.sInf_le hd⟩

/-- For $\varepsilon \ge 0$, $\widetilde{\deg}_\varepsilon(f) \le d$ holds if and only if $f$
admits a uniform $\varepsilon$-approximation of Fourier degree at most $d$. -/
lemma approxDegree_le_iff {ε : ℝ} (hε : 0 ≤ ε) {f : Hypercube n → ℝ} {d : ℕ} :
    approxDegree ε f ≤ d ↔ ∃ p : Hypercube n → ℝ, IsEpsApproxAtDegree f p d ε :=
  ⟨fun hd ↦ let ⟨p, hp⟩ := (isLeast_approxDegree hε f).1; ⟨p, hp.mono hd le_rfl⟩,
    fun ⟨_, hp⟩ ↦ approxDegree_le_of_isEpsApproxAtDegree hp⟩

/-- For $\varepsilon \ge 0$, $d \le \widetilde{\deg}_\varepsilon(f)$ holds if and only if every
degree $d'$ admitting a uniform $\varepsilon$-approximation of $f$ satisfies $d \le d'$. -/
lemma le_approxDegree_iff {ε : ℝ} (hε : 0 ≤ ε) {f : Hypercube n → ℝ} {d : ℕ} :
    d ≤ approxDegree ε f ↔
      ∀ d' : ℕ, (∃ p : Hypercube n → ℝ, IsEpsApproxAtDegree f p d' ε) → d ≤ d' :=
  ⟨fun hd _ hd' ↦ hd.trans (Nat.sInf_le hd'),
    fun h ↦ h (approxDegree ε f) (isLeast_approxDegree hε f).1⟩

/-- Upper bound $\widetilde{\deg}_\varepsilon(f) \le n$ for $\varepsilon \ge 0$. -/
lemma approxDegree_le_card {ε : ℝ} (hε : 0 ≤ ε) (f : Hypercube n → ℝ) :
    approxDegree ε f ≤ n :=
  approxDegree_le_of_isEpsApproxAtDegree (isEpsApproxAtDegree_self hε f)

/-- For $0 \le \varepsilon_1 \le \varepsilon_2$, $\varepsilon$-approximate degree is antitone in
$\varepsilon$: $\widetilde{\deg}_{\varepsilon_2}(f) \le \widetilde{\deg}_{\varepsilon_1}(f)$. -/
theorem approxDegree_anti {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (f : Hypercube n → ℝ) :
    approxDegree ε₂ f ≤ approxDegree ε₁ f :=
  let ⟨_, hp⟩ := (isLeast_approxDegree h0 f).1
  approxDegree_le_of_isEpsApproxAtDegree (hp.mono le_rfl h12)

private lemma dual_apply_eq_sum_mul (L : StrongDual ℝ (Hypercube n → ℝ))
    (g : Hypercube n → ℝ) :
    L g = ∑ x : Hypercube n, L (Pi.single x 1) * g x := by
  have hg : g = ∑ x : Hypercube n, g x • Pi.single x (1 : ℝ) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hg]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma dual_eq_zero_of_lt_on_submodule {L : StrongDual ℝ (Hypercube n → ℝ)}
    {W : Submodule ℝ (Hypercube n → ℝ)} {v : ℝ} (hW : ∀ b ∈ W, v < L b)
    {b : Hypercube n → ℝ} (hb : b ∈ W) : L b = 0 := by
  by_contra hne
  have hlt := hW _ (W.smul_mem ((v - 1) / L b) hb)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
  linarith

/-- **Strong LP Duality for Approximate Degree**: for $\varepsilon \ge 0$,
$f : \Omega_n \to \mathbb{R}$, and $d \in \mathbb{N}$, $\widetilde{\deg}_\varepsilon(f) \ge d + 1$
holds if and only if $f$ admits a degree-$d$ dual witness $\psi : \Omega_n \to \mathbb{R}$ at
correlation threshold $\varepsilon$. -/
theorem succ_le_approxDegree_iff_exists_isDualWitness {ε : ℝ} (hε : 0 ≤ ε)
    (f : Hypercube n → ℝ) (d : ℕ) :
    d + 1 ≤ approxDegree ε f ↔ ∃ ψ : Hypercube n → ℝ, IsDualWitness f ψ d ε := by
  constructor
  · intro hd
    have hdisj : Disjoint (Metric.closedBall f ε)
        (degreeLESubmodule n d : Set (Hypercube n → ℝ)) := by
      rw [Set.disjoint_left]
      intro p hpBall hpDeg
      have hpApprox : IsEpsApproxAtDegree f p d ε :=
        ⟨hpDeg, by rw [linfNorm_eq_norm, norm_sub_rev]; exact Metric.mem_closedBall.mp hpBall⟩
      exact not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self d) hd)
        (approxDegree_le_of_isEpsApproxAtDegree hpApprox)
    obtain ⟨L, u, v, hs, huv, ht⟩ := geometric_hahn_banach_compact_closed
      (convex_closedBall f ε) (isCompact_closedBall f ε) (degreeLESubmodule n d).convex
      (Submodule.isClosed_of_finiteDimensional (degreeLESubmodule n d)) hdisj
    have hv0 : v < 0 := by simpa only [map_zero] using ht 0 (degreeLESubmodule n d).zero_mem
    let φ : Hypercube n → ℝ := fun x ↦ -L (Pi.single x 1)
    have hφ_eval : ∀ g : Hypercube n → ℝ, -L g = ∑ x : Hypercube n, φ x * g x := fun g ↦ by
      rw [dual_apply_eq_sum_mul L g, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [φ]
    let z : Hypercube n → ℝ := fun x ↦ if 0 ≤ φ x then 1 else -1
    have hz_ball : f - ε • z ∈ Metric.closedBall f ε := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        pi_norm_le_iff_of_nonneg hε]
      intro x
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
      have hzx : |z x| = 1 := by dsimp only [z]; split_ifs <;> simp
      rw [hzx, mul_one]
    have ha_pos : 0 < -(L f - ε * L z) := by
      have ha_lt : L (f - ε • z) < 0 := (hs _ hz_ball).trans (huv.trans hv0)
      rw [map_sub, map_smul, smul_eq_mul] at ha_lt
      linarith
    have hφz : (∑ x : Hypercube n, φ x * z x) = ∑ x : Hypercube n, |φ x| :=
      Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [z]
        split_ifs with hx
        · rw [mul_one, abs_of_nonneg hx]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hx)]
    have hcorr_raw : ε * (∑ x : Hypercube n, |φ x|) < ∑ x : Hypercube n, φ x * f x := by
      have hLz : L z = -∑ x : Hypercube n, |φ x| := by linarith [hφ_eval z, hφz]
      rw [hLz] at ha_pos
      linarith [hφ_eval f]
    have hnorm_pos : 0 < ∑ x : Hypercube n, |φ x| := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ abs_nonneg (φ x)) fun h0 ↦ ?_
      have hφ0 : ∀ x : Hypercube n, φ x = 0 := fun x ↦
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ abs_nonneg (φ y)).mp
          h0.symm x (Finset.mem_univ x))
      have hsumf0 : (∑ x : Hypercube n, φ x * f x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hφ0 x, zero_mul]
      rw [← h0, mul_zero, hsumf0] at hcorr_raw
      exact lt_irrefl 0 hcorr_raw
    let c : ℝ := (∑ x : Hypercube n, |φ x|)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hnorm_pos
    refine ⟨fun x ↦ c * φ x, ?_, ?_, ?_⟩
    · simp_rw [abs_mul, abs_of_pos hc_pos, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    · intro S hS
      have hL0 : L (walshChar S) = 0 :=
        dual_eq_zero_of_lt_on_submodule ht (hasDegreeLE_walshChar hS)
      have hsum0 : (∑ x : Hypercube n, φ x * walshChar S x) = 0 := by
        rw [← hφ_eval (walshChar S), hL0, neg_zero]
      simp_rw [mul_assoc, ← Finset.mul_sum, hsum0, mul_zero]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      calc
        ε = c * (ε * ∑ x : Hypercube n, |φ x|) := by
          dsimp only [c]; rw [mul_left_comm, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
        _ < c * ∑ x : Hypercube n, φ x * f x := mul_lt_mul_of_pos_left hcorr_raw hc_pos
  · rintro ⟨ψ, hψ⟩
    by_contra! hlt
    obtain ⟨p, hp⟩ := (approxDegree_le_iff hε).mp (Nat.lt_succ_iff.mp hlt)
    exact hψ.not_isEpsApproxAtDegree hp

/-- **Dual Witness Existence below Approximate Degree**: whenever $\alpha \ge 0$ and
$1 \le d \le \widetilde{\deg}_\alpha(f)$, there exists $\psi : \Omega_n \to \mathbb{R}$ with
$\sum_{z \in \Omega_n} |\psi(z)| = 1$, $\sum_{z \in \Omega_n} \psi(z)\,f(z) \ge \alpha$, and
$\tilde{\psi}(T) = 0$ for all $T \subseteq \{0, \dots, n - 1\}$ with $|T| < d$. -/
theorem exists_dual_witness_of_le_approxDegree {d : ℕ} {α : ℝ} {f : Hypercube n → ℝ}
    (hα : 0 ≤ α) (hd1 : 1 ≤ d) (hd : d ≤ approxDegree α f) :
    ∃ ψ : Hypercube n → ℝ,
      (∑ z : Hypercube n, |ψ z| = 1) ∧
      (α ≤ ∑ z : Hypercube n, ψ z * f z) ∧
      (∀ T : Finset (Fin n), T.card < d → walshCoeff ψ T = 0) := by
  have hd' : (d - 1) + 1 ≤ approxDegree α f := (Nat.sub_add_cancel hd1).symm ▸ hd
  obtain ⟨ψ, hψ⟩ := (succ_le_approxDegree_iff_exists_isDualWitness hα f (d - 1)).mp hd'
  exact ⟨ψ, hψ.sum_abs_eq_one, hψ.lt_sum_mul.le,
    fun T hT ↦ hψ.walshCoeff_eq_zero (Nat.le_sub_one_of_lt hT)⟩

/-- Non-vacuity witness: degree-$2$ $(1/4)$-approximation between distinct non-constant functions
on $\Omega_2$. -/
lemma exists_isEpsApproxAtDegree :
    ∃ f p : Hypercube 2 → ℝ,
      f ≠ p ∧ (∃ x y, f x ≠ f y) ∧ (∃ x y, p x ≠ p y) ∧
        IsEpsApproxAtDegree f p 2 (1 / 4) := by
  refine ⟨fun x ↦ boolSign (x 0), fun x ↦ (3 / 4 : ℝ) * boolSign (x 0), ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h (fun _ ↦ false)
    norm_num [boolSign_false] at h0
  · refine ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩
    norm_num [boolSign_false, boolSign_true]
  · refine ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩
    norm_num [boolSign_false, boolSign_true]
  · rw [isEpsApproxAtDegree_iff_forall_abs_sub_le (by positivity)]
    refine ⟨hasDegreeLE_card _, fun x ↦ ?_⟩
    have hsub : boolSign (x 0) - (3 / 4 : ℝ) * boolSign (x 0) = (1 / 4 : ℝ) * boolSign (x 0) := by
      ring
    rw [hsub, abs_mul, abs_boolSign, mul_one]
    norm_num

/-- Non-tautology witness: failure of $(1/2)$-approximation of constant $1$ by $0$ on $\Omega_2$. -/
lemma exists_not_isEpsApproxAtDegree :
    ∃ f p : Hypercube 2 → ℝ, ¬ IsEpsApproxAtDegree f p 0 (1 / 2) := by
  refine ⟨fun _ ↦ 1, 0, fun h ↦ ?_⟩
  have hx := h.abs_sub_le (fun _ ↦ false)
  norm_num at hx

/-- Non-vacuity witness: a degree-$0$ dual witness on $\Omega_2$ with correlation $1/2$. -/
lemma exists_isDualWitness : ∃ f ψ : Hypercube 2 → ℝ, IsDualWitness f ψ 0 (1 / 2) := by
  refine ⟨fun x ↦ boolSign (x 0), fun x ↦ (1 / 4 : ℝ) * boolSign (x 0), ?_, ?_, ?_⟩
  · have hcard : Fintype.card (Hypercube 2) = 4 := card_hypercube 2
    simp_rw [abs_mul, abs_boolSign, mul_one]
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  · intro S hS
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
    simp only [walshChar_empty, mul_one]
    have hflip := (flipCoordEquiv (0 : Fin 2)).sum_comp
      (fun x : Hypercube 2 ↦ (1 / 4 : ℝ) * boolSign (x 0))
    simp only [flipCoordEquiv_apply, flipCoord_same, boolSign_not, mul_neg,
      Finset.sum_neg_distrib] at hflip
    linarith
  · have hcard : Fintype.card (Hypercube 2) = 4 := card_hypercube 2
    have hmul : ∀ x : Hypercube 2,
        (1 / 4 : ℝ) * boolSign (x 0) * boolSign (x 0) = (1 / 4 : ℝ) :=
      fun x ↦ by rw [mul_assoc, boolSign_mul_self, mul_one]
    simp_rw [hmul]
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num

/-- Non-tautology witness: the zero function on $\Omega_2$ is not a dual witness. -/
lemma exists_not_isDualWitness : ∃ f ψ : Hypercube 2 → ℝ, ¬ IsDualWitness f ψ 0 0 := by
  refine ⟨0, 0, fun h ↦ ?_⟩
  have h1 := h.sum_abs_eq_one
  simp at h1

end HypercubeApprox

end ApproxDegreeAndDuality

end CommunicationComplexity
