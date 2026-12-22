module

public import PaperLib.RepresentationTheory.SchurSuperalgebra.SemistandardBasis
public import PaperLib.RepresentationTheory.SchurSuperalgebra.SuperCoalgebra
public import PaperLib.RepresentationTheory.SchurSuperalgebra.SuperInversion
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic

/-!
# Signed Coordinate Monomials, Koszul Super-Comultiplication, and Convolution Schur Superalgebras

Over a commutative ring $R$ and a linearly ordered index type $\alpha$ equipped with a parity
indicator $\mathrm{isOdd} : \alpha \to \mathrm{Bool}$, each odd-square-free $\Sigma_r$-orbit carries
a canonical lexicographic orientation sign in $\{\pm 1\} \subseteq \mathbb{Z}$. This module
develops:

- Stable sorting permutations (`SchurSuperalgebra.sortPerm`), orientation signs
  (`SchurSuperalgebra.normalOrderSign`), signed coordinate monomials (`SchurSuperalgebra.chi`),
  signed $\Sigma_r$-equivariance, counit evaluation, parity homogeneity, and
  `SchurSuperalgebra.SuperCoalgebra.linearMap_ext_chi`.
- Koszul braiding exponents (`SchurSuperalgebra.koszulComulCount`) and signs
  (`SchurSuperalgebra.koszulComulSign`), matrix super-comultiplication
  `SchurSuperalgebra.superCoalgebraComul`, the `Coalgebra` structure on
  `SchurSuperalgebra.SuperCoalgebra`, and convolution product and unit formulas
  (`SchurSuperalgebra.schurMul_chi`, `SchurSuperalgebra.schurOne_chi`).
- Graded comultiplication and convolution (`SchurSuperalgebra.comul_mem_parity_tensor`,
  `SchurSuperalgebra.one_mem_schurParitySubmodule_zero`,
  `SchurSuperalgebra.mul_mem_schurParitySubmodule`).
- Comodule-dual left and right actions (`SchurSuperalgebra.superLeftAct`,
  `SchurSuperalgebra.superRightAct`), the unital $R$-algebra homomorphism
  `SchurSuperalgebra.superLeftActAlgHom` realized via `TauCeti.Comodule.convolutionAction`,
  bimodule commutativity, symmetrizer span stability, even Schur equivariance
  (`SchurSuperalgebra.isSchurEquivariantFamily_chi_false`), and a $-1$ Koszul sign witness
  (`SchurSuperalgebra.exists_koszulComulSign_eq_neg_one`).

## Main declarations

- `SchurSuperalgebra.sortPerm`, `SchurSuperalgebra.normalOrderSign`, `SchurSuperalgebra.chi`:
  lexicographic sorting permutation, orientation sign $\eta(i, j)$, and signed coordinate monomials.
- `SchurSuperalgebra.koszulComulCount`, `SchurSuperalgebra.koszulComulSign`: Koszul braiding
  exponent $\kappa(i, k, j)$ and sign $\zeta(i, k, j) = (-1)^{\kappa(i, k, j)}$.
- `SchurSuperalgebra.superCoalgebraComulOnOrbit`, `SchurSuperalgebra.superCoalgebraComul`,
  `SchurSuperalgebra.instCoalgebraStructSuperCoalgebra`,
  `SchurSuperalgebra.instCoalgebraSuperCoalgebra`: Koszul-signed matrix super-comultiplication and
  coassociative counital $R$-coalgebra structure on $A(\alpha, r)_R$.
- `SchurSuperalgebra.schurMul_chi`, `SchurSuperalgebra.schurOne_chi`,
  `SchurSuperalgebra.comul_mem_parity_tensor`,
  `SchurSuperalgebra.one_mem_schurParitySubmodule_zero`,
  `SchurSuperalgebra.mul_mem_schurParitySubmodule`: convolution formulas and
  $\mathbb{Z}/2\mathbb{Z}$-graded coalgebra and convolution algebra compatibility.
- `SchurSuperalgebra.superLeftAct`, `SchurSuperalgebra.superLeftActAlgHom`,
  `SchurSuperalgebra.superRightAct`, `SchurSuperalgebra.superLeftAct_comp_superRightAct`,
  `SchurSuperalgebra.isSchurEquivariantFamily_chi_false`: comodule-dual left and right actions,
  bundled left action algebra homomorphism, bimodule commutativity, span stability, and even
  specialization.

## References

* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped TensorProduct

namespace SchurSuperalgebra

section NormalOrder

variable {α : Type*} {r : ℕ}

/-- Any permutation $\sigma \in \Sigma_r$ stabilizing an odd-square-free bimultiindex $(i, j)$ is
supported on the even-parity positions of $t \mapsto (i(t), j(t))$. -/
theorem isSupportedOnEven_of_isOddSquareFree_of_stabilizes {isOdd : α → Bool}
    {i j : Fin r → α} (hosf : IsOddSquareFree isOdd i j) {σ : Equiv.Perm (Fin r)}
    (hi : i ∘ σ = i) (hj : j ∘ σ = j) :
    IsSupportedOnEven (pairIsOdd isOdd) (fun t ↦ (i t, j t)) σ := by
  rw [isSupportedOnEven_iff]
  intro x hx
  have hix : i (σ x) = i x := congr_fun hi x
  have hjx : j (σ x) = j x := congr_fun hj x
  have hpar : isOdd (i (σ x)) = isOdd (j (σ x)) :=
    isOddSquareFree_iff.mp hosf (σ x) x hx hix hjx
  rw [hix, hjx] at hpar
  rw [pairIsOdd_mk, hpar]; cases isOdd (j x) <;> rfl

/-- The unique stable sorting permutation $\tau_{i, j} \in \Sigma_r$ placing $t \mapsto (i(t),
j(t))$ into lexicographically non-decreasing order under a linear order on $\alpha$. -/
def sortPerm [LinearOrder α] (i j : Fin r → α) : Equiv.Perm (Fin r) :=
  Tuple.sort (fun t ↦ toLex (i t, j t))

/-- Definitional expansion of `SchurSuperalgebra.sortPerm`. -/
lemma sortPerm_def [LinearOrder α] (i j : Fin r → α) :
    sortPerm i j = Tuple.sort (fun t ↦ toLex (i t, j t)) := rfl

/-- Precomposing $(i, j)$ with $\pi \in \Sigma_r$ and stably sorting yields the same
lexicographically non-decreasing sequence as sorting $(i, j)$ directly. -/
theorem comp_sortPerm_eq [LinearOrder α] (i j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    (fun t ↦ toLex ((i ∘ π) t, (j ∘ π) t)) ∘ sortPerm (i ∘ π) (j ∘ π) =
      (fun t ↦ toLex (i t, j t)) ∘ sortPerm i j := by
  let u : Fin r → α ×ₗ α := fun t ↦ toLex (i t, j t)
  have hm₁ : Monotone (u ∘ ⇑(π * sortPerm (i ∘ π) (j ∘ π))) := Tuple.monotone_sort (u ∘ ⇑π)
  exact Tuple.unique_monotone hm₁ (Tuple.monotone_sort u)

/-- The normal-ordering orientation sign $\eta(i, j) = \varepsilon((i, j), \tau_{i, j}) \in
\{\pm 1\} \subseteq \mathbb{Z}$ relating $(i, j)$ to its lexicographically normal-ordered
representative. -/
def normalOrderSign [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) : ℤ :=
  superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) (sortPerm i j)

/-- Definitional expansion of `SchurSuperalgebra.normalOrderSign`. -/
lemma normalOrderSign_def [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) :
    normalOrderSign isOdd i j =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) (sortPerm i j) := rfl

/-- Squaring `SchurSuperalgebra.normalOrderSign` gives `1`. -/
@[simp, grind =]
lemma normalOrderSign_mul_self [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) :
    normalOrderSign isOdd i j * normalOrderSign isOdd i j = 1 :=
  superInvSign_mul_self (pairIsOdd isOdd) (fun t ↦ (i t, j t)) (sortPerm i j)

/-- For any odd-square-free bimultiindex $(i, j)$ and permutation $\pi \in \Sigma_r$, the
normal-ordering orientation sign satisfies $\eta(i \circ \pi, j \circ \pi) = \varepsilon((i, j),
\pi) \cdot \eta(i, j)$. -/
theorem normalOrderSign_comp_perm [LinearOrder α] {isOdd : α → Bool} {i j : Fin r → α}
    (hosf : IsOddSquareFree isOdd i j) (π : Equiv.Perm (Fin r)) :
    normalOrderSign isOdd (i ∘ π) (j ∘ π) =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) π * normalOrderSign isOdd i j := by
  let u : Fin r → α × α := fun t ↦ (i t, j t)
  let τ₁ := sortPerm i j
  let τ₂ := sortPerm (i ∘ π) (j ∘ π)
  let σ := τ₁⁻¹ * π * τ₂
  have hlex := comp_sortPerm_eq i j π
  have hstab_i : (i ∘ τ₁) ∘ σ = i ∘ τ₁ := by
    ext x; simpa [σ, τ₁, τ₂, Function.comp] using congr_arg (Prod.fst ∘ ofLex) (congr_fun hlex x)
  have hstab_j : (j ∘ τ₁) ∘ σ = j ∘ τ₁ := by
    ext x; simpa [σ, τ₁, τ₂, Function.comp] using congr_arg (Prod.snd ∘ ofLex) (congr_fun hlex x)
  have hσ_sign : superInvSign (pairIsOdd isOdd) (u ∘ τ₁) σ = 1 :=
    superInvSign_of_isSupportedOnEven (isSupportedOnEven_of_isOddSquareFree_of_stabilizes
      ((isOddSquareFree_comp_perm τ₁).mpr hosf) hstab_i hstab_j)
  have hcoc₁ := superInvSign_mul (pairIsOdd isOdd) u τ₁ σ
  rw [(by simp [σ, ← mul_assoc] : τ₁ * σ = π * τ₂), superInvSign_mul (pairIsOdd isOdd) u π τ₂,
    hσ_sign, mul_one] at hcoc₁
  calc normalOrderSign isOdd (i ∘ π) (j ∘ π)
    _ = (superInvSign (pairIsOdd isOdd) u π * superInvSign (pairIsOdd isOdd) u π) *
          superInvSign (pairIsOdd isOdd) (u ∘ π) τ₂ := by rw [superInvSign_mul_self, one_mul]; rfl
    _ = superInvSign (pairIsOdd isOdd) u π *
          (superInvSign (pairIsOdd isOdd) u π * superInvSign (pairIsOdd isOdd) (u ∘ π) τ₂) :=
        mul_assoc _ _ _
    _ = superInvSign (pairIsOdd isOdd) u π * normalOrderSign isOdd i j := by rw [hcoc₁]; rfl

/-- When $t \mapsto (i(t), j(t))$ is lexicographically non-decreasing, its normal-ordering
orientation sign equals $1$. -/
theorem normalOrderSign_of_monotone [LinearOrder α] (isOdd : α → Bool) {i j : Fin r → α}
    (hmono : Monotone fun t ↦ toLex (i t, j t)) : normalOrderSign isOdd i j = 1 := by
  rw [normalOrderSign_def, sortPerm_def, Tuple.sort_eq_refl_iff_monotone.mpr hmono]
  exact superInvSign_one _ _

/-- Diagonal bimultiindices $(i, i)$ have normal-ordering sign `1`. -/
@[simp, grind =]
lemma normalOrderSign_self [LinearOrder α] (isOdd : α → Bool) (i : Fin r → α) :
    normalOrderSign isOdd i i = 1 :=
  superInvSign_of_isSupportedOnEven (isSupportedOnEven_iff.mpr fun x _ ↦ pairIsOdd_self isOdd (i x))

/-- In the purely even specialization, `SchurSuperalgebra.normalOrderSign` is identically `1`. -/
@[simp]
lemma normalOrderSign_false [LinearOrder α] (i j : Fin r → α) :
    normalOrderSign (fun _ : α ↦ false) i j = 1 :=
  superInvSign_of_isSupportedOnEven (isSupportedOnEven_iff.mpr fun _ _ ↦ by rw [pairIsOdd_mk]; rfl)

end NormalOrder

section SignedMonomials

variable {α : Type*} {R : Type*} [CommRing R] {r : ℕ}

variable (R) in
/-- The signed degree-$r$ coordinate monomial $\chi_{i, j} = \eta(i, j) \cdot \bar{\chi}_{i, j}
\in A(\alpha, r)_R$. -/
noncomputable def chi [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) :
    SuperCoalgebra R isOdd r := normalOrderSign isOdd i j • barChi R isOdd i j

variable (R) in
/-- Definitional expansion of `SchurSuperalgebra.chi`. -/
lemma chi_def [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) :
    chi R isOdd i j = normalOrderSign isOdd i j • barChi R isOdd i j := rfl

variable (R) in
/-- When $(i, j)$ is not odd-square-free, the signed coordinate monomial $\chi_{i, j}$ vanishes. -/
theorem chi_eq_zero_of_not_isOddSquareFree [LinearOrder α] {isOdd : α → Bool} {i j : Fin r → α}
    (h : ¬ IsOddSquareFree isOdd i j) : chi R isOdd i j = 0 := by
  rw [chi_def, barChi_eq_zero_of_not_isOddSquareFree R h, smul_zero]

variable (R) in
/-- Under simultaneous reindexing by any permutation $\pi \in \Sigma_r$, the signed coordinate
monomial transforms by the odd super-inversion sign of $(i, j)$:
$\chi_{i \circ \pi, j \circ \pi} = \varepsilon((i, j), \pi) \cdot \chi_{i, j}$. -/
theorem chi_comp_perm [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α)
    (π : Equiv.Perm (Fin r)) :
    chi R isOdd (i ∘ π) (j ∘ π) =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) π • chi R isOdd i j := by
  by_cases hosf : IsOddSquareFree isOdd i j
  · rw [chi_def, normalOrderSign_comp_perm hosf π, barChi_comp_perm, mul_smul, chi_def]
  · rw [chi_eq_zero_of_not_isOddSquareFree R (fun h ↦ hosf ((isOddSquareFree_comp_perm π).mp h)),
      chi_eq_zero_of_not_isOddSquareFree R hosf, smul_zero]

variable (R) in
/-- When $t \mapsto (i(t), j(t))$ is lexicographically non-decreasing, $\chi_{i, j}$ coincides with
the normal-ordered basis monomial $\bar{\chi}_{i, j}$. -/
theorem chi_of_monotone [LinearOrder α] (isOdd : α → Bool) {i j : Fin r → α}
    (hmono : Monotone fun t ↦ toLex (i t, j t)) : chi R isOdd i j = barChi R isOdd i j := by
  rw [chi_def, normalOrderSign_of_monotone isOdd hmono, one_smul]

variable (R) in
/-- Diagonal signed coordinate monomials have trivial orientation sign:
$\chi_{i, i} = \bar{\chi}_{i, i}$. -/
@[simp, grind =]
theorem chi_self_eq_barChi [LinearOrder α] (isOdd : α → Bool) (i : Fin r → α) :
    chi R isOdd i i = barChi R isOdd i i := by rw [chi_def, normalOrderSign_self, one_smul]

variable (R) in
/-- In the purely even specialization $\mathrm{isOdd} \equiv \mathrm{false}$, every signed
coordinate monomial coincides with $\bar{\chi}_{i, j}$. -/
@[simp]
theorem chi_false [LinearOrder α] (i j : Fin r → α) :
    chi R (fun _ : α ↦ false) i j = barChi R (fun _ : α ↦ false) i j := by
  rw [chi_def, normalOrderSign_false, one_smul]

variable (R) in
/-- Evaluating the Kronecker counit $\epsilon$ on a signed coordinate monomial $\chi_{p, q}$ gives
$\delta_{p, q}$. -/
theorem superCoalgebraCounit_chi [LinearOrder α] (isOdd : α → Bool) (p q : Fin r → α) :
    superCoalgebraCounit R isOdd (chi R isOdd p q) = if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst hpq; rw [chi_self_eq_barChi, superCoalgebraCounit_barChi]
  · rw [chi_def, map_zsmul, superCoalgebraCounit_barChi, ite_eq_right hpq, smul_zero]

/-- Every signed coordinate monomial $\chi_{i, j}$ is homogeneous of parity
`SchurSuperalgebra.bimultiindexParity isOdd i j`. -/
theorem chi_mem_superCoalgebraParitySubmodule [LinearOrder α] (isOdd : α → Bool)
    (i j : Fin r → α) :
    chi R isOdd i j ∈ superCoalgebraParitySubmodule R r isOdd (bimultiindexParity isOdd i j) := by
  rw [chi_def]; exact zsmul_mem (barChi_mem_superCoalgebraParitySubmodule isOdd i j) _

end SignedMonomials

section KoszulBraidingSign

variable {α : Type*} {r : ℕ}

private def negOneBool (b : Bool) : ℤ := if b = true then -1 else 1

private lemma ite_eq_negOneBool (b : Bool) :
    (if b = true then (-1 : ℤ) else 1) = negOneBool b := rfl

private lemma negOneBool_mul (b₁ b₂ : Bool) :
    negOneBool b₁ * negOneBool b₂ = negOneBool (Bool.xor b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> rfl

/-- The Koszul braiding exponent $\kappa(i, k, j) = \lvert \{(a, b) \in \Delta_r^+ \mid
\lvert (k(a), j(a)) \rvert = \lvert (i(b), k(b)) \rvert = 1\} \rvert \in \mathbb{N}$ governing
degree-$r$ matrix super-comultiplication. -/
def koszulComulCount (isOdd : α → Bool) (i k j : Fin r → α) : ℕ :=
  ((upperTriPairs r).filter fun p : Fin r × Fin r ↦
    (pairIsOdd isOdd (k p.1, j p.1) && pairIsOdd isOdd (i p.2, k p.2)) = true).card

/-- Definitional expansion of `SchurSuperalgebra.koszulComulCount`. -/
lemma koszulComulCount_def (isOdd : α → Bool) (i k j : Fin r → α) :
    koszulComulCount isOdd i k j = ((upperTriPairs r).filter fun p : Fin r × Fin r ↦
      (pairIsOdd isOdd (k p.1, j p.1) && pairIsOdd isOdd (i p.2, k p.2)) = true).card := rfl

/-- Vanishing of `SchurSuperalgebra.koszulComulCount` when the first two multiindices agree. -/
@[simp]
lemma koszulComulCount_left_self (isOdd : α → Bool) (i j : Fin r → α) :
    koszulComulCount isOdd i i j = 0 := by
  rw [koszulComulCount_def, card_eq_zero, eq_empty_iff_forall_notMem]; intro p hp
  simp only [mem_filter, pairIsOdd_self, Bool.and_false, Bool.false_eq_true, and_false] at hp

/-- Vanishing of `SchurSuperalgebra.koszulComulCount` when the last two multiindices agree. -/
@[simp]
lemma koszulComulCount_right_self (isOdd : α → Bool) (i j : Fin r → α) :
    koszulComulCount isOdd i j j = 0 := by
  rw [koszulComulCount_def, card_eq_zero, eq_empty_iff_forall_notMem]; intro p hp
  simp only [mem_filter, pairIsOdd_self, Bool.false_and, Bool.false_eq_true, and_false] at hp

/-- In the purely even specialization $\mathrm{isOdd} \equiv \mathrm{false}$, the Koszul braiding
exponent $\kappa(i, k, j)$ vanishes identically. -/
@[simp]
theorem koszulComulCount_false (i k j : Fin r → α) :
    koszulComulCount (fun _ : α ↦ false) i k j = 0 := by
  rw [koszulComulCount_def, card_eq_zero, eq_empty_iff_forall_notMem]; intro p hp
  rw [mem_filter] at hp; exact Bool.false_ne_true (by simpa [pairIsOdd_mk] using hp.2.symm)

/-- The Koszul braiding sign $\zeta(i, k, j) = (-1)^{\kappa(i, k, j)} \in \{\pm 1\} \subseteq
\mathbb{Z}$ for degree-$r$ matrix super-comultiplication. -/
def koszulComulSign (isOdd : α → Bool) (i k j : Fin r → α) : ℤ :=
  (-1 : ℤ) ^ koszulComulCount isOdd i k j

/-- Definitional expansion of `SchurSuperalgebra.koszulComulSign`. -/
lemma koszulComulSign_def (isOdd : α → Bool) (i k j : Fin r → α) :
    koszulComulSign isOdd i k j = (-1 : ℤ) ^ koszulComulCount isOdd i k j := rfl

/-- Product expansion of `SchurSuperalgebra.koszulComulSign` over
`SchurSuperalgebra.upperTriPairs`. -/
theorem koszulComulSign_eq_prod (isOdd : α → Bool) (i k j : Fin r → α) :
    koszulComulSign isOdd i k j = ∏ p ∈ upperTriPairs r,
      if (pairIsOdd isOdd (k p.1, j p.1) && pairIsOdd isOdd (i p.2, k p.2)) = true then (-1 : ℤ)
      else 1 := by
  rw [koszulComulSign_def, koszulComulCount_def, prod_ite, prod_const_one, mul_one, prod_const]

/-- Triviality of `SchurSuperalgebra.koszulComulSign` when the first two multiindices agree. -/
@[simp, grind =]
lemma koszulComulSign_left_self (isOdd : α → Bool) (i j : Fin r → α) :
    koszulComulSign isOdd i i j = 1 := by
  rw [koszulComulSign_def, koszulComulCount_left_self, pow_zero]

/-- Triviality of `SchurSuperalgebra.koszulComulSign` when the last two multiindices agree. -/
@[simp, grind =]
lemma koszulComulSign_right_self (isOdd : α → Bool) (i j : Fin r → α) :
    koszulComulSign isOdd i j j = 1 := by
  rw [koszulComulSign_def, koszulComulCount_right_self, pow_zero]

/-- In the purely even specialization $\mathrm{isOdd} \equiv \mathrm{false}$, the Koszul braiding
sign $\zeta(i, k, j)$ equals $1$ identically. -/
@[simp]
theorem koszulComulSign_false (i k j : Fin r → α) :
    koszulComulSign (fun _ : α ↦ false) i k j = 1 := by
  rw [koszulComulSign_def, koszulComulCount_false, pow_zero]

/-- Compatibility of `SchurSuperalgebra.koszulComulSign` with simultaneous permutation reindexing
and `SchurSuperalgebra.superInvSign`:
$\zeta(i \circ \pi, k \circ \pi, j \circ \pi)\, \varepsilon((i, k), \pi)\, \varepsilon((k, j), \pi)
= \varepsilon((i, j), \pi)\, \zeta(i, k, j)$. -/
theorem koszulComulSign_comp_perm (isOdd : α → Bool) (i k j : Fin r → α)
    (π : Equiv.Perm (Fin r)) :
    koszulComulSign isOdd (i ∘ π) (k ∘ π) (j ∘ π) *
        superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, k t)) π *
        superInvSign (pairIsOdd isOdd) (fun t ↦ (k t, j t)) π =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) π * koszulComulSign isOdd i k j := by
  have hkosz : koszulComulSign isOdd i k j = ∏ p ∈ upperTriPairs r,
      if (pairIsOdd isOdd (k (upperTriBij π p).1, j (upperTriBij π p).1) &&
          pairIsOdd isOdd (i (upperTriBij π p).2, k (upperTriBij π p).2)) = true then (-1 : ℤ)
      else 1 := by rw [koszulComulSign_eq_prod, ← prod_upperTriPairs_comp π]
  rw [koszulComulSign_eq_prod, superInvSign_eq_prod, superInvSign_eq_prod, superInvSign_eq_prod,
    hkosz]
  simp only [ite_eq_negOneBool, ← prod_mul_distrib, negOneBool_mul]
  refine prod_congr rfl fun p hp ↦ congr_arg negOneBool ?_
  rw [mem_upperTriPairs] at hp; rw [superInvPairBit_def, superInvPairBit_def, superInvPairBit_def]
  by_cases hπ : π p.1 < π p.2
  · rw [upperTriBij_of_lt hπ]; simp [decide_eq_false (not_lt_of_gt hπ)]
  · rw [upperTriBij_of_not_lt hπ]
    have hπ' : π p.2 < π p.1 :=
      (le_of_not_gt hπ).lt_of_ne (fun heq ↦ hp.ne (π.injective heq.symm))
    simp only [Function.comp_apply, pairIsOdd_mk, decide_eq_true hπ', Bool.true_and]
    generalize isOdd (i (π p.1)) = ia, isOdd (k (π p.1)) = ka, isOdd (j (π p.1)) = ja
    generalize isOdd (i (π p.2)) = ib, isOdd (k (π p.2)) = kb, isOdd (j (π p.2)) = jb
    cases ia <;> cases ka <;> cases ja <;> cases ib <;> cases kb <;> cases jb <;> rfl

/-- Coassociativity cocycle identity for `SchurSuperalgebra.koszulComulSign`:
$\zeta(i, k, j) \cdot \zeta(i, l, k) = \zeta(i, l, j) \cdot \zeta(l, k, j)$. -/
theorem koszulComulSign_coassoc (isOdd : α → Bool) (i l k j : Fin r → α) :
    koszulComulSign isOdd i k j * koszulComulSign isOdd i l k =
      koszulComulSign isOdd i l j * koszulComulSign isOdd l k j := by
  simp only [koszulComulSign_eq_prod, ite_eq_negOneBool, ← prod_mul_distrib, negOneBool_mul]
  refine prod_congr rfl fun p _ ↦ congr_arg negOneBool ?_
  rw [← pairIsOdd_xor isOdd (i p.2) (l p.2) (k p.2),
    ← pairIsOdd_xor isOdd (l p.1) (k p.1) (j p.1)]
  generalize pairIsOdd isOdd (i p.2, l p.2) = pb, pairIsOdd isOdd (l p.1, k p.1) = qa
  generalize pairIsOdd isOdd (l p.2, k p.2) = qb, pairIsOdd isOdd (k p.1, j p.1) = ra
  cases pb <;> cases qa <;> cases qb <;> cases ra <;> rfl

end KoszulBraidingSign

section SuperCoalgebraStructure

variable {α : Type*} {R : Type*} [CommRing R] {r : ℕ}

variable (R) in
private noncomputable def comulTerm [LinearOrder α] (isOdd : α → Bool) (i k j : Fin r → α) :
    SuperCoalgebra R isOdd r ⊗[R] SuperCoalgebra R isOdd r :=
  koszulComulSign isOdd i k j • (chi R isOdd i k ⊗ₜ[R] chi R isOdd k j)

private lemma comulTerm_comp_perm [LinearOrder α] (isOdd : α → Bool) (i k j : Fin r → α)
    (π : Equiv.Perm (Fin r)) :
    comulTerm R isOdd (i ∘ π) (k ∘ π) (j ∘ π) =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) π • comulTerm R isOdd i k j := by
  simp only [comulTerm, chi_comp_perm, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [mul_comm (superInvSign (pairIsOdd isOdd) (fun t ↦ (k t, j t)) π), ← mul_assoc,
    koszulComulSign_comp_perm]

variable (R) in
private noncomputable def comulSum [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (i j : Fin r → α) : SuperCoalgebra R isOdd r ⊗[R] SuperCoalgebra R isOdd r :=
  ∑ k : Fin r → α, comulTerm R isOdd i k j

private lemma comulSum_comp_perm [Fintype α] [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α)
    (π : Equiv.Perm (Fin r)) :
    comulSum R isOdd (i ∘ π) (j ∘ π) =
      superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) π • comulSum R isOdd i j := by
  dsimp [comulSum]
  rw [← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl α)), smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(by ext x; simp : (Equiv.arrowCongr π.symm (Equiv.refl α)) k = k ∘ π), comulTerm_comp_perm]

private lemma comulSum_eq_zero_of_not_isOddSquareFree [Fintype α] [LinearOrder α]
    {isOdd : α → Bool} {i j : Fin r → α} (hnot : ¬ IsOddSquareFree isOdd i j) :
    comulSum R isOdd i j = 0 := by
  rcases not_isOddSquareFree_iff.mp hnot with ⟨a, b, hab, hi, hj, hodd⟩
  let σ : Equiv.Perm (Fin r) := Equiv.swap a b
  have hsign : superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) σ = -1 :=
    superInvSign_swap_of_eq_of_isOdd hab (by simp [hi, hj]) hodd
  have hterm_eq (k : Fin r → α) (hk : k a = k b) : comulTerm R isOdd i k j = 0 := by
    by_cases hik : pairIsOdd isOdd (i a, k a) = true
    · simp [comulTerm, chi_eq_zero_of_not_isOddSquareFree R
        (not_isOddSquareFree_iff.mpr ⟨a, b, hab, hi, hk, hik⟩)]
    · have hkj : pairIsOdd isOdd (k a, j a) = true := by
        rw [← pairIsOdd_xor isOdd (i a) (k a) (j a)] at hodd; simpa [hik] using hodd
      simp [comulTerm, chi_eq_zero_of_not_isOddSquareFree R
        (not_isOddSquareFree_iff.mpr ⟨a, b, hab, hk, hj, hkj⟩)]
  let sEq : Finset (Fin r → α) := univ.filter fun k ↦ k a = k b
  let sLt : Finset (Fin r → α) := univ.filter fun k ↦ k a < k b
  let sGt : Finset (Fin r → α) := univ.filter fun k ↦ k b < k a
  have huniv : (univ : Finset (Fin r → α)) = sEq ∪ (sLt ∪ sGt) := by
    ext k; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff, sEq, sLt, sGt]
    exact (lt_trichotomy (k a) (k b)).elim (Or.inr ∘ Or.inl) (·.elim Or.inl (Or.inr ∘ Or.inr))
  have hdisj₁ : Disjoint sEq (sLt ∪ sGt) := disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    simp only [mem_filter, mem_union, sEq, sLt, sGt] at hk₁ hk₂
    rcases hk₂ with hk₂ | hk₂ <;> exact hk₂.2.ne (by simp [hk₁.2])
  have hdisj₂ : Disjoint sLt sGt := disjoint_left.mpr fun k hk₁ hk₂ ↦
    (mem_filter.mp hk₁).2.asymm (mem_filter.mp hk₂).2
  have hsEq : ∑ k ∈ sEq, comulTerm R isOdd i k j = 0 :=
    sum_eq_zero fun k hk ↦ hterm_eq k (mem_filter.mp hk).2
  have hsGt : ∑ k ∈ sGt, comulTerm R isOdd i k j = ∑ k ∈ sLt, comulTerm R isOdd i (k ∘ σ) j :=
    (sum_bij (fun k _ ↦ k ∘ σ) (fun k hk ↦ by simpa [sLt, sGt, σ] using hk)
      (fun _ _ _ _ h ↦ by ext x; simpa [σ] using congr_fun h (σ x))
      (fun k hk ↦ ⟨k ∘ σ, by simpa [sLt, sGt, σ] using hk, by ext x; simp [σ]⟩)
      (fun _ _ ↦ rfl)).symm
  dsimp [comulSum]
  rw [huniv, sum_union hdisj₁, sum_union hdisj₂, hsEq, zero_add, hsGt, ← sum_add_distrib]
  refine sum_eq_zero fun k _ ↦ ?_
  have hswap := comulTerm_comp_perm (R := R) isOdd i k j σ
  rw [comp_swap_of_eq hi, comp_swap_of_eq hj, hsign, neg_one_smul] at hswap
  rw [hswap, add_neg_cancel]

private lemma superCoalgebraComulOnOrbit_wd [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (pq₁ pq₂ : (Fin r → α) × (Fin r → α)) (h : @Setoid.r _ (bimultiindexSetoid α r) pq₁ pq₂) :
    normalOrderSign isOdd pq₁.1 pq₁.2 • ∑ k : Fin r → α,
        koszulComulSign isOdd pq₁.1 k pq₁.2 • (chi R isOdd pq₁.1 k ⊗ₜ[R] chi R isOdd k pq₁.2) =
      normalOrderSign isOdd pq₂.1 pq₂.2 • ∑ k : Fin r → α,
        koszulComulSign isOdd pq₂.1 k pq₂.2 •
          (chi R isOdd pq₂.1 k ⊗ₜ[R] chi R isOdd k pq₂.2) := by
  rcases pq₁ with ⟨i₁, j₁⟩; rcases pq₂ with ⟨i₂, j₂⟩; rcases h with ⟨π, hi, hj⟩
  dsimp only at hi hj ⊢; subst hi hj; symm
  change normalOrderSign isOdd (i₁ ∘ π) (j₁ ∘ π) • comulSum R isOdd (i₁ ∘ π) (j₁ ∘ π) =
    normalOrderSign isOdd i₁ j₁ • comulSum R isOdd i₁ j₁
  by_cases hosf : IsOddSquareFree isOdd i₁ j₁
  · rw [normalOrderSign_comp_perm hosf π, comulSum_comp_perm, smul_smul,
      mul_right_comm, superInvSign_mul_self, one_mul]
  · rw [comulSum_eq_zero_of_not_isOddSquareFree (R := R) hosf,
      comulSum_eq_zero_of_not_isOddSquareFree (R := R)
        (fun h ↦ hosf ((isOddSquareFree_comp_perm π).mp h)), smul_zero, smul_zero]

variable (R) in
/-- Value of the degree-$r$ supercoalgebra comultiplication on a single odd-square-free
$\Sigma_r$-orbit $[i, j] \in \mathcal{O}_{\mathrm{osf}}(\alpha, r)$, defined by
$\eta(i, j) \sum_k \zeta(i, k, j)\, \chi_{i, k} \otimes \chi_{k, j}$. -/
noncomputable def superCoalgebraComulOnOrbit [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (o : OddSquareFreeOrbit r isOdd) : SuperCoalgebra R isOdd r ⊗[R] SuperCoalgebra R isOdd r :=
  Quotient.lift (fun pq : (Fin r → α) × (Fin r → α) ↦ normalOrderSign isOdd pq.1 pq.2 •
      ∑ k : Fin r → α,
        koszulComulSign isOdd pq.1 k pq.2 • (chi R isOdd pq.1 k ⊗ₜ[R] chi R isOdd k pq.2))
    (fun pq₁ pq₂ h ↦ by exact superCoalgebraComulOnOrbit_wd isOdd pq₁ pq₂ h) o.val

variable (R) in
/-- Definitional expansion of `SchurSuperalgebra.superCoalgebraComulOnOrbit`. -/
lemma superCoalgebraComulOnOrbit_def [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (o : OddSquareFreeOrbit r isOdd) :
    superCoalgebraComulOnOrbit R isOdd o =
      Quotient.lift (fun pq : (Fin r → α) × (Fin r → α) ↦ normalOrderSign isOdd pq.1 pq.2 •
          ∑ k : Fin r → α,
            koszulComulSign isOdd pq.1 k pq.2 • (chi R isOdd pq.1 k ⊗ₜ[R] chi R isOdd k pq.2))
        (fun pq₁ pq₂ h ↦ by exact superCoalgebraComulOnOrbit_wd isOdd pq₁ pq₂ h) o.val := rfl

variable (R) in
/-- Evaluation of `SchurSuperalgebra.superCoalgebraComulOnOrbit` on the orbit `[i, j]`. -/
@[simp]
lemma superCoalgebraComulOnOrbit_mk [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (i j : Fin r → α) (hosf : IsOddSquareFree isOdd i j) :
    superCoalgebraComulOnOrbit R isOdd (oddSquareFreeOrbitMk i j hosf) = normalOrderSign isOdd i j •
      ∑ k : Fin r → α, koszulComulSign isOdd i k j • (chi R isOdd i k ⊗ₜ[R] chi R isOdd k j) := by
  rw [superCoalgebraComulOnOrbit_def, val_oddSquareFreeOrbitMk, bimultiindexOrbitMk_def]; rfl

variable (R) in
/-- The Koszul-signed matrix super-comultiplication
$\Delta : A(\alpha, r)_R \to A(\alpha, r)_R \otimes_R A(\alpha, r)_R$. -/
noncomputable def superCoalgebraComul [Fintype α] [LinearOrder α] (isOdd : α → Bool) :
    SuperCoalgebra R isOdd r →ₗ[R] SuperCoalgebra R isOdd r ⊗[R] SuperCoalgebra R isOdd r :=
  SuperCoalgebra.liftOrbit R isOdd (superCoalgebraComulOnOrbit R isOdd)

variable (R) in
/-- Definitional expansion of `SchurSuperalgebra.superCoalgebraComul`. -/
lemma superCoalgebraComul_def [Fintype α] [LinearOrder α] (isOdd : α → Bool) :
    (superCoalgebraComul R isOdd :
      SuperCoalgebra R isOdd r →ₗ[R] SuperCoalgebra R isOdd r ⊗[R] SuperCoalgebra R isOdd r) =
      SuperCoalgebra.liftOrbit R isOdd (superCoalgebraComulOnOrbit R isOdd) := rfl

variable (R) in
/-- On every signed coordinate monomial $\chi_{i, j}$ (including non-odd-square-free pairs, where
both sides vanish), $\Delta(\chi_{i, j}) = \sum_k \zeta(i, k, j)\, \chi_{i, k} \otimes
\chi_{k, j}$. -/
theorem comul_chi [Fintype α] [LinearOrder α] (isOdd : α → Bool) (i j : Fin r → α) :
    superCoalgebraComul R isOdd (chi R isOdd i j) =
      ∑ k : Fin r → α, koszulComulSign isOdd i k j • (chi R isOdd i k ⊗ₜ[R] chi R isOdd k j) := by
  by_cases hosf : IsOddSquareFree isOdd i j
  · rw [chi_def, map_zsmul, barChi_of_isOddSquareFree R hosf, superCoalgebraComul_def,
      SuperCoalgebra.liftOrbit_single, one_smul, superCoalgebraComulOnOrbit_mk, smul_smul,
      normalOrderSign_mul_self, one_smul]
  · change superCoalgebraComul R isOdd (chi R isOdd i j) = comulSum R isOdd i j
    rw [chi_eq_zero_of_not_isOddSquareFree R hosf, map_zero,
      comulSum_eq_zero_of_not_isOddSquareFree (R := R) hosf]

/-- Two $R$-linear maps out of `SchurSuperalgebra.SuperCoalgebra` into an $R$-module with additive
inverses are equal whenever they agree on all signed coordinate monomials $\chi_{i, j}$. -/
theorem SuperCoalgebra.linearMap_ext_chi [LinearOrder α] {isOdd : α → Bool}
    {M : Type*} [AddCommGroup M] [Module R M] {f g : SuperCoalgebra R isOdd r →ₗ[R] M}
    (h : ∀ i j : Fin r → α, f (chi R isOdd i j) = g (chi R isOdd i j)) : f = g := by
  refine (SuperCoalgebra.basis R r isOdd).ext fun ⟨q_orb, hq_orb⟩ ↦ ?_
  rw [SuperCoalgebra.basis_apply]
  refine Quotient.inductionOn q_orb (fun ⟨i, j⟩ hij ↦ ?_) hq_orb
  have hosf : IsOddSquareFree isOdd i j := (isOddSquareFreeOrbit_mk i j).mp hij
  have ho_eq : (⟨Quotient.mk (bimultiindexSetoid α r) (i, j), hij⟩ : OddSquareFreeOrbit r isOdd) =
      oddSquareFreeOrbitMk i j hosf := Subtype.ext (bimultiindexOrbitMk_def i j).symm
  have hbar : barChi R isOdd i j = normalOrderSign isOdd i j • chi R isOdd i j := by
    rw [chi_def, smul_smul, normalOrderSign_mul_self, one_smul]
  rw [ho_eq, ← barChi_of_isOddSquareFree R hosf, hbar, map_zsmul, map_zsmul, h i j]

/-- `CoalgebraStruct` instance equipping `SchurSuperalgebra.SuperCoalgebra` with Koszul-signed
super-comultiplication and the Kronecker counit. -/
noncomputable instance instCoalgebraStructSuperCoalgebra [Fintype α] [LinearOrder α]
    {isOdd : α → Bool} : CoalgebraStruct R (SuperCoalgebra R isOdd r) where
  comul := superCoalgebraComul R isOdd
  counit := superCoalgebraCounit R isOdd

/-- The `CoalgebraStruct.comul` map on `SuperCoalgebra` agrees with
`SchurSuperalgebra.superCoalgebraComul`. -/
@[simp]
lemma comul_eq_superCoalgebraComul [Fintype α] [LinearOrder α] {isOdd : α → Bool} :
    CoalgebraStruct.comul (R := R) (A := SuperCoalgebra R isOdd r) =
      superCoalgebraComul R isOdd := rfl

/-- The `CoalgebraStruct.counit` map on `SuperCoalgebra` agrees with
`SchurSuperalgebra.superCoalgebraCounit`. -/
@[simp]
lemma counit_eq_superCoalgebraCounit [Fintype α] [LinearOrder α] {isOdd : α → Bool} :
    CoalgebraStruct.counit (R := R) (A := SuperCoalgebra R isOdd r) =
      superCoalgebraCounit R isOdd := rfl

/-- Coassociative, counital $R$-coalgebra structure on `SchurSuperalgebra.SuperCoalgebra`. -/
noncomputable instance instCoalgebraSuperCoalgebra [Fintype α] [LinearOrder α]
    {isOdd : α → Bool} : Coalgebra R (SuperCoalgebra R isOdd r) where
  coassoc := SuperCoalgebra.linearMap_ext_chi fun i j ↦ by
    simp only [LinearMap.comp_apply, comul_eq_superCoalgebraComul, comul_chi, map_sum, map_zsmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
      TensorProduct.smul_tmul', smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [koszulComulSign_coassoc isOdd i k l j,
      ← TensorProduct.smul_tmul' (koszulComulSign isOdd k l j), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, mul_comm (koszulComulSign isOdd k l j)]
  rTensor_counit_comp_comul := SuperCoalgebra.linearMap_ext_chi fun i j ↦ by
    simp only [LinearMap.comp_apply, comul_eq_superCoalgebraComul, counit_eq_superCoalgebraCounit,
      comul_chi, map_sum, map_zsmul, LinearMap.rTensor_tmul, superCoalgebraCounit_chi,
      TensorProduct.mk_apply]
    rw [sum_eq_single i]
    · simp [koszulComulSign_left_self]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact False.elim (hi (mem_univ i))
  lTensor_counit_comp_comul := SuperCoalgebra.linearMap_ext_chi fun i j ↦ by
    simp only [LinearMap.comp_apply, comul_eq_superCoalgebraComul, counit_eq_superCoalgebraCounit,
      comul_chi, map_sum, map_zsmul, LinearMap.lTensor_tmul, superCoalgebraCounit_chi,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [sum_eq_single j]
    · simp [koszulComulSign_right_self]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (mem_univ j))

variable (R) in
/-- Convolution product in the Schur superalgebra $S(\alpha, r)_R$ evaluated on a signed coordinate
monomial $\chi_{i, j}$:
$(\varphi * \psi)(\chi_{i, j}) = \sum_k \zeta(i, k, j)\, \varphi(\chi_{i, k})\,
\psi(\chi_{k, j})$. -/
theorem schurMul_chi [Fintype α] [LinearOrder α] (isOdd : α → Bool)
    (φ ψ : SchurSuperalgebra R isOdd r) (i j : Fin r → α) :
    (φ * ψ).ofConv (chi R isOdd i j) =
      ∑ k : Fin r → α, koszulComulSign isOdd i k j •
        (φ.ofConv (chi R isOdd i k) * ψ.ofConv (chi R isOdd k j)) := by
  rw [LinearMap.convMul_apply]
  simp only [comul_eq_superCoalgebraComul, comul_chi, map_sum, map_zsmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

variable (R) in
/-- Evaluating the convolution unit $1 \in S(\alpha, r)_R$ on $\chi_{p, q}$ gives
$\delta_{p, q}$. -/
theorem schurOne_chi [Fintype α] [LinearOrder α] (isOdd : α → Bool) (p q : Fin r → α) :
    (1 : SchurSuperalgebra R isOdd r).ofConv (chi R isOdd p q) = if p = q then 1 else 0 := by
  rw [LinearMap.convOne_apply]; simpa using superCoalgebraCounit_chi R isOdd p q

end SuperCoalgebraStructure

section ParityPairingSemiring

private lemma zmod2_eq_or_eq_add_one (a p : ZMod 2) : a = p ∨ a = p + 1 :=
  (by decide : ∀ x y : ZMod 2, x = y ∨ x = y + 1) a p

variable {α : Type*} {R : Type*} [CommSemiring R] {r : ℕ}

/-- For homogeneous linear functionals $\varphi \in S(\alpha, r)_{R, p}$ and $\psi \in S(\alpha,
r)_{R, q}$ over a commutative semiring $R$, the scalar-product pairing $u \otimes v \mapsto
\varphi(u) \psi(v)$ vanishes on every opposite-parity summand
$A(\alpha, r)_{R, a} \otimes_R A(\alpha, r)_{R, p + q + 1 - a}$. -/
theorem mul_comp_tensorProduct_map_superCoalgebraParitySubmodule_eq_zero {isOdd : α → Bool}
    {p q : ZMod 2} {φ ψ : SchurSuperalgebra R isOdd r}
    (hφ : φ ∈ schurParitySubmodule R r isOdd p) (hψ : ψ ∈ schurParitySubmodule R r isOdd q)
    (a : ZMod 2) :
    (LinearMap.mul' R R ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv) ∘ₗ
      TensorProduct.map (superCoalgebraParitySubmodule R r isOdd a).subtype
        (superCoalgebraParitySubmodule R r isOdd (p + q + 1 - a)).subtype = 0 :=
  TensorProduct.ext' fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    rw [mem_schurParitySubmodule_iff] at hφ hψ
    rcases zmod2_eq_or_eq_add_one a p with rfl | hap
    · have hsub : a + q + 1 - a = q + 1 := by abel
      rw [hsub] at hv; simp [hψ v hv]
    · rw [hap] at hu; simp [hφ u hu]

end ParityPairingSemiring

section ParityGrading

variable {α : Type*} {R : Type*} [CommRing R] {r : ℕ}

/-- Compatibility of $\Delta$ with the $\mathbb{Z}/2\mathbb{Z}$-grading: for every $d \in
\mathbb{Z}/2\mathbb{Z}$ and $x \in A(\alpha, r)_{R, d}$, $\Delta(x) \in \sum_{q \in
\mathbb{Z}/2\mathbb{Z}} \mathrm{im}(A(\alpha, r)_{R, q} \otimes_R A(\alpha, r)_{R, d - q} \to
A(\alpha, r)_R \otimes_R A(\alpha, r)_R)$. -/
theorem comul_mem_parity_tensor [Fintype α] [LinearOrder α] {isOdd : α → Bool} {d : ZMod 2}
    {x : SuperCoalgebra R isOdd r} (hx : x ∈ superCoalgebraParitySubmodule R r isOdd d) :
    superCoalgebraComul R isOdd x ∈
      ⨆ q : ZMod 2, LinearMap.range (TensorProduct.map
        (superCoalgebraParitySubmodule R r isOdd q).subtype
        (superCoalgebraParitySubmodule R r isOdd (d - q)).subtype) := by
  rw [SuperCoalgebra.eq_finsupp_sum x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨q_orb, hq_orb⟩ ho ↦ ?_
  have hpar : orbitParity isOdd ⟨q_orb, hq_orb⟩ = d := by
    by_contra hnep
    exact (Finsupp.mem_support_iff.mp ho)
      (mem_superCoalgebraParitySubmodule_iff.mp hx ⟨q_orb, hq_orb⟩ hnep)
  refine Quotient.inductionOn q_orb (fun ⟨i, j⟩ hij hpar_ij ↦ ?_) hq_orb hpar
  have hosf : IsOddSquareFree isOdd i j := (isOddSquareFreeOrbit_mk i j).mp hij
  have ho_eq : (⟨Quotient.mk (bimultiindexSetoid α r) (i, j), hij⟩ : OddSquareFreeOrbit r isOdd) =
      oddSquareFreeOrbitMk i j hosf := Subtype.ext (bimultiindexOrbitMk_def i j).symm
  rw [ho_eq] at hpar_ij ⊢; rw [orbitParity_mk] at hpar_ij
  let o₀ := oddSquareFreeOrbitMk i j hosf
  have hsingle : (⟨Finsupp.single o₀ (x.toFinsupp o₀)⟩ : SuperCoalgebra R isOdd r) =
      x.toFinsupp o₀ • (normalOrderSign isOdd i j • chi R isOdd i j) := by
    rw [chi_def, smul_smul, normalOrderSign_mul_self, one_smul, barChi_of_isOddSquareFree R hosf]
    exact SuperCoalgebra.ext (by rw [SuperCoalgebra.toFinsupp_smul, Finsupp.smul_single', mul_one])
  rw [hsingle, map_smul, map_zsmul]
  refine Submodule.smul_mem _ _ (zsmul_mem ?_ _); rw [comul_chi]
  refine Submodule.sum_mem _ fun k _ ↦ zsmul_mem ?_ _
  have hkj_par : bimultiindexParity isOdd k j = d - bimultiindexParity isOdd i k := by
    rw [← hpar_ij, ← bimultiindexParity_trans isOdd i k j]; abel
  exact Submodule.mem_iSup_of_mem (bimultiindexParity isOdd i k)
    ⟨⟨chi R isOdd i k, chi_mem_superCoalgebraParitySubmodule isOdd i k⟩ ⊗ₜ[R]
      ⟨chi R isOdd k j, hkj_par ▸ chi_mem_superCoalgebraParitySubmodule isOdd k j⟩, rfl⟩

/-- The convolution unit $1 \in S(\alpha, r)_R$ is homogeneous of even parity $0 \in
\mathbb{Z}/2\mathbb{Z}$. -/
theorem one_mem_schurParitySubmodule_zero [Fintype α] [LinearOrder α] (isOdd : α → Bool) :
    (1 : SchurSuperalgebra R isOdd r) ∈ schurParitySubmodule R r isOdd 0 :=
  mem_schurParitySubmodule_iff.mpr fun _ hx ↦ by
    rw [zero_add] at hx; rw [LinearMap.convOne_apply, counit_eq_superCoalgebraCounit]
    simpa using counit_eq_zero_of_mem_odd hx

/-- The convolution product on the Schur superalgebra $S(\alpha, r)_R$ respects the
$\mathbb{Z}/2\mathbb{Z}$-grading: $S(\alpha, r)_{R, d_1} * S(\alpha, r)_{R, d_2} \subseteq
S(\alpha, r)_{R, d_1 + d_2}$. -/
theorem mul_mem_schurParitySubmodule [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    {d₁ d₂ : ZMod 2} {φ ψ : SchurSuperalgebra R isOdd r}
    (hφ : φ ∈ schurParitySubmodule R r isOdd d₁) (hψ : ψ ∈ schurParitySubmodule R r isOdd d₂) :
    φ * ψ ∈ schurParitySubmodule R r isOdd (d₁ + d₂) := by
  rw [mem_schurParitySubmodule_iff]; intro x hx
  rw [LinearMap.convMul_apply, comul_eq_superCoalgebraComul]
  let evalPair : SuperCoalgebra R isOdd r ⊗[R] SuperCoalgebra R isOdd r →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv
  have hle : (⨆ a : ZMod 2, LinearMap.range (TensorProduct.map
        (superCoalgebraParitySubmodule R r isOdd a).subtype
        (superCoalgebraParitySubmodule R r isOdd (d₁ + d₂ + 1 - a)).subtype)) ≤
      LinearMap.ker evalPair := iSup_le fun a _ ⟨z, hz⟩ ↦ by
    subst hz; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun
      (mul_comp_tensorProduct_map_superCoalgebraParitySubmodule_eq_zero hφ hψ a) z)
  exact LinearMap.mem_ker.mp (hle (comul_mem_parity_tensor hx))

end ParityGrading

section ComoduleDualActions

variable {α : Type*} {R : Type*} [CommRing R] {r : ℕ}

variable (R) in
/-- Bundled unital $R$-algebra homomorphism $\varphi \mapsto \lambda_\varphi$ from the Schur
superalgebra $S(\alpha, r)_R$ to $\mathrm{End}_R(A(\alpha, r)_R)$, realized as
`TauCeti.Comodule.convolutionAction` on the regular right comodule $A(\alpha, r)_R$. -/
noncomputable def superLeftActAlgHom [Fintype α] [LinearOrder α] (isOdd : α → Bool) (r : ℕ) :
    SchurSuperalgebra R isOdd r →ₐ[R] Module.End R (SuperCoalgebra R isOdd r) :=
  TauCeti.Comodule.convolutionAction (R := R)
    (C := SuperCoalgebra R isOdd r) (M := SuperCoalgebra R isOdd r)

variable (R) in
/-- Definitional expansion of `SchurSuperalgebra.superLeftActAlgHom`. -/
lemma superLeftActAlgHom_def [Fintype α] [LinearOrder α] (isOdd : α → Bool) (r : ℕ) :
    superLeftActAlgHom R isOdd r = TauCeti.Comodule.convolutionAction (R := R)
      (C := SuperCoalgebra R isOdd r) (M := SuperCoalgebra R isOdd r) := rfl

variable (R) in
/-- The left action algebra homomorphism `SchurSuperalgebra.superLeftActAlgHom` coincides with
`TauCeti.Comodule.convolutionAction` on the regular right comodule $A(\alpha, r)_R$. -/
theorem superLeftActAlgHom_eq_convolutionAction [Fintype α] [LinearOrder α]
    (isOdd : α → Bool) (r : ℕ) :
    superLeftActAlgHom R isOdd r = TauCeti.Comodule.convolutionAction (R := R)
      (C := SuperCoalgebra R isOdd r) (M := SuperCoalgebra R isOdd r) := rfl

/-- Canonical left comodule-dual operator $\lambda_\varphi = (\mathrm{id} \otimes \varphi) \circ
\Delta \in \mathrm{End}_R(A(\alpha, r)_R)$ associated to $\varphi \in S(\alpha, r)_R$, realized via
`TauCeti.Comodule.convolutionAction` on the regular right comodule $A(\alpha, r)_R$. -/
noncomputable def superLeftAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) :
    SuperCoalgebra R isOdd r →ₗ[R] SuperCoalgebra R isOdd r :=
  superLeftActAlgHom R isOdd r φ

variable (R) in
/-- Evaluating `SchurSuperalgebra.superLeftActAlgHom` on `φ` gives
`SchurSuperalgebra.superLeftAct φ`. -/
@[simp, grind =]
lemma superLeftActAlgHom_apply [Fintype α] [LinearOrder α] (isOdd : α → Bool) (r : ℕ)
    (φ : SchurSuperalgebra R isOdd r) :
    superLeftActAlgHom R isOdd r φ = superLeftAct φ := rfl

/-- The left comodule-dual operator `SchurSuperalgebra.superLeftAct` coincides with
`TauCeti.Comodule.coactComponent` on the regular right comodule $A(\alpha, r)_R$. -/
theorem superLeftAct_eq_coactComponent [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) :
    superLeftAct φ = TauCeti.Comodule.coactComponent (R := R)
      (C := SuperCoalgebra R isOdd r) (M := SuperCoalgebra R isOdd r) φ.ofConv :=
  LinearMap.ext fun x ↦ (TauCeti.Comodule.convolutionAction_apply φ x).trans
    (TauCeti.Comodule.coactComponent_apply φ.ofConv x).symm

/-- Explicit tensor-contraction formula $(\mathrm{id} \otimes \varphi) \circ \Delta$ for
`SchurSuperalgebra.superLeftAct`. -/
lemma superLeftAct_def [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) :
    superLeftAct φ = (TensorProduct.rid R (SuperCoalgebra R isOdd r)).toLinearMap.comp
      ((φ.ofConv.lTensor (SuperCoalgebra R isOdd r)).comp (superCoalgebraComul R isOdd)) :=
  LinearMap.ext fun x ↦ by
    rw [superLeftAct_eq_coactComponent, TauCeti.Comodule.coactComponent_apply,
      LinearMap.tensorComponent_def, TauCeti.Comodule.instSelf_coact]
    rfl

/-- Canonical right comodule-dual operator $\rho_\varphi = (\varphi \otimes \mathrm{id}) \circ
\Delta \in \mathrm{End}_R(A(\alpha, r)_R)$ associated to $\varphi \in S(\alpha, r)_R$. -/
noncomputable def superRightAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) :
    SuperCoalgebra R isOdd r →ₗ[R] SuperCoalgebra R isOdd r :=
  (TensorProduct.lid R (SuperCoalgebra R isOdd r)).toLinearMap.comp
    ((φ.ofConv.rTensor (SuperCoalgebra R isOdd r)).comp (superCoalgebraComul R isOdd))

/-- Definitional expansion of `SchurSuperalgebra.superRightAct`. -/
lemma superRightAct_def [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) :
    superRightAct φ = (TensorProduct.lid R (SuperCoalgebra R isOdd r)).toLinearMap.comp
      ((φ.ofConv.rTensor (SuperCoalgebra R isOdd r)).comp (superCoalgebraComul R isOdd)) := rfl

/-- Koszul-signed expansion of `SchurSuperalgebra.superLeftAct` on $\chi_{i, j}$. -/
@[simp]
theorem superLeftAct_chi [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) (i j : Fin r → α) :
    superLeftAct φ (chi R isOdd i j) =
      ∑ k : Fin r → α,
        koszulComulSign isOdd i k j • (φ.ofConv (chi R isOdd k j) • chi R isOdd i k) := by
  simp [superLeftAct_def, comul_chi]

/-- Koszul-signed expansion of `SchurSuperalgebra.superRightAct` on $\chi_{i, j}$. -/
@[simp]
theorem superRightAct_chi [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) (i j : Fin r → α) :
    superRightAct φ (chi R isOdd i j) =
      ∑ k : Fin r → α,
        koszulComulSign isOdd i k j • (φ.ofConv (chi R isOdd i k) • chi R isOdd k j) := by
  simp [superRightAct_def, comul_chi]

/-- The zero functional acts as zero under `SchurSuperalgebra.superLeftAct`. -/
@[simp]
lemma superLeftAct_zero [Fintype α] [LinearOrder α] {isOdd : α → Bool} :
    superLeftAct (0 : SchurSuperalgebra R isOdd r) = 0 :=
  (superLeftActAlgHom R isOdd r).map_zero

/-- Additivity of `SchurSuperalgebra.superLeftAct` in $\varphi \in S(\alpha, r)_R$. -/
lemma superLeftAct_add [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ ψ : SchurSuperalgebra R isOdd r) :
    superLeftAct (φ + ψ) = superLeftAct φ + superLeftAct ψ :=
  (superLeftActAlgHom R isOdd r).map_add φ ψ

/-- $R$-linearity of `SchurSuperalgebra.superLeftAct` in $\varphi \in S(\alpha, r)_R$. -/
lemma superLeftAct_smul [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (c : R) (φ : SchurSuperalgebra R isOdd r) :
    superLeftAct (c • φ) = c • superLeftAct φ :=
  map_smul (superLeftActAlgHom R isOdd r) c φ

/-- The convolution unit $1 \in S(\alpha, r)_R$ acts on the left as $\mathrm{id}$. -/
@[simp]
theorem superLeftAct_one [Fintype α] [LinearOrder α] {isOdd : α → Bool} :
    superLeftAct (1 : SchurSuperalgebra R isOdd r) = LinearMap.id :=
  (superLeftActAlgHom R isOdd r).map_one

/-- Multiplicativity of the left comodule-dual action:
$\lambda_{\varphi * \psi} = \lambda_\varphi \circ \lambda_\psi$. -/
theorem superLeftAct_mul [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ ψ : SchurSuperalgebra R isOdd r) :
    superLeftAct (φ * ψ) = (superLeftAct φ).comp (superLeftAct ψ) :=
  (superLeftActAlgHom R isOdd r).map_mul φ ψ

/-- The convolution unit $1 \in S(\alpha, r)_R$ acts on the right as $\mathrm{id}$. -/
@[simp]
theorem superRightAct_one [Fintype α] [LinearOrder α] {isOdd : α → Bool} :
    superRightAct (1 : SchurSuperalgebra R isOdd r) = LinearMap.id :=
  SuperCoalgebra.linearMap_ext_chi fun i j ↦ by
    rw [superRightAct_chi, LinearMap.id_apply, sum_eq_single i]
    · rw [schurOne_chi, ite_eq_left rfl, one_smul, koszulComulSign_left_self, one_smul]
    · intro k _ hki; rw [schurOne_chi, ite_eq_right (Ne.symm hki), zero_smul, smul_zero]
    · intro hi; exact (hi (mem_univ i)).elim

/-- Anti-multiplicativity of the right comodule-dual action:
$\rho_{\varphi * \psi} = \rho_\psi \circ \rho_\varphi$. -/
theorem superRightAct_mul [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ ψ : SchurSuperalgebra R isOdd r) :
    superRightAct (φ * ψ) = (superRightAct ψ).comp (superRightAct φ) :=
  SuperCoalgebra.linearMap_ext_chi fun i j ↦ by
    simp only [LinearMap.comp_apply, superRightAct_chi, schurMul_chi, map_sum, map_smul,
      sum_smul, smul_sum, ← Int.cast_smul_eq_zsmul R, smul_eq_mul, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ congr_arg (· • chi R isOdd k j) ?_
    have hz := congr_arg (Int.cast (R := R)) (koszulComulSign_coassoc isOdd i l k j)
    push_cast at hz
    rw [← mul_assoc _ _ (_ * _), hz, mul_mul_mul_comm]

/-- Bimodule commutativity of the comodule-dual left and right actions:
$\lambda_\varphi \circ \rho_\psi = \rho_\psi \circ \lambda_\varphi$. -/
theorem superLeftAct_comp_superRightAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ ψ : SchurSuperalgebra R isOdd r) :
    (superLeftAct φ).comp (superRightAct ψ) = (superRightAct ψ).comp (superLeftAct φ) :=
  SuperCoalgebra.linearMap_ext_chi fun i j ↦ by
    simp only [LinearMap.comp_apply, superLeftAct_chi, superRightAct_chi, map_sum,
      map_smul, smul_sum, ← Int.cast_smul_eq_zsmul R, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ congr_arg (· • chi R isOdd l k) ?_
    have hz := congr_arg (Int.cast (R := R)) (koszulComulSign_coassoc isOdd i l k j).symm
    push_cast at hz
    rw [mul_mul_mul_comm, hz, mul_comm (ψ.ofConv _) (φ.ofConv _), ← mul_mul_mul_comm]

/-- Pointwise bimodule commutativity $\lambda_\varphi(\rho_\psi(x)) =
\rho_\psi(\lambda_\varphi(x))$ on $A(\alpha, r)_R$. -/
theorem superLeftAct_superRightAct_apply [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ ψ : SchurSuperalgebra R isOdd r) (x : SuperCoalgebra R isOdd r) :
    superLeftAct φ (superRightAct ψ x) = superRightAct ψ (superLeftAct φ x) :=
  LinearMap.congr_fun (superLeftAct_comp_superRightAct φ ψ) x

/-- Every left row span $\mathrm{span}_R \{\chi_{i, q} \mid q \in \alpha^{[r]}\}$ in
$A(\alpha, r)_R$ is stable under `SchurSuperalgebra.superLeftAct`. -/
theorem leftRowSpan_chi_stable_superLeftAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) (i : Fin r → α) {x : SuperCoalgebra R isOdd r}
    (hx : x ∈ leftRowSpan R (chi R isOdd) i) :
    superLeftAct φ x ∈ leftRowSpan R (chi R isOdd) i :=
  (leftRowSpan_le_iff (p := (leftRowSpan R (chi R isOdd) i).comap (superLeftAct φ))).mpr (fun j ↦ by
    simp only [Submodule.mem_comap, superLeftAct_chi]
    exact Submodule.sum_mem _ fun k _ ↦
      zsmul_mem (Submodule.smul_mem _ _ (mem_leftRowSpan R (chi R isOdd) i k)) _) hx

/-- Every right column span $\mathrm{span}_R \{\chi_{p, j} \mid p \in \alpha^{[r]}\}$ in
$A(\alpha, r)_R$ is stable under `SchurSuperalgebra.superRightAct`. -/
theorem rightColSpan_chi_stable_superRightAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) (j : Fin r → α) {x : SuperCoalgebra R isOdd r}
    (hx : x ∈ rightColSpan R (chi R isOdd) j) :
    superRightAct φ x ∈ rightColSpan R (chi R isOdd) j :=
  (rightColSpan_le_iff (p := (rightColSpan R (chi R isOdd) j).comap (superRightAct φ))).mpr
    (fun i ↦ by
      simp only [Submodule.mem_comap, superRightAct_chi]
      exact Submodule.sum_mem _ fun k _ ↦
        zsmul_mem (Submodule.smul_mem _ _ (mem_rightColSpan R (chi R isOdd) k j)) _) hx

/-- The two-sided bimodule span $\mathrm{span}_R \{\chi_{p, q} \mid p, q \in \alpha^{[r]}\}$ in
$A(\alpha, r)_R$ is stable under `SchurSuperalgebra.superLeftAct`. -/
theorem bimoduleSpan_chi_stable_superLeftAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) {x : SuperCoalgebra R isOdd r}
    (hx : x ∈ bimoduleSpan R (chi R isOdd)) : superLeftAct φ x ∈ bimoduleSpan R (chi R isOdd) :=
  (bimoduleSpan_le_iff (p := (bimoduleSpan R (chi R isOdd)).comap (superLeftAct φ))).mpr
    (fun i j ↦ by
      simp only [Submodule.mem_comap, superLeftAct_chi]
      exact Submodule.sum_mem _ fun k _ ↦
        zsmul_mem (Submodule.smul_mem _ _ (mem_bimoduleSpan R (chi R isOdd) i k)) _) hx

/-- The two-sided bimodule span $\mathrm{span}_R \{\chi_{p, q} \mid p, q \in \alpha^{[r]}\}$ in
$A(\alpha, r)_R$ is stable under `SchurSuperalgebra.superRightAct`. -/
theorem bimoduleSpan_chi_stable_superRightAct [Fintype α] [LinearOrder α] {isOdd : α → Bool}
    (φ : SchurSuperalgebra R isOdd r) {x : SuperCoalgebra R isOdd r}
    (hx : x ∈ bimoduleSpan R (chi R isOdd)) : superRightAct φ x ∈ bimoduleSpan R (chi R isOdd) :=
  (bimoduleSpan_le_iff (p := (bimoduleSpan R (chi R isOdd)).comap (superRightAct φ))).mpr
    (fun i j ↦ by
      simp only [Submodule.mem_comap, superRightAct_chi]
      exact Submodule.sum_mem _ fun k _ ↦
        zsmul_mem (Submodule.smul_mem _ _ (mem_bimoduleSpan R (chi R isOdd) k j)) _) hx

/-- In the purely even specialization $\mathrm{isOdd} \equiv \mathrm{false}$, the coordinate
monomial family `SchurSuperalgebra.chi` satisfies `SchurSuperalgebra.IsSchurEquivariantFamily` for
any doubly indexed family of functionals in `SchurSuperalgebra`. -/
theorem isSchurEquivariantFamily_chi_false [Fintype α] [LinearOrder α]
    (ξ : (Fin r → α) → (Fin r → α) → SchurSuperalgebra R (fun _ : α ↦ false) r) :
    IsSchurEquivariantFamily R
      (fun u v ↦ superLeftAct (ξ u v)) (fun u v ↦ superRightAct (ξ u v))
      (fun u v a b ↦ (ξ u v).ofConv (chi R (fun _ : α ↦ false) a b))
      (chi R (fun _ : α ↦ false)) := by
  rw [isSchurEquivariantFamily_iff]
  refine ⟨fun u v i j ↦ ?_, fun u v i j ↦ ?_⟩
  · simp only [superLeftAct_chi, koszulComulSign_false, one_smul]
  · simp only [superRightAct_chi, koszulComulSign_false, one_smul]

end ComoduleDualActions

section Witnesses

/-- Non-degeneracy witness on $\mathrm{Fin}\, 2$ with parity indicator $(x \mapsto x == 1)$: there
exist odd-square-free multiindices $i, k, j : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, 2$ for which
`SchurSuperalgebra.koszulComulSign` equals $-1$. -/
theorem exists_koszulComulSign_eq_neg_one :
    ∃ i k j : Fin 2 → Fin 2,
      IsOddSquareFree (· == (1 : Fin 2)) i j ∧
        IsOddSquareFree (· == (1 : Fin 2)) i k ∧
        IsOddSquareFree (· == (1 : Fin 2)) k j ∧
        koszulComulSign (· == (1 : Fin 2)) i k j = -1 := by
  refine ⟨![0, 1], ![0, 0], ![1, 0], ?_, ?_, ?_, by decide⟩ <;>
    exact isOddSquareFree_iff.mpr fun a b hab hi hj ↦ by
      fin_cases a <;> fin_cases b <;> revert hab hi hj <;> decide

end Witnesses

end SchurSuperalgebra
