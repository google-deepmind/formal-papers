module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.ColumnReflection
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable

import TauCeti.GroupTheory.Coxeter.Dihedral

/-!
# Cartan Counterparts, Weyl Reflections, and Kac's Real-Root Sign Coherence

This module develops the Cartan-matrix, Weyl-group, and real-root foundations bridging
skew-symmetrizable cluster exchange matrices to Kac–Moody root systems:

1. **Barot–Geiss–Zelevinsky Cartan counterparts (`cartanCounterpart`)**: associates to any square
   integer matrix $B$ the matrix $A(B)$ with diagonal entries $2$ and off-diagonal entries
   $-|B_{i,j}|$, and bridges skew-symmetrizable exchange matrices (`Matrix.IsSkewSymmetrizer`) to
   symmetrizable generalized Cartan data (`TauCeti.SymmetrizableDatum`).
2. **Cartan bilinear forms, Weyl reflections, and real-root orbits**: defines the symmetrized
   bilinear form `cartanBilinForm`, simple root reflections `simpleRootReflection` and Weyl group
   `cartanWeylGroup` via `Matrix.columnReflection`, real roots (`IsCartanRealRootOf`,
   `IsCartanRealRoot`), Weyl invariance of the bilinear form, divisibility of real-root pairings,
   and reflections in arbitrary real roots.
3. **Kac's real-root sign coherence and positive real-root stability**: proves Kac's theorem
   (`nonneg_or_nonpos_of_isCartanRealRoot`) that every real root of an arbitrary generalized Cartan
   matrix has either all nonnegative or all nonpositive coordinates, together with stability of
   positive real roots distinct from $e_k$ under the simple reflection $s_k$
   (`simpleRootReflection_nonneg_of_isCartanRealRoot_of_ne_single`).

## Main declarations

- `TauCeti.cartanCounterpart`, `Matrix.IsSkewSymmetrizer.symmetrizes_cartanCounterpart`,
  `Matrix.IsSkewSymmetrizer.cartanCounterpart_eq_zero_iff`,
  `Matrix.IsSkewSymmetrizer.toSymmetrizableDatum`: Barot–Geiss–Zelevinsky Cartan counterpart and
  bridge to `TauCeti.SymmetrizableDatum`.
- `TauCeti.cartanBilinForm`, `TauCeti.simpleRootReflection`, `TauCeti.cartanWeylGroup`,
  `TauCeti.cartanBilinForm_simpleRootReflection`, `TauCeti.cartanBilinForm_weylGroup`:
  symmetrized Cartan bilinear form, simple reflections, Weyl group, and Weyl invariance.
- `TauCeti.IsCartanRealRootOf`, `TauCeti.IsCartanRealRoot`,
  `TauCeti.cartanBilinForm_self_of_isCartanRealRootOf`,
  `TauCeti.dvd_cartanBilinForm_of_isCartanRealRootOf`, `TauCeti.ne_zero_of_isCartanRealRoot`,
  `TauCeti.rootReflection_mem_cartanWeylGroup`: real roots of generalized Cartan matrices and
  reflections in arbitrary real roots.
- `TauCeti.nonneg_or_nonpos_of_isCartanRealRoot`, `TauCeti.pos_or_neg_of_isCartanRealRoot`,
  `TauCeti.simpleRootReflection_nonneg_of_isCartanRealRoot_of_ne_single`: Kac's sign-coherence
  theorem and action of simple reflections on positive real roots.
- `TauCeti.exists_nontrivial_pos_isCartanRealRoot`,
  `TauCeti.exists_nontrivial_not_isCartanRealRoot`: nontrivial positive and separation witnesses
  for real roots on `Fin 2`.

## Source correspondence

- `def:cs-cartan-counterpart-companion`: `TauCeti.cartanCounterpart`,
  `Matrix.IsSkewSymmetrizer.symmetrizes_cartanCounterpart`,
  `Matrix.IsSkewSymmetrizer.cartanCounterpart_eq_zero_iff`,
  `Matrix.IsSkewSymmetrizer.toSymmetrizableDatum`.
- `def:cs-kac-moody-real-roots`: `TauCeti.cartanBilinForm`, `TauCeti.simpleRootReflection`,
  `TauCeti.cartanWeylGroup`, `TauCeti.IsCartanRealRootOf`, `TauCeti.IsCartanRealRoot`.
- `thm:cs-weyl-invariance-and-rank-two`: `TauCeti.cartanBilinForm_simpleRootReflection`,
  `TauCeti.cartanBilinForm_weylGroup`, `TauCeti.cartanBilinForm_self_of_isCartanRealRootOf`,
  `TauCeti.dvd_cartanBilinForm_of_isCartanRealRootOf`, `TauCeti.ne_zero_of_isCartanRealRoot`,
  `TauCeti.rootReflection_mem_cartanWeylGroup`, `TauCeti.nonneg_or_nonpos_of_isCartanRealRoot`,
  `TauCeti.pos_or_neg_of_isCartanRealRoot`,
  `TauCeti.simpleRootReflection_nonneg_of_isCartanRealRoot_of_ne_single`.
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Barot–Geiss–Zelevinsky Cartan Counterparts and Symmetrizable Data -/

section CartanCounterpart

/-- The **Barot–Geiss–Zelevinsky Cartan counterpart** $A(B)$ of a square integer matrix $B$,
defined by $A(B)_{i,i} = 2$ on the diagonal and $A(B)_{i,j} = -|B_{i,j}|$ off the diagonal. -/
def cartanCounterpart {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else -|B i j|

theorem cartanCounterpart_def {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    cartanCounterpart B = Matrix.of fun i j ↦ if i = j then 2 else -|B i j| := rfl

@[simp, grind =]
theorem cartanCounterpart_apply {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (i j : I) :
    cartanCounterpart B i j = if i = j then 2 else -|B i j| := rfl

/-- Diagonal entries of the Cartan counterpart $A(B)$ are equal to $2$. -/
theorem cartanCounterpart_apply_self {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (i : I) :
    cartanCounterpart B i i = 2 := by simp

/-- Entrywise formula for the Cartan counterpart $A(B)$ off the diagonal:
$A(B)_{i,j} = -|B_{i,j}|$ for $i \ne j$. -/
theorem cartanCounterpart_apply_of_ne {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) {i j : I}
    (hij : i ≠ j) : cartanCounterpart B i j = -|B i j| := by simp [hij]

/-- Off-diagonal entries of the Cartan counterpart $A(B)$ are nonpositive. -/
theorem cartanCounterpart_nonpos_of_ne {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) {i j : I}
    (hij : i ≠ j) : cartanCounterpart B i j ≤ 0 :=
  (cartanCounterpart_apply_of_ne B hij).symm ▸ neg_nonpos.mpr (abs_nonneg (B i j))

/-- Off the diagonal ($i \ne j$), $A(B)_{i,j} = 0$ if and only if $B_{i,j} = 0$. -/
theorem cartanCounterpart_eq_zero_iff_of_ne {I : Type*} [DecidableEq I] (B : Matrix I I ℤ)
    {i j : I} (hij : i ≠ j) : cartanCounterpart B i j = 0 ↔ B i j = 0 := by
  rw [cartanCounterpart_apply_of_ne B hij, neg_eq_zero, abs_eq_zero]

@[simp]
theorem cartanCounterpart_neg {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    cartanCounterpart (-B) = cartanCounterpart B := by
  ext i j; simp

/-- Entrywise transposition commutes with taking the Cartan counterpart:
$A(B^{\mathsf{T}}) = A(B)^{\mathsf{T}}$. -/
theorem cartanCounterpart_transpose {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) :
    cartanCounterpart Bᵀ = (cartanCounterpart B)ᵀ := by
  ext i j; simp [eq_comm]

/-- A skew-symmetrizer $d$ of $B$ symmetrizes the Cartan counterpart $A(B)$. -/
theorem _root_.Matrix.IsSkewSymmetrizer.symmetrizes_cartanCounterpart {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (i j : I) :
    d i * cartanCounterpart B i j = d j * cartanCounterpart B j i := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  · rw [cartanCounterpart_apply_of_ne B hij, cartanCounterpart_apply_of_ne B hij.symm]
    have h1 : |d i * B i j| = |-(d j * B j i)| := congrArg abs (hB.mul_apply i j)
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (hB.pos i), abs_of_pos (hB.pos j)] at h1
    rw [mul_neg, h1, ← mul_neg]

/-- For a skew-symmetrizable matrix $B$, the Cartan counterpart $A(B)$ has symmetric zero
pattern. -/
theorem _root_.Matrix.IsSkewSymmetrizer.cartanCounterpart_eq_zero_iff {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) {i j : I} :
    cartanCounterpart B i j = 0 ↔ cartanCounterpart B j i = 0 := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  · rw [cartanCounterpart_eq_zero_iff_of_ne B hij, cartanCounterpart_eq_zero_iff_of_ne B hij.symm]
    exact hB.apply_eq_zero_iff

/-- A skew-symmetrizable integer matrix $B$ with skew-symmetrizer $d$ induces a symmetrizable
generalized Cartan datum with Cartan matrix `cartanCounterpart B`. -/
def _root_.Matrix.IsSkewSymmetrizer.toSymmetrizableDatum {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) : SymmetrizableDatum I where
  cartan := cartanCounterpart B
  isGeneralizedCartan :=
    { diag i := cartanCounterpart_apply_self B i
      offDiag_nonpos _ _ hij := cartanCounterpart_nonpos_of_ne B hij
      zero_comm _ _ := hB.cartanCounterpart_eq_zero_iff }
  symmetrizer i := (d i).toNat
  symmetrizer_pos i := Int.pos_iff_toNat_pos.mp (hB.pos i)
  symmetrizes i j := by
    rw [Int.toNat_of_nonneg (hB.pos i).le, Int.toNat_of_nonneg (hB.pos j).le]
    exact hB.symmetrizes_cartanCounterpart i j

@[simp]
theorem _root_.Matrix.IsSkewSymmetrizer.toSymmetrizableDatum_cartan {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) :
    hB.toSymmetrizableDatum.cartan = cartanCounterpart B := rfl

/-- The natural-number symmetrizer of `hB.toSymmetrizableDatum` at $i$ is `(d i).toNat`. -/
theorem _root_.Matrix.IsSkewSymmetrizer.toSymmetrizableDatum_symmetrizer {I : Type*}
    [DecidableEq I] {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (i : I) :
    hB.toSymmetrizableDatum.symmetrizer i = (d i).toNat := rfl

@[simp]
theorem _root_.Matrix.IsSkewSymmetrizer.natCast_toSymmetrizableDatum_symmetrizer {I : Type*}
    [DecidableEq I] {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (i : I) :
    (hB.toSymmetrizableDatum.symmetrizer i : ℤ) = d i := Int.toNat_of_nonneg (hB.pos i).le

/-- Entrywise formula for the symmetrized matrix of `hB.toSymmetrizableDatum`: entry $(i, j)$
equals $d_i A(B)_{i,j}$. -/
theorem _root_.Matrix.IsSkewSymmetrizer.toSymmetrizableDatum_symmetrizedMatrix_apply {I : Type*}
    [DecidableEq I] {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d) (i j : I) :
    hB.toSymmetrizableDatum.symmetrizedMatrix i j = d i * cartanCounterpart B i j := by simp

end CartanCounterpart

/-! ### 2. Cartan Bilinear Form, Simple Reflections, Weyl Group, and Real Roots -/

section CartanBilinForm

variable {I : Type*} [Fintype I]

/-- The $\mathbb{Z}$-valued bilinear form $(u, v) = \sum_{i, j \in I} u_i (d_i A_{i,j}) v_j$
associated to an integer matrix $A$ and weight family $d : I \to \mathbb{Z}$. -/
def cartanBilinForm (A : Matrix I I ℤ) (d : I → ℤ) (u v : I → ℤ) : ℤ :=
  ∑ i : I, ∑ j : I, u i * (d i * A i j) * v j

theorem cartanBilinForm_def (A : Matrix I I ℤ) (d : I → ℤ) (u v : I → ℤ) :
    cartanBilinForm A d u v = ∑ i : I, ∑ j : I, u i * (d i * A i j) * v j := rfl

/-- When $d$ symmetrizes $A$, `cartanBilinForm A d` is symmetric. -/
theorem cartanBilinForm_comm {A : Matrix I I ℤ} {d : I → ℤ}
    (hd : ∀ i j, d i * A i j = d j * A j i) (u v : I → ℤ) :
    cartanBilinForm A d u v = cartanBilinForm A d v u := by
  rw [cartanBilinForm_def, cartanBilinForm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hd i j]; ring

@[simp]
theorem cartanBilinForm_zero_left (A : Matrix I I ℤ) (d : I → ℤ) (v : I → ℤ) :
    cartanBilinForm A d 0 v = 0 := by simp [cartanBilinForm]

@[simp]
theorem cartanBilinForm_zero_right (A : Matrix I I ℤ) (d : I → ℤ) (u : I → ℤ) :
    cartanBilinForm A d u 0 = 0 := by simp [cartanBilinForm]

/-- Left additivity of `cartanBilinForm A d`. -/
theorem cartanBilinForm_add_left (A : Matrix I I ℤ) (d : I → ℤ) (u₁ u₂ v : I → ℤ) :
    cartanBilinForm A d (u₁ + u₂) v = cartanBilinForm A d u₁ v + cartanBilinForm A d u₂ v := by
  simp only [cartanBilinForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `cartanBilinForm A d`. -/
theorem cartanBilinForm_add_right (A : Matrix I I ℤ) (d : I → ℤ) (u v₁ v₂ : I → ℤ) :
    cartanBilinForm A d u (v₁ + v₂) = cartanBilinForm A d u v₁ + cartanBilinForm A d u v₂ := by
  simp only [cartanBilinForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem cartanBilinForm_neg_left (A : Matrix I I ℤ) (d : I → ℤ) (u v : I → ℤ) :
    cartanBilinForm A d (-u) v = -cartanBilinForm A d u v := by
  simp [cartanBilinForm, ← Finset.sum_neg_distrib]

@[simp]
theorem cartanBilinForm_neg_right (A : Matrix I I ℤ) (d : I → ℤ) (u v : I → ℤ) :
    cartanBilinForm A d u (-v) = -cartanBilinForm A d u v := by
  simp [cartanBilinForm, ← Finset.sum_neg_distrib]

/-- Left compatibility of `cartanBilinForm A d` with subtraction. -/
theorem cartanBilinForm_sub_left (A : Matrix I I ℤ) (d : I → ℤ) (u₁ u₂ v : I → ℤ) :
    cartanBilinForm A d (u₁ - u₂) v = cartanBilinForm A d u₁ v - cartanBilinForm A d u₂ v := by
  rw [sub_eq_add_neg, cartanBilinForm_add_left, cartanBilinForm_neg_left, sub_eq_add_neg]

/-- Right compatibility of `cartanBilinForm A d` with subtraction. -/
theorem cartanBilinForm_sub_right (A : Matrix I I ℤ) (d : I → ℤ) (u v₁ v₂ : I → ℤ) :
    cartanBilinForm A d u (v₁ - v₂) = cartanBilinForm A d u v₁ - cartanBilinForm A d u v₂ := by
  rw [sub_eq_add_neg, cartanBilinForm_add_right, cartanBilinForm_neg_right, sub_eq_add_neg]

/-- Left $\mathbb{Z}$-scalar homogeneity of `cartanBilinForm A d`. -/
theorem cartanBilinForm_smul_left (A : Matrix I I ℤ) (d : I → ℤ) (c : ℤ) (u v : I → ℤ) :
    cartanBilinForm A d (c • u) v = c * cartanBilinForm A d u v := by
  simp only [cartanBilinForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right $\mathbb{Z}$-scalar homogeneity of `cartanBilinForm A d`. -/
theorem cartanBilinForm_smul_right (A : Matrix I I ℤ) (d : I → ℤ) (c : ℤ) (u v : I → ℤ) :
    cartanBilinForm A d u (c • v) = c * cartanBilinForm A d u v := by
  simp only [cartanBilinForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section Decidable

variable [DecidableEq I]

@[simp, grind =]
theorem cartanBilinForm_single_single (A : Matrix I I ℤ) (d : I → ℤ) (i j : I) (a b : ℤ) :
    cartanBilinForm A d (Pi.single i a) (Pi.single j b) = a * (d i * A i j) * b := by
  simp [cartanBilinForm, Pi.single_apply]

/-- When $A$ has diagonal $2$, the $i$-th standard basis vector $e_i$ has paired value
$(e_i, e_i) = 2 d_i$ under `cartanBilinForm A d`. -/
theorem cartanBilinForm_single_self {A : Matrix I I ℤ} (hdiag : ∀ i, A i i = 2) (d : I → ℤ)
    (i : I) : cartanBilinForm A d (Pi.single i 1) (Pi.single i 1) = 2 * d i := by
  rw [cartanBilinForm_single_single, hdiag i]; ring

/-- Pairing the $i$-th standard basis vector $e_i$ on the left with $v$ under
`cartanBilinForm A d` yields $d_i \sum_j A_{i,j} v_j$. -/
theorem cartanBilinForm_single_left (A : Matrix I I ℤ) (d : I → ℤ) (i : I) (v : I → ℤ) :
    cartanBilinForm A d (Pi.single i 1) v = d i * ∑ j : I, A i j * v j := by
  rw [cartanBilinForm_def, Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [Pi.single_eq_same, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Decidable

end CartanBilinForm

section WeylReflectionsAndRealRoots

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The **simple root reflection** $s_k : \mathbb{Z}^I \simeq_{\mathbb{Z}} \mathbb{Z}^I$ associated
to an integer matrix $A$ with diagonal $2$ (in Kac's convention $s_k(e_j) = e_j - A_{k,j} e_k$),
defined as `Matrix.columnReflection Aᵀ (fun i ↦ hdiag i) k`. -/
noncomputable def simpleRootReflection (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I) :
    (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  Matrix.columnReflection Aᵀ (fun i ↦ hdiag i) k

/-- The **Cartan Weyl group** $W(A) \le \mathrm{GL}_{\mathbb{Z}}(\mathbb{Z}^I)$ generated by the
simple root reflections `simpleRootReflection A hdiag k`. -/
noncomputable def cartanWeylGroup (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) :
    Subgroup ((I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :=
  Matrix.columnReflectionGroup Aᵀ (fun i ↦ hdiag i)

theorem simpleRootReflection_def (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I) :
    simpleRootReflection A hdiag k = Matrix.columnReflection Aᵀ (fun i ↦ hdiag i) k := rfl

theorem cartanWeylGroup_def (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) :
    cartanWeylGroup A hdiag = Matrix.columnReflectionGroup Aᵀ (fun i ↦ hdiag i) := rfl

/-- Explicit formula for the simple root reflection $s_k(v)$:
$s_k(v) = v - (\sum_j A_{k,j} v_j) e_k$. -/
theorem simpleRootReflection_apply (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I)
    (v : I → ℤ) : simpleRootReflection A hdiag k v = v - (∑ j : I, A k j * v j) • Pi.single k 1 :=
  Matrix.columnReflection_apply Aᵀ (fun i ↦ hdiag i) k v

@[simp]
theorem simpleRootReflection_apply_same (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I)
    (v : I → ℤ) : simpleRootReflection A hdiag k v k = v k - ∑ j : I, A k j * v j :=
  Matrix.columnReflection_apply_same Aᵀ (fun i ↦ hdiag i) k v

@[simp]
theorem simpleRootReflection_apply_of_ne (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) {k j : I}
    (hj : j ≠ k) (v : I → ℤ) : simpleRootReflection A hdiag k v j = v j :=
  Matrix.columnReflection_apply_of_ne Aᵀ (fun i ↦ hdiag i) hj v

@[simp]
theorem simpleRootReflection_single_self (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I) :
    simpleRootReflection A hdiag k (Pi.single k 1) = -Pi.single k 1 :=
  Matrix.columnReflection_single_self Aᵀ (fun i ↦ hdiag i) k

/-- Action of the simple root reflection $s_k$ on any standard basis vector $e_j$:
$s_k(e_j) = e_j - A_{k,j} e_k$. -/
theorem simpleRootReflection_single (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k j : I) :
    simpleRootReflection A hdiag k (Pi.single j 1) = Pi.single j 1 - A k j • Pi.single k 1 := by
  rw [simpleRootReflection_apply]; simp [Pi.single_apply]

/-- Every simple root reflection $s_k$ is an involution. -/
theorem simpleRootReflection_involutive (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I) :
    Function.Involutive (simpleRootReflection A hdiag k) :=
  Matrix.columnReflection_involutive Aᵀ (fun i ↦ hdiag i) k

@[simp]
theorem simpleRootReflection_simpleRootReflection (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (k : I) (v : I → ℤ) : simpleRootReflection A hdiag k (simpleRootReflection A hdiag k v) = v :=
  simpleRootReflection_involutive A hdiag k v

@[simp]
theorem simpleRootReflection_symm (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (k : I) :
    (simpleRootReflection A hdiag k).symm = simpleRootReflection A hdiag k :=
  Matrix.columnReflection_symm Aᵀ (fun i ↦ hdiag i) k

@[simp]
theorem simpleRootReflection_mem_cartanWeylGroup (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (k : I) : simpleRootReflection A hdiag k ∈ cartanWeylGroup A hdiag :=
  Matrix.columnReflection_mem_columnReflectionGroup Aᵀ (fun i ↦ hdiag i) k

/-- Every simple root reflection preserves the symmetrized Cartan bilinear form. -/
theorem cartanBilinForm_simpleRootReflection (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    {d : I → ℤ} (hd : ∀ i j, d i * A i j = d j * A j i) (k : I) (u v : I → ℤ) :
    cartanBilinForm A d (simpleRootReflection A hdiag k u)
      (simpleRootReflection A hdiag k v) = cartanBilinForm A d u v := by
  rw [simpleRootReflection_apply, simpleRootReflection_apply, cartanBilinForm_sub_left,
    cartanBilinForm_sub_right, cartanBilinForm_sub_right, cartanBilinForm_smul_left,
    cartanBilinForm_smul_left, cartanBilinForm_smul_right, cartanBilinForm_smul_right,
    cartanBilinForm_single_self hdiag d k, cartanBilinForm_single_left,
    cartanBilinForm_comm hd u (Pi.single k 1), cartanBilinForm_single_left]
  ring

private theorem cartanBilinForm_self_weylGroup (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    {d : I → ℤ} (hd : ∀ i j, d i * A i j = d j * A j i)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ cartanWeylGroup A hdiag) (u : I → ℤ) :
    cartanBilinForm A d (w u) (w u) = cartanBilinForm A d u u := by
  have hmem : w u ∈ MulAction.orbit (cartanWeylGroup A hdiag) u := ⟨⟨w, hw⟩, rfl⟩
  exact Matrix.orbit_columnReflectionGroup_subset
    (S := {x | cartanBilinForm A d x x = cartanBilinForm A d u u})
    (fun k x hx ↦ (cartanBilinForm_simpleRootReflection A hdiag hd k x x).trans hx) rfl hmem

/-- Every element of the Cartan Weyl group preserves the symmetrized Cartan bilinear form. -/
theorem cartanBilinForm_weylGroup (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    {d : I → ℤ} (hd : ∀ i j, d i * A i j = d j * A j i)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ cartanWeylGroup A hdiag) (u v : I → ℤ) :
    cartanBilinForm A d (w u) (w v) = cartanBilinForm A d u v := by
  have hsum := cartanBilinForm_self_weylGroup A hdiag hd hw (u + v)
  have hu := cartanBilinForm_self_weylGroup A hdiag hd hw u
  have hv := cartanBilinForm_self_weylGroup A hdiag hd hw v
  rw [map_add, cartanBilinForm_add_left, cartanBilinForm_add_right, cartanBilinForm_add_right,
    cartanBilinForm_comm hd (w v) (w u), cartanBilinForm_add_left, cartanBilinForm_add_right,
    cartanBilinForm_add_right, cartanBilinForm_comm hd v u, hu, hv] at hsum
  omega

/-- A vector $\alpha \in \mathbb{Z}^I$ is a **real root in the Weyl orbit of the $i$-th simple
root** if $\alpha \in W(A) \cdot e_i$. -/
def IsCartanRealRootOf (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (i : I) (α : I → ℤ) : Prop :=
  α ∈ MulAction.orbit (cartanWeylGroup A hdiag) (Pi.single i 1 : I → ℤ)

/-- A vector $\alpha \in \mathbb{Z}^I$ is a **real root** of $A$ if it lies in the $W(A)$-orbit of
some simple root $e_i$. -/
def IsCartanRealRoot (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (α : I → ℤ) : Prop :=
  ∃ i : I, IsCartanRealRootOf A hdiag i α

theorem isCartanRealRootOf_def (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (i : I) (α : I → ℤ) :
    IsCartanRealRootOf A hdiag i α =
      (α ∈ MulAction.orbit (cartanWeylGroup A hdiag) (Pi.single i 1 : I → ℤ)) := rfl

/-- Characterization of `IsCartanRealRootOf A hdiag i α` as existence of $w \in W(A)$ with
$w(e_i) = \alpha$. -/
@[grind =]
theorem isCartanRealRootOf_iff (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (i : I) (α : I → ℤ) :
    IsCartanRealRootOf A hdiag i α ↔ ∃ w ∈ cartanWeylGroup A hdiag, w (Pi.single i 1) = α :=
  ⟨fun ⟨⟨w, hw⟩, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨⟨w, hw⟩, h⟩⟩

theorem isCartanRealRoot_def (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (α : I → ℤ) :
    IsCartanRealRoot A hdiag α = ∃ i : I, IsCartanRealRootOf A hdiag i α := rfl

/-- Characterization of `IsCartanRealRoot A hdiag α` as existence of $i \in I$ and $w \in W(A)$
with $w(e_i) = \alpha$. -/
@[grind =]
theorem isCartanRealRoot_iff (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (α : I → ℤ) :
    IsCartanRealRoot A hdiag α ↔
      ∃ (i : I) (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)),
        w ∈ cartanWeylGroup A hdiag ∧ w (Pi.single i 1) = α := by
  simp only [IsCartanRealRoot, isCartanRealRootOf_iff]

@[simp]
theorem isCartanRealRootOf_single_self (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (i : I) :
    IsCartanRealRootOf A hdiag i (Pi.single i 1) :=
  MulAction.mem_orbit_self (Pi.single i 1 : I → ℤ)

@[simp]
theorem isCartanRealRoot_single (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (i : I) :
    IsCartanRealRoot A hdiag (Pi.single i 1) :=
  ⟨i, isCartanRealRootOf_single_self A hdiag i⟩

@[simp]
theorem isCartanRealRootOf_simpleRootReflection_iff (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (k i : I) {α : I → ℤ} : IsCartanRealRootOf A hdiag i (simpleRootReflection A hdiag k α) ↔
      IsCartanRealRootOf A hdiag i α :=
  Matrix.columnReflection_mem_orbit_iff Aᵀ (fun i ↦ hdiag i) k

@[simp]
theorem isCartanRealRoot_simpleRootReflection_iff (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (k : I) {α : I → ℤ} : IsCartanRealRoot A hdiag (simpleRootReflection A hdiag k α) ↔
      IsCartanRealRoot A hdiag α :=
  exists_congr fun i ↦ isCartanRealRootOf_simpleRootReflection_iff A hdiag k i

@[simp]
theorem isCartanRealRootOf_neg_iff (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) (i : I)
    {α : I → ℤ} : IsCartanRealRootOf A hdiag i (-α) ↔ IsCartanRealRootOf A hdiag i α :=
  ⟨fun h ↦ neg_neg α ▸ Matrix.neg_mem_orbit_single Aᵀ (fun i ↦ hdiag i) h,
    Matrix.neg_mem_orbit_single Aᵀ (fun i ↦ hdiag i)⟩

@[simp]
theorem isCartanRealRoot_neg_iff (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2) {α : I → ℤ} :
    IsCartanRealRoot A hdiag (-α) ↔ IsCartanRealRoot A hdiag α :=
  exists_congr fun i ↦ isCartanRealRootOf_neg_iff A hdiag i

/-- Orbits `IsCartanRealRootOf A hdiag i` are stable under the Cartan Weyl group. -/
theorem IsCartanRealRootOf.weylGroup_apply {A : Matrix I I ℤ} {hdiag : ∀ i, A i i = 2}
    {i : I} {α : I → ℤ} (hα : IsCartanRealRootOf A hdiag i α)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ cartanWeylGroup A hdiag) :
    IsCartanRealRootOf A hdiag i (w α) := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := hα
  exact ⟨⟨w, hw⟩ * ⟨g, hg⟩, rfl⟩

/-- Real roots of $A$ are stable under the action of the Cartan Weyl group. -/
theorem IsCartanRealRoot.weylGroup_apply {A : Matrix I I ℤ} {hdiag : ∀ i, A i i = 2} {α : I → ℤ}
    (hα : IsCartanRealRoot A hdiag α) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ cartanWeylGroup A hdiag) : IsCartanRealRoot A hdiag (w α) :=
  let ⟨i, hi⟩ := hα; ⟨i, hi.weylGroup_apply hw⟩

/-- Every real root $\alpha \in W(A) \cdot e_i$ has squared Cartan norm
$(\alpha, \alpha) = 2 d_i$. -/
theorem cartanBilinForm_self_of_isCartanRealRootOf (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    {d : I → ℤ} (hd : ∀ i j, d i * A i j = d j * A j i) {i : I} {α : I → ℤ}
    (hα : IsCartanRealRootOf A hdiag i α) :
    cartanBilinForm A d α α = 2 * d i := by
  obtain ⟨w, hw, rfl⟩ := (isCartanRealRootOf_iff A hdiag i α).mp hα
  rw [cartanBilinForm_weylGroup A hdiag hd hw, cartanBilinForm_single_self hdiag d i]

/-- For every real root $\alpha \in W(A) \cdot e_k$ and any $\beta \in \mathbb{Z}^I$, the weight
$d_k$ divides the Cartan pairing $(\alpha, \beta)$ in $\mathbb{Z}$. -/
theorem dvd_cartanBilinForm_of_isCartanRealRootOf (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    {d : I → ℤ} (hd : ∀ i j, d i * A i j = d j * A j i) {k : I} {α : I → ℤ}
    (hα : IsCartanRealRootOf A hdiag k α) (β : I → ℤ) :
    d k ∣ cartanBilinForm A d α β := by
  obtain ⟨w, hw, rfl⟩ := (isCartanRealRootOf_iff A hdiag k α).mp hα
  have hcancel : w (w⁻¹ β) = β := LinearEquiv.apply_symm_apply w β
  rw [← hcancel, cartanBilinForm_weylGroup A hdiag hd hw, cartanBilinForm_single_left]
  exact dvd_mul_right (d k) _

/-- Every real root is nonzero. -/
theorem ne_zero_of_isCartanRealRoot {A : Matrix I I ℤ} {hdiag : ∀ i, A i i = 2} {α : I → ℤ}
    (hα : IsCartanRealRoot A hdiag α) : α ≠ 0 := by
  obtain ⟨i, w, _, rfl⟩ := (isCartanRealRoot_iff A hdiag α).mp hα
  refine (map_ne_zero_iff w w.injective).mpr fun h ↦ ?_
  have h1 := congr_fun h i
  simp at h1

/-- Conjugating $s_k$ by $w \in W(A)$ yields the reflection in $\alpha = w(e_k)$ inside $W(A)$,
sending any $\beta$ with $(\alpha, \beta) = d_k m$ (where $d_k > 0$) to $\beta - m \alpha$. -/
theorem rootReflection_mem_cartanWeylGroup (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    {d : I → ℤ} (hd : ∀ i j, d i * A i j = d j * A j i) {k : I} (hdk : 0 < d k)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ cartanWeylGroup A hdiag) {α β : I → ℤ} {m : ℤ}
    (hα : α = w (Pi.single k 1)) (hβ : cartanBilinForm A d α β = d k * m) :
    w * simpleRootReflection A hdiag k * w⁻¹ ∈ cartanWeylGroup A hdiag ∧
      (w * simpleRootReflection A hdiag k * w⁻¹) β = β - m • α := by
  refine ⟨mul_mem (mul_mem hw (simpleRootReflection_mem_cartanWeylGroup A hdiag k)) (inv_mem hw),
    ?_⟩
  have hcancel : w (w⁻¹ β) = β := LinearEquiv.apply_symm_apply w β
  have hpair : cartanBilinForm A d (Pi.single k 1) (w⁻¹ β) = d k * m := by
    calc
      cartanBilinForm A d (Pi.single k 1) (w⁻¹ β) =
          cartanBilinForm A d (w (Pi.single k 1)) (w (w⁻¹ β)) :=
        (cartanBilinForm_weylGroup A hdiag hd hw _ _).symm
      _ = cartanBilinForm A d α β := by rw [← hα, hcancel]
      _ = d k * m := hβ
  rw [cartanBilinForm_single_left] at hpair
  have hsum : ∑ j : I, A k j * (w⁻¹ β) j = m := mul_left_cancel₀ hdk.ne' hpair
  change w (simpleRootReflection A hdiag k (w⁻¹ β)) = β - m • α
  rw [simpleRootReflection_apply, hsum, map_sub, map_smul, ← hα, hcancel]

end WeylReflectionsAndRealRoots

/-! ### 3. Kac's Sign-Coherence Theorem for Real Roots of Generalized Cartan Matrices -/

section KacSignCoherence

variable {I : Type*} [Fintype I] [DecidableEq I]

private def cartanCoxeterEntry (A : Matrix I I ℤ) (i j : I) : ℕ :=
  if i = j then 1
  else
    let c := A i j * A j i
    if c = 0 then 2 else if c = 1 then 3 else if c = 2 then 4 else if c = 3 then 6 else 0

private def cartanCoxeterMatrix (A : Matrix I I ℤ) : CoxeterMatrix I where
  M := Matrix.of (cartanCoxeterEntry A)
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply, cartanCoxeterEntry, eq_comm (a := j) (b := i),
      mul_comm (A j i) (A i j)]
  diagonal i := by simp [cartanCoxeterEntry]
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, cartanCoxeterEntry, hij, ite_false]
    split_ifs <;> omega

private theorem simpleRootReflection_apply_coord_of_off_eq (A : Matrix I I ℤ)
    (hdiag : ∀ i, A i i = 2) {i j : I} (hij : i ≠ j) {v v₀ : I → ℤ}
    (hv : ∀ m, m ≠ i → m ≠ j → v m = v₀ m) :
    simpleRootReflection A hdiag i v i =
      -v i - A i j * v j - ∑ m ∈ (Finset.univ.erase i).erase j, A i m * v₀ m := by
  rw [simpleRootReflection_apply_same, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), hdiag i]
  have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, A i m * v m =
      ∑ m ∈ (Finset.univ.erase i).erase j, A i m * v₀ m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_erase] at hm
    rw [hv m hm.2.1 hm.1]
  rw [hrest]; ring

private def dihedralAffineStep (aij aji ci cj : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  let y' := -p.2 - aji * p.1 - cj
  (-p.1 - aij * y' - ci, y')

private theorem pow_simpleRootReflection_mul_coords (A : Matrix I I ℤ)
    (hdiag : ∀ i, A i i = 2) {i j : I} (hij : i ≠ j) (v₀ : I → ℤ) :
    let ci := ∑ m ∈ (Finset.univ.erase i).erase j, A i m * v₀ m
    let cj := ∑ m ∈ (Finset.univ.erase j).erase i, A j m * v₀ m
    ∀ n : ℕ,
      let u := ((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ n) v₀
      let xy := (dihedralAffineStep (A i j) (A j i) ci cj)^[n] (v₀ i, v₀ j)
      (∀ m, m ≠ i → m ≠ j → u m = v₀ m) ∧ u i = xy.1 ∧ u j = xy.2 := by
  intro ci cj n
  induction n with
  | zero => exact ⟨fun _ _ _ ↦ rfl, rfl, rfl⟩
  | succ n ih =>
    set u := ((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ n) v₀
    obtain ⟨hm, hi, hj⟩ := ih
    let w := simpleRootReflection A hdiag j u
    have hwm : ∀ m, m ≠ i → m ≠ j → w m = v₀ m := fun m hmi hmj ↦
      (simpleRootReflection_apply_of_ne A hdiag hmj u).trans (hm m hmi hmj)
    have hwi : w i = u i := simpleRootReflection_apply_of_ne A hdiag hij u
    have hwj : w j = -u j - A j i * u i - cj :=
      simpleRootReflection_apply_coord_of_off_eq A hdiag hij.symm
        (fun m hmj hmi ↦ hm m hmi hmj)
    have hnext :
        ((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ (n + 1)) v₀ =
          simpleRootReflection A hdiag i w := by
      rw [pow_succ']; rfl
    rw [hnext, Function.iterate_succ_apply']
    refine ⟨fun m hmi hmj ↦ ?_, ?_, ?_⟩
    · rw [simpleRootReflection_apply_of_ne A hdiag hmi, hwm m hmi hmj]
    · rw [simpleRootReflection_apply_coord_of_off_eq A hdiag hij hwm, hwi, hwj, hi, hj]
      rfl
    · rw [simpleRootReflection_apply_of_ne A hdiag hij.symm, hwj, hi, hj]
      rfl

private theorem eq_self_of_dihedralAffineStep_eq (A : Matrix I I ℤ)
    (hdiag : ∀ i, A i i = 2) {i j : I} (hij : i ≠ j) {n : ℕ}
    (hxy : ∀ x y ci cj : ℤ,
      (dihedralAffineStep (A i j) (A j i) ci cj)^[n] (x, y) = (x, y)) :
    (simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ n = 1 := by
  ext v₀ m
  change ((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ n) v₀ m = v₀ m
  obtain ⟨hm, hi, hj⟩ := pow_simpleRootReflection_mul_coords A hdiag hij v₀ n
  let ci := ∑ r ∈ (Finset.univ.erase i).erase j, A i r * v₀ r
  let cj := ∑ r ∈ (Finset.univ.erase j).erase i, A j r * v₀ r
  have heq := hxy (v₀ i) (v₀ j) ci cj
  obtain rfl | hmi := eq_or_ne m i
  · exact hi.trans (congrArg Prod.fst heq)
  obtain rfl | hmj := eq_or_ne m j
  · exact hj.trans (congrArg Prod.snd heq)
  · exact hm m hmi hmj

private theorem isLiftable_simpleRootReflection (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    (cartanCoxeterMatrix A).IsLiftable (simpleRootReflection A hdiag) := by
  intro i j
  change (simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^
    cartanCoxeterEntry A i j = 1
  obtain rfl | hij := eq_or_ne i j
  · simp only [cartanCoxeterEntry, ite_true, pow_one]; ext v m; simp
  have hp : A i j ≤ 0 := hoff i j hij
  have hq : A j i ≤ 0 := hoff j i hij.symm
  simp only [cartanCoxeterEntry, hij, ite_false]
  by_cases hc0 : A i j * A j i = 0
  · simp only [hc0, ite_true]
    have haij : A i j = 0 := (mul_eq_zero.mp hc0).elim id fun h ↦ (hzero i j).mpr h
    have haji : A j i = 0 := (hzero i j).mp haij
    exact eq_self_of_dihedralAffineStep_eq A hdiag hij fun x y ci cj ↦ by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, haij, haji,
        dihedralAffineStep]; ext <;> ring
  have hp1 : A i j ≤ -1 := by have := (mul_ne_zero_iff.mp hc0).1; omega
  have hq1 : A j i ≤ -1 := by have := (mul_ne_zero_iff.mp hc0).2; omega
  rcases lt_or_ge (A i j * A j i) 4 with hlt4 | hge4
  · have hc_pos : 1 ≤ A i j * A j i := by nlinarith
    interval_cases hc : A i j * A j i <;> simp only [Int.reduceEq, ite_true, ite_false]
    · have haij : A i j = -1 := by nlinarith
      have haji : A j i = -1 := by nlinarith
      exact eq_self_of_dihedralAffineStep_eq A hdiag hij fun x y ci cj ↦ by
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, haij, haji,
          dihedralAffineStep]; ext <;> ring
    · have hbd : -2 ≤ A i j := by nlinarith
      have hcases : (A i j = -1 ∧ A j i = -2) ∨ (A i j = -2 ∧ A j i = -1) := by
        interval_cases h : A i j <;> omega
      rcases hcases with ⟨haij, haji⟩ | ⟨haij, haji⟩ <;>
        exact eq_self_of_dihedralAffineStep_eq A hdiag hij fun x y ci cj ↦ by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, haij, haji,
            dihedralAffineStep]; ext <;> ring
    · have hbd : -3 ≤ A i j := by nlinarith
      have hcases : (A i j = -1 ∧ A j i = -3) ∨ (A i j = -3 ∧ A j i = -1) := by
        interval_cases h : A i j <;> omega
      rcases hcases with ⟨haij, haji⟩ | ⟨haij, haji⟩ <;>
        exact eq_self_of_dihedralAffineStep_eq A hdiag hij fun x y ci cj ↦ by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, haij, haji,
            dihedralAffineStep]; ext <;> ring
  · have hne0 : A i j * A j i ≠ 0 := by omega
    have hne1 : A i j * A j i ≠ 1 := by omega
    have hne2 : A i j * A j i ≠ 2 := by omega
    have hne3 : A i j * A j i ≠ 3 := by omega
    simp only [hne0, hne1, hne2, hne3, ite_false, pow_zero]

private def rankTwoCoeff (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((p * q - 1) * (rankTwoCoeff p q k).1 - p * (rankTwoCoeff p q k).2,
      q * (rankTwoCoeff p q k).1 - (rankTwoCoeff p q k).2)

private theorem rankTwoCoeff_mono_nonneg {c : ℤ} (hc : 2 ≤ c) (x : ℕ → ℤ)
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 1) (hrec : ∀ k, x (k + 2) = c * x (k + 1) - x k) :
    ∀ k, 0 ≤ x k ∧ x k ≤ x (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    refine ⟨ih.2.trans' ih.1, ?_⟩
    rw [hrec k]
    have hxk1 : 0 ≤ x (k + 1) := ih.1.trans ih.2
    nlinarith

private theorem rankTwoCoeff_nonneg_of_four_le {p q : ℤ} (hq : 0 ≤ q) (hpq : 4 ≤ p * q)
    (k : ℕ) : 0 ≤ (rankTwoCoeff p q k).1 ∧ 0 ≤ (rankTwoCoeff p q k).2 := by
  have h1 := rankTwoCoeff_mono_nonneg (c := p * q - 2) (by omega)
    (fun n ↦ (rankTwoCoeff p q n).1) (by simp [rankTwoCoeff])
    (by simp [rankTwoCoeff]; omega) (fun n ↦ by simp [rankTwoCoeff]; ring) k
  have h2 := rankTwoCoeff_mono_nonneg (c := p * q - 2) (by omega)
    (fun n ↦ (rankTwoCoeff p q n).2) (by simp [rankTwoCoeff])
    (by simp [rankTwoCoeff, hq]) (fun n ↦ by simp [rankTwoCoeff]; ring) k
  exact ⟨h1.1, h2.1⟩

private theorem pow_simpleRootReflection_mul_single (A : Matrix I I ℤ)
    (hdiag : ∀ i, A i i = 2) (i j : I) (k : ℕ) :
    ((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ k) (Pi.single i 1) =
      (rankTwoCoeff (-A i j) (-A j i) k).1 • Pi.single i 1 +
        (rankTwoCoeff (-A i j) (-A j i) k).2 • Pi.single j 1 := by
  induction k with
  | zero => simp [rankTwoCoeff]
  | succ k ih =>
    rw [pow_succ']
    change simpleRootReflection A hdiag i (simpleRootReflection A hdiag j
      (((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ k) (Pi.single i 1))) = _
    rw [ih, map_add, map_smul, map_smul, simpleRootReflection_single A hdiag j i,
      simpleRootReflection_single_self A hdiag j, map_add, map_smul, map_smul, map_sub, map_smul,
      map_neg, simpleRootReflection_single_self A hdiag i,
      simpleRootReflection_single A hdiag i j]
    simp only [rankTwoCoeff]
    module

private theorem rankTwo_alternatingWord_nonneg (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (i j : I) {m : ℕ}
    (hm : m < cartanCoxeterMatrix A i j ∨ cartanCoxeterMatrix A i j = 0) :
    let cs := (cartanCoxeterMatrix A).toCoxeterSystem
    let φ := cs.lift ⟨simpleRootReflection A hdiag,
      isLiftable_simpleRootReflection A hdiag hoff hzero⟩
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      φ (cs.wordProd (CoxeterSystem.alternatingWord i j m)) (Pi.single i 1) =
        a • Pi.single i 1 + b • Pi.single j 1 := by
  intro cs φ
  obtain rfl | hij := eq_or_ne i j
  · have hm0 : m = 0 := by
      have hdiagM : cartanCoxeterMatrix A i i = 1 := (cartanCoxeterMatrix A).diagonal i
      omega
    subst hm0
    exact ⟨1, 0, zero_le_one, le_rfl, by simp [CoxeterSystem.alternatingWord]⟩
  set p := -A i j
  set q := -A j i
  have hp : 0 ≤ p := neg_nonneg.mpr (hoff i j hij)
  have hq : 0 ≤ q := neg_nonneg.mpr (hoff j i hij.symm)
  have hpq_eq : A i j * A j i = p * q := by ring
  let a : ℤ := (rankTwoCoeff p q (m / 2)).1
  let b : ℤ := if Even m then (rankTwoCoeff p q (m / 2)).2 else (rankTwoCoeff p q (m / 2 + 1)).2
  have hprod : φ (cs.wordProd (CoxeterSystem.alternatingWord i j m)) (Pi.single i 1) =
      a • Pi.single i 1 + b • Pi.single j 1 := by
    rw [cs.prod_alternatingWord_eq_mul_pow, map_mul, map_pow, map_mul,
      cs.lift_apply_simple, cs.lift_apply_simple]
    by_cases hev : Even m
    · simp only [hev, ite_true, map_one, one_mul, a, b]
      exact pow_simpleRootReflection_mul_single A hdiag i j (m / 2)
    · simp only [hev, ite_false, a, b]
      rw [cs.lift_apply_simple]
      change simpleRootReflection A hdiag j
        (((simpleRootReflection A hdiag i * simpleRootReflection A hdiag j) ^ (m / 2))
          (Pi.single i 1)) = _
      rw [pow_simpleRootReflection_mul_single A hdiag i j (m / 2), map_add, map_smul, map_smul,
        simpleRootReflection_single A hdiag j i, simpleRootReflection_single_self A hdiag j]
      simp only [rankTwoCoeff, p, q]
      module
  suffices hnonneg : 0 ≤ a ∧ 0 ≤ b from ⟨a, b, hnonneg.1, hnonneg.2, hprod⟩
  rcases lt_or_ge (p * q) 4 with hlt4 | hge4
  · have hM : cartanCoxeterMatrix A i j = cartanCoxeterEntry A i j := rfl
    simp only [cartanCoxeterEntry, hij, ite_false, hpq_eq] at hM
    rcases eq_or_ne (p * q) 0 with hpq0 | hpq_ne
    · have hp0 : p = 0 := (mul_eq_zero.mp hpq0).elim id fun h ↦
        neg_eq_zero.mpr ((hzero i j).mpr (neg_eq_zero.mp h))
      have hq0 : q = 0 := neg_eq_zero.mpr ((hzero i j).mp (neg_eq_zero.mp hp0))
      have hmlt : m < 2 := by rw [hM] at hm; simp [hpq0] at hm; omega
      dsimp only [a, b]; rw [hp0, hq0]; interval_cases m <;> decide
    have hp1 : 1 ≤ p := by have := (mul_ne_zero_iff.mp hpq_ne).1; omega
    have hq1 : 1 ≤ q := by have := (mul_ne_zero_iff.mp hpq_ne).2; omega
    have hpq_pos : 1 ≤ p * q := by nlinarith
    interval_cases hpq_val : p * q
    · have hp_eq : p = 1 := by nlinarith
      have hq_eq : q = 1 := by nlinarith
      have hmlt : m < 3 := by rw [hM] at hm; simp at hm; omega
      dsimp only [a, b]; rw [hp_eq, hq_eq]; interval_cases m <;> decide
    · have hcases : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by
        have hbd : p ≤ 2 := by nlinarith
        interval_cases p <;> omega
      have hmlt : m < 4 := by rw [hM] at hm; simp at hm; omega
      dsimp only [a, b]
      rcases hcases with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ <;>
        (rw [hp_eq, hq_eq]; interval_cases m <;> decide)
    · have hcases : (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by
        have hbd : p ≤ 3 := by nlinarith
        interval_cases p <;> omega
      have hmlt : m < 6 := by rw [hM] at hm; simp at hm; omega
      dsimp only [a, b]
      rcases hcases with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ <;>
        (rw [hp_eq, hq_eq]; interval_cases m <;> decide)
  · dsimp only [a, b]
    split_ifs
    · exact rankTwoCoeff_nonneg_of_four_le hq hge4 (m / 2)
    · exact ⟨(rankTwoCoeff_nonneg_of_four_le hq hge4 (m / 2)).1,
        (rankTwoCoeff_nonneg_of_four_le hq hge4 (m / 2 + 1)).2⟩

private theorem coxeterLift_single_nonneg (A : Matrix I I ℤ) (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    let cs := (cartanCoxeterMatrix A).toCoxeterSystem
    let φ := cs.lift ⟨simpleRootReflection A hdiag,
      isLiftable_simpleRootReflection A hdiag hoff hzero⟩
    ∀ (w : (cartanCoxeterMatrix A).Group) (i : I),
      ¬ cs.IsRightDescent w i → 0 ≤ φ w (Pi.single i 1) := by
  intro cs φ w i h
  induction hn : cs.length w using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    rcases eq_or_ne w 1 with rfl | hw
    · intro k
      by_cases hki : k = i <;> simp [hki]
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul {i, j} w
    dsimp only at hu hv huv
    subst huv
    have hu' := cs.isMinimalCosetRep_iff.mp hu
    have hlen := cs.length_mul_of_isMinimalCosetRep hu hv
    have hv₁ : v ≠ 1 := by
      rintro rfl
      exact hu' j (by simp) (by simpa using hj)
    have hvpos : 0 < cs.length v := Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp hv₁)
    have hvi : ¬ cs.IsRightDescent v i := fun hd ↦ h <| by
      rw [CoxeterSystem.IsRightDescent] at hd ⊢
      rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu
        (mul_mem hv (cs.simple_mem_parabolic (by simp))), hlen]
      omega
    have hlen_v := cs.not_isRightDescent_iff.mp hvi
    have hword : cs.wordProd (CoxeterSystem.alternatingWord i j (cs.length v)) = v := by
      refine (cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair hv).elim id fun halt ↦ ?_
      rcases hk : cs.length v with - | k
      · simp [cs.length_eq_zero_iff.mp hk, CoxeterSystem.alternatingWord]
      · rw [hk, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat] at halt
        have hle := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k)
        rw [CoxeterSystem.length_alternatingWord] at hle
        rw [← halt, cs.simple_mul_simple_cancel_right, halt] at hlen_v
        omega
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (cs.length v + 1)) := by
      rw [CoxeterSystem.IsReduced, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, hword,
        hlen_v, List.concat_eq_append, List.length_append, CoxeterSystem.length_alternatingWord,
        List.length_singleton]
    have hk : cs.length v < cartanCoxeterMatrix A i j ∨ cartanCoxeterMatrix A i j = 0 := by
      by_contra hcon
      rw [not_or, not_lt] at hcon
      rw [← (cartanCoxeterMatrix A).symmetric j i] at hcon
      exact cs.not_isReduced_alternatingWord j i hcon.2 (by omega) hred
    obtain ⟨a, b, ha, hb, hab⟩ := rankTwo_alternatingWord_nonneg A hdiag hoff hzero i j hk
    rw [hword] at hab
    rw [map_mul]
    change 0 ≤ φ u (φ v (Pi.single i 1))
    rw [hab, map_add, map_smul, map_smul]
    exact add_nonneg (smul_nonneg ha (ih (cs.length u) (by omega) u i (hu' i (by simp)) rfl))
      (smul_nonneg hb (ih (cs.length u) (by omega) u j (hu' j (by simp)) rfl))

/-- **Kac's real-root sign-coherence theorem**: for every generalized Cartan matrix $A$ (diagonal
entries $2$, nonpositive off-diagonal entries, and symmetric zero pattern), every real root
$\alpha \in W(A) \cdot \{e_i\}_{i \in I}$ has either all nonnegative coordinates or all nonpositive
coordinates. -/
theorem nonneg_or_nonpos_of_isCartanRealRoot {A : Matrix I I ℤ} (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    {α : I → ℤ} (hα : IsCartanRealRoot A hdiag α) :
    (∀ j : I, 0 ≤ α j) ∨ (∀ j : I, α j ≤ 0) := by
  obtain ⟨i, hi⟩ := hα
  let cs := (cartanCoxeterMatrix A).toCoxeterSystem
  let φ := cs.lift ⟨simpleRootReflection A hdiag,
    isLiftable_simpleRootReflection A hdiag hoff hzero⟩
  have hi' : α ∈ MulAction.orbit (Aᵀ.columnReflectionGroup (fun i ↦ hdiag i))
      (Pi.single i 1 : I → ℤ) := hi
  have horb :
      α ∈ {v : I → ℤ | ∃ w₀ : (cartanCoxeterMatrix A).Group, φ w₀ (Pi.single i 1) = v} := by
    refine Matrix.orbit_columnReflectionGroup_subset
      (S := {v : I → ℤ | ∃ w₀ : (cartanCoxeterMatrix A).Group, φ w₀ (Pi.single i 1) = v})
      (fun k v ⟨w₀, hw₀⟩ ↦ ⟨cs.simple k * w₀, ?_⟩)
      ⟨(1 : (cartanCoxeterMatrix A).Group), by simp⟩ hi'
    rw [map_mul]
    change (φ (cs.simple k)) ((φ w₀) (Pi.single i 1)) = _
    rw [cs.lift_apply_simple, hw₀]
    rfl
  obtain ⟨w₀, rfl⟩ := horb
  by_cases hd : cs.IsRightDescent w₀ i
  · right
    have hnd := cs.isRightDescent_iff_not_isRightDescent_mul.mp hd
    have hpos := coxeterLift_single_nonneg A hdiag hoff hzero (w₀ * cs.simple i) i hnd
    have hneg : φ (w₀ * cs.simple i) (Pi.single i 1) = -φ w₀ (Pi.single i 1) := by
      rw [map_mul]
      change (φ w₀) ((φ (cs.simple i)) (Pi.single i 1)) = _
      rw [cs.lift_apply_simple, simpleRootReflection_single_self, map_neg]
    intro j
    have hj : 0 ≤ φ (w₀ * cs.simple i) (Pi.single i 1) j := hpos j
    rw [hneg, Pi.neg_apply] at hj
    omega
  · exact Or.inl (coxeterLift_single_nonneg A hdiag hoff hzero w₀ i hd)

/-- Every real root of a generalized Cartan matrix is strictly positive (`0 < α`) or strictly
negative (`α < 0`) in the pointwise order on $\mathbb{Z}^I$. -/
theorem pos_or_neg_of_isCartanRealRoot {A : Matrix I I ℤ} (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    {α : I → ℤ} (hα : IsCartanRealRoot A hdiag α) :
    0 < α ∨ α < 0 := by
  have hne := ne_zero_of_isCartanRealRoot hα
  rcases nonneg_or_nonpos_of_isCartanRealRoot hdiag hoff hzero hα with hpos | hneg
  · exact Or.inl (lt_of_le_of_ne hpos hne.symm)
  · exact Or.inr (lt_of_le_of_ne hneg hne)

/-- If $\alpha \in \Phi^{\mathrm{re}}_+(A)$ is a positive real root of a generalized Cartan matrix
$A$ and $\alpha \ne e_k$, then $s_k(\alpha)$ remains a positive real root (`0 ≤ s_k(α) j` for all
$j \in I$). -/
theorem simpleRootReflection_nonneg_of_isCartanRealRoot_of_ne_single
    {A : Matrix I I ℤ} (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    {k : I} {α : I → ℤ} (hα : IsCartanRealRoot A hdiag α)
    (hpos : ∀ j : I, 0 ≤ α j) (hne : α ≠ Pi.single k 1) :
    ∀ j : I, 0 ≤ simpleRootReflection A hdiag k α j := by
  have hα' : IsCartanRealRoot A hdiag (simpleRootReflection A hdiag k α) :=
    (isCartanRealRoot_simpleRootReflection_iff A hdiag k).mpr hα
  rcases nonneg_or_nonpos_of_isCartanRealRoot hdiag hoff hzero hα' with hpos' | hneg'
  · exact hpos'
  exfalso
  have hoff_zero : ∀ j : I, j ≠ k → α j = 0 := fun j hjk ↦ by
    have hle : α j ≤ 0 := by
      have := hneg' j
      rwa [simpleRootReflection_apply_of_ne A hdiag hjk] at this
    exact le_antisymm hle (hpos j)
  have hα_eq : α = α k • Pi.single k 1 := by
    ext j
    obtain rfl | hjk := eq_or_ne j k
    · simp
    · simp [hoff_zero j hjk, hjk]
  obtain ⟨i, w, _, hwα⟩ := (isCartanRealRoot_iff A hdiag α).mp hα
  have hinv : Pi.single i 1 = α k • w.symm (Pi.single k 1) := by
    calc
      (Pi.single i 1 : I → ℤ) = w.symm (w (Pi.single i 1)) := (w.symm_apply_apply _).symm
      _ = w.symm (α k • Pi.single k 1) := by rw [hwα, ← hα_eq]
      _ = α k • w.symm (Pi.single k 1) := map_smul w.symm _ _
  have hi_eq : (1 : ℤ) = α k * w.symm (Pi.single k 1) i := by
    simpa using congr_fun hinv i
  have hαk_ge : 1 ≤ α k := by
    have : α k ≠ 0 := fun h0 ↦ by simp [h0] at hi_eq
    have := hpos k; omega
  have hw_ge : 1 ≤ w.symm (Pi.single k 1) i := by nlinarith
  have hαk_one : α k = 1 := by nlinarith
  exact hne (by rwa [hαk_one, one_smul] at hα_eq)

end KacSignCoherence

/-! ### 4. Non-Vacuity and Separation Witnesses for Real Roots -/

section RealRootWitnesses

private def b2CartanWitnessMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0

/-- Nontrivial positive witness on `Fin 2` (type $B_2$): a skew-symmetrizable matrix whose Cartan
counterpart admits the nonsimple strictly positive real root $(1, 2) = s_1(e_0)$. -/
theorem exists_nontrivial_pos_isCartanRealRoot :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ) (α : Fin 2 → ℤ),
      B.IsSkewSymmetrizer d ∧
        IsCartanRealRootOf (cartanCounterpart B) (cartanCounterpart_apply_self B) 0 α ∧
        IsCartanRealRoot (cartanCounterpart B) (cartanCounterpart_apply_self B) α ∧
        α 0 = 1 ∧ α 1 = 2 ∧ ∀ j, 0 < α j := by
  have hB : b2CartanWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  let A := cartanCounterpart b2CartanWitnessMatrix
  let hdiag := cartanCounterpart_apply_self b2CartanWitnessMatrix
  have horb : IsCartanRealRootOf A hdiag 0 (simpleRootReflection A hdiag 1 (Pi.single 0 1)) :=
    (isCartanRealRootOf_simpleRootReflection_iff A hdiag 1 0).mpr
      (isCartanRealRootOf_single_self A hdiag 0)
  have h0 : simpleRootReflection A hdiag 1 (Pi.single 0 1) 0 = 1 := by
    simp [A, b2CartanWitnessMatrix]
  have h1 : simpleRootReflection A hdiag 1 (Pi.single 0 1) 1 = 2 := by
    simp [A, b2CartanWitnessMatrix]
  refine ⟨b2CartanWitnessMatrix, ![2, 1], simpleRootReflection A hdiag 1 (Pi.single 0 1),
    hB, horb, ⟨0, horb⟩, h0, h1, fun j ↦ ?_⟩
  fin_cases j <;> simp [h0, h1]

/-- Nontrivial separation witness on `Fin 2`: the mixed-sign nonzero vector $(1, -1)$ is not a real
root of a generalized Cartan matrix on `Fin 2`. -/
theorem exists_nontrivial_not_isCartanRealRoot :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (hdiag : ∀ i, A i i = 2) (α : Fin 2 → ℤ),
      α ≠ 0 ∧ ¬ IsCartanRealRoot A hdiag α := by
  let A := cartanCounterpart b2CartanWitnessMatrix
  let hdiag := cartanCounterpart_apply_self b2CartanWitnessMatrix
  have hB : b2CartanWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  refine ⟨A, hdiag, ![1, -1], by decide, fun hroot ↦ ?_⟩
  rcases nonneg_or_nonpos_of_isCartanRealRoot hdiag
    (fun _ _ hij ↦ cartanCounterpart_nonpos_of_ne b2CartanWitnessMatrix hij)
    (fun _ _ ↦ hB.cartanCounterpart_eq_zero_iff) hroot with hpos | hneg
  · have := hpos 1; simp at this
  · have := hneg 0; simp at this

end RealRootWitnesses

end TauCeti
