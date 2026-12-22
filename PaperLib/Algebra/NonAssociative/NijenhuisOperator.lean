module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basis

/-!
# Associative Nijenhuis Operators and Polynomial Operator Pencils

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops the
theory of associative Nijenhuis operators, compatible Nijenhuis pencils, deformed associative
multiplications, and characteristic-free polynomial operator hierarchies:

- Associative Nijenhuis operators (`PaperLib.LinearMap.IsNijenhuisOp`) and compatible pairs of
  linear endomorphisms (`PaperLib.LinearMap.IsCompatibleNijenhuis`), together with elementary
  closure properties, left/right multiplication operators
  (`PaperLib.LinearMap.isNijenhuisOp_mulLeft`, `PaperLib.LinearMap.isNijenhuisOp_mulRight`),
  scalar shifts (`PaperLib.LinearMap.isNijenhuisOp_add_smul_id_iff`,
  `PaperLib.LinearMap.isNijenhuisOp_id_sub_iff`), linear-equivalence inversion
  (`PaperLib.LinearEquiv.isNijenhuisOp_symm_iff`), and algebra-equivalence conjugation
  (`PaperLib.AlgEquiv.isNijenhuisOp_conj_iff`).
- Subalgebra structure of the image (`PaperLib.LinearMap.IsNijenhuisOp.rangeNonUnitalSubalgebra`),
  Nijenhuis property of idempotent non-unital algebra endomorphisms
  (`PaperLib.NonUnitalAlgHom.isNijenhuisOp_of_idempotent`), and the full range/kernel
  characterization of idempotent linear operators
  (`PaperLib.LinearMap.isNijenhuisOp_iff_of_idempotent`).
- The deformed bilinear product $x \cdot_N y = N(x) y + x N(y) - N(x y)$
  (`PaperLib.LinearMap.nijenhuisMul`), its homomorphism property
  (`PaperLib.LinearMap.IsNijenhuisOp.map_nijenhuisMul`), associativity
  (`PaperLib.LinearMap.IsNijenhuisOp.nijenhuisMul_assoc`), and self-Nijenhuis compatibility
  (`PaperLib.LinearMap.IsNijenhuisOp.nijenhuisMul_self`).
- The characteristic-free polynomial operator hierarchy: pairwise compatibility of powers
  (`PaperLib.LinearMap.IsNijenhuisOp.isCompatibleNijenhuis_pow`), Nijenhuis property of powers
  (`PaperLib.LinearMap.IsNijenhuisOp.pow`), finite scalar-power combinations
  (`PaperLib.LinearMap.IsNijenhuisOp.isCompatibleNijenhuis_sum_smul_pow`,
  `PaperLib.LinearMap.IsNijenhuisOp.sum_smul_pow`), and polynomial evaluations via
  `Polynomial.aeval` (`PaperLib.LinearMap.IsNijenhuisOp.isCompatibleNijenhuis_aeval`,
  `PaperLib.LinearMap.IsNijenhuisOp.aeval`).
- Domain-authentic nontrivial separation witnesses on $\mathbb{Z} \times \mathbb{Z}$ and
  $M_2(\mathbb{Z})$ (`PaperLib.LinearMap.nijenhuisProdFst`,
  `PaperLib.LinearMap.not_isNijenhuisOp_prodComm`,
  `PaperLib.LinearMap.not_isCompatibleNijenhuis_mulLeft_mulRight_single`).

## Main definitions

- `PaperLib.LinearMap.IsNijenhuisOp`, `PaperLib.LinearMap.IsCompatibleNijenhuis`: associative
  Nijenhuis operators and compatible operator pairs.
- `PaperLib.LinearMap.IsNijenhuisOp.rangeNonUnitalSubalgebra`: non-unital subalgebra structure on
  the image of an associative Nijenhuis operator.
- `PaperLib.LinearMap.nijenhuisMul`: the deformed bilinear multiplication induced by a linear
  endomorphism.
- `PaperLib.LinearMap.nijenhuisProdFst`, `PaperLib.LinearMap.nijenhuisProdSwapAlgEquiv`:
  projection and swap endomorphisms on product algebras used for separation witnesses.

## Main results

- `PaperLib.LinearMap.isNijenhuisOp_add_iff_compatible`,
  `PaperLib.LinearMap.isNijenhuisOp_add_smul_id_iff`,
  `PaperLib.LinearMap.isNijenhuisOp_id_sub_iff`,
  `PaperLib.LinearEquiv.isNijenhuisOp_symm_iff`,
  `PaperLib.AlgEquiv.isNijenhuisOp_conj_iff`: pencil characterization, affine scalar shifts,
  inversion, and conjugation invariance.
- `PaperLib.NonUnitalAlgHom.isNijenhuisOp_of_idempotent`,
  `PaperLib.LinearMap.isNijenhuisOp_iff_of_idempotent`: idempotent Nijenhuis operators and
  range/kernel closure characterization.
- `PaperLib.LinearMap.IsNijenhuisOp.map_nijenhuisMul`,
  `PaperLib.LinearMap.IsNijenhuisOp.nijenhuisMul_assoc`,
  `PaperLib.LinearMap.IsNijenhuisOp.nijenhuisMul_self`: deformed associative multiplication and
  self-compatibility.
- `PaperLib.LinearMap.IsNijenhuisOp.isCompatibleNijenhuis_pow`,
  `PaperLib.LinearMap.IsNijenhuisOp.pow`,
  `PaperLib.LinearMap.IsNijenhuisOp.isCompatibleNijenhuis_sum_smul_pow`,
  `PaperLib.LinearMap.IsNijenhuisOp.sum_smul_pow`,
  `PaperLib.LinearMap.IsNijenhuisOp.isCompatibleNijenhuis_aeval`,
  `PaperLib.LinearMap.IsNijenhuisOp.aeval`: characteristic-free polynomial hierarchy.
- `PaperLib.LinearMap.not_isNijenhuisOp_prodComm`,
  `PaperLib.LinearMap.not_isCompatibleNijenhuis_mulLeft_mulRight_single`,
  `PaperLib.LinearMap.exists_nontrivial_isNijenhuisOp`,
  `PaperLib.LinearMap.exists_nontrivial_not_isNijenhuisOp`,
  `PaperLib.LinearMap.exists_nontrivial_isNijenhuisOp_not_compatible`,
  `PaperLib.LinearMap.exists_nontrivial_isCompatibleNijenhuis`: nontrivial positive and negative
  separation witnesses.

## References

- J. F. Cariñena, J. Grabowski, and G. Marmo, *Quantum bi-Hamiltonian systems*,
  Internat. J. Modern Phys. A **15** (2000), doi:10.1142/s0217751x00001956.
- K. Ebrahimi-Fard, *Loday-type algebras and the Rota–Baxter relation*,
  Lett. Math. Phys. **61** (2002), doi:10.1023/a:1020712215075.
- P. Leroux, *Construction of Nijenhuis operators and dendriform trialgebras*,
  Int. J. Math. Math. Sci. (2004), doi:10.1155/s0161171204402117.
- J.-L. Loday and B. Vallette, *Algebraic Operads* (2012), Springer,
  ISBN 978-3-642-30361-6, doi:10.1007/978-3-642-30362-3.
- T. Y. Lam, *Lectures on Modules and Rings* (1999), Springer,
  ISBN 0-387-98428-3, doi:10.1007/978-1-4612-0525-8.
* Sylvain Attan, *Representations and O-operators of Hom-(pre)-Jacobi-Jordan algebras*,
  arXiv:2105.14650 (2021) (source licensed under CC BY 4.0).

## Tags

Nijenhuis operator, compatible Nijenhuis pair, deformed multiplication, polynomial hierarchy
-/

public section

namespace PaperLib.LinearMap

section Base

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- An $R$-linear endomorphism $N : A \to A$ of a non-unital, non-associative ring $A$ is an
associative Nijenhuis operator if $N(x) N(y) = N(N(x) y + x N(y) - N(x y))$ for all $x, y \in A$. -/
def IsNijenhuisOp (N : A →ₗ[R] A) : Prop :=
  ∀ x y : A, N x * N y = N (N x * y + x * N y - N (x * y))

/-- Definitional equality for `PaperLib.LinearMap.IsNijenhuisOp`. -/
lemma isNijenhuisOp_def (N : A →ₗ[R] A) :
    IsNijenhuisOp N = ∀ x y : A, N x * N y = N (N x * y + x * N y - N (x * y)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.LinearMap.IsNijenhuisOp`. -/
@[grind =]
lemma isNijenhuisOp_iff {N : A →ₗ[R] A} :
    IsNijenhuisOp N ↔ ∀ x y : A, N x * N y = N (N x * y + x * N y - N (x * y)) :=
  Iff.rfl

/-- Pointwise Nijenhuis identity $N(N(x) y + x N(y) - N(x y)) = N(x) N(y)$. -/
lemma IsNijenhuisOp.map_mul_eq {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) (x y : A) :
    N (N x * y + x * N y - N (x * y)) = N x * N y :=
  (hN x y).symm

/-- Two $R$-linear endomorphisms $P, Q : A \to A$ form a compatible Nijenhuis pair if their
linearized Nijenhuis cross-term vanishes identically:
$P(x) Q(y) + Q(x) P(y) = P(Q(x) y + x Q(y) - Q(x y)) + Q(P(x) y + x P(y) - P(x y))$. -/
def IsCompatibleNijenhuis (P Q : A →ₗ[R] A) : Prop :=
  ∀ x y : A, P x * Q y + Q x * P y =
    P (Q x * y + x * Q y - Q (x * y)) + Q (P x * y + x * P y - P (x * y))

/-- Definitional equality for `PaperLib.LinearMap.IsCompatibleNijenhuis`. -/
lemma isCompatibleNijenhuis_def (P Q : A →ₗ[R] A) :
    IsCompatibleNijenhuis P Q =
      ∀ x y : A, P x * Q y + Q x * P y =
        P (Q x * y + x * Q y - Q (x * y)) + Q (P x * y + x * P y - P (x * y)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.LinearMap.IsCompatibleNijenhuis`. -/
@[grind =]
lemma isCompatibleNijenhuis_iff {P Q : A →ₗ[R] A} :
    IsCompatibleNijenhuis P Q ↔
      ∀ x y : A, P x * Q y + Q x * P y =
        P (Q x * y + x * Q y - Q (x * y)) + Q (P x * y + x * P y - P (x * y)) :=
  Iff.rfl

/-- Symmetry of Nijenhuis compatibility `PaperLib.LinearMap.IsCompatibleNijenhuis`. -/
lemma IsCompatibleNijenhuis.symm {P Q : A →ₗ[R] A} (h : IsCompatibleNijenhuis P Q) :
    IsCompatibleNijenhuis Q P :=
  fun x y ↦ by rw [add_comm (Q x * P y), h x y, add_comm]

/-- Nijenhuis compatibility is symmetric in its two operator arguments. -/
lemma isCompatibleNijenhuis_comm {P Q : A →ₗ[R] A} :
    IsCompatibleNijenhuis P Q ↔ IsCompatibleNijenhuis Q P :=
  ⟨IsCompatibleNijenhuis.symm, IsCompatibleNijenhuis.symm⟩

/-- The zero endomorphism is a Nijenhuis operator. -/
theorem IsNijenhuisOp.zero : IsNijenhuisOp (0 : A →ₗ[R] A) :=
  fun _ _ ↦ by simp

/-- The identity endomorphism is a Nijenhuis operator. -/
theorem IsNijenhuisOp.id : IsNijenhuisOp (_root_.LinearMap.id : A →ₗ[R] A) :=
  fun _ _ ↦ by simp

/-- The zero endomorphism is Nijenhuis-compatible on the left with every linear endomorphism. -/
theorem isCompatibleNijenhuis_zero_left (Q : A →ₗ[R] A) :
    IsCompatibleNijenhuis (0 : A →ₗ[R] A) Q :=
  fun _ _ ↦ by simp

/-- The zero endomorphism is Nijenhuis-compatible on the right with every linear endomorphism. -/
theorem isCompatibleNijenhuis_zero_right (P : A →ₗ[R] A) :
    IsCompatibleNijenhuis P 0 :=
  fun _ _ ↦ by simp

/-- The identity endomorphism is Nijenhuis-compatible on the left with every linear endomorphism. -/
theorem isCompatibleNijenhuis_id_left (Q : A →ₗ[R] A) :
    IsCompatibleNijenhuis (_root_.LinearMap.id : A →ₗ[R] A) Q := by
  intro x y; simp only [_root_.LinearMap.id_apply, map_add, map_sub]; abel

/-- The identity endomorphism is Nijenhuis-compatible on the right with every linear
endomorphism. -/
theorem isCompatibleNijenhuis_id_right (P : A →ₗ[R] A) :
    IsCompatibleNijenhuis P _root_.LinearMap.id :=
  (isCompatibleNijenhuis_id_left P).symm

/-- Nijenhuis compatibility is closed under addition in the left argument. -/
theorem IsCompatibleNijenhuis.add_left {P₁ P₂ Q : A →ₗ[R] A}
    (h₁ : IsCompatibleNijenhuis P₁ Q) (h₂ : IsCompatibleNijenhuis P₂ Q) :
    IsCompatibleNijenhuis (P₁ + P₂) Q := by
  intro x y
  have e₁ := h₁ x y; have e₂ := h₂ x y
  simp only [_root_.LinearMap.add_apply, add_mul, mul_add, map_add, map_sub] at e₁ e₂ ⊢
  calc
    (P₁ x * Q y + P₂ x * Q y) + (Q x * P₁ y + Q x * P₂ y)
      = (P₁ x * Q y + Q x * P₁ y) + (P₂ x * Q y + Q x * P₂ y) := by abel
    _ = _ := by rw [e₁, e₂]; abel

/-- Nijenhuis compatibility is closed under addition in the right argument. -/
theorem IsCompatibleNijenhuis.add_right {P Q₁ Q₂ : A →ₗ[R] A}
    (h₁ : IsCompatibleNijenhuis P Q₁) (h₂ : IsCompatibleNijenhuis P Q₂) :
    IsCompatibleNijenhuis P (Q₁ + Q₂) :=
  (h₁.symm.add_left h₂.symm).symm

/-- For two Nijenhuis operators $P$ and $Q$, their sum $P + Q$ is a Nijenhuis operator if and only
if $P$ and $Q$ are Nijenhuis-compatible. -/
theorem isNijenhuisOp_add_iff_compatible {P Q : A →ₗ[R] A}
    (hP : IsNijenhuisOp P) (hQ : IsNijenhuisOp Q) :
    IsNijenhuisOp (P + Q) ↔ IsCompatibleNijenhuis P Q := by
  refine ⟨fun hPQ x y ↦ ?_, fun hcomp x y ↦ ?_⟩
  · have h := hPQ x y; have eP := hP x y; have eQ := hQ x y
    simp only [_root_.LinearMap.add_apply, add_mul, mul_add, map_add, map_sub] at h eP eQ ⊢
    have h' : P x * P y + (P x * Q y + Q x * P y) + Q x * Q y =
        (P (P x * y) + P (x * P y) - P (P (x * y))) +
        ((P (Q x * y) + P (x * Q y) - P (Q (x * y))) +
          (Q (P x * y) + Q (x * P y) - Q (P (x * y)))) +
        (Q (Q x * y) + Q (x * Q y) - Q (Q (x * y))) := by
      calc P x * P y + (P x * Q y + Q x * P y) + Q x * Q y
          = P x * P y + Q x * P y + (P x * Q y + Q x * Q y) := by abel
        _ = _ := by rw [h]; abel
    rw [eP, eQ] at h'
    exact add_left_cancel (add_right_cancel h')
  · have eP := hP x y; have eQ := hQ x y; have ec := hcomp x y
    simp only [_root_.LinearMap.add_apply, add_mul, mul_add, map_add, map_sub] at eP eQ ec ⊢
    calc P x * P y + Q x * P y + (P x * Q y + Q x * Q y)
        = (P x * P y) + (P x * Q y + Q x * P y) + (Q x * Q y) := by abel
      _ = _ := by rw [eP, ec, eQ]; abel

/-- An idempotent $R$-linear operator $P : A \to A$ ($P \circ P = P$) is a Nijenhuis operator if
and only if both its range and its kernel are closed under multiplication. -/
theorem isNijenhuisOp_iff_of_idempotent {P : A →ₗ[R] A} (hP : P ∘ₗ P = P) :
    IsNijenhuisOp P ↔
      (∀ x ∈ _root_.LinearMap.range P, ∀ y ∈ _root_.LinearMap.range P,
          x * y ∈ _root_.LinearMap.range P) ∧
        (∀ x ∈ _root_.LinearMap.ker P, ∀ y ∈ _root_.LinearMap.ker P,
          x * y ∈ _root_.LinearMap.ker P) := by
  have hP_app : ∀ z, P (P z) = P z := fun z ↦ DFunLike.congr_fun hP z
  refine ⟨fun hN ↦ ⟨?_, ?_⟩, fun ⟨hrange, hker⟩ x y ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨P x * y + x * P y - P (x * y), (hN x y).symm⟩
  · intro x hx y hy
    rw [_root_.LinearMap.mem_ker] at hx hy ⊢
    have hxy := hN x y
    rw [hx, hy, zero_mul, zero_mul, mul_zero, add_zero, zero_sub, map_neg, hP_app] at hxy
    exact neg_eq_zero.mp hxy.symm
  · obtain ⟨w, hw⟩ := hrange (P x) ⟨x, rfl⟩ (P y) ⟨y, rfl⟩
    have hPxPy : P (P x * P y) = P x * P y := by rw [← hw, hP_app]
    have hmem_ker : (x - P x) * (y - P y) ∈ _root_.LinearMap.ker P :=
      hker _ (by rw [_root_.LinearMap.mem_ker, map_sub, hP_app, sub_self])
        _ (by rw [_root_.LinearMap.mem_ker, map_sub, hP_app, sub_self])
    rw [_root_.LinearMap.mem_ker] at hmem_ker
    have hexpand : (x - P x) * (y - P y) = x * y - (P x * y + x * P y) + P x * P y := by
      simp only [sub_mul, mul_sub]; abel
    rw [hexpand, map_add, map_sub, hPxPy] at hmem_ker
    rw [map_sub, hP_app]
    calc P x * P y = P x * P y - (P (x * y) - P (P x * y + x * P y) + P x * P y) := by
          rw [hmem_ker, sub_zero]
      _ = P (P x * y + x * P y) - P (x * y) := by abel

private lemma pow_succ_apply_left (N : A →ₗ[R] A) (k : ℕ) (x : A) :
    (N ^ (k + 1)) x = N ((N ^ k) x) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma pow_succ_apply_right (N : A →ₗ[R] A) (k : ℕ) (x : A) :
    (N ^ (k + 1)) x = (N ^ k) (N x) := by
  rw [pow_succ, mul_apply_eq_comp]

private lemma isCompatibleNijenhuis_one_pow {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) :
    ∀ k : ℕ, IsCompatibleNijenhuis N (N ^ k)
  | 0 => by simpa only [pow_zero, Module.End.one_eq_id] using isCompatibleNijenhuis_id_right N
  | k + 1 => by
    have ih := isCompatibleNijenhuis_one_pow hN k
    intro x y
    rw [pow_succ_apply_left N k y, pow_succ_apply_left N k x, hN x ((N ^ k) y), hN ((N ^ k) x) y]
    simp_rw [pow_succ_apply_left N k]
    rw [← map_add, ← map_add]
    exact congrArg N (calc
      (N x * (N ^ k) y + x * N ((N ^ k) y) - N (x * (N ^ k) y)) +
          (N ((N ^ k) x) * y + (N ^ k) x * N y - N ((N ^ k) x * y))
        = (N x * (N ^ k) y + (N ^ k) x * N y) +
          (N ((N ^ k) x) * y + x * N ((N ^ k) y) - N ((N ^ k) x * y + x * (N ^ k) y)) := by
            rw [map_add]; abel
      _ = (N ((N ^ k) x) * y + x * N ((N ^ k) y) - N ((N ^ k) (x * y))) +
            (N ^ k) (N x * y + x * N y - N (x * y)) := by
            rw [ih x y, map_sub]; abel)

/-- Characteristic-free pairwise compatibility of powers of a Nijenhuis operator: for every
Nijenhuis operator $N$ and all $j, k \in \mathbb{N}$, $N^j$ and $N^k$ form a compatible Nijenhuis
pair. -/
theorem IsNijenhuisOp.isCompatibleNijenhuis_pow {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) :
    ∀ j k : ℕ, IsCompatibleNijenhuis (N ^ j) (N ^ k)
  | 0, k => by
    simpa only [pow_zero, Module.End.one_eq_id] using isCompatibleNijenhuis_id_left (N ^ k)
  | j + 1, 0 => by
    simpa only [pow_zero, Module.End.one_eq_id] using isCompatibleNijenhuis_id_right (N ^ (j + 1))
  | j + 1, m + 1 => by
    have ih := IsNijenhuisOp.isCompatibleNijenhuis_pow hN j m
    have h1m := isCompatibleNijenhuis_one_pow hN m
    have h1j := isCompatibleNijenhuis_one_pow hN j
    intro x y
    have h_xy : N ((N ^ j) x * (N ^ m) y + (N ^ m) x * (N ^ j) y) =
        (N ^ (j + 1)) ((N ^ m) x * y + x * (N ^ m) y - (N ^ m) (x * y)) +
        (N ^ (m + 1)) ((N ^ j) x * y + x * (N ^ j) y - (N ^ j) (x * y)) := by
      rw [ih x y, map_add, ← pow_succ_apply_left N j, ← pow_succ_apply_left N m]
    have h1m_sub : N x * (N ^ m) y =
        N ((N ^ m) x * y + x * (N ^ m) y - (N ^ m) (x * y)) +
        (N ^ m) (N x * y + x * N y - N (x * y)) - (N ^ m) x * N y :=
      eq_sub_of_add_eq (h1m x y)
    have h1j_sub : (N ^ j) x * N y =
        N ((N ^ j) x * y + x * (N ^ j) y - (N ^ j) (x * y)) +
        (N ^ j) (N x * y + x * N y - N (x * y)) - N x * (N ^ j) y :=
      eq_sub_of_add_eq ((add_comm _ _).trans (h1j x y))
    calc
      (N ^ (j + 1)) x * (N ^ (m + 1)) y + (N ^ (m + 1)) x * (N ^ (j + 1)) y
        = N ((N ^ j) x) * N ((N ^ m) y) + N ((N ^ m) x) * N ((N ^ j) y) := by
            rw [pow_succ_apply_left N j x, pow_succ_apply_left N m y,
                pow_succ_apply_left N m x, pow_succ_apply_left N j y]
      _ = N (((N ^ j) (N x) * (N ^ m) y + (N ^ m) (N x) * (N ^ j) y) +
            ((N ^ j) x * (N ^ m) (N y) + (N ^ m) x * (N ^ j) (N y)) -
            N ((N ^ j) x * (N ^ m) y + (N ^ m) x * (N ^ j) y)) := by
            rw [hN ((N ^ j) x) ((N ^ m) y), hN ((N ^ m) x) ((N ^ j) y), ← map_add]
            simp_rw [← pow_succ_apply_left, pow_succ_apply_right]
            exact congrArg N (by rw [map_add]; abel)
      _ = (N ^ (j + 1)) ((N ^ (m + 1)) x * y + x * (N ^ (m + 1)) y - (N ^ (m + 1)) (x * y)) +
          (N ^ (m + 1)) ((N ^ (j + 1)) x * y + x * (N ^ (j + 1)) y - (N ^ (j + 1)) (x * y)) := by
            rw [ih (N x) y, ih x (N y), h_xy]
            have hj_term :
                (N ^ j) ((N ^ m) (N x) * y + N x * (N ^ m) y - (N ^ m) (N x * y)) +
                (N ^ j) ((N ^ m) x * N y + x * (N ^ m) (N y) - (N ^ m) (x * N y)) -
                (N ^ (j + 1)) ((N ^ m) x * y + x * (N ^ m) y - (N ^ m) (x * y)) =
                (N ^ j) ((N ^ (m + 1)) x * y + x * (N ^ (m + 1)) y - (N ^ (m + 1)) (x * y)) := by
              rw [← map_add, pow_succ_apply_right N j, ← map_sub]
              refine congrArg ⇑(N ^ j) ?_
              rw [h1m_sub]
              simp only [← pow_succ_apply_right, map_add, map_sub, ← pow_succ_apply_left]; abel
            have hm_term :
                (N ^ m) ((N ^ j) (N x) * y + N x * (N ^ j) y - (N ^ j) (N x * y)) +
                (N ^ m) ((N ^ j) x * N y + x * (N ^ j) (N y) - (N ^ j) (x * N y)) -
                (N ^ (m + 1)) ((N ^ j) x * y + x * (N ^ j) y - (N ^ j) (x * y)) =
                (N ^ m) ((N ^ (j + 1)) x * y + x * (N ^ (j + 1)) y - (N ^ (j + 1)) (x * y)) := by
              rw [← map_add, pow_succ_apply_right N m, ← map_sub]
              refine congrArg ⇑(N ^ m) ?_
              rw [h1j_sub]
              simp only [← pow_succ_apply_right, map_add, map_sub, ← pow_succ_apply_left]; abel
            have h_sum :
                ((N ^ j) ((N ^ m) (N x) * y + N x * (N ^ m) y - (N ^ m) (N x * y)) +
                  (N ^ m) ((N ^ j) (N x) * y + N x * (N ^ j) y - (N ^ j) (N x * y))) +
                ((N ^ j) ((N ^ m) x * N y + x * (N ^ m) (N y) - (N ^ m) (x * N y)) +
                  (N ^ m) ((N ^ j) x * N y + x * (N ^ j) (N y) - (N ^ j) (x * N y))) -
                ((N ^ (j + 1)) ((N ^ m) x * y + x * (N ^ m) y - (N ^ m) (x * y)) +
                  (N ^ (m + 1)) ((N ^ j) x * y + x * (N ^ j) y - (N ^ j) (x * y))) =
                (N ^ j) ((N ^ (m + 1)) x * y + x * (N ^ (m + 1)) y - (N ^ (m + 1)) (x * y)) +
                (N ^ m) ((N ^ (j + 1)) x * y + x * (N ^ (j + 1)) y - (N ^ (j + 1)) (x * y)) := by
              rw [← hj_term, ← hm_term]; abel
            rw [h_sum, map_add, ← pow_succ_apply_left, ← pow_succ_apply_left]

/-- Every natural power $N^k$ of a Nijenhuis operator $N$ is again a Nijenhuis operator. -/
theorem IsNijenhuisOp.pow {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) :
    ∀ k : ℕ, IsNijenhuisOp (N ^ k)
  | 0 => fun x y ↦ by
    simp only [pow_zero, Module.End.one_eq_id, _root_.LinearMap.id_apply, add_sub_cancel_right]
  | k + 1 => by
    have ih := IsNijenhuisOp.pow hN k
    have hcomp := hN.isCompatibleNijenhuis_pow (k + 1) k
    intro x y
    calc
      (N ^ (k + 1)) x * (N ^ (k + 1)) y
        = N ((N ^ k) x) * N ((N ^ k) y) := by
            rw [pow_succ_apply_left N k x, pow_succ_apply_left N k y]
      _ = N (((N ^ (k + 1)) x * (N ^ k) y + (N ^ k) x * (N ^ (k + 1)) y) -
              N ((N ^ k) x * (N ^ k) y)) := by
            rw [hN ((N ^ k) x) ((N ^ k) y), ← pow_succ_apply_left, ← pow_succ_apply_left]
      _ = (N ^ (k + 1)) ((N ^ (k + 1)) x * y + x * (N ^ (k + 1)) y - (N ^ (k + 1)) (x * y)) := by
            rw [hcomp x y, ih x y, ← pow_succ_apply_left, add_sub_cancel_left,
              ← pow_succ_apply_left]

end Base

section MulLeft

variable {R A : Type*} [Semiring R] [NonUnitalRing A] [Module R A] [SMulCommClass R A A]

/-- Left multiplication by any element $a \in A$ in an associative non-unital ring is a Nijenhuis
operator. -/
theorem isNijenhuisOp_mulLeft (a : A) : IsNijenhuisOp (_root_.LinearMap.mulLeft R a) :=
  fun _ _ ↦ by simp only [_root_.LinearMap.mulLeft_apply, mul_assoc, add_sub_cancel_left]

end MulLeft

section MulRight

variable {R A : Type*} [Semiring R] [NonUnitalRing A] [Module R A] [IsScalarTower R A A]

/-- Right multiplication by any element $a \in A$ in an associative non-unital ring is a Nijenhuis
operator. -/
theorem isNijenhuisOp_mulRight (a : A) : IsNijenhuisOp (_root_.LinearMap.mulRight R a) :=
  fun _ _ ↦ by simp only [_root_.LinearMap.mulRight_apply, mul_assoc, add_sub_cancel_right]

end MulRight

section RangeSubalgebra

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- The image of a Nijenhuis operator $N : A \to A$ as a `NonUnitalSubalgebra R A`. -/
def IsNijenhuisOp.rangeNonUnitalSubalgebra {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) :
    NonUnitalSubalgebra R A where
  toSubmodule := _root_.LinearMap.range N
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨N x * y + x * N y - N (x * y), (hN x y).symm⟩

/-- Membership in `PaperLib.LinearMap.IsNijenhuisOp.rangeNonUnitalSubalgebra` agrees with
membership in `_root_.LinearMap.range`. -/
@[simp, grind =]
lemma IsNijenhuisOp.mem_rangeNonUnitalSubalgebra_iff {N : A →ₗ[R] A} (hN : IsNijenhuisOp N)
    {x : A} :
    x ∈ hN.rangeNonUnitalSubalgebra ↔ x ∈ _root_.LinearMap.range N :=
  Iff.rfl

end RangeSubalgebra

section ScalarClosure

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Any scalar multiple $c \cdot N$ of a Nijenhuis operator $N$ is a Nijenhuis operator. -/
theorem IsNijenhuisOp.smul {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) (c : R) :
    IsNijenhuisOp (c • N) := by
  intro x y
  calc (c • N) x * (c • N) y = c • c • (N x * N y) := by
        simp only [_root_.LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
    _ = (c • N) ((c • N) x * y + x * (c • N) y - (c • N) (x * y)) := by
        rw [hN x y]
        simp only [_root_.LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_add,
          ← smul_sub, map_smul]

/-- Scaling by a unit $u \in R^\times$ preserves and reflects `PaperLib.LinearMap.IsNijenhuisOp`. -/
theorem isNijenhuisOp_units_smul_iff {N : A →ₗ[R] A} (u : Rˣ) :
    IsNijenhuisOp ((u : R) • N) ↔ IsNijenhuisOp N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (u : R)⟩
  simpa only [smul_smul, Units.inv_mul, one_smul] using h.smul ((u⁻¹ : Rˣ) : R)

/-- Every scalar multiple $c \cdot \mathrm{id}_A$ of the identity endomorphism is a Nijenhuis
operator. -/
theorem isNijenhuisOp_smul_id (c : R) :
    IsNijenhuisOp (c • (_root_.LinearMap.id : A →ₗ[R] A)) :=
  IsNijenhuisOp.id.smul c

/-- Nijenhuis compatibility is preserved under scalar multiplication in the left argument. -/
theorem IsCompatibleNijenhuis.smul_left {P Q : A →ₗ[R] A} (h : IsCompatibleNijenhuis P Q) (c : R) :
    IsCompatibleNijenhuis (c • P) Q := by
  intro x y
  calc (c • P) x * Q y + Q x * (c • P) y = c • (P x * Q y + Q x * P y) := by
        simp only [_root_.LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_add]
    _ = (c • P) (Q x * y + x * Q y - Q (x * y)) +
          Q ((c • P) x * y + x * (c • P) y - (c • P) (x * y)) := by
        rw [h x y, smul_add, ← map_smul Q, smul_sub, smul_add]
        simp only [_root_.LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]

/-- Nijenhuis compatibility is preserved under scalar multiplication in the right argument. -/
theorem IsCompatibleNijenhuis.smul_right {P Q : A →ₗ[R] A} (h : IsCompatibleNijenhuis P Q)
    (c : R) :
    IsCompatibleNijenhuis P (c • Q) :=
  (h.symm.smul_left c).symm

/-- Finite $R$-linear combinations of powers of a Nijenhuis operator $N$ are pairwise
Nijenhuis-compatible. -/
theorem IsNijenhuisOp.isCompatibleNijenhuis_sum_smul_pow {ι κ : Type*}
    {N : A →ₗ[R] A} (hN : IsNijenhuisOp N)
    (s : Finset ι) (c : ι → R) (e : ι → ℕ)
    (t : Finset κ) (d : κ → R) (f : κ → ℕ) :
    IsCompatibleNijenhuis (∑ i ∈ s, c i • N ^ e i) (∑ j ∈ t, d j • N ^ f j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact isCompatibleNijenhuis_zero_left _
  | insert i₀ s hi₀ ihs =>
    rw [Finset.sum_insert hi₀]
    refine IsCompatibleNijenhuis.add_left ?_ ihs
    clear hi₀ ihs
    induction t using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact isCompatibleNijenhuis_zero_right _
    | insert j₀ t hj₀ iht =>
      rw [Finset.sum_insert hj₀]
      exact (((hN.isCompatibleNijenhuis_pow (e i₀) (f j₀)).smul_left (c i₀)).smul_right
        (d j₀)).add_right iht

/-- Every finite $R$-linear combination $\sum_{i \in s} c_i N^{e_i}$ of powers of a Nijenhuis
operator $N$ is again a Nijenhuis operator. -/
theorem IsNijenhuisOp.sum_smul_pow {ι : Type*}
    {N : A →ₗ[R] A} (hN : IsNijenhuisOp N)
    (s : Finset ι) (c : ι → R) (e : ι → ℕ) :
    IsNijenhuisOp (∑ i ∈ s, c i • N ^ e i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact IsNijenhuisOp.zero
  | insert i₀ s hi₀ ihs =>
    rw [Finset.sum_insert hi₀]
    have hterm : IsNijenhuisOp (c i₀ • N ^ e i₀) := (hN.pow (e i₀)).smul (c i₀)
    refine (isNijenhuisOp_add_iff_compatible hterm ihs).mpr ?_
    simpa only [Finset.sum_singleton] using hN.isCompatibleNijenhuis_sum_smul_pow {i₀} c e s c e

end ScalarClosure

section DeformedProduct

variable {R A : Type*} [CommSemiring R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The deformed bilinear multiplication $x \cdot_N y = N(x) y + x N(y) - N(x y)$ induced by an
$R$-linear endomorphism $N : A \to A$. -/
def nijenhuisMul (N : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  _root_.LinearMap.mk₂ R (fun x y ↦ N x * y + x * N y - N (x * y))
    (fun x₁ x₂ y ↦ by simp only [map_add, add_mul]; abel)
    (fun c x y ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by simp only [map_add, mul_add]; abel)
    (fun c x y ↦ by simp only [map_smul, mul_smul_comm, smul_add, smul_sub])

/-- Definitional equality for `PaperLib.LinearMap.nijenhuisMul`. -/
lemma nijenhuisMul_def (N : A →ₗ[R] A) :
    nijenhuisMul N = _root_.LinearMap.mk₂ R (fun x y ↦ N x * y + x * N y - N (x * y))
      (fun x₁ x₂ y ↦ by simp only [map_add, add_mul]; abel)
      (fun c x y ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_sub])
      (fun x y₁ y₂ ↦ by simp only [map_add, mul_add]; abel)
      (fun c x y ↦ by simp only [map_smul, mul_smul_comm, smul_add, smul_sub]) := by
  rfl

/-- Evaluation formula for `PaperLib.LinearMap.nijenhuisMul`. -/
@[simp, grind =]
lemma nijenhuisMul_apply (N : A →ₗ[R] A) (x y : A) :
    nijenhuisMul N x y = N x * y + x * N y - N (x * y) := by
  rfl

/-- A Nijenhuis operator $N$ intertwines its deformed product `PaperLib.LinearMap.nijenhuisMul`
with the original multiplication of $A$: $N(x \cdot_N y) = N(x) N(y)$. -/
theorem IsNijenhuisOp.map_nijenhuisMul {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) (x y : A) :
    N (nijenhuisMul N x y) = N x * N y :=
  (hN x y).symm

/-- When $N$ is a Nijenhuis operator on an associative non-unital ring $A$, the deformed product
`PaperLib.LinearMap.nijenhuisMul` is associative. -/
theorem IsNijenhuisOp.nijenhuisMul_assoc {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) (x y z : A) :
    nijenhuisMul N (nijenhuisMul N x y) z = nijenhuisMul N x (nijenhuisMul N y z) := by
  have hyz := hN y z
  have e1 : N (x * y) * N z = N (N (x * y) * z) + N (x * (y * N z)) - N (N (x * (y * z))) := by
    simpa only [mul_assoc, map_add, map_sub] using hN (x * y) z
  have e2 : N x * N (y * z) = N (N x * (y * z)) + N (x * N (y * z)) - N (N (x * (y * z))) := by
    simpa only [mul_assoc, map_add, map_sub] using hN x (y * z)
  calc
    nijenhuisMul N (nijenhuisMul N x y) z
      = N x * (N y * z) + N x * (y * N z) + x * (N y * N z) - N (x * y) * N z -
          (N (N x * (y * z)) + N (x * (N y * z)) - N (N (x * y) * z)) := by
        simp only [nijenhuisMul_apply]
        rw [← hN x y]
        simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub]; abel
    _ = N x * (N y * z) + N x * (y * N z) - N x * N (y * z) + x * (N y * N z) -
          (N (x * (N y * z)) + N (x * (y * N z)) - N (x * N (y * z))) := by
        rw [e1, e2]; abel
    _ = nijenhuisMul N x (nijenhuisMul N y z) := by
        simp only [nijenhuisMul_apply]
        rw [← hyz]
        simp only [mul_add, mul_sub, map_add, map_sub]

/-- A Nijenhuis operator $N$ satisfies the Nijenhuis identity with respect to its own deformed
multiplication `PaperLib.LinearMap.nijenhuisMul`:
$N(x) \cdot_N N(y) = N(N(x) \cdot_N y + x \cdot_N N(y) - N(x \cdot_N y))$. -/
theorem IsNijenhuisOp.nijenhuisMul_self {N : A →ₗ[R] A} (hN : IsNijenhuisOp N) (x y : A) :
    nijenhuisMul N (N x) (N y) =
      N (nijenhuisMul N (N x) y + nijenhuisMul N x (N y) - N (nijenhuisMul N x y)) := by
  calc
    nijenhuisMul N (N x) (N y)
      = N (N (N x) * y + N x * N y - N (N x * y)) +
          N (N x * N y + x * N (N y) - N (x * N y)) -
          N (N (N x * y + x * N y - N (x * y))) := by
        simp only [nijenhuisMul_apply]
        rw [hN (N x) y, hN x (N y), hN x y]
    _ = N (nijenhuisMul N (N x) y + nijenhuisMul N x (N y) - N (nijenhuisMul N x y)) := by
        simp only [nijenhuisMul_apply]
        rw [← hN x y, ← map_add, ← map_sub]

end DeformedProduct

section AffineShifts

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Negation preserves and reflects `PaperLib.LinearMap.IsNijenhuisOp`. -/
theorem isNijenhuisOp_neg_iff {N : A →ₗ[R] A} :
    IsNijenhuisOp (-N) ↔ IsNijenhuisOp N := by
  have h := isNijenhuisOp_units_smul_iff (N := N) (-1 : Rˣ)
  rwa [Units.val_neg, Units.val_one, neg_one_smul] at h

/-- Shifting a linear endomorphism $N$ by a scalar multiple $c \cdot \mathrm{id}_A$ preserves and
reflects `PaperLib.LinearMap.IsNijenhuisOp`. -/
theorem isNijenhuisOp_add_smul_id_iff {N : A →ₗ[R] A} (c : R) :
    IsNijenhuisOp (N + c • _root_.LinearMap.id) ↔ IsNijenhuisOp N := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isNijenhuisOp_add_iff_compatible h (isNijenhuisOp_smul_id c)).mpr
    ((isCompatibleNijenhuis_id_right N).smul_right c)⟩
  have hsum := (isNijenhuisOp_add_iff_compatible h (isNijenhuisOp_smul_id (-c))).mpr
    ((isCompatibleNijenhuis_id_right (N + c • _root_.LinearMap.id)).smul_right (-c))
  have heq : N + c • (_root_.LinearMap.id : A →ₗ[R] A) + (-c) • _root_.LinearMap.id = N := by
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  rwa [heq] at hsum

/-- Complementary reflection $\mathrm{id}_A - N$ preserves and reflects
`PaperLib.LinearMap.IsNijenhuisOp`. -/
theorem isNijenhuisOp_id_sub_iff {N : A →ₗ[R] A} :
    IsNijenhuisOp (_root_.LinearMap.id - N) ↔ IsNijenhuisOp N := by
  have heq : (_root_.LinearMap.id : A →ₗ[R] A) - N = -N + (1 : R) • _root_.LinearMap.id := by
    rw [one_smul, sub_eq_neg_add]
  rw [heq, isNijenhuisOp_add_smul_id_iff, isNijenhuisOp_neg_iff]

end AffineShifts

section PolynomialHierarchy

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Any two polynomial evaluations $p(N)$ and $q(N)$ of a Nijenhuis operator $N$ on an $R$-algebra
$A$ form a compatible Nijenhuis pair. -/
theorem IsNijenhuisOp.isCompatibleNijenhuis_aeval {N : A →ₗ[R] A} (hN : IsNijenhuisOp N)
    (p q : Polynomial R) :
    IsCompatibleNijenhuis
      (Polynomial.aeval (R := R) (A := A →ₗ[R] A) N p)
      (Polynomial.aeval (R := R) (A := A →ₗ[R] A) N q) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact hN.isCompatibleNijenhuis_sum_smul_pow _ _ (fun i ↦ i) _ _ (fun j ↦ j)

/-- For any Nijenhuis operator $N$ on an $R$-algebra $A$ and any polynomial $p \in R[X]$, the
evaluated operator $p(N)$ is again a Nijenhuis operator. -/
theorem IsNijenhuisOp.aeval {N : A →ₗ[R] A} (hN : IsNijenhuisOp N)
    (p : Polynomial R) :
    IsNijenhuisOp (Polynomial.aeval (R := R) (A := A →ₗ[R] A) N p) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact hN.sum_smul_pow _ _ (fun i ↦ i)

end PolynomialHierarchy

end PaperLib.LinearMap

namespace PaperLib.LinearEquiv

section Symm

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

private lemma isNijenhuisOp_symm_of {e : A ≃ₗ[R] A}
    (he : LinearMap.IsNijenhuisOp e.toLinearMap) :
    LinearMap.IsNijenhuisOp e.symm.toLinearMap := by
  intro x y
  apply e.injective
  apply e.injective
  have h := he (e.symm x) (e.symm y)
  simp only [_root_.LinearEquiv.coe_toLinearMap, _root_.LinearEquiv.apply_symm_apply] at h ⊢
  rw [map_sub, map_add] at h
  rw [map_sub, map_add, _root_.LinearEquiv.apply_symm_apply]
  calc
    e (e (e.symm x * e.symm y))
      = e (x * e.symm y) + e (e.symm x * y) -
          (e (x * e.symm y) + e (e.symm x * y) - e (e (e.symm x * e.symm y))) := by abel
    _ = e (e.symm x * y) + e (x * e.symm y) - x * y := by rw [← h]; abel

/-- An invertible $R$-linear endomorphism $e : A \simeq_R A$ is a Nijenhuis operator if and only
if its inverse $e^{-1}$ is a Nijenhuis operator. -/
theorem isNijenhuisOp_symm_iff (e : A ≃ₗ[R] A) :
    LinearMap.IsNijenhuisOp e.symm.toLinearMap ↔ LinearMap.IsNijenhuisOp e.toLinearMap :=
  ⟨isNijenhuisOp_symm_of, isNijenhuisOp_symm_of⟩

end Symm

end PaperLib.LinearEquiv

namespace PaperLib.AlgEquiv

section Conj

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

private lemma isNijenhuisOp_conj_of (e : A ≃ₐ[R] B) {N : A →ₗ[R] A}
    (hN : LinearMap.IsNijenhuisOp N) :
    LinearMap.IsNijenhuisOp (e.toLinearMap ∘ₗ N ∘ₗ e.symm.toLinearMap) := by
  intro x y
  have h := congrArg e (hN (e.symm x) (e.symm y))
  simp only [_root_.LinearMap.comp_apply, _root_.AlgEquiv.toLinearMap_apply, map_mul, map_sub,
    map_add, _root_.AlgEquiv.symm_apply_apply]
  simpa only [map_mul, map_sub, map_add] using h

/-- Conjugation by an $R$-algebra isomorphism $e : A \simeq_R B$ preserves and reflects
`PaperLib.LinearMap.IsNijenhuisOp`. -/
theorem isNijenhuisOp_conj_iff (e : A ≃ₐ[R] B) {N : A →ₗ[R] A} :
    LinearMap.IsNijenhuisOp (e.toLinearMap ∘ₗ N ∘ₗ e.symm.toLinearMap) ↔
      LinearMap.IsNijenhuisOp N := by
  refine ⟨fun h ↦ ?_, isNijenhuisOp_conj_of e⟩
  have h' := isNijenhuisOp_conj_of e.symm h
  have hcomp : e.symm.toLinearMap ∘ₗ (e.toLinearMap ∘ₗ N ∘ₗ e.symm.toLinearMap) ∘ₗ
      e.symm.symm.toLinearMap = N := by ext x; simp
  rwa [hcomp] at h'

end Conj

end PaperLib.AlgEquiv

namespace PaperLib.NonUnitalAlgHom

section Idempotent

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- Every idempotent non-unital $R$-algebra endomorphism $\varphi : A \to A$
($\varphi(\varphi(x)) = \varphi(x)$) is an associative Nijenhuis operator when viewed as an
$R$-linear map. -/
theorem isNijenhuisOp_of_idempotent (φ : A →ₙₐ[R] A) (hφ : ∀ x, φ (φ x) = φ x) :
    LinearMap.IsNijenhuisOp (φ : A →ₗ[R] A) := by
  intro x y
  change φ x * φ y = φ (φ x * y + x * φ y - φ (x * y))
  rw [map_sub, map_add, map_mul, map_mul, hφ, hφ, hφ, map_mul]
  abel

end Idempotent

end PaperLib.NonUnitalAlgHom

namespace PaperLib.LinearMap

section SeparationWitnesses

section ProdFst

variable (R A : Type*) [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- Projection $(x, y) \mapsto (x, 0)$ onto the first factor of $A \times A$ as an $R$-linear
endomorphism. -/
def nijenhuisProdFst : A × A →ₗ[R] A × A :=
  ((_root_.NonUnitalAlgHom.inl R A A).comp (_root_.NonUnitalAlgHom.fst R A A) :
    A × A →ₙₐ[R] A × A)

/-- Definitional equality for `PaperLib.LinearMap.nijenhuisProdFst`. -/
lemma nijenhuisProdFst_def :
    nijenhuisProdFst R A =
      (((_root_.NonUnitalAlgHom.inl R A A).comp (_root_.NonUnitalAlgHom.fst R A A) :
        A × A →ₙₐ[R] A × A) : A × A →ₗ[R] A × A) := by
  rfl

variable {R A} in
/-- Evaluation of `PaperLib.LinearMap.nijenhuisProdFst` on a pair $p \in A \times A$. -/
@[simp, grind =]
lemma nijenhuisProdFst_apply (p : A × A) :
    nijenhuisProdFst R A p = (p.1, 0) := by
  rfl

/-- The first-coordinate projection `PaperLib.LinearMap.nijenhuisProdFst` on $A \times A$ is an
associative Nijenhuis operator. -/
theorem isNijenhuisOp_nijenhuisProdFst : IsNijenhuisOp (nijenhuisProdFst R A) :=
  PaperLib.NonUnitalAlgHom.isNijenhuisOp_of_idempotent _ fun _ ↦ rfl

end ProdFst

/-- First-coordinate projection on $\mathbb{Z} \times \mathbb{Z}$ is not a scalar multiple of the
identity endomorphism. -/
theorem nijenhuisProdFst_ne_smul_id (c : ℤ) :
    nijenhuisProdFst ℤ ℤ ≠ c • _root_.LinearMap.id := by
  intro h
  have h1 : (1 : ℤ) = c := by
    simpa using congrArg Prod.fst (_root_.LinearMap.congr_fun h (1, 1))
  have h2 : (0 : ℤ) = c := by
    simpa using congrArg Prod.snd (_root_.LinearMap.congr_fun h (1, 1))
  exact one_ne_zero (h1.trans h2.symm)

/-- Coordinate-swap $\mathbb{Z}$-algebra automorphism $(x, y) \mapsto (y, x)$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
def nijenhuisProdSwapAlgEquiv : (ℤ × ℤ) ≃ₐ[ℤ] ℤ × ℤ :=
  AlgEquiv.ofCommutes (e := RingEquiv.prodComm) fun _ ↦ rfl

/-- Definitional equality for `PaperLib.LinearMap.nijenhuisProdSwapAlgEquiv`. -/
lemma nijenhuisProdSwapAlgEquiv_def :
    nijenhuisProdSwapAlgEquiv =
      AlgEquiv.ofCommutes (e := RingEquiv.prodComm) fun _ ↦ rfl := by
  rfl

/-- Evaluation of `PaperLib.LinearMap.nijenhuisProdSwapAlgEquiv` on
$p \in \mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
lemma nijenhuisProdSwapAlgEquiv_apply (p : ℤ × ℤ) :
    nijenhuisProdSwapAlgEquiv p = (p.2, p.1) := by
  rfl

/-- Negative witness for `PaperLib.LinearMap.IsNijenhuisOp`: the coordinate-swap
$\mathbb{Z}$-algebra automorphism $(x, y) \mapsto (y, x)$ on $\mathbb{Z} \times \mathbb{Z}$ is not
a Nijenhuis operator. -/
theorem not_isNijenhuisOp_prodComm :
    ¬ IsNijenhuisOp nijenhuisProdSwapAlgEquiv.toLinearMap := by
  intro h
  have h01 := congrArg Prod.fst (h (1, 0) (0, 1))
  simp only [_root_.AlgEquiv.toLinearMap_apply, nijenhuisProdSwapAlgEquiv_apply] at h01
  norm_num at h01

/-- Negative witness for `PaperLib.LinearMap.IsCompatibleNijenhuis`: on $M_2(\mathbb{Z})$, left
multiplication and right multiplication by $E_{01}$ are Nijenhuis operators that fail to be
Nijenhuis-compatible (their sum is not a Nijenhuis operator). -/
theorem not_isCompatibleNijenhuis_mulLeft_mulRight_single :
    ¬ IsCompatibleNijenhuis
        (_root_.LinearMap.mulLeft ℤ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)))
        (_root_.LinearMap.mulRight ℤ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))) := by
  intro h
  have h10 := congrFun (congrFun
    (h (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))
       (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))) 0) 0
  have hne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have hne01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  simp only [_root_.LinearMap.mulLeft_apply, _root_.LinearMap.mulRight_apply, Matrix.add_apply,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne10,
    Matrix.single_mul_single_of_ne _ _ _ _ hne01, mul_one, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, Matrix.zero_apply, Matrix.single_apply, and_self, ↓reduceIte] at h10
  exact absurd h10 (by decide)

/-- Nontrivial non-scalar positive witness for `PaperLib.LinearMap.IsNijenhuisOp` on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem exists_nontrivial_isNijenhuisOp :
    ∃ N : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ,
      Nontrivial (ℤ × ℤ) ∧ (∀ c : ℤ, N ≠ c • _root_.LinearMap.id) ∧ IsNijenhuisOp N :=
  ⟨nijenhuisProdFst ℤ ℤ, inferInstance, nijenhuisProdFst_ne_smul_id,
    isNijenhuisOp_nijenhuisProdFst ℤ ℤ⟩

/-- Nontrivial negative witness for `PaperLib.LinearMap.IsNijenhuisOp` on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem exists_nontrivial_not_isNijenhuisOp :
    ∃ T : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ, Nontrivial (ℤ × ℤ) ∧ ¬ IsNijenhuisOp T :=
  ⟨nijenhuisProdSwapAlgEquiv.toLinearMap, inferInstance, not_isNijenhuisOp_prodComm⟩

/-- Nontrivial witness demonstrating that `PaperLib.LinearMap.IsNijenhuisOp` is not closed under
addition without compatibility: two Nijenhuis operators on $M_2(\mathbb{Z})$ that are not
Nijenhuis-compatible. -/
theorem exists_nontrivial_isNijenhuisOp_not_compatible :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ,
      Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
        IsNijenhuisOp P ∧ IsNijenhuisOp Q ∧ ¬ IsCompatibleNijenhuis P Q ∧
        ¬ IsNijenhuisOp (P + Q) := by
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  have hP : IsNijenhuisOp (_root_.LinearMap.mulLeft ℤ e01) := isNijenhuisOp_mulLeft e01
  have hQ : IsNijenhuisOp (_root_.LinearMap.mulRight ℤ e01) := isNijenhuisOp_mulRight e01
  have hnc : ¬ IsCompatibleNijenhuis (_root_.LinearMap.mulLeft ℤ e01)
      (_root_.LinearMap.mulRight ℤ e01) :=
    not_isCompatibleNijenhuis_mulLeft_mulRight_single
  refine ⟨_root_.LinearMap.mulLeft ℤ e01, _root_.LinearMap.mulRight ℤ e01, ?_, hP, hQ, hnc,
    fun hsum ↦ hnc ((isNijenhuisOp_add_iff_compatible hP hQ).mp hsum)⟩
  refine ⟨0, 1, fun h01 ↦ ?_⟩
  have h00 := congrFun (congrFun h01 0) 0
  simp at h00

/-- Nontrivial non-equal positive witness for `PaperLib.LinearMap.IsCompatibleNijenhuis` on
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem exists_nontrivial_isCompatibleNijenhuis :
    ∃ P Q : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ,
      Nontrivial (ℤ × ℤ) ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧
        IsNijenhuisOp P ∧ IsNijenhuisOp Q ∧ IsCompatibleNijenhuis P Q := by
  let P : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ := nijenhuisProdFst ℤ ℤ
  let Q : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ := _root_.LinearMap.id - P
  have hP : IsNijenhuisOp P := isNijenhuisOp_nijenhuisProdFst ℤ ℤ
  have hQ : IsNijenhuisOp Q := isNijenhuisOp_id_sub_iff.mpr hP
  have hsum : IsNijenhuisOp (P + Q) := by
    rw [add_sub_cancel P _root_.LinearMap.id]
    exact IsNijenhuisOp.id
  refine ⟨P, Q, inferInstance, ?_, ?_, ?_, hP, hQ,
    (isNijenhuisOp_add_iff_compatible hP hQ).mp hsum⟩
  · intro hP0
    have h10 := congrArg (fun f : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ ↦ (f (1, 0)).1) hP0
    simp [P] at h10
  · intro hQ0
    have h01 := congrArg (fun f : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ ↦ (f (0, 1)).2) hQ0
    simp [Q, P] at h01
  · intro hPQ
    have h10 := congrArg (fun f : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ ↦ (f (1, 0)).1) hPQ
    simp [Q, P] at h10

end SeparationWitnesses

end PaperLib.LinearMap
