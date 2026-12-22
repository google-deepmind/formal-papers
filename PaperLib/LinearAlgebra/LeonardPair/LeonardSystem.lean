module

public import PaperLib.LinearAlgebra.LeonardPair.SpectralIdempotents

import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Primitive Idempotent Orderings, Standard Orderings, and Leonard Systems

Coordinate-free theory of primitive idempotent orderings, standard orderings, and bundled Leonard
systems $\Phi = (A; \{E_i\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$ over an arbitrary field $K$:

1. **Primitive idempotent orderings** (`Module.End.IsPrimIdempotentOrdering`):
   - Characterization via complete orthogonal rank-one idempotents and via diagonalizing bases with
     injective diagonal, uniqueness of the eigenvalue sequence, trace-one and range-eigenspace
     identities, adapted basis construction, and uniqueness up to a unique permutation.
2. **Standard orderings** (`Module.End.IsStandardOrdering`):
   - Triple-product characterization, equivalence with `Module.End.IsLeonardBasis` in adapted
     bases, index reversal, existence from `Module.End.FormsLeonardPair`, and uniqueness up to
     index reversal (`Module.End.IsStandardOrdering.eq_or_eq_rev`).
3. **Leonard systems, $D_4$ symmetries, Skolem–Noether, and canonical antiautomorphism**
   (`Module.End.IsLeonardSys`, `Module.End.LeonardSys`):
   - Five-clause characterization, eigenvalue sequences `theta` and `thetaStar`, bridge to
     `Module.End.FormsLeonardPair`, $D_4$ symmetries (`dual`, `down`, `ddown`) and classification
     of the four systems associated with a fixed Leonard pair (`eq_of_associated`), affine
     transformations, algebra-isomorphism transport and Skolem–Noether unit-conjugation
     characterizations (`Module.End.IsLeonardPairIso`, `Module.End.LeonardSys.IsIsomorphic`), and
     the canonical involutive antiautomorphism `Module.End.LeonardSys.dagger`.

## Main declarations

- `Module.End.IsPrimIdempotentOrdering`, `Module.End.isPrimIdempotentOrdering_iff_exists_basis`,
  `Module.End.IsPrimIdempotentOrdering.eigenvalueSeq`,
  `Module.End.IsPrimIdempotentOrdering.basisOfMemRange`,
  `Module.End.IsPrimIdempotentOrdering.exists_equiv`.
- `Module.End.IsStandardOrdering`, `Module.End.isStandardOrdering_iff_exists_isLeonardBasis`,
  `Module.End.IsStandardOrdering.rev`, `Module.End.IsStandardOrdering.eq_or_eq_rev`.
- `Module.End.IsLeonardSys`, `Module.End.isLeonardSys_iff_five_clauses`, `Module.End.LeonardSys`,
  `Module.End.FormsLeonardPair.exists_leonardSys`, `Module.End.LeonardSys.eq_of_associated`.
- `Module.End.IsLeonardPairIso`,
  `Module.End.formsLeonardPair_and_isLeonardPairIso_iff_exists_unit_conj`,
  `Module.End.LeonardSys.IsIsomorphic`,
  `Module.End.LeonardSys.isIsomorphic_self_iff_exists_unit_conj`,
  `Module.End.LeonardSys.dagger`.

## References

* Kazumasa Nomura, Paul Terwilliger, *Compatibility and companions for Leonard pairs*,
  arXiv:2112.13326 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

namespace Matrix
section Symmetrization
variable {K : Type*} [Field K] {d : ℕ}

private lemma diagonal_inv_mul {n : ℕ} {s : Fin n → K} (hs : ∀ i : Fin n, s i ≠ 0) :
    Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hs i))

private lemma diagonal_mul_inv {n : ℕ} {s : Fin n → K} (hs : ∀ i : Fin n, s i ≠ 0) :
    Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hs i))

/-- Diagonally scaled matrix transpose `M ↦ diag(s)⁻¹ * Mᵀ * diag(s)` as a `K`-algebra
antiautomorphism `Matrix (Fin n) (Fin n) K ≃ₐ[K] (Matrix (Fin n) (Fin n) K)ᵐᵒᵖ`. -/
noncomputable def scaledTranspose {n : ℕ} (s : Fin n → K) (hs : ∀ i : Fin n, s i ≠ 0) :
    Matrix (Fin n) (Fin n) K ≃ₐ[K] (Matrix (Fin n) (Fin n) K)ᵐᵒᵖ where
  toFun M := MulOpposite.op (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Mᵀ * Matrix.diagonal s)
  invFun Y := Matrix.diagonal (fun i ↦ (s i)⁻¹) * Y.unopᵀ * Matrix.diagonal s
  left_inv M := by
    dsimp only; simp only [MulOpposite.unop_op, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal s), diagonal_inv_mul hs,
      Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    dsimp only; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal s), diagonal_inv_mul hs,
      Matrix.one_mul, Matrix.mul_one, MulOpposite.op_unop]
  map_mul' M N := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    congr 2; rw [← Matrix.mul_assoc (Matrix.diagonal s), diagonal_mul_inv hs, Matrix.one_mul]
  map_add' M N := by apply MulOpposite.unop_injective; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_smul, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul]
@[simp] lemma unop_scaledTranspose {n : ℕ} (s : Fin n → K) (hs : ∀ i : Fin n, s i ≠ 0)
    (M : Matrix (Fin n) (Fin n) K) :
    (scaledTranspose s hs M).unop =
      Matrix.diagonal (fun i ↦ (s i)⁻¹) * Mᵀ * Matrix.diagonal s := rfl

/-- Diagonal weights symmetrizing a `(d + 1) × (d + 1)` irreducible tridiagonal matrix `M`,
defined recursively by `s 0 = 1` and `s (i + 1) = M i (i + 1) * (M (i + 1) i)⁻¹ * s i`. -/
noncomputable def tridiagSymmDiag (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) : Fin (d + 1) → K :=
  Fin.induction 1 fun i s ↦ M i.castSucc i.succ * (M i.succ i.castSucc)⁻¹ * s

lemma tridiagSymmDiag_def (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    M.tridiagSymmDiag =
      Fin.induction 1 fun i s ↦ M i.castSucc i.succ * (M i.succ i.castSucc)⁻¹ * s := rfl
@[simp, grind =] lemma tridiagSymmDiag_zero (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    M.tridiagSymmDiag 0 = 1 := rfl
@[simp, grind =] lemma tridiagSymmDiag_succ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (i : Fin d) :
    M.tridiagSymmDiag i.succ =
      M i.castSucc i.succ * (M i.succ i.castSucc)⁻¹ * M.tridiagSymmDiag i.castSucc := rfl

/-- Every symmetrizing diagonal weight of an irreducible tridiagonal matrix over a field is
nonzero. -/
theorem IsIrredTridiagonal.tridiagSymmDiag_ne_zero
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hM : M.IsIrredTridiagonal) (i : Fin (d + 1)) :
    M.tridiagSymmDiag i ≠ 0 := by
  refine Fin.induction one_ne_zero (fun k ih ↦ ?_) i; rw [tridiagSymmDiag_succ]
  exact mul_ne_zero (mul_ne_zero (hM.superdiag_ne_zero (by simp [Fin.val_castSucc]))
    (inv_ne_zero (hM.subdiag_ne_zero (by simp [Fin.val_castSucc])))) ih

/-- Diagonal symmetrization identity `diag(s) * M = Mᵀ * diag(s)` for an irreducible tridiagonal
matrix `M`. -/
theorem IsIrredTridiagonal.diagonal_tridiagSymmDiag_mul
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hM : M.IsIrredTridiagonal) :
    Matrix.diagonal M.tridiagSymmDiag * M = Mᵀ * Matrix.diagonal M.tridiagSymmDiag := by
  have hstep : ∀ k : Fin d, M.tridiagSymmDiag k.succ * M k.succ k.castSucc =
      M k.castSucc k.succ * M.tridiagSymmDiag k.castSucc := fun k ↦ by
    have hsub : M k.succ k.castSucc ≠ 0 := hM.subdiag_ne_zero (by simp [Fin.val_castSucc])
    rw [tridiagSymmDiag_succ]
    calc _ = M k.castSucc k.succ * M.tridiagSymmDiag k.castSucc *
            ((M k.succ k.castSucc)⁻¹ * M k.succ k.castSucc) := by ring
      _ = M k.castSucc k.succ * M.tridiagSymmDiag k.castSucc := by
          rw [inv_mul_cancel₀ hsub, mul_one]
  ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; exact mul_comm _ _
  · by_cases hij1 : (i : ℕ) = (j : ℕ) + 1
    · let k : Fin d := ⟨j.val, by omega⟩
      rw [show i = k.succ from Fin.ext hij1, show j = k.castSucc from Fin.ext rfl]; exact hstep k
    · by_cases hji1 : (j : ℕ) = (i : ℕ) + 1
      · let k : Fin d := ⟨i.val, by omega⟩
        rw [show i = k.castSucc from Fin.ext rfl, show j = k.succ from Fin.ext hji1,
          mul_comm (M.tridiagSymmDiag k.castSucc), ← hstep k, mul_comm]
      · have hgt : 1 < |(i : ℤ) - (j : ℤ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt'
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
        rw [hM.eq_zero_of_dist_gt_one hgt,
          hM.eq_zero_of_dist_gt_one (by rwa [abs_sub_comm]), mul_zero, zero_mul]

/-- Conjugating `Mᵀ` by `Matrix.diagonal M.tridiagSymmDiag` recovers `M`. -/
theorem IsIrredTridiagonal.diagonal_inv_mul_transpose_mul_diagonal
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hM : M.IsIrredTridiagonal) :
    Matrix.diagonal (fun i ↦ (M.tridiagSymmDiag i)⁻¹) * Mᵀ *
        Matrix.diagonal M.tridiagSymmDiag = M := by
  rw [Matrix.mul_assoc, ← hM.diagonal_tridiagSymmDiag_mul, ← Matrix.mul_assoc,
    diagonal_inv_mul hM.tridiagSymmDiag_ne_zero, Matrix.one_mul]
end Symmetrization
end Matrix

namespace Module.End

section PrimIdempotentOrdering

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']

/-- `E : Fin n → Module.End K V` is an *ordering of the primitive idempotents* of an endomorphism
`A : Module.End K V` when all `E i` are nonzero pairwise orthogonal idempotents summing to `1`
whose ranges are one-dimensional and satisfy `A = ∑ i, θ i • E i` for an injective scalar sequence
`θ : Fin n → K`. -/
def IsPrimIdempotentOrdering {n : ℕ} (A : Module.End K V) (E : Fin n → Module.End K V) : Prop :=
  (∀ i, E i ≠ 0) ∧ (∀ i j, E i * E j = if i = j then E i else 0) ∧ (∑ i, E i = 1) ∧
    (∃ θ : Fin n → K, Function.Injective θ ∧
      (∀ i, Module.finrank K (LinearMap.range (E i)) = 1) ∧ A = ∑ i, θ i • E i)

lemma isPrimIdempotentOrdering_def {n : ℕ} (A : Module.End K V) (E : Fin n → Module.End K V) :
    IsPrimIdempotentOrdering A E ↔
      (∀ i, E i ≠ 0) ∧ (∀ i j, E i * E j = if i = j then E i else 0) ∧ (∑ i, E i = 1) ∧
        (∃ θ : Fin n → K, Function.Injective θ ∧
          (∀ i, Module.finrank K (LinearMap.range (E i)) = 1) ∧ A = ∑ i, θ i • E i) := Iff.rfl
@[grind =] lemma isPrimIdempotentOrdering_iff {n : ℕ} {A : Module.End K V}
    {E : Fin n → Module.End K V} :
    IsPrimIdempotentOrdering A E ↔
      (∀ i, E i ≠ 0) ∧ (∀ i j, E i * E j = if i = j then E i else 0) ∧ (∑ i, E i = 1) ∧
        (∃ θ : Fin n → K, Function.Injective θ ∧
          (∀ i, Module.finrank K (LinearMap.range (E i)) = 1) ∧ A = ∑ i, θ i • E i) := Iff.rfl

namespace IsPrimIdempotentOrdering
variable {n : ℕ} {A : Module.End K V} {E E' : Fin n → Module.End K V}

lemma ne_zero (hE : IsPrimIdempotentOrdering A E) (i : Fin n) : E i ≠ 0 := hE.1 i
lemma mul_eq_ite (hE : IsPrimIdempotentOrdering A E) (i j : Fin n) :
    E i * E j = if i = j then E i else 0 := hE.2.1 i j
lemma mul_self (hE : IsPrimIdempotentOrdering A E) (i : Fin n) : E i * E i = E i := by
  simpa using hE.mul_eq_ite i i
lemma mul_of_ne (hE : IsPrimIdempotentOrdering A E) {i j : Fin n} (hij : i ≠ j) :
    E i * E j = 0 := by simpa [hij] using hE.mul_eq_ite i j
lemma sum_eq_one (hE : IsPrimIdempotentOrdering A E) : ∑ i : Fin n, E i = 1 := hE.2.2.1
lemma finrank_range_eq_one (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    Module.finrank K (LinearMap.range (E i)) = 1 := hE.2.2.2.choose_spec.2.1 i

/-- A primitive idempotent ordering `E : Fin n → Module.End K V` is injective. -/
theorem injective (hE : IsPrimIdempotentOrdering A E) : Function.Injective E := fun i j hij ↦ by
  by_contra hne
  exact hE.ne_zero i
    ((hE.mul_self i).symm.trans ((congrArg (E i * ·) hij).trans (hE.mul_of_ne hne)))

lemma apply_of_mem_range (hE : IsPrimIdempotentOrdering A E) {i : Fin n} {v : V}
    (hv : v ∈ LinearMap.range (E i)) : E i v = v := by
  rcases hv with ⟨w, rfl⟩; change (E i * E i) w = E i w; rw [hE.mul_self]
lemma apply_of_mem_range_of_ne (hE : IsPrimIdempotentOrdering A E) {i j : Fin n} (hij : i ≠ j)
    {v : V} (hv : v ∈ LinearMap.range (E j)) : E i v = 0 := by
  rcases hv with ⟨w, rfl⟩; change (E i * E j) w = 0; rw [hE.mul_of_ne hij, LinearMap.zero_apply]
lemma apply_adapted (hE : IsPrimIdempotentOrdering A E) {v : Fin n → V}
    (hv : ∀ k : Fin n, v k ∈ LinearMap.range (E k)) (i k : Fin n) :
    E i (v k) = if i = k then v i else 0 := by
  split_ifs with hik
  · subst hik; exact hE.apply_of_mem_range (hv i)
  · exact hE.apply_of_mem_range_of_ne hik (hv k)

private lemma range_eq_span_of_mem_of_ne_zero (hE : IsPrimIdempotentOrdering A E) {i : Fin n}
    {v : V} (hv : v ∈ LinearMap.range (E i)) (hv0 : v ≠ 0) :
    LinearMap.range (E i) = Submodule.span K {v} := by
  rcases (_root_.finrank_eq_one_iff' (K := K) (V := LinearMap.range (E i))).mp
    (hE.finrank_range_eq_one i) with ⟨u₀, _, hu₀_span⟩
  rcases hu₀_span ⟨v, hv⟩ with ⟨c₀, hc₀⟩
  have hc₀_val : c₀ • (u₀ : V) = v := congrArg Subtype.val hc₀
  have hc₀_ne : c₀ ≠ 0 := by rintro rfl; simp at hc₀_val; exact hv0 hc₀_val.symm
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  intro w hw; rcases hu₀_span ⟨w, hw⟩ with ⟨d, hd⟩
  have hd_val : d • (u₀ : V) = w := congrArg Subtype.val hd
  exact Submodule.mem_span_singleton.mpr ⟨d * c₀⁻¹,
    by rw [mul_smul, ← hc₀_val, inv_smul_smul₀ hc₀_ne, hd_val]⟩

/-- Any choice of nonzero vectors `v i ∈ LinearMap.range (E i)` forms an ordered `K`-basis of
`V`. -/
noncomputable def basisOfMemRange (hE : IsPrimIdempotentOrdering A E) (v : Fin n → V)
    (hv_mem : ∀ i : Fin n, v i ∈ LinearMap.range (E i)) (hv_ne : ∀ i : Fin n, v i ≠ 0) :
    Module.Basis (Fin n) K V :=
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hi := congrArg (E i) hc
      rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [map_smul, hE.apply_of_mem_range_of_ne hji.symm (hv_mem j), smul_zero]) (by simp)] at hi
      rw [map_smul, hE.apply_of_mem_range (hv_mem i)] at hi
      exact (smul_eq_zero.mp hi).resolve_right (hv_ne i))
    (by
      intro x _
      have hx : x = ∑ i : Fin n, E i x := by rw [← LinearMap.sum_apply, hE.sum_eq_one]; rfl
      rw [hx]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.span_mono
        (Set.singleton_subset_iff.mpr (Set.mem_range_self i)) ?_
      rw [← range_eq_span_of_mem_of_ne_zero hE (hv_mem i) (hv_ne i)]; exact ⟨x, rfl⟩)
@[simp, grind =] lemma basisOfMemRange_apply (hE : IsPrimIdempotentOrdering A E) (v : Fin n → V)
    (hv_mem : ∀ i : Fin n, v i ∈ LinearMap.range (E i)) (hv_ne : ∀ i : Fin n, v i ≠ 0)
    (i : Fin n) : hE.basisOfMemRange v hv_mem hv_ne i = v i := Module.Basis.mk_apply _ _ i

/-- Every primitive idempotent `E i` in an ordering has a nonzero element in its range. -/
theorem exists_mem_range_ne_zero (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    ∃ v : V, v ∈ LinearMap.range (E i) ∧ v ≠ 0 := by
  by_contra! h; exact hE.ne_zero i (LinearMap.ext fun x ↦ h (E i x) ⟨x, rfl⟩)

/-- A chosen ordered `K`-basis of `V` adapted to `E` (`someBasis i ∈ LinearMap.range (E i)`). -/
noncomputable def someBasis (hE : IsPrimIdempotentOrdering A E) : Module.Basis (Fin n) K V :=
  hE.basisOfMemRange (fun i ↦ (exists_mem_range_ne_zero hE i).choose)
    (fun i ↦ (exists_mem_range_ne_zero hE i).choose_spec.1)
    (fun i ↦ (exists_mem_range_ne_zero hE i).choose_spec.2)
lemma someBasis_def (hE : IsPrimIdempotentOrdering A E) :
    hE.someBasis = hE.basisOfMemRange (fun i ↦ (exists_mem_range_ne_zero hE i).choose)
      (fun i ↦ (exists_mem_range_ne_zero hE i).choose_spec.1)
      (fun i ↦ (exists_mem_range_ne_zero hE i).choose_spec.2) := rfl
lemma someBasis_mem_range (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    hE.someBasis i ∈ LinearMap.range (E i) := by
  rw [someBasis_def, basisOfMemRange_apply]; exact (exists_mem_range_ne_zero hE i).choose_spec.1

lemma sandwich_apply_basis (hE : IsPrimIdempotentOrdering A E) {b : Module.Basis (Fin n) K V}
    (hb : ∀ i : Fin n, b i ∈ LinearMap.range (E i)) (B : Module.End K V) (i j k : Fin n) :
    (E i * B * E j) (b k) = if j = k then LinearMap.toMatrix b b B i j • b i else 0 := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hE.apply_adapted hb j k]
  split_ifs with hjk
  · subst hjk
    have hBj : B (b j) = ∑ m : Fin n, LinearMap.toMatrix b b B m j • b m := by
      conv_lhs => rw [← b.sum_repr (B (b j))]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← LinearMap.toMatrix_apply]
    rw [hBj, map_sum, Finset.sum_eq_single i (fun m _ hmi ↦ by
      rw [map_smul, hE.apply_of_mem_range_of_ne hmi.symm (hb m), smul_zero]) (by simp),
      map_smul, hE.apply_of_mem_range (hb i)]
  · simp

/-- In any basis `b` with `b i ∈ LinearMap.range (E i)`, `E i * B * E j = 0` holds if and only if
`LinearMap.toMatrix b b B i j = 0`. -/
theorem sandwich_eq_zero_iff (hE : IsPrimIdempotentOrdering A E) {b : Module.Basis (Fin n) K V}
    (hb : ∀ i : Fin n, b i ∈ LinearMap.range (E i)) (B : Module.End K V) (i j : Fin n) :
    E i * B * E j = 0 ↔ LinearMap.toMatrix b b B i j = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hij ↦ b.ext fun k ↦ ?_⟩
  · have hj := LinearMap.congr_fun h0 (b j)
    simp only [hE.sandwich_apply_basis hb B i j j, ↓reduceIte, LinearMap.zero_apply] at hj
    exact (smul_eq_zero.mp hj).resolve_right (b.ne_zero i)
  · rw [hE.sandwich_apply_basis hb B i j k, hij, zero_smul, ite_self, LinearMap.zero_apply]

lemma sandwich_self_eq_smul (hE : IsPrimIdempotentOrdering A E) {b : Module.Basis (Fin n) K V}
    (hb : ∀ i : Fin n, b i ∈ LinearMap.range (E i)) (B : Module.End K V) (i : Fin n) :
    E i * B * E i = LinearMap.toMatrix b b B i i • E i :=
  b.ext fun k ↦ by
    rw [hE.sandwich_apply_basis hb B i i k, LinearMap.smul_apply, hE.apply_adapted hb i k]
    split_ifs <;> simp

/-- The unique eigenvalue sequence `θ : Fin n → K` associated with `IsPrimIdempotentOrdering A E`
satisfying `A = ∑ i, θ i • E i`. -/
noncomputable def eigenvalueSeq (hE : IsPrimIdempotentOrdering A E) : Fin n → K :=
  hE.2.2.2.choose
lemma eigenvalueSeq_def (hE : IsPrimIdempotentOrdering A E) :
    hE.eigenvalueSeq = hE.2.2.2.choose := rfl
lemma injective_eigenvalueSeq (hE : IsPrimIdempotentOrdering A E) :
    Function.Injective hE.eigenvalueSeq := hE.2.2.2.choose_spec.1
lemma sum_eigenvalueSeq_smul (hE : IsPrimIdempotentOrdering A E) :
    ∑ i : Fin n, hE.eigenvalueSeq i • E i = A := hE.2.2.2.choose_spec.2.2.symm

/-- Left eigenrelation `A * E i = hE.eigenvalueSeq i • E i`. -/
theorem A_mul_eq (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    A * E i = hE.eigenvalueSeq i • E i := by
  conv_lhs => rw [← hE.sum_eigenvalueSeq_smul]
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [Algebra.smul_mul_assoc, hE.mul_of_ne hji, smul_zero]) (by simp)]
  rw [Algebra.smul_mul_assoc, hE.mul_self i]

/-- Right eigenrelation `E i * A = hE.eigenvalueSeq i • E i`. -/
theorem mul_A_eq (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    E i * A = hE.eigenvalueSeq i • E i := by
  conv_lhs => rw [← hE.sum_eigenvalueSeq_smul]
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [Algebra.mul_smul_comm, hE.mul_of_ne hji.symm, smul_zero]) (by simp)]
  rw [Algebra.mul_smul_comm, hE.mul_self i]

/-- Uniqueness of the eigenvalue sequence: any `θ : Fin n → K` with `A = ∑ i, θ i • E i` equals
`hE.eigenvalueSeq`. -/
theorem eq_eigenvalueSeq (hE : IsPrimIdempotentOrdering A E) {θ : Fin n → K}
    (hθ : A = ∑ i : Fin n, θ i • E i) : θ = hE.eigenvalueSeq := by
  funext i
  have hmul : A * E i = θ i • E i := by
    rw [hθ, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [Algebra.smul_mul_assoc, hE.mul_of_ne hji, smul_zero]) (by simp)]
    rw [Algebra.smul_mul_assoc, hE.mul_self i]
  rw [hE.A_mul_eq i] at hmul
  exact (smul_left_injective K (hE.ne_zero i) hmul).symm

/-- Existence and uniqueness of `θ : Fin n → K` satisfying `A = ∑ i, θ i • E i`. -/
theorem existsUnique_eigenvalueSeq (hE : IsPrimIdempotentOrdering A E) :
    ∃! θ : Fin n → K, A = ∑ i : Fin n, θ i • E i :=
  ⟨hE.eigenvalueSeq, hE.sum_eigenvalueSeq_smul.symm, fun _ hθ ↦ hE.eq_eigenvalueSeq hθ⟩

lemma apply_A_adapted (hE : IsPrimIdempotentOrdering A E) {v : Fin n → V}
    (hv : ∀ k : Fin n, v k ∈ LinearMap.range (E k)) (k : Fin n) :
    A (v k) = hE.eigenvalueSeq k • v k := by
  conv_lhs => rw [← hE.sum_eigenvalueSeq_smul]
  rw [LinearMap.sum_apply, Finset.sum_eq_single k (fun i _ hik ↦ by
    rw [LinearMap.smul_apply, hE.apply_of_mem_range_of_ne hik (hv k), smul_zero]) (by simp)]
  rw [LinearMap.smul_apply, hE.apply_of_mem_range (hv k)]

/-- Each `E i` equals the Lagrange primitive idempotent `primitiveIdempotent A hE.eigenvalueSeq i`.
-/
theorem eq_primitiveIdempotent (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    E i = primitiveIdempotent A hE.eigenvalueSeq i :=
  hE.someBasis.ext fun k ↦ by
    rw [hE.apply_adapted hE.someBasis_mem_range i k,
      primitiveIdempotent_apply_eigenbasis hE.injective_eigenvalueSeq
        (hE.apply_A_adapted hE.someBasis_mem_range) i k]

/-- For any `θ : Fin n → K` with `A = ∑ j, θ j • E j`, `E i = primitiveIdempotent A θ i`. -/
theorem eq_primitiveIdempotent_of_eq_sum (hE : IsPrimIdempotentOrdering A E) {θ : Fin n → K}
    (hθ : A = ∑ j : Fin n, θ j • E j) (i : Fin n) : E i = primitiveIdempotent A θ i := by
  rw [hE.eq_eigenvalueSeq hθ]; exact hE.eq_primitiveIdempotent i

/-- `LinearMap.range (E i)` equals the eigenspace `A.eigenspace (hE.eigenvalueSeq i)`. -/
theorem range_eq_eigenspace (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    LinearMap.range (E i) = A.eigenspace (hE.eigenvalueSeq i) :=
  hE.eq_primitiveIdempotent i ▸ range_primitiveIdempotent_eq_eigenspace hE.injective_eigenvalueSeq
    (hE.apply_A_adapted hE.someBasis_mem_range) i

/-- Every primitive idempotent `E i` in an ordering has trace `1`. -/
theorem trace_eq_one (hE : IsPrimIdempotentOrdering A E) (i : Fin n) :
    LinearMap.trace K V (E i) = 1 := by
  rw [LinearMap.trace_eq_matrix_trace K hE.someBasis (E i), Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
      hE.apply_of_mem_range (hE.someBasis_mem_range i), Module.Basis.repr_self,
      Finsupp.single_eq_same]
  · intro k _ hki
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
      hE.apply_of_mem_range_of_ne hki.symm (hE.someBasis_mem_range k), map_zero, zero_apply]
  · simp

lemma finiteDimensional (hE : IsPrimIdempotentOrdering A E) : FiniteDimensional K V :=
  Module.Finite.of_basis hE.someBasis

/-- Any space carrying `IsPrimIdempotentOrdering A E` (`E : Fin n → Module.End K V`) has dimension
`Module.finrank K V = n`. -/
theorem finrank_eq (hE : IsPrimIdempotentOrdering A E) : Module.finrank K V = n := by
  rw [Module.finrank_eq_card_basis hE.someBasis, Fintype.card_fin]

lemma toMatrix_eq_diagonal (hE : IsPrimIdempotentOrdering A E) {b : Module.Basis (Fin n) K V}
    (hb : ∀ i : Fin n, b i ∈ LinearMap.range (E i)) :
    LinearMap.toMatrix b b A = Matrix.diagonal hE.eigenvalueSeq := by
  ext i j
  rw [LinearMap.toMatrix_apply, hE.apply_A_adapted hb j, map_smul, b.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [Ne.symm hij]

lemma isDiag_toMatrix (hE : IsPrimIdempotentOrdering A E) {b : Module.Basis (Fin n) K V}
    (hb : ∀ i : Fin n, b i ∈ LinearMap.range (E i)) : (LinearMap.toMatrix b b A).IsDiag :=
  hE.toMatrix_eq_diagonal hb ▸ Matrix.isDiag_diagonal _

/-- Any endomorphism admitting a primitive idempotent ordering has simple spectrum. -/
theorem hasSimpleSpectrum [FiniteDimensional K V] (hE : IsPrimIdempotentOrdering A E) :
    A.HasSimpleSpectrum := by
  refine hasSimpleSpectrum_of_isDiag_injective hE.someBasis
    (hE.isDiag_toMatrix hE.someBasis_mem_range) ?_
  rw [hE.toMatrix_eq_diagonal hE.someBasis_mem_range]; simpa using hE.injective_eigenvalueSeq

/-- Reindexing `E` along a permutation `σ : Equiv.Perm (Fin n)` preserves
`IsPrimIdempotentOrdering`. -/
theorem comp_perm (hE : IsPrimIdempotentOrdering A E) (σ : Equiv.Perm (Fin n)) :
    IsPrimIdempotentOrdering A (E ∘ σ) := by
  refine ⟨fun i ↦ hE.ne_zero (σ i), fun i j ↦ ?_, Equiv.sum_comp σ E ▸ hE.sum_eq_one,
    ⟨hE.eigenvalueSeq ∘ σ, hE.injective_eigenvalueSeq.comp σ.injective,
      fun i ↦ hE.finrank_range_eq_one (σ i),
      hE.sum_eigenvalueSeq_smul.symm.trans
        (Equiv.sum_comp σ (fun i ↦ hE.eigenvalueSeq i • E i)).symm⟩⟩
  simp only [Function.comp_apply, hE.mul_eq_ite, σ.injective.eq_iff]
@[simp] lemma comp_perm_eigenvalueSeq (hE : IsPrimIdempotentOrdering A E) (σ : Equiv.Perm (Fin n)) :
    (hE.comp_perm σ).eigenvalueSeq = hE.eigenvalueSeq ∘ σ :=
  ((hE.comp_perm σ).eq_eigenvalueSeq (hE.sum_eigenvalueSeq_smul.symm.trans
    (Equiv.sum_comp σ (fun i ↦ hE.eigenvalueSeq i • E i)).symm)).symm

/-- Any two primitive idempotent orderings `E` and `E'` of `A` differ by a unique permutation
`σ : Equiv.Perm (Fin n)` satisfying `E' = E ∘ σ`. -/
theorem exists_equiv (hE : IsPrimIdempotentOrdering A E) (hE' : IsPrimIdempotentOrdering A E') :
    ∃! σ : Equiv.Perm (Fin n), E' = E ∘ σ := by
  have horth : ∀ i j : Fin n, hE.eigenvalueSeq i ≠ hE'.eigenvalueSeq j → E i * E' j = 0 := by
    intro i j hne
    have hsub : (hE.eigenvalueSeq i - hE'.eigenvalueSeq j) • (E i * E' j) = 0 := by
      rw [sub_smul, ← Algebra.smul_mul_assoc, ← hE.mul_A_eq i, ← Algebra.mul_smul_comm,
        ← hE'.A_mul_eq j, mul_assoc, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hex : ∀ j : Fin n, ∃ i : Fin n, hE.eigenvalueSeq i = hE'.eigenvalueSeq j := fun j ↦ by
    by_contra! hall
    have hsum : E' j = ∑ i : Fin n, E i * E' j := by rw [← Finset.sum_mul, hE.sum_eq_one, one_mul]
    rw [Finset.sum_eq_zero fun i _ ↦ horth i j (hall i)] at hsum; exact hE'.ne_zero j hsum
  choose f hf using hex
  have hf_inj : Function.Injective f := fun j₁ j₂ hfj ↦
    hE'.injective_eigenvalueSeq (by rw [← hf j₁, ← hf j₂, hfj])
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : E' = E ∘ σ := funext fun j ↦ by
    have hleft : E' j = E (σ j) * E' j := by
      calc E' j = (∑ i : Fin n, E i) * E' j := by rw [hE.sum_eq_one, one_mul]
        _ = ∑ i : Fin n, E i * E' j := Finset.sum_mul _ _ _
        _ = E (σ j) * E' j := Finset.sum_eq_single (σ j)
            (fun i _ hij ↦ horth i j (by rw [← hf j]; exact hE.injective_eigenvalueSeq.ne hij))
            (by simp)
    have hright : E (σ j) = E (σ j) * E' j := by
      calc E (σ j) = E (σ j) * ∑ k : Fin n, E' k := by rw [hE'.sum_eq_one, mul_one]
        _ = ∑ k : Fin n, E (σ j) * E' k := Finset.mul_sum _ _ _
        _ = E (σ j) * E' j := Finset.sum_eq_single j
            (fun k _ hkj ↦ horth (σ j) k (by
              rw [show hE.eigenvalueSeq (σ j) = hE'.eigenvalueSeq j from hf j]
              exact hE'.injective_eigenvalueSeq.ne hkj.symm)) (by simp)
    rw [Function.comp_apply, hleft, ← hright]
  refine ⟨σ, hσ, fun τ hτ ↦ Equiv.ext fun k ↦ ?_⟩
  exact hE.injective (by simpa [Function.comp_apply] using congr_fun (hτ.symm.trans hσ) k)

/-- Nondegenerate affine transformation `ξ • A + ζ • 1` (`ξ ≠ 0`) preserves
`IsPrimIdempotentOrdering` with the same idempotents `E`. -/
theorem affine (hE : IsPrimIdempotentOrdering A E) {ξ : K} (ζ : K) (hξ : ξ ≠ 0) :
    IsPrimIdempotentOrdering (ξ • A + algebraMap K (Module.End K V) ζ) E := by
  refine ⟨hE.ne_zero, hE.mul_eq_ite, hE.sum_eq_one,
    ⟨fun i ↦ ξ * hE.eigenvalueSeq i + ζ,
      fun i j hij ↦ hE.injective_eigenvalueSeq (mul_left_cancel₀ hξ (add_right_cancel hij)),
      hE.finrank_range_eq_one, ?_⟩⟩
  conv_lhs => rw [← hE.sum_eigenvalueSeq_smul, Algebra.algebraMap_eq_smul_one, ← hE.sum_eq_one]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, mul_smul]
@[simp] lemma affine_eigenvalueSeq (hE : IsPrimIdempotentOrdering A E) {ξ : K} (ζ : K) (hξ : ξ ≠ 0)
    (i : Fin n) : (hE.affine ζ hξ).eigenvalueSeq i = ξ * hE.eigenvalueSeq i + ζ := by
  have hsum : ξ • A + algebraMap K (Module.End K V) ζ =
      ∑ j : Fin n, (ξ * hE.eigenvalueSeq j + ζ) • E j := by
    conv_lhs => rw [← hE.sum_eigenvalueSeq_smul, Algebra.algebraMap_eq_smul_one, ← hE.sum_eq_one]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_smul, mul_smul]
  exact (congr_fun ((hE.affine ζ hξ).eq_eigenvalueSeq hsum) i).symm

/-- Transport of `IsPrimIdempotentOrdering` along any `K`-algebra equivalence
`σ : Module.End K V ≃ₐ[K] Module.End K V'`. -/
theorem map_algEquiv (hE : IsPrimIdempotentOrdering A E)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    IsPrimIdempotentOrdering (σ A) (σ ∘ E) := by
  refine ⟨fun i h0 ↦ hE.ne_zero i (σ.injective (by simpa using h0)), fun i j ↦ ?_,
    by simpa [Function.comp_apply, map_sum] using congrArg σ hE.sum_eq_one,
    ⟨hE.eigenvalueSeq, hE.injective_eigenvalueSeq, fun i ↦ ?_, ?_⟩⟩
  · simp only [Function.comp_apply, ← map_mul, hE.mul_eq_ite]; split_ifs <;> simp
  · have hFi_ne : σ (E i) ≠ 0 := fun h0 ↦ hE.ne_zero i (σ.injective (by simpa using h0))
    have hex_v : ∃ v₀ : V', v₀ ∈ LinearMap.range (σ (E i)) ∧ v₀ ≠ 0 := by
      by_contra! hall; exact hFi_ne (LinearMap.ext fun x ↦ hall (σ (E i) x) ⟨x, rfl⟩)
    rcases hex_v with ⟨v₀, hv₀_mem, hv₀_ne⟩
    have hidem : ∀ u ∈ LinearMap.range (σ (E i)), σ (E i) u = u := by
      rintro _ ⟨x, rfl⟩; change (σ (E i) * σ (E i)) x = σ (E i) x; rw [← map_mul, hE.mul_self]
    rw [_root_.finrank_eq_one_iff']
    refine ⟨⟨v₀, hv₀_mem⟩, fun h0 ↦ hv₀_ne (congrArg Subtype.val h0), ?_⟩
    rintro ⟨w, hw_mem⟩
    obtain ⟨T, _, hTv₀⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule K V') →ₗ[K] V') (by simp [hv₀_ne] : v₀ ∉ (⊥ : Submodule K V')) w
    let c : K := LinearMap.toMatrix hE.someBasis hE.someBasis (σ.symm T) i i
    have hslice : σ (E i) * T * σ (E i) = c • σ (E i) := by
      simpa [c, map_mul, map_smul] using
        congrArg σ (hE.sandwich_self_eq_smul hE.someBasis_mem_range (σ.symm T) i)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [mul_apply_eq_comp, hidem v₀ hv₀_mem, hTv₀, hidem w hw_mem] using
      (LinearMap.congr_fun hslice v₀).symm
  · conv_lhs => rw [← hE.sum_eigenvalueSeq_smul]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul σ _ _
@[simp] lemma map_algEquiv_eigenvalueSeq (hE : IsPrimIdempotentOrdering A E)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (hE.map_algEquiv σ).eigenvalueSeq = hE.eigenvalueSeq := by
  refine ((hE.map_algEquiv σ).eq_eigenvalueSeq ?_).symm
  conv_lhs => rw [← hE.sum_eigenvalueSeq_smul]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul σ _ _

end IsPrimIdempotentOrdering

/-- Characterization of `IsPrimIdempotentOrdering` via an ordered diagonalizing basis with
injective diagonal entries. -/
theorem isPrimIdempotentOrdering_iff_exists_basis {n : ℕ} {A : Module.End K V}
    {E : Fin n → Module.End K V} :
    IsPrimIdempotentOrdering A E ↔
      ∃ b : Module.Basis (Fin n) K V, (LinearMap.toMatrix b b A).IsDiag ∧
        Function.Injective (fun i ↦ LinearMap.toMatrix b b A i i) ∧
        ∀ i, E i = primitiveIdempotent A (fun j ↦ LinearMap.toMatrix b b A j j) i := by
  constructor
  · intro hE
    have hmat := hE.toMatrix_eq_diagonal hE.someBasis_mem_range
    have hfn : (fun j : Fin n ↦ LinearMap.toMatrix hE.someBasis hE.someBasis A j j) =
        hE.eigenvalueSeq := funext fun j ↦ by rw [hmat, Matrix.diagonal_apply_eq]
    exact ⟨hE.someBasis, hE.isDiag_toMatrix hE.someBasis_mem_range,
      hfn ▸ hE.injective_eigenvalueSeq, fun i ↦ hfn ▸ hE.eq_primitiveIdempotent i⟩
  · rintro ⟨b, hdiag, hinj, hE_eq⟩
    let θ : Fin n → K := fun j ↦ LinearMap.toMatrix b b A j j
    have hinj' : Function.Injective θ := hinj
    have hb : ∀ k : Fin n, A (b k) = θ k • b k := apply_basis_of_isDiag hdiag
    have hE_θ : E = primitiveIdempotent A θ := funext hE_eq
    rw [hE_θ]
    refine ⟨primitiveIdempotent_ne_zero hinj' hb,
      primitiveIdempotent_mul_primitiveIdempotent hinj' hb, sum_primitiveIdempotent hinj' hb,
      ⟨θ, hinj', fun i ↦ ?_, (sum_smul_primitiveIdempotent hinj' hb).symm⟩⟩
    rw [_root_.finrank_eq_one_iff']
    have hbi : b i ∈ LinearMap.range (primitiveIdempotent A θ i) :=
      ⟨b i, by rw [primitiveIdempotent_apply_eigenbasis hinj' hb]; simp⟩
    refine ⟨⟨b i, hbi⟩, fun h0 ↦ b.ne_zero i (congrArg Subtype.val h0), ?_⟩
    rintro ⟨w, u, rfl⟩
    refine ⟨b.repr u i, Subtype.ext ?_⟩
    change b.repr u i • b i = primitiveIdempotent A θ i u
    conv_rhs => rw [← b.sum_repr u]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, primitiveIdempotent_apply_eigenbasis hinj' hb]; simp
    · intro k _ hki; rw [map_smul, primitiveIdempotent_apply_eigenbasis hinj' hb]; simp [hki.symm]
    · simp

end PrimIdempotentOrdering

section StandardOrdering

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {d : ℕ} {A Astar : Module.End K V}
  {E E' : Fin (d + 1) → Module.End K V}

/-- `E : Fin (d + 1) → Module.End K V` is a *standard ordering* of the primitive idempotents of
`A` with respect to `Astar` when `IsPrimIdempotentOrdering A E` holds, `E i * Astar * E j = 0`
whenever `1 < |(i : ℤ) - (j : ℤ)|`, and `E i * Astar * E j ≠ 0` whenever `|(i : ℤ) - (j : ℤ)| = 1`.
-/
def IsStandardOrdering (A Astar : Module.End K V) (E : Fin (d + 1) → Module.End K V) : Prop :=
  IsPrimIdempotentOrdering A E ∧
    (∀ i j : Fin (d + 1), 1 < |(i : ℤ) - (j : ℤ)| → E i * Astar * E j = 0) ∧
    (∀ i j : Fin (d + 1), |(i : ℤ) - (j : ℤ)| = 1 → E i * Astar * E j ≠ 0)

lemma isStandardOrdering_def (A Astar : Module.End K V) (E : Fin (d + 1) → Module.End K V) :
    IsStandardOrdering A Astar E ↔ IsPrimIdempotentOrdering A E ∧
      (∀ i j : Fin (d + 1), 1 < |(i : ℤ) - (j : ℤ)| → E i * Astar * E j = 0) ∧
      (∀ i j : Fin (d + 1), |(i : ℤ) - (j : ℤ)| = 1 → E i * Astar * E j ≠ 0) := Iff.rfl
@[grind =] lemma isStandardOrdering_iff :
    IsStandardOrdering A Astar E ↔ IsPrimIdempotentOrdering A E ∧
      (∀ i j : Fin (d + 1), 1 < |(i : ℤ) - (j : ℤ)| → E i * Astar * E j = 0) ∧
      (∀ i j : Fin (d + 1), |(i : ℤ) - (j : ℤ)| = 1 → E i * Astar * E j ≠ 0) := Iff.rfl
lemma IsStandardOrdering.isPrimIdempotentOrdering (hE : IsStandardOrdering A Astar E) :
    IsPrimIdempotentOrdering A E := hE.1
lemma IsStandardOrdering.mul_eq_zero_of_dist_gt_one (hE : IsStandardOrdering A Astar E)
    {i j : Fin (d + 1)} (hij : 1 < |(i : ℤ) - (j : ℤ)|) : E i * Astar * E j = 0 := hE.2.1 i j hij
lemma IsStandardOrdering.mul_ne_zero_of_dist_eq_one (hE : IsStandardOrdering A Astar E)
    {i j : Fin (d + 1)} (hij : |(i : ℤ) - (j : ℤ)| = 1) : E i * Astar * E j ≠ 0 := hE.2.2 i j hij

/-- Every ordered basis `b` adapted to a standard ordering `E` of `(A, Astar)` is a Leonard basis
for `(A, Astar)`. -/
theorem IsStandardOrdering.isLeonardBasis_of_mem_range (hE : IsStandardOrdering A Astar E)
    {b : Module.Basis (Fin (d + 1)) K V} (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (E i)) :
    IsLeonardBasis A Astar b := by
  rw [isLeonardBasis_def, Matrix.isIrredTridiagonal_def, Matrix.isTridiagonal_iff]
  refine ⟨hE.1.isDiag_toMatrix hb, ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · apply (hE.1.sandwich_eq_zero_iff hb Astar i j).mp
    refine hE.mul_eq_zero_of_dist_gt_one ?_
    rcases hij with h1 | h2
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  · rw [Ne, ← hE.1.sandwich_eq_zero_iff hb Astar i j]
    exact hE.mul_ne_zero_of_dist_eq_one (by rw [abs_of_neg (by omega)]; omega)
  · rw [Ne, ← hE.1.sandwich_eq_zero_iff hb Astar i j]
    exact hE.mul_ne_zero_of_dist_eq_one (by rw [abs_of_nonneg (by omega)]; omega)

/-- `IsStandardOrdering A Astar E` holds if and only if `IsPrimIdempotentOrdering A E` holds and
there exists an `E`-adapted basis `b` satisfying `IsLeonardBasis A Astar b`. -/
theorem isStandardOrdering_iff_exists_isLeonardBasis :
    IsStandardOrdering A Astar E ↔ IsPrimIdempotentOrdering A E ∧
      ∃ b : Module.Basis (Fin (d + 1)) K V,
        (∀ i, b i ∈ LinearMap.range (E i)) ∧ IsLeonardBasis A Astar b := by
  refine and_congr_right fun hE ↦ ⟨fun h ↦ ⟨hE.someBasis, hE.someBasis_mem_range,
    IsStandardOrdering.isLeonardBasis_of_mem_range ⟨hE, h⟩ hE.someBasis_mem_range⟩, ?_⟩
  rintro ⟨b, hb, hLB⟩; rw [isLeonardBasis_def] at hLB
  refine ⟨fun i j hij ↦ (hE.sandwich_eq_zero_iff hb Astar i j).mpr
    (hLB.2.eq_zero_of_dist_gt_one hij), fun i j hij ↦ ?_⟩
  rw [Ne, hE.sandwich_eq_zero_iff hb Astar i j]; exact hLB.2.ne_zero_of_dist_eq_one hij

/-- `IsStandardOrdering A Astar E` holds if and only if `IsPrimIdempotentOrdering A E` holds and
every `E`-adapted basis `b` satisfies `IsLeonardBasis A Astar b`. -/
theorem isStandardOrdering_iff_forall_isLeonardBasis :
    IsStandardOrdering A Astar E ↔ IsPrimIdempotentOrdering A E ∧
      ∀ b : Module.Basis (Fin (d + 1)) K V,
        (∀ i, b i ∈ LinearMap.range (E i)) → IsLeonardBasis A Astar b := by
  rw [isStandardOrdering_iff_exists_isLeonardBasis]
  refine and_congr_right fun hE ↦ ⟨fun ⟨b, hb, hLB⟩ b' hb' ↦
    (isStandardOrdering_iff_exists_isLeonardBasis.mpr ⟨hE, b, hb, hLB⟩).isLeonardBasis_of_mem_range
      hb', fun h ↦ ⟨hE.someBasis, hE.someBasis_mem_range, h hE.someBasis hE.someBasis_mem_range⟩⟩

/-- Given Leonard bases `b` for `(A, Astar)` and `bstar` for `(Astar, A)`, `basisIdempotent A b`
is a standard ordering for `(A, Astar)`. -/
theorem isStandardOrdering_basisIdempotent {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar) :
    IsStandardOrdering A Astar (basisIdempotent A b) :=
  ⟨isPrimIdempotentOrdering_iff_exists_basis.mpr
      ⟨b, hb.1, injective_basisDiag_of_isLeonardBasis hb hbstar, fun _ ↦ rfl⟩,
    fun _ _ hij ↦ dual_basisIdempotent_mul_eq_zero_of_dist_gt_one hb hbstar hij,
    fun _ _ hij ↦ dual_basisIdempotent_mul_ne_zero_of_dist_eq_one hb hbstar hij⟩

private lemma abs_sub_rev (i j : Fin (d + 1)) :
    |((Fin.rev i : ℕ) : ℤ) - ((Fin.rev j : ℕ) : ℤ)| = |(i : ℤ) - (j : ℤ)| := by
  have h1 : ((Fin.rev i : ℕ) : ℤ) = (d + 1 : ℤ) - ((i : ℤ) + 1) := by rw [Fin.val_rev]; omega
  have h2 : ((Fin.rev j : ℕ) : ℤ) = (d + 1 : ℤ) - ((j : ℤ) + 1) := by rw [Fin.val_rev]; omega
  rw [show ((Fin.rev i : ℕ) : ℤ) - ((Fin.rev j : ℕ) : ℤ) = -((i : ℤ) - (j : ℤ)) by
    rw [h1, h2]; omega, abs_neg]

/-- Reversing indices via `Fin.rev` preserves `IsStandardOrdering`. -/
theorem IsStandardOrdering.rev (hE : IsStandardOrdering A Astar E) :
    IsStandardOrdering A Astar (E ∘ Fin.rev) :=
  ⟨hE.1.comp_perm Fin.revPerm,
    fun i j hij ↦ hE.mul_eq_zero_of_dist_gt_one (by rwa [abs_sub_rev]),
    fun i j hij ↦ hE.mul_ne_zero_of_dist_eq_one (by rwa [abs_sub_rev])⟩
@[simp] lemma isStandardOrdering_rev_iff :
    IsStandardOrdering A Astar (E ∘ Fin.rev) ↔ IsStandardOrdering A Astar E :=
  ⟨fun h ↦ by simpa only [show (E ∘ Fin.rev) ∘ Fin.rev = E from funext fun _ ↦ by simp] using h.rev,
    IsStandardOrdering.rev⟩

/-- Every Leonard pair `(A, Astar)` admits a standard ordering of the primitive idempotents of
`A` with respect to `Astar`. -/
theorem FormsLeonardPair.exists_isStandardOrdering (h : FormsLeonardPair A Astar) :
    ∃ (d' : ℕ) (E : Fin (d' + 1) → Module.End K V), IsStandardOrdering A Astar E := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp h with ⟨d', ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  exact ⟨d', basisIdempotent A b, isStandardOrdering_basisIdempotent hb hbstar⟩

/-- Every Leonard pair `(A, Astar)` on a space of dimension `Module.finrank K V = d + 1` admits a
standard ordering `E : Fin (d + 1) → Module.End K V`. -/
theorem FormsLeonardPair.exists_isStandardOrdering_of_finrank_eq
    (h : FormsLeonardPair A Astar) (hd : Module.finrank K V = d + 1) :
    ∃ E : Fin (d + 1) → Module.End K V, IsStandardOrdering A Astar E := by
  rcases h.exists_isStandardOrdering with ⟨d', E, hE⟩
  obtain rfl : d' = d := Nat.succ.inj (hE.1.finrank_eq.symm.trans hd); exact ⟨E, hE⟩

private lemma eq_refl_of_preserves_adj_of_apply_zero (τ : Equiv.Perm (Fin (d + 1)))
    (hadj : ∀ i j : Fin (d + 1),
      |((τ i : ℕ) : ℤ) - ((τ j : ℕ) : ℤ)| = 1 ↔ |(i : ℤ) - (j : ℤ)| = 1)
    (h0 : τ 0 = 0) : ∀ i : Fin (d + 1), τ i = i := by
  have hnat : ∀ k : ℕ, (hk : k < d + 1) → (τ ⟨k, hk⟩ : ℕ) = k := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; rcases k with _ | _ | k
      · exact congrArg Fin.val h0
      · have h1 : |((τ ⟨1, hk⟩ : ℕ) : ℤ) - ((τ 0 : ℕ) : ℤ)| = 1 := (hadj ⟨1, hk⟩ 0).mpr (by simp)
        rw [h0, Fin.val_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at h1
        exact_mod_cast h1
      · have hk1 : k + 1 < d + 1 := Nat.lt_of_succ_lt hk
        have hk0 : k < d + 1 := Nat.lt_of_succ_lt hk1
        have ih1 : (τ ⟨k + 1, hk1⟩ : ℕ) = k + 1 := ih (k + 1) (Nat.lt_succ_self _) hk1
        have ih0 : (τ ⟨k, hk0⟩ : ℕ) = k := ih k (Nat.lt_succ_of_le (Nat.le_succ k)) hk0
        have hstep : |((τ ⟨k + 1 + 1, hk⟩ : ℕ) : ℤ) - ((τ ⟨k + 1, hk1⟩ : ℕ) : ℤ)| = 1 :=
          (hadj ⟨k + 1 + 1, hk⟩ ⟨k + 1, hk1⟩).mpr (by rw [abs_eq zero_le_one]; dsimp only; omega)
        rw [ih1, abs_eq zero_le_one] at hstep
        have hne : (τ ⟨k + 1 + 1, hk⟩ : ℕ) ≠ (τ ⟨k, hk0⟩ : ℕ) :=
          Fin.val_ne_of_ne (τ.injective.ne (Fin.ne_of_val_ne (by change k + 1 + 1 ≠ k; omega)))
        omega
  intro ⟨k, hk⟩; exact Fin.ext (hnat k hk)

private lemma eq_refl_or_eq_rev_of_preserves_adj (σ : Equiv.Perm (Fin (d + 1)))
    (hadj : ∀ i j : Fin (d + 1),
      |((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ)| = 1 ↔ |(i : ℤ) - (j : ℤ)| = 1) :
    (∀ i : Fin (d + 1), σ i = i) ∨ (∀ i : Fin (d + 1), σ i = Fin.rev i) := by
  have h0d : σ 0 = 0 ∨ σ 0 = Fin.rev 0 := by
    by_contra! h; rcases h with ⟨hne0, hned⟩
    have hpos : 0 < (σ 0 : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)
    have hltd : (σ 0 : ℕ) < d := by
      have hned' : (σ 0 : ℕ) ≠ d := fun hd ↦ hned (Fin.ext (by simp [hd]))
      have := (σ 0).isLt; omega
    let y₁ : Fin (d + 1) := ⟨(σ 0 : ℕ) - 1, by omega⟩
    let y₂ : Fin (d + 1) := ⟨(σ 0 : ℕ) + 1, by omega⟩
    have hy₁ : |((σ.symm y₁ : ℕ) : ℤ) - (((0 : Fin (d + 1)) : ℕ) : ℤ)| = 1 := by
      rw [← hadj (σ.symm y₁) 0, σ.apply_symm_apply, abs_eq zero_le_one]; dsimp [y₁]; omega
    have hy₂ : |((σ.symm y₂ : ℕ) : ℤ) - (((0 : Fin (d + 1)) : ℕ) : ℤ)| = 1 := by
      rw [← hadj (σ.symm y₂) 0, σ.apply_symm_apply, abs_eq zero_le_one]; dsimp [y₂]; omega
    rw [Fin.val_zero, abs_eq zero_le_one] at hy₁ hy₂
    have hy_eq : (y₁ : ℕ) = (y₂ : ℕ) := congrArg Fin.val (σ.symm.injective (Fin.ext (by omega)))
    change (σ 0 : ℕ) - 1 = (σ 0 : ℕ) + 1 at hy_eq; omega
  rcases h0d with h0 | hd
  · exact Or.inl (eq_refl_of_preserves_adj_of_apply_zero σ hadj h0)
  · right
    let τ : Equiv.Perm (Fin (d + 1)) := σ.trans Fin.revPerm
    have hτ_adj : ∀ i j : Fin (d + 1),
        |((τ i : ℕ) : ℤ) - ((τ j : ℕ) : ℤ)| = 1 ↔ |(i : ℤ) - (j : ℤ)| = 1 := fun i j ↦ by
      change |((Fin.rev (σ i) : ℕ) : ℤ) - ((Fin.rev (σ j) : ℕ) : ℤ)| = 1 ↔ _
      rw [abs_sub_rev, hadj]
    have hτ0 : τ 0 = 0 := by change Fin.rev (σ 0) = 0; rw [hd, Fin.rev_rev]
    intro i
    have hrev : Fin.rev (σ i) = i := eq_refl_of_preserves_adj_of_apply_zero τ hτ_adj hτ0 i
    rw [← Fin.rev_rev (σ i), hrev]

private lemma ne_and_mul_ne_zero_iff_dist_eq_one (hE : IsStandardOrdering A Astar E)
    (i j : Fin (d + 1)) : i ≠ j ∧ E i * Astar * E j ≠ 0 ↔ |(i : ℤ) - (j : ℤ)| = 1 := by
  refine ⟨fun ⟨hne, hnz⟩ ↦ ?_, fun hij ↦ ⟨fun h ↦ by subst h; simp at hij,
    hE.mul_ne_zero_of_dist_eq_one hij⟩⟩
  have hle : |(i : ℤ) - (j : ℤ)| ≤ 1 := not_lt.mp fun hgt ↦ hnz (hE.mul_eq_zero_of_dist_gt_one hgt)
  have hne_nat : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne
  have hbounds := abs_le.mp hle; rw [abs_eq zero_le_one]; omega

/-- Uniqueness of standard orderings up to index reversal: any two standard orderings `E` and `E'`
of the primitive idempotents of `A` with respect to `Astar` satisfy `E' = E` or `E' = E ∘ Fin.rev`.
-/
theorem IsStandardOrdering.eq_or_eq_rev
    (hE : IsStandardOrdering A Astar E) (hE' : IsStandardOrdering A Astar E') :
    E' = E ∨ E' = E ∘ Fin.rev := by
  rcases hE.1.exists_equiv hE'.1 with ⟨σ, rfl, -⟩
  have hadj : ∀ i j : Fin (d + 1),
      |((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ)| = 1 ↔ |(i : ℤ) - (j : ℤ)| = 1 := fun i j ↦ by
    rw [← ne_and_mul_ne_zero_iff_dist_eq_one hE (σ i) (σ j),
      ← ne_and_mul_ne_zero_iff_dist_eq_one hE' i j, σ.injective.ne_iff]; rfl
  rcases eq_refl_or_eq_rev_of_preserves_adj σ hadj with hid | hrev
  · exact Or.inl (funext fun i ↦ by rw [Function.comp_apply, hid i])
  · exact Or.inr (funext fun i ↦ by rw [Function.comp_apply, Function.comp_apply, hrev i])

/-- Given `hE : IsStandardOrdering A Astar E`, `IsStandardOrdering A Astar E'` holds if and only
if `E' = E` or `E' = E ∘ Fin.rev`. -/
theorem IsStandardOrdering.iff_eq_or_eq_rev (hE : IsStandardOrdering A Astar E) :
    IsStandardOrdering A Astar E' ↔ E' = E ∨ E' = E ∘ Fin.rev :=
  ⟨hE.eq_or_eq_rev, fun h ↦ h.elim (fun h ↦ h ▸ hE) (fun h ↦ h ▸ hE.rev)⟩

/-- Nondegenerate affine transformations of `A` and `Astar` preserve `IsStandardOrdering`. -/
theorem IsStandardOrdering.affine (hE : IsStandardOrdering A Astar E)
    {ξ ξstar : K} (ζ ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsStandardOrdering (ξ • A + algebraMap K (Module.End K V) ζ)
      (ξstar • Astar + algebraMap K (Module.End K V) ζstar) E := by
  have hmul : ∀ {i j : Fin (d + 1)}, i ≠ j →
      E i * (ξstar • Astar + algebraMap K (Module.End K V) ζstar) * E j =
        ξstar • (E i * Astar * E j) := fun hij ↦ by
    rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      hE.1.mul_of_ne hij, smul_zero, add_zero]
  refine ⟨hE.1.affine ζ hξ, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hmul (by rintro rfl; simp at hij), hE.mul_eq_zero_of_dist_gt_one hij, smul_zero]
  · rw [hmul (by rintro rfl; simp at hij)]
    exact smul_ne_zero hξstar (hE.mul_ne_zero_of_dist_eq_one hij)

/-- Any `K`-algebra equivalence `σ : Module.End K V ≃ₐ[K] Module.End K V'` preserves
`IsStandardOrdering`. -/
theorem IsStandardOrdering.map_algEquiv (hE : IsStandardOrdering A Astar E)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    IsStandardOrdering (σ A) (σ Astar) (σ ∘ E) :=
  ⟨hE.1.map_algEquiv σ,
    fun i j hij ↦ by simp [Function.comp_apply, ← map_mul, hE.mul_eq_zero_of_dist_gt_one hij],
    fun i j hij h0 ↦ hE.mul_ne_zero_of_dist_eq_one hij
      (σ.injective (by simpa [Function.comp_apply, ← map_mul] using h0))⟩
end StandardOrdering

section UnbundledLeonardSys

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/-- Unbundled Leonard system predicate on `V` of diameter `d`: `E` is a standard ordering of the
primitive idempotents of `A` with respect to `Astar`, and `Estar` is a standard ordering of the
primitive idempotents of `Astar` with respect to `A`. -/
def IsLeonardSys (A : Module.End K V) (E : Fin (d + 1) → Module.End K V)
    (Astar : Module.End K V) (Estar : Fin (d + 1) → Module.End K V) : Prop :=
  IsStandardOrdering A Astar E ∧ IsStandardOrdering Astar A Estar

lemma isLeonardSys_def (A : Module.End K V) (E : Fin (d + 1) → Module.End K V)
    (Astar : Module.End K V) (Estar : Fin (d + 1) → Module.End K V) :
    IsLeonardSys A E Astar Estar ↔
      IsStandardOrdering A Astar E ∧ IsStandardOrdering Astar A Estar := Iff.rfl

@[grind =] lemma isLeonardSys_iff {A Astar : Module.End K V}
    {E Estar : Fin (d + 1) → Module.End K V} :
    IsLeonardSys A E Astar Estar ↔
      IsStandardOrdering A Astar E ∧ IsStandardOrdering Astar A Estar := Iff.rfl

/-- Five-clause characterization of a Leonard system: `A` and `Astar` have simple spectrum, `E`
and `Estar` are primitive idempotent orderings of `A` and `Astar`, and the tridiagonal
triple-product conditions hold for both `E i * Astar * E j` and `Estar i * A * Estar j`. -/
theorem isLeonardSys_iff_five_clauses [FiniteDimensional K V]
    {A Astar : Module.End K V} {E Estar : Fin (d + 1) → Module.End K V} :
    IsLeonardSys A E Astar Estar ↔
      (A.HasSimpleSpectrum ∧ Astar.HasSimpleSpectrum) ∧
        IsPrimIdempotentOrdering A E ∧ IsPrimIdempotentOrdering Astar Estar ∧
        (∀ i j : Fin (d + 1),
          (1 < |(i : ℤ) - (j : ℤ)| → E i * Astar * E j = 0) ∧
          (|(i : ℤ) - (j : ℤ)| = 1 → E i * Astar * E j ≠ 0)) ∧
        (∀ i j : Fin (d + 1),
          (1 < |(i : ℤ) - (j : ℤ)| → Estar i * A * Estar j = 0) ∧
          (|(i : ℤ) - (j : ℤ)| = 1 → Estar i * A * Estar j ≠ 0)) :=
  ⟨fun ⟨hE, hEstar⟩ ↦ ⟨⟨hE.1.hasSimpleSpectrum, hEstar.1.hasSimpleSpectrum⟩, hE.1, hEstar.1,
      fun i j ↦ ⟨hE.2.1 i j, hE.2.2 i j⟩, fun i j ↦ ⟨hEstar.2.1 i j, hEstar.2.2 i j⟩⟩,
    fun ⟨_, hE, hEstar, htrid, htridStar⟩ ↦
      ⟨⟨hE, fun i j h ↦ (htrid i j).1 h, fun i j h ↦ (htrid i j).2 h⟩,
        ⟨hEstar, fun i j h ↦ (htridStar i j).1 h, fun i j h ↦ (htridStar i j).2 h⟩⟩⟩

end UnbundledLeonardSys

/-- Bundled Leonard system $\Phi = (A; \{E_i\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$ of diameter `d`
on a `K`-vector space `V`. -/
@[ext]
structure LeonardSys (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  /-- The primary linear operator $A$ of the Leonard system. -/
  A : Module.End K V
  /-- The standard ordering $E$ of the primitive idempotents of $A$. -/
  E : Fin (d + 1) → Module.End K V
  /-- The dual linear operator $A^*$ of the Leonard system. -/
  Astar : Module.End K V
  /-- The standard ordering $E^*$ of the primitive idempotents of $A^*$. -/
  Estar : Fin (d + 1) → Module.End K V
  /-- Proof that $E$ is a standard ordering of the primitive idempotents of $A$. -/
  isStandardOrdering_E : IsStandardOrdering A Astar E
  /-- Proof that $E^*$ is a standard ordering of the primitive idempotents of $A^*$. -/
  isStandardOrdering_Estar : IsStandardOrdering Astar A Estar

section BundledLeonardSys

variable {K V V' V'' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V''] {d : ℕ}

namespace LeonardSys

/-- Construct a bundled `LeonardSys` from `IsLeonardSys`. -/
def ofIsLeonardSys {A Astar : Module.End K V} {E Estar : Fin (d + 1) → Module.End K V}
    (h : IsLeonardSys A E Astar Estar) : LeonardSys K V d := ⟨A, E, Astar, Estar, h.1, h.2⟩

lemma ofIsLeonardSys_def {A Astar : Module.End K V} {E Estar : Fin (d + 1) → Module.End K V}
    (h : IsLeonardSys A E Astar Estar) :
    ofIsLeonardSys h = ⟨A, E, Astar, Estar, h.1, h.2⟩ := rfl
@[simp] lemma ofIsLeonardSys_A {A Astar : Module.End K V} {E Estar : Fin (d + 1) → Module.End K V}
    (h : IsLeonardSys A E Astar Estar) : (ofIsLeonardSys h).A = A := rfl
@[simp] lemma ofIsLeonardSys_E {A Astar : Module.End K V} {E Estar : Fin (d + 1) → Module.End K V}
    (h : IsLeonardSys A E Astar Estar) : (ofIsLeonardSys h).E = E := rfl
@[simp] lemma ofIsLeonardSys_Astar {A Astar : Module.End K V}
    {E Estar : Fin (d + 1) → Module.End K V} (h : IsLeonardSys A E Astar Estar) :
    (ofIsLeonardSys h).Astar = Astar := rfl
@[simp] lemma ofIsLeonardSys_Estar {A Astar : Module.End K V}
    {E Estar : Fin (d + 1) → Module.End K V} (h : IsLeonardSys A E Astar Estar) :
    (ofIsLeonardSys h).Estar = Estar := rfl

section Projections
variable (Φ : LeonardSys K V d)
lemma isLeonardSys : IsLeonardSys Φ.A Φ.E Φ.Astar Φ.Estar :=
  ⟨Φ.isStandardOrdering_E, Φ.isStandardOrdering_Estar⟩
lemma finiteDimensional (Φ : LeonardSys K V d) : FiniteDimensional K V :=
  Φ.isStandardOrdering_E.1.finiteDimensional

/-- Any vector space carrying `LeonardSys K V d` has dimension `Module.finrank K V = d + 1`. -/
theorem finrank_eq (Φ : LeonardSys K V d) : Module.finrank K V = d + 1 :=
  Φ.isStandardOrdering_E.1.finrank_eq
lemma hasSimpleSpectrum_A [FiniteDimensional K V] : Φ.A.HasSimpleSpectrum :=
  Φ.isStandardOrdering_E.1.hasSimpleSpectrum
lemma hasSimpleSpectrum_Astar [FiniteDimensional K V] : Φ.Astar.HasSimpleSpectrum :=
  Φ.isStandardOrdering_Estar.1.hasSimpleSpectrum

/-- Primary eigenvalue sequence $\theta_0, \dots, \theta_d \in K$ of `Φ`. -/
noncomputable def theta : Fin (d + 1) → K := Φ.isStandardOrdering_E.1.eigenvalueSeq
/-- Dual eigenvalue sequence $\theta^*_0, \dots, \theta^*_d \in K$ of `Φ`. -/
noncomputable def thetaStar : Fin (d + 1) → K := Φ.isStandardOrdering_Estar.1.eigenvalueSeq

lemma theta_def : Φ.theta = Φ.isStandardOrdering_E.1.eigenvalueSeq := rfl
lemma thetaStar_def : Φ.thetaStar = Φ.isStandardOrdering_Estar.1.eigenvalueSeq := rfl
lemma injective_theta : Function.Injective Φ.theta :=
  Φ.isStandardOrdering_E.1.injective_eigenvalueSeq
lemma injective_thetaStar : Function.Injective Φ.thetaStar :=
  Φ.isStandardOrdering_Estar.1.injective_eigenvalueSeq
@[simp, grind =] lemma A_mul_E (i : Fin (d + 1)) : Φ.A * Φ.E i = Φ.theta i • Φ.E i :=
  Φ.isStandardOrdering_E.1.A_mul_eq i
@[simp, grind =] lemma E_mul_A (i : Fin (d + 1)) : Φ.E i * Φ.A = Φ.theta i • Φ.E i :=
  Φ.isStandardOrdering_E.1.mul_A_eq i
@[simp, grind =] lemma Astar_mul_Estar (i : Fin (d + 1)) :
    Φ.Astar * Φ.Estar i = Φ.thetaStar i • Φ.Estar i := Φ.isStandardOrdering_Estar.1.A_mul_eq i
@[simp, grind =] lemma Estar_mul_Astar (i : Fin (d + 1)) :
    Φ.Estar i * Φ.Astar = Φ.thetaStar i • Φ.Estar i := Φ.isStandardOrdering_Estar.1.mul_A_eq i
lemma sum_theta_smul_E : ∑ i : Fin (d + 1), Φ.theta i • Φ.E i = Φ.A :=
  Φ.isStandardOrdering_E.1.sum_eigenvalueSeq_smul
lemma sum_thetaStar_smul_Estar : ∑ i : Fin (d + 1), Φ.thetaStar i • Φ.Estar i = Φ.Astar :=
  Φ.isStandardOrdering_Estar.1.sum_eigenvalueSeq_smul
@[simp] lemma sum_E : ∑ i : Fin (d + 1), Φ.E i = 1 := Φ.isStandardOrdering_E.1.sum_eq_one
@[simp] lemma sum_Estar : ∑ i : Fin (d + 1), Φ.Estar i = 1 :=
  Φ.isStandardOrdering_Estar.1.sum_eq_one
lemma E_mul_E (i j : Fin (d + 1)) : Φ.E i * Φ.E j = if i = j then Φ.E i else 0 :=
  Φ.isStandardOrdering_E.1.mul_eq_ite i j
lemma Estar_mul_Estar (i j : Fin (d + 1)) :
    Φ.Estar i * Φ.Estar j = if i = j then Φ.Estar i else 0 :=
  Φ.isStandardOrdering_Estar.1.mul_eq_ite i j
lemma E_eq_primitiveIdempotent (i : Fin (d + 1)) : Φ.E i = primitiveIdempotent Φ.A Φ.theta i :=
  Φ.isStandardOrdering_E.1.eq_primitiveIdempotent i
lemma Estar_eq_primitiveIdempotent (i : Fin (d + 1)) :
    Φ.Estar i = primitiveIdempotent Φ.Astar Φ.thetaStar i :=
  Φ.isStandardOrdering_Estar.1.eq_primitiveIdempotent i
lemma trace_E (i : Fin (d + 1)) : LinearMap.trace K V (Φ.E i) = 1 :=
  Φ.isStandardOrdering_E.1.trace_eq_one i
lemma trace_Estar (i : Fin (d + 1)) : LinearMap.trace K V (Φ.Estar i) = 1 :=
  Φ.isStandardOrdering_Estar.1.trace_eq_one i
lemma range_E (i : Fin (d + 1)) : LinearMap.range (Φ.E i) = Φ.A.eigenspace (Φ.theta i) :=
  Φ.isStandardOrdering_E.1.range_eq_eigenspace i
lemma range_Estar (i : Fin (d + 1)) :
    LinearMap.range (Φ.Estar i) = Φ.Astar.eigenspace (Φ.thetaStar i) :=
  Φ.isStandardOrdering_Estar.1.range_eq_eigenspace i

/-- Underlying Leonard pair `(Φ.A, Φ.Astar)` of a Leonard system `Φ`. -/
theorem formsLeonardPair : FormsLeonardPair Φ.A Φ.Astar :=
  formsLeonardPair_iff_exists_isLeonardBasis.mpr
    ⟨d, ⟨Φ.isStandardOrdering_Estar.1.someBasis,
        Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
          Φ.isStandardOrdering_Estar.1.someBasis_mem_range⟩,
      ⟨Φ.isStandardOrdering_E.1.someBasis,
        Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
          Φ.isStandardOrdering_E.1.someBasis_mem_range⟩⟩

/-- Dual Leonard system $\Phi^* = (A^*; E^*; A; E)$. -/
def dual : LeonardSys K V d :=
  ⟨Φ.Astar, Φ.Estar, Φ.A, Φ.E, Φ.isStandardOrdering_Estar, Φ.isStandardOrdering_E⟩
lemma dual_def :
    Φ.dual = ⟨Φ.Astar, Φ.Estar, Φ.A, Φ.E, Φ.isStandardOrdering_Estar, Φ.isStandardOrdering_E⟩ := rfl
@[simp, grind =] lemma dual_A : Φ.dual.A = Φ.Astar := rfl
@[simp, grind =] lemma dual_E : Φ.dual.E = Φ.Estar := rfl
@[simp, grind =] lemma dual_Astar : Φ.dual.Astar = Φ.A := rfl
@[simp, grind =] lemma dual_Estar : Φ.dual.Estar = Φ.E := rfl
@[simp, grind =] lemma dual_theta : Φ.dual.theta = Φ.thetaStar := rfl
@[simp, grind =] lemma dual_thetaStar : Φ.dual.thetaStar = Φ.theta := rfl
@[simp, grind =] lemma dual_dual : Φ.dual.dual = Φ := rfl

/-- First inverted Leonard system $\Phi^\downarrow = (A; E; A^*; E^* \circ \mathrm{rev})$. -/
def down : LeonardSys K V d :=
  ⟨Φ.A, Φ.E, Φ.Astar, Φ.Estar ∘ Fin.rev, Φ.isStandardOrdering_E, Φ.isStandardOrdering_Estar.rev⟩
lemma down_def : Φ.down = ⟨Φ.A, Φ.E, Φ.Astar, Φ.Estar ∘ Fin.rev, Φ.isStandardOrdering_E,
    Φ.isStandardOrdering_Estar.rev⟩ := rfl
@[simp, grind =] lemma down_A : Φ.down.A = Φ.A := rfl
@[simp, grind =] lemma down_E : Φ.down.E = Φ.E := rfl
@[simp, grind =] lemma down_Astar : Φ.down.Astar = Φ.Astar := rfl
@[simp, grind =] lemma down_Estar : Φ.down.Estar = Φ.Estar ∘ Fin.rev := rfl
@[simp, grind =] lemma down_theta : Φ.down.theta = Φ.theta := rfl
@[simp, grind =] lemma down_thetaStar : Φ.down.thetaStar = Φ.thetaStar ∘ Fin.rev :=
  Φ.isStandardOrdering_Estar.1.comp_perm_eigenvalueSeq Fin.revPerm
@[simp, grind =] lemma down_down : Φ.down.down = Φ := by ext <;> simp

/-- Second inverted Leonard system $\Phi^\Downarrow = (A; E \circ \mathrm{rev}; A^*; E^*)$. -/
def ddown : LeonardSys K V d :=
  ⟨Φ.A, Φ.E ∘ Fin.rev, Φ.Astar, Φ.Estar, Φ.isStandardOrdering_E.rev, Φ.isStandardOrdering_Estar⟩
lemma ddown_def : Φ.ddown = ⟨Φ.A, Φ.E ∘ Fin.rev, Φ.Astar, Φ.Estar, Φ.isStandardOrdering_E.rev,
    Φ.isStandardOrdering_Estar⟩ := rfl
@[simp, grind =] lemma ddown_A : Φ.ddown.A = Φ.A := rfl
@[simp, grind =] lemma ddown_E : Φ.ddown.E = Φ.E ∘ Fin.rev := rfl
@[simp, grind =] lemma ddown_Astar : Φ.ddown.Astar = Φ.Astar := rfl
@[simp, grind =] lemma ddown_Estar : Φ.ddown.Estar = Φ.Estar := rfl
@[simp, grind =] lemma ddown_theta : Φ.ddown.theta = Φ.theta ∘ Fin.rev :=
  Φ.isStandardOrdering_E.1.comp_perm_eigenvalueSeq Fin.revPerm
@[simp, grind =] lemma ddown_thetaStar : Φ.ddown.thetaStar = Φ.thetaStar := rfl
@[simp, grind =] lemma ddown_ddown : Φ.ddown.ddown = Φ := by ext <;> simp
lemma down_ddown_comm : Φ.down.ddown = Φ.ddown.down := rfl
@[simp] lemma dual_down_dual : Φ.dual.down.dual = Φ.ddown := rfl

/-- Nondegenerate affine transformation
$(\xi A + \zeta I;\, E;\, \xi^* A^* + \zeta^* I;\, E^*)$ of a Leonard system `Φ`. -/
def affine (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) : LeonardSys K V d :=
  ⟨ξ • Φ.A + algebraMap K (Module.End K V) ζ, Φ.E,
    ξstar • Φ.Astar + algebraMap K (Module.End K V) ζstar, Φ.Estar,
    Φ.isStandardOrdering_E.affine ζ ζstar hξ hξstar,
    Φ.isStandardOrdering_Estar.affine ζstar ζ hξstar hξ⟩
lemma affine_def (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    Φ.affine ξ ζ ξstar ζstar hξ hξstar =
      ⟨ξ • Φ.A + algebraMap K (Module.End K V) ζ, Φ.E,
        ξstar • Φ.Astar + algebraMap K (Module.End K V) ζstar, Φ.Estar,
        Φ.isStandardOrdering_E.affine ζ ζstar hξ hξstar,
        Φ.isStandardOrdering_Estar.affine ζstar ζ hξstar hξ⟩ := rfl
@[simp, grind =] lemma affine_A (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).A = ξ • Φ.A + algebraMap K (Module.End K V) ζ := rfl
@[simp, grind =] lemma affine_E (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).E = Φ.E := rfl
@[simp, grind =] lemma affine_Astar (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).Astar =
      ξstar • Φ.Astar + algebraMap K (Module.End K V) ζstar := rfl
@[simp, grind =] lemma affine_Estar (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).Estar = Φ.Estar := rfl
@[simp, grind =] lemma affine_theta (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0)
    (i : Fin (d + 1)) : (Φ.affine ξ ζ ξstar ζstar hξ hξstar).theta i = ξ * Φ.theta i + ζ :=
  Φ.isStandardOrdering_E.1.affine_eigenvalueSeq ζ hξ i
@[simp, grind =] lemma affine_thetaStar (ξ ζ ξstar ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0)
    (i : Fin (d + 1)) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).thetaStar i = ξstar * Φ.thetaStar i + ζstar :=
  Φ.isStandardOrdering_Estar.1.affine_eigenvalueSeq ζstar hξstar i

/-- Transport a `LeonardSys` along `σ : Module.End K V ≃ₐ[K] Module.End K V'`. -/
def mapAlgEquiv (σ : Module.End K V ≃ₐ[K] Module.End K V') : LeonardSys K V' d :=
  ⟨σ Φ.A, σ ∘ Φ.E, σ Φ.Astar, σ ∘ Φ.Estar,
    Φ.isStandardOrdering_E.map_algEquiv σ, Φ.isStandardOrdering_Estar.map_algEquiv σ⟩
lemma mapAlgEquiv_def (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    Φ.mapAlgEquiv σ = ⟨σ Φ.A, σ ∘ Φ.E, σ Φ.Astar, σ ∘ Φ.Estar,
      Φ.isStandardOrdering_E.map_algEquiv σ, Φ.isStandardOrdering_Estar.map_algEquiv σ⟩ := rfl
@[simp, grind =] lemma mapAlgEquiv_A (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).A = σ Φ.A := rfl
@[simp, grind =] lemma mapAlgEquiv_E (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).E = σ ∘ Φ.E := rfl
@[simp, grind =] lemma mapAlgEquiv_Astar (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).Astar = σ Φ.Astar := rfl
@[simp, grind =] lemma mapAlgEquiv_Estar (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).Estar = σ ∘ Φ.Estar := rfl
@[simp, grind =] lemma mapAlgEquiv_theta (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).theta = Φ.theta := Φ.isStandardOrdering_E.1.map_algEquiv_eigenvalueSeq σ
@[simp, grind =] lemma mapAlgEquiv_thetaStar (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).thetaStar = Φ.thetaStar :=
  Φ.isStandardOrdering_Estar.1.map_algEquiv_eigenvalueSeq σ
end Projections

/-- Classification of Leonard systems associated with a fixed Leonard pair: if `Φ` and `Φ'` share
the same `(A, Astar)`, then `Φ'` is one of `Φ`, `Φ.down`, `Φ.ddown`, or `Φ.down.ddown`. -/
theorem eq_of_associated {Φ Φ' : LeonardSys K V d}
    (hA : Φ'.A = Φ.A) (hAstar : Φ'.Astar = Φ.Astar) :
    Φ' = Φ ∨ Φ' = Φ.down ∨ Φ' = Φ.ddown ∨ Φ' = Φ.down.ddown := by
  have hE' : IsStandardOrdering Φ.A Φ.Astar Φ'.E := by
    simpa only [hA, hAstar] using Φ'.isStandardOrdering_E
  have hEstar' : IsStandardOrdering Φ.Astar Φ.A Φ'.Estar := by
    simpa only [hA, hAstar] using Φ'.isStandardOrdering_Estar
  rcases Φ.isStandardOrdering_E.eq_or_eq_rev hE' with hE_eq | hE_rev <;>
    rcases Φ.isStandardOrdering_Estar.eq_or_eq_rev hEstar' with hEs_eq | hEs_rev
  · exact Or.inl (LeonardSys.ext hA hE_eq hAstar hEs_eq)
  · exact Or.inr (Or.inl (LeonardSys.ext hA hE_eq hAstar hEs_rev))
  · exact Or.inr (Or.inr (Or.inl (LeonardSys.ext hA hE_rev hAstar hEs_eq)))
  · exact Or.inr (Or.inr (Or.inr (LeonardSys.ext hA hE_rev hAstar hEs_rev)))
end LeonardSys

/-- Every Leonard pair `(A, Astar)` extends to a bundled `LeonardSys K V d'`. -/
theorem FormsLeonardPair.exists_leonardSys {A Astar : Module.End K V}
    (h : FormsLeonardPair A Astar) :
    ∃ (d' : ℕ) (Φ : LeonardSys K V d'), Φ.A = A ∧ Φ.Astar = Astar := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp h with ⟨d', ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  exact ⟨d', ⟨A, basisIdempotent A b, Astar, basisIdempotent Astar bstar,
    isStandardOrdering_basisIdempotent hb hbstar,
    isStandardOrdering_basisIdempotent hbstar hb⟩, rfl, rfl⟩

/-- Every Leonard pair `(A, Astar)` on a space of dimension `Module.finrank K V = d + 1` extends to
a bundled `LeonardSys K V d`. -/
theorem FormsLeonardPair.exists_leonardSys_of_finrank_eq {A Astar : Module.End K V}
    (h : FormsLeonardPair A Astar) (hd : Module.finrank K V = d + 1) :
    ∃ Φ : LeonardSys K V d, Φ.A = A ∧ Φ.Astar = Astar := by
  rcases h.exists_leonardSys with ⟨d', Φ, hA, hAstar⟩
  obtain rfl : d' = d := Nat.succ.inj (Φ.finrank_eq.symm.trans hd); exact ⟨Φ, hA, hAstar⟩

/-- Nondegenerate affine transformations preserve `FormsLeonardPair`. -/
theorem FormsLeonardPair.affine {A Astar : Module.End K V} (h : FormsLeonardPair A Astar)
    {ξ ξstar : K} (ζ ζstar : K) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    FormsLeonardPair (ξ • A + algebraMap K (Module.End K V) ζ)
      (ξstar • Astar + algebraMap K (Module.End K V) ζstar) := by
  rcases h.exists_leonardSys with ⟨_, Φ, rfl, rfl⟩
  exact (Φ.affine ξ ζ ξstar ζstar hξ hξstar).formsLeonardPair

private def conjUnitAlgEquiv (S : (Module.End K V)ˣ) : Module.End K V ≃ₐ[K] Module.End K V where
  toFun X := (S : Module.End K V) * X * (↑S⁻¹ : Module.End K V)
  invFun X := (↑S⁻¹ : Module.End K V) * X * (S : Module.End K V)
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by
    simp only [mul_assoc]; congr 1
    rw [← mul_assoc (↑S⁻¹ : Module.End K V), Units.inv_mul, one_mul]
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private lemma exists_unit_conj_end_of_basis (b : Module.Basis (Fin (d + 1)) K V)
    (σ : Module.End K V ≃ₐ[K] Module.End K V) :
    ∃ S : (Module.End K V)ˣ, ∀ X : Module.End K V,
      σ X = (S : Module.End K V) * X * (↑S⁻¹ : Module.End K V) := by
  let φ : Module.End K V ≃ₐ[K] Matrix (Fin (d + 1)) (Fin (d + 1)) K := LinearMap.toMatrixAlgEquiv b
  let e := φ.symm.trans (σ.trans φ)
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K e
  let S : (Module.End K V)ˣ := Units.map φ.symm.toRingEquiv.toMulEquiv.toMonoidHom u
  refine ⟨S, fun X ↦ ?_⟩
  have he : e (φ X) = φ (σ X) := by simp [e]
  have hS : (S : Module.End K V) = φ.symm (u : Matrix (Fin (d + 1)) (Fin (d + 1)) K) := rfl
  have hSinv : (↑S⁻¹ : Module.End K V) =
      φ.symm (↑u⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) K) := rfl
  simpa [map_mul, hS, hSinv] using congrArg φ.symm (he.symm.trans (hu (φ X)))

/-- Two pairs of endomorphisms `(A, Astar)` on `V` and `(B, Bstar)` on `V'` are *isomorphic* when
there exists a `K`-algebra isomorphism `σ : Module.End K V ≃ₐ[K] Module.End K V'` sending `A` to
`B` and `Astar` to `Bstar`. -/
def IsLeonardPairIso (A Astar : Module.End K V) (B Bstar : Module.End K V') : Prop :=
  ∃ σ : Module.End K V ≃ₐ[K] Module.End K V', σ A = B ∧ σ Astar = Bstar

lemma isLeonardPairIso_def (A Astar : Module.End K V) (B Bstar : Module.End K V') :
    IsLeonardPairIso A Astar B Bstar ↔
      ∃ σ : Module.End K V ≃ₐ[K] Module.End K V', σ A = B ∧ σ Astar = Bstar := Iff.rfl
@[grind =] lemma isLeonardPairIso_iff {A Astar : Module.End K V} {B Bstar : Module.End K V'} :
    IsLeonardPairIso A Astar B Bstar ↔
      ∃ σ : Module.End K V ≃ₐ[K] Module.End K V', σ A = B ∧ σ Astar = Bstar := Iff.rfl
lemma IsLeonardPairIso.refl (A Astar : Module.End K V) : IsLeonardPairIso A Astar A Astar :=
  ⟨AlgEquiv.refl, rfl, rfl⟩
lemma IsLeonardPairIso.symm {A Astar : Module.End K V} {B Bstar : Module.End K V'}
    (h : IsLeonardPairIso A Astar B Bstar) : IsLeonardPairIso B Bstar A Astar := by
  rcases h with ⟨σ, rfl, rfl⟩; exact ⟨σ.symm, σ.symm_apply_apply A, σ.symm_apply_apply Astar⟩
lemma IsLeonardPairIso.trans {A Astar : Module.End K V} {B Bstar : Module.End K V'}
    {C Cstar : Module.End K V''} (h₁ : IsLeonardPairIso A Astar B Bstar)
    (h₂ : IsLeonardPairIso B Bstar C Cstar) : IsLeonardPairIso A Astar C Cstar := by
  rcases h₁ with ⟨σ₁, rfl, rfl⟩; rcases h₂ with ⟨σ₂, rfl, rfl⟩; exact ⟨σ₁.trans σ₂, rfl, rfl⟩

/-- `FormsLeonardPair` is invariant under `IsLeonardPairIso`. -/
theorem FormsLeonardPair.of_isLeonardPairIso {A Astar : Module.End K V}
    {B Bstar : Module.End K V'} (h : FormsLeonardPair A Astar)
    (hiso : IsLeonardPairIso A Astar B Bstar) : FormsLeonardPair B Bstar := by
  rcases h.exists_leonardSys with ⟨_, Φ, rfl, rfl⟩; rcases hiso with ⟨σ, rfl, rfl⟩
  exact (Φ.mapAlgEquiv σ).formsLeonardPair

/-- Skolem–Noether characterization of self-isomorphic Leonard pairs on `V`: given a Leonard pair
`(A, Astar)` on `V`, `(B, Bstar)` is a Leonard pair on `V` isomorphic to `(A, Astar)` if and only
if there exists a unit `S : (Module.End K V)ˣ` conjugating `(A, Astar)` to `(B, Bstar)`. -/
theorem formsLeonardPair_and_isLeonardPairIso_iff_exists_unit_conj
    {A Astar B Bstar : Module.End K V} (hA : FormsLeonardPair A Astar) :
    FormsLeonardPair B Bstar ∧ IsLeonardPairIso A Astar B Bstar ↔
      ∃ S : (Module.End K V)ˣ,
        B = (S : Module.End K V) * A * (↑S⁻¹ : Module.End K V) ∧
          Bstar = (S : Module.End K V) * Astar * (↑S⁻¹ : Module.End K V) := by
  constructor
  · rintro ⟨_, σ, rfl, rfl⟩
    rcases hA with ⟨_, ⟨b, _⟩, _⟩
    obtain ⟨S, hS⟩ := exists_unit_conj_end_of_basis b σ; exact ⟨S, hS A, hS Astar⟩
  · rintro ⟨S, rfl, rfl⟩
    have hiso : IsLeonardPairIso A Astar ((S : Module.End K V) * A * (↑S⁻¹ : Module.End K V))
        ((S : Module.End K V) * Astar * (↑S⁻¹ : Module.End K V)) := ⟨conjUnitAlgEquiv S, rfl, rfl⟩
    exact ⟨hA.of_isLeonardPairIso hiso, hiso⟩

namespace LeonardSys

/-- Two Leonard systems `Φ : LeonardSys K V d` and `Φ' : LeonardSys K V' d` are *isomorphic* when
there exists a `K`-algebra isomorphism `σ : Module.End K V ≃ₐ[K] Module.End K V'` sending `Φ.A`,
`Φ.Astar`, `Φ.E i`, and `Φ.Estar i` to `Φ'.A`, `Φ'.Astar`, `Φ'.E i`, and `Φ'.Estar i`. -/
def IsIsomorphic (Φ : LeonardSys K V d) (Φ' : LeonardSys K V' d) : Prop :=
  ∃ σ : Module.End K V ≃ₐ[K] Module.End K V',
    σ Φ.A = Φ'.A ∧ σ Φ.Astar = Φ'.Astar ∧
      (∀ i, σ (Φ.E i) = Φ'.E i) ∧ (∀ i, σ (Φ.Estar i) = Φ'.Estar i)

lemma isIsomorphic_def (Φ : LeonardSys K V d) (Φ' : LeonardSys K V' d) :
    Φ.IsIsomorphic Φ' ↔ ∃ σ : Module.End K V ≃ₐ[K] Module.End K V',
      σ Φ.A = Φ'.A ∧ σ Φ.Astar = Φ'.Astar ∧
        (∀ i, σ (Φ.E i) = Φ'.E i) ∧ (∀ i, σ (Φ.Estar i) = Φ'.Estar i) := Iff.rfl
@[grind =] lemma isIsomorphic_iff {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d} :
    Φ.IsIsomorphic Φ' ↔ ∃ σ : Module.End K V ≃ₐ[K] Module.End K V',
      σ Φ.A = Φ'.A ∧ σ Φ.Astar = Φ'.Astar ∧
        (∀ i, σ (Φ.E i) = Φ'.E i) ∧ (∀ i, σ (Φ.Estar i) = Φ'.Estar i) := Iff.rfl

lemma isIsomorphic_iff_exists_mapAlgEquiv (Φ : LeonardSys K V d) (Φ' : LeonardSys K V' d) :
    Φ.IsIsomorphic Φ' ↔ ∃ σ : Module.End K V ≃ₐ[K] Module.End K V', Φ.mapAlgEquiv σ = Φ' := by
  rw [isIsomorphic_def]
  refine exists_congr fun σ ↦ ?_
  rw [LeonardSys.ext_iff, funext_iff, funext_iff]; simp [Function.comp_apply, and_left_comm]

lemma IsIsomorphic.refl (Φ : LeonardSys K V d) : Φ.IsIsomorphic Φ :=
  ⟨AlgEquiv.refl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma IsIsomorphic.symm {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.IsIsomorphic Φ := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  exact ⟨σ.symm, σ.symm_apply_apply _, σ.symm_apply_apply _,
    fun _ ↦ σ.symm_apply_apply _, fun _ ↦ σ.symm_apply_apply _⟩
lemma IsIsomorphic.trans {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    {Φ'' : LeonardSys K V'' d} (h₁ : Φ.IsIsomorphic Φ') (h₂ : Φ'.IsIsomorphic Φ'') :
    Φ.IsIsomorphic Φ'' := by
  rcases h₁ with ⟨σ₁, hA₁, hAs₁, hE₁, hEs₁⟩; rcases h₂ with ⟨σ₂, hA₂, hAs₂, hE₂, hEs₂⟩
  exact ⟨σ₁.trans σ₂, by simp [hA₁, hA₂], by simp [hAs₁, hAs₂],
    fun i ↦ by simp [hE₁ i, hE₂ i], fun i ↦ by simp [hEs₁ i, hEs₂ i]⟩
lemma IsIsomorphic.theta_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.theta = Φ.theta := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩; exact Φ.mapAlgEquiv_theta σ
lemma IsIsomorphic.thetaStar_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.thetaStar = Φ.thetaStar := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  exact Φ.mapAlgEquiv_thetaStar σ

/-- Skolem–Noether conjugation equivalence for Leonard systems on the same space `V`: `Φ` and `Φ'`
are isomorphic if and only if there exists a unit `S : (Module.End K V)ˣ` conjugating `Φ` to `Φ'`.
-/
theorem isIsomorphic_self_iff_exists_unit_conj (Φ Φ' : LeonardSys K V d) :
    Φ.IsIsomorphic Φ' ↔
      ∃ S : (Module.End K V)ˣ,
        Φ'.A = (S : Module.End K V) * Φ.A * (↑S⁻¹ : Module.End K V) ∧
          Φ'.Astar = (S : Module.End K V) * Φ.Astar * (↑S⁻¹ : Module.End K V) ∧
          (∀ i, Φ'.E i = (S : Module.End K V) * Φ.E i * (↑S⁻¹ : Module.End K V)) ∧
          (∀ i, Φ'.Estar i = (S : Module.End K V) * Φ.Estar i * (↑S⁻¹ : Module.End K V)) := by
  constructor
  · rintro ⟨σ, hA, hAs, hE, hEs⟩
    obtain ⟨S, hS⟩ := exists_unit_conj_end_of_basis Φ.isStandardOrdering_E.1.someBasis σ
    exact ⟨S, hA.symm.trans (hS Φ.A), hAs.symm.trans (hS Φ.Astar),
      fun i ↦ (hE i).symm.trans (hS (Φ.E i)), fun i ↦ (hEs i).symm.trans (hS (Φ.Estar i))⟩
  · rintro ⟨S, hA, hAs, hE, hEs⟩
    exact ⟨conjUnitAlgEquiv S, hA.symm, hAs.symm, fun i ↦ (hE i).symm, fun i ↦ (hEs i).symm⟩

end LeonardSys

/-- Diagonally scaled transpose `X ↦ D⁻¹ Xᵀ D` in an ordered basis `b` with nonzero weights `s`,
realized as an involutive `K`-algebra antiautomorphism `Module.End K V ≃ₐ[K] (Module.End K V)ᵐᵒᵖ`.
-/
noncomputable def scaledEndTranspose {n : ℕ} (b : Module.Basis (Fin n) K V) (s : Fin n → K)
    (hs : ∀ i : Fin n, s i ≠ 0) : Module.End K V ≃ₐ[K] (Module.End K V)ᵐᵒᵖ :=
  (LinearMap.toMatrixAlgEquiv b).trans
    ((Matrix.scaledTranspose s hs).trans (AlgEquiv.op (LinearMap.toMatrixAlgEquiv b).symm))
lemma scaledEndTranspose_def {n : ℕ} (b : Module.Basis (Fin n) K V) (s : Fin n → K)
    (hs : ∀ i : Fin n, s i ≠ 0) : scaledEndTranspose b s hs = (LinearMap.toMatrixAlgEquiv b).trans
      ((Matrix.scaledTranspose s hs).trans (AlgEquiv.op (LinearMap.toMatrixAlgEquiv b).symm)) := rfl
@[simp] lemma toMatrix_unop_scaledEndTranspose {n : ℕ} (b : Module.Basis (Fin n) K V)
    (s : Fin n → K) (hs : ∀ i : Fin n, s i ≠ 0) (X : Module.End K V) :
    LinearMap.toMatrix b b (scaledEndTranspose b s hs X).unop =
      Matrix.diagonal (fun i ↦ (s i)⁻¹) * (LinearMap.toMatrix b b X)ᵀ * Matrix.diagonal s :=
  (LinearMap.toMatrixAlgEquiv b).apply_symm_apply _
@[simp] lemma unop_scaledEndTranspose_unop {n : ℕ} (b : Module.Basis (Fin n) K V) (s : Fin n → K)
    (hs : ∀ i : Fin n, s i ≠ 0) (X : Module.End K V) :
    (scaledEndTranspose b s hs (scaledEndTranspose b s hs X).unop).unop = X := by
  apply (LinearMap.toMatrix b b).injective
  rw [toMatrix_unop_scaledEndTranspose, toMatrix_unop_scaledEndTranspose]
  exact congrArg MulOpposite.unop ((Matrix.scaledTranspose s hs).right_inv
    (MulOpposite.op (LinearMap.toMatrix b b X)))

private lemma unop_antiaut_aeval_of_eq (τ : Module.End K V ≃ₐ[K] (Module.End K V)ᵐᵒᵖ)
    {T : Module.End K V} (hT : (τ T).unop = T) (p : K[X]) :
    (τ (Polynomial.aeval T p)).unop = Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial m c =>
    have hpow : (τ (T ^ m)).unop = T ^ m := by
      induction m with
      | zero => simp
      | succ m ihm =>
        calc (τ (T ^ (m + 1))).unop = (τ (T ^ m * T)).unop := by rw [pow_succ]
          _ = T * T ^ m := by rw [map_mul, MulOpposite.unop_mul, hT, ihm]
          _ = T ^ (m + 1) := (pow_succ' T m).symm
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, MulOpposite.unop_smul, hpow]

namespace LeonardSys

/-- The operators `Φ.A` and `Φ.Astar` of a Leonard system generate the entire endomorphism algebra
`Module.End K V`. -/
theorem adjoin_A_Astar_eq_top (Φ : LeonardSys K V d) :
    Algebra.adjoin K ({Φ.A, Φ.Astar} : Set (Module.End K V)) = ⊤ := by
  let S := Algebra.adjoin K ({Φ.A, Φ.Astar} : Set (Module.End K V))
  have hE_ord := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  let b := hE_ord.someBasis
  have hb := hE_ord.someBasis_mem_range
  let unitEnd : Fin (d + 1) → Fin (d + 1) → Module.End K V :=
    fun i j ↦ b.constr K fun k ↦ if j = k then b i else 0
  have hunit_apply : ∀ i j k : Fin (d + 1), unitEnd i j (b k) = if j = k then b i else 0 :=
    fun i j k ↦ b.constr_basis K _ k
  have hunit_mul : ∀ i k j : Fin (d + 1), unitEnd i k * unitEnd k j = unitEnd i j := fun i k j ↦
    b.ext fun m ↦ by
      rw [mul_apply_eq_comp, hunit_apply k j m, hunit_apply i j m]
      split_ifs with hjm
      · subst hjm; simp only [hunit_apply, ↓reduceIte]
      · exact LinearMap.map_zero (unitEnd i k)
  have hAstar_mem : Φ.Astar ∈ S := Algebra.subset_adjoin (by simp)
  have hE_mem : ∀ i : Fin (d + 1), Φ.E i ∈ S := fun i ↦ by
    rw [Φ.E_eq_primitiveIdempotent i]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (by simp))
      (primitiveIdempotent_mem_adjoin Φ.A Φ.theta i)
  have hE_eq_unit : ∀ i : Fin (d + 1), Φ.E i = unitEnd i i := fun i ↦
    b.ext fun k ↦ by rw [hE_ord.apply_adapted hb i k, hunit_apply i i k]
  have hsand_eq : ∀ (X : Module.End K V) (i j : Fin (d + 1)),
      Φ.E i * X * Φ.E j = LinearMap.toMatrix b b X i j • unitEnd i j := fun X i j ↦
    b.ext fun k ↦ by
      rw [hE_ord.sandwich_apply_basis hb X i j k, LinearMap.smul_apply, hunit_apply i j k]
      split_ifs
      · rfl
      · rw [smul_zero]
  have hadj_mem : ∀ i j : Fin (d + 1), |(i : ℤ) - (j : ℤ)| = 1 → unitEnd i j ∈ S := fun i j hij ↦ by
    have hmul_mem : Φ.E i * Φ.Astar * Φ.E j ∈ S :=
      Subalgebra.mul_mem S (Subalgebra.mul_mem S (hE_mem i) hAstar_mem) (hE_mem j)
    rw [hsand_eq Φ.Astar i j] at hmul_mem
    have hc : LinearMap.toMatrix b b Φ.Astar i j ≠ 0 :=
      (Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range hb).2.ne_zero_of_dist_eq_one hij
    simpa [inv_smul_smul₀ hc] using Subalgebra.smul_mem S hmul_mem
      (LinearMap.toMatrix b b Φ.Astar i j)⁻¹
  have hunit_mem : ∀ (m : ℕ) (i j : Fin (d + 1)),
      Int.natAbs ((i : ℤ) - (j : ℤ)) = m → unitEnd i j ∈ S := fun m ↦ by
    induction m with
    | zero =>
      intro i j hij; obtain rfl : i = j := Fin.ext (by omega)
      rw [← hE_eq_unit i]; exact hE_mem i
    | succ r ih =>
      intro i j hij
      rcases lt_or_gt_of_ne (show (i : ℕ) ≠ (j : ℕ) by omega) with hlt | hgt
      · let k : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
        rw [← hunit_mul i k j]
        exact Subalgebra.mul_mem S (ih i k (by dsimp [k]; omega))
          (hadj_mem k j (by rw [abs_eq zero_le_one]; dsimp [k]; omega))
      · let k : Fin (d + 1) := ⟨(j : ℕ) + 1, by omega⟩
        rw [← hunit_mul i k j]
        exact Subalgebra.mul_mem S (ih i k (by dsimp [k]; omega))
          (hadj_mem k j (by rw [abs_eq zero_le_one]; dsimp [k]; omega))
  rw [eq_top_iff]; intro X _
  have hX : X = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Φ.E i * X * Φ.E j := by
    calc X = (∑ i : Fin (d + 1), Φ.E i) * X * (∑ j : Fin (d + 1), Φ.E j) := by
          rw [Φ.sum_E, one_mul, mul_one]
      _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Φ.E i * X * Φ.E j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hX]
  refine Subalgebra.sum_mem S fun i _ ↦ Subalgebra.sum_mem S fun j _ ↦ ?_
  rw [hsand_eq X i j]; exact Subalgebra.smul_mem S (hunit_mem _ i j rfl) _

/-- The canonical involutive `K`-algebra antiautomorphism `†` of `Module.End K V` associated with
a Leonard system `Φ`, fixing `Φ.A`, `Φ.Astar`, `Φ.E i`, and `Φ.Estar i`. -/
noncomputable def dagger (Φ : LeonardSys K V d) : Module.End K V ≃ₐ[K] (Module.End K V)ᵐᵒᵖ :=
  let hE := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  scaledEndTranspose hE.someBasis
    (LinearMap.toMatrix hE.someBasis hE.someBasis Φ.Astar).tridiagSymmDiag
    (Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
      hE.someBasis_mem_range).2.tridiagSymmDiag_ne_zero

lemma dagger_def (Φ : LeonardSys K V d) :
    Φ.dagger =
      let hE := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
      scaledEndTranspose hE.someBasis
        (LinearMap.toMatrix hE.someBasis hE.someBasis Φ.Astar).tridiagSymmDiag
        (Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
          hE.someBasis_mem_range).2.tridiagSymmDiag_ne_zero := rfl
@[simp, grind =] theorem dagger_A (Φ : LeonardSys K V d) : (Φ.dagger Φ.A).unop = Φ.A := by
  have hE_ord := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  let b := hE_ord.someBasis
  have hb := hE_ord.someBasis_mem_range
  have hs := (Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range hb).2.tridiagSymmDiag_ne_zero
  apply (LinearMap.toMatrix b b).injective
  rw [dagger_def, toMatrix_unop_scaledEndTranspose, hE_ord.toMatrix_eq_diagonal hb,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  calc _ = hE_ord.eigenvalueSeq i * (((LinearMap.toMatrix b b Φ.Astar).tridiagSymmDiag i)⁻¹ *
          (LinearMap.toMatrix b b Φ.Astar).tridiagSymmDiag i) := by ring
    _ = hE_ord.eigenvalueSeq i := by rw [inv_mul_cancel₀ (hs i), mul_one]
@[simp, grind =] theorem dagger_Astar (Φ : LeonardSys K V d) :
    (Φ.dagger Φ.Astar).unop = Φ.Astar := by
  have hE_ord := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  apply (LinearMap.toMatrix hE_ord.someBasis hE_ord.someBasis).injective
  rw [dagger_def, toMatrix_unop_scaledEndTranspose]
  exact (Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
    hE_ord.someBasis_mem_range).2.diagonal_inv_mul_transpose_mul_diagonal
@[simp, grind =] theorem dagger_E (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    (Φ.dagger (Φ.E i)).unop = Φ.E i :=
  Φ.E_eq_primitiveIdempotent i ▸ unop_antiaut_aeval_of_eq Φ.dagger Φ.dagger_A _
@[simp, grind =] theorem dagger_Estar (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    (Φ.dagger (Φ.Estar i)).unop = Φ.Estar i :=
  Φ.Estar_eq_primitiveIdempotent i ▸ unop_antiaut_aeval_of_eq Φ.dagger Φ.dagger_Astar _
@[simp, grind =] theorem dagger_unop_dagger (Φ : LeonardSys K V d) (X : Module.End K V) :
    (Φ.dagger (Φ.dagger X).unop).unop = X := by rw [dagger_def, unop_scaledEndTranspose_unop]

/-- Uniqueness of the canonical antiautomorphism: any `K`-algebra antiautomorphism fixing `Φ.A`
and `Φ.Astar` equals `Φ.dagger`. -/
theorem dagger_unique (Φ : LeonardSys K V d) {τ : Module.End K V ≃ₐ[K] (Module.End K V)ᵐᵒᵖ}
    (hA : (τ Φ.A).unop = Φ.A) (hAstar : (τ Φ.Astar).unop = Φ.Astar) : τ = Φ.dagger := by
  have htop : AlgHom.equalizer τ.toAlgHom Φ.dagger.toAlgHom = ⊤ := by
    rw [eq_top_iff, ← Φ.adjoin_A_Astar_eq_top, Algebra.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact MulOpposite.unop_injective (hA.trans Φ.dagger_A.symm)
    · exact MulOpposite.unop_injective (hAstar.trans Φ.dagger_Astar.symm)
  exact AlgEquiv.ext fun X ↦ show X ∈ AlgHom.equalizer τ.toAlgHom Φ.dagger.toAlgHom by
    rw [htop]; trivial

/-- Existence and uniqueness of a `K`-algebra antiautomorphism of `Module.End K V` fixing `Φ.A`
and `Φ.Astar`. -/
theorem existsUnique_dagger (Φ : LeonardSys K V d) :
    ∃! τ : Module.End K V ≃ₐ[K] (Module.End K V)ᵐᵒᵖ,
      (τ Φ.A).unop = Φ.A ∧ (τ Φ.Astar).unop = Φ.Astar :=
  ⟨Φ.dagger, ⟨Φ.dagger_A, Φ.dagger_Astar⟩, fun _ ⟨hA, hAs⟩ ↦ Φ.dagger_unique hA hAs⟩
@[simp] lemma dual_dagger (Φ : LeonardSys K V d) : Φ.dual.dagger = Φ.dagger :=
  Φ.dagger_unique Φ.dual.dagger_Astar Φ.dual.dagger_A
@[simp] lemma down_dagger (Φ : LeonardSys K V d) : Φ.down.dagger = Φ.dagger :=
  Φ.dagger_unique Φ.down.dagger_A Φ.down.dagger_Astar
@[simp] lemma ddown_dagger (Φ : LeonardSys K V d) : Φ.ddown.dagger = Φ.dagger :=
  Φ.dagger_unique Φ.ddown.dagger_A Φ.ddown.dagger_Astar

end LeonardSys
end BundledLeonardSys

section Witnesses
/-- Positive non-vacuity witness on `Fin 2 → ℚ` for `Module.End.IsPrimIdempotentOrdering`. -/
theorem exists_isPrimIdempotentOrdering_fin_two :
    ∃ (A : Module.End ℚ (Fin 2 → ℚ)) (E : Fin 2 → Module.End ℚ (Fin 2 → ℚ)),
      IsPrimIdempotentOrdering A E := by
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let A : Module.End ℚ (Fin 2 → ℚ) := Matrix.mulVecLin (Matrix.diagonal ![1, -1])
  have hdiag : (LinearMap.toMatrix b b A).IsDiag := by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
    exact Matrix.isDiag_diagonal _
  have hinj : Function.Injective (fun i : Fin 2 ↦ LinearMap.toMatrix b b A i i) := fun i j hij ↦ by
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  exact ⟨A, primitiveIdempotent A (fun j ↦ LinearMap.toMatrix b b A j j),
    isPrimIdempotentOrdering_iff_exists_basis.mpr ⟨b, hdiag, hinj, fun _ ↦ rfl⟩⟩

/-- Negative non-tautology witness on `Fin 2 → ℚ` for `Module.End.IsPrimIdempotentOrdering`. -/
theorem exists_not_isPrimIdempotentOrdering_fin_two :
    ∃ (A : Module.End ℚ (Fin 2 → ℚ)) (E : Fin 2 → Module.End ℚ (Fin 2 → ℚ)),
      ¬ IsPrimIdempotentOrdering A E := ⟨1, fun _ ↦ 0, fun h ↦ h.ne_zero 0 rfl⟩

/-- Negative non-tautology witness on `Fin 2 → ℚ` showing `IsPrimIdempotentOrdering A E` does not
imply `IsStandardOrdering A Astar E` (and hence `¬ IsLeonardSys A E A E`). -/
theorem exists_isPrimIdempotentOrdering_and_not_isStandardOrdering_fin_two :
    ∃ (A : Module.End ℚ (Fin 2 → ℚ)) (E : Fin 2 → Module.End ℚ (Fin 2 → ℚ)),
      IsPrimIdempotentOrdering A E ∧ ¬ IsStandardOrdering A A E ∧ ¬ IsLeonardSys A E A E := by
  obtain ⟨A, E, hE⟩ := exists_isPrimIdempotentOrdering_fin_two
  have hnot : ¬ IsStandardOrdering A A E := fun hstd ↦
    hstd.mul_ne_zero_of_dist_eq_one (i := 0) (j := 1) (by decide)
      (by rw [hE.mul_A_eq 0, Algebra.smul_mul_assoc, hE.mul_of_ne (by decide), smul_zero])
  exact ⟨A, E, hE, hnot, fun hLS ↦ hnot hLS.1⟩

/-- Concrete positive non-vacuity witness showing `LeonardSys ℚ (Fin 2 → ℚ) 1` is inhabited. -/
theorem nonempty_leonardSys_fin_two : Nonempty (LeonardSys ℚ (Fin 2 → ℚ) 1) := by
  let b₀ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, -1]
  let Mstar : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℚ)) (fun _ ↦ 0) (fun _ ↦ 1) 2
  let eP : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![v 0 + v 1, v 0 - v 1]
      invFun := fun v ↦ ![(v 0 + v 1) / 2, (v 0 - v 1) / 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let b₁ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.map eP
  have hLP : FormsLeonardPair M.mulVecLin Mstar.mulVecLin := by
    refine ⟨1, ⟨b₁, ?_, ?_⟩, ⟨b₀, ?_, ?_⟩⟩
    · have hval : LinearMap.toMatrix b₁ b₁ M.mulVecLin = Mstar := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [b₁, b₀, eP, M, Mstar, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]
      rw [hval, Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
      exact ⟨fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
    · have hval : LinearMap.toMatrix b₁ b₁ Mstar.mulVecLin = M := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [b₁, b₀, eP, M, Mstar, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]; norm_num
      rw [hval]; exact Matrix.isDiag_diagonal _
    · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
        Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
      exact ⟨fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
    · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
      exact Matrix.isDiag_diagonal _
  obtain ⟨Φ, -, -⟩ := hLP.exists_leonardSys_of_finrank_eq (d := 1) (by simp); exact ⟨Φ⟩
end Witnesses
end Module.End
