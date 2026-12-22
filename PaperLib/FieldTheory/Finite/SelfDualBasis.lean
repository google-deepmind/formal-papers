/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Self-Dual Bases of Finite Field Extensions and the Seroussi–Lempel Theorem

This module develops self-dual bases for field extensions and proves the Seroussi–Lempel
characterization of their existence over finite fields, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Self-dual bases (`Module.Basis.IsSelfDual`)**: an $F$-basis $b = (b_0, \dots, b_{m-1})$ of a
   field extension $E / F$ is self-dual when its trace Gram matrix `Algebra.traceMatrix F b` equals
   the identity matrix $I_m$, i.e., $\mathrm{Tr}_{E/F}(b_i b_j) = \delta_{i,j}$. Self-duality is
   preserved under basis reindexing, and with respect to a self-dual basis the field trace pairing
   $\mathrm{Tr}_{E/F}(xy)$ agrees with the standard dot product of coordinate vectors
   `b.equivFun x ⬝ᵥ b.equivFun y`.
2. **Seroussi–Lempel existence theorem (`FiniteField.exists_isSelfDualBasis_iff`)**: a finite
   field extension $E / F$ admits a self-dual $F$-basis if and only if either $|F|$ is even or both
   $|F|$ and $[E : F]$ are odd. The proof analyzes the Frobenius action on the discriminant
   $\Delta = \det(\sigma_j(v_i))$ in an algebraic closure of $E$, constructs orthonormal bases in
   characteristic $2$ by induction on non-alternating subspaces (handling isotropic orthogonal
   complements via rank-$3$ frame rotations), and normalizes diagonalized trace forms in odd
   characteristic using two-square representations over $\mathbb{F}_q$.
3. **Concrete separation witnesses**: $\mathbb{F}_9 / \mathbb{F}_3$ ($q = 3$ odd, $m = 2$ even)
   admits no self-dual basis, while $\mathbb{F}_4 / \mathbb{F}_2$ ($q = 2$ even) admits a self-dual
   basis.

## Main definitions

* `Module.Basis.IsSelfDual`: predicate asserting `Algebra.traceMatrix F b = 1` for an $F$-basis
  `b : Module.Basis (Fin m) F E`.

## Main results

* `Module.Basis.isSelfDual_iff`: unfolding equivalence
  `b.IsSelfDual F ↔ Algebra.traceMatrix F b = 1`.
* `Module.Basis.IsSelfDual.reindex`: invariance of self-duality under `Module.Basis.reindex`.
* `Module.Basis.IsSelfDual.trace_mul_eq_dotProduct`: trace-to-dot-product identity
  `Algebra.trace F E (x * y) = b.equivFun x ⬝ᵥ b.equivFun y`.
* `FiniteField.exists_isSelfDualBasis_iff`: Seroussi–Lempel (1980) necessary and sufficient
  condition for existence of a self-dual basis of a finite field extension $E / F$.
* `FiniteField.not_exists_isSelfDualBasis_zmod3_gf9`: nonexistence witness over $\mathbb{F}_3$
  for $\mathrm{GaloisField}\,3\,2$.
* `FiniteField.exists_isSelfDualBasis_zmod2_gf4`: existence witness over $\mathbb{F}_2$
  for $\mathrm{GaloisField}\,2\,2$.

## References

* G. Seroussi and A. Lempel, *Factorization of Symmetric Matrices and Trace-Orthogonal Bases in
  Finite Fields*, SIAM J. Comput. **9** (1980), no. 4, 758–767, doi:10.1137/0209059.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, doi:10.1017/cbo9780511525926.
* Maryam Bajalan, Peter Boyvalenkov, Ferruh Özbudak, *Some structural properties of mixed
  orthogonal arrays and their irredundancy*, arXiv:2603.18568 (2026) (source licensed under CC
  BY 4.0).

## Tags

finite field, self-dual basis, trace matrix, Seroussi-Lempel theorem
-/

public section

open Finset Matrix Submodule

namespace Module.Basis

/-- An `F`-basis `b : Module.Basis (Fin m) F E` is self-dual if its trace Gram matrix is the
identity matrix, i.e., `Algebra.trace F E (b i * b j) = δ_{i,j}`. -/
def IsSelfDual (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) : Prop :=
  Algebra.traceMatrix F b = 1

/-- Unfolding equivalence for `Module.Basis.IsSelfDual`. -/
@[simp]
theorem isSelfDual_iff (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) :
    b.IsSelfDual F ↔ Algebra.traceMatrix F b = 1 :=
  Iff.rfl

/-- Reindexing a self-dual basis along an index equivalence preserves self-duality. -/
theorem IsSelfDual.reindex {F E : Type*} [Field F] [Field E] [Algebra F E] {m k : ℕ}
    {b : Module.Basis (Fin m) F E} (hb : b.IsSelfDual F) (e : Fin m ≃ Fin k) :
    (b.reindex e).IsSelfDual F := by
  rw [isSelfDual_iff, Algebra.traceMatrix_reindex, hb]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

/-- With respect to a self-dual basis `b`, the field trace of a product equals the standard
dot product of coordinate vectors: `Algebra.trace F E (x * y) = b.equivFun x ⬝ᵥ b.equivFun y`. -/
theorem IsSelfDual.trace_mul_eq_dotProduct {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {b : Module.Basis (Fin m) F E} (hb : b.IsSelfDual F) (x y : E) :
    Algebra.trace F E (x * y) = b.equivFun x ⬝ᵥ b.equivFun y := by
  have hx : x = ∑ i : Fin m, b.equivFun x i • b i := (b.sum_repr x).symm
  have hgram : Algebra.trace F E (x * y) =
      b.equivFun x ⬝ᵥ (Algebra.traceMatrix F b *ᵥ b.equivFun y) := by
    calc
      Algebra.trace F E (x * y)
        = Algebra.trace F E ((∑ i : Fin m, b.equivFun x i • b i) * y) := by
            conv_lhs => rw [hx]
      _ = ∑ i : Fin m, b.equivFun x i * Algebra.trace F E (b i * y) := by
            rw [Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_mul_assoc, map_smul, smul_eq_mul]
      _ = ∑ i : Fin m, b.equivFun x i * Algebra.trace F E (y * b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm (b i) y]
      _ = ∑ i : Fin m, b.equivFun x i * (Algebra.traceMatrix F b *ᵥ b.equivFun y) i := by
            rw [Algebra.traceMatrix_of_basis_mulVec]
      _ = b.equivFun x ⬝ᵥ (Algebra.traceMatrix F b *ᵥ b.equivFun y) := rfl
  rw [hgram, hb, Matrix.one_mulVec]

end Module.Basis

namespace FiniteField

section SeroussiLempel

private lemma linearIndependent_of_bilin_ortho {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k : ℕ} (B : LinearMap.BilinForm F V) {vec : Fin k → V} {d : Fin k → F}
    (hortho : ∀ i j, B (vec i) (vec j) = if i = j then d i else 0)
    (hd : ∀ i, d i ≠ 0) :
    LinearIndependent F vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hgi := congrArg (B (vec i)) hg
  rw [map_zero, map_sum] at hgi
  simp only [LinearMap.BilinForm.smul_right, hortho] at hgi
  rw [Finset.sum_eq_single i] at hgi
  · simp only [↓reduceIte] at hgi
    exact (mul_eq_zero.mp hgi).resolve_right (hd i)
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma ringChar_ne_two_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have _ : CharP F 2 := h2 ▸ ringChar.charP F
  obtain ⟨r, _, hq⟩ := FiniteField.card F 2
  rw [hq] at hq_odd
  exact (Nat.not_even_iff_odd.mpr hq_odd) (Even.pow_of_ne_zero even_two r.ne_zero)

private lemma exists_frobAlgHom (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] :
    ∃ φ : E ≃ₐ[F] E, (∀ x : E, φ x = x ^ Fintype.card F) ∧
      (∀ k : ℕ, (φ ^ k) = 1 ↔ Module.finrank F E ∣ k) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let φHom : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
  have hbij : Function.Bijective φHom := (Finite.injective_iff_bijective).mp φHom.injective
  let φ : E ≃ₐ[F] E := AlgEquiv.ofBijective φHom hbij
  have hφ_apply : ∀ x : E, φ x = x ^ Fintype.card F := fun x ↦
    FiniteField.frobeniusAlgHom_apply F E x
  have hφ_pow : ∀ (k : ℕ) (x : E), (φ ^ k) x = x ^ Fintype.card F ^ k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, hφ_apply, ih, ← pow_mul, mul_comm, ← pow_succ']
  let m := Module.finrank F E
  have hm_pos : 0 < m := Module.finrank_pos
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have horder_m : φ ^ m = 1 := by
    ext x
    rw [hφ_pow, AlgEquiv.one_apply, ← Module.card_eq_pow_finrank (K := F) (V := E),
      FiniteField.pow_card]
  refine ⟨φ, hφ_apply, fun k ↦ ⟨fun hk ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩⟩
  · by_contra hndvd
    let s := k % m
    have hs_lt : s < m := Nat.mod_lt k hm_pos
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hs0)
    have hdiv : φ ^ s = 1 := by
      have hkm : k = m * (k / m) + s := (Nat.div_add_mod k m).symm
      rw [hkm, pow_add, pow_mul, horder_m, one_pow, one_mul] at hk
      exact hk
    let P : Polynomial E := Polynomial.X ^ Fintype.card F ^ s - Polynomial.X
    have hdeg_lt : Fintype.card F ^ s < Fintype.card E := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E)]
      exact Nat.pow_lt_pow_right hq_gt hs_lt
    have hq_pow_gt : 1 < Fintype.card F ^ s := Nat.one_lt_pow hs_pos.ne' hq_gt
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq_pow_gt
    have hroots_sub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hx := AlgEquiv.congr_fun hdiv x
      rw [hφ_pow, AlgEquiv.one_apply] at hx
      exact sub_eq_zero.mpr hx
    have hcard_le : Fintype.card E ≤ Fintype.card F ^ s := by
      calc
        Fintype.card E = (Finset.univ : Finset E).card := (Finset.card_univ).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ Fintype.card F ^ s := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow_le _
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
              exact hq_pow_gt
    omega
  · rw [hc, pow_mul, horder_m, one_pow]

private lemma exists_sq_det_traceMatrix (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (v : Module.Basis (Fin (Module.finrank F E)) F E) :
    ∃ (Δ : AlgebraicClosure E),
      algebraMap F (AlgebraicClosure E) (Algebra.traceMatrix F v).det = Δ ^ 2 ∧
        Δ ^ Fintype.card F = (-1 : AlgebraicClosure E) ^ (Module.finrank F E - 1) * Δ := by
  classical
  let K := AlgebraicClosure E
  let m := Module.finrank F E
  have hm_pos : 0 < m := Module.finrank_pos
  -- Step 1: Factor the trace Gram matrix via the `F`-embeddings matrix `M` over `K`.
  have hcard : Fintype.card (E →ₐ[F] K) = m := AlgHom.card F E K
  let e : Fin m ≃ (E →ₐ[F] K) := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin m) (Fin m) K := Algebra.embeddingsMatrixReindex F K v e
  have hgram : (Algebra.traceMatrix F v).map (algebraMap F K) = M * Mᵀ :=
    Algebra.traceMatrix_eq_embeddingsMatrixReindex_mul_trans F K v e
  have hdet_sq : algebraMap F K (Algebra.traceMatrix F v).det = M.det ^ 2 := by
    calc
      algebraMap F K (Algebra.traceMatrix F v).det
        = ((algebraMap F K).mapMatrix (Algebra.traceMatrix F v)).det :=
            RingHom.map_det (algebraMap F K) (Algebra.traceMatrix F v)
      _ = ((Algebra.traceMatrix F v).map (algebraMap F K)).det := rfl
      _ = (M * Mᵀ).det := by rw [hgram]
      _ = M.det * Mᵀ.det := Matrix.det_mul M Mᵀ
      _ = M.det ^ 2 := by rw [Matrix.det_transpose, sq]
  -- Step 2: Frobenius raises `M` entries to `|F|`, permuting columns by an `m`-cycle `π`.
  obtain ⟨φ, hφ_apply, hφ_order⟩ := exists_frobAlgHom F E
  let frobK : K →+* K := (FiniteField.frobeniusAlgHom F K).toRingHom
  have hfrobK_apply : ∀ x : K, frobK x = x ^ Fintype.card F :=
    fun x ↦ FiniteField.frobeniusAlgHom_apply F K x
  let π : Equiv.Perm (Fin m) :=
    { toFun := fun j ↦ e.symm ((e j).comp φ.toAlgHom)
      invFun := fun j ↦ e.symm ((e j).comp φ.symm.toAlgHom)
      left_inv := fun j ↦ by
        simp only [Equiv.apply_symm_apply]
        apply e.symm_apply_eq.mpr
        ext x
        simp
      right_inv := fun j ↦ by
        simp only [Equiv.apply_symm_apply]
        apply e.symm_apply_eq.mpr
        ext x
        simp }
  have hM_frob : M.map frobK = M.submatrix id π := by
    ext i j
    change frobK ((e j) (v i)) = (e (π j)) (v i)
    rw [hfrobK_apply]
    dsimp [π]
    rw [Equiv.apply_symm_apply, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      hφ_apply, map_pow]
  -- Step 3: Conjugate `π` to `finRotate m` to compute `sign π = (-1)^(m - 1)` and `Δ^q`.
  let τ₀ : E →ₐ[F] K := e ⟨0, hm_pos⟩
  let orbitFn : Fin m → Fin m := fun k ↦ e.symm (τ₀.comp (φ ^ k.val).toAlgHom)
  have horbit_inj : Function.Injective orbitFn := by
    intro a b hab
    have hab' : τ₀.comp (φ ^ a.val).toAlgHom = τ₀.comp (φ ^ b.val).toAlgHom := e.symm.injective hab
    have hpow_eq : φ ^ a.val = φ ^ b.val := by
      ext x
      have hx := AlgHom.congr_fun hab' x
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply] at hx
      exact τ₀.injective hx
    have hpow_imp : ∀ x y : Fin m, x.val ≤ y.val → φ ^ x.val = φ ^ y.val → x = y := by
      intro x y hle hxy
      have hdiff : φ ^ (y.val - x.val) = 1 := by
        have hyx : x.val + (y.val - x.val) = y.val := Nat.add_sub_of_le hle
        rw [← hyx, pow_add] at hxy
        exact mul_left_cancel (hxy.symm.trans (mul_one _).symm)
      have hdvd : m ∣ (y.val - x.val) := (hφ_order (y.val - x.val)).mp hdiff
      have hlt : y.val - x.val < m := Nat.sub_lt_of_lt y.isLt
      have hzero : y.val - x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    rcases le_total a.val b.val with hle | hle
    · exact hpow_imp a b hle hpow_eq
    · exact (hpow_imp b a hle hpow_eq.symm).symm
  let c : Equiv.Perm (Fin m) := Equiv.ofBijective orbitFn
    ((Fintype.bijective_iff_injective_and_card orbitFn).mpr ⟨horbit_inj, rfl⟩)
  have hconj : π * c = c * finRotate m := by
    ext k
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.ofBijective_apply,
      Equiv.ofBijective_apply]
    dsimp [π, orbitFn]
    rw [Equiv.apply_symm_apply]
    apply congrArg Fin.val
    apply congrArg e.symm
    ext x
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply]
    rw [← AlgEquiv.mul_apply, ← pow_succ]
    have _ : NeZero m := ⟨hm_pos.ne'⟩
    by_cases hlast : k.val + 1 = m
    · have hrot : (finRotate m k).val = 0 := by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hlast, Nat.mod_self]
      rw [hrot, pow_zero, AlgEquiv.one_apply, hlast, (hφ_order m).mpr (dvd_refl m),
        AlgEquiv.one_apply]
    · have hrot : (finRotate m k).val = k.val + 1 := by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod,
          Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      rw [hrot]
  have hπ_eq : π = c * finRotate m * c⁻¹ := eq_mul_inv_of_mul_eq hconj
  have hsign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ (m - 1) := by
    rw [hπ_eq, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul,
      sign_finRotate]
  have hdet_frob : M.det ^ Fintype.card F = (-1 : K) ^ (m - 1) * M.det := by
    calc
      M.det ^ Fintype.card F = frobK M.det := (hfrobK_apply M.det).symm
      _ = (frobK.mapMatrix M).det := RingHom.map_det frobK M
      _ = (M.map frobK).det := rfl
      _ = (M.submatrix id π).det := by rw [hM_frob]
      _ = Equiv.Perm.sign π * M.det := Matrix.det_permute' π M
      _ = (-1 : K) ^ (m - 1) * M.det := by
          rw [hsign]
          simp
  exact ⟨M.det, hdet_sq, hdet_frob⟩

private lemma trace_sq_eq_trace_sq_of_char_two (F E : Type*) [Field F] [Field E] [Finite E]
    [Algebra F E] [CharP F 2] (x : E) :
    Algebra.trace F E (x * x) = (Algebra.trace F E x) ^ 2 := by
  classical
  let K := AlgebraicClosure E
  have _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  apply (algebraMap F K).injective
  rw [map_pow, trace_eq_sum_embeddings (E := K), trace_eq_sum_embeddings (E := K), sum_pow_char]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, sq]

private lemma exists_orthonormal_one_char_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (hsq : ∀ a : F, IsSquare a) (B : LinearMap.BilinForm F V)
    (hnonalt : ∃ x : V, B x x ≠ 0) :
    ∃ (S : Submodule F V) (b : Module.Basis (Fin 1) F S),
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨x₀, hx₀⟩ := hnonalt
  obtain ⟨r, hr⟩ := hsq (B x₀ x₀)
  have hr0 : r ≠ 0 := fun h ↦ hx₀ (by simp [hr, h])
  let v₀ : V := r⁻¹ • x₀
  have hv₀ : B v₀ v₀ = 1 := by
    simp only [v₀, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hr]
    field_simp [hr0]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀
  let vec₀ : Fin 1 → V := fun _ ↦ v₀
  have hli₀ : LinearIndependent F vec₀ :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, vec₀] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv₀_ne
  let S : Submodule F V := Submodule.span F (Set.range vec₀)
  let bS : Module.Basis (Fin 1) F S := Module.Basis.span hli₀
  refine ⟨S, bS, fun i j ↦ ?_⟩
  fin_cases i; fin_cases j
  have hbi : (bS 0 : V) = v₀ := congrArg Subtype.val (Module.Basis.span_apply hli₀ 0)
  simp [bS, hbi, hv₀]

private lemma isCompl_orthogonalBilin_of_ortho {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k : ℕ} (B : LinearMap.BilinForm F V) (S : Submodule F V)
    (bS : Module.Basis (Fin k) F S)
    (hbS : ∀ i j, B (bS i) (bS j) = if i = j then 1 else 0) :
    IsCompl S (B.orthogonal S) := by
  let W : Submodule F V := B.orthogonal S
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_),
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
  · obtain ⟨hxS, hxW⟩ := Submodule.mem_inf.mp hx
    have hcoeff : ∀ i : Fin k, bS.repr ⟨x, hxS⟩ i = 0 := by
      intro i
      have horth : B (bS i) x = 0 := hxW (bS i) (bS i).property
      have hrepr : (⟨x, hxS⟩ : S) = ∑ j, bS.repr ⟨x, hxS⟩ j • bS j := (bS.sum_repr _).symm
      have hx_eq : x = ∑ j, bS.repr ⟨x, hxS⟩ j • (bS j : V) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrepr
      rw [hx_eq, map_sum] at horth
      simp only [LinearMap.BilinForm.smul_right, hbS] at horth
      rw [Finset.sum_eq_single i] at horth
      · simpa using horth
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h0 : (⟨x, hxS⟩ : S) = 0 := bS.repr.injective (by ext i; simp [hcoeff i])
    exact congrArg Subtype.val h0
  · let s : S := ∑ i : Fin k, B (bS i) x • bS i
    have hw : x - (s : V) ∈ W := by
      intro y hy
      have hy_repr : (⟨y, hy⟩ : S) = ∑ i, bS.repr ⟨y, hy⟩ i • bS i := (bS.sum_repr _).symm
      have hy_eq : y = ∑ i, bS.repr ⟨y, hy⟩ i • (bS i : V) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hy_repr
      rw [hy_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.BilinForm.smul_left, map_sub]
      have hs_eval : B (bS i) (s : V) = B (bS i) x := by
        simp only [s, Submodule.coe_sum, Submodule.coe_smul, map_sum,
          LinearMap.BilinForm.smul_right, hbS]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hs_eval, sub_self, mul_zero]
    have hx_split : x = (s : V) + (x - (s : V)) := (add_sub_cancel _ _).symm
    rw [hx_split]
    exact Submodule.add_mem_sup s.property hw

private lemma exists_orthonormal_succ_of_nonalt_compl {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (hsq : ∀ a : F, IsSquare a) (B : LinearMap.BilinForm F V) (hsymm : B.IsSymm)
    {k : ℕ} {S : Submodule F V} (bS : Module.Basis (Fin k) F S)
    (hbS : ∀ i j, B (bS i) (bS j) = if i = j then 1 else 0)
    (hW_nonalt : ∃ w ∈ B.orthogonal S, B w w ≠ 0) :
    ∃ (S' : Submodule F V) (b' : Module.Basis (Fin (k + 1)) F S'),
      ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0 := by
  obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hW_nonalt
  obtain ⟨r, hr⟩ := hsq (B w₀ w₀)
  have hr0 : r ≠ 0 := fun h ↦ hw₀_ne (by simp [hr, h])
  let u : V := r⁻¹ • w₀
  have huW : u ∈ B.orthogonal S := (B.orthogonal S).smul_mem r⁻¹ hw₀W
  have hu1 : B u u = 1 := by
    simp only [u, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hr]
    field_simp [hr0]
  let vec : Fin (k + 1) → V := Fin.cases u (fun i ↦ (bS i : V))
  have hvec_ortho : ∀ i j, B (vec i) (vec j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [vec, hu1]
    · simp only [vec, Fin.cases_zero, Fin.cases_succ,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero j').symm]
      rw [hsymm.eq]
      exact huW (bS j') (bS j').property
    · simp only [vec, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
      exact huW (bS i') (bS i').property
    · simp only [vec, Fin.cases_succ, hbS, Fin.succ_inj]
  have hvec_li : LinearIndependent F vec :=
    linearIndependent_of_bilin_ortho B hvec_ortho (fun _ ↦ one_ne_zero)
  let S' := Submodule.span F (Set.range vec)
  let bS' : Module.Basis (Fin (k + 1)) F S' := Module.Basis.span hvec_li
  refine ⟨S', bS', fun i j ↦ ?_⟩
  have hbi : (bS' i : V) = vec i := congrArg Subtype.val (Module.Basis.span_apply hvec_li i)
  have hbj : (bS' j : V) = vec j := congrArg Subtype.val (Module.Basis.span_apply hvec_li j)
  rw [hbi, hbj, hvec_ortho]

private lemma exists_orthonormal_add_two_of_alt_compl {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [CharP F 2] (B : LinearMap.BilinForm F V) (hsymm : B.IsSymm)
    (hnondeg : B.Nondegenerate) {k : ℕ} (hk : 1 ≤ k) {S : Submodule F V}
    (bS : Module.Basis (Fin k) F S)
    (hbS : ∀ i j, B (bS i) (bS j) = if i = j then 1 else 0)
    (hcompl : IsCompl S (B.orthogonal S))
    (hW_ne : B.orthogonal S ≠ ⊥)
    (hW_alt : ∀ w ∈ B.orthogonal S, B w w = 0) :
    ∃ (S' : Submodule F V) (b' : Module.Basis (Fin (k + 2)) F S'),
      ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0 := by
  let W : Submodule F V := B.orthogonal S
  have hW_nondeg : ∀ w ∈ W, (∀ w' ∈ W, B w w' = 0) → w = 0 := by
    intro w hw hall
    have hw_ker : w ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      ext z
      have hz_top : z ∈ S ⊔ W := hcompl.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨s, hs, w', hw', rfl⟩ := Submodule.mem_sup.mp hz_top
      rw [map_add, hsymm.eq w s, hw s hs, hall w' hw', add_zero, LinearMap.zero_apply]
    rwa [hnondeg.ker_eq_bot] at hw_ker
  -- Step 1: Extract a hyperbolic pair `u, w ∈ W` with `B u w = 1` and `B u u = B w w = 0`.
  obtain ⟨u, huW, hu0⟩ := (Submodule.ne_bot_iff W).mp hW_ne
  have hex_w : ∃ w' ∈ W, B u w' ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu0 (hW_nondeg u huW hall)
  obtain ⟨w', hw'W, huw'⟩ := hex_w
  let w : V := (B u w')⁻¹ • w'
  have hwW : w ∈ W := W.smul_mem _ hw'W
  have huw : B u w = 1 := by
    simp only [w, LinearMap.BilinForm.smul_right]
    exact inv_mul_cancel₀ huw'
  have hwu : B w u = 1 := (hsymm.eq w u).trans huw
  have huu : B u u = 0 := hW_alt u huW
  have hww : B w w = 0 := hW_alt w hwW
  -- Step 2: Rotate the rank-3 frame `(v, u, w)` into orthonormal `(v + u + w, v + u, v + w)`.
  let i₀ : Fin k := ⟨0, hk⟩
  let v : V := (bS i₀ : V)
  have hvv : B v v = 1 := by simp [v, hbS]
  have hvu : B v u = 0 := huW (bS i₀) (bS i₀).property
  have hvw : B v w = 0 := hwW (bS i₀) (bS i₀).property
  have huv : B u v = 0 := (hsymm.eq u v).trans hvu
  have hwv : B w v = 0 := (hsymm.eq w v).trans hvw
  let e₁ : V := v + u + w
  let e₂ : V := v + u
  let e₃ : V := v + w
  have he₁₁ : B e₁ e₁ = 1 := by
    simp only [e₁, map_add, LinearMap.add_apply, hvv, hvu, hvw, huv, huu, huw, hwv, hwu, hww]
    calc
      (1 : F) + 0 + 0 + (0 + 0 + 1) + (0 + 1 + 0) = 1 + (1 + 1) := by ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero (1 : F), add_zero]
  have he₂₂ : B e₂ e₂ = 1 := by
    simp only [e₂, map_add, LinearMap.add_apply, hvv, hvu, huv, huu]; ring
  have he₃₃ : B e₃ e₃ = 1 := by
    simp only [e₃, map_add, LinearMap.add_apply, hvv, hvw, hwv, hww]; ring
  have he₁₂ : B e₁ e₂ = 0 := by
    simp only [e₁, e₂, map_add, LinearMap.add_apply, hvv, hvu, huv, huu, hwv, hwu]
    calc
      (1 : F) + 0 + 0 + (0 + 0 + 1) = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero (1 : F)
  have he₁₃ : B e₁ e₃ = 0 := by
    simp only [e₁, e₃, map_add, LinearMap.add_apply, hvv, hvw, huv, huw, hwv, hww]
    calc
      (1 : F) + 0 + 0 + (0 + 1 + 0) = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero (1 : F)
  have he₂₃ : B e₂ e₃ = 0 := by
    simp only [e₂, e₃, map_add, LinearMap.add_apply, hvv, hvw, huv, huw]
    calc
      (1 : F) + 0 + (0 + 1) = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero (1 : F)
  have he₂₁ : B e₂ e₁ = 0 := (hsymm.eq e₂ e₁).trans he₁₂
  have he₃₁ : B e₃ e₁ = 0 := (hsymm.eq e₃ e₁).trans he₁₃
  have he₃₂ : B e₃ e₂ = 0 := (hsymm.eq e₃ e₂).trans he₂₃
  -- Step 3: Assemble the `(k + 2)`-element orthonormal family replacing `v` with `e₁, e₂, e₃`.
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
  let vec : Fin (k + 2) → V := fun i ↦
    if i = 0 then e₂ else if i = 1 then e₃ else
      let j : Fin k := ⟨i.val - 2, by have := i.isLt; omega⟩
      if j = i₀ then e₁ else (bS j : V)
  have h_other : ∀ j : Fin k, j ≠ i₀ → B (bS j : V) v = 0 ∧ B (bS j : V) u = 0 ∧
      B (bS j : V) w = 0 := fun j hj ↦
    ⟨by simp [v, hbS, hj], huW (bS j) (bS j).property, hwW (bS j) (bS j).property⟩
  have hvec_ortho : ∀ i j, B (vec i) (vec j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · subst hi0; subst hj0; simp [vec, he₂₂]
    · subst hi0
      by_cases hj1 : j = 1
      · subst hj1; simp [vec, h01, he₂₃]
      · simp only [vec, ↓reduceIte, hj0, hj1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hj0)]
        let jj : Fin k := ⟨j.val - 2, by have := j.isLt; omega⟩
        by_cases hjj : jj = i₀
        · simp [jj, hjj, he₂₁]
        · simp only [jj, hjj, ↓reduceIte]
          obtain ⟨h1, h2, _⟩ := h_other ⟨j.val - 2, by have := j.isLt; omega⟩ hjj
          rw [hsymm.eq]
          simp only [e₂, map_add, h1, h2, add_zero]
    · subst hj0
      by_cases hi1 : i = 1
      · subst hi1; simp [vec, h01.symm, he₃₂]
      · simp only [vec, ↓reduceIte, hi0, hi1]
        let ii : Fin k := ⟨i.val - 2, by have := i.isLt; omega⟩
        by_cases hii : ii = i₀
        · simp [ii, hii, he₁₂]
        · simp only [ii, hii, ↓reduceIte]
          obtain ⟨h1, h2, _⟩ := h_other ⟨i.val - 2, by have := i.isLt; omega⟩ hii
          simp only [e₂, map_add, h1, h2, add_zero]
    · by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
      · subst hi1; subst hj1; simp [vec, h01.symm, he₃₃]
      · subst hi1
        simp only [vec, h01.symm, ↓reduceIte, hj0, hj1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hj1)]
        let jj : Fin k := ⟨j.val - 2, by have := j.isLt; omega⟩
        by_cases hjj : jj = i₀
        · simp [jj, hjj, he₃₁]
        · simp only [jj, hjj, ↓reduceIte]
          obtain ⟨h1, _, h3⟩ := h_other ⟨j.val - 2, by have := j.isLt; omega⟩ hjj
          rw [hsymm.eq]
          simp only [e₃, map_add, h1, h3, add_zero]
      · subst hj1
        simp only [vec, h01.symm, ↓reduceIte, hi0, hi1]
        let ii : Fin k := ⟨i.val - 2, by have := i.isLt; omega⟩
        by_cases hii : ii = i₀
        · simp [ii, hii, he₁₃]
        · simp only [ii, hii, ↓reduceIte]
          obtain ⟨h1, _, h3⟩ := h_other ⟨i.val - 2, by have := i.isLt; omega⟩ hii
          simp only [e₃, map_add, h1, h3, add_zero]
      · simp only [vec, hi0, hi1, hj0, hj1, ↓reduceIte]
        let ii : Fin k := ⟨i.val - 2, by have := i.isLt; omega⟩
        let jj : Fin k := ⟨j.val - 2, by have := j.isLt; omega⟩
        have hiijj : ii = jj ↔ i = j := by
          refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ congrArg (fun x : Fin (k + 2) ↦
            (⟨x.val - 2, by have := x.isLt; omega⟩ : Fin k)) h⟩
          have hv : ii.val = jj.val := congrArg Fin.val h
          have hi2 : 2 ≤ i.val := by
            have h0 : i.val ≠ 0 := Fin.val_ne_of_ne hi0
            have h1 : i.val ≠ 1 := Fin.val_ne_of_ne hi1
            omega
          have hj2 : 2 ≤ j.val := by
            have h0 : j.val ≠ 0 := Fin.val_ne_of_ne hj0
            have h1 : j.val ≠ 1 := Fin.val_ne_of_ne hj1
            omega
          dsimp [ii, jj] at hv
          omega
        by_cases hii : ii = i₀ <;> by_cases hjj : jj = i₀
        · have hij : i = j := hiijj.mp (hii.trans hjj.symm)
          simp [jj, hjj, hij, he₁₁]
        · have hij : ¬ i = j := fun h ↦ hjj ((hiijj.mpr h).symm.trans hii)
          simp only [ii, jj, hii, hjj, hij, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := h_other ⟨j.val - 2, by have := j.isLt; omega⟩ hjj
          rw [hsymm.eq]
          simp only [e₁, map_add, h1, h2, h3, add_zero]
        · have hij : ¬ i = j := fun h ↦ hii ((hiijj.mpr h).trans hjj)
          simp only [ii, jj, hii, hjj, hij, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := h_other ⟨i.val - 2, by have := i.isLt; omega⟩ hii
          simp only [e₁, map_add, h1, h2, h3, add_zero]
        · simp only [ii, jj, hii, hjj, ↓reduceIte, hbS, hiijj]
  have hvec_li : LinearIndependent F vec :=
    linearIndependent_of_bilin_ortho B hvec_ortho (fun _ ↦ one_ne_zero)
  let S' := Submodule.span F (Set.range vec)
  let bS' : Module.Basis (Fin (k + 2)) F S' := Module.Basis.span hvec_li
  refine ⟨S', bS', fun i j ↦ ?_⟩
  have hbi : (bS' i : V) = vec i := congrArg Subtype.val (Module.Basis.span_apply hvec_li i)
  have hbj : (bS' j : V) = vec j := congrArg Subtype.val (Module.Basis.span_apply hvec_li j)
  rw [hbi, hbj, hvec_ortho]

private lemma exists_orthonormal_basis_char_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [CharP F 2] (hsq : ∀ a : F, IsSquare a)
    (B : LinearMap.BilinForm F V) (hsymm : B.IsSymm) (hnondeg : B.Nondegenerate)
    (hnonalt : ∃ x : V, B x x ≠ 0) :
    ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (S : Submodule F V) (b : Module.Basis (Fin k) F S),
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0
  have hP1 : P 1 := exists_orthonormal_one_char_two hsq B hnonalt
  have hub : ∀ k, P k → k ≤ Module.finrank F V := by
    rintro k ⟨S, bS, _⟩
    have hfin : Module.finrank F S = k := by
      rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
    rw [← hfin]
    exact Submodule.finrank_le S
  let finSet : Finset ℕ := (Finset.Icc 1 (Module.finrank F V)).filter P
  have hne : finSet.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hub 1 hP1⟩, hP1⟩⟩
  let kMax := finSet.max' hne
  have hkMax_mem : kMax ∈ finSet := Finset.max'_mem finSet hne
  have hkMax_ge1 : 1 ≤ kMax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkMax_mem).1).1
  obtain ⟨S, bS, hbS⟩ := (Finset.mem_filter.mp hkMax_mem).2
  let W : Submodule F V := B.orthogonal S
  have hcompl : IsCompl S W := isCompl_orthogonalBilin_of_ortho B S bS hbS
  have hW_bot : W = ⊥ := by
    by_contra hW_ne
    by_cases hW_nonalt : ∃ w ∈ W, B w w ≠ 0
    · have hPk1 : P (kMax + 1) :=
        exists_orthonormal_succ_of_nonalt_compl hsq B hsymm bS hbS hW_nonalt
      have hk1_le : kMax + 1 ≤ kMax :=
        Finset.le_max' finSet (kMax + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hub (kMax + 1) hPk1⟩, hPk1⟩)
      omega
    · push Not at hW_nonalt
      have hPk2 : P (kMax + 2) :=
        exists_orthonormal_add_two_of_alt_compl B hsymm hnondeg hkMax_ge1 bS hbS hcompl
          hW_ne hW_nonalt
      have hk2_le : kMax + 2 ≤ kMax :=
        Finset.le_max' finSet (kMax + 2)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hub (kMax + 2) hPk2⟩, hPk2⟩)
      omega
  have hS_top : S = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rwa [hW_bot, sup_bot_eq] at hsup
  have hfin : kMax = Module.finrank F V := by
    rw [← Fintype.card_fin kMax, ← Module.finrank_eq_card_basis bS, hS_top, finrank_top]
  let bTop : Module.Basis (Fin kMax) F V :=
    bS.map ((LinearEquiv.ofEq S ⊤ hS_top).trans Submodule.topEquiv)
  refine ⟨bTop.reindex (finCongr hfin), fun i j ↦ ?_⟩
  have hval_i : bTop.reindex (finCongr hfin) i = (bS ((finCongr hfin).symm i) : V) := by
    simp [bTop]
  have hval_j : bTop.reindex (finCongr hfin) j = (bS ((finCongr hfin).symm j) : V) := by
    simp [bTop]
  rw [hval_i, hval_j, hbS]
  simp

private lemma card_filter_add_mul_sq_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (b u : F) :
    (Finset.univ.filter fun x : F ↦ b + a * x ^ 2 = u).card ≤ 2 := by
  let Q : Polynomial F := Polynomial.monomial 2 1 - Polynomial.C ((u - b) * a⁻¹)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun P : Polynomial F ↦ P.coeff 2) h0
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_monomial, Finsupp.single_eq_same,
      ↓reduceIte, Polynomial.coeff_C, OfNat.ofNat_ne_zero, sub_zero,
      Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hsub : (Finset.univ.filter fun x : F ↦ b + a * x ^ 2 = u) ⊆ Q.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_monomial, one_mul, Polynomial.eval_C]
    have hx2 : x ^ 2 = (u - b) * a⁻¹ := by
      apply mul_left_cancel₀ ha
      calc
        a * x ^ 2 = u - b := by linear_combination hx
        _ = a * ((u - b) * a⁻¹) := by field_simp [ha]
    exact sub_eq_zero.mpr hx2
  calc
    (Finset.univ.filter fun x : F ↦ b + a * x ^ 2 = u).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' _
    _ ≤ 2 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact Polynomial.natDegree_monomial_le 1
          · simp only [Polynomial.natDegree_C, zero_le]

private lemma exists_mul_sq_add_mul_sq_eq_one {F : Type*} [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F)) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    ∃ x y : F, a * x ^ 2 + c * y ^ 2 = 1 := by
  classical
  let f₁ : F → F := fun x ↦ 1 + (-a) * x ^ 2
  let f₂ : F → F := fun y ↦ 0 + c * y ^ 2
  let S₁ : Finset F := Finset.univ.image f₁
  let S₂ : Finset F := Finset.univ.image f₂
  have hS₁_card : Fintype.card F ≤ 2 * S₁.card := by
    calc
      Fintype.card F = (Finset.univ : Finset F).card := (Finset.card_univ).symm
      _ = ∑ u ∈ S₁, (Finset.univ.filter fun x : F ↦ f₁ x = u).card :=
          Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_image_of_mem f₁ (Finset.mem_univ x)
      _ ≤ ∑ _u ∈ S₁, 2 :=
          Finset.sum_le_sum fun u _ ↦ card_filter_add_mul_sq_le_two (neg_ne_zero.mpr ha) 1 u
      _ = 2 * S₁.card := by simp [mul_comm]
  have hS₂_card : Fintype.card F ≤ 2 * S₂.card := by
    calc
      Fintype.card F = (Finset.univ : Finset F).card := (Finset.card_univ).symm
      _ = ∑ u ∈ S₂, (Finset.univ.filter fun y : F ↦ f₂ y = u).card :=
          Finset.card_eq_sum_card_fiberwise fun y _ ↦ Finset.mem_image_of_mem f₂ (Finset.mem_univ y)
      _ ≤ ∑ _u ∈ S₂, 2 :=
          Finset.sum_le_sum fun u _ ↦ card_filter_add_mul_sq_le_two hc 0 u
      _ = 2 * S₂.card := by simp [mul_comm]
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion : (S₁ ∪ S₂).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    obtain ⟨k, hk⟩ := hq_odd
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨z, hz₁, hz₂⟩ := hnot_disj
  obtain ⟨x, _, hfx⟩ := Finset.mem_image.mp hz₁
  obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp hz₂
  refine ⟨x, y, ?_⟩
  have hEq : 1 + (-a) * x ^ 2 = 0 + c * y ^ 2 := hfx.trans hfy.symm
  linear_combination -hEq

private lemma exists_orthonormal_of_isSquare_prod {F : Type*} [Field F] [Fintype F]
    (hq_odd : Odd (Fintype.card F)) :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module F V]
      (B : LinearMap.BilinForm F V), B.IsSymm →
      ∀ (v : Module.Basis (Fin m) F V) (d : Fin m → F),
        (∀ i j, B (v i) (v j) = if i = j then d i else 0) →
        (∀ i, d i ≠ 0) → IsSquare (∏ i, d i) →
        ∃ b : Module.Basis (Fin m) F V,
          ∀ i j, B (b i) (b j) = if i = j then 1 else 0
  | 0, _, _, _, _, _, v, _, _, _, _ =>
      ⟨v, fun i ↦ Fin.elim0 i⟩
  | 1, V, _, _, B, _, v, d, hortho, hd_ne, hsq => by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hsq
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h ↦ hd_ne 0 (by simp [hr, h])
      let b : Module.Basis (Fin 1) F V :=
        v.unitsSMul (fun _ ↦ Units.mk0 r⁻¹ (inv_ne_zero hr0))
      refine ⟨b, fun i j ↦ ?_⟩
      fin_cases i; fin_cases j
      simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hortho, ↓reduceIte]
      change r⁻¹ * (r⁻¹ * d 0) = 1
      rw [hr]
      field_simp [hr0]
  | k + 2, V, _, _, B, hsymm, v, d, hortho, hd_ne, hsq => by
      -- Step 1: Rotate `(v 0, v 1)` via `d 0 * x^2 + d 1 * y^2 = 1` to normalize `v' 0`.
      obtain ⟨x, y, hxy⟩ := exists_mul_sq_add_mul_sq_eq_one hq_odd (hd_ne 0) (hd_ne 1)
      let w₀ : V := x • v 0 + y • v 1
      let w₁ : V := (d 1 * y) • v 0 - (d 0 * x) • v 1
      have hv00 : B (v 0) (v 0) = d 0 := by simp [hortho]
      have hv11 : B (v 1) (v 1) = d 1 := by simp [hortho]
      have hv01 : B (v 0) (v 1) = 0 := by simp [hortho]
      have hv10 : B (v 1) (v 0) = 0 := by simp [hortho]
      have hw₀₀ : B w₀ w₀ = 1 := by
        simp only [w₀, map_add, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
          smul_eq_mul, hv00, hv11, hv01, hv10]
        linear_combination hxy
      have hw₀₁ : B w₀ w₁ = 0 := by
        simp only [w₀, w₁, map_add, map_sub, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
          smul_eq_mul, hv00, hv11, hv01, hv10]
        ring
      have hw₁₀ : B w₁ w₀ = 0 := (hsymm.eq w₁ w₀).trans hw₀₁
      have hw₁₁ : B w₁ w₁ = d 0 * d 1 := by
        simp only [w₁, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, map_smul,
          smul_eq_mul, hv00, hv11, hv01, hv10]
        linear_combination d 0 * d 1 * hxy
      have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
      let v' : Fin (k + 2) → V := fun i ↦ if i = 0 then w₀ else if i = 1 then w₁ else v i
      let d' : Fin (k + 2) → F :=
        fun i ↦ if i = 0 then 1 else if i = 1 then d 0 * d 1 else d i
      have hv'_ortho : ∀ i j, B (v' i) (v' j) = if i = j then d' i else 0 := by
        intro i j
        by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
        · subst hi0; subst hj0; simp [v', d', hw₀₀]
        · subst hi0
          by_cases hj1 : j = 1
          · subst hj1; simp [v', h01, hw₀₁]
          · simp [v', hj0, hj1, Ne.symm hj0, Ne.symm hj1, w₀, hortho]
        · subst hj0
          by_cases hi1 : i = 1
          · subst hi1; simp [v', h01.symm, hw₁₀]
          · simp [v', hi0, hi1, w₀, hortho]
        · by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
          · subst hi1; subst hj1; simp [v', d', h01.symm, hw₁₁]
          · subst hi1; simp [v', h01.symm, hj0, hj1, Ne.symm hj0, Ne.symm hj1, w₁, hortho]
          · subst hj1; simp [v', h01.symm, hi0, hi1, w₁, hortho]
          · simp [v', d', hi0, hi1, hj0, hj1, hortho]
      have hd'_ne : ∀ i, d' i ≠ 0 := by
        intro i
        by_cases hi0 : i = 0
        · subst hi0; simp [d']
        · by_cases hi1 : i = 1
          · subst hi1; simp [d', h01.symm, mul_ne_zero (hd_ne 0) (hd_ne 1)]
          · simp [d', hi0, hi1, hd_ne i]
      have hv'_li : LinearIndependent F v' := linearIndependent_of_bilin_ortho B hv'_ortho hd'_ne
      -- Step 2: Apply the induction hypothesis to the `(k + 1)`-dimensional tail `(w₁, v 2, ...)`.
      let tailVec : Fin (k + 1) → V := fun j ↦ v' j.succ
      let tailD : Fin (k + 1) → F := fun j ↦ d' j.succ
      let U : Submodule F V := Submodule.span F (Set.range tailVec)
      have htail_li : LinearIndependent F tailVec := hv'_li.comp Fin.succ (Fin.succ_injective _)
      let bTail : Module.Basis (Fin (k + 1)) F U := Module.Basis.span htail_li
      let BU : LinearMap.BilinForm F U := B.restrict U
      have hBU_symm : BU.IsSymm := ⟨fun x y ↦ hsymm.eq x y⟩
      have htail_ortho : ∀ i j, BU (bTail i) (bTail j) = if i = j then tailD i else 0 := by
        intro i j
        have hbi : (bTail i : V) = tailVec i :=
          congrArg Subtype.val (Module.Basis.span_apply htail_li i)
        have hbj : (bTail j : V) = tailVec j :=
          congrArg Subtype.val (Module.Basis.span_apply htail_li j)
        change B (bTail i : V) (bTail j : V) = if i = j then tailD i else 0
        rw [hbi, hbj]
        simp only [tailVec, tailD, hv'_ortho, Fin.succ_inj]
      have hprod_eq : ∏ j : Fin (k + 1), tailD j = ∏ i : Fin (k + 2), d i := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
        have h1 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
        have hsucc2 : ∀ j : Fin k, (j.succ.succ : Fin (k + 2)) ≠ 0 ∧
            (j.succ.succ : Fin (k + 2)) ≠ 1 := fun j ↦
          ⟨Fin.succ_ne_zero _, fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h)⟩
        have ht0 : tailD 0 = d 0 * d 1 := by simp [tailD, d', h1]
        have hts : ∀ j : Fin k, tailD j.succ = d j.succ.succ := fun j ↦ by
          simp [tailD, d', (hsucc2 j).2]
        simp only [ht0, hts, ← mul_assoc]
        rfl
      have htail_sq : IsSquare (∏ j : Fin (k + 1), tailD j) := hprod_eq ▸ hsq
      obtain ⟨bU, hbU⟩ := exists_orthonormal_of_isSquare_prod hq_odd (k + 1) BU hBU_symm bTail
        tailD htail_ortho (fun j ↦ hd'_ne j.succ) htail_sq
      -- Step 3: Adjoin `w₀` to the orthonormal basis `bU` of `U` to obtain an orthonormal basis
      -- of `V`.
      let bVec : Fin (k + 2) → V := Fin.cases w₀ (fun j : Fin (k + 1) ↦ (bU j : V))
      have hbVec_ortho : ∀ i j, B (bVec i) (bVec j) = if i = j then 1 else 0 := by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [bVec, hw₀₀]
        · simp only [bVec, Fin.cases_zero, Fin.cases_succ,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero j').symm]
          refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
            (fun y z _ _ hy hz ↦ by simp [map_add, hy, hz])
            (fun c y _ hy ↦ by simp [hy]) (bU j').property
          obtain ⟨m, rfl⟩ := hy
          have h0m := hv'_ortho 0 m.succ
          simp only [v', ↓reduceIte,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero m).symm] at h0m
          exact h0m
        · simp only [bVec, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
          refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
            (fun y z _ _ hy hz ↦ by simp [map_add, hy, hz])
            (fun c y _ hy ↦ by simp [hy]) (bU i').property
          obtain ⟨m, rfl⟩ := hy
          have hm0 := hv'_ortho m.succ 0
          simp only [v', ↓reduceIte, Fin.succ_ne_zero] at hm0
          exact hm0
        · simp only [bVec, Fin.cases_succ, Fin.succ_inj]
          exact hbU i' j'
      have hbVec_li : LinearIndependent F bVec :=
        linearIndependent_of_bilin_ortho B hbVec_ortho (fun _ ↦ one_ne_zero)
      have hbVec_span : ⊤ ≤ Submodule.span F (Set.range bVec) := by
        rw [← v.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hv'_span : Submodule.span F (Set.range v') = ⊤ :=
          hv'_li.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_eq_card_basis v])
        have hvi_in : v i ∈ Submodule.span F (Set.range v') := hv'_span ▸ Submodule.mem_top
        refine Submodule.span_induction (fun y hy ↦ ?_) (Submodule.zero_mem _)
          (fun y z _ _ hy hz ↦ Submodule.add_mem _ hy hz)
          (fun c y _ hy ↦ Submodule.smul_mem _ c hy) hvi_in
        obtain ⟨j, rfl⟩ := hy
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hmemU : tailVec j' ∈ U := Submodule.subset_span ⟨j', rfl⟩
          have hrepr : (⟨tailVec j', hmemU⟩ : U) = ∑ l, bU.repr ⟨tailVec j', hmemU⟩ l • bU l :=
            (bU.sum_repr _).symm
          have hval : v' j'.succ = ∑ l, bU.repr ⟨tailVec j', hmemU⟩ l • bVec l.succ := by
            have hval' : tailVec j' = ∑ l, bU.repr ⟨tailVec j', hmemU⟩ l • (bU l : V) := by
              simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrepr
            simpa only [tailVec, bVec, Fin.cases_succ] using hval'
          rw [hval]
          exact Submodule.sum_mem _ fun l _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨l.succ, rfl⟩)
      let bFinal : Module.Basis (Fin (k + 2)) F V := Module.Basis.mk hbVec_li hbVec_span
      refine ⟨bFinal, fun i j ↦ ?_⟩
      simp [bFinal, hbVec_ortho]

end SeroussiLempel

/-- **Seroussi–Lempel (1980) Self-Dual Basis Existence Theorem**:
A finite field extension `E / F` admits a self-dual `F`-basis if and only if either `|F|` is even
or both `|F|` and `[E : F]` are odd. -/
theorem exists_isSelfDualBasis_iff (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] :
    (∃ b : Module.Basis (Fin (Module.finrank F E)) F E, b.IsSelfDual F) ↔
      Even (Fintype.card F) ∨ (Odd (Fintype.card F) ∧ Odd (Module.finrank F E)) := by
  classical
  let m := Module.finrank F E
  have hm_pos : 0 < m := Module.finrank_pos
  constructor
  · -- Step 1 (Necessity): If `q` is odd and `m` is even, `Δ = ±1` gives `2 * Δ = 0` in `K`.
    rintro ⟨b, hb⟩
    by_contra hnot
    have hq_odd : Odd (Fintype.card F) := by
      rcases Nat.even_or_odd (Fintype.card F) with hev | hodd
      · exact False.elim (hnot (Or.inl hev))
      · exact hodd
    have hm_even : Even m := by
      rcases Nat.even_or_odd m with hev | hodd
      · exact hev
      · exact False.elim (hnot (Or.inr ⟨hq_odd, hodd⟩))
    let K := AlgebraicClosure E
    obtain ⟨Δ, hΔ_sq, hΔ_frob⟩ := exists_sq_det_traceMatrix F b
    rw [Module.Basis.isSelfDual_iff] at hb
    rw [hb, Matrix.det_one, map_one] at hΔ_sq
    have hΔ_pm : Δ = 1 ∨ Δ = -1 := sq_eq_one_iff.mp hΔ_sq.symm
    have hΔ_pow : Δ ^ Fintype.card F = Δ := by
      rcases hΔ_pm with rfl | rfl
      · exact one_pow _
      · exact hq_odd.neg_one_pow
    have hm1_odd : Odd (m - 1) := by
      obtain ⟨t, ht⟩ := hm_even
      refine ⟨t - 1, by omega⟩
    rw [hm1_odd.neg_one_pow, neg_one_mul] at hΔ_frob
    have h2Δ : (2 : K) * Δ = 0 := by
      have h := hΔ_pow.symm.trans hΔ_frob
      linear_combination h
    have hchar_ne2 : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card F hq_odd
    have _ : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
    have hcharK : ringChar K = ringChar F := ringChar.eq K (ringChar F)
    have h2_ne : (2 : K) ≠ 0 := Ring.two_ne_zero (hcharK ▸ hchar_ne2)
    have hΔ_ne : Δ ≠ 0 := by
      rintro rfl
      simp at hΔ_sq
    exact mul_ne_zero h2_ne hΔ_ne h2Δ
  · rintro (hq_even | ⟨hq_odd, hm_odd⟩)
    · -- Step 2 (Sufficiency, `|F|` even): Trace is non-alternating in characteristic 2.
      have hchar2 : ringChar F = 2 := by
        obtain ⟨r, hp, hq⟩ := FiniteField.card F (ringChar F)
        have hdvd2 : 2 ∣ (ringChar F) ^ (r : ℕ) := hq ▸ even_iff_two_dvd.mp hq_even
        have hdvd : 2 ∣ ringChar F := Nat.prime_two.dvd_of_dvd_pow hdvd2
        exact (((Nat.dvd_prime hp).mp hdvd).resolve_left (by decide)).symm
      have _ : CharP F 2 := hchar2 ▸ ringChar.charP F
      obtain ⟨x, hx⟩ := Algebra.trace_surjective F E 1
      have hnonalt : ∃ z : E, Algebra.traceForm F E z z ≠ 0 := by
        refine ⟨x, ?_⟩
        rw [Algebra.traceForm_apply, trace_sq_eq_trace_sq_of_char_two F E x, hx, one_pow]
        exact one_ne_zero
      obtain ⟨b, hb⟩ := exists_orthonormal_basis_char_two (FiniteField.isSquare_of_char_two hchar2)
        (Algebra.traceForm F E) (Algebra.traceForm_isSymm (S := E) F)
        (traceForm_nondegenerate (K := F) (L := E)) hnonalt
      refine ⟨b, ?_⟩
      rw [Module.Basis.isSelfDual_iff]
      ext i j
      rw [Algebra.traceMatrix_apply, hb i j, Matrix.one_apply]
    · -- Step 3 (Sufficiency, `|F|` and `m` odd): Orthogonalize and normalize via `Δ ∈ F`.
      have h2_ne : (2 : F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card F hq_odd)
      let _ : Invertible (2 : F) := invertibleOfNonzero h2_ne
      obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
        (B := (Algebra.traceForm F E : LinearMap.BilinForm F E))
        ⟨fun x y ↦ (Algebra.traceForm_isSymm (S := E) F).eq x y⟩
      let d : Fin m → F := fun i ↦ Algebra.traceForm F E (v i) (v i)
      have hortho : ∀ i j, Algebra.traceForm F E (v i) (v j) = if i = j then d i else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [d]
        · simp [hij, hv hij]
      have hd_ne : ∀ i, d i ≠ 0 := by
        intro i hdi
        have hker : v i ∈ LinearMap.ker (Algebra.traceForm F E) := by
          rw [LinearMap.mem_ker]
          ext y
          have hy : y = ∑ j : Fin m, v.repr y j • v j := (v.sum_repr y).symm
          rw [hy, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [LinearMap.BilinForm.smul_right, hortho]
          by_cases hij : i = j
          · subst hij; simp [hdi]
          · simp [hij]
        rw [(traceForm_nondegenerate (K := F) (L := E)).ker_eq_bot] at hker
        exact v.ne_zero i hker
      have hdet_v : (Algebra.traceMatrix F v).det = ∏ i : Fin m, d i := by
        have hmat : Algebra.traceMatrix F v = Matrix.diagonal d := by
          ext i j
          rw [Algebra.traceMatrix_apply, hortho, Matrix.diagonal_apply]
        rw [hmat, Matrix.det_diagonal]
      let K := AlgebraicClosure E
      obtain ⟨Δ, hΔ_sq, hΔ_frob⟩ := exists_sq_det_traceMatrix F v
      have hm1_even : Even (m - 1) := by
        obtain ⟨t, ht⟩ := hm_odd
        refine ⟨t, by omega⟩
      rw [hm1_even.neg_one_pow, one_mul] at hΔ_frob
      have hex_δ : ∃ δ : F, algebraMap F K δ = Δ := by
        let q := Fintype.card F
        let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
        have hq_gt : 1 < q := Fintype.one_lt_card
        have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq_gt
        let imgF : Finset K := Finset.univ.image (algebraMap F K)
        have himg_card : imgF.card = q :=
          Finset.card_image_of_injective _ (algebraMap F K).injective
        have himg_sub : imgF ⊆ P.roots.toFinset := by
          intro y hy
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
            FiniteField.pow_card, sub_self]
        have hΔ_mem : Δ ∈ P.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
          exact hΔ_frob
        by_contra hnot_mem
        have hΔ_not_img : Δ ∉ imgF := fun hmem ↦ hnot_mem (by simpa [imgF] using hmem)
        have hins_card : (insert Δ imgF).card = q + 1 := by
          rw [Finset.card_insert_of_notMem hΔ_not_img, himg_card]
        have hins_sub : insert Δ imgF ⊆ P.roots.toFinset :=
          Finset.insert_subset hΔ_mem himg_sub
        have hle : q + 1 ≤ q := by
          calc
            q + 1 = (insert Δ imgF).card := hins_card.symm
            _ ≤ P.roots.toFinset.card := Finset.card_le_card hins_sub
            _ ≤ P.roots.card := Multiset.toFinset_card_le _
            _ ≤ P.natDegree := Polynomial.card_roots' _
            _ ≤ q := by
                rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
                · exact Polynomial.natDegree_X_pow_le q
                · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
                  exact hq_gt
        omega
      obtain ⟨δ, rfl⟩ := hex_δ
      rw [hdet_v, ← map_pow] at hΔ_sq
      have hsq_prod : IsSquare (∏ i : Fin m, d i) := by
        refine ⟨δ, ?_⟩
        rw [← sq]
        exact (algebraMap F K).injective hΔ_sq
      obtain ⟨b, hb⟩ := exists_orthonormal_of_isSquare_prod hq_odd m (Algebra.traceForm F E)
        (Algebra.traceForm_isSymm F) v d hortho hd_ne hsq_prod
      refine ⟨b, ?_⟩
      rw [Module.Basis.isSelfDual_iff]
      ext i j
      rw [Algebra.traceMatrix_apply, hb i j, Matrix.one_apply]

private lemma finrank_zmod_galoisField (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    Module.finrank (ZMod p) (GaloisField p n) = n := by
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = Fintype.card (ZMod p) ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn, ZMod.card]
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := GaloisField p n)] at hcard
  exact Nat.pow_right_injective (Fintype.one_lt_card : 1 < Fintype.card (ZMod p)) hcard

/-- `𝔽_9` has no self-dual `𝔽_3`-basis, since `q = 3` is odd and `m = 2` is even. -/
theorem not_exists_isSelfDualBasis_zmod3_gf9 :
    ¬ ∃ b : Module.Basis (Fin 2) (ZMod 3) (GaloisField 3 2), b.IsSelfDual (ZMod 3) := by
  rintro ⟨b, hb⟩
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
    finrank_zmod_galoisField 3 2 (by decide)
  have hex : ∃ b' : Module.Basis (Fin (Module.finrank (ZMod 3) (GaloisField 3 2)))
      (ZMod 3) (GaloisField 3 2), b'.IsSelfDual (ZMod 3) :=
    ⟨b.reindex (finCongr hfin.symm), hb.reindex _⟩
  rw [exists_isSelfDualBasis_iff, hfin, ZMod.card] at hex
  rcases hex with hev | ⟨_, h2⟩
  · revert hev; decide
  · revert h2; decide

/-- `𝔽_4` admits a self-dual `𝔽_2`-basis, since `q = 2` is even. -/
theorem exists_isSelfDualBasis_zmod2_gf4 :
    ∃ b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2), b.IsSelfDual (ZMod 2) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    finrank_zmod_galoisField 2 2 (by decide)
  have hex : ∃ b' : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 2)))
      (ZMod 2) (GaloisField 2 2), b'.IsSelfDual (ZMod 2) := by
    rw [exists_isSelfDualBasis_iff, ZMod.card]
    exact Or.inl (by decide)
  obtain ⟨b', hb'⟩ := hex
  exact ⟨b'.reindex (finCongr hfin), hb'.reindex _⟩

end FiniteField
