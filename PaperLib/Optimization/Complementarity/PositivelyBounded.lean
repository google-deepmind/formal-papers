module

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Data.List.TFAE

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positively Bounded Principal Minors, Gale–Nikaido, Cottle, and Berman–Plemmons

Positively bounded principal minors, coordinate Jacobian matrices, the Gale–Nikaido univalence
theorem, Cottle's theorem (1966) for nonlinear complementarity problems, and the Berman–Plemmons
linear complementarity characterization of P-matrices.

## Main declarations

- `Matrix.HasPositivelyBoundedPrincipalMinors`, `Matrix.hasPositivelyBoundedPrincipalMinors_def`,
  `Matrix.hasPositivelyBoundedPrincipalMinors_iff`,
  `Matrix.HasPositivelyBoundedPrincipalMinors.isPMatrix`,
  `Matrix.HasPositivelyBoundedPrincipalMinors.submatrix_injective`,
  `Matrix.HasPositivelyBoundedPrincipalMinors.transpose`,
  `Matrix.IsPMatrix.exists_hasPositivelyBoundedPrincipalMinors`.
- `Matrix.IsSymm.posDef_of_isPMatrix`, `Matrix.IsSymm.isPMatrix_iff_posDef`,
  `Matrix.IsPMatrix.exists_pos_mulVec_pos`.
- `Complementarity.jacobianMatrix`, `Complementarity.jacobianMatrix_def`,
  `Complementarity.jacobianMatrix_apply`, `Complementarity.jacobianMatrix_mulVec`,
  `Complementarity.jacobianMatrix_of_hasFDerivAt`, `Complementarity.jacobianMatrix_affine`.
- `Complementarity.exists_mul_sub_pos_of_isPMatrix_jacobian`,
  `Complementarity.exists_mul_sub_pos_on_nonneg_of_isPMatrix_jacobian`,
  `Complementarity.eq_of_isNCPSolution_of_isPMatrix_jacobian`,
  `Complementarity.existsUnique_isNCPSolution_of_hasPositivelyBoundedPrincipalMinors`.
- `Matrix.IsPMatrix.existsUnique_isLCPSolution`,
  `Matrix.isPMatrix_of_forall_subsingleton_isLCPSolution`,
  `Matrix.isPMatrix_of_forall_existsUnique_isLCPSolution`,
  `Matrix.isPMatrix_iff_forall_existsUnique_isLCPSolution`, `Matrix.isPMatrix_tfae`.
- `Matrix.exists_hasPositivelyBoundedPrincipalMinors_not_isSymm_fin_two`,
  `Matrix.exists_not_hasPositivelyBoundedPrincipalMinors_fin_two`.

## References

* Maolin Che, Liqun Qi, Yimin Wei, *Positive Definite Tensors to Nonlinear Complementarity
  Problems*, arXiv:1501.02546 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Topology

/-! ### Positively bounded principal minors, symmetric P-matrices, and Gale–Nikaido Lemma 1 -/

namespace Matrix

section PosBoundedMinors

variable {ι κ : Type*} [DecidableEq ι]

/-- `M` has **positively bounded principal minors** with parameter `δ` if every nonempty finite
principal minor satisfies `δ ≤ M.principalMinor s ≤ δ⁻¹`. -/
def HasPositivelyBoundedPrincipalMinors (M : Matrix ι ι ℝ) (δ : ℝ) : Prop :=
  ∀ s : Finset ι, s.Nonempty → δ ≤ M.principalMinor s ∧ M.principalMinor s ≤ δ⁻¹

/-- Definitional expansion of `Matrix.HasPositivelyBoundedPrincipalMinors`. -/
theorem hasPositivelyBoundedPrincipalMinors_def (M : Matrix ι ι ℝ) (δ : ℝ) :
    M.HasPositivelyBoundedPrincipalMinors δ ↔
      ∀ s : Finset ι, s.Nonempty → δ ≤ M.principalMinor s ∧ M.principalMinor s ≤ δ⁻¹ := Iff.rfl

/-- Unfolding characterization of `Matrix.HasPositivelyBoundedPrincipalMinors`. -/
@[simp, grind =]
theorem hasPositivelyBoundedPrincipalMinors_iff {M : Matrix ι ι ℝ} {δ : ℝ} :
    M.HasPositivelyBoundedPrincipalMinors δ ↔
      ∀ s : Finset ι, s.Nonempty → δ ≤ M.principalMinor s ∧ M.principalMinor s ≤ δ⁻¹ := Iff.rfl

/-- Any matrix with positively bounded principal minors for some `0 < δ` is a P-matrix. -/
theorem HasPositivelyBoundedPrincipalMinors.isPMatrix {M : Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hM : M.HasPositivelyBoundedPrincipalMinors δ) : M.IsPMatrix :=
  fun s hs ↦ hδ.trans_le (hM s hs).1

/-- Any principal submatrix along an injective map inherits positively bounded principal minors. -/
theorem HasPositivelyBoundedPrincipalMinors.submatrix_injective [DecidableEq κ] {M : Matrix ι ι ℝ}
    {δ : ℝ} (hM : M.HasPositivelyBoundedPrincipalMinors δ) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).HasPositivelyBoundedPrincipalMinors δ := fun s hs ↦ by
  let emb : κ ↪ ι := ⟨e, he⟩
  change δ ≤ (M.submatrix emb emb).principalMinor s ∧ (M.submatrix emb emb).principalMinor s ≤ δ⁻¹
  rw [principalMinor_submatrix M emb s]; exact hM (s.map emb) (Finset.Nonempty.map hs)

/-- Transposition preserves `Matrix.HasPositivelyBoundedPrincipalMinors`. -/
theorem HasPositivelyBoundedPrincipalMinors.transpose {M : Matrix ι ι ℝ} {δ : ℝ}
    (hM : M.HasPositivelyBoundedPrincipalMinors δ) : Mᵀ.HasPositivelyBoundedPrincipalMinors δ :=
  fun s hs ↦ by rw [principalMinor_transpose]; exact hM s hs

/-- Every finite real P-matrix has positively bounded principal minors for some `δ ∈ (0, 1)`. -/
theorem IsPMatrix.exists_hasPositivelyBoundedPrincipalMinors [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.IsPMatrix) : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, M.HasPositivelyBoundedPrincipalMinors δ := by
  let _ := Fintype.ofFinite ι
  let vals : Finset ℝ := insert (1 / 2 : ℝ) ((Finset.univ.filter Finset.Nonempty).image
    fun s ↦ min (M.principalMinor s) (M.principalMinor s)⁻¹)
  let δ : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hδ : 0 < δ := (Finset.lt_min'_iff vals _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · norm_num
    · rcases Finset.mem_image.mp hxS with ⟨s, hs, rfl⟩
      have hsp := hM.principalMinor_pos (Finset.mem_filter.mp hs).2
      exact lt_min hsp (inv_pos.mpr hsp)
  have hhalf : δ ≤ (1 / 2 : ℝ) := Finset.min'_le vals _ (Finset.mem_insert_self _ _)
  refine ⟨δ, ⟨hδ, by linarith⟩, fun s hs ↦ ?_⟩
  have hle : δ ≤ min (M.principalMinor s) (M.principalMinor s)⁻¹ := Finset.min'_le vals _ <|
    Finset.mem_insert_of_mem <| Finset.mem_image_of_mem _ <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  exact ⟨hle.trans (min_le_left _ _),
    (le_inv_comm₀ (hM.principalMinor_pos hs) hδ).mpr (hle.trans (min_le_right _ _))⟩

/-- Every real symmetric P-matrix on a finite index type is positive definite. -/
theorem IsSymm.posDef_of_isPMatrix [Finite ι] {M : Matrix ι ι ℝ}
    (hS : M.IsSymm) (hP : M.IsPMatrix) : M.PosDef := by
  let _ := Fintype.ofFinite ι
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hS
  refine hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  obtain ⟨k, hk⟩ := hP.exists_mul_mulVec_pos
    ((WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i))
  rw [hH.mulVec_eigenvectorBasis i, Pi.smul_apply, smul_eq_mul, mul_left_comm] at hk
  exact pos_of_mul_pos_left hk (mul_self_nonneg _)

/-- A real symmetric matrix on a finite index type is a P-matrix iff it is positive definite. -/
theorem IsSymm.isPMatrix_iff_posDef [Finite ι] {M : Matrix ι ι ℝ} (hS : M.IsSymm) :
    M.IsPMatrix ↔ M.PosDef := ⟨hS.posDef_of_isPMatrix, isPMatrix_of_posDef⟩

/-- **Gale–Nikaido linear lemma**: every finite real P-matrix `A` admits a vector `w ≥ 1`
(entrywise) such that `A *ᵥ w ≥ 1` (entrywise). -/
theorem IsPMatrix.exists_pos_mulVec_pos [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    ∃ w : ι → ℝ, (∀ i, 1 ≤ w i) ∧ (∀ i, 1 ≤ (A *ᵥ w) i) := by
  let D : Matrix (ι ⊕ ι) ι ℝ := Matrix.of fun r j ↦
    match r with | Sum.inl i => -(1 : Matrix ι ι ℝ) i j | Sum.inr i => -A i j
  have hno : ¬ ∃ u : ι ⊕ ι → ℝ, 0 ≤ u ∧ Dᵀ *ᵥ u = 0 ∧ u ⬝ᵥ (fun _ ↦ -1) < 0 := by
    rintro ⟨u, hu, hDu, hud⟩
    let u₁ : ι → ℝ := fun i ↦ u (Sum.inl i); let u₂ : ι → ℝ := fun i ↦ u (Sum.inr i)
    have hrel : ∀ j : ι, (Aᵀ *ᵥ u₂) j = -u₁ j := fun j ↦ by
      have hj := congrFun hDu j
      simp only [D, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_sum_type, neg_mul,
        Finset.sum_neg_distrib, Pi.zero_apply] at hj
      have h1 : (∑ i : ι, (1 : Matrix ι ι ℝ) i j * u₁ i) = u₁ j := by
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [one_apply_ne hij])
          (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
      change -(∑ i, (1 : Matrix ι ι ℝ) i j * u₁ i) + -(∑ i, A i j * u₂ i) = 0 at hj
      change ∑ i, A i j * u₂ i = -u₁ j; linarith
    have hsum : 0 < (∑ i : ι, u₁ i) + ∑ i : ι, u₂ i := by
      simp only [dotProduct, Fintype.sum_sum_type, mul_neg, mul_one, Finset.sum_neg_distrib] at hud
      change -(∑ i, u₁ i + ∑ i, u₂ i) < 0 at hud; linarith
    have hu₂ : u₂ ≠ 0 := fun h0 ↦ by
      have hu₁ : u₁ = 0 := funext fun j ↦ by
        have := hrel j; rw [h0, mulVec_zero, Pi.zero_apply] at this; change u₁ j = 0; linarith
      simp [h0, hu₁] at hsum
    obtain ⟨j, hj⟩ := hA.transpose.exists_mul_mulVec_pos hu₂
    rw [hrel j] at hj; linarith [mul_nonneg (hu (Sum.inr j)) (hu (Sum.inl j))]
  obtain ⟨w, hw⟩ := (D.exists_mulVec_le_iff_not_exists_dual fun _ ↦ -1).mpr hno
  refine ⟨w, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hw (Sum.inl i)
    have hv : (D *ᵥ w) (Sum.inl i) = -w i := by
      simp only [D, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib]
      change -(1 *ᵥ w) i = -w i; rw [one_mulVec]
    linarith
  · have h1 := hw (Sum.inr i)
    have hv : (D *ᵥ w) (Sum.inr i) = -(A *ᵥ w) i := by
      simp [D, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    linarith

private def eraseSumUnitEquiv (s : Finset ι) {k : ι} (hk : k ∈ s) : ↥(s.erase k) ⊕ Unit ≃ s where
  toFun | Sum.inl x => ⟨x.val, Finset.mem_of_mem_erase x.property⟩ | Sum.inr () => ⟨k, hk⟩
  invFun x := if hx : x.val =
      k then Sum.inr () else Sum.inl ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
  left_inv | Sum.inl x => by simp [Finset.ne_of_mem_erase x.property] | Sum.inr () => by simp
  right_inv x := by
    by_cases hx : x.val = k
    · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
    · simp [hx]

private lemma principalMinor_updateRow_single_self (M : Matrix ι ι ℝ) {s : Finset ι} {k : ι}
    (hk : k ∈ s) :
    (M.updateRow k (Pi.single k 1)).principalMinor s = M.principalMinor (s.erase k) := by
  let e := eraseSumUnitEquiv s hk
  rw [principalMinor_def, ← det_submatrix_equiv_self e]
  have hblocks : ((M.updateRow k (Pi.single k 1)).submatrix
      (Subtype.val : s → ι) Subtype.val).submatrix e e =
      fromBlocks (M.submatrix (Subtype.val : ↥(s.erase k) → ι) Subtype.val)
        (of fun (r : s.erase k) (_ : Unit) ↦ M r.val k) 0 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · simp [e, eraseSumUnitEquiv, updateRow_ne (Finset.ne_of_mem_erase r.property)]
    · simp [e, eraseSumUnitEquiv, updateRow_ne (Finset.ne_of_mem_erase r.property)]
    · simp [e, eraseSumUnitEquiv, updateRow_self, Pi.single_eq_of_ne
        (Finset.ne_of_mem_erase c.property)]
    · simp [e, eraseSumUnitEquiv, updateRow_self]
  rw [hblocks, det_fromBlocks_zero₂₁, det_one, mul_one, ← principalMinor_def]

private lemma isPMatrix_updateRow_linear {M : Matrix ι ι ℝ} {k : ι} {a b : ℝ} (hP : M.IsPMatrix)
    (h : ∀ s : Finset ι, k ∈ s →
      0 < a * M.principalMinor s + b * M.principalMinor (s.erase k)) :
    (M.updateRow k (a • M k + b • Pi.single k 1)).IsPMatrix := fun s hs ↦ by
  by_cases hk : k ∈ s
  · have htr : ∀ v : ι → ℝ, (M.updateRow k v)ᵀ = Mᵀ.updateCol k v := fun v ↦ by
      ext i j; by_cases h : j = k
      · subst h; simp
      · simp [h]
    rw [← principalMinor_transpose, htr, Mᵀ.principalMinor_updateCol_add hk,
      Mᵀ.principalMinor_updateCol_smul hk, Mᵀ.principalMinor_updateCol_smul hk,
      ← htr (M k), ← htr (Pi.single k 1), principalMinor_transpose, principalMinor_transpose,
      updateRow_eq_self, principalMinor_updateRow_single_self M hk]
    exact h s hk
  · have heq : (M.updateRow k (a • M k + b • Pi.single k 1)).principalMinor s =
        M.principalMinor s := by
      rw [principalMinor_def, principalMinor_def]; congr 1; ext r c
      simp [updateRow_ne (show (r : ι) ≠ k from fun h ↦ hk (h ▸ r.property))]
    rw [heq]; exact hP s hs

private lemma isPMatrix_updateRow_sub_single {M : Matrix ι ι ℝ} {δ ε : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hM : M.HasPositivelyBoundedPrincipalMinors δ)
    (hε₀ : 0 < ε) (hε : ε < δ ^ 2) (k : ι) :
    (M.updateRow k ((1 : ℝ) • M k + (-ε) • Pi.single k 1)).IsPMatrix :=
  isPMatrix_updateRow_linear (hM.isPMatrix hδ.1) fun s hk ↦ by
    have he_hi : M.principalMinor (s.erase k) ≤ δ⁻¹ := (s.erase k).eq_empty_or_nonempty.elim
      (fun h ↦ by rw [h, principalMinor_empty]; exact (one_le_inv₀ hδ.1).mpr hδ.2.le)
      fun hne ↦ (hM _ hne).2
    have hlt : ε * δ⁻¹ < δ := by rwa [mul_inv_lt_iff₀ hδ.1, ← sq]
    linarith [(hM s ⟨k, hk⟩).1, mul_le_mul_of_nonneg_left he_hi hε₀.le]

private lemma isPMatrix_updateRow_neg_add_single {M : Matrix ι ι ℝ} {δ C : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hM : M.HasPositivelyBoundedPrincipalMinors δ)
    (hC : δ⁻¹ ^ 2 < C) (k : ι) :
    (M.updateRow k ((-1 : ℝ) • M k + C • Pi.single k 1)).IsPMatrix :=
  isPMatrix_updateRow_linear (hM.isPMatrix hδ.1) fun s hk ↦ by
    have he_lo : δ ≤ M.principalMinor (s.erase k) := (s.erase k).eq_empty_or_nonempty.elim
      (fun h ↦ by rw [h, principalMinor_empty]; exact hδ.2.le) fun hne ↦ (hM _ hne).1
    have hlt : δ⁻¹ < C * δ := by
      have := mul_lt_mul_of_pos_right hC hδ.1
      have : δ⁻¹ ^ 2 * δ = δ⁻¹ := by field_simp [hδ.1.ne']
      linarith
    linarith [(hM s ⟨k, hk⟩).2, mul_le_mul_of_nonneg_left he_lo ((sq_nonneg δ⁻¹).trans_lt hC).le]

end PosBoundedMinors

end Matrix

/-! ### Coordinate Jacobian matrix, Gale–Nikaido theorem, and Cottle's Lemma 1 -/

namespace Complementarity

open Matrix

section Jacobian

variable {ι : Type*} [DecidableEq ι]

/-- The **Jacobian matrix** of `F : (ι → ℝ) → (ι → ℝ)` at `x`, with `(i, j)`-entry
`fderiv ℝ F x (Pi.single j 1) i`. -/
noncomputable def jacobianMatrix (F : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ F x (Pi.single j 1) i

/-- Definitional expansion of `Complementarity.jacobianMatrix`. -/
theorem jacobianMatrix_def (F : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    jacobianMatrix F x = Matrix.of fun i j ↦ fderiv ℝ F x (Pi.single j 1) i := rfl

/-- Componentwise evaluation of `Complementarity.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_apply (F : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i j : ι) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := rfl

/-- Explicit Jacobian formula when `F` admits Fréchet derivative `L` at `x`. -/
theorem jacobianMatrix_of_hasFDerivAt {F : (ι → ℝ) → (ι → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {x : ι → ℝ} (hL : HasFDerivAt F L x) :
    jacobianMatrix F x = Matrix.of fun i j ↦ L (Pi.single j 1) i := by
  ext i j; rw [jacobianMatrix_apply, hL.fderiv]; rfl

/-- Matrix-vector multiplication by `jacobianMatrix F x` reproduces `fderiv ℝ F x`. -/
theorem jacobianMatrix_mulVec [Fintype ι] (F : (ι → ℝ) → (ι → ℝ)) (x v : ι → ℝ) :
    jacobianMatrix F x *ᵥ v = fderiv ℝ F x v := by
  ext i; conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [mulVec, dotProduct, jacobianMatrix_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The Jacobian matrix of an affine map `v ↦ M *ᵥ v + q` equals `M` everywhere. -/
theorem jacobianMatrix_affine [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    jacobianMatrix (fun v ↦ M *ᵥ v + q) x = M := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hL : HasFDerivAt (fun v ↦ M *ᵥ v + q) L x := L.hasFDerivAt.add_const q
  rw [jacobianMatrix_of_hasFDerivAt hL]; ext i j; simp [L]

end Jacobian

section GaleNikaido

private lemma jacobianMatrix_signFlip {n : ℕ} (s : Fin n → ℝ)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (fun j ↦ s j * z j)) :
    DifferentiableAt ℝ (fun w i ↦ s i * F (fun j ↦ s j * w j) i) z ∧
      jacobianMatrix (fun w i ↦ s i * F (fun j ↦ s j * w j) i) z =
        Matrix.of fun i j ↦ s i * (jacobianMatrix F (fun k ↦ s k * z k) i j * s j) := by
  let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (diagonal s).mulVecLin.toContinuousLinearMap
  have hS : ∀ w i, S w i = s i * w i := fun w i ↦ mulVec_diagonal s w i
  have hfun : (fun w i ↦ s i * F (fun j ↦ s j * w j) i) = fun w ↦ S (F (S w)) := by
    ext w i; rw [hS]; congr 1; exact congrFun (congrArg F (funext fun j ↦ (hS w j).symm)) i
  have hSz : S z = fun j ↦ s j * z j := funext fun j ↦ hS z j
  have hcomp : HasFDerivAt (fun w ↦ S (F (S w))) (S.comp ((fderiv ℝ F (S z)).comp S)) z :=
    S.hasFDerivAt.comp z ((hSz ▸ hF).hasFDerivAt.comp z S.hasFDerivAt)
  rw [hfun]; refine ⟨hcomp.differentiableAt, ?_⟩
  rw [jacobianMatrix_of_hasFDerivAt hcomp]; ext i j
  have h1 : S (Pi.single j (1 : ℝ)) = s j • Pi.single j (1 : ℝ) := by
    ext k; rw [hS]; by_cases h : k = j <;> simp [h]
  simp only [of_apply, ContinuousLinearMap.comp_apply, h1, map_smul, hS, Pi.smul_apply,
    smul_eq_mul, jacobianMatrix_apply, hSz]; ring

private lemma jacobianMatrix_insertNth {n : ℕ} (k : Fin (n + 1)) (c : ℝ)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {u : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (k.insertNth (α := fun _ ↦ ℝ) c u)) :
    DifferentiableAt ℝ (fun v ↦ k.removeNth (F (k.insertNth (α := fun _ ↦ ℝ) c v))) u ∧
      jacobianMatrix (fun v ↦ k.removeNth (F (k.insertNth (α := fun _ ↦ ℝ) c v))) u =
        (jacobianMatrix F (k.insertNth (α := fun _ ↦ ℝ) c u)).submatrix
          k.succAbove k.succAbove := by
  let insCLM : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ k.insertNth (α := fun _ ↦ ℝ) (0 : ℝ) x
      map_add' := fun _ _ ↦ by ext r; exact Fin.succAboveCases k (by simp) (fun _ ↦ by simp) r
      map_smul' := fun _ _ ↦ by ext r; exact Fin.succAboveCases k (by simp) (fun _ ↦ by simp) r }
  let remCLM : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ k.removeNth (α := fun _ ↦ ℝ) v
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hins : ∀ v, k.insertNth (α := fun _ ↦ ℝ) c v =
      insCLM v + k.insertNth (α := fun _ ↦ ℝ) c 0 := fun _ ↦ by
    ext r; exact Fin.succAboveCases k (by simp [insCLM]) (fun _ ↦ by simp [insCLM]) r
  have hcomp : HasFDerivAt (fun v ↦ remCLM (F (k.insertNth (α := fun _ ↦ ℝ) c v)))
      (remCLM.comp ((fderiv ℝ F (k.insertNth (α := fun _ ↦ ℝ) c u)).comp insCLM)) u :=
    remCLM.hasFDerivAt.comp u (hF.hasFDerivAt.comp u <|
      (insCLM.hasFDerivAt.add_const _).congr_of_eventuallyEq (Filter.Eventually.of_forall hins))
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [show (fun v ↦ k.removeNth (F (k.insertNth (α := fun _ ↦ ℝ) c v))) =
      fun v ↦ remCLM (F (k.insertNth (α := fun _ ↦ ℝ) c v)) from rfl,
    jacobianMatrix_of_hasFDerivAt hcomp]; ext i j
  have h1 : insCLM (Pi.single j (1 : ℝ)) = Pi.single (k.succAbove j) (1 : ℝ) := by
    ext r; refine Fin.succAboveCases k (by simp [insCLM]) (fun l ↦ ?_) r
    by_cases hlj : l = j
    · subst hlj; simp [insCLM]
    · simp [insCLM, hlj, Fin.succAbove_right_injective.ne hlj]
  simp only [of_apply, ContinuousLinearMap.comp_apply, h1, submatrix_apply, jacobianMatrix_apply]
  rfl

private lemma exists_radius_of_isPMatrix_jacobian {n : ℕ} {x : Fin (n + 1) → ℝ}
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hdiff : DifferentiableAt ℝ F x)
    (hP : (jacobianMatrix F x).IsPMatrix) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Fin (n + 1) → ℝ,
      x ≤ z → z ≠ x → ‖z - x‖ < r → ∃ i, 0 < F z i - F x i := by
  let M := jacobianMatrix F x
  let S₁ : Set (Fin (n + 1) → ℝ) := Set.Ici 0 ∩ Metric.sphere 0 1
  have hne : S₁.Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    simp [Finset.sup_const Finset.univ_nonempty]⟩
  let ψ : (Fin (n + 1) → ℝ) → ℝ := fun h ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M *ᵥ h) i
  have hψ : Continuous ψ := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    (continuous_apply i).comp M.mulVecLin.toContinuousLinearMap.continuous
  obtain ⟨h₀, hh₀, hh₀_min⟩ :=
    ((isCompact_sphere (0 : Fin (n + 1) → ℝ) 1).inter_left isClosed_Ici).exists_isMinOn
      hne hψ.continuousOn
  have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖h₀‖ = 1 := by simpa [Metric.mem_sphere] using hh₀.2
    rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨i₀, hi₀⟩ := hP.exists_mul_mulVec_pos hh₀_ne
  have hε : 0 < ψ h₀ := (pos_of_mul_pos_right hi₀ (hh₀.1 i₀)).trans_le
    (Finset.le_sup' (fun i ↦ (M *ᵥ h₀) i) (Finset.mem_univ i₀))
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.eventually_nhds_iff.mp (hdiff.hasFDerivAt.isLittleO.bound (half_pos hε))
  refine ⟨r, hr_pos, fun z hxz hne_z hnorm ↦ ?_⟩
  have hnv : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_z)
  let u : Fin (n + 1) → ℝ := ‖z - x‖⁻¹ • (z - x)
  have hu : u ∈ S₁ := ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hnv.le) (sub_nonneg.mpr (hxz i)), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']⟩
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ (M *ᵥ u) i)
  have hle : ψ h₀ ≤ ‖z - x‖⁻¹ * (M *ᵥ (z - x)) i := by
    simpa [u, mulVec_smul] using (hh₀_min hu).trans_eq hi_eq
  have hbound : ψ h₀ * ‖z - x‖ ≤ (M *ᵥ (z - x)) i :=
    (mul_le_mul_of_nonneg_right hle hnv.le).trans_eq (by field_simp [hnv.ne'])
  have hcoord : ‖(F z - F x - fderiv ℝ F x (z - x)) i‖ ≤ (ψ h₀ / 2) * ‖z - x‖ :=
    (norm_le_pi_norm _ i).trans (hr (by rwa [dist_eq_norm]))
  rw [← jacobianMatrix_mulVec, Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at hcoord
  have hlo := neg_le_of_abs_le hcoord
  exact ⟨i, by linarith [mul_pos (half_pos hε) hnv]⟩

private lemma galeNikaido_descent_dir {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.IsPMatrix) (g : Fin (n + 1) → ℝ) :
    ∃ h : Fin (n + 1) → ℝ, (∀ i, 0 ≤ h i) ∧ 0 < (∑ i, h i) ∧
      ∀ i, g i = 0 → 0 < (M *ᵥ h) i := by
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ g i = 0
  by_cases hI : I.Nonempty
  · let M_I : Matrix I I ℝ := M.submatrix (Subtype.val : I → Fin (n + 1)) Subtype.val
    obtain ⟨w, hw, hMw⟩ :=
      (show M_I.IsPMatrix from hM.submatrix_injective Subtype.val_injective).exists_pos_mulVec_pos
    let h : Fin (n + 1) → ℝ := fun i ↦ if hi : i ∈ I then w ⟨i, hi⟩ else 0
    have hnn : ∀ i, 0 ≤ h i := fun i ↦ by
      by_cases hi : i ∈ I <;> simp [h, hi]; linarith [hw ⟨i, hi⟩]
    refine ⟨h, hnn, ?_, fun i hi0 ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hI
      exact Finset.sum_pos' (fun i _ ↦ hnn i)
        ⟨i₀, Finset.mem_univ i₀, by simp only [h, hi₀, ↓reduceDIte]; linarith [hw ⟨i₀, hi₀⟩]⟩
    · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      have hval : (M *ᵥ h) i = (M_I *ᵥ w) ⟨i, hiI⟩ := by
        simp only [mulVec, dotProduct, M_I, submatrix_apply]
        have : ∑ j : I, M i j.val * w j = ∑ j : I, M i j.val * h j.val :=
          Finset.sum_congr rfl fun j _ ↦ by simp [h, j.property]
        rw [this, Finset.sum_coe_sort I (fun j ↦ M i j * h j)]
        exact (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [h, hj]).symm
      rw [hval]; linarith [hMw ⟨i, hiI⟩]
  · exact ⟨fun _ ↦ 1, fun _ ↦ zero_le_one,
      Finset.sum_pos (fun _ _ ↦ zero_lt_one) Finset.univ_nonempty,
      fun i hi0 ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩⟩ hI⟩

private lemma eventually_neg_along_ray {n : ℕ} {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    {x zStar h : Fin (n + 1) → ℝ} (hdiff : DifferentiableAt ℝ F zStar) {i : Fin (n + 1)}
    (h0 : F zStar i - F x i = 0) (hd : 0 < (jacobianMatrix F zStar *ᵥ h) i) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F (zStar - t • h) i - F x i < 0 := by
  have hnh : 0 < ‖h‖ := norm_pos_iff.mpr fun hzero ↦ by
    rw [hzero, mulVec_zero, Pi.zero_apply] at hd; linarith
  let d : ℝ := (jacobianMatrix F zStar *ᵥ h) i
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (hdiff.hasFDerivAt.isLittleO.bound (div_pos hd (mul_pos two_pos hnh)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr_pos hnh))]
    with t (ht_pos : 0 < t) ht_lt
  have hsub : zStar - t • h - zStar = -(t • h) := by abel
  have hnorm_eq : ‖zStar - t • h - zStar‖ = t * ‖h‖ := by
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hcoord : ‖(F (zStar - t • h) - F zStar -
      fderiv ℝ F zStar (zStar - t • h - zStar)) i‖ ≤ d / (2 * ‖h‖) * ‖zStar - t • h - zStar‖ :=
    (norm_le_pi_norm _ i).trans <|
      hr (by rw [dist_eq_norm, hnorm_eq]; exact (lt_div_iff₀ hnh).mp ht_lt)
  have hlin : fderiv ℝ F zStar (zStar - t • h - zStar) i = -(t * d) := by
    rw [hsub, map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← jacobianMatrix_mulVec]
  rw [Pi.sub_apply, Pi.sub_apply, hlin, hnorm_eq, Real.norm_eq_abs] at hcoord
  have hup := (le_abs_self _).trans hcoord
  rw [show d / (2 * ‖h‖) * (t * ‖h‖) = t * d / 2 by field_simp [hnh.ne']] at hup
  have hFz : F zStar i = F x i := sub_eq_zero.mp h0
  linarith [mul_pos ht_pos hd]

private lemma galeNikaido_ordered_step {n : ℕ}
    (ih : ∀ {a b : Fin n → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)},
      (∀ z ∈ Set.Icc a b, DifferentiableAt ℝ F z ∧ (jacobianMatrix F z).IsPMatrix) →
      ∀ {x y : Fin n → ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≠ y →
        ∃ i : Fin n, 0 < (y i - x i) * (F y i - F x i))
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {x y : Fin (n + 1) → ℝ}
    (hxy : x ≤ y) (hne : x ≠ y)
    (hF : ∀ z ∈ Set.Icc x y, DifferentiableAt ℝ F z ∧ (jacobianMatrix F z).IsPMatrix) :
    ∃ i : Fin (n + 1), 0 < (y i - x i) * (F y i - F x i) := by
  by_contra hno; push Not at hno
  have hface : ∀ {k : Fin (n + 1)} {w : Fin (n + 1) → ℝ}, w ∈ Set.Icc x y → w ≠ x → w k = x k →
      (∀ i, (w i - x i) * (F w i - F x i) ≤ 0) → False := by
    intro k w hw hwx hwk hprod
    let F' : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun u ↦ k.removeNth (F (k.insertNth (α := fun _ ↦ ℝ) (x k) u))
    have hF' : ∀ u ∈ Set.Icc (k.removeNth x) (k.removeNth y),
        DifferentiableAt ℝ F' u ∧ (jacobianMatrix F' u).IsPMatrix := fun u hu ↦ by
      have hins : k.insertNth (α := fun _ ↦ ℝ) (x k) u ∈ Set.Icc x y :=
        ⟨fun r ↦ Fin.succAboveCases k (by simp) (fun j ↦ by
            rw [Fin.insertNth_apply_succAbove]; exact hu.1 j) r,
          fun r ↦ Fin.succAboveCases k (by simp [hxy k]) (fun j ↦ by
            rw [Fin.insertNth_apply_succAbove]; exact hu.2 j) r⟩
      obtain ⟨hd, hP⟩ := hF _ hins; obtain ⟨hd', hJ'⟩ := jacobianMatrix_insertNth k (x k) hd
      exact ⟨hd', hJ' ▸ hP.submatrix_injective Fin.succAbove_right_injective⟩
    have hne' : k.removeNth x ≠ k.removeNth w := fun heq ↦ hwx <| by
      ext r; exact Fin.succAboveCases k hwk (fun j ↦ (congrFun heq j).symm) r
    obtain ⟨j, hj⟩ := ih hF' ⟨le_rfl, fun j ↦ hxy _⟩ ⟨fun j ↦ hw.1 _, fun j ↦ hw.2 _⟩ hne'
    have hwx_eq : k.insertNth (α := fun _ ↦ ℝ) (x k) (k.removeNth w) = w := by
      rw [← hwk]; exact Fin.insertNth_self_removeNth k w
    have hxx_eq : k.insertNth (α := fun _ ↦ ℝ) (x k) (k.removeNth x) = x :=
      Fin.insertNth_self_removeNth k x
    change 0 < (w (k.succAbove j) - x (k.succAbove j)) *
      (F (k.insertNth (α := fun _ ↦ ℝ) (x k) (k.removeNth w)) (k.succAbove j) -
        F (k.insertNth (α := fun _ ↦ ℝ) (x k) (k.removeNth x)) (k.succAbove j)) at hj
    rw [hwx_eq, hxx_eq] at hj; exact not_lt_of_ge (hprod (k.succAbove j)) hj
  by_cases heq_k : ∃ k : Fin (n + 1), y k = x k
  · obtain ⟨k, hk⟩ := heq_k; exact hface ⟨hxy, le_rfl⟩ hne.symm hk hno
  push Not at heq_k
  have hFy : ∀ i, F y i ≤ F x i := fun i ↦ sub_nonpos.mp <|
    nonpos_of_mul_nonpos_right (hno i) (sub_pos.mpr (lt_of_le_of_ne (hxy i) (Ne.symm (heq_k i))))
  let G : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z ↦ F z - F x
  have hG_cont : ContinuousOn G (Set.Icc x y) :=
    fun z hz ↦ ((hF z hz).1.continuousAt.sub continuousAt_const).continuousWithinAt
  obtain ⟨r, hr_pos, hr⟩ :=
    exists_radius_of_isPMatrix_jacobian (hF x ⟨le_rfl, hxy⟩).1 (hF x ⟨le_rfl, hxy⟩).2
  let K' : Set (Fin (n + 1) → ℝ) := (Set.Icc x y ∩ G ⁻¹' Set.Iic 0) ∩ {z | r ≤ ‖z - x‖}
  have hK' : IsCompact K' := isCompact_Icc.of_isClosed_subset
    ((hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    (Set.inter_subset_left.trans Set.inter_subset_left)
  have hr_ge : ∀ z ∈ Set.Icc x y, (∀ i, G z i ≤ 0) → z ≠ x → r ≤ ‖z - x‖ := by
    intro z hz hGz hzx; by_contra hlt_r
    obtain ⟨i, hi⟩ := hr z hz.1 hzx (not_le.mp hlt_r); exact not_lt_of_ge (hGz i) hi
  let sumCLM : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ∑ i : Fin (n + 1), ContinuousLinearMap.proj (R := ℝ) i
  have hsum_apply : ∀ u : Fin (n + 1) → ℝ, sumCLM u = ∑ i : Fin (n + 1), u i := fun u ↦ by
    simp [sumCLM]
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ := hK'.exists_isMinOn
    ⟨y, ⟨⟨hxy, le_rfl⟩, fun i ↦ sub_nonpos.mpr (hFy i)⟩,
      hr_ge y ⟨hxy, le_rfl⟩ (fun i ↦ sub_nonpos.mpr (hFy i)) hne.symm⟩
    sumCLM.continuous.continuousOn
  have hzStar_box : zStar ∈ Set.Icc x y := hzStar_mem.1.1
  have hzStar_G : ∀ i, G zStar i ≤ 0 := hzStar_mem.1.2
  have hzStar_ne : zStar ≠ x := fun h0 ↦ by
    have hle : r ≤ ‖zStar - x‖ := hzStar_mem.2; rw [h0, sub_self, norm_zero] at hle; linarith
  have hzStar_gt : ∀ i, x i < zStar i := fun i ↦ lt_of_le_of_ne (hzStar_box.1 i) fun heq ↦
    hface hzStar_box hzStar_ne heq.symm fun j ↦
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hzStar_box.1 j)) (hzStar_G j)
  obtain ⟨h, hh_nn, hh_sum, hh_pos⟩ := galeNikaido_descent_dir (hF zStar hzStar_box).2 (G zStar)
  have hγ : Continuous (fun t : ℝ ↦ zStar - t • h) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hev_box : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin (n + 1), x i < (zStar - t • h) i :=
    Filter.eventually_all.mpr fun i ↦ nhdsWithin_le_nhds <|
      ((continuous_apply i).comp hγ).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using hzStar_gt i))
  have hev_G : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin (n + 1), G (zStar - t • h) i < 0 :=
    Filter.eventually_all.mpr fun i ↦ (hzStar_G i).lt_or_eq.elim
      (fun hlt_i ↦ by
        have hG_at : ContinuousAt G zStar :=
          (hF zStar hzStar_box).1.continuousAt.sub continuousAt_const
        have hc : ContinuousAt (fun t : ℝ ↦ G (zStar - t • h) i) 0 :=
          (continuous_apply i).continuousAt.comp (hG_at.comp_of_eq hγ.continuousAt (by simp))
        exact nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds (by simpa [zero_smul] using hlt_i))))
      fun heq_i ↦ eventually_neg_along_ray (hF zStar hzStar_box).1 heq_i (hh_pos i heq_i)
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht_pos, ht_box⟩, ht_G⟩ := ((hpos_ev.and hev_box).and hev_G).exists
  let z : Fin (n + 1) → ℝ := zStar - t • h
  have hz_box : z ∈ Set.Icc x y := ⟨fun i ↦ (ht_box i).le, fun i ↦ by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hzStar_box.2 i, mul_nonneg ht_pos.le (hh_nn i)]⟩
  have hz_mem : z ∈ K' := ⟨⟨hz_box, fun i ↦ (ht_G i).le⟩, hr_ge z hz_box (fun i ↦ (ht_G i).le)
    (fun h0 ↦ ne_of_gt (ht_box ⟨0, Nat.succ_pos n⟩) (congrFun h0 ⟨0, Nat.succ_pos n⟩))⟩
  have hsum_eq : sumCLM z = sumCLM zStar - t * sumCLM h := by
    rw [show z = zStar - t • h from rfl, map_sub, map_smul, smul_eq_mul]
  rw [← hsum_apply h] at hh_sum
  exact not_lt_of_ge (hzStar_min hz_mem) (by linarith [mul_pos ht_pos hh_sum])

/-- **Gale–Nikaido theorem**: if `F : (Fin n → ℝ) → (Fin n → ℝ)` is differentiable on a closed
coordinate rectangle `Set.Icc a b` and its Jacobian matrix is a P-matrix everywhere on
`Set.Icc a b`, then for any distinct `x, y ∈ Set.Icc a b` there exists `i : Fin n` with
`0 < (y i - x i) * (F y i - F x i)`. -/
theorem exists_mul_sub_pos_of_isPMatrix_jacobian {n : ℕ} {a b : Fin n → ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ F z ∧ (jacobianMatrix F z).IsPMatrix)
    {x y : Fin n → ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hne : x ≠ y) :
    ∃ i : Fin n, 0 < (y i - x i) * (F y i - F x i) := by
  induction n with
  | zero => exact absurd (Subsingleton.elim x y) hne
  | succ n ih =>
    let s : Fin (n + 1) → ℝ := fun i ↦ if x i ≤ y i then 1 else -1
    have hs_sq : ∀ i, s i ^ 2 = 1 := fun i ↦ by by_cases h : x i ≤ y i <;> simp [s, h]
    let x' : Fin (n + 1) → ℝ := fun i ↦ s i * x i
    let y' : Fin (n + 1) → ℝ := fun i ↦ s i * y i
    let F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun w i ↦ s i * F (fun j ↦ s j * w j) i
    have hxy' : x' ≤ y' := fun i ↦ by by_cases h : x i ≤ y i <;> simp [x', y', s, h]; linarith
    have hne' : x' ≠ y' := fun heq ↦ hne <| funext fun i ↦ by
      have hi := congrFun heq i; by_cases h : x i ≤ y i <;> simpa [x', y', s, h] using hi
    have hF' : ∀ w ∈ Set.Icc x' y', DifferentiableAt ℝ F' w ∧ (jacobianMatrix F' w).IsPMatrix := by
      intro w hw
      have hSw : (fun j ↦ s j * w j) ∈ Set.Icc a b :=
        ⟨fun i ↦ by
          by_cases h : x i ≤ y i
          · have h1 := hw.1 i; simp [x', s, h] at h1 ⊢; linarith [hx.1 i]
          · have h2 := hw.2 i; simp [y', s, h] at h2 ⊢; linarith [hy.1 i],
         fun i ↦ by
          by_cases h : x i ≤ y i
          · have h2 := hw.2 i; simp [y', s, h] at h2 ⊢; linarith [hy.2 i]
          · have h1 := hw.1 i; simp [x', s, h] at h1 ⊢; linarith [hx.2 i]⟩
      obtain ⟨hd, hP⟩ := hF _ hSw; obtain ⟨hd', hJ'⟩ := jacobianMatrix_signFlip s hd
      refine ⟨hd', hJ' ▸ fun t ht ↦ ?_⟩
      have hreg : ∀ i : t, IsRegular (s i.val) := fun i ↦ isRegular_iff_ne_zero.mpr fun h0 ↦ by
        have := hs_sq i.val; rw [h0] at this; norm_num at this
      rw [principalMinor_eq_of_diagonal_intertwining (B := jacobianMatrix F _) (d := s) t hreg
        fun i j ↦ by
          simp only [of_apply]
          calc s i.val * (jacobianMatrix F _ i.val j.val * s j.val) * s j.val
              = s i.val * jacobianMatrix F _ i.val j.val * s j.val ^ 2 := by ring
            _ = s i.val * jacobianMatrix F _ i.val j.val := by rw [hs_sq j.val, mul_one]]
      exact hP.principalMinor_pos ht
    obtain ⟨i, hi⟩ := galeNikaido_ordered_step (fun {_ _ _} hF₀ {_ _} hx₀ hy₀ hne₀ ↦
      ih hF₀ hx₀ hy₀ hne₀) hxy' hne' hF'
    have hinv : ∀ u : Fin (n + 1) → ℝ, (fun j ↦ s j * (s j * u j)) = u := fun u ↦
      funext fun j ↦ by rw [← mul_assoc, ← sq, hs_sq j, one_mul]
    refine ⟨i, ?_⟩; simp only [F', x', y', hinv] at hi
    have hprod : (s i * y i - s i * x i) * (s i * F y i - s i * F x i) =
        s i ^ 2 * ((y i - x i) * (F y i - F x i)) := by ring
    rwa [hprod, hs_sq i, one_mul] at hi

/-- Gale–Nikaido theorem specialized to the nonnegative orthant `{z : Fin n → ℝ | ∀ i, 0 ≤ z i}`.
-/
theorem exists_mul_sub_pos_on_nonneg_of_isPMatrix_jacobian {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      DifferentiableAt ℝ F z ∧ (jacobianMatrix F z).IsPMatrix)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hne : x ≠ y) :
    ∃ i : Fin n, 0 < (y i - x i) * (F y i - F x i) :=
  exists_mul_sub_pos_of_isPMatrix_jacobian (a := 0) (b := fun i ↦ max (x i) (y i))
    (fun z hz ↦ hF z fun i ↦ hz.1 i) ⟨hx, fun _ ↦ le_max_left _ _⟩
    ⟨hy, fun _ ↦ le_max_right _ _⟩ hne

/-- **Global NCP uniqueness under P-matrix Jacobian**: if `F` is differentiable on the nonnegative
orthant with P-matrix Jacobian everywhere there, then `NCP(F)` has at most one solution. -/
theorem eq_of_isNCPSolution_of_isPMatrix_jacobian {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      DifferentiableAt ℝ F z ∧ (jacobianMatrix F z).IsPMatrix)
    {x y : Fin n → ℝ} (hx : IsNCPSolution F x) (hy : IsNCPSolution F y) : x = y := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_mul_sub_pos_on_nonneg_of_isPMatrix_jacobian hF hx.1 hy.1 hne
  have hprod : (y i - x i) * (F y i - F x i) = -(y i * F x i + x i * F y i) := by
    linear_combination hy.2.2 i + hx.2.2 i
  linarith [mul_nonneg (hy.1 i) (hx.2.1 i), mul_nonneg (hx.1 i) (hy.2.1 i)]

end GaleNikaido

/-! ### Cottle's theorem (1966) -/

section Cottle

private lemma snoc_nonneg_iff {n : ℕ} {y : Fin n → ℝ} {z : ℝ} :
    (∀ i : Fin (n + 1), 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) y z i) ↔
      (∀ j : Fin n, 0 ≤ y j) ∧ 0 ≤ z :=
  ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last n)⟩,
    fun ⟨hy, hz⟩ i ↦ Fin.lastCases (by simpa using hz) (fun j ↦ by simpa using hy j) i⟩

private lemma jacobianMatrix_updateLast {n : ℕ} {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    {x : Fin (n + 1) → ℝ} (hF : DifferentiableAt ℝ F x) (a b : ℝ) :
    let Fp : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦
      Function.update (F u) (Fin.last n) (a * F u (Fin.last n) + b * u (Fin.last n))
    DifferentiableAt ℝ Fp x ∧
      jacobianMatrix Fp x = (jacobianMatrix F x).updateRow (Fin.last n)
        (a • jacobianMatrix F x (Fin.last n) + b • Pi.single (Fin.last n) 1) := by
  let R : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.proj (R := ℝ) (Fin.last n)).smulRight
      ((a - 1) • Pi.single (Fin.last n) (1 : ℝ))
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (Fin.last n)).smulRight
      (b • Pi.single (Fin.last n) (1 : ℝ))
  have hfun : (fun u ↦ Function.update (F u) (Fin.last n)
      (a * F u (Fin.last n) + b * u (Fin.last n))) = fun u ↦ R (F u) + L u := by
    ext u i; by_cases h : i = Fin.last n
    · subst h; simp [R, L]; ring
    · simp [R, L, h]
  have hd : HasFDerivAt (fun u ↦ R (F u) + L u) (R.comp (fderiv ℝ F x) + L) x :=
    (R.hasFDerivAt.comp x hF.hasFDerivAt).add L.hasFDerivAt
  refine ⟨by rw [hfun]; exact hd.differentiableAt, ?_⟩
  rw [hfun, jacobianMatrix_of_hasFDerivAt hd]; ext i j
  by_cases hi : i = Fin.last n
  · subst hi; by_cases hj : j = Fin.last n
    · subst hj; simp [R, L]; ring
    · simp [R, L, hj]; ring
  · simp [R, L, hi]

private lemma cottle_pert_last_pos {n : ℕ} {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    {y₁ y₂ : Fin n → ℝ} {z₁ z₂ a b : ℝ} (hz₁ : 0 ≤ z₁) (hz_lt : z₁ < z₂)
    (hy₁ : IsNCPSolution (fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z₁))) y₁)
    (hy₂ : IsNCPSolution (fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z₂))) y₂)
    (hdiff : ∀ u : Fin (n + 1) → ℝ, (∀ i, 0 ≤ u i) → DifferentiableAt ℝ F u)
    (hP : ∀ u : Fin (n + 1) → ℝ, (∀ i, 0 ≤ u i) →
      ((jacobianMatrix F u).updateRow (Fin.last n)
        (a • jacobianMatrix F u (Fin.last n) + b • Pi.single (Fin.last n) 1)).IsPMatrix) :
    0 < a * (F (Fin.snoc (α := fun _ ↦ ℝ) y₂ z₂) (Fin.last n) -
      F (Fin.snoc (α := fun _ ↦ ℝ) y₁ z₁) (Fin.last n)) + b * (z₂ - z₁) := by
  let x₁ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) y₁ z₁
  let x₂ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) y₂ z₂
  let Fp : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦
    Function.update (F u) (Fin.last n) (a * F u (Fin.last n) + b * u (Fin.last n))
  have hFp : ∀ u, (∀ i, 0 ≤ u i) → DifferentiableAt ℝ Fp u ∧ (jacobianMatrix Fp u).IsPMatrix :=
    fun u hu ↦ let ⟨hd, hJ⟩ := jacobianMatrix_updateLast (hdiff u hu) a b; ⟨hd, hJ ▸ hP u hu⟩
  obtain ⟨k, hk⟩ := exists_mul_sub_pos_on_nonneg_of_isPMatrix_jacobian hFp
    (snoc_nonneg_iff.mpr ⟨hy₁.1, hz₁⟩) (snoc_nonneg_iff.mpr ⟨hy₂.1, hz₁.trans hz_lt.le⟩)
    (fun h ↦ hz_lt.ne (by simpa [x₁, x₂] using congrFun h (Fin.last n)))
  refine Fin.lastCases ?_ (fun j ↦ ?_) k hk
  · intro hlast; simp only [Fp, Function.update_self, Fin.snoc_last] at hlast
    have hfac : (z₂ - z₁) * ((a * F x₂ (Fin.last n) + b * z₂) -
        (a * F x₁ (Fin.last n) + b * z₁)) =
        (z₂ - z₁) * (a * (F x₂ (Fin.last n) - F x₁ (Fin.last n)) + b * (z₂ - z₁)) := by ring
    exact pos_of_mul_pos_right (hfac ▸ hlast) (sub_pos.mpr hz_lt).le
  · intro hj; simp only [Fp, Function.update_of_ne (Fin.castSucc_lt_last j).ne] at hj
    have hprod : (y₂ j - y₁ j) * (Fin.init (F x₂) j - Fin.init (F x₁) j) =
        -(y₂ j * Fin.init (F x₁) j + y₁ j * Fin.init (F x₂) j) := by
      linear_combination hy₂.2.2 j + hy₁.2.2 j
    have h0 : (y₂ j - y₁ j) * (Fin.init (F x₂) j - Fin.init (F x₁) j) ≤ 0 := by
      linarith [mul_nonneg (hy₂.1 j) (hy₁.2.1 j), mul_nonneg (hy₁.1 j) (hy₂.2.1 j)]
    exact absurd hj (not_lt_of_ge (by simpa [x₁, x₂, Fin.init] using h0))

private lemma cottle_slope_bounds {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hdiff : ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 ≤ x i) → DifferentiableAt ℝ F x)
    (hmin : ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 ≤ x i) →
      (jacobianMatrix F x).HasPositivelyBoundedPrincipalMinors δ)
    {y₁ y₂ : Fin n → ℝ} {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz_lt : z₁ < z₂)
    (hy₁ : IsNCPSolution (fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z₁))) y₁)
    (hy₂ : IsNCPSolution (fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z₂))) y₂) :
    δ ^ 2 * (z₂ - z₁) ≤ F (Fin.snoc (α := fun _ ↦ ℝ) y₂ z₂) (Fin.last n) -
        F (Fin.snoc (α := fun _ ↦ ℝ) y₁ z₁) (Fin.last n) ∧
      F (Fin.snoc (α := fun _ ↦ ℝ) y₂ z₂) (Fin.last n) -
          F (Fin.snoc (α := fun _ ↦ ℝ) y₁ z₁) (Fin.last n) ≤
        δ⁻¹ ^ 2 * (z₂ - z₁) := by
  have hdz : 0 < z₂ - z₁ := sub_pos.mpr hz_lt
  set Δ : ℝ := F (Fin.snoc (α := fun _ ↦ ℝ) y₂ z₂) (Fin.last n) -
    F (Fin.snoc (α := fun _ ↦ ℝ) y₁ z₁) (Fin.last n)
  constructor
  · by_contra hbad; push Not at hbad
    have hlt : Δ / (z₂ - z₁) < δ ^ 2 := (div_lt_iff₀ hdz).mpr hbad
    set ε : ℝ := max (δ ^ 2 / 2) ((δ ^ 2 + Δ / (z₂ - z₁)) / 2)
    have hε₀ : 0 < ε := (half_pos (sq_pos_of_pos hδ.1)).trans_le (le_max_left _ _)
    have hε_lt : ε < δ ^ 2 := max_lt (by linarith [sq_pos_of_pos hδ.1]) (by linarith)
    have hpos := cottle_pert_last_pos (a := 1) (b := -ε) hz₁ hz_lt hy₁ hy₂ hdiff fun u hu ↦
      isPMatrix_updateRow_sub_single hδ (hmin u hu) hε₀ hε_lt (Fin.last n)
    have hdiv : ε < Δ / (z₂ - z₁) := (lt_div_iff₀ hdz).mpr (by linarith)
    linarith [le_max_right (δ ^ 2 / 2) ((δ ^ 2 + Δ / (z₂ - z₁)) / 2)]
  · by_contra hbad; push Not at hbad
    have hgt : δ⁻¹ ^ 2 < Δ / (z₂ - z₁) := (lt_div_iff₀ hdz).mpr hbad
    set C : ℝ := (δ⁻¹ ^ 2 + Δ / (z₂ - z₁)) / 2 with hC_def
    have hpos := cottle_pert_last_pos (a := -1) (b := C) hz₁ hz_lt hy₁ hy₂ hdiff fun u hu ↦
      isPMatrix_updateRow_neg_add_single hδ (hmin u hu) (by linarith) (Fin.last n)
    have hdiv : Δ / (z₂ - z₁) < C := (div_lt_iff₀ hdz).mpr (by linarith)
    linarith [hC_def]

/-- **Cottle's theorem (1966)**: if `δ ∈ (0, 1)` and `F : (Fin n → ℝ) → (Fin n → ℝ)` is
differentiable on the nonnegative orthant with Jacobian matrix satisfying
`HasPositivelyBoundedPrincipalMinors δ` everywhere on the nonnegative orthant, then `NCP(F)` admits
a unique solution. -/
theorem existsUnique_isNCPSolution_of_hasPositivelyBoundedPrincipalMinors {n : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hdiff : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → DifferentiableAt ℝ F x)
    (hmin : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      (jacobianMatrix F x).HasPositivelyBoundedPrincipalMinors δ) :
    ∃! x : Fin n → ℝ, IsNCPSolution F x := by
  induction n with
  | zero =>
    exact ⟨0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun x _ ↦ Subsingleton.elim x 0⟩
  | succ n ih =>
    have huniq : ∀ x y, IsNCPSolution F x → IsNCPSolution F y → x = y := fun x y hx hy ↦
      eq_of_isNCPSolution_of_isPMatrix_jacobian
        (fun z hz ↦ ⟨hdiff z hz, (hmin z hz).isPMatrix hδ.1⟩) hx hy
    have hsub_ex : ∀ z : ℝ, 0 ≤ z → ∃ y : Fin n → ℝ,
        IsNCPSolution (fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z))) y := fun z hz ↦ by
      let G : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z))
      have hG : G = fun v ↦
          (Fin.last n).removeNth (F ((Fin.last n).insertNth (α := fun _ ↦ ℝ) z v)) := by
        ext v j; simp [G, Fin.init, Fin.removeNth]
      have hnn : ∀ v, (∀ j, 0 ≤ v j) →
          ∀ i, 0 ≤ (Fin.last n).insertNth (α := fun _ ↦ ℝ) z v i := fun v hv ↦ by
        rw [Fin.insertNth_last]; exact snoc_nonneg_iff.mpr ⟨hv, hz⟩
      exact (ih (F := G)
        (fun v hv ↦ by
          rw [hG]; exact (jacobianMatrix_insertNth (Fin.last n) z (hdiff _ (hnn v hv))).1)
        (fun v hv ↦ by
          rw [hG, (jacobianMatrix_insertNth (Fin.last n) z (hdiff _ (hnn v hv))).2]
          exact (hmin _ (hnn v hv)).submatrix_injective Fin.succAbove_right_injective)).exists
    choose y hy using fun z : {r : ℝ // 0 ≤ r} ↦ hsub_ex z.val z.property
    let yExt : ℝ → (Fin n → ℝ) := fun z ↦ if hz : 0 ≤ z then y ⟨z, hz⟩ else 0
    have hyExt : ∀ {z : ℝ} (hz : 0 ≤ z),
        IsNCPSolution (fun v ↦ Fin.init (F (Fin.snoc (α := fun _ ↦ ℝ) v z))) (yExt z) :=
      fun hz ↦ by simpa [yExt, hz] using hy ⟨_, hz⟩
    let φ : ℝ → ℝ := fun z ↦ F (Fin.snoc (α := fun _ ↦ ℝ) (yExt z) z) (Fin.last n)
    have hbounds : ∀ {z₁ z₂ : ℝ}, 0 ≤ z₁ → z₁ ≤ z₂ →
        δ ^ 2 * (z₂ - z₁) ≤ φ z₂ - φ z₁ ∧ φ z₂ - φ z₁ ≤ δ⁻¹ ^ 2 * (z₂ - z₁) := fun hz₁ hle ↦
      hle.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hlt ↦
        cottle_slope_bounds hδ hdiff hmin hz₁ hlt (hyExt hz₁) (hyExt (hz₁.trans hlt.le))
    have hφ_cont : ContinuousOn φ (Set.Ici (0 : ℝ)) := by
      rw [Metric.continuousOn_iff]; intro z₀ hz₀ ε hε
      have hK : 0 < δ⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hδ.1)
      refine ⟨ε / δ⁻¹ ^ 2, div_pos hε hK, fun z hz hdist ↦ ?_⟩
      have habs : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |φ b - φ a| ≤ δ⁻¹ ^ 2 * |b - a| := by
        intro a b ha hb; wlog h : a ≤ b generalizing a b
        · rw [abs_sub_comm, abs_sub_comm b a]; exact this hb ha (le_of_not_ge h)
        obtain ⟨hlo, hhi⟩ := hbounds ha h
        rw [abs_of_nonneg ((mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr h)).trans hlo),
          abs_of_nonneg (sub_nonneg.mpr h)]; exact hhi
      rw [Real.dist_eq] at hdist ⊢
      exact (habs hz₀ hz).trans_lt ((mul_lt_mul_of_pos_left hdist hK).trans_eq
        (mul_div_cancel₀ ε hK.ne'))
    have hmk : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ φ z → z * φ z = 0 →
        IsNCPSolution F (Fin.snoc (α := fun _ ↦ ℝ) (yExt z) z) := fun hz hφz hmul ↦
      ⟨snoc_nonneg_iff.mpr ⟨(hyExt hz).1, hz⟩,
        fun i ↦ Fin.lastCases (by simpa [φ] using hφz)
          (fun j ↦ by simpa [Fin.init] using (hyExt hz).2.1 j) i,
        fun i ↦ Fin.lastCases (by simpa [φ] using hmul)
          (fun j ↦ by simpa [Fin.init] using (hyExt hz).2.2 j) i⟩
    by_cases hφ0 : 0 ≤ φ 0
    · exact ⟨_, hmk le_rfl hφ0 (zero_mul _), fun w hw ↦ huniq w _ hw (hmk le_rfl hφ0 (zero_mul _))⟩
    · have hφ0_neg : φ 0 < 0 := not_le.mp hφ0
      let Z : ℝ := -φ 0 / δ ^ 2
      have hZ : 0 < Z := div_pos (neg_pos.mpr hφ0_neg) (sq_pos_of_pos hδ.1)
      have hφZ : 0 ≤ φ Z := by
        have hlo := (hbounds le_rfl hZ.le).1
        have : δ ^ 2 * (Z - 0) = -φ 0 := by
          dsimp only [Z]; rw [sub_zero, mul_div_cancel₀ _ (sq_pos_of_pos hδ.1).ne']
        linarith
      obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc hZ.le
        (hφ_cont.mono fun t ht ↦ ht.1) ⟨hφ0_neg.le, hφZ⟩
      have hsol := hmk hz_Icc.1 hz_eq.ge (by rw [hz_eq, mul_zero])
      exact ⟨_, hsol, fun w hw ↦ huniq w _ hw hsol⟩

end Cottle

end Complementarity

/-! ### Berman–Plemmons LCP characterization of P-matrices -/

namespace Matrix

section BermanPlemmons

private lemma isLCPSolution_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    Complementarity.IsLCPSolution M q x ↔
      Complementarity.IsLCPSolution (M.submatrix e e) (q ∘ e) (x ∘ e) := by
  have hmv : ∀ j : κ, ((M.submatrix e e) *ᵥ (x ∘ e)) j = (M *ᵥ x) (e j) := fun j ↦ by
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp only [Complementarity.isLCPSolution_iff, Pi.add_apply, Function.comp_apply, hmv]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ h1 (e j), fun j ↦ h2 (e j), fun j ↦ h3 (e j)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by simpa using h1 (e.symm i), fun i ↦ by simpa using h2 (e.symm i),
      fun i ↦ by simpa using h3 (e.symm i)⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Berman–Plemmons existence and uniqueness**: every finite real P-matrix `M` yields a unique
solution to `LCP(M, q)` for every `q : ι → ℝ`. -/
theorem IsPMatrix.existsUnique_isLCPSolution {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q : ι → ℝ) :
    ∃! x : ι → ℝ, Complementarity.IsLCPSolution M q x := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := M.submatrix e e
  obtain ⟨δ, hδ, hpb⟩ := (hM.submatrix_equiv e).exists_hasPositivelyBoundedPrincipalMinors
  let F : (Fin (Fintype.card ι) → ℝ) → (Fin (Fintype.card ι) → ℝ) := fun v ↦ M' *ᵥ v + q ∘ e
  have hdiff : ∀ v, (∀ i, 0 ≤ v i) → DifferentiableAt ℝ F v := fun v _ ↦
    (M'.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const (q ∘ e)).differentiableAt
  have hmin : ∀ v, (∀ i, 0 ≤ v i) →
      (Complementarity.jacobianMatrix F v).HasPositivelyBoundedPrincipalMinors δ := fun v _ ↦ by
    rw [show Complementarity.jacobianMatrix F v = M' from
      Complementarity.jacobianMatrix_affine M' (q ∘ e) v]; exact hpb
  obtain ⟨x', hx', huniq'⟩ :=
    Complementarity.existsUnique_isNCPSolution_of_hasPositivelyBoundedPrincipalMinors hδ hdiff hmin
  refine ⟨x' ∘ e.symm, (isLCPSolution_reindex_iff e).mpr ?_, fun y hy ↦ ?_⟩
  · rw [show (x' ∘ e.symm) ∘ e = x' from funext fun _ ↦ by simp]; exact hx'
  · have hy' : y ∘ e = x' := huniq' (y ∘ e) ((isLCPSolution_reindex_iff e).mp hy)
    ext i; simpa [Function.comp_def] using congrFun hy' (e.symm i)

/-- **Converse via Fiedler–Pták sign-split**: if `LCP(M, q)` admits at most one solution for every
`q : ι → ℝ`, then `M` is a P-matrix. -/
theorem isPMatrix_of_forall_subsingleton_isLCPSolution {M : Matrix ι ι ℝ}
    (h : ∀ q : ι → ℝ, {x : ι → ℝ | Complementarity.IsLCPSolution M q x}.Subsingleton) :
    M.IsPMatrix := by
  refine isPMatrix_of_forall_exists_mul_mulVec_pos fun z hz ↦ ?_
  by_contra hno; push Not at hno
  let w : ι → ℝ := M *ᵥ z
  let zp : ι → ℝ := fun i ↦ max (z i) 0; let zm : ι → ℝ := fun i ↦ max (-z i) 0
  let wp : ι → ℝ := fun i ↦ max (w i) 0; let wm : ι → ℝ := fun i ↦ max (-w i) 0
  have hsplit : ∀ v : ι → ℝ, (fun i ↦ max (v i) 0) - (fun i ↦ max (-v i) 0) = v := fun v ↦
    funext fun i ↦ by
      simp only [Pi.sub_apply]
      rcases le_total (v i) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hz_split : zp - zm = z := hsplit z; have hw_split : wp - wm = w := hsplit w
  let q : ι → ℝ := wp - M *ᵥ zp
  have hMp : M *ᵥ zp + q = wp := by ext i; simp [q]
  have hMm : M *ᵥ zm + q = wm := by
    have hsub : M *ᵥ zm - M *ᵥ zp = -w := by
      rw [← mulVec_sub, show zm - zp = -z by rw [← hz_split]; abel, mulVec_neg]
    ext i; have h1 := congrFun hsub i; have h2 := congrFun hw_split i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, q] at h1 h2 ⊢; linarith
  have hsol_p : Complementarity.IsLCPSolution M q zp := by
    rw [Complementarity.isLCPSolution_iff, hMp]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    rcases le_or_gt (z i) 0 with hle | hgt
    · simp [zp, max_eq_right hle]
    · dsimp only [wp]; rw [max_eq_right (nonpos_of_mul_nonpos_right (hno i) hgt), mul_zero]
  have hsol_m : Complementarity.IsLCPSolution M q zm := by
    rw [Complementarity.isLCPSolution_iff, hMm]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    rcases le_or_gt (-z i) 0 with hle | hgt
    · simp [zm, max_eq_right hle]
    · have hwi : 0 ≤ w i := by
        by_contra hneg
        linarith [mul_pos_of_neg_of_neg (by linarith : z i < 0) (not_le.mp hneg), hno i]
      dsimp only [wm]; rw [max_eq_right (neg_nonpos.mpr hwi), mul_zero]
  exact hz (by rw [← hz_split, h q hsol_p hsol_m, sub_self])

/-- If `LCP(M, q)` has a unique solution for every `q : ι → ℝ`, then `M` is a P-matrix. -/
theorem isPMatrix_of_forall_existsUnique_isLCPSolution {M : Matrix ι ι ℝ}
    (h : ∀ q : ι → ℝ, ∃! x : ι → ℝ, Complementarity.IsLCPSolution M q x) : M.IsPMatrix :=
  isPMatrix_of_forall_subsingleton_isLCPSolution fun q _ hx _ hy ↦ (h q).unique hx hy

/-- **Berman–Plemmons / Samelson–Thrall–Wesler theorem**: a finite real matrix `M` is a P-matrix
if and only if `LCP(M, q)` has a unique solution for every `q : ι → ℝ`. -/
theorem isPMatrix_iff_forall_existsUnique_isLCPSolution {M : Matrix ι ι ℝ} :
    M.IsPMatrix ↔ ∀ q : ι → ℝ, ∃! x : ι → ℝ, Complementarity.IsLCPSolution M q x :=
  ⟨fun hM q ↦ hM.existsUnique_isLCPSolution q, isPMatrix_of_forall_existsUnique_isLCPSolution⟩

/-- Five-way `TFAE` characterization of finite real P-matrices combining principal minor positivity,
positively bounded principal minors, Fiedler–Pták sign preservation, unique LCP solvability, and
LCP solution uniqueness. -/
theorem isPMatrix_tfae (M : Matrix ι ι ℝ) :
    List.TFAE
      [ M.IsPMatrix,
        ∃ δ ∈ Set.Ioo (0 : ℝ) 1, M.HasPositivelyBoundedPrincipalMinors δ,
        ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < x i * (M *ᵥ x) i,
        ∀ q : ι → ℝ, ∃! x : ι → ℝ, Complementarity.IsLCPSolution M q x,
        ∀ q : ι → ℝ, {x : ι → ℝ | Complementarity.IsLCPSolution M q x}.Subsingleton ] := by
  tfae_have 1 → 2 := IsPMatrix.exists_hasPositivelyBoundedPrincipalMinors
  tfae_have 2 → 1 := fun ⟨_, hδ, hpb⟩ ↦ hpb.isPMatrix hδ.1
  tfae_have 1 ↔ 3 := isPMatrix_iff_forall_exists_mul_mulVec_pos
  tfae_have 1 → 4 := fun hM q ↦ hM.existsUnique_isLCPSolution q
  tfae_have 4 → 5 := fun h q _ hx _ hy ↦ (h q).unique hx hy
  tfae_have 5 → 1 := isPMatrix_of_forall_subsingleton_isLCPSolution
  tfae_finish

end BermanPlemmons

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Concrete positive witness on `Fin 2`: the non-symmetric matrix `Matrix.of ![![1, 1], ![-4, 1]]`
has principal minors `1`, `1`, and `5`, hence satisfies
`HasPositivelyBoundedPrincipalMinors (1 / 6)` and `IsPMatrix` while failing `IsSymm`. -/
theorem exists_hasPositivelyBoundedPrincipalMinors_not_isSymm_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.HasPositivelyBoundedPrincipalMinors (1 / 6) ∧ M.IsPMatrix ∧ ¬ M.IsSymm := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-4, 1]]
  have hpb : M.HasPositivelyBoundedPrincipalMinors (1 / 6) := fun s hs ↦ by
    have hcases : s = {0} ∨ s = {1} ∨ s = Finset.univ := by
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · obtain ⟨i, hi⟩ := hs; fin_cases i <;> exact absurd hi ‹_›
    rcases hcases with rfl | rfl | rfl
    · rw [principalMinor_singleton]; norm_num [M]
    · rw [principalMinor_singleton]; norm_num [M]
    · rw [principalMinor_univ, det_fin_two]; norm_num [M]
  exact ⟨M, hpb, hpb.isPMatrix (by norm_num),
    fun h ↦ by have h01 := congr_fun₂ h 0 1; norm_num [M] at h01⟩

/-- Concrete negative witness on `Fin 2`: the symmetric rank-one matrix
`Matrix.of ![![1, 1], ![1, 1]]` has determinant `0` and therefore fails
`HasPositivelyBoundedPrincipalMinors δ` for every `δ > 0`. -/
theorem exists_not_hasPositivelyBoundedPrincipalMinors_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsSymm ∧ ∀ δ : ℝ, 0 < δ → ¬ M.HasPositivelyBoundedPrincipalMinors δ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  refine ⟨M, by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun δ hδ hpb ↦ ?_⟩
  have hdet := (hpb Finset.univ Finset.univ_nonempty).1
  rw [principalMinor_univ, det_fin_two] at hdet; norm_num [M] at hdet; linarith

end Witnesses

end Matrix
