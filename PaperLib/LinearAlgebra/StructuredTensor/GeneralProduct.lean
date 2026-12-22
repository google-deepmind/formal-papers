module

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# General Product, Rectangular Mode Products, and Slice Polynomials of Cubic Tensors

Algebraic theory of rectangular all-mode products, Shao's general product of cubic tensors
(Shao 2013), homogeneous slice polynomials, tensor congruence, and permutation-matrix actions,
building on `PaperLib.LinearAlgebra.StructuredTensor.Basic`.

## Main declarations

* `PaperLib.CubicTensor.castOrder`, `PaperLib.CubicTensor.hetModeMatrixProd`,
  `PaperLib.CubicTensor.seqRectModeProd`, `PaperLib.CubicTensor.rectAllModeProd`,
  `PaperLib.CubicTensor.rectAllModeProd_eq_allModeMatrixProd`,
  `PaperLib.CubicTensor.rectAllModeProd_rectAllModeProd`,
  `PaperLib.CubicTensor.isSymmetric_rectAllModeProd`,
  `PaperLib.CubicTensor.rectAllModeProd_diagonal_apply`,
  `PaperLib.CubicTensor.seqRectModeProd_eq_rectAllModeProd`:
  order reindexing, heterogeneous single-mode matrix products, sequential rectangular mode folding,
  and rectangular all-mode products.
* `PaperLib.CubicTensor.genProd`, `PaperLib.CubicTensor.genProd_ofMatrix_ofMatrix`,
  `PaperLib.CubicTensor.ofMatrix_one`, `PaperLib.CubicTensor.genProd_identity_two`,
  `PaperLib.CubicTensor.identity_two_genProd`, `PaperLib.CubicTensor.diagonal_genProd_identity`,
  `PaperLib.CubicTensor.identity_genProd_identity`, `PaperLib.CubicTensor.genProd_assoc`:
  Shao's general tensor product, order-2 matrix multiplication coincidence, identity laws, and
  associativity.
* `PaperLib.CubicTensor.sliceHomogPoly`, `PaperLib.CubicTensor.isHomogeneous_sliceHomogPoly`,
  `PaperLib.CubicTensor.eval_sliceHomogPoly`, `PaperLib.CubicTensor.sliceHomogPoly_genProd`,
  `PaperLib.CubicTensor.vecContract_genProd`, `PaperLib.CubicTensor.sliceHomogPoly_castOrder`,
  `PaperLib.CubicTensor.sliceHomogPoly_diagonal`, `PaperLib.CubicTensor.sliceHomogPoly_identity`,
  `PaperLib.CubicTensor.coeff_sliceHomogPoly_two`: degree-`(m - 1)` homogeneous slice polynomials in
  `MvPolynomial (Fin n) R` and polynomial/contraction composition under `genProd`.
* `PaperLib.CubicTensor.allModeMatrixProd_eq_genProd`, `PaperLib.CubicTensor.IsCongruent`,
  `PaperLib.CubicTensor.IsPermCongruent`, `PaperLib.CubicTensor.isCongruent_iff_genProd`,
  `PaperLib.CubicTensor.allModeMatrixProd_permMatrix_apply`,
  `PaperLib.CubicTensor.allModeMatrixProd_identity_permMatrix`,
  `PaperLib.CubicTensor.permMatrix_genProd_identity_transpose`: factorization of
  `allModeMatrixProd` via `genProd`, invertible congruence and permutational congruence
  relations, and permutation invariance of the identity tensor.
* `PaperLib.CubicTensor.exists_genProd_ne_comm_two`,
  `PaperLib.CubicTensor.exists_order_three_genProd_two_ne`,
  `PaperLib.CubicTensor.exists_isPermCongruent_ne_two`:
  `Fin 2` non-commutativity and non-triviality witnesses over arbitrary nontrivial commutative
  semirings.

## References

* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.CubicTensor

open _root_.CubicTensor

/-! ### Private combinatorial and multi-index helpers -/

private def permIdxEquiv {m l : ℕ} (π : Equiv.Perm (Fin m)) :
    (Fin m → Fin l) ≃ (Fin m → Fin l) :=
  ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩

private lemma sigma_snd_apply_of_eq {m : ℕ} {R : Type*} {dims₁ dims₂ : Fin m → ℕ}
    {T₁ : ((j : Fin m) → Fin (dims₁ j)) → R} {T₂ : ((j : Fin m) → Fin (dims₂ j)) → R}
    (heq : (⟨dims₁, T₁⟩ : Σ dims : Fin m → ℕ, (((j : Fin m) → Fin (dims j)) → R)) = ⟨dims₂, T₂⟩)
    (idx : (j : Fin m) → Fin (dims₁ j)) :
    T₁ idx = T₂ (fun j ↦ Fin.cast (congrFun (congrArg Sigma.fst heq) j) (idx j)) := by
  cases heq; rfl

private def consCast {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m - 1) → Fin n) :
    Fin m → Fin n :=
  Fin.cons i j ∘ Fin.cast (Nat.sub_add_cancel hm).symm

private lemma consCast_zero {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m - 1) → Fin n) :
    consCast hm i j ⟨0, hm⟩ = i := rfl

private lemma consCast_succ {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m - 1) → Fin n)
    (r : Fin (m - 1)) (hr : r.val + 1 < m) : consCast hm i j ⟨r.val + 1, hr⟩ = j r := rfl

private lemma consCast_eta {m n : ℕ} (hm : 1 ≤ m) (idx : Fin m → Fin n) :
    consCast hm (idx ⟨0, hm⟩) (fun r : Fin (m - 1) ↦ idx ⟨r.val + 1, by omega⟩) = idx := by
  funext k; rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [show k = ⟨0, hm⟩ from Fin.ext hk0, consCast_zero]
  · let r : Fin (m - 1) := ⟨k.val - 1, by omega⟩
    rw [show k = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega), consCast_succ]

private lemma consCast_const {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    consCast hm i (fun _ : Fin (m - 1) ↦ i) = fun _ : Fin m ↦ i := by
  simpa using consCast_eta hm (fun _ : Fin m ↦ i)

private def consCastEquiv {m n : ℕ} (hm : 1 ≤ m) :
    (Fin n × (Fin (m - 1) → Fin n)) ≃ (Fin m → Fin n) where
  toFun p := consCast hm p.1 p.2
  invFun idx := (idx ⟨0, hm⟩, fun r ↦ idx ⟨r.val + 1, by omega⟩)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv := consCast_eta hm

private def blockIdx (a b : ℕ) (r : Fin a) (s : Fin b) : Fin (a * b) :=
  ⟨r.val * b + s.val, by
    calc r.val * b + s.val < r.val * b + b := by omega
      _ = (r.val + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b r.isLt⟩

private lemma blockIdx_eq_finProdFinEquiv {a b : ℕ} (r : Fin a) (s : Fin b) :
    blockIdx a b r s = finProdFinEquiv (r, s) :=
  Fin.ext (by simp [blockIdx, mul_comm, add_comm])

private def blockIdxEquiv (a b : ℕ) : (Fin a × Fin b) ≃ Fin (a * b) where
  toFun p := blockIdx a b p.1 p.2
  invFun := finProdFinEquiv.symm
  left_inv p := by
    dsimp only; rw [blockIdx_eq_finProdFinEquiv, Prod.mk.eta]
    exact finProdFinEquiv.symm_apply_apply p
  right_inv u := by
    dsimp only; rw [blockIdx_eq_finProdFinEquiv, Prod.mk.eta]
    exact finProdFinEquiv.apply_symm_apply u

private def blockFunEquiv (a b : ℕ) (α : Type*) :
    (Fin (a * b) → α) ≃ (Fin a → Fin b → α) where
  toFun p r s := p (blockIdx a b r s)
  invFun q u := q ((blockIdxEquiv a b).symm u).1 ((blockIdxEquiv a b).symm u).2
  left_inv p := funext fun u ↦ congrArg p ((blockIdxEquiv a b).apply_symm_apply u)
  right_inv q := funext fun r ↦ funext fun s ↦ by
    dsimp only
    have hb : blockIdx a b r s = blockIdxEquiv a b (r, s) := rfl
    rw [hb, (blockIdxEquiv a b).symm_apply_apply (r, s)]

private lemma prod_blockIdx {a b : ℕ} {M : Type*} [CommMonoid M] (f : Fin (a * b) → M) :
    ∏ u : Fin (a * b), f u = ∏ r : Fin a, ∏ s : Fin b, f (blockIdx a b r s) := by
  rw [← Equiv.prod_comp (blockIdxEquiv a b) f, Fintype.prod_prod_type]; rfl

private lemma prod_erase_zero_consCast {m n : ℕ} {M : Type*} [CommMonoid M] (hm : 1 ≤ m)
    (i : Fin n) (j : Fin (m - 1) → Fin n) (f : Fin m → Fin n → M) :
    ∏ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), f k (consCast hm i j k) =
      ∏ r : Fin (m - 1), f ⟨r.val + 1, by omega⟩ (j r) := by
  symm
  refine Finset.prod_bij (fun r _ ↦ (⟨r.val + 1, by omega⟩ : Fin m))
    (fun r _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero r.val), Finset.mem_univ _⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun k hk ↦ ⟨⟨k.val - 1, by
      have hk0 : k.val ≠ 0 := fun e ↦ (Finset.mem_erase.mp hk).1 (Fin.ext e)
      omega⟩, Finset.mem_univ _, Fin.ext (by
      have hk0 : k.val ≠ 0 := fun e ↦ (Finset.mem_erase.mp hk).1 (Fin.ext e)
      dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

private lemma vecContract_eq_sum_cons {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 1 ≤ m)
    (A : CubicTensor m n R) (x : Fin n → R) (i : Fin n) :
    A.vecContract x i = ∑ j : Fin (m - 1) → Fin n, A (consCast hm i j) *
      ∏ r : Fin (m - 1), x (j r) := by
  rw [vecContract_apply_of_pos hm, ← Equiv.sum_comp (consCastEquiv hm), Fintype.sum_prod_type]
  simp only [consCastEquiv, Equiv.coe_fn_mk, consCast_zero]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [prod_erase_zero_consCast hm i j (fun _ c ↦ x c)]
  · intro i₀ _ hne; simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-! ### Section 1: Order cast, rectangular mode products, and sequential folding -/

section CastOrder
variable {m m₁ m₂ m₃ n : ℕ} {R : Type*}

/-- Reindex the order parameter of a cubic tensor along an equality `h : m₁ = m₂`. -/
@[expose] def castOrder (h : m₁ = m₂) (A : CubicTensor m₁ n R) : CubicTensor m₂ n R :=
  fun idx ↦ A (idx ∘ Fin.cast h)

theorem castOrder_def (h : m₁ = m₂) (A : CubicTensor m₁ n R) :
    castOrder h A = fun idx ↦ A (idx ∘ Fin.cast h) := rfl

@[simp, grind =] theorem castOrder_apply (h : m₁ = m₂) (A : CubicTensor m₁ n R)
    (idx : Fin m₂ → Fin n) : castOrder h A idx = A (idx ∘ Fin.cast h) := rfl

@[simp] theorem castOrder_rfl (A : CubicTensor m n R) : castOrder rfl A = A := rfl

@[simp] theorem castOrder_castOrder (h₁ : m₁ = m₂) (h₂ : m₂ = m₃) (A : CubicTensor m₁ n R) :
    castOrder h₂ (castOrder h₁ A) = castOrder (h₁.trans h₂) A := by subst h₁; subst h₂; rfl

/-- `diagonal` commutes with `castOrder`. -/
@[simp] theorem castOrder_diagonal [Zero R] (h : m₁ = m₂) (d : Fin n → R) :
    castOrder h (diagonal (m := m₁) d) = diagonal (m := m₂) d := by subst h; rfl

/-- `identity` commutes with `castOrder`. -/
@[simp] theorem castOrder_identity [Zero R] [One R] (h : m₁ = m₂) :
    castOrder h (identity m₁ n : CubicTensor m₁ n R) = identity m₂ n := by subst h; rfl

/-- `IsSymmetric` is preserved and reflected by `castOrder`. -/
theorem isSymmetric_castOrder (h : m₁ = m₂) (A : CubicTensor m₁ n R) :
    (castOrder h A).IsSymmetric ↔ A.IsSymmetric := by subst h; rfl

/-- `homogForm` is invariant under `castOrder`. -/
@[simp] theorem homogForm_castOrder [CommSemiring R] (h : m₁ = m₂) (A : CubicTensor m₁ n R)
    (x : Fin n → R) : (castOrder h A).homogForm x = A.homogForm x := by subst h; rfl

/-- `vecContract` is invariant under `castOrder`. -/
@[simp] theorem vecContract_castOrder [CommSemiring R] (h : m₁ = m₂) (A : CubicTensor m₁ n R)
    (x : Fin n → R) : (castOrder h A).vecContract x = A.vecContract x := by subst h; rfl

end CastOrder

section HetModeProd
variable {m : ℕ} {dims : Fin m → ℕ} {R : Type*} [Semiring R]

/-- Heterogeneous mode-`k` tensor-matrix product `(T ×_k B)` replacing mode `k` of dimension
`dims k` with dimension `n'` by contracting against `B : Matrix (Fin n') (Fin (dims k)) R`. -/
@[expose] def hetModeMatrixProd (T : ((k : Fin m) → Fin (dims k)) → R) (k : Fin m) {n' : ℕ}
    (B : Matrix (Fin n') (Fin (dims k)) R) :
    ((j : Fin m) → Fin (Function.update dims k n' j)) → R :=
  fun idx ↦ ∑ c : Fin (dims k),
    T (fun j ↦ if h : j = k then Fin.cast (congrArg dims h.symm) c
      else Fin.cast (Function.update_of_ne h n' dims) (idx j)) *
      B (Fin.cast (Function.update_self k n' dims) (idx k)) c

theorem hetModeMatrixProd_def (T : ((k : Fin m) → Fin (dims k)) → R) (k : Fin m) {n' : ℕ}
    (B : Matrix (Fin n') (Fin (dims k)) R) :
    hetModeMatrixProd T k B = fun idx ↦ ∑ c : Fin (dims k),
      T (fun j ↦ if h : j = k then Fin.cast (congrArg dims h.symm) c
        else Fin.cast (Function.update_of_ne h n' dims) (idx j)) *
        B (Fin.cast (Function.update_self k n' dims) (idx k)) c := rfl

@[simp, grind =] theorem hetModeMatrixProd_apply (T : ((k : Fin m) → Fin (dims k)) → R)
    (k : Fin m) {n' : ℕ} (B : Matrix (Fin n') (Fin (dims k)) R)
    (idx : (j : Fin m) → Fin (Function.update dims k n' j)) :
    hetModeMatrixProd T k B idx = ∑ c : Fin (dims k),
      T (fun j ↦ if h : j = k then Fin.cast (congrArg dims h.symm) c
        else Fin.cast (Function.update_of_ne h n' dims) (idx j)) *
        B (Fin.cast (Function.update_self k n' dims) (idx k)) c := rfl

/-- When all mode dimensions equal `n`, `hetModeMatrixProd` agrees entrywise with
`modeMatrixProd`. -/
theorem hetModeMatrixProd_const_apply {n : ℕ} (A : CubicTensor m n R) (k : Fin m)
    (B : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    hetModeMatrixProd (dims := fun _ ↦ n) A k B
      (fun j ↦ Fin.cast (by by_cases h : j = k <;> simp [h]) (idx j)) =
      (A.modeMatrixProd k B) idx := by
  rw [hetModeMatrixProd_apply, modeMatrixProd_apply]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg₂ (· * ·) (congrArg A (funext fun j ↦ ?_)) rfl
  by_cases h : j = k
  · subst h; simp
  · simp [h]

end HetModeProd

section RectModeProd
variable {m n l p : ℕ} {R : Type*} [CommSemiring R]

/-- Rectangular all-mode matrix product `(A ×_0 E ×_1 ⋯ ×_{m-1} E)` mapping an order-`m`,
dimension-`l` cubic tensor `A` to an order-`m`, dimension-`n` cubic tensor via
`E : Matrix (Fin n) (Fin l) R`. -/
@[expose] def rectAllModeProd (A : CubicTensor m l R) (E : Matrix (Fin n) (Fin l) R) :
    CubicTensor m n R :=
  fun idx ↦ ∑ jdx : Fin m → Fin l, A jdx * ∏ k : Fin m, E (idx k) (jdx k)

theorem rectAllModeProd_def (A : CubicTensor m l R) (E : Matrix (Fin n) (Fin l) R) :
    rectAllModeProd A E =
      fun idx ↦ ∑ jdx : Fin m → Fin l, A jdx * ∏ k : Fin m, E (idx k) (jdx k) := rfl

@[simp, grind =] theorem rectAllModeProd_apply (A : CubicTensor m l R)
    (E : Matrix (Fin n) (Fin l) R) (idx : Fin m → Fin n) :
    rectAllModeProd A E idx = ∑ jdx : Fin m → Fin l, A jdx * ∏ k : Fin m, E (idx k) (jdx k) :=
  rfl

/-- For square matrices (`n = l`), `rectAllModeProd` coincides with `allModeMatrixProd`. -/
theorem rectAllModeProd_eq_allModeMatrixProd (A : CubicTensor m n R)
    (B : Matrix (Fin n) (Fin n) R) : rectAllModeProd A B = A.allModeMatrixProd B := by
  funext idx; rw [rectAllModeProd_apply, allModeMatrixProd_apply]

/-- Functoriality / associativity of `rectAllModeProd` under rectangular matrix multiplication. -/
theorem rectAllModeProd_rectAllModeProd (A : CubicTensor m p R)
    (E : Matrix (Fin l) (Fin p) R) (F : Matrix (Fin n) (Fin l) R) :
    rectAllModeProd (rectAllModeProd A E) F = rectAllModeProd A (F * E) := by
  funext idx; simp only [rectAllModeProd_apply]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  rw [show ∏ k, (F * E) (idx k) (jdx k) =
      ∑ kdx : Fin m → Fin l, ∏ k, (F (idx k) (kdx k) * E (kdx k) (jdx k)) by
    simp only [Matrix.mul_apply]; simpa [Fintype.piFinset_univ] using
      Fintype.prod_sum fun (k : Fin m) (c : Fin l) ↦ F (idx k) c * E c (jdx k)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

/-- `rectAllModeProd` preserves tensor symmetry across rectangular changes of dimension. -/
theorem isSymmetric_rectAllModeProd {A : CubicTensor m l R} (hA : A.IsSymmetric)
    (E : Matrix (Fin n) (Fin l) R) : (rectAllModeProd A E).IsSymmetric := by
  rw [isSymmetric_iff] at hA ⊢
  intro π idx; simp only [rectAllModeProd_apply, Function.comp_apply]
  rw [← Equiv.sum_comp (permIdxEquiv π)]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  simp only [permIdxEquiv, Equiv.coe_fn_mk, Function.comp_apply, hA π jdx]
  congr 1; exact Equiv.prod_comp π (fun k ↦ E (idx k) (jdx k))

/-- Explicit entry formula for the rectangular all-mode product of `diagonal d` when `1 ≤ m`. -/
theorem rectAllModeProd_diagonal_apply (hm : 1 ≤ m) (d : Fin l → R)
    (E : Matrix (Fin n) (Fin l) R) (idx : Fin m → Fin n) :
    rectAllModeProd (diagonal (m := m) d) E idx =
      ∑ j : Fin l, d j * ∏ k : Fin m, E (idx k) j := by
  rw [rectAllModeProd_apply]
  let cst : Fin l → (Fin m → Fin l) := fun j _ ↦ j
  have hcst_inj : Function.Injective cst := fun j₁ j₂ h ↦ congrFun h ⟨0, hm⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cst)),
    Finset.sum_image (fun _ _ _ _ h ↦ hcst_inj h)]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp only [cst, diagonal_apply_const hm]
  · intro jdx _ hjdx
    have ⟨k, hk⟩ : ∃ k : Fin m, jdx k ≠ jdx ⟨0, hm⟩ := by
      by_contra hall; push Not at hall
      exact hjdx (Finset.mem_image.mpr ⟨jdx ⟨0, hm⟩, Finset.mem_univ _,
        funext fun k ↦ (hall k).symm⟩)
    rw [diagonal_apply_of_ne d hk, zero_mul]

/-- Sequential rectangular mode product folding `hetModeMatrixProd` over `List.finRange m`. -/
@[expose] def seqRectModeProd (A : CubicTensor m l R) (E : Matrix (Fin n) (Fin l) R) :
    CubicTensor m n R :=
  let res : Σ dims : Fin m → ℕ, (((j : Fin m) → Fin (dims j)) → R) :=
    (List.finRange m).foldl
      (fun s k ↦ if h : s.1 k = l then
        ⟨Function.update s.1 k n, hetModeMatrixProd s.2 k (E.submatrix id (Fin.cast h))⟩ else s)
      ⟨fun _ ↦ l, A⟩
  fun idx ↦ if h : res.1 = fun _ ↦ n then
    res.2 (fun j ↦ Fin.cast (congrFun h j).symm (idx j)) else 0

theorem seqRectModeProd_def (A : CubicTensor m l R) (E : Matrix (Fin n) (Fin l) R) :
    seqRectModeProd A E =
      let res : Σ dims : Fin m → ℕ, (((j : Fin m) → Fin (dims j)) → R) :=
        (List.finRange m).foldl
          (fun s k ↦ if h : s.1 k = l then
            ⟨Function.update s.1 k n, hetModeMatrixProd s.2 k (E.submatrix id (Fin.cast h))⟩ else s)
          ⟨fun _ ↦ l, A⟩
      fun idx ↦ if h : res.1 = fun _ ↦ n then
        res.2 (fun j ↦ Fin.cast (congrFun h j).symm (idx j)) else 0 := rfl

private def seqRectStep (E : Matrix (Fin n) (Fin l) R)
    (s : Σ dims : Fin m → ℕ, (((j : Fin m) → Fin (dims j)) → R)) (k : Fin m) :
    Σ dims : Fin m → ℕ, (((j : Fin m) → Fin (dims j)) → R) :=
  if h : s.1 k = l then
    ⟨Function.update s.1 k n, hetModeMatrixProd s.2 k (E.submatrix id (Fin.cast h))⟩ else s

private lemma foldl_seqRectStep_fst (A : CubicTensor m l R) (E : Matrix (Fin n) (Fin l) R) :
    ∀ (ks : List (Fin m)), ks.Nodup →
      (ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 = fun j ↦ if j ∈ ks then n else l := by
  intro ks; induction ks using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton ks a ih =>
    intro hnd
    have h := List.nodup_append.mp hnd
    have hna : a ∉ ks := fun ha ↦ h.2.2 a ha a (List.mem_singleton_self a) rfl
    have hprev := ih h.1
    have ha_eq : (ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 a = l := by rw [hprev]; simp [hna]
    rw [List.foldl_concat]; simp only [seqRectStep, ha_eq, ↓reduceDIte, hprev]
    funext j; by_cases hja : j = a
    · subst hja; simp
    · simp [hja]

private lemma foldl_seqRectStep_snd (A : CubicTensor m l R) (E : Matrix (Fin n) (Fin l) R) :
    ∀ (ks : List (Fin m)), ks.Nodup →
      ∀ idx : (j : Fin m) → Fin ((ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j),
        (ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).2 idx = ∑ jdx : Fin m → Fin l,
          if ∀ j : Fin m, j ∉ ks →
            (if hj : (ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j = l then
              jdx j = Fin.cast hj (idx j) else False)
          then A jdx * ∏ j ∈ ks.toFinset,
            (if hj : (ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j = n then
              E (Fin.cast hj (idx j)) (jdx j) else 0)
          else 0 := by
  intro ks; induction ks using List.reverseRecOn with
  | nil =>
    intro _ idx; symm
    refine (Finset.sum_eq_single idx ?_ ?_).trans ?_
    · intro jdx _ hne
      have hf : ¬ ∀ j : Fin m, j ∉ ([] : List (Fin m)) →
          (if hj : (([].foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j) = l then
            jdx j = Fin.cast hj (idx j) else False) := fun h ↦
        hne (funext fun j ↦ by
          have hj0 := h j (by simp)
          have hd : (if hj : (([].foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j) = l then
              jdx j = Fin.cast hj (idx j) else False) = (jdx j = idx j) :=
            dite_eq_left (rfl : (([].foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j) = l)
          exact hd ▸ hj0)
      exact ite_eq_right hf
    · exact fun h ↦ absurd (Finset.mem_univ idx) h
    · have htrue : ∀ j : Fin m, j ∉ ([] : List (Fin m)) →
          (if hj : (([].foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j) = l then
            idx j = Fin.cast hj (idx j) else False) := fun j _ ↦ by
        have hd : (if hj : (([].foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j) = l then
            idx j = Fin.cast hj (idx j) else False) = (idx j = idx j) :=
          dite_eq_left (rfl : (([].foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j) = l)
        exact hd.symm ▸ rfl
      refine (ite_eq_left htrue).trans ?_
      change A idx * ∏ j ∈ (∅ : Finset (Fin m)), _ = A idx
      rw [Finset.prod_empty, mul_one]
  | append_singleton ks a ih =>
    intro hnd idx
    have h := List.nodup_append.mp hnd
    have hna : a ∉ ks := fun ha ↦ h.2.2 a ha a (List.mem_singleton_self a) rfl
    let prev := ks.foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩
    let cur := (ks ++ [a]).foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩
    have hprev_fst : prev.1 = fun j ↦ if j ∈ ks then n else l := foldl_seqRectStep_fst A E ks h.1
    have hcur_fst : cur.1 = fun j ↦ if j ∈ ks ++ [a] then n else l :=
      foldl_seqRectStep_fst A E (ks ++ [a]) hnd
    have ha_eq : prev.1 a = l := by rw [hprev_fst]; simp [hna]
    have hstep : (⟨cur.1, cur.2⟩ : Σ dims : Fin m → ℕ, (((j : Fin m) → Fin (dims j)) → R)) =
        ⟨Function.update prev.1 a n,
          hetModeMatrixProd prev.2 a (E.submatrix id (Fin.cast ha_eq))⟩ := by
      change cur = _
      rw [show cur = seqRectStep E prev a from List.foldl_concat ..]
      exact dite_eq_left ha_eq
    change cur.2 idx = _
    rw [sigma_snd_apply_of_eq hstep idx, hetModeMatrixProd_apply]
    let idx' : (j : Fin m) → Fin (Function.update prev.1 a n j) :=
      fun j ↦ Fin.cast (congrFun (congrArg Sigma.fst hstep) j) (idx j)
    let fidx (c : Fin (prev.1 a)) : (j : Fin m) → Fin (prev.1 j) :=
      fun j ↦ if hja : j = a then Fin.cast (congrArg prev.1 hja.symm) c
        else Fin.cast (Function.update_of_ne hja n prev.1) (idx' j)
    have hsum_ih : (∑ c : Fin (prev.1 a), prev.2 (fidx c) *
        (E.submatrix id (Fin.cast ha_eq))
          (Fin.cast (Function.update_self a n prev.1) (idx' a)) c) =
      ∑ jdx : Fin m → Fin l, ∑ c : Fin (prev.1 a),
        (if ∀ j : Fin m, j ∉ ks →
          (if hj : prev.1 j = l then jdx j = Fin.cast hj (fidx c j) else False)
        then A jdx * ∏ j ∈ ks.toFinset,
          (if hj : prev.1 j = n then E (Fin.cast hj (fidx c j)) (jdx j) else 0)
        else 0) * E (Fin.cast (Function.update_self a n prev.1) (idx' a)) (Fin.cast ha_eq c) := by
      rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ih h.1 (fidx c), Finset.sum_mul]; rfl
    change (∑ c : Fin (prev.1 a), prev.2 (fidx c) *
        (E.submatrix id (Fin.cast ha_eq))
          (Fin.cast (Function.update_self a n prev.1) (idx' a)) c) = _
    rw [hsum_ih]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    let c₀ : Fin (prev.1 a) := Fin.cast ha_eq.symm (jdx a)
    by_cases htail : ∀ j : Fin m, j ∉ ks ++ [a] →
        (if hj : cur.1 j = l then jdx j = Fin.cast hj (idx j) else False)
    · rw [ite_eq_left htail, Finset.sum_eq_single c₀]
      · have hcond : ∀ j : Fin m, j ∉ ks →
            (if hj : prev.1 j = l then jdx j = Fin.cast hj (fidx c₀ j) else False) := by
          intro j hj
          have hjl : prev.1 j = l := by rw [hprev_fst]; simp [hj]
          simp only [hjl, ↓reduceDIte, fidx]
          by_cases hja : j = a
          · subst hja; simp [c₀]
          · simp only [hja, ↓reduceDIte]
            have hj2 : j ∉ ks ++ [a] := by simp [hj, hja]
            have hcl : cur.1 j = l := by rw [hcur_fst]; simp [hj2]
            have ht := htail j hj2; simp only [hcl, ↓reduceDIte] at ht
            rw [ht]; exact Fin.ext rfl
        rw [ite_eq_left hcond]
        have hcur_a : cur.1 a = n := by rw [hcur_fst]; simp
        have hcast_c : Fin.cast ha_eq c₀ = jdx a := Fin.ext rfl
        have hcast_r : Fin.cast (Function.update_self a n prev.1) (idx' a) =
            Fin.cast hcur_a (idx a) := Fin.ext rfl
        rw [hcast_c, hcast_r, mul_assoc]; congr 1
        have hprod : (∏ j ∈ ks.toFinset,
            (if hj : prev.1 j = n then E (Fin.cast hj (fidx c₀ j)) (jdx j) else 0)) =
            ∏ j ∈ ks.toFinset,
              (if hj : cur.1 j = n then E (Fin.cast hj (idx j)) (jdx j) else 0) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjmem : j ∈ ks := List.mem_toFinset.mp hj
          have hja : j ≠ a := fun e ↦ hna (e ▸ hjmem)
          have hpn : prev.1 j = n := by rw [hprev_fst]; simp [hjmem]
          have hcn : cur.1 j = n := by rw [hcur_fst]; simp [hjmem]
          rw [dite_eq_left hpn, dite_eq_left hcn]
          refine congrArg (fun r ↦ E r (jdx j)) ?_
          simp only [fidx, hja, ↓reduceDIte]; exact Fin.ext rfl
        rw [hprod, show (ks ++ [a]).toFinset = insert a ks.toFinset by ext j; simp,
          Finset.prod_insert (by simpa using hna), dite_eq_left hcur_a, mul_comm]
      · intro c _ hcne
        have hf : ¬ ∀ j : Fin m, j ∉ ks →
            (if hj : prev.1 j = l then jdx j = Fin.cast hj (fidx c j) else False) := by
          intro hc; have ha0 := hc a hna
          simp only [ha_eq, ↓reduceDIte, fidx] at ha0
          exact hcne (Fin.ext (by simpa [c₀] using (congrArg Fin.val ha0).symm))
        rw [ite_eq_right hf, zero_mul]
      · exact fun hc ↦ absurd (Finset.mem_univ c₀) hc
    · rw [ite_eq_right htail]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hf : ¬ ∀ j : Fin m, j ∉ ks →
          (if hj : prev.1 j = l then jdx j = Fin.cast hj (fidx c j) else False) := by
        intro hc; apply htail; intro j hj
        have ⟨hjk, hja⟩ : j ∉ ks ∧ j ≠ a := by simpa using hj
        have hpl : prev.1 j = l := by rw [hprev_fst]; simp [hjk]
        have hcl : cur.1 j = l := by rw [hcur_fst]; simp [hj]
        have hj0 := hc j hjk; simp only [hpl, hcl, ↓reduceDIte, fidx, hja] at hj0 ⊢
        rw [hj0]; exact Fin.ext rfl
      rw [ite_eq_right hf, zero_mul]

/-- Applying `hetModeMatrixProd` sequentially across modes `0, …, m - 1` yields
`rectAllModeProd`. -/
theorem seqRectModeProd_eq_rectAllModeProd (A : CubicTensor m l R)
    (E : Matrix (Fin n) (Fin l) R) : seqRectModeProd A E = rectAllModeProd A E := by
  have hfst : ((List.finRange m).foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 = fun _ ↦ n := by
    rw [foldl_seqRectStep_fst A E (List.finRange m) (List.nodup_finRange m)]; funext j; simp
  funext idx; rw [seqRectModeProd_def]
  change (if h : ((List.finRange m).foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 = fun _ ↦ n then
      ((List.finRange m).foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).2
        (fun j ↦ Fin.cast (congrFun h j).symm (idx j)) else 0) = _
  rw [dite_eq_left hfst,
    foldl_seqRectStep_snd A E (List.finRange m) (List.nodup_finRange m), rectAllModeProd_apply]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  have hvac : ∀ j : Fin m, j ∉ List.finRange m →
      (if hj : ((List.finRange m).foldl (seqRectStep E) ⟨fun _ ↦ l, A⟩).1 j = l then
        jdx j = Fin.cast hj (Fin.cast (congrFun hfst j).symm (idx j)) else False) :=
    fun j hj ↦ absurd (List.mem_finRange j) hj
  rw [ite_eq_left hvac]; congr 1
  rw [show (List.finRange m).toFinset = Finset.univ by ext j; simp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left (congrFun hfst j)]; rfl

end RectModeProd

/-! ### Section 2: Shao's general product of cubic tensors -/

section MatrixIdentity
variable {n : ℕ} {R : Type*} [Zero R] [One R]

/-- Viewing the `n × n` identity matrix as an order-2 cubic tensor yields `identity 2 n`. -/
@[simp, grind =] theorem ofMatrix_one :
    ofMatrix (1 : Matrix (Fin n) (Fin n) R) = identity 2 n := by
  funext idx
  simp only [ofMatrix_apply, Matrix.one_apply, identity_apply, Nat.zero_lt_two, ↓reduceDIte]
  have heq : (∀ k : Fin 2, idx k = idx 0) ↔ idx 0 = idx 1 :=
    ⟨fun h ↦ (h 1).symm, fun h k ↦ by fin_cases k <;> simp [h]⟩
  simp only [Fin.zero_eta, heq]

end MatrixIdentity

section GenProd
variable {m k l n : ℕ} {R : Type*} [CommSemiring R]

/-- Shao's general product `genProd A B` (`A · B`) of an order-`m` tensor `A` and an order-`k`
tensor `B` of common dimension `n`, producing an order-`((m - 1) * (k - 1) + 1)` tensor (and `0` if
`m = 0` or `k = 0`). -/
@[expose] def genProd (A : CubicTensor m n R) (B : CubicTensor k n R) :
    CubicTensor ((m - 1) * (k - 1) + 1) n R :=
  fun idx ↦ if h : 1 ≤ m ∧ 1 ≤ k then
    ∑ j : Fin (m - 1) → Fin n,
      A (Fin.cons (idx ⟨0, Nat.succ_pos _⟩) j ∘ Fin.cast (Nat.sub_add_cancel h.1).symm) *
        ∏ r : Fin (m - 1), B (Fin.cons (j r)
          (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1,
            Nat.succ_lt_succ (lt_of_lt_of_le ((Nat.succ_mul r.val (k - 1)).symm ▸
              Nat.add_lt_add_left s.isLt (r.val * (k - 1)))
              (Nat.mul_le_mul_right (k - 1) r.isLt))⟩) ∘
          Fin.cast (Nat.sub_add_cancel h.2).symm)
  else 0

theorem genProd_def (A : CubicTensor m n R) (B : CubicTensor k n R) :
    genProd A B = fun idx ↦ if h : 1 ≤ m ∧ 1 ≤ k then
      ∑ j : Fin (m - 1) → Fin n,
        A (Fin.cons (idx ⟨0, Nat.succ_pos _⟩) j ∘ Fin.cast (Nat.sub_add_cancel h.1).symm) *
          ∏ r : Fin (m - 1), B (Fin.cons (j r)
            (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1,
              Nat.succ_lt_succ (lt_of_lt_of_le ((Nat.succ_mul r.val (k - 1)).symm ▸
                Nat.add_lt_add_left s.isLt (r.val * (k - 1)))
                (Nat.mul_le_mul_right (k - 1) r.isLt))⟩) ∘
            Fin.cast (Nat.sub_add_cancel h.2).symm)
    else 0 := rfl

@[simp, grind =] theorem genProd_apply (A : CubicTensor m n R) (B : CubicTensor k n R)
    (idx : Fin ((m - 1) * (k - 1) + 1) → Fin n) :
    genProd A B idx = if h : 1 ≤ m ∧ 1 ≤ k then
      ∑ j : Fin (m - 1) → Fin n,
        A (Fin.cons (idx ⟨0, Nat.succ_pos _⟩) j ∘ Fin.cast (Nat.sub_add_cancel h.1).symm) *
          ∏ r : Fin (m - 1), B (Fin.cons (j r)
            (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1,
              Nat.succ_lt_succ (lt_of_lt_of_le ((Nat.succ_mul r.val (k - 1)).symm ▸
                Nat.add_lt_add_left s.isLt (r.val * (k - 1)))
                (Nat.mul_le_mul_right (k - 1) r.isLt))⟩) ∘
            Fin.cast (Nat.sub_add_cancel h.2).symm)
    else 0 := rfl

/-- Explicit entry formula for `genProd` when `1 ≤ m` and `1 ≤ k`. -/
theorem genProd_apply_of_pos (hm : 1 ≤ m) (hk : 1 ≤ k) (A : CubicTensor m n R)
    (B : CubicTensor k n R) (idx : Fin ((m - 1) * (k - 1) + 1) → Fin n) :
    genProd A B idx = ∑ j : Fin (m - 1) → Fin n,
      A (Fin.cons (idx ⟨0, Nat.succ_pos _⟩) j ∘ Fin.cast (Nat.sub_add_cancel hm).symm) *
        ∏ r : Fin (m - 1), B (Fin.cons (j r)
          (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1,
            Nat.succ_lt_succ (lt_of_lt_of_le ((Nat.succ_mul r.val (k - 1)).symm ▸
              Nat.add_lt_add_left s.isLt (r.val * (k - 1)))
              (Nat.mul_le_mul_right (k - 1) r.isLt))⟩) ∘
          Fin.cast (Nat.sub_add_cancel hk).symm) := by
  simp only [genProd_apply, hm, hk, and_self, ↓reduceDIte]

@[simp, grind =] theorem genProd_zero_left (B : CubicTensor k n R) :
    genProd (0 : CubicTensor m n R) B = 0 := by
  funext idx; by_cases h : 1 ≤ m ∧ 1 ≤ k <;> simp [genProd_apply, h]

private lemma castOrder_genProd_left {m₁ m₂ : ℕ} (h : m₁ = m₂) (A : CubicTensor m₁ n R)
    (B : CubicTensor k n R) {p : ℕ}
    (hp₁ : (m₁ - 1) * (k - 1) + 1 = p) (hp₂ : (m₂ - 1) * (k - 1) + 1 = p) :
    castOrder hp₂ (genProd (castOrder h A) B) = castOrder hp₁ (genProd A B) := by
  subst h; rfl

private lemma ofMatrix_genProd_apply (hm : 1 ≤ m) (Q : Matrix (Fin n) (Fin n) R)
    (A : CubicTensor m n R) (idx : Fin m → Fin n) :
    castOrder (by omega) (genProd (ofMatrix Q) A) idx =
      ∑ j₀ : Fin n, Q (idx ⟨0, hm⟩) j₀ *
        A (consCast hm j₀ (fun s : Fin (m - 1) ↦ idx ⟨s.val + 1, by omega⟩)) := by
  rw [castOrder_apply, genProd_apply_of_pos (by decide) hm,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [Fin.prod_univ_one]
  simp only [Equiv.funUnique_symm_apply, ofMatrix_apply, Function.comp_apply]
  refine congrArg₂ (· * ·) rfl (congrArg A ?_)
  change (Fin.cons j₀ (fun s : Fin (m - 1) ↦ idx (Fin.cast _ ⟨0 * (m - 1) + s.val + 1, _⟩)) ∘
      Fin.cast _) = consCast hm j₀ (fun s : Fin (m - 1) ↦ idx ⟨s.val + 1, by omega⟩)
  unfold consCast; congr 1; congr 1; funext s; exact congrArg idx (Fin.ext (by simp))

private lemma genProd_ofMatrix_apply (hm : 1 ≤ m) (A : CubicTensor m n R)
    (M : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    castOrder (by omega) (genProd A (ofMatrix M)) idx =
      ∑ j : Fin (m - 1) → Fin n,
        A (consCast hm (idx ⟨0, hm⟩) j) * ∏ r : Fin (m - 1), M (j r) (idx ⟨r.val +
          1, by omega⟩) := by
  rw [castOrder_apply, genProd_apply_of_pos hm (by decide)]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun r _ ↦ ?_)
  simp only [ofMatrix_apply, Function.comp_apply]
  change M (j r) (idx (Fin.cast _ ⟨r.val * (2 - 1) + 0 + 1, _⟩)) =
    M (j r) (idx ⟨r.val + 1, by omega⟩)
  exact congrArg (M (j r)) (congrArg idx (Fin.ext (by simp)))

/-- On order-2 tensors corresponding to `n × n` matrices, `genProd` coincides with standard matrix
multiplication. -/
theorem genProd_ofMatrix_ofMatrix (M N : Matrix (Fin n) (Fin n) R) :
    genProd (ofMatrix M) (ofMatrix N) = ofMatrix (M * N) := by
  funext idx
  have h := ofMatrix_genProd_apply (by decide) M (ofMatrix N) idx
  rw [castOrder_rfl] at h; rw [h, ofMatrix_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Right-multiplying an order-`m` tensor (`1 ≤ m`) by the order-2 identity tensor preserves `A`. -/
theorem genProd_identity_two (hm : 1 ≤ m) (A : CubicTensor m n R) :
    castOrder (by omega) (genProd A (identity 2 n)) = A := by
  funext idx; rw [← ofMatrix_one, genProd_ofMatrix_apply hm]
  let j₀ : Fin (m - 1) → Fin n := fun r ↦ idx ⟨r.val + 1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [j₀, Matrix.one_apply, ↓reduceIte, Finset.prod_const_one, mul_one, consCast_eta]
  · intro j _ hjne
    have ⟨r, hr⟩ : ∃ r : Fin (m - 1), j r ≠ j₀ r := by
      by_contra hall; push Not at hall; exact hjne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [j₀, hr]), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- Left-multiplying an order-`m` tensor (`1 ≤ m`) by the order-2 identity tensor preserves `A`. -/
theorem identity_two_genProd (hm : 1 ≤ m) (A : CubicTensor m n R) :
    castOrder (by omega) (genProd (identity 2 n) A) = A := by
  funext idx; rw [← ofMatrix_one, ofMatrix_genProd_apply hm, Finset.sum_eq_single (idx ⟨0, hm⟩)]
  · simp only [Matrix.one_apply, ↓reduceIte, one_mul, consCast_eta]
  · intro j₀ _ hjne; simp [hjne.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right-multiplying `diagonal d` (`1 ≤ m`) by `identity k n` (`1 ≤ k`) yields `diagonal d` of
order `(m - 1) * (k - 1) + 1`. -/
theorem diagonal_genProd_identity (hm : 1 ≤ m) (hk : 1 ≤ k) (d : Fin n → R) :
    genProd (diagonal (m := m) d) (identity k n) = diagonal d := by
  funext idx; rw [genProd_apply_of_pos hm hk]
  let i₀ := idx ⟨0, Nat.succ_pos _⟩
  have hlt (r : Fin (m - 1)) (s : Fin (k - 1)) :
      r.val * (k - 1) + s.val + 1 < (m - 1) * (k - 1) + 1 :=
    Nat.succ_lt_succ (lt_of_lt_of_le ((Nat.succ_mul r.val (k - 1)).symm ▸
      Nat.add_lt_add_left s.isLt (r.val * (k - 1))) (Nat.mul_le_mul_right (k - 1) r.isLt))
  rw [Finset.sum_eq_single (fun _ : Fin (m - 1) ↦ i₀)]
  · change diagonal d (consCast hm i₀ (fun _ ↦ i₀)) *
        ∏ r : Fin (m - 1), identity k n (consCast hk i₀
          (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1, hlt r s⟩)) = diagonal d idx
    rw [consCast_const hm i₀, diagonal_apply_const hm d i₀, diagonal_apply]
    simp only [Nat.succ_pos _, ↓reduceDIte]
    split_ifs with hall
    · have hprod : ∀ r ∈ (Finset.univ : Finset (Fin (m - 1))),
          (identity k n : CubicTensor k n R) (consCast hk i₀
            (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1, hlt r s⟩)) = 1 := by
        intro r _
        have hconst : consCast hk i₀
            (fun s : Fin (k - 1) ↦ idx ⟨r.val * (k - 1) + s.val + 1, hlt r s⟩) =
            fun _ : Fin k ↦ i₀ := by
          rw [← consCast_const hk i₀]; congr 1; funext s; exact hall _
        rw [hconst, identity_apply_const hk]
      rw [Finset.prod_eq_one hprod, mul_one]
    · push Not at hall; rcases hall with ⟨t, ht⟩
      have ht0 : t.val ≠ 0 := fun e ↦ ht (congrArg idx (Fin.ext e))
      let u : Fin ((m - 1) * (k - 1)) := ⟨t.val - 1, by omega⟩
      let rs := (blockIdxEquiv (m - 1) (k - 1)).symm u
      have hu : blockIdx (m - 1) (k - 1) rs.1 rs.2 = u :=
        (blockIdxEquiv (m - 1) (k - 1)).apply_symm_apply u
      have hval : rs.1.val * (k - 1) + rs.2.val + 1 = t.val := by
        have hv := congrArg Fin.val hu; dsimp [blockIdx, u] at hv; omega
      have hku : 1 < k := by
        by_contra hle; have hk1 : k - 1 = 0 := by omega
        exact Nat.not_lt_zero rs.2.val (hk1 ▸ rs.2.isLt)
      have hzero : (identity k n : CubicTensor k n R) (consCast hk i₀
          (fun s : Fin (k - 1) ↦ idx ⟨rs.1.val * (k - 1) + s.val + 1, hlt rs.1 s⟩)) = 0 := by
        refine identity_apply_of_ne (j := ⟨0, hk⟩) (k := ⟨rs.2.val + 1, by omega⟩) ?_
        rw [consCast_zero, consCast_succ]
        exact fun heq ↦ ht ((congrArg idx (Fin.ext hval.symm)).trans heq.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ rs.1) hzero, mul_zero]
  · intro j _ hjne
    have ⟨r, hr⟩ : ∃ r : Fin (m - 1), j r ≠ i₀ := by
      by_contra hall; push Not at hall; exact hjne (funext hall)
    have hzero : diagonal (m := m) d (consCast hm i₀ j) = 0 := by
      refine diagonal_apply_of_ne d (j := ⟨r.val + 1, by omega⟩) (k := ⟨0, hm⟩) ?_
      rw [consCast_succ, consCast_zero]; exact hr
    change diagonal (m := m) d (consCast hm i₀ j) * _ = 0
    rw [hzero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Shao's general product of two identity cubic tensors (`1 ≤ m`, `1 ≤ k`) is the identity tensor
of order `(m - 1) * (k - 1) + 1`. -/
theorem identity_genProd_identity (hm : 1 ≤ m) (hk : 1 ≤ k) :
    genProd (identity m n : CubicTensor m n R) (identity k n) =
      identity ((m - 1) * (k - 1) + 1) n :=
  diagonal_genProd_identity hm hk (fun _ ↦ 1)

private lemma assoc_idx_lt₁ {m' k' l' : ℕ} (u : Fin (m' * k')) (t : Fin l') :
    u.val * l' + t.val + 1 < m' * (k' * l') + 1 := by
  calc u.val * l' + t.val + 1 ≤ u.val * l' + l' := by omega
    _ = (u.val + 1) * l' := by ring
    _ ≤ (m' * k') * l' := Nat.mul_le_mul_right l' u.isLt
    _ = m' * (k' * l') := by ring
    _ < m' * (k' * l') + 1 := Nat.lt_succ_self _

private lemma assoc_idx_lt₂ {m' k' l' : ℕ} (r : Fin m') (s : Fin k') (t : Fin l') :
    r.val * (k' * l') + (s.val * l' + t.val) + 1 < m' * (k' * l') + 1 := by
  calc r.val * (k' * l') + (s.val * l' + t.val) + 1
      ≤ r.val * (k' * l') + (s.val * l' + l') := by omega
    _ = r.val * (k' * l') + (s.val + 1) * l' := by ring
    _ ≤ r.val * (k' * l') + k' * l' := Nat.add_le_add_left (Nat.mul_le_mul_right l' s.isLt) _
    _ = (r.val + 1) * (k' * l') := by ring
    _ ≤ m' * (k' * l') := Nat.mul_le_mul_right (k' * l') r.isLt
    _ < m' * (k' * l') + 1 := Nat.lt_succ_self _

/-- Associativity of Shao's general product for tensors of positive orders `1 ≤ m`, `1 ≤ k`,
`1 ≤ l`. -/
theorem genProd_assoc (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (A : CubicTensor m n R) (B : CubicTensor k n R) (C : CubicTensor l n R) :
    castOrder (by simp only [Nat.add_sub_cancel]; ring) (genProd (genProd A B) C) =
      genProd A (genProd B C) := by
  funext idx
  rw [castOrder_apply, genProd_apply_of_pos (Nat.succ_pos _) hl,
    genProd_apply_of_pos hm (Nat.succ_pos _)]
  let m' := m - 1; let k' := k - 1; let l' := l - 1; let i₀ := idx ⟨0, Nat.succ_pos _⟩
  have hlhs_step (p : Fin (m' * k') → Fin n) :
      genProd A B (Fin.cons i₀ p ∘ Fin.cast rfl) =
        ∑ j : Fin m' → Fin n, A (consCast hm i₀ j) *
          ∏ r : Fin m', B (consCast hk (j r) (fun s : Fin k' ↦ p (blockIdx m' k' r s))) := by
    rw [genProd_apply_of_pos hm hk]; rfl
  simp only [Function.comp_apply]
  change (∑ p : Fin (m' * k') → Fin n,
      genProd A B (Fin.cons i₀ p ∘ Fin.cast rfl) *
        ∏ u : Fin (m' * k'), C (consCast hl (p u)
          (fun t : Fin l' ↦ idx ⟨u.val * l' + t.val + 1, assoc_idx_lt₁ u t⟩))) = _
  simp_rw [hlhs_step, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  rw [← Equiv.sum_comp (blockFunEquiv m' k' (Fin n)).symm]
  have hprod_factor (q : Fin m' → Fin k' → Fin n) :
      (∏ r : Fin m', B (consCast hk (j r)
        (fun s : Fin k' ↦ (blockFunEquiv m' k' (Fin n)).symm q (blockIdx m' k' r s)))) *
        (∏ u : Fin (m' * k'), C (consCast hl ((blockFunEquiv m' k' (Fin n)).symm q u)
          (fun t : Fin l' ↦ idx ⟨u.val * l' + t.val + 1, assoc_idx_lt₁ u t⟩))) =
      ∏ r : Fin m', (B (consCast hk (j r) (q r)) *
        ∏ s : Fin k', C (consCast hl (q r s)
          (fun t : Fin l' ↦ idx ⟨r.val * (k' * l') + (s.val * l' + t.val) + 1,
            assoc_idx_lt₂ r s t⟩))) := by
    rw [Finset.prod_mul_distrib]; refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun r _ ↦ congrArg B ?_
      have hqr : (fun s : Fin k' ↦ (blockFunEquiv m' k' (Fin n)).symm q (blockIdx m' k' r s)) =
          q r := funext fun s ↦
        congrFun (congrFun ((blockFunEquiv m' k' (Fin n)).apply_symm_apply q) r) s
      rw [hqr]
    · rw [prod_blockIdx]
      refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ congrArg C ?_
      have hqrs : (blockFunEquiv m' k' (Fin n)).symm q (blockIdx m' k' r s) = q r s :=
        congrFun (congrFun ((blockFunEquiv m' k' (Fin n)).apply_symm_apply q) r) s
      rw [hqrs]; congr 1; funext t; congr 1; exact Fin.ext (by dsimp [blockIdx]; ring)
  rw [Finset.sum_congr rfl fun q _ ↦ hprod_factor q]
  rw [show (∑ q : Fin m' → Fin k' → Fin n, ∏ r : Fin m', _) =
      ∏ r : Fin m', ∑ qr : Fin k' → Fin n, _ by
    simpa [Fintype.piFinset_univ] using (Fintype.prod_sum fun (r : Fin m') (qr : Fin k' → Fin n) ↦
      B (consCast hk (j r) qr) * ∏ s : Fin k', C (consCast hl (qr s)
        (fun t : Fin l' ↦ idx ⟨r.val * (k' * l') + (s.val * l' + t.val) + 1,
          assoc_idx_lt₂ r s t⟩))).symm]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [genProd_apply_of_pos hk hl]
  exact Finset.sum_congr rfl fun qr _ ↦ congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun _ _ ↦ rfl)

end GenProd

/-! ### Section 3: Homogeneous slice polynomials and contraction composition -/

section SliceHomogPoly
variable {m m₁ m₂ k n : ℕ} {R : Type*} [CommSemiring R]

/-- The `i`-th slice polynomial of an order-`m`, dimension-`n` cubic tensor `A` (`0` when `m = 0`),
defined as the degree-`(m - 1)` multivariate polynomial
`∑ j : Fin (m - 1) → Fin n, C (A (i, j_1, …, j_{m-1})) * ∏ r, X (j r)`. -/
@[expose] noncomputable def sliceHomogPoly (A : CubicTensor m n R) (i : Fin n) :
    MvPolynomial (Fin n) R :=
  if hm : 1 ≤ m then
    ∑ j : Fin (m - 1) → Fin n,
      MvPolynomial.C (A (Fin.cons i j ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
        ∏ r : Fin (m - 1), MvPolynomial.X (j r)
  else 0

theorem sliceHomogPoly_def (A : CubicTensor m n R) (i : Fin n) :
    sliceHomogPoly A i = if hm : 1 ≤ m then
      ∑ j : Fin (m - 1) → Fin n,
        MvPolynomial.C (A (Fin.cons i j ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
          ∏ r : Fin (m - 1), MvPolynomial.X (j r)
    else 0 := rfl

/-- Explicit sum formula for `sliceHomogPoly` when `1 ≤ m`. -/
theorem sliceHomogPoly_eq_of_pos (hm : 1 ≤ m) (A : CubicTensor m n R) (i : Fin n) :
    sliceHomogPoly A i = ∑ j : Fin (m - 1) → Fin n,
      MvPolynomial.C (A (Fin.cons i j ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
        ∏ r : Fin (m - 1), MvPolynomial.X (j r) := by
  simp only [sliceHomogPoly_def, hm, ↓reduceDIte]

@[simp, grind =] theorem sliceHomogPoly_zero_order (A : CubicTensor 0 n R) (i : Fin n) :
    sliceHomogPoly A i = 0 := by simp [sliceHomogPoly_def]

@[simp, grind =] theorem sliceHomogPoly_zero_left (i : Fin n) :
    sliceHomogPoly (0 : CubicTensor m n R) i = 0 := by
  by_cases hm : 1 ≤ m <;> simp [sliceHomogPoly_def, hm]

@[simp] theorem sliceHomogPoly_add (A B : CubicTensor m n R) (i : Fin n) :
    sliceHomogPoly (A + B) i = sliceHomogPoly A i + sliceHomogPoly B i := by
  by_cases hm : 1 ≤ m
  · simp only [sliceHomogPoly_eq_of_pos hm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  · simp [sliceHomogPoly_def, hm]

@[simp] theorem sliceHomogPoly_smul_left (c : R) (A : CubicTensor m n R) (i : Fin n) :
    sliceHomogPoly (c • A) i = c • sliceHomogPoly A i := by
  by_cases hm : 1 ≤ m
  · simp only [sliceHomogPoly_eq_of_pos hm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
  · simp [sliceHomogPoly_def, hm]

/-- `sliceHomogPoly` is invariant under `castOrder`. -/
@[simp] theorem sliceHomogPoly_castOrder (h : m₁ = m₂) (A : CubicTensor m₁ n R) (i : Fin n) :
    sliceHomogPoly (castOrder h A) i = sliceHomogPoly A i := by subst h; rfl

/-- For `1 ≤ m`, `sliceHomogPoly A i` is homogeneous of degree `m - 1`. -/
theorem isHomogeneous_sliceHomogPoly (hm : 1 ≤ m) (A : CubicTensor m n R) (i : Fin n) :
    (sliceHomogPoly A i).IsHomogeneous (m - 1) := by
  rw [sliceHomogPoly_eq_of_pos hm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ MvPolynomial.IsHomogeneous.C_mul ?_ _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun r : Fin (m - 1) ↦ MvPolynomial.X (j r)) (fun _ ↦ 1)
    (fun r _ ↦ MvPolynomial.isHomogeneous_X R (j r))

/-- Evaluating `sliceHomogPoly A i` at `x : Fin n → R` recovers `A.vecContract x i` when `1 ≤ m`. -/
theorem eval_sliceHomogPoly (hm : 1 ≤ m) (A : CubicTensor m n R) (x : Fin n → R) (i : Fin n) :
    MvPolynomial.eval x (sliceHomogPoly A i) = A.vecContract x i := by
  rw [sliceHomogPoly_eq_of_pos hm, vecContract_eq_sum_cons hm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]; rfl

/-- Under Shao's general product (`1 ≤ m`, `1 ≤ k`), the `i`-th slice polynomial of `genProd A B`
is the polynomial substitution `MvPolynomial.aeval (sliceHomogPoly B) (sliceHomogPoly A i)`. -/
theorem sliceHomogPoly_genProd (hm : 1 ≤ m) (hk : 1 ≤ k) (A : CubicTensor m n R)
    (B : CubicTensor k n R) (i : Fin n) :
    sliceHomogPoly (genProd A B) i =
      MvPolynomial.aeval (sliceHomogPoly B) (sliceHomogPoly A i) := by
  let m' := m - 1; let k' := k - 1
  rw [sliceHomogPoly_eq_of_pos (Nat.succ_pos _), sliceHomogPoly_eq_of_pos hm, map_sum]
  have hrhs_step (j : Fin m' → Fin n) :
      (MvPolynomial.aeval (sliceHomogPoly B))
        (MvPolynomial.C (A (Fin.cons i j ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
          ∏ r : Fin m', MvPolynomial.X (j r)) =
      ∑ p : Fin (m' * k') → Fin n,
        MvPolynomial.C (A (consCast hm i j) *
          ∏ r : Fin m', B (consCast hk (j r) (fun s : Fin k' ↦ p (blockIdx m' k' r s)))) *
          ∏ u : Fin (m' * k'), MvPolynomial.X (p u) := by
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    simp only [MvPolynomial.aeval_X, sliceHomogPoly_eq_of_pos hk]
    change MvPolynomial.C (A (consCast hm i j)) *
        ∏ r : Fin m', ∑ qr : Fin k' → Fin n,
          MvPolynomial.C (B (consCast hk (j r) qr)) * ∏ s : Fin k', MvPolynomial.X (qr s) = _
    rw [show (∏ r : Fin m', ∑ qr : Fin k' → Fin n,
        MvPolynomial.C (B (consCast hk (j r) qr)) * ∏ s : Fin k', MvPolynomial.X (qr s)) =
        ∑ q : Fin m' → Fin k' → Fin n, ∏ r : Fin m',
          (MvPolynomial.C (B (consCast hk (j r) (q r))) *
            ∏ s : Fin k', MvPolynomial.X (q r s)) by
      simpa [Fintype.piFinset_univ] using Fintype.prod_sum fun (r : Fin m') (qr : Fin k' → Fin n) ↦
        MvPolynomial.C (B (consCast hk (j r) qr)) * ∏ s : Fin k', MvPolynomial.X (qr s)]
    rw [Finset.mul_sum, ← Equiv.sum_comp (blockFunEquiv m' k' (Fin n))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [blockFunEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib, ← map_prod, ← mul_assoc,
      ← MvPolynomial.C_mul]
    congr 1; exact (prod_blockIdx fun u ↦ MvPolynomial.X (p u)).symm
  rw [Finset.sum_congr rfl fun j _ ↦ hrhs_step j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]
  refine congrArg₂ (· * ·) (congrArg MvPolynomial.C ?_) rfl
  rw [genProd_apply_of_pos hm hk]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun _ _ ↦ rfl)

/-- Vector contraction of Shao's general product composes contractions (`1 ≤ m`, `1 ≤ k`):
`(genProd A B).vecContract x = A.vecContract (B.vecContract x)`. -/
theorem vecContract_genProd (hm : 1 ≤ m) (hk : 1 ≤ k) (A : CubicTensor m n R)
    (B : CubicTensor k n R) (x : Fin n → R) :
    (genProd A B).vecContract x = A.vecContract (B.vecContract x) := by
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id R := by ext r; simp
  funext i
  rw [← eval_sliceHomogPoly (Nat.succ_pos _) (genProd A B) x i, sliceHomogPoly_genProd hm hk,
    MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval_eval₂, hcomp]
  simp only [eval_sliceHomogPoly hk B x, MvPolynomial.eval₂_id]
  exact eval_sliceHomogPoly hm A (B.vecContract x) i

/-- The `i`-th slice polynomial of `diagonal d` (`1 ≤ m`) is `C (d i) * X i ^ (m - 1)`. -/
theorem sliceHomogPoly_diagonal (hm : 1 ≤ m) (d : Fin n → R) (i : Fin n) :
    sliceHomogPoly (diagonal (m := m) d) i = MvPolynomial.C (d i) * MvPolynomial.X i ^ (m - 1) := by
  rw [sliceHomogPoly_eq_of_pos hm, Finset.sum_eq_single (fun _ : Fin (m - 1) ↦ i)]
  · change MvPolynomial.C (diagonal (m := m) d (consCast hm i (fun _ ↦ i))) * _ = _
    rw [consCast_const hm i, diagonal_apply_const hm, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro j _ hjne
    have ⟨r, hr⟩ : ∃ r : Fin (m - 1), j r ≠ i := by
      by_contra hall; push Not at hall; exact hjne (funext hall)
    have hzero : diagonal (m := m) d (consCast hm i j) = 0 := by
      refine diagonal_apply_of_ne d (j := ⟨r.val + 1, by omega⟩) (k := ⟨0, hm⟩) ?_
      rw [consCast_succ, consCast_zero]; exact hr
    change MvPolynomial.C (diagonal (m := m) d (consCast hm i j)) * _ = 0
    rw [hzero, map_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The `i`-th slice polynomial of `identity m n` (`1 ≤ m`) is `X i ^ (m - 1)`. -/
theorem sliceHomogPoly_identity (hm : 1 ≤ m) (i : Fin n) :
    sliceHomogPoly (identity m n : CubicTensor m n R) i = MvPolynomial.X i ^ (m - 1) := by
  rw [identity_def, sliceHomogPoly_diagonal hm, map_one, one_mul]

/-- For an order-2 cubic tensor `A`, the linear coefficient of `X j` in `sliceHomogPoly A i` equals
`A.toMatrix i j`. -/
theorem coeff_sliceHomogPoly_two (A : CubicTensor 2 n R) (i j : Fin n) :
    (sliceHomogPoly A i).coeff (Finsupp.single j 1) = A.toMatrix i j := by
  have hpoly : sliceHomogPoly A i =
      ∑ k : Fin n, MvPolynomial.monomial (Finsupp.single k 1) (A ![i, k]) := by
    rw [sliceHomogPoly_eq_of_pos (by decide),
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin n)).symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.prod_univ_one]
    simp only [Equiv.funUnique_symm_apply, Function.comp_def, MvPolynomial.C_mul_X_eq_monomial]
    exact congrArg (fun idx ↦ MvPolynomial.monomial (Finsupp.single k 1) (A idx))
      (funext fun t ↦ by fin_cases t <;> rfl)
  rw [hpoly, toMatrix_apply, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial,
    (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)).eq_iff]
  rw [Finset.sum_ite_eq Finset.univ j]; simp

end SliceHomogPoly

/-! ### Section 4: Factorization of `allModeMatrixProd`, congruence, and permutation matrices -/

section CongruenceAndPerm
variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- Factorization of `allModeMatrixProd` via Shao's general product (`1 ≤ m`):
`A ×_0 Q ×_1 ⋯ ×_{m-1} Q = Q · A · Qᵀ`. -/
theorem allModeMatrixProd_eq_genProd (hm : 1 ≤ m) (A : CubicTensor m n R)
    (Q : Matrix (Fin n) (Fin n) R) :
    A.allModeMatrixProd Q =
      castOrder (by omega) (genProd (genProd (ofMatrix Q) A) (ofMatrix Qᵀ)) := by
  have h₁ : (2 - 1) * (m - 1) + 1 = m := by omega
  have h₂ : (m - 1) * (2 - 1) + 1 = m := by omega
  let A₁ : CubicTensor m n R := castOrder h₁ (genProd (ofMatrix Q) A)
  rw [(castOrder_genProd_left h₁ (genProd (ofMatrix Q) A) (ofMatrix Qᵀ) (by omega) h₂).symm]
  funext idx; rw [allModeMatrixProd_apply, genProd_ofMatrix_apply hm A₁ Qᵀ idx]
  simp only [A₁, ofMatrix_genProd_apply hm Q A, Finset.sum_mul, Matrix.transpose_apply]
  rw [← Equiv.sum_comp (consCastEquiv hm), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j₀ _ ↦ ?_
  simp only [consCastEquiv, Equiv.coe_fn_mk, consCast_zero]
  have hhead : consCast hm j₀
      (fun s : Fin (m - 1) ↦ consCast hm (idx ⟨0, hm⟩) j ⟨s.val + 1, by omega⟩) =
      consCast hm j₀ j := rfl
  rw [hhead, ← Finset.mul_prod_erase Finset.univ (fun k ↦ Q (idx k) (consCast hm j₀ j k))
    (Finset.mem_univ ⟨0, hm⟩), consCast_zero,
    prod_erase_zero_consCast hm j₀ j (fun k c ↦ Q (idx k) c)]
  ring

/-- Two order-`m`, dimension-`n` cubic tensors `A` and `B` are congruent if
`B = A.allModeMatrixProd Q` for some invertible matrix `Q : Matrix (Fin n) (Fin n) R`
(`IsUnit Q`). -/
@[expose] def IsCongruent (A B : CubicTensor m n R) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q ∧ B = A.allModeMatrixProd Q

theorem isCongruent_def (A B : CubicTensor m n R) :
    IsCongruent A B =
      (∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q ∧ B = A.allModeMatrixProd Q) := rfl

@[grind =] theorem isCongruent_iff (A B : CubicTensor m n R) :
    IsCongruent A B ↔
      ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q ∧ B = A.allModeMatrixProd Q := Iff.rfl

/-- `IsCongruent` is reflexive. -/
theorem IsCongruent.refl (A : CubicTensor m n R) : IsCongruent A A :=
  ⟨1, isUnit_one, (allModeMatrixProd_one A).symm⟩

/-- `IsCongruent` is symmetric. -/
theorem IsCongruent.symm {A B : CubicTensor m n R} (h : IsCongruent A B) :
    IsCongruent B A := by
  rcases h with ⟨Q, ⟨u, rfl⟩, rfl⟩
  refine ⟨((u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R), u⁻¹.isUnit, ?_⟩
  rw [allModeMatrixProd_allModeMatrixProd, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    allModeMatrixProd_one]

/-- `IsCongruent` is transitive. -/
theorem IsCongruent.trans {A B C : CubicTensor m n R} (hAB : IsCongruent A B)
    (hBC : IsCongruent B C) : IsCongruent A C := by
  rcases hAB with ⟨Q₁, hQ₁, rfl⟩; rcases hBC with ⟨Q₂, hQ₂, rfl⟩
  exact ⟨Q₂ * Q₁, hQ₂.mul hQ₁, allModeMatrixProd_allModeMatrixProd A Q₁ Q₂⟩

/-- Only the zero tensor is congruent to `0` on the left. -/
theorem isCongruent_zero_left_iff (B : CubicTensor m n R) :
    IsCongruent (0 : CubicTensor m n R) B ↔ B = 0 := by
  refine ⟨fun ⟨Q, _, hB⟩ ↦ ?_, fun hB ↦ by rw [hB]; exact IsCongruent.refl 0⟩
  rw [hB]; funext idx; simp [allModeMatrixProd_apply]

/-- Only the zero tensor is congruent to `0` on the right. -/
theorem isCongruent_zero_right_iff (A : CubicTensor m n R) :
    IsCongruent A (0 : CubicTensor m n R) ↔ A = 0 :=
  ⟨fun h ↦ (isCongruent_zero_left_iff A).mp h.symm, fun hA ↦ by rw [hA]; exact IsCongruent.refl 0⟩

/-- For `1 ≤ m`, `IsCongruent A B` holds iff `B = Q · A · Qᵀ` for an invertible matrix
`Q : Matrix (Fin n) (Fin n) R` via Shao's general product. -/
theorem isCongruent_iff_genProd (hm : 1 ≤ m) (A B : CubicTensor m n R) :
    IsCongruent A B ↔ ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q ∧
      B = castOrder (by omega) (genProd (genProd (ofMatrix Q) A) (ofMatrix Qᵀ)) := by
  simp only [isCongruent_iff, allModeMatrixProd_eq_genProd hm]

/-- Two order-`m`, dimension-`n` cubic tensors `A` and `B` are permutationally congruent if
`B = A.allModeMatrixProd σ.toPEquiv.toMatrix` for some permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def IsPermCongruent (A B : CubicTensor m n R) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), B = A.allModeMatrixProd σ.toPEquiv.toMatrix

theorem isPermCongruent_def (A B : CubicTensor m n R) :
    IsPermCongruent A B =
      (∃ σ : Equiv.Perm (Fin n), B = A.allModeMatrixProd σ.toPEquiv.toMatrix) := rfl

@[grind =] theorem isPermCongruent_iff (A B : CubicTensor m n R) :
    IsPermCongruent A B ↔
      ∃ σ : Equiv.Perm (Fin n), B = A.allModeMatrixProd σ.toPEquiv.toMatrix := Iff.rfl

private lemma isUnit_permMatrix (σ : Equiv.Perm (Fin n)) :
    IsUnit (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) := by
  let P : Matrix (Fin n) (Fin n) R := σ.toPEquiv.toMatrix
  let Q : Matrix (Fin n) (Fin n) R := σ⁻¹.toPEquiv.toMatrix
  have hPQ : P * Q = 1 := by
    ext i j; simp only [P, Q, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [PEquiv.toMatrix_apply]
    · intro k _ hki
      simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      split_ifs with h1
      · exact absurd h1.symm hki
      all_goals simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hQP : Q * P = 1 := by
    ext i j; simp only [P, Q, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · simp [PEquiv.toMatrix_apply]
    · intro k _ hki
      simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      split_ifs with h1
      · exact absurd h1.symm hki
      all_goals simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩

/-- Every permutational congruence is a tensor congruence. -/
theorem IsPermCongruent.isCongruent {A B : CubicTensor m n R} (h : IsPermCongruent A B) :
    IsCongruent A B := by
  rcases h with ⟨σ, rfl⟩; exact ⟨σ.toPEquiv.toMatrix, isUnit_permMatrix σ, rfl⟩

/-- Entrywise action of a permutation matrix under `allModeMatrixProd`:
`(A.allModeMatrixProd σ.toPEquiv.toMatrix) idx = A (σ ∘ idx)`. -/
theorem allModeMatrixProd_permMatrix_apply (A : CubicTensor m n R) (σ : Equiv.Perm (Fin n))
    (idx : Fin m → Fin n) :
    (A.allModeMatrixProd σ.toPEquiv.toMatrix) idx = A (σ ∘ idx) := by
  rw [allModeMatrixProd_apply, Finset.sum_eq_single (σ ∘ idx)]
  · simp [PEquiv.toMatrix_apply]
  · intro jdx _ hjne
    have ⟨k, hk⟩ : ∃ k : Fin m, jdx k ≠ σ (idx k) := by
      by_contra hall; push Not at hall; exact hjne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [PEquiv.toMatrix_apply, hk.symm]),
      mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `IsPermCongruent` is reflexive. -/
theorem IsPermCongruent.refl (A : CubicTensor m n R) : IsPermCongruent A A :=
  ⟨1, by funext idx; rw [allModeMatrixProd_permMatrix_apply]; rfl⟩

/-- `IsPermCongruent` is symmetric. -/
theorem IsPermCongruent.symm {A B : CubicTensor m n R} (h : IsPermCongruent A B) :
    IsPermCongruent B A := by
  rcases h with ⟨σ, rfl⟩; refine ⟨σ⁻¹, ?_⟩; funext idx
  rw [allModeMatrixProd_permMatrix_apply, allModeMatrixProd_permMatrix_apply]
  simp [Function.comp_def]

/-- `IsPermCongruent` is transitive. -/
theorem IsPermCongruent.trans {A B C : CubicTensor m n R} (hAB : IsPermCongruent A B)
    (hBC : IsPermCongruent B C) : IsPermCongruent A C := by
  rcases hAB with ⟨σ₁, rfl⟩; rcases hBC with ⟨σ₂, rfl⟩; refine ⟨σ₁ * σ₂, ?_⟩; funext idx
  rw [allModeMatrixProd_permMatrix_apply, allModeMatrixProd_permMatrix_apply,
    allModeMatrixProd_permMatrix_apply]
  rfl

/-- The identity cubic tensor `identity m n` is invariant under all-mode multiplication by any
permutation matrix. -/
@[simp, grind =] theorem allModeMatrixProd_identity_permMatrix (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    (identity m n : CubicTensor m n R).allModeMatrixProd σ.toPEquiv.toMatrix = identity m n := by
  funext idx; rw [allModeMatrixProd_permMatrix_apply]
  simp only [identity_apply, Function.comp_apply, σ.injective.eq_iff]

/-- Conjugating `identity m n` (`1 ≤ m`) by a permutation matrix via Shao's general product yields
`identity m n`. -/
theorem permMatrix_genProd_identity_transpose (hm : 1 ≤ m) (σ : Equiv.Perm (Fin n)) :
    castOrder (by omega)
      (genProd (genProd (ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R))
        (identity m n : CubicTensor m n R))
        (ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)ᵀ)) =
      identity m n := by
  rw [← allModeMatrixProd_eq_genProd hm, allModeMatrixProd_identity_permMatrix]

end CongruenceAndPerm

/-! ### Section 5: Non-commutativity and higher-order witnesses on `Fin 2` -/

section Witnesses

/-- Shao's general product is non-commutative on `CubicTensor 2 2 R` over any nontrivial
commutative semiring `R`. -/
theorem exists_genProd_ne_comm_two {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ A B : CubicTensor 2 2 R, genProd A B ≠ genProd B A := by
  let A : CubicTensor 2 2 R := ofMatrix (Matrix.of ![![0, 1], ![0, 0]])
  let B : CubicTensor 2 2 R := ofMatrix (Matrix.of ![![0, 1], ![1, 0]])
  refine ⟨A, B, fun h ↦ ?_⟩
  have h00 := congrFun h ![0, 0]
  simp only [A, B, genProd_ofMatrix_ofMatrix, ofMatrix_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero, zero_add] at h00
  exact one_ne_zero h00

private def orderThreeWitness (R : Type*) [Zero R] [One R] : CubicTensor 3 2 R :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 then 1 else 0

private lemma orderThreeWitness_apply {R : Type*} [Zero R] [One R] (idx : Fin 3 → Fin 2) :
    orderThreeWitness R idx = if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 then 1 else 0 := rfl

private lemma orderThreeWitness_genProd_swapMatrix_apply {R : Type*} [CommSemiring R]
    (idx : Fin 3 → Fin 2) :
    genProd (orderThreeWitness R) (ofMatrix (Matrix.of ![![(0 : R), 1], ![1, 0]])) idx =
      if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 0 then 1 else 0 := by
  change castOrder rfl
      (genProd (orderThreeWitness R) (ofMatrix (Matrix.of ![![(0 : R), 1], ![1, 0]]))) idx = _
  rw [genProd_ofMatrix_apply (by decide), Finset.sum_eq_single ![0, 1]]
  · have hcons : consCast (by decide) (idx ⟨0, by decide⟩) ![0, 1] = ![idx 0, 0, 1] := by
      funext k; fin_cases k <;> rfl
    rw [hcons, orderThreeWitness_apply, Fin.prod_univ_two]
    change (if ![idx 0, 0, 1] 0 = 0 ∧ ![idx 0, 0, 1] 1 = 0 ∧ ![idx 0, 0, 1] 2 = 1 then
        (1 : R) else 0) *
      ((Matrix.of ![![(0 : R), 1], ![1, 0]]) 0 (idx 1) *
        (Matrix.of ![![(0 : R), 1], ![1, 0]]) 1 (idx 2)) = _
    generalize idx 0 = a; generalize idx 1 = b; generalize idx 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  · intro j _ hjne
    have hcons : consCast (by decide) (idx ⟨0, by decide⟩) j = ![idx 0, j 0, j 1] := by
      funext k; fin_cases k <;> rfl
    have hnot : ¬ (j 0 = 0 ∧ j 1 = 1) := fun hj ↦
      hjne (funext fun r ↦ by fin_cases r <;> simp [hj.1, hj.2])
    rw [hcons, orderThreeWitness_apply]
    split_ifs with hc
    · exact absurd ⟨hc.2.1, hc.2.2⟩ hnot
    · simp only [zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Nontrivial order-`3` × order-`2` = order-`3` witness over any nontrivial commutative semiring
`R` whose general product is both nonzero and distinct from its left factor. -/
theorem exists_order_three_genProd_two_ne {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ (A : CubicTensor 3 2 R) (B : CubicTensor 2 2 R), genProd A B ≠ 0 ∧ genProd A B ≠ A := by
  let B : CubicTensor 2 2 R := ofMatrix (Matrix.of ![![0, 1], ![1, 0]])
  refine ⟨orderThreeWitness R, B, ?_, ?_⟩
  · intro h; have h010 := congrFun h ![0, 1, 0]
    rw [orderThreeWitness_genProd_swapMatrix_apply, Pi.zero_apply] at h010
    split_ifs at h010 with hc
    · exact one_ne_zero h010
    · exact hc (by decide)
  · intro h; have h010 := congrFun h ![0, 1, 0]
    rw [orderThreeWitness_genProd_swapMatrix_apply, orderThreeWitness_apply] at h010
    split_ifs at h010 with hc₁ hc₂
    · exact absurd hc₂ (by decide)
    · exact one_ne_zero h010
    · exact hc₁ (by decide)
    · exact hc₁ (by decide)

/-- Nontrivial permutational congruence witness: two distinct tensors in `CubicTensor 2 2 R` over
any nontrivial commutative semiring `R` that are permutationally congruent. -/
theorem exists_isPermCongruent_ne_two {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ A B : CubicTensor 2 2 R, A ≠ B ∧ IsPermCongruent A B := by
  refine ⟨diagonal ![(1 : R), 0], diagonal ![(0 : R), 1], ?_, ?_⟩
  · intro h; have h00 := congrFun h ![0, 0]
    simp only [diagonal_apply, Nat.zero_lt_two, ↓reduceDIte, Fin.forall_fin_two, Fin.isValue,
      Matrix.cons_val_zero, and_self, Matrix.cons_val_one] at h00
    exact one_ne_zero h00
  · refine ⟨Equiv.swap 0 1, ?_⟩; funext idx; rw [allModeMatrixProd_permMatrix_apply]
    simp only [diagonal_apply, Nat.zero_lt_two, ↓reduceDIte, Function.comp_apply,
      Fin.forall_fin_two, Fin.zero_eta, Equiv.swap_apply_def]
    generalize idx 0 = a; generalize idx 1 = b
    fin_cases a <;> fin_cases b <;> simp

end Witnesses

end PaperLib.CubicTensor
