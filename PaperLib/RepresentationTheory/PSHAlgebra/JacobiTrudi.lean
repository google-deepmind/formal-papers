module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Symmetric Polynomials, Jacobi–Trudi Duality, and Hall Orthonormality

Algebraic symmetric-function and determinant infrastructure for positive self-adjoint Hopf (PSH)
algebras over $\mathbb{Z}$ and arbitrary commutative rings under standard Lean axioms: $0$-$1$
matrix counts with prescribed row and column sums, elementary and complete homogeneous symmetric
polynomials in $N$ variables, alternating and Vandermonde determinants, polymorphic sequence
Jacobi–Trudi determinants, the Cauchy–Vandermonde Jacobi–Trudi identity, transpose duality over
any commutative ring, and Hall inner product orthonormality.

## Main declarations

- `RepresentationTheory.PSHAlgebra.zeroOneMatrixCount`,
  `RepresentationTheory.PSHAlgebra.zeroOneMatrixCount_comm`,
  `RepresentationTheory.PSHAlgebra.zeroOneMatrixCount_zero_left`: count of $r \times s$ binary
  matrices with prescribed row and column sums, transpose symmetry, and empty row evaluation.
- `RepresentationTheory.PSHAlgebra.elemSymPoly`, `RepresentationTheory.PSHAlgebra.compSymPoly`,
  `RepresentationTheory.PSHAlgebra.elemSymPoly_one`,
  `RepresentationTheory.PSHAlgebra.elemSymPoly_of_lt`,
  `RepresentationTheory.PSHAlgebra.sum_alternating_elemSymPoly_mul_compSymPoly`: elementary and
  complete homogeneous symmetric polynomials in $N$ variables over $\mathbb{Z}$ and their
  alternating generating-function identity.
- `RepresentationTheory.PSHAlgebra.altPoly`, `RepresentationTheory.PSHAlgebra.vandermondePoly`,
  `RepresentationTheory.PSHAlgebra.jacobiTrudi`,
  `RepresentationTheory.PSHAlgebra.map_jacobiTrudi`,
  `RepresentationTheory.PSHAlgebra.jacobiTrudi_eq_det_of_le`,
  `RepresentationTheory.PSHAlgebra.jacobiTrudi_of_colLen_le_one`,
  `RepresentationTheory.PSHAlgebra.jacobiTrudi_mul_vandermondePoly`: alternating polynomials,
  polymorphic Jacobi–Trudi determinants over any commutative ring, functoriality, padding
  invariance, single-row evaluation, and the Cauchy–Vandermonde Jacobi–Trudi theorem.
- `RepresentationTheory.PSHAlgebra.jacobiTrudi_dual`,
  `RepresentationTheory.PSHAlgebra.coeff_prod_elemSymPoly`,
  `RepresentationTheory.PSHAlgebra.inner_jacobiTrudi_eq_delta`,
  `RepresentationTheory.PSHAlgebra.inner_jacobiTrudi_left_eq_delta`: transpose duality and Hall
  inner product orthonormality.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory.PSHAlgebra

/-! ### Zero-one matrix counts -/

section ZeroOneMatrix

/-- The number of $r \times s$ binary matrices with row sums $\alpha$ and column sums $\beta$. -/
def zeroOneMatrixCount {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) : ℕ :=
  Fintype.card
    {M : Matrix (Fin r) (Fin s) Bool //
      (∀ i, (Finset.univ.filter fun j ↦ M i j = true).card = α i) ∧
      (∀ j, (Finset.univ.filter fun i ↦ M i j = true).card = β j)}

lemma zeroOneMatrixCount_def {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    zeroOneMatrixCount α β = Fintype.card {M : Matrix (Fin r) (Fin s) Bool //
      (∀ i, (Finset.univ.filter fun j ↦ M i j = true).card = α i) ∧
      (∀ j, (Finset.univ.filter fun i ↦ M i j = true).card = β j)} := rfl

/-- Transposing binary matrices swaps the row-sum and column-sum profiles. -/
theorem zeroOneMatrixCount_comm {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    zeroOneMatrixCount α β = zeroOneMatrixCount β α := by
  rw [zeroOneMatrixCount_def, zeroOneMatrixCount_def]
  refine Fintype.card_congr
    { toFun := fun ⟨M, hrow, hcol⟩ ↦ ⟨M.transpose, hcol, hrow⟩
      invFun := fun ⟨M, hrow, hcol⟩ ↦ ⟨M.transpose, hcol, hrow⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- With $0$ rows, a binary matrix with column sums $\beta$ exists (uniquely) if and only if every
column sum $\beta_j$ vanishes. -/
@[simp, grind =]
theorem zeroOneMatrixCount_zero_left {s : ℕ} (α : Fin 0 → ℕ) (β : Fin s → ℕ) :
    zeroOneMatrixCount α β = if ∀ j, β j = 0 then 1 else 0 := by
  rw [zeroOneMatrixCount_def]
  by_cases hβ : ∀ j, β j = 0
  · rw [ite_eq_left hβ]
    have huniq : Unique {M : Matrix (Fin 0) (Fin s) Bool //
        (∀ i, (Finset.univ.filter fun j ↦ M i j = true).card = α i) ∧
        (∀ j, (Finset.univ.filter fun i ↦ M i j = true).card = β j)} :=
      { default := ⟨Matrix.of fun i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun j ↦ by simp [hβ j]⟩
        uniq := fun ⟨M, _, _⟩ ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i) }
    exact Fintype.card_unique
  · rw [ite_eq_right hβ]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨M, _, hcol⟩ ↦ hβ fun j ↦ ?_⟩
    have hj := hcol j
    simp at hj
    exact hj.symm

end ZeroOneMatrix

/-! ### Symmetric polynomials in $N$ variables and the Jacobi–Trudi theorem -/

section SymmetricPolynomials

/-- The $k$-th elementary symmetric polynomial $e_k(X_0, \dots, X_{N-1})$ over $\mathbb{Z}$. -/
noncomputable def elemSymPoly (N k : ℕ) : MvPolynomial (Fin N) ℤ := MvPolynomial.esymm (Fin N) ℤ k

lemma elemSymPoly_def (N k : ℕ) : elemSymPoly N k = MvPolynomial.esymm (Fin N) ℤ k := rfl

/-- The $k$-th complete homogeneous symmetric polynomial $h_k(X_0, \dots, X_{N-1})$ over
$\mathbb{Z}$. -/
noncomputable def compSymPoly (N k : ℕ) : MvPolynomial (Fin N) ℤ := MvPolynomial.hsymm (Fin N) ℤ k

lemma compSymPoly_def (N k : ℕ) : compSymPoly N k = MvPolynomial.hsymm (Fin N) ℤ k := rfl

@[simp, grind =]
lemma elemSymPoly_zero (N : ℕ) : elemSymPoly N 0 = 1 := MvPolynomial.esymm_zero (Fin N) ℤ

@[simp, grind =]
lemma compSymPoly_zero (N : ℕ) : compSymPoly N 0 = 1 := MvPolynomial.hsymm_zero (Fin N) ℤ

/-- The first elementary symmetric polynomial in $N$ variables is the sum of the variables. -/
theorem elemSymPoly_one (N : ℕ) :
    elemSymPoly N 1 = ∑ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) := by
  classical
  rw [elemSymPoly_def, MvPolynomial.esymm]
  refine Finset.sum_bij
    (fun s hs ↦ (Finset.card_eq_one.mp (Finset.mem_powersetCard_univ.mp hs)).choose)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard_univ.mp hs₁)).choose_spec
      have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard_univ.mp hs₂)).choose_spec
      rw [h1, h2, h])
    (fun j _ ↦ ⟨{j}, Finset.mem_powersetCard_univ.mpr (Finset.card_singleton j), by
      have h := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
      exact Finset.singleton_injective h.symm⟩)
    (fun s hs ↦ by
      have h := (Finset.card_eq_one.mp (Finset.mem_powersetCard_univ.mp hs)).choose_spec
      conv_lhs => rw [h]
      rw [Finset.prod_singleton])

/-- Elementary symmetric polynomials of degree strictly exceeding the number of variables
vanish. -/
lemma elemSymPoly_of_lt {N k : ℕ} (h : N < k) : elemSymPoly N k = 0 := by
  rw [elemSymPoly, MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simpa using h)]; simp

/-- Complete homogeneous symmetric polynomials in $0$ variables vanish in positive degree. -/
lemma compSymPoly_zero_left {k : ℕ} (hk : k ≠ 0) : compSymPoly 0 k = 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k =>
    simp only [compSymPoly, MvPolynomial.hsymm]
    exact Finset.sum_eq_zero fun s _ ↦ Fin.elim0 (Sym.exists_mem s).choose

private lemma elemSymPoly_succ_eq {N k : ℕ} (j : Fin (N + 1)) :
    elemSymPoly (N + 1) (k + 1) =
      MvPolynomial.rename j.succAbove (elemSymPoly N (k + 1)) +
        MvPolynomial.X j * MvPolynomial.rename j.succAbove (elemSymPoly N k) := by
  classical
  simp only [elemSymPoly, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X,
    Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard (k + 1) Finset.univ)
    (fun t : Finset (Fin (N + 1)) ↦ j ∉ t)]
  congr 1
  · symm
    refine Finset.sum_bij (fun s _ ↦ s.map j.succAboveEmb)
      (fun s hs ↦ by
        rw [Finset.mem_powersetCard_univ] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr (by simp [hs]),
          by simp [Fin.succAbove_ne]⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective j.succAboveEmb h)
      (fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_powersetCard_univ] at ht
        refine ⟨t.preimage j.succAbove j.succAbove_right_injective.injOn, ?_, ?_⟩
        · rw [Finset.mem_powersetCard_univ, Finset.card_preimage,
            show {x ∈ t | x ∈ Set.range j.succAbove} = t from Finset.filter_true_of_mem fun x hx ↦
              Fin.exists_succAbove_eq fun hxj ↦ ht.2 (hxj ▸ hx), ht.1]
        · ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (fun hxj : x = j ↦ ht.2 (hxj ▸ hx))
          exact ⟨a, hx, rfl⟩)
      (fun _ _ ↦ by rw [Finset.prod_map]; rfl)
  · symm
    refine Finset.sum_bij (fun s _ ↦ insert j (s.map j.succAboveEmb))
      (fun s hs ↦ by
        rw [Finset.mem_powersetCard_univ] at hs
        rw [Finset.mem_filter, Finset.mem_powersetCard_univ, not_not,
          Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, hs]
        exact ⟨rfl, Finset.mem_insert_self _ _⟩)
      (fun s₁ _ s₂ _ h ↦ by
        have h1 : j ∉ s₁.map j.succAboveEmb := by simp [Fin.succAbove_ne]
        have h2 : j ∉ s₂.map j.succAboveEmb := by simp [Fin.succAbove_ne]
        have he := congrArg (fun u ↦ u.erase j) h
        simp only [Finset.erase_insert h1, Finset.erase_insert h2] at he
        exact Finset.map_injective j.succAboveEmb he)
      (fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_powersetCard_univ, not_not] at ht
        refine ⟨(t.erase j).preimage j.succAbove j.succAbove_right_injective.injOn, ?_, ?_⟩
        · rw [Finset.mem_powersetCard_univ, Finset.card_preimage,
            show {x ∈ t.erase j | x ∈ Set.range j.succAbove} = t.erase j from
              Finset.filter_true_of_mem fun x hx ↦
                Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hx),
            Finset.card_erase_of_mem ht.2, ht.1]; simp
        · ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase,
            Fin.succAboveEmb_apply]
          refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ ht.2) fun ⟨_, ⟨_, ha⟩, h⟩ ↦ h ▸ ha, fun hx ↦ ?_⟩
          by_cases hxj : x = j
          · exact Or.inl hxj
          · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxj; exact Or.inr ⟨a, ⟨hxj, hx⟩, rfl⟩)
      (fun _ _ ↦ by rw [Finset.prod_insert (by simp [Fin.succAbove_ne]), Finset.prod_map]; rfl)

private lemma compSymPoly_succ_eq {N k : ℕ} (j : Fin (N + 1)) :
    compSymPoly (N + 1) (k + 1) =
      MvPolynomial.rename j.succAbove (compSymPoly N (k + 1)) +
        MvPolynomial.X j * compSymPoly (N + 1) k := by
  classical
  simp only [compSymPoly, MvPolynomial.hsymm, map_sum, ← Multiset.prod_hom',
    MvPolynomial.rename_X, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Sym (Fin (N + 1)) (k + 1) ↦ j ∉ s)]
  congr 1
  · symm
    refine Finset.sum_bij (fun s _ ↦ s.map j.succAbove)
      (fun _ _ ↦ by simp [Fin.succAbove_ne])
      (fun _ _ _ _ h ↦ Sym.ext <| Multiset.map_injective j.succAbove_right_injective <| by
        simpa [Sym.map] using congrArg Sym.toMultiset h)
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hne : ∀ x ∈ (s : Multiset (Fin (N + 1))), x ≠ j :=
          fun x hx hxj ↦ hs (Sym.mem_coe.mp (hxj ▸ hx))
        let m : Multiset (Fin N) := (s : Multiset (Fin (N + 1))).pmap
          (fun x (hx : x ≠ j) ↦ (Fin.exists_succAbove_eq hx).choose) hne
        refine ⟨⟨m, by rw [Multiset.card_pmap]; exact s.prop⟩, Finset.mem_univ _, Sym.ext ?_⟩
        change Multiset.map j.succAbove m = (s : Multiset (Fin (N + 1)))
        have hf : (fun x (hx : x ≠ j) ↦ j.succAbove (Fin.exists_succAbove_eq hx).choose) =
            fun x _ ↦ x := funext fun x ↦ funext fun hx ↦ (Fin.exists_succAbove_eq hx).choose_spec
        rw [Multiset.map_pmap, hf, Multiset.pmap_eq_map, Multiset.map_id'])
      (fun s _ ↦ by
        change ((s : Multiset (Fin N)).map (MvPolynomial.X ∘ j.succAbove)).prod =
          (((s : Multiset (Fin N)).map j.succAbove).map MvPolynomial.X).prod
        rw [Multiset.map_map])
  · symm
    refine Finset.sum_bij (fun s _ ↦ Sym.cons j s) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Sym.cons_inj_right j _ _).mp h)
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
        obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem hs; exact ⟨t, Finset.mem_univ _, rfl⟩)
      (fun s _ ↦ by
        change MvPolynomial.X j * ((s : Multiset (Fin (N + 1))).map MvPolynomial.X).prod =
          (((Sym.cons j s : Sym (Fin (N + 1)) (k + 1)) : Multiset (Fin (N + 1))).map
            MvPolynomial.X).prod
        rw [Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons])

private lemma sum_alternating_rename_elemSymPoly_mul_compSymPoly {N : ℕ}
    (ih : ∀ k, ∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin N) ℤ) ^ i * elemSymPoly N i * compSymPoly N (k - i) =
      if k = 0 then 1 else 0)
    (j : Fin (N + 1)) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
      (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
        MvPolynomial.rename j.succAbove (elemSymPoly N i) * compSymPoly (N + 1) (m - i) =
      MvPolynomial.X j ^ m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hsplit : ∀ i ∈ Finset.range (m + 2),
        (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
          MvPolynomial.rename j.succAbove (elemSymPoly N i) * compSymPoly (N + 1) (m + 1 - i) =
        (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
          MvPolynomial.rename j.succAbove (elemSymPoly N i) *
          MvPolynomial.rename j.succAbove (compSymPoly N (m + 1 - i)) +
        if i ≤ m then
          MvPolynomial.X j * ((-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
            MvPolynomial.rename j.succAbove (elemSymPoly N i) * compSymPoly (N + 1) (m - i))
        else 0 := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      by_cases him : i ≤ m
      · simp only [him, ↓reduceIte, show m + 1 - i = (m - i) + 1 by omega, compSymPoly_succ_eq j]
        ring
      · have hi_eq : i = m + 1 := by omega
        subst hi_eq; simp [him]
    have hzero : ∑ i ∈ Finset.range (m + 2),
        (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
          MvPolynomial.rename j.succAbove (elemSymPoly N i) *
          MvPolynomial.rename j.succAbove (compSymPoly N (m + 1 - i)) = 0 := by
      simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero, Nat.succ_ne_zero,
        ite_false] using congrArg (MvPolynomial.rename j.succAbove) (ih (m + 1))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hzero, zero_add,
      Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
    rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      ← Finset.mul_sum, ihm, pow_succ']

/-- Generating-function identity relating elementary and complete homogeneous symmetric
polynomials: $\sum_{i=0}^{k} (-1)^i e_i(X) h_{k-i}(X) = \delta_{k, 0}$. -/
theorem sum_alternating_elemSymPoly_mul_compSymPoly (N k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin N) ℤ) ^ i * elemSymPoly N i * compSymPoly N (k - i) =
      if k = 0 then 1 else 0 := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.sub_zero, compSymPoly_zero_left (Nat.succ_ne_zero k)]; simp
      · rw [elemSymPoly_of_lt (Nat.pos_of_ne_zero hi0)]; simp
  | succ N ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, elemSymPoly_zero, Nat.sub_zero]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (i + 1) * elemSymPoly (N + 1) (i + 1) *
            compSymPoly (N + 1) (k + 1 - (i + 1)) =
          (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (i + 1) *
            MvPolynomial.rename (0 : Fin (N + 1)).succAbove (elemSymPoly N (i + 1)) *
            compSymPoly (N + 1) (k - i) -
          MvPolynomial.X 0 * ((-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
            MvPolynomial.rename (0 : Fin (N + 1)).succAbove (elemSymPoly N i) *
            compSymPoly (N + 1) (k - i)) := fun i _ ↦ by
        rw [Nat.add_sub_add_right, elemSymPoly_succ_eq (0 : Fin (N + 1)), pow_succ']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 := sum_alternating_rename_elemSymPoly_mul_compSymPoly ih (0 : Fin (N + 1)) (k + 1)
      have h2 := sum_alternating_rename_elemSymPoly_mul_compSymPoly ih (0 : Fin (N + 1)) k
      rw [Finset.sum_range_succ'] at h1
      simp only [pow_zero, one_mul, elemSymPoly_zero, map_one, Nat.sub_zero,
        Nat.add_sub_add_right] at h1
      rw [h2, ← pow_succ', ← h1]; ring

/-- The alternating polynomial $a_{d + \delta}(X_0, \dots, X_{N-1}) =
\det(X_j^{d_i + N - 1 - i})_{0 \le i, j < N}$. -/
noncomputable def altPoly (N : ℕ) (d : YoungDiagram) : MvPolynomial (Fin N) ℤ :=
  Matrix.det (Matrix.of fun i j : Fin N ↦ (MvPolynomial.X j) ^ (d.rowLen i + N - 1 - i))

lemma altPoly_def (N : ℕ) (d : YoungDiagram) : altPoly N d =
    Matrix.det (Matrix.of fun i j : Fin N ↦ (MvPolynomial.X j) ^ (d.rowLen i + N - 1 - i)) := rfl

/-- The Vandermonde determinant $\Delta_N(X) = \det(X_j^{N - 1 - i})_{0 \le i, j < N}$. -/
noncomputable def vandermondePoly (N : ℕ) : MvPolynomial (Fin N) ℤ := altPoly N ⊥

lemma vandermondePoly_def (N : ℕ) : vandermondePoly N = altPoly N ⊥ := rfl

private def jtEntry {R : Type*} [CommRing R] (f : ℕ → R) (d : YoungDiagram) (i j : ℕ) : R :=
  let idx : ℤ := (d.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)
  if 0 ≤ idx then f idx.toNat else 0

private lemma colLen_bot (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 := by
  rw [YoungDiagram.colLen_eq_card]; simp [YoungDiagram.col]

private lemma rowLen_bot (r : ℕ) : (⊥ : YoungDiagram).rowLen r = 0 := by
  rw [YoungDiagram.rowLen_eq_card]; simp [YoungDiagram.row]

/-- The Jacobi–Trudi determinant $\det(f(d_i - i + j))_{0 \le i, j < \ell(d)}$ associated to a
sequence $f : \mathbb{N} \to R$ and a Young diagram $d$, with the convention $f(k) = 0$ for
$k < 0$. -/
def jacobiTrudi {R : Type*} [CommRing R] (f : ℕ → R) (d : YoungDiagram) : R :=
  Matrix.det (Matrix.of fun i j : Fin (d.colLen 0) ↦
    let idx : ℤ := (d.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)
    if 0 ≤ idx then f idx.toNat else 0)

lemma jacobiTrudi_def {R : Type*} [CommRing R] (f : ℕ → R) (d : YoungDiagram) : jacobiTrudi f d =
    Matrix.det (Matrix.of fun i j : Fin (d.colLen 0) ↦
      let idx : ℤ := (d.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)
      if 0 ≤ idx then f idx.toNat else 0) := rfl

@[simp, grind =]
lemma jacobiTrudi_bot {R : Type*} [CommRing R] (f : ℕ → R) : jacobiTrudi f ⊥ = 1 := by
  rw [jacobiTrudi]
  refine (Matrix.det_reindex_self (finCongr (colLen_bot 0)) _).symm.trans (by simp)

/-- Ring-homomorphism functoriality of `jacobiTrudi`: for any ring homomorphism
$\varphi : R \to S$ and sequence $f : \mathbb{N} \to R$, $\varphi(\mathrm{jacobiTrudi}\;f\;d) =
\mathrm{jacobiTrudi}\;(\varphi \circ f)\;d$. -/
theorem map_jacobiTrudi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : ℕ → R) (d : YoungDiagram) :
    φ (jacobiTrudi f d) = jacobiTrudi (φ ∘ f) d := by
  rw [jacobiTrudi_def, jacobiTrudi_def, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Padding invariance of the Jacobi–Trudi determinant: whenever $f(0) = 1$ and $N \ge \ell(d)$,
enlarging the matrix to size $N \times N$ does not change its determinant. -/
theorem jacobiTrudi_eq_det_of_le {R : Type*} [CommRing R] {f : ℕ → R} (hf0 : f 0 = 1)
    {d : YoungDiagram} {N : ℕ} (hN : d.colLen 0 ≤ N) :
    jacobiTrudi f d =
      Matrix.det (Matrix.of fun i j : Fin N ↦
        let idx : ℤ := (d.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)
        if 0 ≤ idx then f idx.toNat else 0) := by
  set p := d.colLen 0
  set m := N - p
  let e : Fin p ⊕ Fin m ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
  let M : Matrix (Fin N) (Fin N) R := Matrix.of fun i j : Fin N ↦ jtEntry f d i j
  change Matrix.det (Matrix.of fun i j : Fin p ↦ jtEntry f d i j) = M.det
  rw [← Matrix.det_reindex_self e.symm M]
  let A : Matrix (Fin p) (Fin p) R := Matrix.of fun i j ↦ jtEntry f d i j
  let B : Matrix (Fin p) (Fin m) R := Matrix.of fun i j ↦ jtEntry f d i (p + j)
  let D : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ jtEntry f d (p + i) (p + j)
  have hrow_ge : ∀ i : ℕ, p ≤ i → d.rowLen i = 0 := fun i hi ↦ by
    by_contra hne
    have := d.mem_iff_lt_colLen.mp (d.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega
  have hblocks : Matrix.reindex e.symm e.symm M = Matrix.fromBlocks A B 0 D :=
    Matrix.ext fun x y ↦ by
      rcases x with i | i <;> rcases y with j | j
      · simp [e, M, A, Matrix.reindex_apply]
      · simp [e, M, B, Matrix.reindex_apply]
      · simp only [e, M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, jtEntry,
          hrow_ge (p + i) (Nat.le_add_right p i), Nat.cast_zero, zero_sub]
        rw [ite_eq_right (by omega)]
      · simp [e, M, D, Matrix.reindex_apply]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁]
  have hD_tri : D.BlockTriangular id := fun i j hij ↦ by
    have : j.val < i.val := hij
    simp only [D, Matrix.of_apply, jtEntry, hrow_ge (p + i) (Nat.le_add_right p i),
      Nat.cast_zero, zero_sub]
    rw [ite_eq_right (by omega)]
  have hD_det : D.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hD_tri]
    exact Finset.prod_eq_one fun i _ ↦ by
      simp [D, jtEntry, hrow_ge (p + i) (Nat.le_add_right p i), hf0]
  rw [hD_det, mul_one]

/-- Single-row evaluation: if $f(0) = 1$ and $d$ has at most one row
($d.\mathrm{colLen}\;0 \le 1$), then $\mathrm{jacobiTrudi}\;f\;d = f(d.\mathrm{rowLen}\;0)$. -/
theorem jacobiTrudi_of_colLen_le_one {R : Type*} [CommRing R] {f : ℕ → R} (hf0 : f 0 = 1)
    {d : YoungDiagram} (hd : d.colLen 0 ≤ 1) :
    jacobiTrudi f d = f (d.rowLen 0) := by
  rw [jacobiTrudi_eq_det_of_le hf0 hd, Matrix.det_fin_one]
  simp

/-- The Cauchy–Vandermonde Jacobi–Trudi theorem: for any Young diagram $d$ with at most $N$ rows,
$J_d(h(X))\, \Delta_N(X) = a_{d + \delta}(X)$. -/
theorem jacobiTrudi_mul_vandermondePoly {N : ℕ} {d : YoungDiagram} (hN : d.colLen 0 ≤ N) :
    jacobiTrudi (compSymPoly N) d * vandermondePoly N = altPoly N d := by
  cases N with
  | zero =>
    have hd : d = ⊥ := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      intro hmem
      have := d.mem_iff_lt_colLen.mp (d.up_left_mem le_rfl (Nat.zero_le j) hmem); omega
    subst hd; simp [vandermondePoly, altPoly]
  | succ N =>
    let H (μ : YoungDiagram) :
        Matrix (Fin (N + 1)) (Fin (N + 1)) (MvPolynomial (Fin (N + 1)) ℤ) :=
      Matrix.of fun i k ↦ jtEntry (compSymPoly (N + 1)) μ i k
    let E : Matrix (Fin (N + 1)) (Fin (N + 1)) (MvPolynomial (Fin (N + 1)) ℤ) :=
      Matrix.of fun k j ↦ (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (N - k.val) *
        MvPolynomial.rename j.succAbove (elemSymPoly N (N - k.val))
    have hmul : ∀ μ : YoungDiagram, H μ * E = Matrix.of fun i j : Fin (N + 1) ↦
        (MvPolynomial.X j) ^ (μ.rowLen i + (N + 1) - 1 - i) := fun μ ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.mul_apply, H, E, Matrix.of_apply]
      set m : ℕ := μ.rowLen i + N - i.val
      rw [show μ.rowLen i + (N + 1) - 1 - i.val = m by omega]
      have hrev :
          ∑ k : Fin (N + 1), jtEntry (compSymPoly (N + 1)) μ i k *
            ((-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (N - k.val) *
              MvPolynomial.rename j.succAbove (elemSymPoly N (N - k.val))) =
          ∑ r ∈ Finset.range (N + 1), (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ r *
            MvPolynomial.rename j.succAbove (elemSymPoly N r) *
            (if r ≤ m then compSymPoly (N + 1) (m - r) else 0) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ jtEntry (compSymPoly (N + 1)) μ i k *
          ((-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (N - k) *
            MvPolynomial.rename j.succAbove (elemSymPoly N (N - k))))]
        refine Finset.sum_nbij' (fun k ↦ N - k) (fun r ↦ N - r)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
          (fun k hk ↦ by have := Finset.mem_range.mp hk; omega)
          (fun r hr ↦ by have := Finset.mem_range.mp hr; omega) fun k hk ↦ by
            have := Finset.mem_range.mp hk; simp only [jtEntry]
            have hcond : (0 : ℤ) ≤ (μ.rowLen i : ℤ) - (i.val : ℤ) + (k : ℤ) ↔ N - k ≤ m := by omega
            by_cases hle : N - k ≤ m
            · rw [ite_eq_left (hcond.mpr hle), ite_eq_left hle,
                show ((μ.rowLen i : ℤ) - (i.val : ℤ) + (k : ℤ)).toNat = m - (N - k) by omega]; ring
            · rw [ite_eq_right (mt hcond.mp hle), ite_eq_right hle]; ring
      rw [hrev]
      have htrunc :
          ∑ r ∈ Finset.range (N + 1), (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ r *
            MvPolynomial.rename j.succAbove (elemSymPoly N r) *
            (if r ≤ m then compSymPoly (N + 1) (m - r) else 0) =
          ∑ r ∈ Finset.range (m + 1), (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ r *
            MvPolynomial.rename j.succAbove (elemSymPoly N r) * compSymPoly (N + 1) (m - r) := by
        by_cases hmN : m ≤ N
        · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmN))]
          · exact Finset.sum_congr rfl fun r hr ↦ by
              rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
          · exact fun r _ hr ↦ by
              rw [Finset.mem_range] at hr; rw [ite_eq_right (by omega), mul_zero]
        · rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ m + 1))]
          · exact Finset.sum_congr rfl fun r hr ↦ by
              rw [ite_eq_left (by have := Finset.mem_range.mp hr; omega)]
          · exact fun r _ hr ↦ by
              rw [Finset.mem_range] at hr
              rw [elemSymPoly_of_lt (by omega), map_zero, mul_zero, zero_mul]
      rw [htrunc]
      exact sum_alternating_rename_elemSymPoly_mul_compSymPoly
        (sum_alternating_elemSymPoly_mul_compSymPoly N) j m
    have hE_det : E.det = vandermondePoly (N + 1) := by
      have hbot := congrArg Matrix.det (hmul ⊥)
      have hHbot : (H ⊥).det = 1 := by
        have heq := jacobiTrudi_eq_det_of_le (d := ⊥) (N := N + 1) (compSymPoly_zero (N + 1))
          (by simp [colLen_bot])
        rw [jacobiTrudi_bot] at heq; exact heq.symm
      rw [Matrix.det_mul, hHbot, one_mul] at hbot; exact hbot
    rw [jacobiTrudi_eq_det_of_le (compSymPoly_zero (N + 1)) hN, ← hE_det, ← Matrix.det_mul]
    exact congrArg Matrix.det (hmul d)

end SymmetricPolynomials

/-! ### Jacobi–Trudi duality and Hall inner product orthonormality -/

section DualityOrthonormality

private lemma neg_one_pow_sub_add {R : Type*} [CommRing R] {a b c : ℕ} (h : b ≤ a + c) :
    (-1 : R) ^ (a + c - b) = (-1 : R) ^ a * (-1 : R) ^ b * (-1 : R) ^ c := by
  have h1 : (-1 : R) ^ ((a + c - b) + 2 * b) = (-1 : R) ^ (a + c - b) := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← h1, show (a + c - b) + 2 * b = a + b + c by omega, pow_add, pow_add]

private lemma sum_colLen_eq_card (d : YoungDiagram) :
    ∑ k : Fin (d.rowLen 0), d.colLen k.val = d.card := by
  have h := d.transpose.sum_rowLens_eq_card
  rw [YoungDiagram.card_transpose, YoungDiagram.rowLens, YoungDiagram.colLen_transpose] at h
  rw [← h, Fin.sum_univ_eq_sum_range (fun k ↦ d.colLen k),
    List.map_congr_left (g := d.colLen) fun k _ ↦ d.rowLen_transpose k,
    Finset.sum_eq_multiset_sum, Finset.range_val]
  change (Multiset.map d.colLen (Multiset.range (d.rowLen 0))).sum = _
  rw [Multiset.range, Multiset.map_coe, Multiset.sum_coe]

private lemma rowLen_add_ne_colLen (d : YoungDiagram) {r k : ℕ} :
    (d.rowLen r : ℤ) - k ≠ (r : ℤ) + 1 - d.colLen k := fun heq ↦ by
  by_cases hmem : (r, k) ∈ d
  · have := d.mem_iff_lt_rowLen.mp hmem; have := d.mem_iff_lt_colLen.mp hmem; omega
  · have := Nat.le_of_not_lt (mt d.mem_iff_lt_rowLen.mpr hmem)
    have := Nat.le_of_not_lt (mt d.mem_iff_lt_colLen.mpr hmem); omega

private lemma rowLen_sub_gt_iff_mem (d : YoungDiagram) {r k : ℕ} :
    (r : ℤ) + 1 - d.colLen k < (d.rowLen r : ℤ) - k ↔ (r, k) ∈ d :=
  ⟨fun h ↦ by
    by_contra hmem
    have := Nat.le_of_not_lt (mt d.mem_iff_lt_rowLen.mpr hmem)
    have := Nat.le_of_not_lt (mt d.mem_iff_lt_colLen.mpr hmem); omega,
   fun hmem ↦ by
    have := d.mem_iff_lt_rowLen.mp hmem; have := d.mem_iff_lt_colLen.mp hmem; omega⟩

private noncomputable def boundaryEquiv (d : YoungDiagram) :
    Fin (d.colLen 0) ⊕ Fin (d.rowLen 0) ≃ Fin (d.colLen 0 + d.rowLen 0) :=
  let p := d.colLen 0; let q := d.rowLen 0
  let f : Fin p ⊕ Fin q → Fin (p + q) := fun x ↦ match x with
    | Sum.inl i => ⟨d.rowLen (p - 1 - i.val) + i.val, by
        have := d.rowLen_anti 0 (p - 1 - i.val) (Nat.zero_le _); omega⟩
    | Sum.inr k => ⟨p + k.val - d.colLen k.val, by
        have := d.colLen_anti 0 k.val (Nat.zero_le _); omega⟩
  have hf_inj : Function.Injective f := by
    rintro (i₁ | k₁) (i₂ | k₂) h <;> simp only [f, Fin.mk.injEq] at h
    · congr 1; apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := d.rowLen_anti (p - 1 - i₂.val) (p - 1 - i₁.val) (by omega); omega
      · have := d.rowLen_anti (p - 1 - i₁.val) (p - 1 - i₂.val) (by omega); omega
    · have := d.colLen_anti 0 k₂.val (Nat.zero_le _)
      exact absurd (by omega) (rowLen_add_ne_colLen d (r := p - 1 - i₁.val) (k := k₂.val))
    · have := d.colLen_anti 0 k₁.val (Nat.zero_le _)
      exact absurd (by omega) (rowLen_add_ne_colLen d (r := p - 1 - i₂.val) (k := k₁.val))
    · congr 1; apply Fin.ext; by_contra hne
      have := d.colLen_anti 0 k₁.val (Nat.zero_le _); have := d.colLen_anti 0 k₂.val (Nat.zero_le _)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := d.colLen_anti k₁.val k₂.val hlt.le; omega
      · have := d.colLen_anti k₂.val k₁.val hlt.le; omega
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)

private lemma boundaryEquiv_inl (d : YoungDiagram) (i : Fin (d.colLen 0)) :
    (boundaryEquiv d (Sum.inl i)).val = d.rowLen (d.colLen 0 - 1 - i.val) + i.val := rfl

private lemma boundaryEquiv_inr (d : YoungDiagram) (k : Fin (d.rowLen 0)) :
    (boundaryEquiv d (Sum.inr k)).val = d.colLen 0 + k.val - d.colLen k.val := rfl

private lemma sign_boundaryPerm (d : YoungDiagram) :
    (Equiv.Perm.sign (finSumFinEquiv.symm.trans (boundaryEquiv d) :
      Equiv.Perm (Fin (d.colLen 0 + d.rowLen 0))) : ℤ) = (-1 : ℤ) ^ d.card := by
  set p := d.colLen 0; set q := d.rowLen 0
  let σ : Equiv.Perm (Fin (p + q)) := finSumFinEquiv.symm.trans (boundaryEquiv d)
  have hσL : ∀ i : Fin p, (σ (finSumFinEquiv (Sum.inl i))).val = d.rowLen (p - 1 - i.val) + i.val :=
    fun i ↦ by simpa [σ] using boundaryEquiv_inl d i
  have hσR : ∀ k : Fin q, (σ (finSumFinEquiv (Sum.inr k))).val = p + k.val - d.colLen k.val :=
    fun k ↦ by simpa [σ] using boundaryEquiv_inr d k
  have hsign : (σ.sign : ℤ) =
      ∏ u : Fin (p + q), ∏ v ∈ Finset.Ioi u, (if σ u < σ v then (1 : ℤ) else -1) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Units.coe_prod]
    exact Finset.prod_congr rfl fun u _ ↦ by
      rw [Units.coe_prod]; exact Finset.prod_congr rfl fun v _ ↦ by split_ifs <;> rfl
  rw [hsign, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  have hright_one :
      ∏ k₁ : Fin q, ∏ v ∈ Finset.Ioi (finSumFinEquiv (Sum.inr k₁)),
        (if σ (finSumFinEquiv (Sum.inr k₁)) < σ v then (1 : ℤ) else -1) = 1 :=
    Finset.prod_eq_one fun k₁ _ ↦ Finset.prod_eq_one fun v hv ↦ by
      have hv_lt : p + k₁.val < v.val := by simpa using Fin.lt_def.mp (Finset.mem_Ioi.mp hv)
      let k₂ : Fin q := ⟨v.val - p, by omega⟩
      have hv_eq : v = finSumFinEquiv (Sum.inr k₂) := Fin.ext (by simp [k₂]; omega)
      rw [hv_eq]; refine ite_eq_left ?_; rw [Fin.lt_def, hσR, hσR]
      have hc1 := d.colLen_anti 0 k₁.val (Nat.zero_le _)
      have hc2 := d.colLen_anti k₁.val k₂.val (by simp only [k₂]; omega)
      simp only [k₂] at hc2 ⊢; omega
  rw [hright_one, mul_one]
  have hsplit :
      (∏ i : Fin p, ∏ v ∈ Finset.Ioi (finSumFinEquiv (Sum.inl i)),
        (if σ (finSumFinEquiv (Sum.inl i)) < σ v then (1 : ℤ) else -1)) =
      ∏ i : Fin p, ∏ k : Fin q, (if (p - 1 - i.val, k.val) ∈ d then (-1 : ℤ) else 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ioi (finSumFinEquiv (Sum.inl i)))
      (fun v : Fin (p + q) ↦ v.val < p)]
    have hleft_one :
        ∏ v ∈ (Finset.Ioi (finSumFinEquiv (Sum.inl i))).filter (fun v ↦ v.val < p),
          (if σ (finSumFinEquiv (Sum.inl i)) < σ v then (1 : ℤ) else -1) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        rw [Finset.mem_filter, Finset.mem_Ioi] at hv
        let i₂ : Fin p := ⟨v.val, hv.2⟩
        have hv_eq : v = finSumFinEquiv (Sum.inl i₂) := Fin.ext (by simp [i₂])
        rw [hv_eq]; refine ite_eq_left ?_; rw [Fin.lt_def, hσL, hσL]
        have hlt : i.val < i₂.val := by simpa [i₂] using Fin.lt_def.mp hv.1
        have hr := d.rowLen_anti (p - 1 - i₂.val) (p - 1 - i.val) (by omega); omega
    rw [hleft_one, one_mul]; symm
    refine Finset.prod_bij (fun k _ ↦ finSumFinEquiv (Sum.inr k))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (by rw [Fin.lt_def]; simp; omega),
        by simp⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h))
      (fun v hv ↦ by
        rw [Finset.mem_filter, Finset.mem_Ioi, not_lt] at hv
        exact ⟨⟨v.val - p, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
      (fun k _ ↦ by
        have hc := d.colLen_anti 0 k.val (Nat.zero_le _)
        have hiff : ¬ σ (finSumFinEquiv (Sum.inl i)) < σ (finSumFinEquiv (Sum.inr k)) ↔
            (p - 1 - i.val, k.val) ∈ d := by
          rw [Fin.lt_def, hσL, hσR, not_lt, ← rowLen_sub_gt_iff_mem]
          have hne := rowLen_add_ne_colLen d (r := p - 1 - i.val) (k := k.val); omega
        by_cases hmem : (p - 1 - i.val, k.val) ∈ d
        · rw [ite_eq_left hmem, ite_eq_right (hiff.mpr hmem)]
        · rw [ite_eq_right hmem, ite_eq_left (not_not.mp (mt hiff.mp hmem))])
  rw [hsplit, ← Fintype.prod_prod_type', Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  congr 1; symm
  refine Finset.card_bij (fun c hc ↦
    (⟨p - 1 - c.1, by
      have := d.mem_iff_lt_colLen.mp (d.up_left_mem le_rfl (Nat.zero_le _) hc); omega⟩,
     ⟨c.2, d.mem_iff_lt_rowLen.mp (d.up_left_mem (Nat.zero_le _) le_rfl hc)⟩))
    (fun c hc ↦ by
      have := d.mem_iff_lt_colLen.mp (d.up_left_mem le_rfl (Nat.zero_le _) hc)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [show p - 1 - (p - 1 - c.1) = c.1 by omega])
    (fun c₁ hc₁ c₂ hc₂ h ↦ by
      have := d.mem_iff_lt_colLen.mp (d.up_left_mem le_rfl (Nat.zero_le _) hc₁)
      have := d.mem_iff_lt_colLen.mp (d.up_left_mem le_rfl (Nat.zero_le _) hc₂)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact Prod.ext (by omega) h.2)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨(p - 1 -
        x.1.val, x.2.val), hx, Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)⟩)

private lemma lowerTri_mul_alt_eq_one {R : Type*} [CommRing R] {x y : ℕ → R}
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hxy : ∀ k ≥ 1, ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ i * x i * y (k - i) = 0) (M : ℕ) :
    (Matrix.of fun a b : Fin M ↦ if b.val ≤ a.val then y (a.val - b.val) else 0) *
      (Matrix.of fun a b : Fin M ↦
        if b.val ≤ a.val then (-1 : R) ^ (a.val - b.val) * x (a.val - b.val) else 0) = 1 := by
  refine Matrix.ext fun a c ↦ ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hca : c.val ≤ a.val
  · have hsum :
        ∑ b : Fin M, (if b.val ≤ a.val then y (a.val - b.val) else 0) *
          (if c.val ≤ b.val then (-1 : R) ^ (b.val - c.val) * x (b.val - c.val) else 0) =
        ∑ i ∈ Finset.range (a.val - c.val + 1), (-1 : R) ^ i * x i * y (a.val - c.val - i) := by
      rw [Fin.sum_univ_eq_sum_range (fun b ↦ (if b ≤ a.val then y (a.val - b) else 0) *
        (if c.val ≤ b then (-1 : R) ^ (b - c.val) * x (b - c.val) else 0)),
        ← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun b ↦ c.val ≤ b ∧ b ≤ a.val)]
      have hzero : ∑ b ∈ (Finset.range M).filter (fun b ↦ ¬ (c.val ≤ b ∧ b ≤ a.val)),
          (if b ≤ a.val then y (a.val - b) else 0) *
            (if c.val ≤ b then (-1 : R) ^ (b - c.val) * x (b - c.val) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          rw [Finset.mem_filter] at hb
          by_cases hba : b ≤ a.val
          · rw [ite_eq_right (fun hcb ↦ hb.2 ⟨hcb, hba⟩), mul_zero]
          · rw [ite_eq_right hba, zero_mul]
      rw [hzero, add_zero]; symm
      refine Finset.sum_bij (fun i _ ↦ c.val + i)
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
            by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hb
          exact ⟨b - c.val, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [ite_eq_left (by omega : c.val + i ≤ a.val), ite_eq_left (by omega : c.val ≤
            c.val + i),
            show a.val - (c.val + i) = a.val - c.val - i by omega, show c.val + i - c.val =
              i by omega]; ring)
    rw [hsum]
    by_cases hac : a = c
    · subst hac; simp [hx0, hy0]
    · rw [ite_eq_right hac, hxy _ (by have : a.val ≠ c.val := fun h ↦ hac (Fin.ext h); omega)]
  · rw [ite_eq_right (fun h ↦ hca (le_of_eq (congrArg Fin.val h).symm))]
    exact Finset.sum_eq_zero fun b _ ↦ by
      by_cases hba : b.val ≤ a.val
      · rw [ite_eq_right (by omega : ¬ c.val ≤ b.val), mul_zero]
      · rw [ite_eq_right hba, zero_mul]

/-- Transpose duality of Jacobi–Trudi determinants: whenever $x, y : \mathbb{N} \to R$ satisfy
$x(0) = y(0) = 1$ and $\sum_{i=0}^{k} (-1)^i x(i) y(k - i) = 0$ for all $k \ge 1$,
$\mathrm{jacobiTrudi}\; x\; d^{\mathsf{T}} = \mathrm{jacobiTrudi}\; y\; d$ for every Young
diagram $d$. -/
theorem jacobiTrudi_dual {R : Type*} [CommRing R] {x y : ℕ → R}
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hxy : ∀ k ≥ 1, ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ i * x i * y (k - i) = 0)
    (d : YoungDiagram) :
    jacobiTrudi x d.transpose = jacobiTrudi y d := by
  set p := d.colLen 0; set q := d.rowLen 0; set M := p + q
  let H : Matrix (Fin M) (Fin M) R :=
    Matrix.of fun a b ↦ if b.val ≤ a.val then y (a.val - b.val) else 0
  let E : Matrix (Fin M) (Fin M) R :=
    Matrix.of fun a b ↦ if b.val ≤ a.val then (-1 : R) ^ (a.val - b.val) * x (a.val - b.val) else 0
  have hHE : H * E = 1 := lowerTri_mul_alt_eq_one hx0 hy0 hxy M
  have hH_det : H.det = 1 := by
    have htri : H.BlockTriangular OrderDual.toDual := fun a b hab ↦ by
      have : a.val < b.val := hab; simp only [H, Matrix.of_apply]; rw [ite_eq_right (by omega)]
    rw [Matrix.det_of_isLowerTriangular H htri]
    exact Finset.prod_eq_one fun a _ ↦ by simp [H, hy0]
  let P : Fin p ⊕ Fin q ≃ Fin M := boundaryEquiv d
  let Q : Fin p ⊕ Fin q ≃ Fin M := finSumFinEquiv
  let H' : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R := H.submatrix P Q
  let E' : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R := E.submatrix Q P
  have hH'E' : H' * E' = 1 := Matrix.ext fun u v ↦ by
    simp only [Matrix.mul_apply, H', E', Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp Q (fun w ↦ H (P u) w * E w (P v))]
    have hmul := congrFun (congrFun hHE (P u)) (P v)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul; simp [hmul, P.injective.eq_iff]
  have hblock_mul :
      H' * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) E'.toBlocks₁₂ 0 E'.toBlocks₂₂ =
        Matrix.fromBlocks H'.toBlocks₁₁ 0 H'.toBlocks₂₁ 1 := by
    rw [← Matrix.fromBlocks_toBlocks H', Matrix.fromBlocks_multiply]
    have h12 : H'.toBlocks₁₁ * E'.toBlocks₁₂ + H'.toBlocks₁₂ * E'.toBlocks₂₂ = 0 :=
      Matrix.ext fun i k ↦ by
        have h := congrFun (congrFun hH'E' (Sum.inl i)) (Sum.inr k)
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, reduceCtorEq,
          ite_false] at h
        simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.toBlocks₁₁,
          Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply] using h
    have h22 : H'.toBlocks₂₁ * E'.toBlocks₁₂ + H'.toBlocks₂₂ * E'.toBlocks₂₂ = 1 :=
      Matrix.ext fun j k ↦ by
        have h := congrFun (congrFun hH'E' (Sum.inr j)) (Sum.inr k)
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Sum.inr.injEq] at h
        simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.toBlocks₂₁,
          Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply] using h
    simp [h12, h22]
  have hdet_eq := congrArg Matrix.det hblock_mul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hdet_eq
  have hH'_det : H'.det = (-1 : R) ^ d.card := by
    let σ : Equiv.Perm (Fin M) := Q.symm.trans P
    have hsub : H' = (H.submatrix σ id).submatrix Q Q := Matrix.ext fun u v ↦ by simp [H', σ]
    rw [hsub, Matrix.det_submatrix_equiv_self Q, Matrix.det_permute, hH_det, mul_one]
    change ((σ.sign : ℤ) : R) = (-1 : R) ^ d.card; rw [sign_boundaryPerm d]; push_cast; rfl
  have hH11_det : H'.toBlocks₁₁.det = jacobiTrudi y d := by
    have hrev : H'.toBlocks₁₁ =
        (Matrix.of fun i j : Fin p ↦ jtEntry y d i j).submatrix Fin.revPerm Fin.revPerm := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.toBlocks₁₁, H', H, P, Q, Matrix.submatrix_apply, Matrix.of_apply,
        Fin.revPerm_apply, Fin.val_rev, jtEntry]
      change (if (finSumFinEquiv (Sum.inl j)).val ≤ (boundaryEquiv d (Sum.inl i)).val then
          y ((boundaryEquiv d (Sum.inl i)).val - (finSumFinEquiv (Sum.inl j)).val) else 0) = _
      rw [finSumFinEquiv_apply_left, Fin.val_castAdd, boundaryEquiv_inl,
        show p - (i.val + 1) = p - 1 - i.val by omega, show p - (j.val + 1) =
          p - 1 - j.val by omega]
      have hcond : j.val ≤ d.rowLen (p - 1 - i.val) + i.val ↔
          (0 : ℤ) ≤ (d.rowLen (p - 1 - i.val) : ℤ) - ((p - 1 - i.val : ℕ) : ℤ) +
            ((p - 1 - j.val : ℕ) : ℤ) := by omega
      by_cases hle : j.val ≤ d.rowLen (p - 1 - i.val) + i.val
      · rw [ite_eq_left hle, ite_eq_left (hcond.mp hle)]
        change y (d.rowLen (p - 1 - i.val) + i.val - j.val) = _; congr 1; omega
      · rw [ite_eq_right hle, ite_eq_right (mt hcond.mpr hle)]
    rw [hrev, Matrix.det_submatrix_equiv_self]; rfl
  have hE22_det : E'.toBlocks₂₂.det = (-1 : R) ^ d.card * jacobiTrudi x d.transpose := by
    let Jt : Matrix (Fin q) (Fin q) R := Matrix.of fun k j ↦ jtEntry x d.transpose k j
    have hE22_eq : E'.toBlocks₂₂ =
        Matrix.diagonal (fun j : Fin q ↦ (-1 : R) ^ j.val) * Jt.transpose *
          Matrix.diagonal (fun k : Fin q ↦ (-1 : R) ^ (d.colLen k.val + k.val)) := by
      refine Matrix.ext fun j k ↦ ?_
      simp only [Matrix.toBlocks₂₂, E', E, P, Q, Matrix.submatrix_apply, Matrix.of_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Jt, jtEntry,
        YoungDiagram.rowLen_transpose]
      change (if (boundaryEquiv d (Sum.inr k)).val ≤ (finSumFinEquiv (Sum.inr j)).val then
          (-1 : R) ^ ((finSumFinEquiv (Sum.inr j)).val - (boundaryEquiv d (Sum.inr k)).val) *
            x ((finSumFinEquiv (Sum.inr j)).val - (boundaryEquiv d (Sum.inr k)).val) else 0) = _
      rw [finSumFinEquiv_apply_right, Fin.val_natAdd, boundaryEquiv_inr]
      have hc := d.colLen_anti 0 k.val (Nat.zero_le _)
      have hcond : p + k.val - d.colLen k.val ≤ p + j.val ↔
          (0 : ℤ) ≤ (d.colLen k.val : ℤ) - (k.val : ℤ) + (j.val : ℤ) := by omega
      by_cases hle : p + k.val - d.colLen k.val ≤ p + j.val
      · rw [ite_eq_left hle, ite_eq_left (hcond.mp hle),
          show p + j.val - (p + k.val - d.colLen k.val) = d.colLen k.val + j.val - k.val by omega,
          show ((d.colLen k.val : ℤ) - (k.val : ℤ) + (j.val : ℤ)).toNat =
            d.colLen k.val + j.val - k.val by
            omega, neg_one_pow_sub_add (by omega), pow_add]; ring
      · rw [ite_eq_right hle, ite_eq_right (mt hcond.mpr hle)]; ring
    rw [hE22_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_transpose]
    have hprod : (∏ j : Fin q, (-1 : R) ^ j.val) * (∏ k : Fin q, (-1 : R) ^ (d.colLen k.val +
      k.val)) =
        (-1 : R) ^ d.card := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ ↦ by
          rw [pow_add, ← mul_assoc, mul_comm ((-1 : R) ^ k.val) ((-1 : R) ^ d.colLen k.val),
            mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one],
        Finset.prod_pow_eq_pow_sum, sum_colLen_eq_card]
    have hJt : Jt.det = jacobiTrudi x d.transpose := by
      rw [jacobiTrudi_def]
      exact (Matrix.det_reindex_self (finCongr (d.colLen_transpose 0).symm) _).symm.trans rfl
    rw [mul_right_comm, hprod, hJt]
  rw [hH'_det, hE22_det, hH11_det, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul] at hdet_eq
  exact hdet_eq

private lemma prod_monomial_one {ι σ : Type*} (s : Finset ι) (f : ι → (σ →₀ ℕ)) :
    ∏ i ∈ s, (MvPolynomial.monomial (f i) (1 : ℤ) : MvPolynomial σ ℤ) =
      MvPolynomial.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℕ)) (j : α) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma prod_X_pow_eq_monomial {N : ℕ} (f : Fin N → ℕ) :
    (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ f j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : ℤ) := by
  simp_rw [MvPolynomial.X_pow_eq_monomial]
  rw [prod_monomial_one]; congr 2; apply Finsupp.ext; intro j
  rw [finsupp_sum_apply]; simp [Finsupp.single_apply]

/-- The coefficient of $X_0^{\beta_0} \cdots X_{s-1}^{\beta_{s-1}}$ in
$\prod_{i=0}^{r-1} e_{\alpha_i}(X_0, \dots, X_{s-1})$ equals the number of $r \times s$ binary
matrices with row sums $\alpha$ and column sums $\beta$. -/
theorem coeff_prod_elemSymPoly {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ) :
    (∏ i : Fin r, elemSymPoly s (α i)).coeff (Finsupp.equivFunOnFinite.symm β) =
      (zeroOneMatrixCount α β : ℤ) := by
  classical
  simp only [elemSymPoly_def, MvPolynomial.esymm]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ f : Fin r → Finset (Fin s),
      (∏ i : Fin r, ∏ j ∈ f i, (MvPolynomial.X j : MvPolynomial (Fin s) ℤ)).coeff
        (Finsupp.equivFunOnFinite.symm β) =
      if (∀ j : Fin s, (Finset.univ.filter fun i : Fin r ↦ j ∈ f i).card = β j) then 1
      else 0 := by
    intro f
    let d : Fin s →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun j ↦ (Finset.univ.filter fun i : Fin r ↦ j ∈ f i).card
    have hprod_eq :
        (∏ i : Fin r, ∏ j ∈ f i, (MvPolynomial.X j : MvPolynomial (Fin s) ℤ)) =
        MvPolynomial.monomial d (1 : ℤ) := by
      have h1 : ∀ i : Fin r, (∏ j ∈ f i, (MvPolynomial.X j : MvPolynomial (Fin s) ℤ)) =
          MvPolynomial.monomial (∑ j ∈ f i, Finsupp.single j 1) (1 : ℤ) := fun i ↦ by
        simp_rw [MvPolynomial.monomial_sum_one, ← MvPolynomial.X_pow_eq_monomial, pow_one]
      simp_rw [h1]; rw [prod_monomial_one]; congr 2; apply Finsupp.ext; intro j
      rw [finsupp_sum_apply]
      have hinner : ∀ i : Fin r, (∑ x ∈ f i, Finsupp.single x (1 : ℕ)) j =
          if j ∈ f i then 1 else 0 := fun i ↦ by
        rw [finsupp_sum_apply]; simp_rw [Finsupp.single_apply]
        by_cases hj : j ∈ f i <;> simp [hj]
      simp_rw [hinner, Finset.sum_boole, Nat.cast_id]; rfl
    rw [hprod_eq, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm β = d ↔
        ∀ j : Fin s, (Finset.univ.filter fun i : Fin r ↦ j ∈ f i).card = β j := by
      rw [eq_comm, Finsupp.ext_iff]; rfl
    by_cases h : ∀ j : Fin s, (Finset.univ.filter fun i : Fin r ↦ j ∈ f i).card = β j
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  simp_rw [hterm, Finset.sum_boole]; congr 1; rw [zeroOneMatrixCount_def, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨Matrix.of fun i j ↦ decide (j ∈ f i), fun i ↦ by
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
          convert Finset.mem_powersetCard_univ.mp (hf.1 i) using 1; congr 1; ext j; simp,
        fun j ↦ by rw [Finset.mem_filter] at hf; simpa using hf.2 j⟩
      invFun := fun ⟨M, hrow, hcol⟩ ↦ ⟨fun i ↦ Finset.univ.filter fun j ↦ M i j = true,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_powersetCard_univ.mpr (hrow i),
          fun j ↦ by convert hcol j using 1; congr 1; ext i; simp⟩⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; funext i; ext j; simp
      right_inv := fun ⟨M, _, _⟩ ↦ by
        apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
        cases M i j <;> rfl }

private lemma strictAnti_comp_perm_eq_id {N : ℕ} {f g : Fin N → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g) {ρ : Equiv.Perm (Fin N)}
    (h : ∀ j : Fin N, f (ρ j) = g j) : ρ = 1 := by
  have hmono : StrictMono ρ := fun j₁ j₂ hlt ↦ by
    have hgt : g j₂ < g j₁ := hg hlt; rw [← h j₁, ← h j₂] at hgt
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
    · exact absurd (ρ.injective heq) hlt.ne'
    · exact absurd hgt (not_lt.mpr (hf hlt').le)
  have hle_of_mono : ∀ (τ : Equiv.Perm (Fin N)), StrictMono τ → ∀ k : Fin N, k.val ≤ (τ k).val :=
    fun τ hτ k ↦ by
      suffices ∀ n (hk : n < N), n ≤ (τ ⟨n, hk⟩).val from this k.val k.isLt
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ihn =>
        intro hk; have := ihn (Nat.lt_of_succ_lt hk)
        have : (τ ⟨n, Nat.lt_of_succ_lt hk⟩).val < (τ ⟨n + 1, hk⟩).val :=
          hτ (Fin.lt_def.mpr (Nat.lt_succ_self n)); omega
  have hρinv : StrictMono ρ.symm := fun a b hab ↦ by
    by_contra hle'; rcases eq_or_lt_of_le (not_lt.mp hle') with heq | hlt'
    · exact absurd (ρ.symm.injective heq) hab.ne'
    · exact absurd (by simpa using hmono hlt') (not_lt.mpr hab.le)
  ext j; exact le_antisymm (by simpa using hle_of_mono ρ.symm hρinv (ρ j)) (hle_of_mono ρ hmono j)

private lemma coeff_altPoly_eq_delta {N : ℕ} {d₁ d₂ : YoungDiagram} [Decidable (d₁ = d₂)]
    (h₁ : d₁.colLen 0 ≤ N) (h₂ : d₂.colLen 0 ≤ N) :
    (altPoly N d₁).coeff
      (Finsupp.equivFunOnFinite.symm fun j : Fin N ↦ d₂.rowLen j.val + N - 1 - j.val) =
      if d₁ = d₂ then 1 else 0 := by
  let μ : Fin N → ℕ := fun j ↦ d₂.rowLen j.val + N - 1 - j.val
  let lam : Fin N → ℕ := fun i ↦ d₁.rowLen i.val + N - 1 - i.val
  have hlam : StrictAnti lam := fun i₁ i₂ hlt ↦ by
    have := d₁.rowLen_anti i₁.val i₂.val (Fin.lt_def.mp hlt).le; simp only [lam]; omega
  have hμ : StrictAnti μ := fun j₁ j₂ hlt ↦ by
    have := d₂.rowLen_anti j₁.val j₂.val (Fin.lt_def.mp hlt).le; simp only [μ]; omega
  rw [altPoly_def, Matrix.det_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ ρ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign ρ •
        ∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ lam (ρ j)).coeff
        (Finsupp.equivFunOnFinite.symm μ) =
      if ρ = 1 ∧ d₁ = d₂ then 1 else 0 := fun ρ ↦ by
    rw [prod_X_pow_eq_monomial (fun j ↦ lam (ρ j)), Units.smul_def,
      AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm (fun j ↦ lam (ρ j)) =
        Finsupp.equivFunOnFinite.symm μ ↔ ρ = 1 ∧ d₁ = d₂ := by
      rw [Equiv.apply_eq_iff_eq, funext_iff]
      refine ⟨fun heq ↦ ⟨strictAnti_comp_perm_eq_id hlam hμ heq, ?_⟩,
        fun ⟨hρ, hd⟩ ↦ by subst hρ; subst hd; intro _; rfl⟩
      have hρ1 := strictAnti_comp_perm_eq_id hlam hμ heq
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      by_cases hiN : i < N
      · have hi := heq ⟨i, hiN⟩; rw [hρ1, Equiv.Perm.one_apply] at hi; simp only [lam, μ] at hi
        rw [show d₁.rowLen i = d₂.rowLen i by omega]
      · have hzero : ∀ d : YoungDiagram, d.colLen 0 ≤ N → d.rowLen i = 0 := fun d hd ↦ by
          by_contra hne
          have := d.mem_iff_lt_colLen.mp (d.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega
        rw [hzero d₁ h₁, hzero d₂ h₂]
    by_cases hcond : ρ = 1 ∧ d₁ = d₂
    · rw [ite_eq_left (hiff.mpr hcond).symm, ite_eq_left hcond, hcond.1]; simp
    · rw [ite_eq_right (fun heq ↦ hcond (hiff.mp heq.symm)), ite_eq_right hcond, smul_zero]
  simp_rw [Matrix.of_apply]
  change ∑ ρ : Equiv.Perm (Fin N), (Equiv.Perm.sign ρ •
    ∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ lam (ρ j)).coeff
    (Finsupp.equivFunOnFinite.symm μ) = _
  simp_rw [hterm]
  by_cases hd : d₁ = d₂ <;> simp [hd]

/-- Hall inner product orthonormality for Jacobi–Trudi determinants in $y$: if
$x, y : \mathbb{N} \to R$ satisfy $x(0) = y(0) = 1$ and
$\sum_{i=0}^{k} (-1)^i x(i) y(k - i) = 0$ for $k \ge 1$, and
$B : R \to_+ R \to_+ \mathbb{Z}$ satisfies
$B(\prod_i x(\alpha_i), \prod_j y(\beta_j)) = \mathrm{zeroOneMatrixCount}(\alpha, \beta)$, then
$B(\mathrm{jacobiTrudi}\; y\; d_1, \mathrm{jacobiTrudi}\; y\; d_2) = \delta_{d_1, d_2}$. -/
theorem inner_jacobiTrudi_eq_delta {R : Type*} [CommRing R] {x y : ℕ → R}
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hxy : ∀ k ≥ 1, ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ i * x i * y (k - i) = 0)
    (B : R →+ R →+ ℤ)
    (hB : ∀ {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ),
      B (∏ i, x (α i)) (∏ j, y (β j)) = (zeroOneMatrixCount α β : ℤ))
    (d₁ d₂ : YoungDiagram) [Decidable (d₁ = d₂)] :
    B (jacobiTrudi y d₁) (jacobiTrudi y d₂) = if d₁ = d₂ then 1 else 0 := by
  rw [← jacobiTrudi_dual hx0 hy0 hxy d₁]
  set N := max (d₁.colLen 0) (d₂.colLen 0); set r := d₁.transpose.colLen 0
  have h₁ : d₁.colLen 0 ≤ N := le_max_left _ _; have h₂ : d₂.colLen 0 ≤ N := le_max_right _ _
  let μ : Fin N → ℕ := fun j ↦ d₂.rowLen j.val + N - 1 - j.val
  let dμ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hB_sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → R) (b : R),
      B (∑ i ∈ s, f i) b = ∑ i ∈ s, B (f i) b := fun s f b ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, map_add, AddMonoidHom.add_apply, ih,
        Finset.sum_insert ha]
  have hLHS :
      B (jacobiTrudi x d₁.transpose) (jacobiTrudi y d₂) =
      (jacobiTrudi (elemSymPoly N) d₁.transpose * vandermondePoly N).coeff dμ := by
    rw [jacobiTrudi_def x d₁.transpose, ← Matrix.det_transpose, Matrix.det_apply,
      jacobiTrudi_eq_det_of_le hy0 h₂, ← Matrix.det_transpose, Matrix.det_apply,
      jacobiTrudi_def (elemSymPoly N) d₁.transpose, ← Matrix.det_transpose, Matrix.det_apply,
      vandermondePoly_def, altPoly_def, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def]
    rw [hB_sum_left, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul, map_sum, Finset.mul_sum, Finset.mul_sum,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_zsmul, smul_eq_mul, smul_mul_assoc, mul_smul_comm,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, smul_eq_mul]
    congr 2
    by_cases hα : ∀ i : Fin r,
        (0 : ℤ) ≤ (d₁.transpose.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)
    · let α : Fin r → ℕ := fun i ↦
        ((d₁.transpose.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
      have hpx : (∏ i : Fin r, jtEntry x d₁.transpose i (σ i)) = ∏ i : Fin r, x (α i) :=
        Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hα i)
      have hpe : (∏ i : Fin r, jtEntry (elemSymPoly N) d₁.transpose i (σ i)) =
          ∏ i : Fin r, elemSymPoly N (α i) := Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hα i)
      let ν : Fin N → ℕ := fun j ↦ (⊥ : YoungDiagram).rowLen (τ j).val + N - 1 - (τ j).val
      have hν_eq : ∀ j : Fin N, ν j = N - 1 - (τ j).val := fun j ↦ by simp [ν, rowLen_bot]
      change B (∏ i : Fin r, jtEntry x d₁.transpose i (σ i))
          (∏ j : Fin N, jtEntry y d₂ j (τ j)) =
        ((∏ i : Fin r, jtEntry (elemSymPoly N) d₁.transpose i (σ i)) *
          ∏ j : Fin N, (MvPolynomial.X j) ^ ν j).coeff dμ
      rw [hpx, hpe, prod_X_pow_eq_monomial ν]
      by_cases hβ : ∀ j : Fin N, (0 : ℤ) ≤ (d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ)
      · let β : Fin N → ℕ := fun j ↦ ((d₂.rowLen j.val : ℤ) - (j.val : ℤ) + ((τ j).val : ℤ)).toNat
        have hpy : (∏ j : Fin N, jtEntry y d₂ j (τ j)) = ∏ j : Fin N, y (β j) :=
          Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hβ j)
        rw [hpy, hB α β, ← coeff_prod_elemSymPoly α β]
        have hadd : Finsupp.equivFunOnFinite.symm β + Finsupp.equivFunOnFinite.symm ν = dμ := by
          apply Finsupp.ext; intro j; simp only [dμ, add_apply]
          change β j + ν j = μ j; simp only [β, μ, hν_eq]; have := hβ j; omega
        rw [← hadd, MvPolynomial.coeff_mul_monomial, mul_one]
      · push Not at hβ; obtain ⟨j₀, hj₀⟩ := hβ
        have hpy0 : (∏ j : Fin N, jtEntry y d₂ j (τ j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right (not_le.mpr hj₀))
        rw [hpy0, map_zero]; symm; rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
        rintro ⟨a, b⟩ hab; rw [Finset.mem_antidiagonal] at hab; rw [MvPolynomial.coeff_monomial]
        by_cases hbe : b = Finsupp.equivFunOnFinite.symm ν
        · subst hbe; have hval := congrArg (fun f : Fin N →₀ ℕ ↦ f j₀) hab
          simp only [add_apply] at hval; change a j₀ + ν j₀ = μ j₀ at hval
          simp only [μ, hν_eq] at hval; omega
        · rw [ite_eq_right hbe, mul_zero]
    · push Not at hα; obtain ⟨i₀, hi₀⟩ := hα
      change B (∏ i : Fin r, jtEntry x d₁.transpose i (σ i)) _ =
        ((∏ i : Fin r, jtEntry (elemSymPoly N) d₁.transpose i (σ i)) * _).coeff dμ
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le.mpr hi₀)),
        Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le.mpr hi₀)),
        map_zero, AddMonoidHom.zero_apply, zero_mul]; simp
  rw [hLHS, jacobiTrudi_dual (elemSymPoly_zero N) (compSymPoly_zero N) (fun k hk ↦ by
      have h := sum_alternating_elemSymPoly_mul_compSymPoly N k
      rwa [ite_eq_right (Nat.pos_iff_ne_zero.mp hk)] at h) d₁,
    jacobiTrudi_mul_vandermondePoly h₁]
  exact coeff_altPoly_eq_delta h₁ h₂

/-- Hall inner product orthonormality for Jacobi–Trudi determinants in $x$: under the same
hypotheses as `inner_jacobiTrudi_eq_delta`,
$B(\mathrm{jacobiTrudi}\; x\; d_1, \mathrm{jacobiTrudi}\; x\; d_2) = \delta_{d_1, d_2}$. -/
theorem inner_jacobiTrudi_left_eq_delta {R : Type*} [CommRing R] {x y : ℕ → R}
    (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (hxy : ∀ k ≥ 1, ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ i * x i * y (k - i) = 0)
    (B : R →+ R →+ ℤ)
    (hB : ∀ {r s : ℕ} (α : Fin r → ℕ) (β : Fin s → ℕ),
      B (∏ i, x (α i)) (∏ j, y (β j)) = (zeroOneMatrixCount α β : ℤ))
    (d₁ d₂ : YoungDiagram) [Decidable (d₁ = d₂)] :
    B (jacobiTrudi x d₁) (jacobiTrudi x d₂) = if d₁ = d₂ then 1 else 0 := by
  classical
  have h1 := jacobiTrudi_dual hx0 hy0 hxy d₁.transpose
  have h2 := jacobiTrudi_dual hx0 hy0 hxy d₂.transpose
  rw [YoungDiagram.transpose_transpose] at h1 h2
  rw [h1, h2, inner_jacobiTrudi_eq_delta hx0 hy0 hxy B hB]
  by_cases hd : d₁ = d₂
  · rw [ite_eq_left hd, ite_eq_left (by rw [hd])]
  · rw [ite_eq_right hd, ite_eq_right (by simpa [YoungDiagram.transpose_eq_iff] using hd)]

end DualityOrthonormality

end RepresentationTheory.PSHAlgebra
