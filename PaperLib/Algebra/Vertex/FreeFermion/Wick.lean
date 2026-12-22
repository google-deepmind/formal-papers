module

public import PaperLib.Algebra.Vertex.FreeFermion.Fock
public import Mathlib.RingTheory.LaurentSeries

/-!
# Ordered Operator Products, Charged Free-Fermion Wick's Theorem, and Shifted Correlators

Develops ordered finite products (`prodFin` and `revProdFin`) with unit conjugation and
shift-telescoping laws, proves the charged free-fermion Wick's theorem over any commutative ring
`R` for both the standard vacuum `|0⟩` and arbitrary charge-`s` shifted vacua `|s⟩` (along with
multilinear finite-sum and Fock-endomorphism extensions), and evaluates the shifted two-point
functions together with their formal Laurent generating series identity. All declarations hold
under standard Lean axioms.

## Main declarations

- `FreeFermion.prodFin`, `FreeFermion.revProdFin`, `FreeFermion.prodFin_conj_units`,
  `FreeFermion.revProdFin_conj_units`, `FreeFermion.revProdFin_mul_zpow_neg`,
  `FreeFermion.zpow_mul_prodFin`: forward and reverse ordered `Fin r`-indexed products on any
  monoid, functoriality, sum/scalar expansion, and unit shift-conjugation telescoping identities.
- `FreeFermion.wick_vev0`, `FreeFermion.wick_vev0_dual`, `FreeFermion.wick_shifted`,
  `FreeFermion.wick_shifted_dual`: determinantal Wick formulas for charged free fermions in
  both `(ψ, ψ*)` and `(ψ*, ψ)` operator orderings at vacuum charge `0` and arbitrary charge `s`.
- `FreeFermion.wick_vev0_sum`, `FreeFermion.wick_vev0_dual_sum`,
  `FreeFermion.wick_shifted_sum`, `FreeFermion.wick_shifted_dual_sum`,
  `FreeFermion.wick_shifted_end`, `FreeFermion.wick_shifted_dual_end`,
  `FreeFermion.wick_shifted_end_sum`, `FreeFermion.wick_shifted_dual_end_sum`: multilinear
  finite-sum extensions and Fock-space endomorphism forms of Wick's theorem.
- `FreeFermion.vev_shifted_psiStar_psi`, `FreeFermion.vev_shifted_psi_psiStar`,
  `FreeFermion.shiftedTwoPointSeries`, `FreeFermion.shiftedTwoPointSeries_coeff`,
  `FreeFermion.one_sub_mul_shiftedTwoPointSeries`,
  `FreeFermion.one_sub_single_mul_shiftedTwoPointSeries`: shifted two-point vacuum expectation
  values and formal Laurent generating-series identity
  `(1 - z w) ⟨-r| ψ*(w) ψ(z) |-r⟩ = z^{-r} w^{-r}`.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FreeFermion

/-! ### Ordered finite products and unit conjugation telescoping -/

section OrderedProducts

/-- Forward ordered product `P 0 * P 1 * ⋯ * P (r - 1)` of a family `P : Fin r → M` in a monoid
`M`. -/
def prodFin {M : Type*} [Monoid M] {r : ℕ} (P : Fin r → M) : M :=
  (List.ofFn P).prod

/-- Definitional equality for `FreeFermion.prodFin`. -/
theorem prodFin_def {M : Type*} [Monoid M] {r : ℕ} (P : Fin r → M) :
    prodFin P = (List.ofFn P).prod := by rfl

/-- Reverse ordered product `P (r - 1) * ⋯ * P 1 * P 0` of a family `P : Fin r → M` in a monoid
`M`. -/
def revProdFin {M : Type*} [Monoid M] {r : ℕ} (P : Fin r → M) : M :=
  (List.ofFn P).reverse.prod

/-- Definitional equality for `FreeFermion.revProdFin`. -/
theorem revProdFin_def {M : Type*} [Monoid M] {r : ℕ} (P : Fin r → M) :
    revProdFin P = (List.ofFn P).reverse.prod := by rfl

/-- Empty forward ordered product equals `1`. -/
@[simp]
theorem prodFin_zero {M : Type*} [Monoid M] (P : Fin 0 → M) : prodFin P = 1 := by
  simp [prodFin_def]

/-- Empty reverse ordered product equals `1`. -/
@[simp]
theorem revProdFin_zero {M : Type*} [Monoid M] (P : Fin 0 → M) : revProdFin P = 1 := by
  simp [revProdFin_def]

/-- Singleton forward ordered product evaluates at `0`. -/
@[simp]
theorem prodFin_one {M : Type*} [Monoid M] (P : Fin 1 → M) : prodFin P = P 0 := by
  simp [prodFin_def]

/-- Singleton reverse ordered product evaluates at `0`. -/
@[simp]
theorem revProdFin_one {M : Type*} [Monoid M] (P : Fin 1 → M) : revProdFin P = P 0 := by
  simp [revProdFin_def]

/-- Forward ordered product of `1` equals `1`. -/
@[simp]
theorem prodFin_const_one {M : Type*} [Monoid M] (r : ℕ) :
    prodFin (fun _ : Fin r ↦ (1 : M)) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prodFin_def, List.ofFn_succ, List.prod_cons, one_mul, ← prodFin_def, ih]

/-- Reverse ordered product of `1` equals `1`. -/
@[simp]
theorem revProdFin_const_one {M : Type*} [Monoid M] (r : ℕ) :
    revProdFin (fun _ : Fin r ↦ (1 : M)) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [revProdFin_def, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      mul_one, ← revProdFin_def, ih]

/-- Head recursion for `prodFin` splitting off index `0`. -/
theorem prodFin_succ {M : Type*} [Monoid M] {r : ℕ} (P : Fin (r + 1) → M) :
    prodFin P = P 0 * prodFin (fun i : Fin r ↦ P i.succ) := by
  rw [prodFin_def, List.ofFn_succ, List.prod_cons, ← prodFin_def]

/-- Head recursion for `revProdFin` splitting index `0` at the right end. -/
theorem revProdFin_succ {M : Type*} [Monoid M] {r : ℕ} (P : Fin (r + 1) → M) :
    revProdFin P = revProdFin (fun i : Fin r ↦ P i.succ) * P 0 := by
  rw [revProdFin_def, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
    ← revProdFin_def]

/-- Tail recursion for `prodFin` splitting off `Fin.last r` at the right end. -/
theorem prodFin_succ_last {M : Type*} [Monoid M] {r : ℕ} (P : Fin (r + 1) → M) :
    prodFin P = prodFin (fun i : Fin r ↦ P i.castSucc) * P (Fin.last r) := by
  rw [prodFin_def, List.ofFn_succ', List.prod_concat, ← prodFin_def]

/-- Tail recursion for `revProdFin` splitting off `Fin.last r` at the left end. -/
theorem revProdFin_succ_last {M : Type*} [Monoid M] {r : ℕ} (P : Fin (r + 1) → M) :
    revProdFin P = P (Fin.last r) * revProdFin (fun i : Fin r ↦ P i.castSucc) := by
  rw [revProdFin_def, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons, ← revProdFin_def]

/-- `revProdFin` coincides with `prodFin` composed with `Fin.rev`. -/
theorem revProdFin_eq_prodFin_rev {M : Type*} [Monoid M] {r : ℕ} (P : Fin r → M) :
    revProdFin P = prodFin (fun i : Fin r ↦ P i.rev) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [revProdFin_succ_last, prodFin_succ, Fin.rev_zero]
    congr 1
    rw [ih]
    congr 1
    ext i
    rw [Fin.rev_succ]

/-- `prodFin` coincides with `revProdFin` composed with `Fin.rev`. -/
theorem prodFin_eq_revProdFin_rev {M : Type*} [Monoid M] {r : ℕ} (P : Fin r → M) :
    prodFin P = revProdFin (fun i : Fin r ↦ P i.rev) := by
  rw [revProdFin_eq_prodFin_rev]
  congr 1
  ext i
  simp

/-- In a commutative monoid, `prodFin` coincides with `∏ i, P i`. -/
theorem prodFin_eq_univ_prod {M : Type*} [CommMonoid M] {r : ℕ} (P : Fin r → M) :
    prodFin P = ∏ i : Fin r, P i := by
  induction r with
  | zero => simp
  | succ r ih => rw [prodFin_succ, Fin.prod_univ_succ, ih]

/-- In a commutative monoid, `revProdFin` coincides with `∏ i, P i`. -/
theorem revProdFin_eq_univ_prod {M : Type*} [CommMonoid M] {r : ℕ} (P : Fin r → M) :
    revProdFin P = ∏ i : Fin r, P i := by
  rw [revProdFin_eq_prodFin_rev, prodFin_eq_univ_prod]
  exact Equiv.prod_comp Fin.revPerm P

/-- Monoid homomorphisms preserve `prodFin`. -/
theorem map_prodFin {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (f : F) {r : ℕ} (P : Fin r → M) :
    f (prodFin P) = prodFin (fun i ↦ f (P i)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [prodFin_succ, map_mul, ih, prodFin_succ]

/-- Monoid homomorphisms preserve `revProdFin`. -/
theorem map_revProdFin {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {r : ℕ} (P : Fin r → M) :
    f (revProdFin P) = revProdFin (fun i ↦ f (P i)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [revProdFin_succ, map_mul, ih, revProdFin_succ]

/-- Hermitian conjugation `dagger` sends `prodFin` to `revProdFin`. -/
theorem dagger_prodFin {R : Type*} [CommRing R] {r : ℕ} (P : Fin r → FreeFermionAlgebra R) :
    dagger (prodFin P) = revProdFin (fun i ↦ dagger (P i)) := by
  rw [prodFin_def, revProdFin_def, dagger_list_prod, List.map_ofFn]
  rfl

/-- Hermitian conjugation `dagger` sends `revProdFin` to `prodFin`. -/
theorem dagger_revProdFin {R : Type*} [CommRing R] {r : ℕ} (P : Fin r → FreeFermionAlgebra R) :
    dagger (revProdFin P) = prodFin (fun i ↦ dagger (P i)) := by
  rw [revProdFin_eq_prodFin_rev, dagger_prodFin,
    prodFin_eq_revProdFin_rev (fun i ↦ dagger (P i))]

/-- Scalar factors pull out of `prodFin` in any `R`-algebra. -/
theorem prodFin_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {r : ℕ}
    (c : Fin r → R) (P : Fin r → A) :
    prodFin (fun i ↦ c i • P i) = (∏ i, c i) • prodFin P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prodFin_succ, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Fin.prod_univ_succ, ← prodFin_succ]

/-- Scalar factors pull out of `revProdFin` in any `R`-algebra. -/
theorem revProdFin_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {r : ℕ}
    (c : Fin r → R) (P : Fin r → A) :
    revProdFin (fun i ↦ c i • P i) = (∏ i, c i) • revProdFin P := by
  rw [revProdFin_eq_prodFin_rev, prodFin_smul, ← revProdFin_eq_prodFin_rev]
  congr 1
  exact Equiv.prod_comp Fin.revPerm c

/-- Multilinear expansion of `prodFin` over finite sums of integer modes in a semiring. -/
theorem prodFin_sum {A : Type*} [Semiring A] {r : ℕ}
    (S : Fin r → Finset ℤ) (f : Fin r → ℤ → A) :
    prodFin (fun i ↦ ∑ x ∈ S i, f i x) =
      ∑ g ∈ Fintype.piFinset S, prodFin (fun i ↦ f i (g i)) := by
  induction r with
  | zero =>
    have huniq : Fintype.piFinset S = {default} := by
      ext g
      simp only [Fintype.mem_piFinset, IsEmpty.forall_iff, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim g default
    rw [huniq]
    simp
  | succ r ih =>
    rw [prodFin_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : (ℤ × (Fin r → ℤ)) ≃ (Fin (r + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, fun i ↦ g i.succ)
        left_inv := fun p ↦ by simp
        right_inv := fun g ↦ by ext i; cases i using Fin.cases <;> simp }
    rw [← Finset.sum_product']
    refine Finset.sum_equiv e (fun p ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Finset.mem_product, Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨h0, hs⟩ i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact hs j
      · intro h
        exact ⟨h 0, fun j ↦ h j.succ⟩
    · simp [e, prodFin_succ]

/-- Multilinear expansion of `revProdFin` over finite sums of integer modes in a semiring. -/
theorem revProdFin_sum {A : Type*} [Semiring A] {r : ℕ}
    (S : Fin r → Finset ℤ) (f : Fin r → ℤ → A) :
    revProdFin (fun j ↦ ∑ x ∈ S j, f j x) =
      ∑ g ∈ Fintype.piFinset S, revProdFin (fun j ↦ f j (g j)) := by
  rw [revProdFin_eq_prodFin_rev, prodFin_sum]
  let e : (Fin r → ℤ) ≃ (Fin r → ℤ) :=
    { toFun := fun g j ↦ g j.rev
      invFun := fun g j ↦ g j.rev
      left_inv := fun g ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  refine Finset.sum_equiv e (fun g ↦ ?_) (fun g _ ↦ ?_)
  · simp only [Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
    exact ⟨fun h j ↦ by simpa using h j.rev, fun h j ↦ by simpa using h j.rev⟩
  · simp only [e, Equiv.coe_fn_mk, revProdFin_eq_prodFin_rev]
    congr 1
    ext j
    simp

/-- Telescoping of uniform unit conjugation across `prodFin`. -/
theorem prodFin_conj_units {M : Type*} [Monoid M] (u : Mˣ) {r : ℕ} (P : Fin r → M) :
    prodFin (fun i : Fin r ↦ (u : M) * P i * (↑u⁻¹ : M)) = (u : M) * prodFin P * (↑u⁻¹ : M) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prodFin_succ, ih, prodFin_succ]
    calc
      (u : M) * P 0 * (↑u⁻¹ : M) * ((u : M) * prodFin (fun i ↦ P i.succ) * (↑u⁻¹ : M))
          = (u : M) * P 0 * ((↑u⁻¹ : M) * (u : M)) * prodFin (fun i ↦ P i.succ) * (↑u⁻¹ : M) := by
            simp only [mul_assoc]
      _ = (u : M) * (P 0 * prodFin (fun i ↦ P i.succ)) * (↑u⁻¹ : M) := by
            simp [mul_assoc]

/-- Telescoping of uniform unit conjugation across `revProdFin`. -/
theorem revProdFin_conj_units {M : Type*} [Monoid M] (u : Mˣ) {r : ℕ} (P : Fin r → M) :
    revProdFin (fun i : Fin r ↦ (u : M) * P i * (↑u⁻¹ : M)) =
      (u : M) * revProdFin P * (↑u⁻¹ : M) := by
  rw [revProdFin_eq_prodFin_rev, prodFin_conj_units, ← revProdFin_eq_prodFin_rev]

/-- Shift-conjugation telescoping law for `revProdFin P * u^{-r}`: moving `u^{-r}` from the right
across `revProdFin P` conjugates the `j`-th factor `P j * u⁻¹` by `u^{r - 1 - j}`. -/
theorem revProdFin_mul_zpow_neg {M : Type*} [Monoid M] (u : Mˣ) {r : ℕ} (P : Fin r → M) :
    revProdFin P * ((u ^ (-(r : ℤ)) : Mˣ) : M) =
      revProdFin (fun j : Fin r ↦
        ((u ^ ((r : ℤ) - 1 - (j : ℕ)) : Mˣ) : M) * (P j * (↑u⁻¹ : M)) *
          ((u ^ (-((r : ℤ) - 1 - (j : ℕ))) : Mˣ) : M)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [revProdFin_succ_last P, revProdFin_succ_last]
    have hlast : (((r + 1 : ℕ) : ℤ) - 1 - (Fin.last r : ℕ)) = 0 := by
      simp [Fin.val_last]
    have hcast : ∀ j : Fin r,
        (((u ^ (((r + 1 : ℕ) : ℤ) - 1 - (j.castSucc : ℕ)) : Mˣ) : M) *
            (P j.castSucc * (↑u⁻¹ : M)) *
            ((u ^ (-(((r + 1 : ℕ) : ℤ) - 1 - (j.castSucc : ℕ))) : Mˣ) : M)) =
          (u : M) *
            (((u ^ ((r : ℤ) - 1 - (j : ℕ)) : Mˣ) : M) * (P j.castSucc * (↑u⁻¹ : M)) *
              ((u ^ (-((r : ℤ) - 1 - (j : ℕ))) : Mˣ) : M)) *
            (↑u⁻¹ : M) := by
      intro j
      set k : ℤ := (r : ℤ) - 1 - (j : ℕ)
      have hk1 : (((r + 1 : ℕ) : ℤ) - 1 - (j.castSucc : ℕ)) = 1 + k := by
        simp [k]; ring
      have hk2 : -(1 + k) = (-k) + (-1 : ℤ) := by ring
      rw [hk1, hk2, zpow_add, zpow_add, zpow_one, zpow_neg_one, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    rw [hlast]
    simp only [zpow_zero, neg_zero, Units.val_one, one_mul, mul_one]
    simp_rw [hcast]
    rw [revProdFin_conj_units u, ← ih (fun j ↦ P j.castSucc)]
    have hzpow : (((u ^ (-(r : ℤ)) : Mˣ) : M) * (↑u⁻¹ : M)) =
        ((u ^ (-((r + 1 : ℕ) : ℤ)) : Mˣ) : M) := by
      have hneg : -((r + 1 : ℕ) : ℤ) = -(r : ℤ) + (-1 : ℤ) := by push_cast; ring
      rw [hneg, zpow_add, zpow_neg_one, Units.val_mul]
    calc
      P (Fin.last r) * revProdFin (fun i ↦ P i.castSucc) *
          ((u ^ (-((r + 1 : ℕ) : ℤ)) : Mˣ) : M)
          = P (Fin.last r) * ((↑u⁻¹ : M) * (u : M)) * revProdFin (fun i ↦ P i.castSucc) *
              (((u ^ (-(r : ℤ)) : Mˣ) : M) * (↑u⁻¹ : M)) := by
            rw [Units.inv_mul, mul_one, hzpow]
      _ = P (Fin.last r) * (↑u⁻¹ : M) *
            ((u : M) * (revProdFin (fun i ↦ P i.castSucc) * ((u ^ (-(r : ℤ)) : Mˣ) : M)) *
              (↑u⁻¹ : M)) := by
            simp only [mul_assoc]

/-- Shift-conjugation telescoping law for `u^r * prodFin P`: moving `u^r` from the left across
`prodFin P` conjugates the `i`-th factor `u * P i` by `u^{r - 1 - i}`. -/
theorem zpow_mul_prodFin {M : Type*} [Monoid M] (u : Mˣ) {r : ℕ} (P : Fin r → M) :
    ((u ^ (r : ℤ) : Mˣ) : M) * prodFin P =
      prodFin (fun i : Fin r ↦
        ((u ^ ((r : ℤ) - 1 - (i : ℕ)) : Mˣ) : M) * ((u : M) * P i) *
          ((u ^ (-((r : ℤ) - 1 - (i : ℕ))) : Mˣ) : M)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prodFin_succ_last P, prodFin_succ_last]
    have hlast : (((r + 1 : ℕ) : ℤ) - 1 - (Fin.last r : ℕ)) = 0 := by
      simp [Fin.val_last]
    have hcast : ∀ i : Fin r,
        (((u ^ (((r + 1 : ℕ) : ℤ) - 1 - (i.castSucc : ℕ)) : Mˣ) : M) *
            ((u : M) * P i.castSucc) *
            ((u ^ (-(((r + 1 : ℕ) : ℤ) - 1 - (i.castSucc : ℕ))) : Mˣ) : M)) =
          (u : M) *
            (((u ^ ((r : ℤ) - 1 - (i : ℕ)) : Mˣ) : M) * ((u : M) * P i.castSucc) *
              ((u ^ (-((r : ℤ) - 1 - (i : ℕ))) : Mˣ) : M)) *
            (↑u⁻¹ : M) := by
      intro i
      set k : ℤ := (r : ℤ) - 1 - (i : ℕ)
      have hk1 : (((r + 1 : ℕ) : ℤ) - 1 - (i.castSucc : ℕ)) = 1 + k := by
        simp [k]; ring
      have hk2 : -(1 + k) = (-k) + (-1 : ℤ) := by ring
      rw [hk1, hk2, zpow_add, zpow_add, zpow_one, zpow_neg_one, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    rw [hlast]
    simp only [zpow_zero, neg_zero, Units.val_one, one_mul, mul_one]
    simp_rw [hcast]
    rw [prodFin_conj_units u, ← ih (fun i ↦ P i.castSucc)]
    have hzpow : ((u ^ ((r + 1 : ℕ) : ℤ) : Mˣ) : M) =
        (u : M) * ((u ^ (r : ℤ) : Mˣ) : M) := by
      have hpos : ((r + 1 : ℕ) : ℤ) = 1 + (r : ℤ) := by push_cast; ring
      rw [hpos, zpow_add, zpow_one, Units.val_mul]
    calc
      ((u ^ ((r + 1 : ℕ) : ℤ) : Mˣ) : M) *
          (prodFin (fun i ↦ P i.castSucc) * P (Fin.last r))
          = (u : M) * ((u ^ (r : ℤ) : Mˣ) : M) * prodFin (fun i ↦ P i.castSucc) *
              ((↑u⁻¹ : M) * (u : M)) * P (Fin.last r) := by
            rw [hzpow, Units.inv_mul, mul_one]
            simp only [mul_assoc]
      _ = (u : M) * (((u ^ (r : ℤ) : Mˣ) : M) * prodFin (fun i ↦ P i.castSucc)) * (↑u⁻¹ : M) *
            ((u : M) * P (Fin.last r)) := by
            simp only [mul_assoc]

end OrderedProducts

/-! ### Charged free-fermion Wick's theorem and multilinear extensions -/

section WickTheorem

variable {R : Type*} [CommRing R]

private theorem prodFin_psi_mul_psi {r : ℕ} (f : Fin r → ℤ) (a : ℤ) :
    prodFin (fun i ↦ psi (R := R) (f i)) * psi a =
      (-1 : R) ^ r • (psi a * prodFin (fun i ↦ psi (f i))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prodFin_succ, mul_assoc, ih (fun i ↦ f i.succ), Algebra.mul_smul_comm, ← mul_assoc,
      psi_mul_psi_eq_neg (f 0) a, neg_mul, smul_neg, pow_succ, mul_neg_one, neg_smul, mul_assoc]

private theorem castSucc_succAbove_castSucc {r : ℕ} (i : Fin (r + 1)) (k : Fin r) :
    i.castSucc.succAbove k.castSucc = (i.succAbove k).castSucc := by
  ext
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]
  omega

private theorem castSucc_succAbove_last {r : ℕ} (i : Fin (r + 1)) :
    i.castSucc.succAbove (Fin.last r) = Fin.last (r + 1) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · omega
  · simp

private theorem psi_mul_revProdFin_psiStar :
    ∀ (r : ℕ) (a : ℤ) (n : Fin (r + 1) → ℤ),
      psi (R := R) a * revProdFin (fun j : Fin (r + 1) ↦ psiStar (n j)) =
        (∑ j : Fin (r + 1),
          ((-1 : R) ^ (r + (j : ℕ)) * if a = n j then (1 : R) else 0) •
            revProdFin (fun k : Fin r ↦ psiStar (n (j.succAbove k)))) +
          (-1 : R) ^ (r + 1) •
            (revProdFin (fun j : Fin (r + 1) ↦ psiStar (n j)) * psi a) := by
  intro r
  induction r with
  | zero =>
    intro a n
    have hcar : psi (R := R) a * psiStar (n 0) =
        (if a = n 0 then 1 else 0) - psiStar (n 0) * psi a := by
      rw [← psi_mul_psiStar_add (R := R) a (n 0)]; abel
    rw [revProdFin_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, revProdFin_zero]
    rw [hcar]
    split_ifs
    · simp; abel
    · simp
  | succ r ih =>
    intro a n
    have hcar : psi (R := R) a * psiStar (n (Fin.last (r + 1))) =
        (if a = n (Fin.last (r + 1)) then 1 else 0) -
          psiStar (n (Fin.last (r + 1))) * psi a := by
      rw [← psi_mul_psiStar_add (R := R) a (n (Fin.last (r + 1)))]; abel
    rw [revProdFin_succ_last (fun j : Fin (r + 2) ↦ psiStar (R := R) (n j)), ← mul_assoc, hcar,
      sub_mul, mul_assoc, ih a (fun j : Fin (r + 1) ↦ n j.castSucc), mul_add, Finset.mul_sum]
    have hlast_term :
        (if a = n (Fin.last (r + 1)) then (1 : FreeFermionAlgebra R) else 0) *
            revProdFin (fun i : Fin (r + 1) ↦ psiStar (n i.castSucc)) =
          ((-1 : R) ^ (r + 1 + (Fin.last (r + 1) : ℕ)) *
              if a = n (Fin.last (r + 1)) then (1 : R) else 0) •
            revProdFin (fun k : Fin (r + 1) ↦ psiStar (n ((Fin.last (r + 1)).succAbove k))) := by
      have heven : (-1 : R) ^ (r + 1 + (Fin.last (r + 1) : ℕ)) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul]
        norm_num
      rw [heven, one_mul, Fin.succAbove_last]
      split_ifs <;> simp
    have hcast_term : ∀ i : Fin (r + 1),
        -(psiStar (R := R) (n (Fin.last (r + 1))) *
            (((-1 : R) ^ (r + (i : ℕ)) * if a = n i.castSucc then (1 : R) else 0) •
              revProdFin (fun k : Fin r ↦ psiStar (n (i.succAbove k).castSucc)))) =
          ((-1 : R) ^ (r + 1 + (i.castSucc : ℕ)) *
              if a = n i.castSucc then (1 : R) else 0) •
            revProdFin (fun k : Fin (r + 1) ↦ psiStar (n (i.castSucc.succAbove k))) := by
      intro i
      have hrev : revProdFin (fun k : Fin (r + 1) ↦ psiStar (R := R) (n (i.castSucc.succAbove k))) =
          psiStar (n (Fin.last (r + 1))) *
            revProdFin (fun k : Fin r ↦ psiStar (n (i.succAbove k).castSucc)) := by
        rw [revProdFin_succ_last, castSucc_succAbove_last]
        congr 1
        simp_rw [castSucc_succAbove_castSucc]
      have hpow : (-1 : R) ^ (r + 1 + (i.castSucc : ℕ)) = -((-1 : R) ^ (r + (i : ℕ))) := by
        have hadd : r + 1 + (i.castSucc : ℕ) = (r + (i : ℕ)) + 1 := by simp; omega
        rw [hadd, pow_succ]
        ring
      rw [hrev, hpow, neg_mul, neg_smul, Algebra.mul_smul_comm]
    have hrem :
        -(psiStar (R := R) (n (Fin.last (r + 1))) *
            ((-1 : R) ^ (r + 1) •
              (revProdFin (fun j : Fin (r + 1) ↦ psiStar (n j.castSucc)) * psi a))) =
          (-1 : R) ^ (r + 2) •
            (psiStar (n (Fin.last (r + 1))) *
              revProdFin (fun j : Fin (r + 1) ↦ psiStar (n j.castSucc)) * psi a) := by
      rw [Algebra.mul_smul_comm, ← neg_smul, ← mul_assoc]
      congr 1
      have hpow : (-1 : R) ^ (r + 2) = -((-1 : R) ^ (r + 1)) := by
        rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ]
        ring
      rw [hpow]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [← hlast_term]
    simp_rw [← hcast_term]
    rw [Finset.sum_neg_distrib, ← hrem]
    abel

/-- Charged free-fermion Wick's theorem in the standard vacuum `|0⟩`:
`⟨0| (ψ_{m_0} ⋯ ψ_{m_{r-1}}) (ψ*_{n_{r-1}} ⋯ ψ*_{n_0}) |0⟩ = det_{i, j} ⟨0| ψ_{m_i} ψ*_{n_j} |0⟩`.
-/
theorem wick_vev0 (r : ℕ) (m n : Fin r → ℤ) :
    vev0 (R := R) (prodFin (fun i ↦ psi (m i)) * revProdFin (fun j ↦ psiStar (n j))) =
      (Matrix.of fun i j : Fin r ↦ vev0 (R := R) (psi (m i) * psiStar (n j))).det := by
  induction r with
  | zero => simp
  | succ r ih =>
    set M : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
      Matrix.of fun i j ↦ vev0 (R := R) (psi (m i) * psiStar (n j))
    by_cases hm : 0 ≤ m (Fin.last r)
    · have hlhs :
          vev0 (R := R) (prodFin (fun i ↦ psi (m i)) * revProdFin (fun j ↦ psiStar (n j))) = 0 := by
        rw [prodFin_succ_last, prodFin_psi_mul_psi, Algebra.smul_mul_assoc, mul_assoc,
          vev0_smul, vev0_psi_mul_of_nonneg _ hm, mul_zero]
      have hrhs : M.det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun j ↦ vev0_psi_mul_of_nonneg _ hm
      rw [hlhs, hrhs]
    · have hm' : m (Fin.last r) < 0 := lt_of_not_ge hm
      rw [prodFin_succ_last, mul_assoc, psi_mul_revProdFin_psiStar, mul_add, Finset.mul_sum,
        vev0_add]
      have hrem :
          vev0 (R := R)
              (prodFin (fun i : Fin r ↦ psi (m i.castSucc)) *
                ((-1 : R) ^ (r + 1) •
                  (revProdFin (fun j : Fin (r + 1) ↦ psiStar (n j)) * psi (m (Fin.last r))))) =
            0 := by
        rw [Algebra.mul_smul_comm, ← mul_assoc, vev0_smul, vev0_mul_psi_of_neg _ hm', mul_zero]
      rw [hrem, add_zero, ← vev0Linear_apply, map_sum, M.det_succ_row (Fin.last r)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vev0Linear_apply, Algebra.mul_smul_comm, vev0_smul,
        ih (fun i ↦ m i.castSucc) (fun k ↦ n (j.succAbove k))]
      have hentry : M (Fin.last r) j = if m (Fin.last r) = n j then 1 else 0 := by
        simp [M, vev0_psi_psiStar, hm']
      rw [Fin.val_last, Fin.succAbove_last, hentry]
      rfl

/-- Dual-ordered charged free-fermion Wick's theorem in the standard vacuum `|0⟩`:
`⟨0| (ψ*_{b_{r-1}} ⋯ ψ*_{b_0}) (ψ_{a_0} ⋯ ψ_{a_{r-1}}) |0⟩ = det_{i, j} ⟨0| ψ*_{b_j} ψ_{a_i} |0⟩`.
-/
theorem wick_vev0_dual (r : ℕ) (a b : Fin r → ℤ) :
    vev0 (R := R) (revProdFin (fun j ↦ psiStar (b j)) * prodFin (fun i ↦ psi (a i))) =
      (Matrix.of fun i j : Fin r ↦ vev0 (R := R) (psiStar (b j) * psi (a i))).det := by
  rw [← vev0_conjEquiv (revProdFin (fun j ↦ psiStar (R := R) (b j)) *
    prodFin (fun i ↦ psi (a i)))]
  simp only [map_mul, map_revProdFin, map_prodFin, conjEquiv_psiStar, conjEquiv_psi]
  rw [revProdFin_eq_prodFin_rev,
    prodFin_eq_revProdFin_rev (fun i ↦ psiStar (R := R) (-1 - a i)), wick_vev0]
  set N : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j : Fin r ↦ vev0 (R := R) (psiStar (b j) * psi (a i))
  have hmat :
      (Matrix.of fun j i : Fin r ↦
          vev0 (R := R) (psi (-1 - b j.rev) * psiStar (-1 - a i.rev))) =
        Matrix.reindex Fin.revPerm Fin.revPerm N.transpose := by
    ext j i
    simp only [Matrix.of_apply, Matrix.reindex_apply, Fin.revPerm_symm, Matrix.submatrix_apply,
      Fin.revPerm_apply, Matrix.transpose_apply, N]
    rw [← vev0_conjEquiv (psiStar (R := R) (b j.rev) * psi (a i.rev))]
    simp [conjEquiv_psiStar, conjEquiv_psi]
  rw [hmat, Matrix.det_reindex_self, Matrix.det_transpose]

/-- Explicit `2 × 2` check of `wick_vev0` on `(-2, -1)` with matching order: VEV equals `1`. -/
theorem wick_vev0_two_id :
    vev0 (R := R)
      (prodFin (fun i : Fin 2 ↦ psi (if i = 0 then -2 else -1)) *
        revProdFin (fun j : Fin 2 ↦ psiStar (if j = 0 then -2 else -1))) = 1 := by
  rw [wick_vev0, Matrix.det_fin_two]
  simp [vev0_psi_psiStar]

/-- Explicit `2 × 2` check of `wick_vev0` on `(-2, -1)` with swapped columns: VEV equals `-1`. -/
theorem wick_vev0_two_swap :
    vev0 (R := R)
      (prodFin (fun i : Fin 2 ↦ psi (if i = 0 then -2 else -1)) *
        revProdFin (fun j : Fin 2 ↦ psiStar (if j = 0 then -1 else -2))) = -1 := by
  rw [wick_vev0, Matrix.det_fin_two]
  simp [vev0_psi_psiStar]

/-- Charged free-fermion Wick's theorem in the charge-`s` shifted vacuum `|s⟩`:
`⟨s| (ψ_{m_0} ⋯ ψ_{m_{r-1}}) (ψ*_{n_{r-1}} ⋯ ψ*_{n_0}) |s⟩ = det_{i, j} ⟨s| ψ_{m_i} ψ*_{n_j} |s⟩`.
-/
theorem wick_shifted (s : ℤ) (r : ℕ) (m n : Fin r → ℤ) :
    vev (shiftedDualVacuum R s)
        ((prodFin (fun i ↦ psi (R := R) (m i)) * revProdFin (fun j ↦ psiStar (R := R) (n j))) •
          shiftedVacuum s) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          ((psi (R := R) (m i) * psiStar (R := R) (n j)) • shiftedVacuum s)).det := by
  rw [vev_shifted_eq_vev0_shiftEquiv]
  simp only [map_mul, map_prodFin, map_revProdFin, shiftEquiv_psi, shiftEquiv_psiStar]
  rw [wick_vev0]
  congr 1
  ext i j
  simp [vev_shifted_eq_vev0_shiftEquiv, shiftEquiv_psi, shiftEquiv_psiStar]

/-- Dual-ordered charged free-fermion Wick's theorem in the charge-`s` shifted vacuum `|s⟩`:
`⟨s| (ψ*_{b_{r-1}} ⋯ ψ*_{b_0}) (ψ_{a_0} ⋯ ψ_{a_{r-1}}) |s⟩ = det_{i, j} ⟨s| ψ*_{b_j} ψ_{a_i} |s⟩`.
-/
theorem wick_shifted_dual (s : ℤ) (r : ℕ) (a b : Fin r → ℤ) :
    vev (shiftedDualVacuum R s)
        ((revProdFin (fun j ↦ psiStar (R := R) (b j)) * prodFin (fun i ↦ psi (R := R) (a i))) •
          shiftedVacuum s) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          ((psiStar (R := R) (b j) * psi (R := R) (a i)) • shiftedVacuum s)).det := by
  rw [vev_shifted_eq_vev0_shiftEquiv]
  simp only [map_mul, map_revProdFin, map_prodFin, shiftEquiv_psiStar, shiftEquiv_psi]
  rw [wick_vev0_dual]
  congr 1
  ext i j
  simp [vev_shifted_eq_vev0_shiftEquiv, shiftEquiv_psiStar, shiftEquiv_psi]

private theorem det_sum_mul_sum (r : ℕ) (S T : Finset ℤ)
    (a b : Fin r → ℤ → R) (c : ℤ → ℤ → R) :
    (Matrix.of fun i j : Fin r ↦
        ∑ p ∈ S, ∑ q ∈ T, a i p * b j q * c p q).det =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ S),
        ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T),
          (∏ i, a i (p i)) * (∏ j, b j (q j)) *
            (Matrix.of fun i j : Fin r ↦ c (p i) (q j)).det := by
  rw [Matrix.det_apply']
  have hexpand : ∀ σ : Equiv.Perm (Fin r),
      (∏ i : Fin r, ∑ p ∈ S, ∑ q ∈ T, a (σ i) p * b i q * c p q) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin r ↦ S),
          ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T),
            (∏ i, a i (p i)) * (∏ j, b j (q j)) * ∏ i, c (p (σ i)) (q i) := by
    intro σ
    rw [Finset.prod_univ_sum]
    have hinner : ∀ p' : Fin r → ℤ,
        (∏ i : Fin r, ∑ q ∈ T, a (σ i) (p' i) * b i q * c (p' i) q) =
          ∑ q ∈ Fintype.piFinset (fun _ : Fin r ↦ T),
            ∏ i : Fin r, a (σ i) (p' i) * b i (q i) * c (p' i) (q i) := by
      intro p'
      rw [Finset.prod_univ_sum]
    simp_rw [hinner]
    let e : (Fin r → ℤ) ≃ (Fin r → ℤ) :=
      { toFun := fun p' i ↦ p' (σ⁻¹ i)
        invFun := fun p i ↦ p (σ i)
        left_inv := fun p' ↦ by ext i; simp
        right_inv := fun p ↦ by ext i; simp }
    refine Finset.sum_equiv e (fun p' ↦ ?_) (fun p' _ ↦ ?_)
    · simp only [Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
      exact ⟨fun h i ↦ h (σ⁻¹ i), fun h i ↦ by simpa using h (σ i)⟩
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [e, Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · congr 1
        simpa using Equiv.prod_comp σ (fun k ↦ a k (p' (σ⁻¹ k)))
      · congr 1
        ext x
        simp
  simp_rw [Matrix.of_apply, hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply]
  ring

/-- Multilinear finite-sum extension of `wick_vev0` for linear combinations
`P i = ∑ p ∈ S, a i p • ψ_p` and `Q j = ∑ q ∈ T, b j q • ψ*_q`. -/
theorem wick_vev0_sum (r : ℕ) (S T : Finset ℤ) (a b : Fin r → ℤ → R) :
    vev0 (R := R)
        (prodFin (fun i ↦ ∑ p ∈ S, a i p • psi p) *
          revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStar q)) =
      (Matrix.of fun i j : Fin r ↦
        vev0 (R := R) ((∑ p ∈ S, a i p • psi p) * (∑ q ∈ T, b j q • psiStar q))).det := by
  have hentry : ∀ i j : Fin r,
      vev0 (R := R) ((∑ p ∈ S, a i p • psi p) * (∑ q ∈ T, b j q • psiStar q)) =
        ∑ p ∈ S, ∑ q ∈ T, a i p * b j q * vev0 (R := R) (psi p * psiStar q) := by
    intro i j
    rw [Finset.sum_mul, ← vev0Linear_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, vev0Linear_apply, vev0_smul]
  simp_rw [hentry]
  rw [det_sum_mul_sum, prodFin_sum (fun _ ↦ S), revProdFin_sum (fun _ ↦ T), Finset.sum_mul,
    ← vev0Linear_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [prodFin_smul, revProdFin_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    vev0Linear_apply, vev0_smul, wick_vev0]

/-- Multilinear finite-sum extension of `wick_vev0_dual` for linear combinations
`P i = ∑ p ∈ S, a i p • ψ_p` and `Q j = ∑ q ∈ T, b j q • ψ*_q`. -/
theorem wick_vev0_dual_sum (r : ℕ) (S T : Finset ℤ) (a b : Fin r → ℤ → R) :
    vev0 (R := R)
        (revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStar q) *
          prodFin (fun i ↦ ∑ p ∈ S, a i p • psi p)) =
      (Matrix.of fun i j : Fin r ↦
        vev0 (R := R) ((∑ q ∈ T, b j q • psiStar q) * (∑ p ∈ S, a i p • psi p))).det := by
  have hentry : ∀ i j : Fin r,
      vev0 (R := R) ((∑ q ∈ T, b j q • psiStar q) * (∑ p ∈ S, a i p • psi p)) =
        ∑ p ∈ S, ∑ q ∈ T, a i p * b j q * vev0 (R := R) (psiStar q * psi p) := by
    intro i j
    rw [Finset.mul_sum, ← vev0Linear_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, vev0Linear_apply, vev0_smul]
    ring
  simp_rw [hentry]
  rw [det_sum_mul_sum, revProdFin_sum (fun _ ↦ T), prodFin_sum (fun _ ↦ S), Finset.mul_sum,
    ← vev0Linear_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [revProdFin_smul, prodFin_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    vev0Linear_apply, vev0_smul, wick_vev0_dual]
  ring

/-- Multilinear finite-sum extension of `wick_shifted` in the charge-`s` shifted vacuum `|s⟩`. -/
theorem wick_shifted_sum (s : ℤ) (r : ℕ) (S T : Finset ℤ) (a b : Fin r → ℤ → R) :
    vev (shiftedDualVacuum R s)
        ((prodFin (fun i ↦ ∑ p ∈ S, a i p • psi (R := R) p) *
          revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStar (R := R) q)) • shiftedVacuum s) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          (((∑ p ∈ S, a i p • psi (R := R) p) *
            (∑ q ∈ T, b j q • psiStar (R := R) q)) • shiftedVacuum s)).det := by
  let φ : FreeFermionAlgebra R →ₗ[R] R :=
    { toFun := fun X ↦ vev (shiftedDualVacuum R s) (X • shiftedVacuum s)
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by simp [smul_assoc] }
  have hentry : ∀ i j : Fin r,
      φ ((∑ p ∈ S, a i p • psi p) * (∑ q ∈ T, b j q • psiStar q)) =
        ∑ p ∈ S, ∑ q ∈ T, a i p * b j q * φ (psi p * psiStar q) := by
    intro i j
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul, smul_eq_mul]
  change φ _ = (Matrix.of fun i j : Fin r ↦ φ _).det
  simp_rw [hentry]
  rw [det_sum_mul_sum, prodFin_sum (fun _ ↦ S), revProdFin_sum (fun _ ↦ T), Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [prodFin_smul, revProdFin_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul]
  exact congr_arg (((∏ i, a i (p i)) * (∏ j, b j (q j))) * ·) (wick_shifted s r p q)

/-- Multilinear finite-sum extension of `wick_shifted_dual` in the charge-`s` shifted vacuum `|s⟩`
for `P i = ∑ p ∈ S, a i p • ψ_p` and `Q j = ∑ q ∈ T, b j q • ψ*_q`. -/
theorem wick_shifted_dual_sum (s : ℤ) (r : ℕ) (S T : Finset ℤ) (a b : Fin r → ℤ → R) :
    vev (shiftedDualVacuum R s)
        ((revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStar (R := R) q) *
          prodFin (fun i ↦ ∑ p ∈ S, a i p • psi (R := R) p)) • shiftedVacuum s) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          (((∑ q ∈ T, b j q • psiStar (R := R) q) *
            (∑ p ∈ S, a i p • psi (R := R) p)) • shiftedVacuum s)).det := by
  let φ : FreeFermionAlgebra R →ₗ[R] R :=
    { toFun := fun X ↦ vev (shiftedDualVacuum R s) (X • shiftedVacuum s)
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by simp [smul_assoc] }
  have hentry : ∀ i j : Fin r,
      φ ((∑ q ∈ T, b j q • psiStar q) * (∑ p ∈ S, a i p • psi p)) =
        ∑ p ∈ S, ∑ q ∈ T, a i p * b j q * φ (psiStar q * psi p) := by
    intro i j
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul, smul_eq_mul]
    ring
  change φ _ = (Matrix.of fun i j : Fin r ↦ φ _).det
  simp_rw [hentry]
  rw [det_sum_mul_sum, revProdFin_sum (fun _ ↦ T), prodFin_sum (fun _ ↦ S), Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [revProdFin_smul, prodFin_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul, mul_comm (∏ j, b j (q j)) (∏ i, a i (p i))]
  exact congr_arg (((∏ i, a i (p i)) * (∏ j, b j (q j))) * ·) (wick_shifted_dual s r p q)

/-- Endomorphism-level Wick's theorem on `FockSpace R` for `(ψ, ψ*)` in the shifted vacuum
`|s⟩`. -/
theorem wick_shifted_end (s : ℤ) (r : ℕ) (m n : Fin r → ℤ) :
    vev (shiftedDualVacuum R s)
        ((prodFin (fun i ↦ psiEnd (R := R) (m i)) *
          revProdFin (fun j ↦ psiStarEnd (R := R) (n j))) (shiftedVacuum s)) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          ((psiEnd (R := R) (m i) * psiStarEnd (R := R) (n j)) (shiftedVacuum s))).det := by
  have hlhs :
      prodFin (fun i ↦ psiEnd (R := R) (m i)) * revProdFin (fun j ↦ psiStarEnd (R := R) (n j)) =
        fockRep R (prodFin (fun i ↦ psi (m i)) * revProdFin (fun j ↦ psiStar (n j))) := by
    simp [map_prodFin, map_revProdFin]
  rw [hlhs, ← smul_fock_def, wick_shifted]
  congr 1
  ext i j
  simp [smul_fock_def]

/-- Endomorphism-level dual Wick's theorem on `FockSpace R` for `(ψ*, ψ)` in the shifted vacuum
`|s⟩`. -/
theorem wick_shifted_dual_end (s : ℤ) (r : ℕ) (a b : Fin r → ℤ) :
    vev (shiftedDualVacuum R s)
        ((revProdFin (fun j ↦ psiStarEnd (R := R) (b j)) *
          prodFin (fun i ↦ psiEnd (R := R) (a i))) (shiftedVacuum s)) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          ((psiStarEnd (R := R) (b j) * psiEnd (R := R) (a i)) (shiftedVacuum s))).det := by
  have hlhs :
      revProdFin (fun j ↦ psiStarEnd (R := R) (b j)) * prodFin (fun i ↦ psiEnd (R := R) (a i)) =
        fockRep R (revProdFin (fun j ↦ psiStar (b j)) * prodFin (fun i ↦ psi (a i))) := by
    simp [map_revProdFin, map_prodFin]
  rw [hlhs, ← smul_fock_def, wick_shifted_dual]
  congr 1
  ext i j
  simp [smul_fock_def]

/-- Endomorphism-level multilinear Wick's theorem on `FockSpace R` for finite sums
`P_end i = ∑ p ∈ S, a i p • psiEnd p` and `Q_end j = ∑ q ∈ T, b j q • psiStarEnd q`. -/
theorem wick_shifted_end_sum (s : ℤ) (r : ℕ) (S T : Finset ℤ) (a b : Fin r → ℤ → R) :
    vev (shiftedDualVacuum R s)
        ((prodFin (fun i ↦ ∑ p ∈ S, a i p • psiEnd (R := R) p) *
          revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStarEnd (R := R) q)) (shiftedVacuum s)) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          (((∑ p ∈ S, a i p • psiEnd (R := R) p) *
            (∑ q ∈ T, b j q • psiStarEnd (R := R) q)) (shiftedVacuum s))).det := by
  have hlhs :
      prodFin (fun i ↦ ∑ p ∈ S, a i p • psiEnd (R := R) p) *
          revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStarEnd (R := R) q) =
        fockRep R
          (prodFin (fun i ↦ ∑ p ∈ S, a i p • psi p) *
            revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStar q)) := by
    simp [map_prodFin, map_revProdFin, map_sum]
  rw [hlhs, ← smul_fock_def, wick_shifted_sum]
  congr 1
  ext i j
  simp [smul_fock_def, map_sum]

/-- Endomorphism-level multilinear dual Wick's theorem on `FockSpace R` for finite sums
`P_end i = ∑ p ∈ S, a i p • psiEnd p` and `Q_end j = ∑ q ∈ T, b j q • psiStarEnd q`. -/
theorem wick_shifted_dual_end_sum (s : ℤ) (r : ℕ) (S T : Finset ℤ) (a b : Fin r → ℤ → R) :
    vev (shiftedDualVacuum R s)
        ((revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStarEnd (R := R) q) *
          prodFin (fun i ↦ ∑ p ∈ S, a i p • psiEnd (R := R) p)) (shiftedVacuum s)) =
      (Matrix.of fun i j : Fin r ↦
        vev (shiftedDualVacuum R s)
          (((∑ q ∈ T, b j q • psiStarEnd (R := R) q) *
            (∑ p ∈ S, a i p • psiEnd (R := R) p)) (shiftedVacuum s))).det := by
  have hlhs :
      revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStarEnd (R := R) q) *
          prodFin (fun i ↦ ∑ p ∈ S, a i p • psiEnd (R := R) p) =
        fockRep R
          (revProdFin (fun j ↦ ∑ q ∈ T, b j q • psiStar q) *
            prodFin (fun i ↦ ∑ p ∈ S, a i p • psi p)) := by
    simp [map_revProdFin, map_prodFin, map_sum]
  rw [hlhs, ← smul_fock_def, wick_shifted_dual_sum]
  congr 1
  ext i j
  simp [smul_fock_def, map_sum]

end WickTheorem

/-! ### Shifted two-point evaluations and formal Laurent generating series -/

section ShiftedTwoPoint

variable {R : Type*} [CommRing R]

/-- Shifted two-point vacuum expectation value `⟨s| ψ*_q ψ_p |s⟩ = δ_{q, p} 1_{s ≤ p}`. -/
theorem vev_shifted_psiStar_psi (s p q : ℤ) :
    vev (shiftedDualVacuum R s) ((psiStar (R := R) q * psi p) • shiftedVacuum s) =
      if q = p ∧ s ≤ p then 1 else 0 := by
  rw [vev_shifted_eq_vev0_shiftEquiv, map_mul, shiftEquiv_psiStar, shiftEquiv_psi,
    vev0_psiStar_psi]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; exact ⟨by omega, by omega⟩
  · exfalso; apply h1; exact ⟨by omega, by omega⟩
  · rfl

/-- Shifted two-point vacuum expectation value `⟨s| ψ_p ψ*_q |s⟩ = δ_{p, q} 1_{p < s}`. -/
theorem vev_shifted_psi_psiStar (s p q : ℤ) :
    vev (shiftedDualVacuum R s) ((psi (R := R) p * psiStar q) • shiftedVacuum s) =
      if p = q ∧ p < s then 1 else 0 := by
  rw [vev_shifted_eq_vev0_shiftEquiv, map_mul, shiftEquiv_psi, shiftEquiv_psiStar,
    vev0_psi_psiStar]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; exact ⟨by omega, by omega⟩
  · exfalso; apply h1; exact ⟨by omega, by omega⟩
  · rfl

/-- Endomorphism-level shifted two-point evaluation
`⟨s| (ψ*_q ψ_p) |s⟩ = δ_{q, p} 1_{s ≤ p}`. -/
theorem vev_shifted_psiStarEnd_psiEnd (s p q : ℤ) :
    vev (shiftedDualVacuum R s) ((psiStarEnd (R := R) q * psiEnd (R := R) p) (shiftedVacuum s)) =
      if q = p ∧ s ≤ p then 1 else 0 := by
  have hrep : psiStarEnd (R := R) q * psiEnd p = fockRep R (psiStar q * psi p) := by simp
  rw [hrep, ← smul_fock_def, vev_shifted_psiStar_psi]

/-- Endomorphism-level shifted two-point evaluation
`⟨s| (ψ_p ψ*_q) |s⟩ = δ_{p, q} 1_{p < s}`. -/
theorem vev_shifted_psiEnd_psiStarEnd (s p q : ℤ) :
    vev (shiftedDualVacuum R s) ((psiEnd (R := R) p * psiStarEnd (R := R) q) (shiftedVacuum s)) =
      if p = q ∧ p < s then 1 else 0 := by
  have hrep : psiEnd (R := R) p * psiStarEnd q = fockRep R (psi p * psiStar q) := by simp
  rw [hrep, ← smul_fock_def, vev_shifted_psi_psiStar]

/-- For fixed `r, p : ℤ`, the inner `w`-support of `q ↦ ⟨-r| ψ*_q ψ_p |-r⟩` is bounded below. -/
theorem shiftedTwoPoint_bddBelow_inner (r p : ℤ) :
    BddBelow
      (Function.support fun q : ℤ ↦
        vev (shiftedDualVacuum R (-r)) ((psiStar (R := R) q * psi p) • shiftedVacuum (-r))) := by
  refine ⟨p, fun q hq ↦ ?_⟩
  rw [Function.mem_support, vev_shifted_psiStar_psi] at hq
  split_ifs at hq with h
  · omega
  · exact (hq rfl).elim

/-- For fixed `r : ℤ`, the outer `z`-support of the shifted two-point Laurent family is bounded
below by `-r`. -/
theorem shiftedTwoPoint_bddBelow_outer (r : ℤ) :
    BddBelow
      (Function.support fun p : ℤ ↦
        (HahnSeries.ofSuppBddBelow
          (fun q : ℤ ↦
            vev (shiftedDualVacuum R (-r))
              ((psiStar (R := R) q * psi p) • shiftedVacuum (-r)))
          (shiftedTwoPoint_bddBelow_inner (R := R) r p) : LaurentSeries R)) := by
  refine ⟨-r, fun p hp ↦ ?_⟩
  rw [Function.mem_support] at hp
  by_contra hlt
  apply hp
  ext q
  simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_zero, vev_shifted_psiStar_psi]
  split_ifs with h
  · exact (hlt h.2).elim
  · rfl

variable (R)

/-- Formal two-variable Laurent generating series in `LaurentSeries (LaurentSeries R)` (outer
indeterminate `z`, inner indeterminate `w`) for the shifted two-point correlator at charge `-r`,
whose `[z^p][w^q]` coefficient is `⟨-r| ψ*_q ψ_p |-r⟩`. -/
def shiftedTwoPointSeries (r : ℤ) : LaurentSeries (LaurentSeries R) :=
  HahnSeries.ofSuppBddBelow
    (fun p : ℤ ↦
      HahnSeries.ofSuppBddBelow
        (fun q : ℤ ↦
          vev (shiftedDualVacuum R (-r)) ((psiStar (R := R) q * psi p) • shiftedVacuum (-r)))
        (shiftedTwoPoint_bddBelow_inner (R := R) r p))
    (shiftedTwoPoint_bddBelow_outer (R := R) r)

/-- Definitional equality for `FreeFermion.shiftedTwoPointSeries`. -/
theorem shiftedTwoPointSeries_def (r : ℤ) :
    shiftedTwoPointSeries R r =
      HahnSeries.ofSuppBddBelow
        (fun p : ℤ ↦
          HahnSeries.ofSuppBddBelow
            (fun q : ℤ ↦
              vev (shiftedDualVacuum R (-r))
                ((psiStar (R := R) q * psi p) • shiftedVacuum (-r)))
            (shiftedTwoPoint_bddBelow_inner (R := R) r p))
        (shiftedTwoPoint_bddBelow_outer (R := R) r) := by rfl

/-- The `[z^p][w^q]` coefficient of `shiftedTwoPointSeries R r` is `⟨-r| ψ*_q ψ_p |-r⟩`. -/
@[simp]
theorem shiftedTwoPointSeries_coeff_coeff (r p q : ℤ) :
    ((shiftedTwoPointSeries R r).coeff p).coeff q =
      vev (shiftedDualVacuum R (-r)) ((psiStar (R := R) q * psi p) • shiftedVacuum (-r)) := by
  simp [shiftedTwoPointSeries]

/-- Closed form for the `[z^p]` coefficient of `shiftedTwoPointSeries R r` in `LaurentSeries R`:
`w^p` for `-r ≤ p`, and `0` otherwise. -/
theorem shiftedTwoPointSeries_coeff (r p : ℤ) :
    (shiftedTwoPointSeries R r).coeff p =
      if -r ≤ p then HahnSeries.single p (1 : R) else 0 := by
  ext q
  rw [shiftedTwoPointSeries_coeff_coeff, vev_shifted_psiStar_psi]
  by_cases hp : -r ≤ p
  · simp only [hp, ↓reduceIte, and_true, HahnSeries.coeff_single]
    split_ifs <;> rfl
  · simp only [hp, ↓reduceIte, and_false, HahnSeries.coeff_zero]

/-- Formal Laurent generating-series identity
`(1 - z w) * shiftedTwoPointSeries R r = z^{-r} w^{-r}` written with
`z w = HahnSeries.single 1 (HahnSeries.single 1 1)`. -/
theorem one_sub_single_mul_shiftedTwoPointSeries (r : ℤ) :
    (1 - HahnSeries.single (1 : ℤ) (HahnSeries.single (1 : ℤ) (1 : R))) *
        shiftedTwoPointSeries R r =
      HahnSeries.single (-r) (HahnSeries.single (-r) (1 : R)) := by
  ext p
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
    shiftedTwoPointSeries_coeff, shiftedTwoPointSeries_coeff]
  by_cases hp_lt : p < -r
  · have h1 : ¬(-r ≤ p) := by omega
    have h2 : ¬(-r ≤ p - 1) := by omega
    have hne : p ≠ -r := by omega
    simp [h1, h2, HahnSeries.coeff_single_of_ne hne]
  · rcases eq_or_ne p (-r) with rfl | hp_eq
    · have h2 : ¬(-r ≤ -r - 1) := by omega
      simp [h2]
    · have h1 : -r ≤ p := by omega
      have h2 : -r ≤ p - 1 := by omega
      have hadd : (1 : ℤ) + (p - 1) = p := by omega
      simp [h1, h2, hadd, HahnSeries.coeff_single_of_ne hp_eq]

/-- Formal Laurent generating-series identity
`(1 - z * w) * shiftedTwoPointSeries R r = z^{-r} * w^{-r}` in `LaurentSeries (LaurentSeries R)`,
where `z = HahnSeries.single 1 1` and `w = HahnSeries.C (HahnSeries.single 1 1)`. -/
theorem one_sub_mul_shiftedTwoPointSeries (r : ℤ) :
    (1 - HahnSeries.single (1 : ℤ) (1 : LaurentSeries R) *
          HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : R))) *
        shiftedTwoPointSeries R r =
      HahnSeries.single (-r) (1 : LaurentSeries R) *
        HahnSeries.C (HahnSeries.single (-r) (1 : R)) := by
  have hzw :
      HahnSeries.single (1 : ℤ) (1 : LaurentSeries R) *
          HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : R)) =
        HahnSeries.single (1 : ℤ) (HahnSeries.single (1 : ℤ) (1 : R)) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  have hrhs :
      HahnSeries.single (-r) (1 : LaurentSeries R) *
          HahnSeries.C (HahnSeries.single (-r) (1 : R)) =
        HahnSeries.single (-r) (HahnSeries.single (-r) (1 : R)) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  rw [hzw, hrhs, one_sub_single_mul_shiftedTwoPointSeries]

/-- At charge `0`, `(1 - z * w) * shiftedTwoPointSeries R 0 = 1` in
`LaurentSeries (LaurentSeries R)`. -/
theorem one_sub_mul_shiftedTwoPointSeries_zero :
    (1 - HahnSeries.single (1 : ℤ) (1 : LaurentSeries R) *
          HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : R))) *
        shiftedTwoPointSeries R 0 = 1 := by
  simpa [HahnSeries.C_apply] using one_sub_mul_shiftedTwoPointSeries R 0

/-- Commuted inverse identity `shiftedTwoPointSeries R 0 * (1 - z * w) = 1` in
`LaurentSeries (LaurentSeries R)`. -/
theorem shiftedTwoPointSeries_mul_one_sub_zero :
    shiftedTwoPointSeries R 0 *
        (1 - HahnSeries.single (1 : ℤ) (1 : LaurentSeries R) *
          HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : R))) = 1 := by
  rw [mul_comm, one_sub_mul_shiftedTwoPointSeries_zero]

/-- Factorization `shiftedTwoPointSeries R r = (z^{-r} * w^{-r}) * shiftedTwoPointSeries R 0`,
expressing `⟨-r| ψ*(w) ψ(z) |-r⟩ = z^{-r} w^{-r} (1 - z w)⁻¹` in `LaurentSeries (LaurentSeries R)`.
-/
theorem shiftedTwoPointSeries_eq_mul_zero (r : ℤ) :
    shiftedTwoPointSeries R r =
      (HahnSeries.single (-r) (1 : LaurentSeries R) *
          HahnSeries.C (HahnSeries.single (-r) (1 : R))) *
        shiftedTwoPointSeries R 0 := by
  calc
    shiftedTwoPointSeries R r
        = shiftedTwoPointSeries R r * 1 := (mul_one _).symm
    _ = shiftedTwoPointSeries R r *
          ((1 - HahnSeries.single (1 : ℤ) (1 : LaurentSeries R) *
              HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : R))) *
            shiftedTwoPointSeries R 0) := by
          rw [one_sub_mul_shiftedTwoPointSeries_zero]
    _ = ((1 - HahnSeries.single (1 : ℤ) (1 : LaurentSeries R) *
            HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : R))) *
          shiftedTwoPointSeries R r) * shiftedTwoPointSeries R 0 := by
          ring
    _ = (HahnSeries.single (-r) (1 : LaurentSeries R) *
            HahnSeries.C (HahnSeries.single (-r) (1 : R))) *
          shiftedTwoPointSeries R 0 := by
          rw [one_sub_mul_shiftedTwoPointSeries]

end ShiftedTwoPoint

end FreeFermion
