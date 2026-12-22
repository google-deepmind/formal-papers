/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Sign-Diagonal Rigidity of Symmetric Matrices with Equal Principal Minors

For symmetric matrices `A, B : Matrix ι ι R` indexed by a finite type `ι`, this module develops
sign-diagonal conjugation invariance of principal minors over commutative rings, the Leibniz
permutation classification and determinant difference formula on induced chordless cycles, the
Engel–Schneider–Loewy sign-diagonal rigidity theorem over arbitrary integral domains, and concrete
non-vacuity and hypothesis-sharpness witnesses. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.principalMinor_diagonal_sign_conj`, `Matrix.principalMinor_diagonal_pm_one_conj`:
  principal-minor invariance under conjugation by `diagonal ε` with `ε i ^ 2 = 1` or
  `ε i ∈ {1, -1}` over any commutative ring.
* `Matrix.diag_eq_of_principalMinor_eq`, `Matrix.IsSymm.sq_apply_eq_of_principalMinor_eq`,
  `Matrix.IsSymm.apply_eq_or_eq_neg_of_principalMinor_eq`: diagonal equality, entrywise square
  equality, and sign equality `B i j ∈ {A i j, -A i j}` for symmetric matrices sharing all
  principal minors.
* `Matrix.perm_eq_finRotate_or_symm_or_involution`, `Matrix.IsSymm.det_sub_det_induced_cycle`:
  Leibniz permutation classification on `Fin L` (`L ≥ 3`) and the determinant difference formula
  on induced chordless cycles.
* `Matrix.IsSymm.exists_diagonal_sign_conj_of_principalMinor_eq`,
  `Matrix.IsSymm.forall_principalMinor_eq_iff_exists_diagonal_sign_conj`: the
  Engel–Schneider–Loewy sign-diagonal rigidity theorem over arbitrary integral domains.
* `Matrix.symmetric_principalMinor_fin_three_int_witness`,
  `Matrix.symmetric_principalMinor_zmod_four_sharpness_witness`,
  `Matrix.principalMinor_nonsymm_fin_two_int_sharpness_witness`,
  `Matrix.principalMinor_hermitian_fin_three_complex_sharpness_witness`: non-vacuity and
  sharpness witnesses over `ℤ`, `ZMod 4`, and `ℂ`.

## References

* G. M. Engel and H. Schneider, *Matrices diagonally similar to a symmetric matrix*, Linear Algebra
  Appl. (1980), `doi:10.1016/0024-3795(80)90234-7`.
* R. Loewy, *Principal minors and diagonal similarity of matrices*, Linear Algebra Appl. (1986),
  `doi:10.1016/0024-3795(86)90015-7`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9781107325708`.
* Kate Howell, Rongwei Yang, *The Characteristic Polynomial of Projections*, arXiv:2306.12613
  (2023) (source licensed under CC BY 4.0).

## Tags

principal minor, symmetric matrix, diagonal similarity, sign rigidity, chordless cycle
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Sign-diagonal conjugation invariance and order-`1` / order-`2` entry identities -/

section SignInvariance

variable {ι R : Type*} [CommRing R]

private lemma diagonal_sign_conj_apply [Fintype ι] [DecidableEq ι] (ε : ι → R) (A : Matrix ι ι R)
    (i j : ι) :
    (diagonal ε * A * diagonal ε) i j = ε i * A i j * ε j := by
  rw [mul_diagonal, diagonal_mul]

private lemma principalMinor_singleton_eq [DecidableEq ι] (A : Matrix ι ι R) (i : ι) :
    A.principalMinor {i} = A i i := by
  rw [principalMinor_def, det_eq_elem_of_subsingleton _ ⟨i, Finset.mem_singleton_self i⟩]
  rfl

private lemma principalMinor_univ_eq [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    A.principalMinor Finset.univ = A.det := by
  rw [principalMinor_def]
  convert det_submatrix_equiv_self
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ A

/-- Conjugating a square matrix `A` by `diagonal ε` with `∀ i, ε i ^ 2 = 1` preserves every
principal minor over any commutative ring. -/
theorem principalMinor_diagonal_sign_conj [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    {ε : ι → R} (hε : ∀ i, ε i ^ 2 = 1) (S : Finset ι) :
    (diagonal ε * A * diagonal ε).principalMinor S = A.principalMinor S := by
  refine principalMinor_eq_of_diagonal_intertwining S (d := ε)
    (fun i ↦ IsUnit.isRegular ⟨⟨ε i, ε i, by rw [← sq, hε i], by rw [← sq, hε i]⟩, rfl⟩)
    (fun i j ↦ ?_)
  rw [diagonal_sign_conj_apply, mul_assoc, mul_assoc, ← sq, hε j.val, mul_one]

/-- Conjugating a square matrix `A` by a `{1, -1}`-valued diagonal matrix preserves every principal
minor over any commutative ring. -/
theorem principalMinor_diagonal_pm_one_conj [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    {ε : ι → R} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (S : Finset ι) :
    (diagonal ε * A * diagonal ε).principalMinor S = A.principalMinor S :=
  principalMinor_diagonal_sign_conj A
    (fun i ↦ by rcases hε i with h | h <;> simp [h]) S

/-- Two matrices sharing all principal minors have identical diagonal entries. -/
theorem diag_eq_of_principalMinor_eq [DecidableEq ι] {A B : Matrix ι ι R}
    (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S) (i : ι) :
    A i i = B i i := by
  simpa [principalMinor_singleton_eq] using hPM {i}

/-- Two symmetric matrices sharing all principal minors have equal squared entries everywhere. -/
theorem IsSymm.sq_apply_eq_of_principalMinor_eq [DecidableEq ι] {A B : Matrix ι ι R}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S) (i j : ι) :
    A i j ^ 2 = B i j ^ 2 := by
  have hdiag : ∀ k, A k k = B k k := diag_eq_of_principalMinor_eq hPM
  rcases eq_or_ne i j with rfl | hij
  · rw [hdiag i]
  · have hji : j ≠ i := hij.symm
    let e : Fin 2 ≃ ({i, j} : Finset ι) :=
      { toFun := fun k ↦ if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
        invFun := fun x ↦ if x.val = i then 0 else 1
        left_inv := fun k ↦ by fin_cases k <;> simp [hji]
        right_inv := fun x ↦ by
          rcases Finset.mem_insert.mp x.property with hx | hx
          · ext; simp [hx]
          · rw [Finset.mem_singleton] at hx
            ext; simp [hx, hji] }
    have hdet_pair : ∀ {M : Matrix ι ι R}, M.IsSymm →
        M.principalMinor {i, j} = M i i * M j j - M i j ^ 2 := fun hM ↦ by
      rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
      simp [e, hM.apply j i, sq]
    have h2 := hPM {i, j}
    rw [hdet_pair hA, hdet_pair hB, hdiag i, hdiag j] at h2
    linear_combination -h2

/-- Over a commutative ring with no zero divisors, two symmetric matrices sharing all principal
minors satisfy `B i j = A i j ∨ B i j = -A i j` at every entry `(i, j)`. -/
theorem IsSymm.apply_eq_or_eq_neg_of_principalMinor_eq [DecidableEq ι] [NoZeroDivisors R]
    {A B : Matrix ι ι R} (hA : A.IsSymm) (hB : B.IsSymm)
    (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S) (i j : ι) :
    B i j = A i j ∨ B i j = -A i j :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hA.sq_apply_eq_of_principalMinor_eq hB hPM i j).symm

end SignInvariance

/-! ### Induced-cycle permutation classification and determinant comparison -/

section InducedCycle

private lemma finRotate_val_eq_mod {L : ℕ} (r : Fin L) : (finRotate L r).val = (r.val + 1) % L := by
  cases L with
  | zero => exact Fin.elim0 r
  | succ n =>
    by_cases hlast : r = Fin.last n
    · subst hlast; rw [finRotate_last]; simp
    · rw [coe_finRotate_of_ne_last hlast,
        Nat.mod_eq_of_lt (by have := Fin.val_lt_last hlast; omega)]

private lemma finRotate_pow_val_eq_mod {L : ℕ} (m : ℕ) (r : Fin L) :
    (((finRotate L ^ m) r) : ℕ) = (r.val + m) % L := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt r.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_eq_mod, ih, Nat.mod_add_mod, add_assoc]

private lemma finRotate_ne_self {L : ℕ} (hL : 2 ≤ L) (r : Fin L) : finRotate L r ≠ r := by
  intro h; have hv := congrArg Fin.val h; rw [finRotate_val_eq_mod] at hv
  by_cases hlt : r.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show r.val + 1 = L by omega, Nat.mod_self] at hv; omega

private lemma finRotate_apply_finRotate_ne_self {L : ℕ} (hL : 3 ≤ L) (r : Fin L) :
    finRotate L (finRotate L r) ≠ r := by
  intro h
  have hv : (((finRotate L ^ 2) r) : ℕ) = r.val := by
    simpa [sq, Equiv.Perm.mul_apply] using congrArg Fin.val h
  rw [finRotate_pow_val_eq_mod] at hv
  by_cases hlt : r.val + 2 < L
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma finRotate_ne_symm {L : ℕ} (hL : 3 ≤ L) : finRotate L ≠ (finRotate L).symm := by
  intro h; let r₀ : Fin L := ⟨0, by omega⟩
  refine finRotate_apply_finRotate_ne_self hL r₀ ?_
  calc finRotate L (finRotate L r₀)
    _ = finRotate L ((finRotate L).symm r₀) := by rw [← h]
    _ = r₀ := (finRotate L).apply_symm_apply r₀

private lemma exists_finRotate_pow_eq {L : ℕ} (x y : Fin L) :
    ∃ m : ℕ, (finRotate L ^ m) x = y := by
  refine ⟨(y.val + L - x.val) % L, Fin.ext ?_⟩
  rw [finRotate_pow_val_eq_mod, Nat.add_mod_mod, show x.val + (y.val + L - x.val) =
    y.val + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

private lemma perm_eq_of_step_non_involution {α : Type*} {π σ : Equiv.Perm α}
    (hfix : ∀ x, π x ≠ x) (hsq : ∀ x, π (π x) ≠ x)
    (htrans : ∀ x y, ∃ m : ℕ, (π ^ m) x = y)
    (hσ : ∀ x, σ x = x ∨ σ x = π x ∨ σ x = π.symm x)
    {r₀ : α} (hr₀ : σ r₀ = π r₀) (hnon : σ (σ r₀) ≠ r₀) :
    σ = π := by
  have hind : ∀ m : ℕ,
      σ ((π ^ m) r₀) = π ((π ^ m) r₀) ∧ σ ((π ^ (m + 1)) r₀) = π ((π ^ (m + 1)) r₀) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, zero_add, pow_one]
      refine ⟨hr₀, ?_⟩
      rcases hσ (π r₀) with h1 | h2 | h3
      · exact (hfix r₀ (σ.injective (h1.trans hr₀.symm))).elim
      · exact h2
      · rw [π.symm_apply_apply] at h3
        exact (hnon (by rwa [hr₀])).elim
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      set y := (π ^ m) r₀
      have hy : σ y = π y := ih.1
      have hz : σ (π y) = π (π y) := by
        simpa [pow_succ', Equiv.Perm.mul_apply, y] using ih.2
      have hgoal : σ (π (π y)) = π (π (π y)) := by
        rcases hσ (π (π y)) with h1 | h2 | h3
        · exact (hfix (π y) (σ.injective (h1.trans hz.symm))).elim
        · exact h2
        · rw [π.symm_apply_apply] at h3
          exact (hsq y (σ.injective (h3.trans hy.symm))).elim
      simpa [pow_succ', Equiv.Perm.mul_apply, y] using hgoal
  ext x
  obtain ⟨m, rfl⟩ := htrans r₀ x
  exact (hind m).1

/-- For `L ≥ 3`, any permutation `σ` of `Fin L` satisfying
`σ r ∈ {r, finRotate L r, (finRotate L).symm r}` for all `r` is either `finRotate L`,
`(finRotate L).symm`, or an involution. -/
theorem perm_eq_finRotate_or_symm_or_involution {L : ℕ} (hL : 3 ≤ L)
    {σ : Equiv.Perm (Fin L)}
    (hσ : ∀ r : Fin L, σ r = r ∨ σ r = finRotate L r ∨ σ r = (finRotate L).symm r) :
    σ = finRotate L ∨ σ = (finRotate L).symm ∨ ∀ r : Fin L, σ (σ r) = r := by
  by_cases hinv : ∀ r : Fin L, σ (σ r) = r
  · exact Or.inr (Or.inr hinv)
  · push Not at hinv
    rcases hinv with ⟨r₀, hr₀⟩
    let τ := finRotate L
    have hfix : ∀ x : Fin L, τ x ≠ x := finRotate_ne_self (by omega)
    have hsq : ∀ x : Fin L, τ (τ x) ≠ x := finRotate_apply_finRotate_ne_self hL
    have htrans : ∀ x y : Fin L, ∃ m : ℕ, (τ ^ m) x = y := exists_finRotate_pow_eq
    rcases hσ r₀ with h0 | h1 | h2
    · rw [h0, h0] at hr₀; exact (hr₀ rfl).elim
    · exact Or.inl (perm_eq_of_step_non_involution hfix hsq htrans hσ h1 hr₀)
    · refine Or.inr (Or.inl ?_)
      have hfix' : ∀ x : Fin L, τ.symm x ≠ x := fun x hx ↦
        hfix x (by simpa using (congrArg τ hx).symm)
      have hsq' : ∀ x : Fin L, τ.symm (τ.symm x) ≠ x := fun x hx ↦
        hsq x (by simpa using (congrArg (fun z ↦ τ (τ z)) hx).symm)
      have htrans' : ∀ x y : Fin L, ∃ m : ℕ, (τ.symm ^ m) x = y := by
        intro x y
        obtain ⟨m, hm⟩ := htrans y x
        exact ⟨m, by change (τ⁻¹ ^ m) x = y; rw [inv_pow, ← hm]; exact (τ ^ m).symm_apply_apply y⟩
      have hσ' : ∀ x : Fin L, σ x = x ∨ σ x = τ.symm x ∨ σ x = τ.symm.symm x := fun x ↦ by
        rcases hσ x with hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
        · exact Or.inr (Or.inl hx)
      exact perm_eq_of_step_non_involution hfix' hsq' htrans' hσ' h2 hr₀

private lemma prod_involution_eq_of_isSymm {ι R : Type*} [CommRing R]
    {C D : Matrix ι ι R} (hC : C.IsSymm) (hD : D.IsSymm)
    (hdiag : ∀ r : ι, C r r = D r r) (hsq : ∀ r s : ι, C r s ^ 2 = D r s ^ 2)
    {σ : Equiv.Perm ι} (hinv : ∀ r : ι, σ (σ r) = r) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → (∀ r ∈ S, σ r ∈ S) →
      ∏ r ∈ S, C r (σ r) = ∏ r ∈ S, D r (σ r) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · by_cases hfix : σ x = x
      · let S' := S.erase x
        have hcard' : S'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hx
        have hS' : ∀ r ∈ S', σ r ∈ S' := fun r hr ↦
          Finset.mem_erase.mpr
            ⟨fun hσx ↦ Finset.ne_of_mem_erase hr (σ.injective (hσx.trans hfix.symm)),
             hS r (Finset.mem_of_mem_erase hr)⟩
        rw [← Finset.mul_prod_erase S _ hx, ← Finset.mul_prod_erase S _ hx, hfix, hdiag x,
          ih S'.card hcard' S' rfl hS']
      · let y := σ x
        have hy_mem : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hfix, hS x hx⟩
        let S'' := (S.erase x).erase y
        have hcard'' : S''.card < n := by
          rw [← hcard]
          exact lt_trans (Finset.card_erase_lt_of_mem hy_mem) (Finset.card_erase_lt_of_mem hx)
        have hS'' : ∀ r ∈ S'', σ r ∈ S'' := by
          intro r hr
          have hry : r ≠ y := Finset.ne_of_mem_erase hr
          have hr' : r ∈ S.erase x := Finset.mem_of_mem_erase hr
          have hrx : r ≠ x := Finset.ne_of_mem_erase hr'
          refine Finset.mem_erase.mpr ⟨fun hσy ↦ hrx (σ.injective hσy), ?_⟩
          refine Finset.mem_erase.mpr ⟨fun hσx ↦ hry ?_, hS r (Finset.mem_of_mem_erase hr')⟩
          calc r = σ (σ r) := (hinv r).symm
            _ = σ x := by rw [hσx]
        have hpair : C x (σ x) * C y (σ y) = D x (σ x) * D y (σ y) := by
          change C x y * C y (σ y) = D x y * D y (σ y)
          rw [show σ y = x from hinv x, hC.apply y x, hD.apply y x, ← sq, ← sq, hsq y x]
        rw [← Finset.mul_prod_erase S _ hx, ← Finset.mul_prod_erase (S.erase x) _ hy_mem,
          ← Finset.mul_prod_erase S _ hx, ← Finset.mul_prod_erase (S.erase x) _ hy_mem,
          ← mul_assoc, ← mul_assoc, hpair, ih S''.card hcard'' S'' rfl hS'']

/-- **Determinant difference on an induced chordless cycle**: for `L ≥ 3` and symmetric matrices
`C, D : Matrix (Fin L) (Fin L) R` over any commutative ring `R` whose off-diagonal support lies in
`{finRotate L r, (finRotate L).symm r}` and which share diagonals and entry squares,
`C.det - D.det = 2 * (Equiv.Perm.sign (finRotate L) : R) *
(∏ r, C r (finRotate L r) - ∏ r, D r (finRotate L r))`. -/
theorem IsSymm.det_sub_det_induced_cycle {L : ℕ} {R : Type*} [CommRing R] (hL : 3 ≤ L)
    {C D : Matrix (Fin L) (Fin L) R} (hC : C.IsSymm) (hD : D.IsSymm)
    (hsuppC : ∀ r s : Fin L,
      s ≠ r → s ≠ finRotate L r → s ≠ (finRotate L).symm r → C r s = 0)
    (hsuppD : ∀ r s : Fin L,
      s ≠ r → s ≠ finRotate L r → s ≠ (finRotate L).symm r → D r s = 0)
    (hdiag : ∀ r : Fin L, C r r = D r r)
    (hsq : ∀ r s : Fin L, C r s ^ 2 = D r s ^ 2) :
    C.det - D.det =
      2 * ((Equiv.Perm.sign (finRotate L) : ℤ) : R) *
        (∏ r : Fin L, C r (finRotate L r) - ∏ r : Fin L, D r (finRotate L r)) := by
  classical
  let τ : Equiv.Perm (Fin L) := finRotate L
  -- Step 1: Expand `det C` and `det D` via their transposes using symmetry.
  have hdet_symm : ∀ {M : Matrix (Fin L) (Fin L) R}, M.IsSymm →
      M.det = ∑ σ : Equiv.Perm (Fin L),
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ r : Fin L, M r (σ r) := fun hM ↦ by
    conv_lhs => rw [← hM.eq]
    rw [det_apply']; simp [transpose_apply]
  rw [hdet_symm hC, hdet_symm hD, ← Finset.sum_sub_distrib]
  -- Step 2: Restrict the Leibniz difference sum to `{τ, τ.symm}`, since off-support terms vanish
  -- and involutions cancel by diagonal equality and entrywise square equality.
  have hsub_pair :
      (∑ σ : Equiv.Perm (Fin L),
        (((Equiv.Perm.sign σ : ℤ) : R) * ∏ r : Fin L, C r (σ r) -
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ r : Fin L, D r (σ r))) =
      ∑ σ ∈ ({τ, τ.symm} : Finset (Equiv.Perm (Fin L))),
        (((Equiv.Perm.sign σ : ℤ) : R) * ∏ r : Fin L, C r (σ r) -
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ r : Fin L, D r (σ r)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnotmem ↦ ?_
    have hne1 : σ ≠ τ := fun h ↦ hnotmem (by simp [h])
    have hne2 : σ ≠ τ.symm := fun h ↦ hnotmem (by simp [h])
    by_cases hall : ∀ r : Fin L, σ r = r ∨ σ r = τ r ∨ σ r = τ.symm r
    · rcases perm_eq_finRotate_or_symm_or_involution hL hall with h | h | hinv
      · exact (hne1 h).elim
      · exact (hne2 h).elim
      · have hprod := prod_involution_eq_of_isSymm hC hD hdiag hsq hinv
          (Fintype.card (Fin L)) Finset.univ rfl (fun _ _ ↦ Finset.mem_univ _)
        rw [hprod, sub_self]
    · push Not at hall
      rcases hall with ⟨r, hr1, hr2, hr3⟩
      have hC0 : ∏ s : Fin L, C s (σ s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (hsuppC r (σ r) hr1 hr2 hr3)
      have hD0 : ∏ s : Fin L, D s (σ s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (hsuppD r (σ r) hr1 hr2 hr3)
      simp [hC0, hD0]
  -- Step 3: Combine the distinct `τ` and `τ.symm` cycle contributions.
  have hprod_symm : ∀ {M : Matrix (Fin L) (Fin L) R}, M.IsSymm →
      (∏ r : Fin L, M r (τ.symm r)) = ∏ s : Fin L, M s (τ s) := fun hM ↦ by
    rw [← Equiv.prod_comp τ]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [τ.symm_apply_apply, hM.apply (τ s) s]
  have hsign : Equiv.Perm.sign τ.symm = Equiv.Perm.sign τ := Equiv.Perm.sign_inv τ
  rw [hsub_pair, Finset.sum_pair (finRotate_ne_symm hL), hsign, hprod_symm hC, hprod_symm hD]
  ring

end InducedCycle

/-! ### Engel–Schneider–Loewy symmetric sign-diagonal rigidity theorem -/

section SignRigidity

private inductive AdjWalk {ι : Type*} (adj : ι → ι → Prop) : ι → ι → Type _
  | nil {u : ι} : AdjWalk adj u u
  | cons {u v w : ι} (h : adj u v) (p : AdjWalk adj v w) : AdjWalk adj u w

private def AdjWalk.length {ι : Type*} {adj : ι → ι → Prop} : ∀ {u w : ι}, AdjWalk adj u w → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

private def AdjWalk.append {ι : Type*} {adj : ι → ι → Prop} :
    ∀ {u v w : ι}, AdjWalk adj u v → AdjWalk adj v w → AdjWalk adj u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

private def AdjWalk.reverse {ι : Type*} {adj : ι → ι → Prop} (hsym : ∀ {x y}, adj x y → adj y x) :
    ∀ {u w : ι}, AdjWalk adj u w → AdjWalk adj w u
  | _, _, .nil => .nil
  | _, _, .cons h p => (p.reverse hsym).append (.cons (hsym h) .nil)

private def AdjWalk.weight {ι R : Type*} [CommRing R] {adj : ι → ι → Prop} (η : ι → ι → R) :
    ∀ {u w : ι}, AdjWalk adj u w → R
  | _, _, .nil => 1
  | _, _, .cons (u := u) (v := v) _ p => η u v * p.weight η

private lemma AdjWalk.weight_append {ι R : Type*} [CommRing R] {adj : ι → ι → Prop}
    (η : ι → ι → R) {u v w : ι} (p : AdjWalk adj u v) (q : AdjWalk adj v w) :
    (p.append q).weight η = p.weight η * q.weight η := by
  induction p with
  | nil => simp [AdjWalk.append, AdjWalk.weight]
  | cons _ _ ih => simp only [AdjWalk.append, AdjWalk.weight, ih, mul_assoc]

private lemma AdjWalk.weight_reverse {ι R : Type*} [CommRing R] {adj : ι → ι → Prop}
    (hsym : ∀ {x y}, adj x y → adj y x) {η : ι → ι → R} (hη : ∀ x y, η x y = η y x)
    {u w : ι} (p : AdjWalk adj u w) : (p.reverse hsym).weight η = p.weight η := by
  induction p with
  | nil => rfl
  | @cons a b _ _ _ ih =>
    simp only [AdjWalk.reverse, AdjWalk.weight_append, ih, AdjWalk.weight, mul_one, hη b a,
      mul_comm]

private lemma AdjWalk.weight_mem_pm_one {ι R : Type*} [CommRing R] {adj : ι → ι → Prop}
    {η : ι → ι → R} (hη : ∀ x y, η x y = 1 ∨ η x y = -1) {u w : ι} (p : AdjWalk adj u w) :
    p.weight η = 1 ∨ p.weight η = -1 := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b _ _ _ ih =>
    simp only [AdjWalk.weight]
    rcases hη a b with hab | hab <;> rcases ih with hp | hp <;> simp [hab, hp]

private def AdjWalk.getVert {ι : Type*} {adj : ι → ι → Prop} :
    ∀ {u w : ι}, AdjWalk adj u w → ℕ → ι
  | u, _, _, 0 => u
  | u, _, .nil, _ + 1 => u
  | _, _, .cons _ p, k + 1 => p.getVert k

private lemma AdjWalk.getVert_zero {ι : Type*} {adj : ι → ι → Prop} {u w : ι}
    (p : AdjWalk adj u w) : p.getVert 0 = u := by cases p <;> rfl

private lemma AdjWalk.getVert_length {ι : Type*} {adj : ι → ι → Prop} {u w : ι}
    (p : AdjWalk adj u w) : p.getVert p.length = w := by
  induction p with | nil => rfl | cons _ _ ih => exact ih

private lemma AdjWalk.adj_getVert {ι : Type*} {adj : ι → ι → Prop} {u w : ι}
    (p : AdjWalk adj u w) : ∀ k < p.length, adj (p.getVert k) (p.getVert (k + 1)) := by
  induction p with
  | nil => intro k hk; simp [AdjWalk.length] at hk
  | cons h p ih =>
    rintro (_ | k') hk
    · rw [AdjWalk.getVert_zero]; change adj _ (p.getVert 0); rwa [p.getVert_zero]
    · exact ih k' (Nat.lt_of_succ_lt_succ hk)

private lemma AdjWalk.weight_eq_prod_range {ι R : Type*} [CommRing R] {adj : ι → ι → Prop}
    (η : ι → ι → R) {u w : ι} (p : AdjWalk adj u w) :
    p.weight η = ∏ k ∈ Finset.range p.length, η (p.getVert k) (p.getVert (k + 1)) := by
  induction p with
  | nil => simp [AdjWalk.weight, AdjWalk.length]
  | @cons a b _ h p ih =>
    rw [AdjWalk.length, Finset.prod_range_succ', AdjWalk.weight, ih, mul_comm]; congr 1
    have h0 : (AdjWalk.cons h p).getVert 0 = a := AdjWalk.getVert_zero _
    have h1 : (AdjWalk.cons h p).getVert 1 = b := p.getVert_zero
    rw [h0, h1]

private lemma finRotate_pow_comm_apply {L : ℕ} (s : ℕ) (r : Fin L) :
    (finRotate L ^ s) (finRotate L r) = finRotate L ((finRotate L ^ s) r) := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]

private lemma prod_fin_split {L k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ L) (f : Fin L → R) :
    (∏ r : Fin L, f r) =
      (∏ t : Fin k, f ⟨t.val, by omega⟩) * ∏ t : Fin (L - k), f ⟨k + t.val, by omega⟩ := by
  let g : ℕ → R := fun i ↦ if hi : i < L then f ⟨i, hi⟩ else 1
  have hfull : (∏ i ∈ Finset.range L, g i) = ∏ r : Fin L, f r := by
    rw [← Fin.prod_univ_eq_prod_range g L]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [g, r.isLt]
  have h1 : (∏ i ∈ Finset.range k, g i) = ∏ t : Fin k, f ⟨t.val, by omega⟩ := by
    rw [← Fin.prod_univ_eq_prod_range g k]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [g, lt_of_lt_of_le t.isLt hk]
  have h2 : (∏ i ∈ Finset.range (L - k), g (k + i)) =
      ∏ t : Fin (L - k), f ⟨k + t.val, by omega⟩ := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ g (k + i)) (L - k)]
    exact Finset.prod_congr rfl fun t _ ↦ by
      have ht : k + t.val < L := by omega
      simp [g, ht]
  rw [← hfull, ← h1, ← h2, ← Finset.prod_range_add, Nat.add_sub_of_le hk]

private def rotWalk {ι : Type*} {L : ℕ} (v : Fin L → ι) (m : ℕ) (r : Fin L) : ι :=
  v ((finRotate L ^ m) r)

private lemma rotWalk_adj {ι : Type*} {adj : ι → ι → Prop} {L : ℕ} {v : Fin L → ι}
    (hv : ∀ r : Fin L, adj (v r) (v (finRotate L r))) (m : ℕ) (r : Fin L) :
    adj (rotWalk v m r) (rotWalk v m (finRotate L r)) := by
  dsimp only [rotWalk]; rw [finRotate_pow_comm_apply]; exact hv ((finRotate L ^ m) r)

private lemma rotWalk_prod {ι R : Type*} [CommRing R] {η : ι → ι → R} {L : ℕ} (v : Fin L → ι)
    (m : ℕ) :
    (∏ r : Fin L, η (rotWalk v m r) (rotWalk v m (finRotate L r))) =
      ∏ r : Fin L, η (v r) (v (finRotate L r)) := by
  dsimp only [rotWalk]; simp_rw [finRotate_pow_comm_apply]
  exact Equiv.prod_comp (finRotate L ^ m) (fun r ↦ η (v r) (v (finRotate L r)))

private lemma finRotate_pow_zero_mk {L : ℕ} (hL : 0 < L) (r : Fin L) :
    (finRotate L ^ r.val) ⟨0, hL⟩ = r := by
  apply Fin.ext; rw [finRotate_pow_val_eq_mod]; dsimp only
  rw [zero_add, Nat.mod_eq_of_lt r.isLt]

private lemma finRotate_pow_sub_mod_mk {L : ℕ} (hL : 0 < L) (r s : Fin L) :
    (finRotate L ^ r.val) ⟨(s.val + L - r.val) % L, Nat.mod_lt _ hL⟩ = s := by
  apply Fin.ext; rw [finRotate_pow_val_eq_mod]; dsimp only
  rw [Nat.mod_add_mod, show s.val + L - r.val + r.val = s.val + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

private lemma min_neg_walk_injective {ι R : Type*} [CommRing R] (h1_ne : (1 : R) ≠ -1)
    {adj : ι → ι → Prop} {η : ι → ι → R}
    {L : ℕ} (hL3 : 3 ≤ L) {v : Fin L → ι}
    (hv_adj : ∀ r : Fin L, adj (v r) (v (finRotate L r)))
    (hv_prod : (∏ r : Fin L, η (v r) (v (finRotate L r))) = -1)
    (hshort : ∀ d, 1 ≤ d → d < L → ∀ w : Fin d → ι,
      (∀ r : Fin d, adj (w r) (w (finRotate d r))) →
      (∏ r : Fin d, η (w r) (w (finRotate d r))) = 1) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  -- Step 1: Locate a repeat distance `1 ≤ k < L` and rotate `v` so `w 0 = w k`.
  let k : ℕ := (j.val + L - i.val) % L
  have hk_lt : k < L := Nat.mod_lt _ (by omega)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hdiv : (j.val + L - i.val) % L = 0 := by omega
    by_cases hji : i.val ≤ j.val
    · by_cases hij_eq : i.val = j.val
      · exact hne (Fin.ext hij_eq)
      · rw [show j.val + L - i.val = (j.val - i.val) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hdiv
        omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hdiv; omega
  let w := rotWalk v i.val
  have hw0k : w ⟨0, by omega⟩ = w ⟨k, hk_lt⟩ := by
    dsimp only [w, rotWalk]
    rw [finRotate_pow_zero_mk (by omega) i, finRotate_pow_sub_mod_mk (by omega) i j, hij]
  -- Step 2: Split `w` into closed subwalks `w₁` (length `k`) and `w₂` (length `L - k`) and
  -- contradict `-1 = 1 * 1` via minimality of `L`.
  let w₁ : Fin k → ι := fun t ↦ w ⟨t.val, by omega⟩
  let w₂ : Fin (L - k) → ι := fun t ↦ w ⟨k + t.val, by omega⟩
  have hw₁_step : ∀ t : Fin k, w₁ (finRotate k t) = w (finRotate L ⟨t.val, by omega⟩) := by
    intro t; dsimp only [w₁]
    by_cases htop : t.val + 1 < k
    · congr 1; apply Fin.ext
      rw [finRotate_val_eq_mod, finRotate_val_eq_mod]; dsimp only
      rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega)]
    · have hteq : t.val + 1 = k := by omega
      have hl : (⟨(finRotate k t).val, by omega⟩ : Fin L) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [finRotate_val_eq_mod, hteq, Nat.mod_self]
      have hr : finRotate L ⟨t.val, by omega⟩ = ⟨k, hk_lt⟩ := by
        apply Fin.ext; rw [finRotate_val_eq_mod]; dsimp only; rw [hteq, Nat.mod_eq_of_lt hk_lt]
      rw [hl, hr, hw0k]
  have hw₂_step : ∀ t : Fin (L - k),
      w₂ (finRotate (L - k) t) = w (finRotate L ⟨k + t.val, by omega⟩) := by
    intro t; dsimp only [w₂]
    by_cases htop : t.val + 1 < L - k
    · congr 1; apply Fin.ext; dsimp only
      rw [finRotate_val_eq_mod, finRotate_val_eq_mod]; dsimp only
      rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega)]; omega
    · have hteq : k + t.val + 1 = L := by omega
      have hl : (⟨k + (finRotate (L - k) t).val, by omega⟩ : Fin L) = ⟨k, hk_lt⟩ := by
        apply Fin.ext; dsimp only
        rw [finRotate_val_eq_mod, show t.val + 1 = L - k by omega, Nat.mod_self, add_zero]
      have hr : finRotate L ⟨k + t.val, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [finRotate_val_eq_mod]; dsimp only; rw [hteq, Nat.mod_self]
      rw [hl, hr, hw0k]
  have hp₁ : (∏ t : Fin k, η (w₁ t) (w₁ (finRotate k t))) = 1 :=
    hshort k hk_pos hk_lt w₁
      (fun t ↦ by rw [hw₁_step]; exact rotWalk_adj hv_adj i.val ⟨t.val, by omega⟩)
  have hp₂ : (∏ t : Fin (L - k), η (w₂ t) (w₂ (finRotate (L - k) t))) = 1 :=
    hshort (L - k) (by omega) (by omega) w₂
      (fun t ↦ by rw [hw₂_step]; exact rotWalk_adj hv_adj i.val ⟨k + t.val, by omega⟩)
  have hmul := prod_fin_split (le_of_lt hk_lt) (fun r ↦ η (w r) (w (finRotate L r)))
  have hc₁ : (∏ t : Fin k, η (w ⟨t.val, by omega⟩) (w (finRotate L ⟨t.val, by omega⟩))) = 1 :=
    (Finset.prod_congr rfl fun t _ ↦ by rw [← hw₁_step]).trans hp₁
  have hc₂ : (∏ t : Fin (L - k), η (w ⟨k + t.val, by omega⟩) (w (finRotate L ⟨k +
    t.val, by omega⟩))) =
      1 := (Finset.prod_congr rfl fun t _ ↦ by rw [← hw₂_step]).trans hp₂
  rw [rotWalk_prod v i.val, hv_prod, hc₁, hc₂, mul_one] at hmul
  exact h1_ne hmul.symm

private lemma min_neg_walk_chordless {ι R : Type*} [CommRing R] (h1_ne : (1 : R) ≠ -1)
    {adj : ι → ι → Prop} (hadj_symm : ∀ {x y}, adj x y → adj y x)
    {η : ι → ι → R} (hη_symm : ∀ x y, η x y = η y x) (hη_sq : ∀ x y, η x y ^ 2 = 1)
    {L : ℕ} (hL3 : 3 ≤ L) {v : Fin L → ι}
    (hv_adj : ∀ r : Fin L, adj (v r) (v (finRotate L r)))
    (hv_prod : (∏ r : Fin L, η (v r) (v (finRotate L r))) = -1)
    (hshort : ∀ d, 1 ≤ d → d < L → ∀ w : Fin d → ι,
      (∀ r : Fin d, adj (w r) (w (finRotate d r))) →
      (∏ r : Fin d, η (w r) (w (finRotate d r))) = 1)
    {r s : Fin L} (hne0 : s ≠ r) (hne1 : s ≠ finRotate L r)
    (hne_pred : s ≠ (finRotate L).symm r) :
    ¬ adj (v r) (v s) := by
  intro hadj_rs
  -- Step 1: Rotate `v` so vertex `r` sits at `0` and chord endpoint `s` sits at `2 ≤ k ≤ L - 2`.
  let k : ℕ := (s.val + L - r.val) % L
  have hk_lt : k < L := Nat.mod_lt _ (by omega)
  let w := rotWalk v r.val
  have hrs_k : (finRotate L ^ r.val) ⟨k, hk_lt⟩ = s := finRotate_pow_sub_mod_mk (by omega) r s
  have hrs_0 : (finRotate L ^ r.val) ⟨0, by omega⟩ = r := finRotate_pow_zero_mk (by omega) r
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ hne0 <|
    hrs_k.symm.trans ((congrArg (finRotate L ^ r.val) (Fin.ext hk0)).trans hrs_0)
  have hk_ne1 : k ≠ 1 := fun hk1 ↦ hne1 <| by
    have h1 : (finRotate L ^ r.val) ⟨1, by omega⟩ = finRotate L r := by
      have hstep : (⟨1, by omega⟩ : Fin L) = finRotate L ⟨0, by omega⟩ := by
        apply Fin.ext; rw [finRotate_val_eq_mod]; dsimp only
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hstep, finRotate_pow_comm_apply, hrs_0]
    exact hrs_k.symm.trans ((congrArg (finRotate L ^ r.val) (Fin.ext hk1)).trans h1)
  have hk_ne_last : k ≠ L - 1 := fun hkl ↦ hne_pred <| by
    have hlast_rot : finRotate L ⟨k, hk_lt⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [finRotate_val_eq_mod]; dsimp only
      rw [show k + 1 = L by omega, Nat.mod_self]
    have hrot_s : finRotate L s = r := by
      rw [← hrs_k, ← finRotate_pow_comm_apply, hlast_rot, hrs_0]
    exact (finRotate L).eq_symm_apply.mpr hrot_s
  have hk2 : 2 ≤ k := by omega
  have hk_le : k ≤ L - 2 := by omega
  have hadj_0k : adj (w ⟨0, by omega⟩) (w ⟨k, hk_lt⟩) := by
    dsimp only [w, rotWalk]; rwa [hrs_0, hrs_k]
  -- Step 2: Form the two shorter closed walks `u₁` (length `k + 1`) and `u₂` (length `L - k + 1`)
  -- sharing the chord `(w 0, w k)`.
  let u₁ : Fin (k + 1) → ι := fun t ↦ w ⟨t.val, by omega⟩
  let u₂ : Fin ((L - k) + 1) → ι := Fin.snoc (fun t : Fin (L - k) ↦ w ⟨k + t.val, by omega⟩)
    (w ⟨0, by omega⟩)
  have hu₁_cast : ∀ t : Fin k,
      u₁ (finRotate (k + 1) t.castSucc) = w (finRotate L ⟨t.val, by omega⟩) := by
    intro t
    have hne_l : t.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last t).ne
    have hrot : (finRotate (k + 1) t.castSucc).val = t.val + 1 := by
      rw [coe_finRotate_of_ne_last hne_l, Fin.val_castSucc]
    dsimp only [u₁]; congr 1; apply Fin.ext
    rw [hrot, finRotate_val_eq_mod]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
  have hu₁_last : u₁ (finRotate (k + 1) (Fin.last k)) = w ⟨0, by omega⟩ := by
    rw [finRotate_last]; rfl
  have hu₁_adj : ∀ t : Fin (k + 1), adj (u₁ t) (u₁ (finRotate (k + 1) t)) :=
    Fin.lastCases (by rw [hu₁_last]; exact hadj_symm hadj_0k)
      (fun t ↦ by rw [hu₁_cast t]; exact rotWalk_adj hv_adj r.val ⟨t.val, by omega⟩)
  have hu₂_cast : ∀ t : Fin (L - k),
      u₂ (finRotate ((L - k) + 1) t.castSucc) = w (finRotate L ⟨k + t.val, by omega⟩) := by
    intro t
    have hne_l : t.castSucc ≠ Fin.last (L - k) := (Fin.castSucc_lt_last t).ne
    have hstep : finRotate ((L - k) + 1) t.castSucc = t.succ := by
      apply Fin.ext; rw [coe_finRotate_of_ne_last hne_l, Fin.val_castSucc, Fin.val_succ]
    rw [hstep]
    by_cases hlt : t.val + 1 < L - k
    · have hsucc : t.succ = (⟨t.val + 1, hlt⟩ : Fin (L - k)).castSucc := by
        apply Fin.ext; simp
      rw [hsucc]; dsimp only [u₂]; rw [Fin.snoc_castSucc]
      congr 1; apply Fin.ext; dsimp only
      rw [finRotate_val_eq_mod]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hlast : t.succ = Fin.last (L - k) := by
        apply Fin.ext; dsimp only [Fin.val_succ, Fin.val_last]; omega
      rw [hlast]; dsimp only [u₂]; rw [Fin.snoc_last]
      congr 1; apply Fin.ext
      rw [finRotate_val_eq_mod]; dsimp only
      rw [show k + t.val + 1 = L by omega, Nat.mod_self]
  have hu₂_last_src : u₂ (Fin.last (L - k)) = w ⟨0, by omega⟩ := Fin.snoc_last _ _
  have hu₂_last_dst : u₂ (finRotate ((L - k) + 1) (Fin.last (L - k))) = w ⟨k, hk_lt⟩ := by
    rw [finRotate_last]
    have h0 : (0 : Fin ((L - k) + 1)) = (⟨0, by omega⟩ : Fin (L - k)).castSucc := by
      apply Fin.ext; simp
    rw [h0]; dsimp only [u₂]; rw [Fin.snoc_castSucc]; rfl
  have hu₂_adj : ∀ t : Fin ((L - k) + 1), adj (u₂ t) (u₂ (finRotate ((L - k) + 1) t)) :=
    Fin.lastCases (by rw [hu₂_last_src, hu₂_last_dst]; exact hadj_0k)
      (fun t ↦ by
        rw [hu₂_cast t]
        have hsrc : u₂ t.castSucc = w ⟨k + t.val, by omega⟩ := Fin.snoc_castSucc _ _ _
        rw [hsrc]; exact rotWalk_adj hv_adj r.val ⟨k + t.val, by omega⟩)
  -- Step 3: Multiply the two minimal-length identities `1 * 1 = 1` against `η(w 0, w k)^2 * (-1)`.
  have hp₁ : (∏ t : Fin (k + 1), η (u₁ t) (u₁ (finRotate (k + 1) t))) = 1 :=
    hshort (k + 1) (by omega) (by omega) u₁ hu₁_adj
  have hp₂ : (∏ t : Fin ((L - k) + 1), η (u₂ t) (u₂ (finRotate ((L - k) + 1) t))) = 1 :=
    hshort ((L - k) + 1) (by omega) (by omega) u₂ hu₂_adj
  rw [Fin.prod_univ_castSucc, hu₁_last] at hp₁
  have hp₁' : (∏ t : Fin k, η (w ⟨t.val, by omega⟩) (w (finRotate L ⟨t.val, by omega⟩))) *
      η (w ⟨k, hk_lt⟩) (w ⟨0, by omega⟩) = 1 := by
    have hlast1 : u₁ (Fin.last k) = w ⟨k, hk_lt⟩ := rfl
    rw [hlast1] at hp₁
    convert hp₁ using 2
    exact Finset.prod_congr rfl fun t _ ↦ by rw [hu₁_cast t]; rfl
  rw [Fin.prod_univ_castSucc, hu₂_last_src, hu₂_last_dst] at hp₂
  have hp₂' : (∏ t : Fin (L - k),
      η (w ⟨k + t.val, by omega⟩) (w (finRotate L ⟨k + t.val, by omega⟩))) *
      η (w ⟨0, by omega⟩) (w ⟨k, hk_lt⟩) = 1 := by
    convert hp₂ using 2
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hsrc : u₂ t.castSucc = w ⟨k + t.val, by omega⟩ := Fin.snoc_castSucc _ _ _
    rw [hu₂_cast t, hsrc]
  have hsplit := prod_fin_split (le_of_lt hk_lt) (fun x ↦ η (w x) (w (finRotate L x)))
  rw [rotWalk_prod v r.val, hv_prod] at hsplit; rw [hη_symm (w ⟨k, hk_lt⟩) (w ⟨0,
    by omega⟩)] at hp₁'
  have he_sq := hη_sq (w ⟨0, by omega⟩) (w ⟨k, hk_lt⟩); have hm12 := congrArg₂ (· * ·) hp₁' hp₂'
  exact h1_ne (by
    linear_combination -hm12 - (η (w ⟨0, by omega⟩) (w ⟨k, hk_lt⟩) ^ 2) * hsplit - he_sq)

private lemma closed_fin_walk_prod_eq_one
    {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {A B : Matrix ι ι R} (hA : A.IsSymm) (hB : B.IsSymm)
    (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S)
    {η : ι → ι → R} (hη_mem : ∀ i j, η i j = 1 ∨ η i j = -1)
    (hη_symm : ∀ i j, η i j = η j i) (hB_eq : ∀ i j, B i j = η i j * A i j)
    (L : ℕ) (hL : 1 ≤ L) (v : Fin L → ι)
    (hv : ∀ r : Fin L, v r ≠ v (finRotate L r) ∧ A (v r) (v (finRotate L r)) ≠ 0) :
    (∏ r : Fin L, η (v r) (v (finRotate L r))) = 1 := by
  classical
  let adj : ι → ι → Prop := fun i j ↦ i ≠ j ∧ A i j ≠ 0
  have hadj_symm : ∀ {i j}, adj i j → adj j i := fun ⟨hne, hnz⟩ ↦ ⟨hne.symm, by rwa [hA.apply]⟩
  have h1_ne : (1 : R) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have hη_sq : ∀ i j, η i j ^ 2 = 1 := fun i j ↦ by rcases hη_mem i j with h | h <;> simp [h]
  have hdiag : ∀ i, A i i = B i i := diag_eq_of_principalMinor_eq hPM
  have hsq : ∀ i j, A i j ^ 2 = B i j ^ 2 := hA.sq_apply_eq_of_principalMinor_eq hB hPM
  have hprod_pm : ∀ (d : ℕ) (w : Fin d → ι),
      (∏ r : Fin d, η (w r) (w (finRotate d r))) = 1 ∨
        (∏ r : Fin d, η (w r) (w (finRotate d r))) = -1 := fun d w ↦
    Finset.prod_induction _ (fun x : R ↦ x = 1 ∨ x = -1)
      (fun a b ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
      (Or.inl rfl) (fun _ _ ↦ hη_mem _ _)
  -- Step 1: Suppose a closed walk has sign product `-1`, and pick one of minimal length `m`.
  by_contra hne1
  let P : ℕ → Prop := fun d ↦ 1 ≤ d ∧ ∃ w : Fin d → ι,
    (∀ r : Fin d, adj (w r) (w (finRotate d r))) ∧
      (∏ r : Fin d, η (w r) (w (finRotate d r))) = -1
  have hP : ∃ d, P d := ⟨L, hL, v, hv, (hprod_pm L v).resolve_left hne1⟩
  obtain ⟨m, ⟨hm1, u, hu_adj, hu_prod⟩, hmin⟩ :
      ∃ m, P m ∧ ∀ d < m, ¬ P d := ⟨Nat.find hP, Nat.find_spec hP, fun _ hd ↦ Nat.find_min hP hd⟩
  have hshort : ∀ d, 1 ≤ d → d < m → ∀ w : Fin d → ι,
      (∀ r : Fin d, adj (w r) (w (finRotate d r))) →
      (∏ r : Fin d, η (w r) (w (finRotate d r))) = 1 := fun d hd1 hdlt w hw ↦
    (hprod_pm d w).resolve_right fun hm1' ↦ hmin d hdlt ⟨hd1, w, hw, hm1'⟩
  -- Step 2: Minimality rules out `m = 1, 2` and forces `u` to be injective and chordless.
  have hm_ne1 : m ≠ 1 := by rintro rfl; exact (hu_adj 0).1 (by simp)
  have hm_ne2 : m ≠ 2 := by
    rintro rfl
    have hp2 : (∏ r : Fin 2, η (u r) (u (finRotate 2 r))) = 1 := by
      rw [Fin.prod_univ_two]
      change η (u 0) (u 1) * η (u 1) (u 0) = 1
      rw [hη_symm (u 1) (u 0), ← sq, hη_sq]
    exact h1_ne (hp2.symm.trans hu_prod)
  have hm3 : 3 ≤ m := by omega
  have hu_inj : Function.Injective u :=
    min_neg_walk_injective h1_ne hm3 hu_adj hu_prod hshort
  have hnochord : ∀ r s : Fin m,
      s ≠ r → s ≠ finRotate m r → s ≠ (finRotate m).symm r → A (u r) (u s) = 0 := by
    intro r s h1 h2 h3
    by_contra hnz
    have hadj_rs : adj (u r) (u s) := ⟨fun heq ↦ h1 (hu_inj heq).symm, hnz⟩
    exact min_neg_walk_chordless (adj := adj) h1_ne hadj_symm hη_symm hη_sq hm3 hu_adj hu_prod
      hshort h1 h2 h3 hadj_rs
  -- Step 3: Compare determinants of the induced `m × m` submatrices `A[u, u]` and `B[u, u]`.
  let emb : Fin m ↪ ι := ⟨u, hu_inj⟩
  let C : Matrix (Fin m) (Fin m) R := A.submatrix emb emb
  let D : Matrix (Fin m) (Fin m) R := B.submatrix emb emb
  have hCD_det : C.det = D.det := by
    rw [← principalMinor_univ_eq C, ← principalMinor_univ_eq D,
      principalMinor_submatrix A emb Finset.univ,
      principalMinor_submatrix B emb Finset.univ, hPM]
  have hsuppD : ∀ r s : Fin m,
      s ≠ r → s ≠ finRotate m r → s ≠ (finRotate m).symm r → D r s = 0 := by
    intro r s h1 h2 h3
    have hC0 : A (u r) (u s) = 0 := hnochord r s h1 h2 h3
    have hDsq : B (u r) (u s) ^ 2 = 0 := by rw [← hsq (u r) (u s), hC0, sq, zero_mul]
    exact sq_eq_zero_iff.mp hDsq
  have hdiff := (hA.submatrix emb).det_sub_det_induced_cycle hm3 (hB.submatrix emb)
    hnochord hsuppD (fun r ↦ hdiag (u r)) (fun r s ↦ hsq (u r) (u s))
  rw [hCD_det, sub_self] at hdiff
  have hD_prod : (∏ r : Fin m, D r (finRotate m r)) =
      -(∏ r : Fin m, C r (finRotate m r)) := by
    have hfac : ∀ r : Fin m,
        D r (finRotate m r) = η (u r) (u (finRotate m r)) * C r (finRotate m r) :=
      fun r ↦ hB_eq (u r) (u (finRotate m r))
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, hu_prod, neg_one_mul]
  rw [hD_prod, sub_neg_eq_add, ← two_mul] at hdiff
  have hsign_ne : (((Equiv.Perm.sign (finRotate m) : ℤ) : R)) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate m)) with hs | hs <;> simp [hs]
  have hCprod_ne : (∏ r : Fin m, C r (finRotate m r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hu_adj r).2
  exact mul_ne_zero (mul_ne_zero h2 hsign_ne) (mul_ne_zero h2 hCprod_ne) hdiff.symm

/-- **Engel–Schneider–Loewy sign-diagonal rigidity theorem**: if `A, B : Matrix ι ι R` are
symmetric matrices over an integral domain `R` sharing all principal minors, then there exists a
sign vector `ε : ι → R` with `∀ i, ε i = 1 ∨ ε i = -1` such that
`B = diagonal ε * A * diagonal ε`. -/
theorem IsSymm.exists_diagonal_sign_conj_of_principalMinor_eq
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
    {A B : Matrix ι ι R} (hA : A.IsSymm) (hB : B.IsSymm)
    (hPM : ∀ S : Finset ι, A.principalMinor S = B.principalMinor S) :
    ∃ ε : ι → R, (∀ i, ε i = 1 ∨ ε i = -1) ∧ B = diagonal ε * A * diagonal ε := by
  classical
  have hdiag : ∀ i, A i i = B i i := diag_eq_of_principalMinor_eq hPM
  have hsq : ∀ i j, A i j ^ 2 = B i j ^ 2 := hA.sq_apply_eq_of_principalMinor_eq hB hPM
  have hpm : ∀ i j, B i j = A i j ∨ B i j = -A i j :=
    hA.apply_eq_or_eq_neg_of_principalMinor_eq hB hPM
  -- Step 1: Handle characteristic `2`, where `-x = x` forces `B = A`.
  by_cases h2 : (2 : R) = 0
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
    ext i j
    rw [diagonal_sign_conj_apply, one_mul, mul_one]
    rcases hpm i j with h | h
    · exact h
    · rw [h]; linear_combination -h2 * A i j
  · -- Step 2: For `2 ≠ 0`, show every closed walk in the off-diagonal support graph has
    -- `η`-product `1`.
    let adj : ι → ι → Prop := fun i j ↦ i ≠ j ∧ A i j ≠ 0
    have hadj_symm : ∀ {i j}, adj i j → adj j i := fun ⟨hne, hnz⟩ ↦
      ⟨hne.symm, by rwa [hA.apply]⟩
    let η : ι → ι → R := fun i j ↦ if B i j = A i j then 1 else -1
    have hη_mem : ∀ i j, η i j = 1 ∨ η i j = -1 := fun i j ↦ by
      dsimp only [η]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hη_symm : ∀ i j, η i j = η j i := fun i j ↦ by
      dsimp only [η]; rw [hB.apply j i, hA.apply j i]
    have hB_eq : ∀ i j, B i j = η i j * A i j := fun i j ↦ by
      dsimp only [η]; split_ifs with heq
      · rw [one_mul, heq]
      · rw [neg_one_mul, (hpm i j).resolve_left heq]
    have hclosed_walk : ∀ {u : ι} (p : AdjWalk adj u u), p.weight η = 1 := by
      intro u p
      by_cases hlen : p.length = 0
      · cases p with
        | nil => rfl
        | cons _ _ => simp [AdjWalk.length] at hlen
      · have hpos : 1 ≤ p.length := Nat.pos_of_ne_zero hlen
        let v : Fin p.length → ι := fun r ↦ p.getVert r.val
        have hv_rot : ∀ r : Fin p.length, v (finRotate p.length r) = p.getVert (r.val + 1) := by
          intro r; dsimp only [v]
          by_cases hlt : r.val + 1 < p.length
          · rw [finRotate_val_eq_mod, Nat.mod_eq_of_lt hlt]
          · have heq : r.val + 1 = p.length := by omega
            rw [finRotate_val_eq_mod, heq, Nat.mod_self, p.getVert_length, p.getVert_zero]
        have hv_adj : ∀ r : Fin p.length, adj (v r) (v (finRotate p.length r)) := fun r ↦ by
          rw [hv_rot]; exact p.adj_getVert r.val r.isLt
        have h1 := closed_fin_walk_prod_eq_one h2 hA hB hPM hη_mem hη_symm hB_eq
          p.length hpos v hv_adj
        simp_rw [hv_rot] at h1
        rw [p.weight_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
        exact h1
    -- Step 3: Deduce walk-weight path independence and integrate `η` from component basepoints.
    have hpath_indep : ∀ {u v w : ι}, u = v →
        ∀ (p : AdjWalk adj u w) (q : AdjWalk adj v w), p.weight η = q.weight η := by
      intro u v w huv p q; subst huv
      have hloop := hclosed_walk (p.append (q.reverse hadj_symm))
      rw [AdjWalk.weight_append, AdjWalk.weight_reverse hadj_symm hη_symm] at hloop
      have hq_sq : q.weight η ^ 2 = 1 := by
        rcases AdjWalk.weight_mem_pm_one hη_mem q with h | h <;> simp [h]
      linear_combination -p.weight η * hq_sq + q.weight η * hloop
    let comp : ι → {S : Set ι // S.Nonempty} :=
      fun i ↦ ⟨{k | Nonempty (AdjWalk adj i k)}, ⟨i, ⟨AdjWalk.nil⟩⟩⟩
    let rep : ι → ι := fun i ↦ (comp i).property.some
    have hrep_walk : ∀ i : ι, Nonempty (AdjWalk adj (rep i) i) := fun i ↦ by
      obtain ⟨p⟩ := (comp i).property.some_mem; exact ⟨p.reverse hadj_symm⟩
    have hrep_eq_of_adj : ∀ {i j : ι}, adj i j → rep i = rep j := fun {i j} hij ↦ by
      have hset : (comp i).val = (comp j).val := by
        ext k; simp only [comp, Set.mem_ofPred_eq]
        exact ⟨fun ⟨p⟩ ↦ ⟨(AdjWalk.cons (hadj_symm hij) AdjWalk.nil).append p⟩,
          fun ⟨q⟩ ↦ ⟨(AdjWalk.cons hij AdjWalk.nil).append q⟩⟩
      exact congrArg (fun x : {S : Set ι // S.Nonempty} ↦ x.property.some) (Subtype.ext hset)
    let pathTo : ∀ i : ι, AdjWalk adj (rep i) i := fun i ↦ (hrep_walk i).some
    let ε : ι → R := fun i ↦ (pathTo i).weight η
    have hε_pm : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ AdjWalk.weight_mem_pm_one hη_mem (pathTo i)
    have hε_sq : ∀ i, ε i ^ 2 = 1 := fun i ↦ by rcases hε_pm i with h | h <;> simp [h]
    -- Step 4: Verify `B i j = ε i * A i j * ε j` entrywise.
    refine ⟨ε, hε_pm, ?_⟩
    ext i j; rw [diagonal_sign_conj_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [← hdiag i]; linear_combination -A i i * hε_sq i
    · by_cases hA0 : A i j = 0
      · have hB0 : B i j = 0 := sq_eq_zero_iff.mp (by rw [← hsq i j, hA0, sq, zero_mul])
        rw [hA0, hB0, mul_zero, zero_mul]
      · have hadj_ij : adj i j := ⟨hij, hA0⟩
        have hw_eq := hpath_indep (hrep_eq_of_adj hadj_ij)
          ((pathTo i).append (AdjWalk.cons hadj_ij AdjWalk.nil)) (pathTo j)
        simp only [AdjWalk.weight_append, AdjWalk.weight, mul_one] at hw_eq
        rw [hB_eq i j, show ε j = ε i * η i j from hw_eq.symm]
        linear_combination -η i j * A i j * hε_sq i

/-- **Symmetric principal-minor equivalence over integral domains**: two symmetric matrices
`A, B : Matrix ι ι R` over an integral domain `R` have equal principal minors of all orders if and
only if `B = diagonal ε * A * diagonal ε` for some `{1, -1}`-valued sign vector `ε`. -/
theorem IsSymm.forall_principalMinor_eq_iff_exists_diagonal_sign_conj
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
    {A B : Matrix ι ι R} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∀ S : Finset ι, A.principalMinor S = B.principalMinor S) ↔
      ∃ ε : ι → R, (∀ i, ε i = 1 ∨ ε i = -1) ∧ B = diagonal ε * A * diagonal ε := by
  refine ⟨hA.exists_diagonal_sign_conj_of_principalMinor_eq hB, ?_⟩
  rintro ⟨ε, hε, rfl⟩ S
  exact (principalMinor_diagonal_pm_one_conj A hε S).symm

end SignRigidity

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Nontrivial `3 × 3` symmetric integer matrix witness: nonsingular symmetric matrices
`A ≠ B` over `ℤ` sharing all principal minors via `B = diagonal ![1, -1, 1] * A *
diagonal ![1, -1, 1]`. -/
theorem symmetric_principalMinor_fin_three_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, 1, 3], ![1, 4, 5], ![3, 5, 6]]
    let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, -1, 3], ![-1, 4, -5], ![3, -5, 6]]
    let ε : Fin 3 → ℤ := ![1, -1, 1]
    A.IsSymm ∧ B.IsSymm ∧ A ≠ B ∧ A.det = -14 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      B = diagonal ε * A * diagonal ε ∧
      (∀ S : Finset (Fin 3), A.principalMinor S = B.principalMinor S) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, 1, 3], ![1, 4, 5], ![3, 5, 6]]
  set B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, -1, 3], ![-1, 4, -5], ![3, -5, 6]]
  set ε : Fin 3 → ℤ := ![1, -1, 1]
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hne : A ≠ B := fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; norm_num [A, B] at h01
  have hdet : A.det = -14 := by rw [det_fin_three]; norm_num [A]
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by fin_cases i <;> simp [ε]
  have hconj : B = diagonal ε * A * diagonal ε := by
    ext i j; rw [diagonal_sign_conj_apply]; fin_cases i <;> fin_cases j <;> simp [A, B, ε]
  refine ⟨hA, hB, hne, hdet, hε, hconj, fun S ↦ ?_⟩
  rw [hconj, principalMinor_diagonal_pm_one_conj A hε S]

/-- Sharpness of `IsDomain`: over `ZMod 4` (where `(2 : ZMod 4) ≠ 0`), `A = 0` and
`B = Matrix.of ![![0, 2], ![2, 0]]` are symmetric and share all principal minors, yet
`B ≠ diagonal ε * A * diagonal ε` for every `ε : Fin 2 → ZMod 4`. -/
theorem symmetric_principalMinor_zmod_four_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := 0
    let B : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![0, 2], ![2, 0]]
    (2 : ZMod 4) ≠ 0 ∧ A.IsSymm ∧ B.IsSymm ∧
      (∀ S : Finset (Fin 2), A.principalMinor S = B.principalMinor S) ∧
      ∀ ε : Fin 2 → ZMod 4, B ≠ diagonal ε * A * diagonal ε := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) (ZMod 4) := 0
  set B : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![0, 2], ![2, 0]]
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hPM : ∀ S : Finset (Fin 2), A.principalMinor S = B.principalMinor S := fun S ↦ by
    by_cases h2c : S.card = 2
    · rw [Finset.eq_univ_of_card S (by simpa using h2c),
        principalMinor_univ_eq, principalMinor_univ_eq, det_fin_two, det_fin_two]; decide
    · by_cases h1c : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1c
        rw [principalMinor_singleton_eq, principalMinor_singleton_eq]; fin_cases i <;> rfl
      · have h0c : S.card = 0 := by
          have hle := Finset.card_le_univ S
          simp only [Fintype.card_fin] at hle
          omega
        rw [Finset.card_eq_zero.mp h0c, principalMinor_empty, principalMinor_empty]
  refine ⟨h2, isSymm_zero, hB, hPM, fun ε hEq ↦ ?_⟩
  have h01 := congr_fun (congr_fun hEq 0) 1
  simp only [A, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] at h01
  exact h2 h01

/-- Sharpness of `IsSymm`: over `ℤ`, the non-symmetric matrices `A = Matrix.of ![![0, 1], ![2, 0]]`
and `B = Matrix.of ![![0, 2], ![1, 0]]` share all principal minors, yet
`B ≠ diagonal ε * A * diagonal ε` for every `{1, -1}`-valued sign vector `ε : Fin 2 → ℤ`. -/
theorem principalMinor_nonsymm_fin_two_int_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![2, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 2], ![1, 0]]
    (∀ S : Finset (Fin 2), A.principalMinor S = B.principalMinor S) ∧
      ∀ ε : Fin 2 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → B ≠ diagonal ε * A * diagonal ε := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![2, 0]]
  set B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 2], ![1, 0]]
  have hBt : B = Aᵀ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨fun S ↦ by rw [hBt, principalMinor_transpose], fun ε hε hEq ↦ ?_⟩
  have h01 := congr_fun (congr_fun hEq 0) 1
  rw [diagonal_sign_conj_apply, show B 0 1 = 2 from rfl, show A 0 1 = 1 from rfl, mul_one] at h01
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rw [h0, h1] at h01 <;> norm_num at h01

/-- Sharpness of `IsSymm` vs `IsHermitian`: over `ℂ`, the `3 × 3` Hermitian matrix
`A = Matrix.of ![![0, 1, 1], ![1, 0, Complex.I], ![1, -Complex.I, 0]]` and its transpose `Aᵀ` are
both Hermitian and share all principal minors, yet no unit-modulus phase diagonal `ε : Fin 3 → ℂ`
satisfies `Aᵀ = diagonal ε * A * (diagonal ε)ᴴ`. -/
theorem principalMinor_hermitian_fin_three_complex_sharpness_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 1, 1], ![1, 0, Complex.I], ![1, -Complex.I, 0]]
    A.IsHermitian ∧ Aᵀ.IsHermitian ∧
      (∀ S : Finset (Fin 3), A.principalMinor S = Aᵀ.principalMinor S) ∧
      ∀ ε : Fin 3 → ℂ, (∀ i, ‖ε i‖ = 1) → Aᵀ ≠ diagonal ε * A * (diagonal ε)ᴴ := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 1, 1], ![1, 0, Complex.I], ![1, -Complex.I, 0]]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hAt : Aᵀ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply, transpose_apply]
  refine ⟨hA, hAt, fun S ↦ (principalMinor_transpose A S).symm, fun ε hε hEq ↦ ?_⟩
  have hunit : ∀ i : Fin 3, ε i * star (ε i) = 1 := fun i ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hε i]; norm_num
  have happly : ∀ i j : Fin 3,
      (diagonal ε * A * (diagonal ε)ᴴ) i j = ε i * A i j * star (ε j) := fun i j ↦ by
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  have hcyc : (diagonal ε * A * (diagonal ε)ᴴ) 0 1 * (diagonal ε * A * (diagonal ε)ᴴ) 1 2 *
      (diagonal ε * A * (diagonal ε)ᴴ) 2 0 = Complex.I := by
    rw [happly 0 1, happly 1 2, happly 2 0]
    have hA_vals : A 0 1 * A 1 2 * A 2 0 = Complex.I := by simp [A]
    linear_combination
      (ε 1 * star (ε 1)) * (ε 2 * star (ε 2)) * (A 0 1 * A 1 2 * A 2 0) * hunit 0 +
      (ε 2 * star (ε 2)) * (A 0 1 * A 1 2 * A 2 0) * hunit 1 +
      (A 0 1 * A 1 2 * A 2 0) * hunit 2 + hA_vals
  rw [← hEq, show Aᵀ 0 1 * Aᵀ 1 2 * Aᵀ 2 0 = -Complex.I by simp [A, transpose_apply]] at hcyc
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hcyc
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

end Witnesses

end Matrix
