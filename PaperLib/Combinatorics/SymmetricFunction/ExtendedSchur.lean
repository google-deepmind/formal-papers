module

public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Complete
public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Laurent
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

import TauCeti.Data.Fin.StrictAnti

/-!
# Extended Schur Laurent Polynomials

This module develops extended Schur Laurent polynomials `schurLaurent n R lam` in
`AddMonoidAlgebra R (Fin n →₀ ℤ)` indexed by arbitrary integer tuples `lam : Fin n → ℤ`, together
with their shift independence, Jacobi–Trudi identity, variable-restricted triangular Jacobi–Trudi
identity, bialternant identity, and specialization at `1`.

Re-exports `PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Laurent` and
`PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Complete`.

## Main declarations

- `TauCeti.schurLaurent`: extended Schur Laurent polynomial `s_lam(X_0, ..., X_{n-1})` in
  `AddMonoidAlgebra R (Fin n →₀ ℤ)` for any `lam : Fin n → ℤ`.
- `TauCeti.schurLaurent_eq_of_shift`: independence of the nonnegative shift parameter `p : ℕ`.
- `TauCeti.schurLaurent_add_const`: shifting every entry of `lam` by `c : ℤ` multiplies
  `schurLaurent` by `∏ i, X_i ^ c`.
- `TauCeti.schurLaurent_of_youngDiagram`: on the row lengths of a Young diagram `μ` with at most
  `n` rows, `schurLaurent` agrees with `toLaurentAlgHom (diagramSchurPoly n R μ)`.
- `TauCeti.schurLaurent_eq_det_hsymmLaurent` and
  `TauCeti.schurLaurent_comp_rev_eq_det_hsymmLaurent`: Jacobi–Trudi determinant identity for
  `schurLaurent` (in both `0`-indexed decreasing and reversed `(k_n, ..., k_1)` forms).
- `TauCeti.schurLaurent_eq_det_hsymmFinset_suffix` and
  `TauCeti.schurLaurent_comp_rev_eq_det_hsymmFinset_suffix`: variable-restricted triangular
  Jacobi–Trudi determinant identity for `schurLaurent`.
- `TauCeti.schurLaurent_mul_vandermonde` and `TauCeti.schurLaurent_comp_rev_mul_vandermonde`:
  bialternant formula for `schurLaurent` via `antisymmetrizer`.
- `TauCeti.evalLaurent_one_schurLaurent`: specialization of `schurLaurent` at `1` in terms of
  semistandard Young tableaux of the shifted partition.

## References

* Florian Aigner, Ilse Fischer, *The relation between alternating sign matrices and descending
  plane partitions: $n+3$ pairs of equivalent statistics*, arXiv:2106.11568 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open Finset MvPolynomial

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Staircase-shifted integer sequence `β_i = lam i + (n - 1 - i)` associated with an integer tuple
`lam : Fin n → ℤ`. -/
def schurBeta (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  lam i + ((n - 1 - (i : ℕ) : ℕ) : ℤ)

/-- Unfolding lemma for `schurBeta`. -/
@[simp, grind =]
theorem schurBeta_apply (lam : Fin n → ℤ) (i : Fin n) :
    schurBeta lam i = lam i + ((n - 1 - (i : ℕ) : ℕ) : ℤ) :=
  rfl

private theorem strictAnti_sub_ge_int {η : Fin n → ℤ} (hη : StrictAnti η) {i j : Fin n}
    (hij : i ≤ j) : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ η i - η j := by
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hj⟩ := by simp
    have hstep : η ⟨k + 1, hj⟩ < η ⟨k, by omega⟩ := hη hlt
    have ih' : (k : ℤ) - ((i : ℕ) : ℤ) ≤ η i - η ⟨k, by omega⟩ := ih (by omega)
    push_cast
    omega

private theorem antitone_sortedPart {lam : Fin n → ℤ} (h : Function.Injective (schurBeta lam)) :
    Antitone fun i : Fin n ↦
      schurBeta lam (Tuple.sortDesc (schurBeta lam) i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by
  intro i j hij
  have hanti := h.strictAnti_sortDesc
  have hgap : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤
      schurBeta lam (Tuple.sortDesc (schurBeta lam) i) -
        schurBeta lam (Tuple.sortDesc (schurBeta lam) j) :=
    strictAnti_sub_ge_int hanti hij
  have hi := i.isLt
  have hj := j.isLt
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  dsimp only
  omega

/-- Canonical nonnegative shift `p₀(lam) : ℕ` making every sorted part
`β_{σ(i)} - (n - 1 - i) + p₀` nonnegative. -/
def schurCanonicalShift (lam : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦
    (-(schurBeta lam (Tuple.sortDesc (schurBeta lam) i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ))).toNat

private theorem nonneg_add_schurCanonicalShift (lam : Fin n → ℤ) (i : Fin n) :
    0 ≤ schurBeta lam (Tuple.sortDesc (schurBeta lam) i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) +
      (schurCanonicalShift lam : ℤ) := by
  have hle : (-(schurBeta lam (Tuple.sortDesc (schurBeta lam) i) -
      ((n - 1 - (i : ℕ) : ℕ) : ℤ))).toNat ≤ schurCanonicalShift lam := by
    rw [schurCanonicalShift]
    exact Finset.le_sup (f := fun j : Fin n ↦
      (-(schurBeta lam (Tuple.sortDesc (schurBeta lam) j) -
        ((n - 1 - (j : ℕ) : ℕ) : ℤ))).toNat) (Finset.mem_univ i)
  omega

/-- Monotonicity helper for `schurShiftedDiagram`: the shifted sorted parts are antitone. -/
theorem antitone_shiftedPart {lam : Fin n → ℤ} (h : Function.Injective (schurBeta lam)) :
    Antitone fun i : Fin n ↦
      (schurBeta lam (Tuple.sortDesc (schurBeta lam) i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) +
        (schurCanonicalShift lam : ℤ)).toNat := by
  intro i j hij
  have h1 := antitone_sortedPart h hij
  dsimp only at h1 ⊢
  omega

/-- Canonical shifted Young diagram `μ(lam)` of at most `n` rows associated with `lam : Fin n → ℤ`
when `schurBeta lam` is injective. -/
def schurShiftedDiagram {lam : Fin n → ℤ} (h : Function.Injective (schurBeta lam)) :
    YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin n ↦
      (schurBeta lam (Tuple.sortDesc (schurBeta lam) i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) +
        (schurCanonicalShift lam : ℤ)).toNat)
    (antitone_shiftedPart h)

@[simp]
private theorem rowLen_schurShiftedDiagram {lam : Fin n → ℤ}
    (h : Function.Injective (schurBeta lam)) (i : Fin n) :
    ((schurShiftedDiagram h).rowLen i : ℤ) =
      schurBeta lam (Tuple.sortDesc (schurBeta lam) i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) +
        (schurCanonicalShift lam : ℤ) := by
  rw [schurShiftedDiagram, YoungDiagram.rowLen_ofRowLensFin]
  exact Int.toNat_of_nonneg (nonneg_add_schurCanonicalShift lam i)

private theorem colLen_schurShiftedDiagram_le {lam : Fin n → ℤ}
    (h : Function.Injective (schurBeta lam)) :
    (schurShiftedDiagram h).colLen 0 ≤ n := by
  rw [schurShiftedDiagram]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

variable (n R) in
/-- **Extended Schur Laurent polynomial** `s_lam(X_0, ..., X_{n-1})` in
`AddMonoidAlgebra R (Fin n →₀ ℤ)` for an arbitrary integer sequence `lam : Fin n → ℤ`:
if `i ↦ lam i + (n - 1 - i)` is not injective, `s_lam = 0`; otherwise
`s_lam = sgn(σ) • (∏ i, X_i ^ (-p)) * s_μ(X_0, ..., X_{n-1})`, where `σ = Tuple.sortDesc β` sorts
`β_i = lam i + (n - 1 - i)` into strictly decreasing order and `μ` has row lengths
`β_{σ(i)} - (n - 1 - i) + p ≥ 0`. -/
noncomputable def schurLaurent (lam : Fin n → ℤ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  @dite _ (Function.Injective (schurBeta lam)) (Classical.propDecidable _)
    (fun h ↦
      Equiv.Perm.sign (Tuple.sortDesc (schurBeta lam)) •
        ((∏ i : Fin n, laurentVar (R := R) i (-(schurCanonicalShift lam : ℤ))) *
          toLaurentAlgHom (diagramSchurPoly n R (schurShiftedDiagram h))))
    (fun _ ↦ 0)

/-- Unfolding lemma for `schurLaurent` when `schurBeta lam` is injective. -/
theorem schurLaurent_of_injective {lam : Fin n → ℤ} (h : Function.Injective (schurBeta lam)) :
    schurLaurent n R lam =
      Equiv.Perm.sign (Tuple.sortDesc (schurBeta lam)) •
        ((∏ i : Fin n, laurentVar (R := R) i (-(schurCanonicalShift lam : ℤ))) *
          toLaurentAlgHom (diagramSchurPoly n R (schurShiftedDiagram h))) := by
  classical
  simp [schurLaurent, h]

/-- Vanishing of `schurLaurent` when `schurBeta lam` is not injective. -/
theorem schurLaurent_of_not_injective {lam : Fin n → ℤ}
    (h : ¬ Function.Injective (schurBeta lam)) :
    schurLaurent n R lam = 0 := by
  classical
  simp [schurLaurent, h]

/-- **Shift-independence of `schurLaurent`**: for any injective `schurBeta lam`, any permutation
`σ` making `(schurBeta lam) ∘ σ` strictly decreasing, any nonnegative integer `p : ℕ`, and any
Young diagram `μ` with `μ.colLen 0 ≤ n` and `(μ.rowLen i : ℤ) = β_{σ(i)} - (n - 1 - i) + p` for
all `i : Fin n`, `schurLaurent n R lam = sgn(σ) • (∏ i, X_i ^ (-p)) * s_μ`. -/
theorem schurLaurent_eq_of_shift {lam : Fin n → ℤ} (h : Function.Injective (schurBeta lam))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictAnti (schurBeta lam ∘ σ)) (p : ℕ) (μ : YoungDiagram)
    (hμ_col : μ.colLen 0 ≤ n)
    (hμ_row : ∀ i : Fin n, (μ.rowLen i : ℤ) =
      schurBeta lam (σ i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) + (p : ℤ)) :
    schurLaurent n R lam =
      Equiv.Perm.sign σ •
        ((∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
          toLaurentAlgHom (diagramSchurPoly n R μ)) := by
  have hσ_eq : σ = Tuple.sortDesc (schurBeta lam) := StrictAnti.perm_eq hσ h.strictAnti_sortDesc
  subst hσ_eq
  rw [schurLaurent_of_injective h]
  congr 1
  set p₀ := schurCanonicalShift lam
  set μ₀ := schurShiftedDiagram h
  have hanti_ν : Antitone (fun i : Fin n ↦ μ.rowLen i + p₀) := fun i j hij ↦
    Nat.add_le_add_right (μ.rowLen_anti i j hij) p₀
  let ν : YoungDiagram := YoungDiagram.ofRowLensFin (fun i : Fin n ↦ μ.rowLen i + p₀) hanti_ν
  have hν_col : ν.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hν_μ : ∀ j < n, ν.rowLen j = μ.rowLen j + p₀ := fun j hj ↦
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩
  have hν_μ₀ : ∀ j < n, ν.rowLen j = μ₀.rowLen j + p := fun j hj ↦ by
    let jf : Fin n := ⟨j, hj⟩
    have h1 : (ν.rowLen j : ℤ) = (μ.rowLen j : ℤ) + (p₀ : ℤ) := by
      exact_mod_cast YoungDiagram.rowLen_ofRowLensFin _ _ jf
    have h2 : (μ.rowLen j : ℤ) =
        schurBeta lam (Tuple.sortDesc (schurBeta lam) jf) -
          ((n - 1 - (jf : ℕ) : ℕ) : ℤ) + (p : ℤ) := hμ_row jf
    have h3 : (μ₀.rowLen j : ℤ) =
        schurBeta lam (Tuple.sortDesc (schurBeta lam) jf) -
          ((n - 1 - (jf : ℕ) : ℕ) : ℤ) + (p₀ : ℤ) := rowLen_schurShiftedDiagram h jf
    omega
  have hpoly₁ := diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R hμ_col hν_col hν_μ
  have hpoly₂ := diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
    (colLen_schurShiftedDiagram_le h) hν_col hν_μ₀
  have hXpow : ∀ c : ℕ,
      toLaurentAlgHom ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R)) ^ c) =
        ∏ i : Fin n, laurentVar (R := R) i (c : ℤ) := by
    intro c
    rw [← Finset.prod_pow, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ toLaurentAlgHom_X_pow i c
  have heq : (∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) *
      toLaurentAlgHom (diagramSchurPoly n R μ₀) =
      (∏ i : Fin n, laurentVar (R := R) i (p₀ : ℤ)) *
        toLaurentAlgHom (diagramSchurPoly n R μ) := by
    rw [← hXpow p, ← hXpow p₀, ← map_mul, ← map_mul, ← hpoly₂, hpoly₁]
  have hinv_p : (∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
      (∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ laurentVar_neg_mul_self i (p : ℤ)
  have hinv_p₀ : (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
      (∏ i : Fin n, laurentVar (R := R) i (p₀ : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ laurentVar_neg_mul_self i (p₀ : ℤ)
  calc (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
        toLaurentAlgHom (diagramSchurPoly n R μ₀)
      = (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
          (((∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
            (∏ i : Fin n, laurentVar (R := R) i (p : ℤ))) *
            toLaurentAlgHom (diagramSchurPoly n R μ₀)) := by
        rw [hinv_p, one_mul]
    _ = (∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
          (((∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
            (∏ i : Fin n, laurentVar (R := R) i (p₀ : ℤ))) *
            toLaurentAlgHom (diagramSchurPoly n R μ)) := by
        have hstep : (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
            (((∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
              (∏ i : Fin n, laurentVar (R := R) i (p : ℤ))) *
              toLaurentAlgHom (diagramSchurPoly n R μ₀)) =
            (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
              ((∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
                ((∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) *
                  toLaurentAlgHom (diagramSchurPoly n R μ₀))) := by ring
        rw [hstep, heq]
        ring
    _ = (∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
          toLaurentAlgHom (diagramSchurPoly n R μ) := by
        rw [hinv_p₀, one_mul]

/-- **Agreement with polynomial Schur functions**: for any Young diagram `μ` with at most `n` rows,
`schurLaurent n R (fun i ↦ (μ.rowLen i : ℤ)) = toLaurentAlgHom (diagramSchurPoly n R μ)`. -/
theorem schurLaurent_of_youngDiagram (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    schurLaurent n R (fun i : Fin n ↦ (μ.rowLen i : ℤ)) =
      toLaurentAlgHom (diagramSchurPoly n R μ) := by
  have hanti : StrictAnti (schurBeta (fun i : Fin n ↦ (μ.rowLen i : ℤ)) ∘ Equiv.refl (Fin n)) := by
    intro i j hij
    have hle : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j hij.le
    have hi := i.isLt
    have hj := j.isLt
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [Function.comp_apply, Equiv.refl_apply, schurBeta_apply]
    omega
  have hinj : Function.Injective (schurBeta (fun i : Fin n ↦ (μ.rowLen i : ℤ))) := hanti.injective
  rw [schurLaurent_eq_of_shift hinj hanti 0 μ hμ fun i ↦ by simp [schurBeta_apply]]
  simp

/-- Permuting the staircase-shifted sequence `schurBeta` by `τ : Equiv.Perm (Fin n)` multiplies
`schurLaurent` by `Equiv.Perm.sign τ`. -/
theorem schurLaurent_of_schurBeta_comp_perm {lam lam' : Fin n → ℤ} (τ : Equiv.Perm (Fin n))
    (hβ : schurBeta lam' = schurBeta lam ∘ τ) :
    schurLaurent n R lam' = Equiv.Perm.sign τ • schurLaurent n R lam := by
  by_cases hinj : Function.Injective (schurBeta lam)
  · have hinj' : Function.Injective (schurBeta lam') := hβ ▸ hinj.comp τ.injective
    let σ := Tuple.sortDesc (schurBeta lam)
    have hanti' : StrictAnti (schurBeta lam' ∘ (τ.symm * σ)) := by
      have heq : schurBeta lam' ∘ (τ.symm * σ) = schurBeta lam ∘ σ := by
        ext i; simp [hβ, Equiv.Perm.mul_def]
      rw [heq]; exact hinj.strictAnti_sortDesc
    rw [schurLaurent_of_injective hinj,
      schurLaurent_eq_of_shift hinj' hanti' (schurCanonicalShift lam) (schurShiftedDiagram hinj)
        (colLen_schurShiftedDiagram_le hinj) fun i ↦ by
          rw [rowLen_schurShiftedDiagram]
          have hβ_eval : schurBeta lam' ((τ.symm * σ) i) = schurBeta lam (σ i) := by
            have := congrFun hβ ((τ.symm * σ) i)
            simpa [Equiv.Perm.mul_def] using this
          rw [hβ_eval]]
    have hinv : Equiv.Perm.sign τ⁻¹ = Equiv.Perm.sign τ := Equiv.Perm.sign_inv τ
    change Equiv.Perm.sign (τ⁻¹ * σ) • _ = _
    rw [map_mul, hinv, mul_smul]
  · have hinj' : ¬ Function.Injective (schurBeta lam') := fun h' ↦
      hinj (by
        have hcomp : schurBeta lam = schurBeta lam' ∘ τ.symm := by ext i; simp [hβ]
        rw [hcomp]; exact h'.comp τ.symm.injective)
    rw [schurLaurent_of_not_injective hinj, schurLaurent_of_not_injective hinj', smul_zero]

/-- **Shift equivariance**: adding a constant `c : ℤ` to every part of `lam` multiplies
`schurLaurent` by `∏ i, X_i ^ c`. -/
theorem schurLaurent_add_const (lam : Fin n → ℤ) (c : ℤ) :
    schurLaurent n R (fun i ↦ lam i + c) =
      (∏ i : Fin n, laurentVar (R := R) i c) * schurLaurent n R lam := by
  have hβ_shift : ∀ i : Fin n, schurBeta (fun j ↦ lam j + c) i = schurBeta lam i + c := fun i ↦ by
    simp only [schurBeta_apply]; ring
  have hinj_iff : Function.Injective (schurBeta (fun j ↦ lam j + c)) ↔
      Function.Injective (schurBeta lam) :=
    ⟨fun h i j hij ↦ h (by rw [hβ_shift, hβ_shift, hij]),
     fun h i j hij ↦ h (by rw [hβ_shift, hβ_shift] at hij; omega)⟩
  by_cases hinj : Function.Injective (schurBeta lam)
  · have hinj' : Function.Injective (schurBeta (fun j ↦ lam j + c)) := hinj_iff.mpr hinj
    let σ := Tuple.sortDesc (schurBeta lam)
    have hanti' : StrictAnti (schurBeta (fun j ↦ lam j + c) ∘ σ) := fun i j hij ↦ by
      have hstep : schurBeta lam (σ j) < schurBeta lam (σ i) := hinj.strictAnti_sortDesc hij
      simp only [Function.comp_apply]
      rw [hβ_shift, hβ_shift]; omega
    set p₀ := schurCanonicalShift lam
    set p₁ := p₀ + (-c).toNat
    let f : Fin n → ℕ := fun i ↦
      (((schurShiftedDiagram hinj).rowLen i : ℤ) + c + ((-c).toNat : ℤ)).toNat
    have hf_anti : Antitone f := fun i j hij ↦ by
      have := (schurShiftedDiagram hinj).rowLen_anti i j hij
      dsimp only [f]; omega
    let μ₁ := YoungDiagram.ofRowLensFin f hf_anti
    have hμ₁_col : μ₁.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    have hμ₁_row : ∀ i : Fin n, (μ₁.rowLen i : ℤ) =
        schurBeta (fun j ↦ lam j + c) (σ i) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) + (p₁ : ℤ) := by
      intro i
      rw [YoungDiagram.rowLen_ofRowLensFin]
      have h0 := nonneg_add_schurCanonicalShift lam i
      have hr0 := rowLen_schurShiftedDiagram hinj i
      dsimp only [f, p₁, σ] at hr0 ⊢
      rw [hβ_shift]
      omega
    set m : ℕ := (c + ((-c).toNat : ℤ)).toNat
    have hμ₁_add : ∀ j < n, μ₁.rowLen j = (schurShiftedDiagram hinj).rowLen j + m := by
      intro j hj
      let jf : Fin n := ⟨j, hj⟩
      have h1 : μ₁.rowLen j = f jf := YoungDiagram.rowLen_ofRowLensFin _ _ jf
      have hval : (jf : ℕ) = j := rfl
      rw [h1]
      dsimp only [f, m]
      rw [hval]
      omega
    rw [schurLaurent_of_injective hinj,
      schurLaurent_eq_of_shift hinj' hanti' p₁ μ₁ hμ₁_col hμ₁_row,
      diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
        (colLen_schurShiftedDiagram_le hinj) hμ₁_col hμ₁_add,
      map_mul, ← Finset.prod_pow, map_prod]
    have hXpow : (∏ i : Fin n,
        toLaurentAlgHom ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m)) =
        ∏ i : Fin n, laurentVar (R := R) i (m : ℤ) :=
      Finset.prod_congr rfl fun i _ ↦ toLaurentAlgHom_X_pow i m
    rw [hXpow, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← laurentVar_add, ← laurentVar_add]
    congr 1
    dsimp only [p₁, m]
    omega
  · rw [schurLaurent_of_not_injective hinj,
      schurLaurent_of_not_injective (mt hinj_iff.mp hinj), mul_zero]

/-! ### Column Reduction and Jacobi–Trudi Identities -/

private noncomputable def jtInterpMatrix (r : ℕ) (lam : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
  Matrix.of fun a b ↦ hsymmFinset (suffixFinset n (min r b)) (lam a - (a : ℤ) + (b : ℤ))

private theorem det_jtInterpMatrix_step {r : ℕ} (hr : r + 1 < n) (lam : Fin n → ℤ) :
    (jtInterpMatrix (R := R) (r + 1) lam).det = (jtInterpMatrix (R := R) r lam).det := by
  let x : AddMonoidAlgebra R (Fin n →₀ ℤ) := laurentVar ⟨r, by omega⟩ 1
  let U : Matrix (Fin n) (Fin n) (AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
    Matrix.of fun k b ↦
      (if k = b then 1 else 0) - if r < (b : ℕ) ∧ (k : ℕ) + 1 = (b : ℕ) then x else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U) fun k b hbk ↦ ?_]
    · exact Finset.prod_eq_one fun i _ ↦ by simp [U]
    · have hbk_val : (b : ℕ) < (k : ℕ) := hbk
      have hne1 : k ≠ b := ne_of_gt hbk
      have hne2 : ¬ (r < (b : ℕ) ∧ (k : ℕ) + 1 = (b : ℕ)) := by omega
      simp [U, hne1, hne2]
  have hmul : jtInterpMatrix (R := R) r lam * U = jtInterpMatrix (R := R) (r + 1) lam := by
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply]
    simp only [jtInterpMatrix, U, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hrb : r < (b : ℕ)
    · have hb_pos : 1 ≤ (b : ℕ) := by omega
      let b_pred : Fin n := ⟨(b : ℕ) - 1, by omega⟩
      have hsum : (∑ k : Fin n,
          if r < (b : ℕ) ∧ (k : ℕ) + 1 = (b : ℕ) then
            hsymmFinset (R := R) (suffixFinset n (min r (k : ℕ))) (lam a - (a : ℤ) + (k : ℤ)) * x
          else 0) =
          hsymmFinset (R := R) (suffixFinset n r) (lam a - (a : ℤ) + (b : ℤ) - 1) * x := by
        rw [Finset.sum_eq_single b_pred]
        · have hcond : r < (b : ℕ) ∧ (b_pred : ℕ) + 1 = (b : ℕ) := ⟨hrb, by simp [b_pred]; omega⟩
          have hmin : min r (b_pred : ℕ) = r := by simp [b_pred]; omega
          have harg : lam a - (a : ℤ) + (b_pred : ℤ) = lam a - (a : ℤ) + (b : ℤ) - 1 := by
            simp [b_pred]; omega
          rw [ite_eq_left hcond, hmin, harg]
        · intro k _ hk_ne
          refine ite_eq_right fun hk_cond ↦ hk_ne (Fin.ext ?_)
          simp only [b_pred]; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmin1 : min r (b : ℕ) = r := by omega
      have hmin2 : min (r + 1) (b : ℕ) = r + 1 := by omega
      have hne_s : (suffixFinset n (r + 1)).Nonempty := ⟨⟨r + 1, hr⟩, by simp⟩
      have hnot_s : (⟨r, by omega⟩ : Fin n) ∉ suffixFinset n (r + 1) := by simp
      have hrec := hsymmFinset_insert (R := R) hne_s hnot_s (lam a - (a : ℤ) + (b : ℤ))
      rw [← suffixFinset_eq_insert (by omega)] at hrec
      rw [hsum, hmin1, hmin2, hrec, mul_comm _ x]
      ring
    · have hsum0 : (∑ k : Fin n,
          if r < (b : ℕ) ∧ (k : ℕ) + 1 = (b : ℕ) then
            hsymmFinset (R := R) (suffixFinset n (min r (k : ℕ))) (lam a - (a : ℤ) + (k : ℤ)) * x
          else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hrb hk.1
      have hmin : min r (b : ℕ) = min (r + 1) (b : ℕ) := by omega
      rw [hsum0, sub_zero, hmin]
  rw [← hmul, Matrix.det_mul, hU_det, mul_one]

/-- Column-reduction identity equating the full Jacobi–Trudi determinant with the
variable-restricted triangular Jacobi–Trudi determinant for every `lam : Fin n → ℤ`. -/
theorem det_hsymmLaurent_eq_det_hsymmFinset_suffix (lam : Fin n → ℤ) :
    (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ))).det =
      (Matrix.of fun a b : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n b) (lam a - (a : ℤ) + (b : ℤ))).det := by
  rcases le_or_gt n 1 with hn | hn
  · have hmat : (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ))) =
        Matrix.of fun a b : Fin n ↦
          hsymmFinset (R := R) (suffixFinset n b) (lam a - (a : ℤ) + (b : ℤ)) := by
      ext a b
      have hb0 : (b : ℕ) = 0 := by have := b.isLt; omega
      simp [hb0, hsymmLaurent_def]
    rw [hmat]
  · have h0 : (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ))) =
        jtInterpMatrix 0 lam := by
      ext a b; simp [jtInterpMatrix, hsymmLaurent_def]
    have hlast : (Matrix.of fun a b : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n b) (lam a - (a : ℤ) + (b : ℤ))) =
        jtInterpMatrix (n - 1) lam := by
      ext a b
      have hb := b.isLt
      have hmin : min (n - 1) (b : ℕ) = (b : ℕ) := by omega
      simp [jtInterpMatrix, hmin]
    rw [h0, hlast]
    have hchain : ∀ r ≤ n - 1,
        (jtInterpMatrix (R := R) r lam).det = (jtInterpMatrix (R := R) 0 lam).det := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih => rw [det_jtInterpMatrix_step (by omega), ih (by omega)]
    exact (hchain (n - 1) le_rfl).symm

private theorem det_hsymmFinset_suffix_add_one (lam : Fin n → ℤ) :
    (Matrix.of fun a b : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n b) (lam a + 1 - (a : ℤ) + (b : ℤ))).det =
      (∏ b : Fin n, laurentVar (R := R) b 1) *
        (Matrix.of fun a b : Fin n ↦
          hsymmFinset (R := R) (suffixFinset n b) (lam a - (a : ℤ) + (b : ℤ))).det := by
  let V : Matrix (Fin n) (Fin n) (AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
    Matrix.of fun k b ↦
      (if k = b then laurentVar (R := R) b 1 else 0) +
        if (k : ℕ) = (b : ℕ) + 1 then 1 else 0
  have hV_det : V.det = ∏ b : Fin n, laurentVar (R := R) b 1 := by
    rw [Matrix.det_of_isLowerTriangular V fun k b (hkb : k < b) ↦ ?_]
    · exact Finset.prod_congr rfl fun b _ ↦ by simp [V]
    · have hkb_val : (k : ℕ) < (b : ℕ) := hkb
      have hne1 : k ≠ b := ne_of_lt hkb
      have hne2 : ¬ ((k : ℕ) = (b : ℕ) + 1) := by omega
      simp [V, hne1, hne2]
  have hmul : (Matrix.of fun a b : Fin n ↦
      hsymmFinset (R := R) (suffixFinset n b) (lam a - (a : ℤ) + (b : ℤ))) * V =
      Matrix.of fun a b : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n b) (lam a + 1 - (a : ℤ) + (b : ℤ)) := by
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply]
    simp only [V, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hb := b.isLt
    by_cases hb1 : (b : ℕ) + 1 < n
    · let b_succ : Fin n := ⟨(b : ℕ) + 1, hb1⟩
      have hsum : (∑ k : Fin n,
          if (k : ℕ) = (b : ℕ) + 1 then
            hsymmFinset (R := R) (suffixFinset n k) (lam a - (a : ℤ) + (k : ℤ))
          else 0) =
          hsymmFinset (R := R) (suffixFinset n ((b : ℕ) + 1)) (lam a + 1 - (a : ℤ) + (b : ℤ)) := by
        rw [Finset.sum_eq_single b_succ]
        · have hcond : (b_succ : ℕ) = (b : ℕ) + 1 := rfl
          have harg : lam a - (a : ℤ) + (b_succ : ℤ) = lam a + 1 - (a : ℤ) + (b : ℤ) := by
            simp only [b_succ]; push_cast; ring
          rw [ite_eq_left hcond, harg]
        · intro k _ hk_ne
          exact ite_eq_right fun hk ↦ hk_ne (Fin.ext (by simp [b_succ]; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hne_s : (suffixFinset n ((b : ℕ) + 1)).Nonempty := ⟨b_succ, by simp [b_succ]⟩
      have hnot_s : b ∉ suffixFinset n ((b : ℕ) + 1) := by simp
      have hrec := hsymmFinset_insert (R := R) hne_s hnot_s (lam a + 1 - (a : ℤ) + (b : ℤ))
      have harg_sub : lam a + 1 - (a : ℤ) + (b : ℤ) - 1 = lam a - (a : ℤ) + (b : ℤ) := by ring
      have hb_ins : suffixFinset n (b : ℕ) = insert b (suffixFinset n ((b : ℕ) + 1)) :=
        suffixFinset_eq_insert hb
      rw [← hb_ins, harg_sub] at hrec
      rw [hsum, hrec, mul_comm, add_comm]
    · have hsum0 : (∑ k : Fin n,
          if (k : ℕ) = (b : ℕ) + 1 then
            hsymmFinset (R := R) (suffixFinset n k) (lam a - (a : ℤ) + (k : ℤ))
          else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ by have := k.isLt; omega
      have hsing : suffixFinset n (b : ℕ) = {b} := by
        ext j; simp only [mem_suffixFinset, Finset.mem_singleton, Fin.ext_iff]
        have := j.isLt; omega
      rw [hsum0, add_zero, hsing, hsymmFinset_singleton, hsymmFinset_singleton, ← laurentVar_add]
      congr 1; ring
  rw [← hmul, Matrix.det_mul, hV_det, mul_comm]

private theorem det_hsymmLaurent_add_nat (lam : Fin n → ℤ) (p : ℕ) :
    (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a + (p : ℤ) - (a : ℤ) + (b : ℤ))).det =
      (∏ b : Fin n, laurentVar (R := R) b (p : ℤ)) *
        (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ))).det := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hstep := det_hsymmFinset_suffix_add_one (R := R) (fun a ↦ lam a + (p : ℤ))
    rw [← det_hsymmLaurent_eq_det_hsymmFinset_suffix,
      ← det_hsymmLaurent_eq_det_hsymmFinset_suffix] at hstep
    have hmat : (Matrix.of fun a b : Fin n ↦
        hsymmLaurent n R (lam a + ((p + 1 : ℕ) : ℤ) - (a : ℤ) + (b : ℤ))) =
        Matrix.of fun a b : Fin n ↦
          hsymmLaurent n R (lam a + (p : ℤ) + 1 - (a : ℤ) + (b : ℤ)) := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.of_apply]
      congr 1; push_cast; ring
    rw [hmat, hstep, ih, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [← laurentVar_add]; congr 1; push_cast; ring

/-- **Jacobi–Trudi identity for extended Schur Laurent polynomials** (`0`-indexed form): for every
`lam : Fin n → ℤ`,
`schurLaurent n R lam = det_{0 ≤ a, b < n} (hsymmLaurent n R (lam a - a + b))`. -/
theorem schurLaurent_eq_det_hsymmLaurent (lam : Fin n → ℤ) :
    schurLaurent n R lam =
      (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ))).det := by
  by_cases hinj : Function.Injective (schurBeta lam)
  · let σ := Tuple.sortDesc (schurBeta lam)
    let p₀ := schurCanonicalShift lam
    let μ₀ := schurShiftedDiagram hinj
    have hμ₀_jt : toLaurentAlgHom (diagramSchurPoly n R μ₀) =
        (Matrix.of fun a b : Fin n ↦
          hsymmLaurent n R ((μ₀.rowLen a : ℤ) - (a : ℤ) + (b : ℤ))).det := by
      rw [diagramSchurPoly_eq_det_hsymmInt n μ₀ (colLen_schurShiftedDiagram_le hinj),
        AlgHom.map_det]
      congr 1
      refine Matrix.ext fun a b ↦ ?_
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      have ha := a.isLt
      have hgt : -(n : ℤ) < (μ₀.rowLen a : ℤ) - ((a : ℕ) : ℤ) + ((b : ℕ) : ℤ) := by omega
      exact (hsymmLaurent_eq_toLaurentAlgHom_hsymmInt hgt).symm
    let nu : Fin n → ℤ := fun a ↦ schurBeta lam (σ a) - ((n - 1 - (a : ℕ) : ℕ) : ℤ)
    have hrow_eq : (Matrix.of fun a b : Fin n ↦
        hsymmLaurent n R ((μ₀.rowLen a : ℤ) - (a : ℤ) + (b : ℤ))) =
        Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (nu a + (p₀ : ℤ) - (a : ℤ) + (b : ℤ)) := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.of_apply, μ₀, p₀, nu, σ]
      rw [rowLen_schurShiftedDiagram]
    have hperm : (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (nu a - (a : ℤ) + (b : ℤ))).det =
        Equiv.Perm.sign σ •
          (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ))).det := by
      rw [Units.smul_def, zsmul_eq_mul, ← Matrix.det_permute]
      congr 1
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, nu, schurBeta_apply]
      congr 1
      have ha := a.isLt
      have hσa := (σ a).isLt
      omega
    rw [schurLaurent_of_injective hinj, hμ₀_jt, hrow_eq, det_hsymmLaurent_add_nat, ← mul_assoc,
      ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ ↦ laurentVar_neg_mul_self i (p₀ : ℤ), one_mul, hperm,
      ← mul_smul, Int.units_mul_self, one_smul]
  · rw [schurLaurent_of_not_injective hinj]
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
    refine (Matrix.det_zero_of_row_eq hij_ne (funext fun b ↦ ?_)).symm
    simp only [Matrix.of_apply]
    congr 1
    simp only [schurBeta_apply] at hij_eq
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- **Jacobi–Trudi identity in reversed `(k_n, ..., k_1)` indexing**: for any `k : Fin n → ℤ`,
`schurLaurent n R (k ∘ Fin.rev) = det_{0 ≤ i, j < n} (hsymmLaurent n R (k i + i - j))`. -/
theorem schurLaurent_comp_rev_eq_det_hsymmLaurent (k : Fin n → ℤ) :
    schurLaurent n R (k ∘ Fin.rev) =
      (Matrix.of fun i j : Fin n ↦ hsymmLaurent n R (k i + (i : ℤ) - (j : ℤ))).det := by
  rw [schurLaurent_eq_det_hsymmLaurent,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm
      (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R ((k ∘ Fin.rev) a - (a : ℤ) + (b : ℤ)))]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, Fin.revPerm_apply,
    Fin.rev_rev]
  have hi_rev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
  have hj_rev : (j.rev : ℕ) = n - ((j : ℕ) + 1) := Fin.val_rev j
  have hi := i.isLt
  have hj := j.isLt
  congr 1; omega

/-- **Variable-restricted triangular Jacobi–Trudi identity** (`0`-indexed form): for every
`lam : Fin n → ℤ`,
`schurLaurent n R lam = det_{0 ≤ a, b < n} (h_{lam a - a + b}(X_b, ..., X_{n-1}))`. -/
theorem schurLaurent_eq_det_hsymmFinset_suffix (lam : Fin n → ℤ) :
    schurLaurent n R lam =
      (Matrix.of fun a b : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n b) (lam a - (a : ℤ) + (b : ℤ))).det := by
  rw [schurLaurent_eq_det_hsymmLaurent, det_hsymmLaurent_eq_det_hsymmFinset_suffix]

/-- **Variable-restricted triangular Jacobi–Trudi identity in reversed `(k_n, ..., k_1)` indexing**:
for any `k : Fin n → ℤ`,
`schurLaurent n R (k ∘ Fin.rev)
  = det_{0 ≤ i, j < n} (h_{k_i + i - j}(X_{n - 1 - j}, ..., X_{n - 1}))`. -/
theorem schurLaurent_comp_rev_eq_det_hsymmFinset_suffix (k : Fin n → ℤ) :
    schurLaurent n R (k ∘ Fin.rev) =
      (Matrix.of fun i j : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n (n - 1 - (j : ℕ)))
          (k i + (i : ℤ) - (j : ℤ))).det := by
  rw [schurLaurent_eq_det_hsymmFinset_suffix,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm
      (Matrix.of fun a b : Fin n ↦
        hsymmFinset (R := R) (suffixFinset n b) ((k ∘ Fin.rev) a - (a : ℤ) + (b : ℤ)))]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, Fin.revPerm_apply,
    Fin.rev_rev]
  have hi_rev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
  have hj_rev : (j.rev : ℕ) = n - ((j : ℕ) + 1) := Fin.val_rev j
  have hi := i.isLt
  have hj := j.isLt
  have hsub : (j.rev : ℕ) = n - 1 - (j : ℕ) := by omega
  rw [hsub]
  congr 1; omega

/-! ### Bialternant Identity and Specialization at `1` -/

private theorem toLaurentAlgHom_alternant (α : Fin n → ℕ) :
    toLaurentAlgHom (alternant (Fin n) R α) =
      antisymmetrizer (∏ i : Fin n, laurentVar (R := R) i (α i : ℤ)) := by
  rw [alternant_eq_sum, map_sum, antisymmetrizer_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toLaurentAlgHom_X_pow, renameLaurent_laurentVar]

private theorem toLaurentAlgHom_alternant_staircase :
    toLaurentAlgHom (alternant (Fin n) R fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := R) i 1 - laurentVar j 1) := by
  have hdet : alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((MvPolynomial.X i : MvPolynomial (Fin n) R) - MvPolynomial.X j) := by
    rw [alternant_def]
    have hsub : (Matrix.of fun i j : Fin n ↦
        (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (n - 1 - (j : ℕ))) =
        (Matrix.vandermonde fun i : Fin n ↦
          (MvPolynomial.X (Fin.rev i) : MvPolynomial (Fin n) R)).submatrix
            Fin.revPerm Fin.revPerm := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply,
        Fin.revPerm_apply, Fin.rev_rev]
      have hj_rev : (j.rev : ℕ) = n - ((j : ℕ) + 1) := Fin.val_rev j
      have hj := j.isLt
      congr 1; omega
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde]
    rw [Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
          (fun i j ↦ (MvPolynomial.X (Fin.rev j) : MvPolynomial (Fin n) R) -
            MvPolynomial.X (Fin.rev i)),
        Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
          (fun i j ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) - MvPolynomial.X j)]
    refine Finset.prod_nbij' (fun x ↦ ⟨x.2.rev, x.1.rev⟩) (fun x ↦ ⟨x.2.rev, x.1.rev⟩)
      ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [Finset.mem_sigma, Finset.mem_Ioi, Fin.rev_lt_rev, Fin.rev_rev]
  rw [hdet, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_sub, toLaurentAlgHom_X, toLaurentAlgHom_X]

/-- **Bialternant identity for `schurLaurent`** (decreasing-staircase form): for every
`lam : Fin n → ℤ`,
`schurLaurent n R lam * ∏_{i < j} (X_i - X_j)
  = antisymmetrizer (∏ i, X_i ^ (lam i + n - 1 - i))`. -/
theorem schurLaurent_mul_vandermonde (lam : Fin n → ℤ) :
    schurLaurent n R lam *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := R) i 1 - laurentVar j 1)) =
      antisymmetrizer (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam i)) := by
  by_cases hinj : Function.Injective (schurBeta lam)
  · let σ := Tuple.sortDesc (schurBeta lam)
    let p₀ := schurCanonicalShift lam
    let μ₀ := schurShiftedDiagram hinj
    rw [schurLaurent_of_injective hinj, ← toLaurentAlgHom_alternant_staircase,
      Units.smul_def, smul_mul_assoc, mul_assoc, ← map_mul,
      diagramSchurPoly_mul_alternant n μ₀ (colLen_schurShiftedDiagram_le hinj),
      toLaurentAlgHom_alternant]
    have hshift_anti : (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) *
        antisymmetrizer (∏ i : Fin n, laurentVar (R := R) i (μ₀.betaNumber n i : ℤ)) =
        antisymmetrizer (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam (σ i))) := by
      rw [antisymmetrizer_apply, antisymmetrizer_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [mul_smul_comm, map_prod, map_prod]
      congr 1
      have hperm_prod : (∏ i : Fin n, laurentVar (R := R) i (-(p₀ : ℤ))) =
          ∏ i : Fin n, laurentVar (R := R) (τ i) (-(p₀ : ℤ)) :=
        (Equiv.prod_comp τ fun j ↦ laurentVar (R := R) j (-(p₀ : ℤ))).symm
      rw [hperm_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [renameLaurent_laurentVar, renameLaurent_laurentVar, ← laurentVar_add]
      congr 1
      have hβ : (μ₀.betaNumber n i : ℤ) = (μ₀.rowLen i : ℤ) + ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by
        rw [YoungDiagram.betaNumber_def]; push_cast; ring
      rw [hβ, rowLen_schurShiftedDiagram]
      ring
    have hperm_var : (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam (σ i))) =
        renameLaurent σ.symm (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam i)) := by
      rw [map_prod, ← Equiv.prod_comp σ fun j ↦
        renameLaurent σ.symm (laurentVar (R := R) j (schurBeta lam j))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    have hsign_symm : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ :=
      Equiv.Perm.sign_inv σ
    rw [← Units.smul_def, hshift_anti, hperm_var, antisymmetrizer_renameLaurent, hsign_symm,
      ← mul_smul, Int.units_mul_self, one_smul]
  · rw [schurLaurent_of_not_injective hinj, zero_mul]
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
    refine (antisymmetrizer_eq_zero_of_renameLaurent_swap hij_ne ?_).symm
    rw [map_prod, ← Equiv.prod_comp (Equiv.swap i j)
      (fun k ↦ laurentVar (R := R) k (schurBeta lam k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [renameLaurent_laurentVar]
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left, hij_eq]
    · by_cases hkj : k = j
      · subst hkj; rw [Equiv.swap_apply_right, hij_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- `schurLaurent` is symmetric under all variable permutations `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem renameLaurent_schurLaurent (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℤ) :
    renameLaurent σ (schurLaurent n R lam) = schurLaurent n R lam := by
  rw [schurLaurent_eq_det_hsymmLaurent]
  have h := AlgHom.map_det (renameLaurent (R := R) σ).toAlgHom
    (Matrix.of fun a b : Fin n ↦ hsymmLaurent n R (lam a - (a : ℤ) + (b : ℤ)))
  simp only [AlgEquiv.coe_toAlgHom, AlgHom.mapMatrix_apply] at h
  rw [h]
  congr 1
  exact Matrix.ext fun a b ↦ by simp

/-- **Bialternant identity in reversed `(k_n, ..., k_1)` indexing**: for any `k : Fin n → ℤ`,
`schurLaurent n R (k ∘ Fin.rev) * ∏_{i < j} (X_j - X_i)
  = antisymmetrizer (∏ i, X_i ^ (k i + i))`. -/
theorem schurLaurent_comp_rev_mul_vandermonde (k : Fin n → ℤ) :
    schurLaurent n R (k ∘ Fin.rev) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := R) j 1 - laurentVar i 1)) =
      antisymmetrizer (∏ i : Fin n, laurentVar (R := R) i (k i + (i : ℤ))) := by
  have hvand_rev : renameLaurent Fin.revPerm
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := R) i 1 - laurentVar j 1)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := R) j 1 - laurentVar i 1) := by
    rw [map_prod]
    simp_rw [map_prod, map_sub, renameLaurent_laurentVar, Fin.revPerm_apply]
    rw [Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
          (fun i j ↦ laurentVar (R := R) i.rev 1 - laurentVar j.rev 1),
        Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
          (fun i j ↦ laurentVar (R := R) j 1 - laurentVar i 1)]
    refine Finset.prod_nbij' (fun x ↦ ⟨x.2.rev, x.1.rev⟩) (fun x ↦ ⟨x.2.rev, x.1.rev⟩)
      ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [Finset.mem_sigma, Finset.mem_Ioi, Fin.rev_lt_rev, Fin.rev_rev]
  have h := congrArg (renameLaurent (R := R) Fin.revPerm)
    (schurLaurent_mul_vandermonde (R := R) (k ∘ Fin.rev))
  rw [map_mul, renameLaurent_schurLaurent, hvand_rev, renameLaurent_antisymmetrizer,
    ← antisymmetrizer_renameLaurent] at h
  rw [h]
  congr 1
  rw [map_prod, ← Equiv.prod_comp Fin.revPerm fun i ↦ laurentVar (R := R) i (k i + (i : ℤ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [renameLaurent_laurentVar, schurBeta_apply]
  simp only [Function.comp_apply, Fin.revPerm_apply]
  have hi_rev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
  have hi := i.isLt
  congr 1; omega

/-- **Specialization of `schurLaurent` at `1`**: evaluating `schurLaurent n R lam` at the all-ones
tuple `1 : Fin n → Rˣ` yields `0` if `schurBeta lam` is not injective, and otherwise
`sgn(σ) • (Nat.card (BoundedSSYT n (schurShiftedDiagram h)) : R)`. -/
theorem evalLaurent_one_schurLaurent (lam : Fin n → ℤ) :
    evalLaurent (fun _ : Fin n ↦ (1 : Rˣ)) (schurLaurent n R lam) =
      if h : Function.Injective (schurBeta lam) then
        Equiv.Perm.sign (Tuple.sortDesc (schurBeta lam)) •
          (Nat.card (BoundedSSYT n (schurShiftedDiagram h)) : R)
      else 0 := by
  by_cases h : Function.Injective (schurBeta lam)
  · simp only [h, ↓reduceDIte]
    rw [schurLaurent_of_injective h, Units.smul_def, Units.smul_def, map_zsmul,
      map_mul, map_prod]
    have hp1 : (∏ i : Fin n,
        evalLaurent (fun _ : Fin n ↦ (1 : Rˣ))
          (laurentVar (R := R) i (-(schurCanonicalShift lam : ℤ)))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp
    rw [hp1, one_mul, evalLaurent_toLaurentAlgHom]
    have haeval : MvPolynomial.aeval (fun _ : Fin n ↦ (1 : R))
        (diagramSchurPoly n R (schurShiftedDiagram h)) =
        MvPolynomial.eval (fun _ : Fin n ↦ (1 : R))
          (diagramSchurPoly n R (schurShiftedDiagram h)) := rfl
    rw [Units.val_one, haeval, eval_one_diagramSchurPoly_eq_card_boundedSSYT]
  · simp [h, schurLaurent_of_not_injective h]

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, `schurLaurent 2 R ![-1, -1]` is
nonzero (equal to `X_0⁻¹ X_1⁻¹`), whereas `schurLaurent 2 R ![0, 1] = 0` because
`0 + 1 = 1 + 0`. -/
theorem exists_schurLaurent_witness [Nontrivial R] :
    schurLaurent 2 R ![-1, -1] ≠ 0 ∧ schurLaurent 2 R ![0, 1] = 0 := by
  refine ⟨?_, schurLaurent_of_not_injective fun h ↦ ?_⟩
  · have hshift := schurLaurent_add_const (R := R) (n := 2) (fun _ ↦ (-1 : ℤ)) 1
    have hlam : (fun i : Fin 2 ↦ (-1 : ℤ) + 1) =
        fun i : Fin 2 ↦ ((⊥ : YoungDiagram).rowLen i : ℤ) := by
      ext i
      have h0 : (⊥ : YoungDiagram).rowLen i = 0 :=
        Nat.eq_zero_of_not_pos fun hp ↦
          YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
      simp [h0]
    have hbotc : (⊥ : YoungDiagram).colLen 0 ≤ 2 := by
      have h0 : (⊥ : YoungDiagram).colLen 0 = 0 :=
        Nat.eq_zero_of_not_pos fun hp ↦
          YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr hp)
      omega
    rw [hlam, schurLaurent_of_youngDiagram ⊥ hbotc, diagramSchurPoly_bot, map_one] at hshift
    have hvec : (![-1, -1] : Fin 2 → ℤ) = fun _ ↦ -1 := by ext i; fin_cases i <;> rfl
    rw [hvec]
    intro hzero
    rw [hzero, mul_zero] at hshift
    exact one_ne_zero hshift
  · have h01 : schurBeta (![0, 1] : Fin 2 → ℤ) 0 = schurBeta (![0, 1] : Fin 2 → ℤ) 1 := by decide
    exact absurd (h h01) (by decide)

end TauCeti
