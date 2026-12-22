module

public import PaperLib.InformationTheory.Coding.TwistedReedSolomon.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.PrimeField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subfield-Chain MDS Criteria and Multiplicative-Subgroup Duality for Twisted Reed–Solomon Codes

This module establishes the foundational structural theorems for Twisted Reed–Solomon
(`PaperLib.InformationTheory.Coding.trsCode`) and Twisted Generalized Reed–Solomon
(`PaperLib.InformationTheory.Coding.tgrsCode`) evaluation codes introduced by Beelen, Puchinger,
and Rosenkilde (2017, 2022) and extended to subgroup duality by Huang, Yue, and Niu (2021), proved
under standard Lean axioms:

1. **Zero-twist MDS specialization**: when `ℓ = 0`, `tgrsCode` and `trsCode` reduce to Generalized
   Reed–Solomon and Reed–Solomon codes and are Maximum Distance Separable (`IsMDS`) with minimum
   Hamming distance `n - k + 1` whenever `1 ≤ k ≤ n`.
2. **Subfield-chain MDS criterion**: when the evaluation points `α_0, …, α_{n - 1}` lie in a base
   subfield `K_0` and the twist coefficients `η_0, …, η_{ℓ - 1}` ascend strictly through a tower
   of subfields `K_0 ≤ K_1 ≤ ⋯ ≤ K_ℓ ≤ F` (`η_j ∈ K_{j + 1} \ K_j`), every `k × k` evaluation
   submatrix has nonzero determinant, so `trsCode α k t h η` is an `[n, k, n - k + 1]` MDS code.
3. **Multiplicative-subgroup Euclidean duality and LCD parity-check criterion**: when `α` enumerates
   a finite multiplicative subgroup `G ≤ Fˣ` of order `n`, character power-sum orthogonality modulo
   `n` identifies `(trsCode α k t h η).euclideanDual` explicitly as the TGRS code with dual
   multipliers `trsDualMultiplier hα hG`, complemented twists and hooks `k - h` and `n - k - t`,
   and negated twist coefficients `-η`. For full-hook TRS codes (`h j = j.1`), factoring the
   resulting explicit parity-check matrix through the square Vandermonde matrix yields a sparse
   coefficient-matrix criterion for the linear complementary dual (`_root_.Submodule.IsLCD`)
   property.
4. **Concrete positive and sharpness witnesses**: an explicit `[5, 2, 4]` MDS TRS code over
   `GaloisField 5 2` with twist coefficient outside the prime subfield `⊥`, and a sharpness witness
   showing failure of MDS when the twist coefficient lies in `⊥`.

## Main definitions

* `PaperLib.InformationTheory.Coding.trsEvalSquareMatrix`: square `k × k` twisted evaluation
  matrix at `β : Fin k → F`.
* `PaperLib.InformationTheory.Coding.trsDualMultiplier`: subgroup dual column multiplier
  `α_i / n ∈ Fˣ`.
* `PaperLib.InformationTheory.Coding.trsSubgroupParityCheckMatrix`,
  `PaperLib.InformationTheory.Coding.trsSubgroupParityCheckCoeffMatrix`: explicit `(n - k) × n`
  parity-check matrix for full-hook subgroup TRS codes and its sparse Vandermonde coefficient
  matrix.

## Main results

* `PaperLib.InformationTheory.Coding.isMDS_tgrsCode_zero`,
  `PaperLib.InformationTheory.Coding.isMDS_trsCode_zero`,
  `PaperLib.InformationTheory.Coding.hammingMinDist_trsCode_zero`: MDS optimality and exact minimum
  Hamming distance in the zero-twist specialization.
* `PaperLib.InformationTheory.Coding.trsEvalSquareMatrix_def`,
  `PaperLib.InformationTheory.Coding.trsEvalSquareMatrix_apply`,
  `PaperLib.InformationTheory.Coding.submatrix_trsGeneratorMatrix_eq_transpose_trsEvalSquareMatrix`,
  `PaperLib.InformationTheory.Coding.det_trsEvalSquareMatrix_ne_zero`,
  `PaperLib.InformationTheory.Coding.isMDS_iff_forall_submatrix_det_ne_zero`,
  `PaperLib.InformationTheory.Coding.isMDS_trsCode_of_subfieldChain`,
  `PaperLib.InformationTheory.Coding.hammingMinDist_trsCode_of_subfieldChain`,
  `PaperLib.InformationTheory.Coding.isMDS_trsCode_of_finiteSubfieldChain`: square twisted
  evaluation matrices, generator-minor MDS criterion, nonvanishing of `k × k` minors over subfield
  towers, and the subfield-chain MDS theorems.
* `PaperLib.InformationTheory.Coding.one_le_of_subgroup`,
  `PaperLib.InformationTheory.Coding.apply_ne_zero_of_subgroup`,
  `PaperLib.InformationTheory.Coding.pow_card_eq_one_of_subgroup`,
  `PaperLib.InformationTheory.Coding.natCast_ne_zero_of_subgroup`,
  `PaperLib.InformationTheory.Coding.sum_pow_of_subgroup`,
  `PaperLib.InformationTheory.Coding.trsDualMultiplier_def`,
  `PaperLib.InformationTheory.Coding.coe_trsDualMultiplier`,
  `PaperLib.InformationTheory.Coding.euclideanDual_trsCode_of_subgroup`: finite multiplicative
  subgroup power-sum vanishing, subgroup dual multipliers, and explicit Euclidean duality for TRS
  codes.
* `PaperLib.InformationTheory.Coding.trsSubgroupParityCheckMatrix_def`,
  `PaperLib.InformationTheory.Coding.trsSubgroupParityCheckMatrix_apply`,
  `PaperLib.InformationTheory.Coding.trsSubgroupParityCheckCoeffMatrix_def`,
  `PaperLib.InformationTheory.Coding.trsSubgroupParityCheckCoeffMatrix_apply`,
  `PaperLib.InformationTheory.Coding.isParityCheckMatrix_trsSubgroupParityCheckMatrix`,
  `PaperLib.InformationTheory.Coding.isLCD_trsCode_iff_forall_vecMul_eq_zero`, and
`PaperLib.InformationTheory.Coding.trsSubgroupParityCheckMatrix_eq_smul_coeffMatrix_mul_vandermonde`
  (Vandermonde factorization of the subgroup parity-check matrix): explicit subgroup parity-check
  matrix, Vandermonde coefficient factorization, and sparse kernel criterion for full-hook LCD TRS
  codes.
* `PaperLib.InformationTheory.Coding.exists_isMDS_trsCode_galoisField_five_two`,
  `PaperLib.InformationTheory.Coding.not_isMDS_trsCode_galoisField_five_two_neg_one`,
  `PaperLib.InformationTheory.Coding.injective_zmod_five_units_vec`,
  `PaperLib.InformationTheory.Coding.range_zmod_five_units_vec`: concrete positive and sharpness
  MDS witnesses over `GaloisField 5 2` and `(ZMod 5)ˣ` evaluation-locus lemmas.

## References

* P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted Reed-Solomon codes", *IEEE International
  Symposium on Information Theory (ISIT)* (2017), doi:10.1109/isit.2017.8006545.
* P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted Reed–Solomon codes", *IEEE Trans. Inform.
  Theory* 68 (2022), 3047–3061, doi:10.1109/tit.2022.3146254.
* D. Huang, Q. Yue, and Y. Niu, "MDS or NMDS self-dual codes from twisted generalized Reed–Solomon
  codes", *Des. Codes Cryptogr.* 89 (2021), 2195–2209, doi:10.1007/s10623-021-00910-7.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1996, doi:10.1017/cbo9780511525926.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3, doi:10.1016/s0924-6509(08)x7030-8.
* Shuo Sun, Wenwen Chen, Chao Liu, Yaozong Zhang, Xiaoqiang Wang, *Constructions of LCPs and LCD
  codes from twisted Reed-Solomon codes*, arXiv:2609.16921 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace PaperLib.InformationTheory.Coding

open PaperLib
open TauCeti

/-! ### Zero-twist MDS specialization -/

section ZeroTwist

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- With zero twists (`ℓ = 0`), a TGRS code is Maximum Distance Separable whenever `α` is
injective and `1 ≤ k ≤ Fintype.card ι`. -/
theorem isMDS_tgrsCode_zero {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (tgrsCode α v k t h η) := by
  rw [tgrsCode_zero]
  exact isMDS_grsCode hα v hk1 hk

/-- With zero twists (`ℓ = 0`), a TRS code is Maximum Distance Separable whenever `α` is
injective and `1 ≤ k ≤ Fintype.card ι`. -/
theorem isMDS_trsCode_zero {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (trsCode α k t h η) := by
  rw [trsCode_zero]
  exact isMDS_reedSolomonCode hα hk1 hk

/-- With zero twists (`ℓ = 0`), a TRS code has exact minimum Hamming distance
`Fintype.card ι - k + 1` whenever `α` is injective and `1 ≤ k ≤ Fintype.card ι`. -/
theorem hammingMinDist_trsCode_zero {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (trsCode α k t h η : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  rw [trsCode_zero]
  exact hammingMinDist_reedSolomonCode hα hk1 hk

end ZeroTwist

/-! ### Subfield-chain MDS criterion -/

section SubfieldChain

/-- The `k × k` twisted evaluation matrix at `β : Fin k → F`, whose `(a, u)`-entry evaluates the
`u`-th twisted basis polynomial `X^u + ∑_{h_j = u} η_j X^{k - 1 + t_j}` at `β a`. -/
def trsEvalSquareMatrix {F : Type*} [Field F] (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (β : Fin k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun (a u : Fin k) ↦
    β a ^ (u : ℕ) + ∑ j : Fin ℓ, if h j = (u : ℕ) then (η j : F) * β a ^ (k - 1 + t j) else 0

/-- Constructor equation for `trsEvalSquareMatrix`. -/
theorem trsEvalSquareMatrix_def {F : Type*} [Field F] (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (β : Fin k → F) :
    trsEvalSquareMatrix k t h η β =
      Matrix.of fun (a u : Fin k) ↦
        β a ^ (u : ℕ) +
          ∑ j : Fin ℓ, if h j = (u : ℕ) then (η j : F) * β a ^ (k - 1 + t j) else 0 := (rfl)

/-- Entry formula for `trsEvalSquareMatrix`. -/
@[simp, grind =]
theorem trsEvalSquareMatrix_apply {F : Type*} [Field F] (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (β : Fin k → F) (a u : Fin k) :
    trsEvalSquareMatrix k t h η β a u =
      β a ^ (u : ℕ) +
        ∑ j : Fin ℓ, if h j = (u : ℕ) then (η j : F) * β a ^ (k - 1 + t j) else 0 := (rfl)

/-- Any `k`-column submatrix `(trsGeneratorMatrix α k t h η).submatrix id e` is the transpose of
the square twisted evaluation matrix `trsEvalSquareMatrix k t h η (α ∘ e)`. -/
theorem submatrix_trsGeneratorMatrix_eq_transpose_trsEvalSquareMatrix
    {F ι : Type*} [Field F] (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (e : Fin k → ι) :
    (trsGeneratorMatrix α k t h η).submatrix id e =
      (trsEvalSquareMatrix k t h η (α ∘ e))ᵀ := by
  ext r a
  simp [trsGeneratorMatrix_apply, trsEvalSquareMatrix_apply]

private theorem det_mem_subfield {F m : Type*} [Field F] [Fintype m] [DecidableEq m]
    (S : Subfield F) {M : Matrix m m F} (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ ↦ S.mul_mem (S.intCast_mem _) (prod_mem fun i _ ↦ hM (σ i) i)

/-- **Nonsingularity of twisted evaluation minors over a subfield chain**: if `β : Fin k → F` has
pairwise distinct entries in `K 0`, the hooks `h_j < k` are pairwise distinct, and each twist
coefficient `η_j` lies in `K (j + 1) \ K j`, then `det (trsEvalSquareMatrix k t h η β) ≠ 0`. -/
theorem det_trsEvalSquareMatrix_ne_zero {F : Type*} [Field F] {k ℓ : ℕ}
    (K : Fin (ℓ + 1) → Subfield F) (hK : Monotone K)
    {t h : Fin ℓ → ℕ} {η : Fin ℓ → Fˣ} {β : Fin k → F}
    (hk1 : 1 ≤ k) (hβ : Function.Injective β) (hβK : ∀ a, β a ∈ K 0)
    (hh_inj : Function.Injective h) (hh_lt : ∀ j, h j < k)
    (hηK : ∀ j : Fin ℓ, (η j : F) ∈ K j.succ ∧ (η j : F) ∉ K j.castSucc) :
    (trsEvalSquareMatrix k t h η β).det ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  induction ℓ with
  | zero =>
    have hvand : trsEvalSquareMatrix (m + 1) t h η β = Matrix.vandermonde β := by
      ext a u
      simp [trsEvalSquareMatrix_apply, Matrix.vandermonde_apply]
    rw [hvand, Matrix.det_vandermonde_ne_zero_iff]
    exact hβ
  | succ ℓ ih =>
    let K' : Fin (ℓ + 1) → Subfield F := K ∘ Fin.castSucc
    have hK' : Monotone K' := fun a b hab ↦ hK (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hβK' : ∀ a, β a ∈ K' 0 := fun a ↦ by simpa [K'] using hβK a
    let t' : Fin ℓ → ℕ := t ∘ Fin.castSucc
    let h' : Fin ℓ → ℕ := h ∘ Fin.castSucc
    let η' : Fin ℓ → Fˣ := η ∘ Fin.castSucc
    have hh'_inj : Function.Injective h' := hh_inj.comp (Fin.castSucc_injective ℓ)
    have hh'_lt : ∀ j : Fin ℓ, h' j < m + 1 := fun j ↦ hh_lt j.castSucc
    have hη'K : ∀ j : Fin ℓ, (η' j : F) ∈ K' j.succ ∧ (η' j : F) ∉ K' j.castSucc := by
      intro j
      have hsucc : (j.succ).castSucc = (j.castSucc).succ := by ext; simp [Fin.val_castSucc]
      simpa only [K', η', Function.comp_apply, hsucc] using hηK j.castSucc
    let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := trsEvalSquareMatrix (m + 1) t' h' η' β
    let u₀ : Fin (m + 1) := ⟨h (Fin.last ℓ), hh_lt (Fin.last ℓ)⟩
    let colExtra : Fin (m + 1) → F := fun a ↦ β a ^ (m + 1 - 1 + t (Fin.last ℓ))
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := M₀.updateCol u₀ colExtra
    have hsplit : trsEvalSquareMatrix (m + 1) t h η β =
        M₀.updateCol u₀ (M₀.col u₀ + (η (Fin.last ℓ) : F) • colExtra) := by
      ext a u
      rw [trsEvalSquareMatrix_apply, Fin.sum_univ_castSucc]
      by_cases hu : u = u₀
      · subst hu
        simp [M₀, t', h', η', u₀, colExtra, add_assoc]
      · have hne : h (Fin.last ℓ) ≠ (u : ℕ) := fun heq ↦ hu (Fin.ext heq.symm)
        simp [M₀, t', h', η', hu, hne]
    have hself : M₀.updateCol u₀ (M₀.col u₀) = M₀ := by
      ext a u
      by_cases hu : u = u₀ <;> simp [hu]
    have hdet : (trsEvalSquareMatrix (m + 1) t h η β).det =
        M₀.det + (η (Fin.last ℓ) : F) * M₁.det := by
      rw [hsplit, Matrix.det_updateCol_add, hself, Matrix.det_updateCol_smul]
    let S : Subfield F := K (Fin.last ℓ).castSucc
    have hβ_S : ∀ a, β a ∈ S := fun a ↦ hK (Fin.zero_le _) (hβK a)
    have hη'_S : ∀ j : Fin ℓ, (η' j : F) ∈ S := by
      intro j
      have hle : j.castSucc.succ ≤ (Fin.last ℓ).castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
        exact j.isLt
      exact hK hle (hηK j.castSucc).1
    have hM₀_entries : ∀ a u, M₀ a u ∈ S := by
      intro a u
      refine S.add_mem (S.pow_mem (hβ_S a) _) (S.sum_mem fun j _ ↦ ?_)
      split_ifs
      · exact S.mul_mem (hη'_S j) (S.pow_mem (hβ_S a) _)
      · exact S.zero_mem
    have hM₁_entries : ∀ a u, M₁ a u ∈ S := by
      intro a u
      by_cases hu : u = u₀
      · subst hu
        simp only [M₁, Matrix.updateCol_self, colExtra]
        exact S.pow_mem (hβ_S a) _
      · simp only [M₁, Matrix.updateCol_ne hu]
        exact hM₀_entries a u
    have hM₀_det_mem : M₀.det ∈ S := det_mem_subfield S hM₀_entries
    have hM₁_det_mem : M₁.det ∈ S := det_mem_subfield S hM₁_entries
    have hM₀_ne : M₀.det ≠ 0 :=
      ih K' hK' (t := t') (h := h') (η := η') hh'_inj hη'K hβK' hh'_lt
    intro hzero
    rw [hdet] at hzero
    by_cases hM₁_zero : M₁.det = 0
    · rw [hM₁_zero, mul_zero, add_zero] at hzero
      exact hM₀_ne hzero
    · have heq : (η (Fin.last ℓ) : F) = -M₀.det / M₁.det := by
        rw [eq_div_iff hM₁_zero]
        linear_combination hzero
      have hmem : (η (Fin.last ℓ) : F) ∈ S := by
        rw [heq]
        exact S.div_mem (S.neg_mem hM₀_det_mem) hM₁_det_mem
      exact (hηK (Fin.last ℓ)).2 hmem

/-- **Generator-minor criterion for MDS linear codes**: a nonzero `[n, k]` linear code `C`
with full-row-rank generator matrix `G : Matrix (Fin k) (Fin n) F` is MDS if and only if every
`k × k` column submatrix `G.submatrix id e` (`e : Fin k → Fin n` injective) is nonsingular. -/
theorem isMDS_iff_forall_submatrix_det_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hC_ne : C ≠ ⊥) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hdim : Module.finrank F C = k) :
    IsMDS C ↔ ∀ e : Fin k → Fin n, Function.Injective e → (G.submatrix id e).det ≠ 0 := by
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC_ne hG hli, hdim]
  constructor
  · intro hcol e he
    have hs : (Set.range e).ncard = k := by
      simpa using Set.ncard_range_of_injective he
    have hli_s : LinearIndependent F (fun x : Set.range e ↦ G.col x.val) :=
      (hcol (Set.range e) hs).linearIndependent
    have hli_e : LinearIndependent F (G.submatrix id e).col := by
      have hcol_eq : (G.submatrix id e).col =
          (fun x : Set.range e ↦ G.col x.val) ∘ Equiv.ofInjective e he := by
        ext u r
        rfl
      rw [hcol_eq]
      exact hli_s.comp _ (Equiv.ofInjective e he).injective
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] at hli_e
    exact hli_e
  · intro hdet s hs
    classical
    let _ : Fintype s := Fintype.ofFinite s
    have hcard : Fintype.card s = k := (Set.fintypeCard_eq_ncard s).trans hs
    let e₀ : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let e : Fin k → Fin n := Subtype.val ∘ e₀
    have he : Function.Injective e := Subtype.val_injective.comp e₀.injective
    have hli_e : LinearIndependent F (G.submatrix id e).col := by
      rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero]
      exact hdet e he
    have hcol_eq : (fun x : s ↦ G.col x.val) = (G.submatrix id e).col ∘ e₀.symm := by
      ext x r
      simp [e]
    rw [LinearIndepOn, hcol_eq]
    exact hli_e.comp _ e₀.symm.injective

/-- **Subfield-chain MDS criterion for Twisted Reed–Solomon codes**: if `K_0 ≤ K_1 ≤ ⋯ ≤ K_ℓ ≤ F`
is a chain of subfields, `α : Fin n → F` is injective with entries in `K_0`, `h_j < k` are
pairwise distinct, `1 ≤ t_j ≤ n - k`, and `η_j ∈ K_{j + 1} \ K_j` for all `j`, then
`trsCode α k t h η` is Maximum Distance Separable over `F`. -/
theorem isMDS_trsCode_of_subfieldChain {F : Type*} [Field F] [DecidableEq F] {n k ℓ : ℕ}
    (K : Fin (ℓ + 1) → Subfield F) (hK : Monotone K) (hk1 : 1 ≤ k) (hkn : k < n)
    {α : Fin n → F} (hα : Function.Injective α) (hαK : ∀ i, α i ∈ K 0)
    {t h : Fin ℓ → ℕ} (hh_inj : Function.Injective h) (hh_lt : ∀ j, h j < k)
    (ht_bounds : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    {η : Fin ℓ → Fˣ} (hηK : ∀ j : Fin ℓ, (η j : F) ∈ K j.succ ∧ (η j : F) ∉ K j.castSucc) :
    IsMDS (trsCode α k t h η) := by
  have hn : n ≤ Fintype.card (Fin n) := by simp
  have hC_ne : trsCode α k t h η ≠ ⊥ := trsCode_ne_bot hα t h η hk1 hkn.le hn ht_bounds
  have hG : (trsCode α k t h η).IsGeneratorMatrix (trsGeneratorMatrix α k t h η) :=
    isGeneratorMatrix_trsGeneratorMatrix α k t h η
  have hli : LinearIndependent F (trsGeneratorMatrix α k t h η).row :=
    linearIndependent_row_trsGeneratorMatrix hα t h η hk1 hkn.le hn ht_bounds
  have hdim : Module.finrank F (trsCode α k t h η) = k :=
    finrank_trsCode hα t h η hk1 hkn.le hn ht_bounds
  rw [isMDS_iff_forall_submatrix_det_ne_zero hC_ne hG hli hdim]
  intro e he
  rw [submatrix_trsGeneratorMatrix_eq_transpose_trsEvalSquareMatrix, Matrix.det_transpose]
  exact det_trsEvalSquareMatrix_ne_zero K hK hk1 (hα.comp he)
    (fun a ↦ hαK (e a)) hh_inj hh_lt hηK

/-- Under the subfield-chain hypotheses, `trsCode α k t h η` has exact minimum Hamming distance
`n - k + 1`. -/
theorem hammingMinDist_trsCode_of_subfieldChain {F : Type*} [Field F] [DecidableEq F] {n k ℓ : ℕ}
    (K : Fin (ℓ + 1) → Subfield F) (hK : Monotone K) (hk1 : 1 ≤ k) (hkn : k < n)
    {α : Fin n → F} (hα : Function.Injective α) (hαK : ∀ i, α i ∈ K 0)
    {t h : Fin ℓ → ℕ} (hh_inj : Function.Injective h) (hh_lt : ∀ j, h j < k)
    (ht_bounds : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    {η : Fin ℓ → Fˣ} (hηK : ∀ j : Fin ℓ, (η j : F) ∈ K j.succ ∧ (η j : F) ∉ K j.castSucc) :
    (trsCode α k t h η : Set (Fin n → F)).hammingMinDist = n - k + 1 := by
  have hmds := isMDS_trsCode_of_subfieldChain K hK hk1 hkn hα hαK hh_inj hh_lt ht_bounds hηK
  rw [hmds.hammingMinDist_eq, Fintype.card_fin,
    finrank_trsCode hα t h η hk1 hkn.le (by simp) ht_bounds]

/-- **Finite-field tower MDS existence theorem**: over a finite field `F` with a strictly
ascending chain of subfields `K_0 < K_1 < ⋯ < K_ℓ = ⊤` (`1 ≤ ℓ`, `ℓ ≤ k < n ≤ |K_0|`,
`ℓ ≤ n - k`), there exist evaluation points `α ∈ K_0^n`, twists `t`, hooks `h`, and twist
coefficients `η_j ∈ K_{j + 1} \ K_j` yielding an `[n, k, n - k + 1]` MDS TRS code over `F`. -/
theorem isMDS_trsCode_of_finiteSubfieldChain {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {n k ℓ : ℕ} (K : Fin (ℓ + 1) → Subfield F)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hK_strict : StrictMono K)
    (hK_top : K (Fin.last ℓ) = ⊤) (hkn : k < n) (hnK : n ≤ Nat.card (K 0))
    (hℓn : ℓ ≤ n - k) :
    ∃ (α : Fin n → F) (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ),
      Function.Injective α ∧ (∀ i, α i ∈ K 0) ∧
      Function.Injective t ∧ (∀ j, 1 ≤ t j ∧ t j ≤ n - k) ∧
      Function.Injective h ∧ (∀ j, h j < k) ∧
      (∀ j : Fin ℓ, (η j : F) ∈ K j.succ ∧ (η j : F) ∉ K j.castSucc) ∧
      IsMDS (trsCode α k t h η) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓ1).symm⟩
  let _ : Fintype (K 0) := Fintype.ofFinite (K 0)
  have hnK' : n ≤ Fintype.card (K 0) := by rwa [Fintype.card_eq_nat_card]
  let α : Fin n → F := fun i ↦ ((Fintype.equivFin (K 0)).symm (Fin.castLE hnK' i) : F)
  have hα : Function.Injective α :=
    Subtype.val_injective.comp
      ((Fintype.equivFin (K 0)).symm.injective.comp (Fin.castLE_injective hnK'))
  have hαK : ∀ i, α i ∈ K 0 := fun i ↦ ((Fintype.equivFin (K 0)).symm (Fin.castLE hnK' i)).property
  let t : Fin (m + 1) → ℕ := fun j ↦ j.val + 1
  have ht_inj : Function.Injective t := fun a b hab ↦ Fin.ext (by dsimp only [t] at hab; omega)
  have ht_bounds : ∀ j : Fin (m + 1), 1 ≤ t j ∧ t j ≤ n - k := fun j ↦ by
    have hj := j.isLt
    dsimp only [t]
    exact ⟨by omega, by omega⟩
  let h : Fin (m + 1) → ℕ := fun j ↦ j.val
  have hh_inj : Function.Injective h := Fin.val_injective
  have hh_lt : ∀ j : Fin (m + 1), h j < k := fun j ↦ by
    have hj := j.isLt
    dsimp only [h]
    omega
  have hex : ∀ j : Fin (m + 1), ∃ u : Fˣ, (u : F) ∈ K j.succ ∧ (u : F) ∉ K j.castSucc := by
    intro j
    by_cases hj : j = Fin.last m
    · subst hj
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
      have hlt_top : K (Fin.last m).castSucc < ⊤ :=
        hK_top ▸ hK_strict (Fin.castSucc_lt_last (Fin.last m))
      have hex_not : ∃ x : F, x ∈ (⊤ : Subfield F) ∧ x ∉ K (Fin.last m).castSucc := by
        by_contra hall
        push Not at hall
        exact hlt_top.not_ge fun x hx ↦ hall x hx
      obtain ⟨x, hx_top, hx_not⟩ := hex_not
      have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ (K (Fin.last m).castSucc).zero_mem)
      refine ⟨Units.mk0 x hx0, ?_, hx_not⟩
      rw [hsucc]
      exact hK_top.symm ▸ hx_top
    · have hlt : K j.castSucc < K j.succ := hK_strict Fin.castSucc_lt_succ
      have hex_not : ∃ x : F, x ∈ K j.succ ∧ x ∉ K j.castSucc := by
        by_contra hall
        push Not at hall
        exact hlt.not_ge fun x hx ↦ hall x hx
      obtain ⟨x, hx_succ, hx_not⟩ := hex_not
      have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ (K j.castSucc).zero_mem)
      exact ⟨Units.mk0 x hx0, hx_succ, hx_not⟩
  let η : Fin (m + 1) → Fˣ := fun j ↦ Classical.choose (hex j)
  have hηK : ∀ j : Fin (m + 1), (η j : F) ∈ K j.succ ∧ (η j : F) ∉ K j.castSucc :=
    fun j ↦ Classical.choose_spec (hex j)
  have hk1 : 1 ≤ k := by omega
  exact ⟨α, t, h, η, hα, hαK, ht_inj, ht_bounds, hh_inj, hh_lt, hηK,
    isMDS_trsCode_of_subfieldChain K hK_strict.monotone hk1 hkn hα hαK hh_inj hh_lt ht_bounds hηK⟩

end SubfieldChain

/-! ### Multiplicative-subgroup Euclidean duality and parity-check matrices -/

section SubgroupDuality

private noncomputable def subgroupEquiv {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) {G : Subgroup Fˣ} (hαG : Set.range α = Units.val '' (G : Set Fˣ)) :
    Fin n ≃ G :=
  Equiv.ofBijective
    (fun i ↦
      have hi : α i ∈ Units.val '' (G : Set Fˣ) := hαG ▸ Set.mem_range_self i
      ⟨Units.mk0 (α i) (by rcases hi with ⟨u, _, hu⟩; rw [← hu]; exact u.ne_zero),
        by
          rcases hi with ⟨u, huG, hu⟩
          have hu_eq : Units.mk0 (α i) (by rw [← hu]; exact u.ne_zero) = u := Units.ext hu.symm
          rwa [hu_eq]⟩)
    ⟨fun i j hij ↦ hα (by simpa using congrArg (fun g : G ↦ ((g : Fˣ) : F)) hij),
     fun g ↦ by
       have hg : ((g : Fˣ) : F) ∈ Set.range α := hαG.symm ▸ ⟨g.val, g.property, rfl⟩
       obtain ⟨i, hi⟩ := hg
       exact ⟨i, Subtype.ext (Units.ext hi)⟩⟩

private theorem subgroupEquiv_coe {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) {G : Subgroup Fˣ} (hαG : Set.range α = Units.val '' (G : Set Fˣ))
    (i : Fin n) : (((subgroupEquiv hα hαG i : G) : Fˣ) : F) = α i := rfl

/-- Any injective enumeration `α : Fin n → F` of a multiplicative subgroup of `Fˣ` has positive
length `1 ≤ n`. -/
theorem one_le_of_subgroup {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) :
    1 ≤ n := by
  obtain ⟨G, hαG⟩ := hG
  exact Fin.pos ((subgroupEquiv hα hαG).symm 1)

/-- Every entry of an enumeration `α : Fin n → F` of a multiplicative subgroup of `Fˣ` is
nonzero. -/
theorem apply_ne_zero_of_subgroup {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (i : Fin n) :
    α i ≠ 0 := by
  obtain ⟨G, hαG⟩ := hG
  rw [← subgroupEquiv_coe hα hαG i]
  exact Units.ne_zero _

/-- Every element in an `n`-element multiplicative subgroup enumeration satisfies `α i ^ n = 1`. -/
theorem pow_card_eq_one_of_subgroup {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (i : Fin n) :
    α i ^ n = 1 := by
  obtain ⟨G, hαG⟩ := hG
  let _ : Fintype G := Fintype.ofEquiv (Fin n) (subgroupEquiv hα hαG)
  have hcard : Fintype.card G = n :=
    (Fintype.card_congr (subgroupEquiv hα hαG).symm).trans (Fintype.card_fin n)
  have hpow : (subgroupEquiv hα hαG i) ^ Fintype.card G = 1 := pow_card_eq_one
  rw [hcard] at hpow
  simpa [subgroupEquiv_coe] using congrArg (fun g : G ↦ ((g : Fˣ) : F)) hpow

/-- The order `n` of a finite multiplicative subgroup of `Fˣ` is nonzero in `F`. -/
theorem natCast_ne_zero_of_subgroup {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) :
    (n : F) ≠ 0 := by
  obtain ⟨G, hαG⟩ := hG
  let e := subgroupEquiv hα hαG
  let _ : Fintype G := Fintype.ofEquiv (Fin n) e
  have hcard : Fintype.card G = n := (Fintype.card_congr e.symm).trans (Fintype.card_fin n)
  rw [← hcard]
  exact FiniteField.card_cast_subgroup_card_ne_zero G

private theorem pow_eq_pow_mod_of_subgroup {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (i : Fin n) (m : ℕ) :
    α i ^ m = α i ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, pow_card_eq_one_of_subgroup hα hG i, one_pow, one_mul]

/-- **Character power-sum vanishing on finite multiplicative subgroups**: for an injective
enumeration `α : Fin n → F` of a multiplicative subgroup of `Fˣ` and any `m : ℕ`,
`∑ i : Fin n, α i ^ m = if n ∣ m then (n : F) else 0`. -/
theorem sum_pow_of_subgroup {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (m : ℕ) :
    ∑ i : Fin n, α i ^ m = if n ∣ m then (n : F) else 0 := by
  simp_rw [pow_eq_pow_mod_of_subgroup hα hG _ m]
  split_ifs with hdiv
  · rw [Nat.mod_eq_zero_of_dvd hdiv]
    simp
  · have hn1 : 1 ≤ n := one_le_of_subgroup hα hG
    have hmod_ne : m % n ≠ 0 := fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : m % n < n := Nat.mod_lt m (by omega)
    obtain ⟨G, hαG⟩ := hG
    let e := subgroupEquiv hα hαG
    let _ : Fintype G := Fintype.ofEquiv (Fin n) e
    have hcard : Fintype.card G = n := (Fintype.card_congr e.symm).trans (Fintype.card_fin n)
    rw [← Equiv.sum_comp e.symm]
    have hfun : (fun g : G ↦ α (e.symm g) ^ (m % n)) = fun g : G ↦ ((g : Fˣ) : F) ^ (m % n) := by
      ext g
      have hcoe := subgroupEquiv_coe hα hαG (e.symm g)
      simp only [e, Equiv.apply_symm_apply] at hcoe
      rw [hcoe]
    rw [hfun]
    exact FiniteField.sum_subgroup_pow_eq_zero hmod_ne (hcard.symm ▸ hmod_lt)

/-- The subgroup dual column multiplier `u_i = α_i / n ∈ Fˣ` attached to an enumeration `α` of a
finite multiplicative subgroup of `Fˣ` of order `n`. -/
def trsDualMultiplier {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (i : Fin n) : Fˣ :=
  Units.mk0 (α i / (n : F))
    (div_ne_zero (apply_ne_zero_of_subgroup hα hG i) (natCast_ne_zero_of_subgroup hα hG))

/-- Defining equation for `trsDualMultiplier`. -/
theorem trsDualMultiplier_def {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (i : Fin n) :
    trsDualMultiplier hα hG i =
      Units.mk0 (α i / (n : F))
        (div_ne_zero (apply_ne_zero_of_subgroup hα hG i) (natCast_ne_zero_of_subgroup hα hG)) :=
  (rfl)

/-- Coercion of `trsDualMultiplier hα hG i` to `F` equals `α i / (n : F)`. -/
@[simp]
theorem coe_trsDualMultiplier {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ)) (i : Fin n) :
    (trsDualMultiplier hα hG i : F) = α i / (n : F) := (rfl)

private theorem sum_trsDualMultiplier_mul_pow_eq {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ))
    {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ i : Fin n, (trsDualMultiplier hα hG i : F) * α i ^ a * α i ^ b =
      if a + b = n - 1 then (1 : F) else 0 := by
  have hn1 : 1 ≤ n := one_le_of_subgroup hα hG
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero_of_subgroup hα hG
  have hterm : ∀ i : Fin n,
      (trsDualMultiplier hα hG i : F) * α i ^ a * α i ^ b = (n : F)⁻¹ * α i ^ (a + b + 1) := by
    intro i
    rw [coe_trsDualMultiplier, div_eq_mul_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_pow_of_subgroup hα hG (a + b + 1)]
  have hdvd : n ∣ a + b + 1 ↔ a + b = n - 1 := by
    constructor
    · rintro ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      subst hq1
      omega
    · intro heq
      have hsum : a + b + 1 = n := by omega
      rw [hsum]
  by_cases hab : a + b = n - 1
  · have hsum : a + b + 1 = n := by omega
    rw [hsum]
    simp [hab, inv_mul_cancel₀ hn0]
  · have hnd : ¬ n ∣ a + b + 1 := fun hd ↦ hab (hdvd.mp hd)
    simp [hab, hnd]

/-- **Euclidean dual of a TRS code over a finite multiplicative subgroup**: when `α : Fin n → F`
enumerates a finite multiplicative subgroup `G ≤ Fˣ`, the Euclidean dual of `trsCode α k t h η`
is the TGRS code `tgrsCode α (trsDualMultiplier hα hG) (n - k) (k - h) (n - k - t) (-η)`. -/
theorem euclideanDual_trsCode_of_subgroup {F : Type*} [Field F] {n k ℓ : ℕ} {α : Fin n → F}
    (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {t h : Fin ℓ → ℕ}
    (hh_inj : Function.Injective h) (hh_lt : ∀ j, h j < k)
    (ht_inj : Function.Injective t) (ht_bounds : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (η : Fin ℓ → Fˣ) :
    (trsCode α k t h η).euclideanDual =
      tgrsCode α (trsDualMultiplier hα hG) (n - k)
        (fun j ↦ k - h j) (fun j ↦ n - k - t j) (fun j ↦ -η j) := by
  by_cases hkn_eq : k = n
  · subst hkn_eq
    have hℓ0 : ℓ = 0 := by
      by_contra hℓ_ne
      have h0 := ht_bounds ⟨0, Nat.pos_of_ne_zero hℓ_ne⟩
      omega
    subst hℓ0
    rw [trsCode_zero, reedSolomonCode_eq_top_of_card_le hα (by simp),
      Submodule.euclideanDual_top_eq_bot, Nat.sub_self, tgrsCode_zero, grsCode_zero]
  · have hk_lt : k < n := lt_of_le_of_ne hkn hkn_eq
    let u := trsDualMultiplier hα hG
    let t' : Fin ℓ → ℕ := fun j ↦ k - h j
    let h' : Fin ℓ → ℕ := fun j ↦ n - k - t j
    let η' : Fin ℓ → Fˣ := fun j ↦ -η j
    let C := trsCode α k t h η
    let D := tgrsCode α u (n - k) t' h' η'
    have ht'_bounds : ∀ j, 1 ≤ t' j ∧ t' j ≤ n - (n - k) := by
      intro j
      have hhj := hh_lt j
      dsimp only [t']
      exact ⟨by omega, by omega⟩
    have hh'_inj : Function.Injective h' := by
      intro j₁ j₂ heq
      dsimp only [h'] at heq
      have ht₁ := (ht_bounds j₁).2
      have ht₂ := (ht_bounds j₂).2
      exact ht_inj (by omega)
    have hle : D ≤ C.euclideanDual := by
      dsimp only [C, D]
      rw [← generatedBy_tgrsGeneratorMatrix, ← generatedBy_trsGeneratorMatrix,
        ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.generatedBy_le_checkedBy_iff]
      ext r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hrow_r := fun i ↦ trsGeneratorMatrix_apply_of_injective α k t hh_inj η r i
      have hrow_s := fun i ↦ tgrsGeneratorMatrix_apply_of_injective α u (n - k) t' hh'_inj η' s i
      simp_rw [Matrix.transpose_apply, hrow_r, hrow_s]
      by_cases hr : ∃ j, h j = (r : ℕ) <;> by_cases hs : ∃ m, h' m = (s : ℕ)
      · obtain ⟨j, hj⟩ := hr
        obtain ⟨m, hm⟩ := hs
        have hr' : ∃ j', h j' = (r : ℕ) := ⟨j, hj⟩
        have hs' : ∃ m', h' m' = (s : ℕ) := ⟨m, hm⟩
        simp only [hr', hs', ↓reduceDIte]
        have hr_eq : (r : ℕ) = h j := hj.symm
        have hs_eq : (s : ℕ) = n - k - t m := hm.symm
        have hexp_s : n - k - 1 + t' m = n - 1 - h m := by
          have := hh_lt m; dsimp only [t']; omega
        have hterm_split : ∀ i : Fin n,
            (α i ^ (r : ℕ) + (η j : F) * α i ^ (k - 1 + t j)) *
              ((u i : F) * (α i ^ (s : ℕ) + (η' m : F) * α i ^ (n - k - 1 + t' m))) =
            (u i : F) * α i ^ h j * α i ^ (n - k - t m) +
            (-(η m : F)) * ((u i : F) * α i ^ h j * α i ^ (n - 1 - h m)) +
            (η j : F) * ((u i : F) * α i ^ (k - 1 + t j) * α i ^ (n - k - t m)) +
            ((η j : F) * (-(η m : F))) *
              ((u i : F) * α i ^ (k - 1 + t j) * α i ^ (n - 1 - h m)) := by
          intro i
          rw [hr_eq, hs_eq, hexp_s]
          simp only [η', Units.val_neg]
          ring
        have hch_eq : ∀ (h_ex : ∃ j', h j' = (r : ℕ)), Classical.choose h_ex = j :=
          fun h_ex ↦ hh_inj ((Classical.choose_spec h_ex).trans hj.symm)
        have hchs_eq : ∀ (h_ex : ∃ m', h' m' = (s : ℕ)), Classical.choose h_ex = m :=
          fun h_ex ↦ hh'_inj ((Classical.choose_spec h_ex).trans hm.symm)
        simp_rw [hch_eq, hchs_eq, hterm_split, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hhm := hh_lt m
        have htj := ht_bounds j
        have htm := ht_bounds m
        have hsum1 : ∑ i : Fin n, (u i : F) * α i ^ h j * α i ^ (n - k - t m) = 0 := by
          have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := h j) (b := n - k - t m)
            (by omega) (by omega)
          rw [hsum_eq, ite_eq_right_iff]
          intro hbad; omega
        have hsum4 : ∑ i : Fin n, (u i : F) * α i ^ (k - 1 + t j) * α i ^ (n - 1 - h m) = 0 := by
          have hsum_eq :=
            sum_trsDualMultiplier_mul_pow_eq hα hG (a := k - 1 + t j) (b := n - 1 - h m)
              (by omega) (by omega)
          rw [hsum_eq, ite_eq_right_iff]
          intro hbad; omega
        have hsum2 : ∑ i : Fin n, (u i : F) * α i ^ h j * α i ^ (n - 1 - h m) =
            if j = m then (1 : F) else 0 := by
          have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := h j) (b := n - 1 - h m)
            (by omega) (by omega)
          rw [hsum_eq]
          by_cases hjm : j = m
          · subst hjm; simp [show h j + (n - 1 - h j) = n - 1 by omega]
          · have hne : h j + (n - 1 - h m) ≠ n - 1 := fun heq ↦ hjm (hh_inj (by omega))
            simp [hjm, hne]
        have hsum3 : ∑ i : Fin n, (u i : F) * α i ^ (k - 1 + t j) * α i ^ (n - k - t m) =
            if j = m then (1 : F) else 0 := by
          have hsum_eq :=
            sum_trsDualMultiplier_mul_pow_eq hα hG (a := k - 1 + t j) (b := n - k - t m)
              (by omega) (by omega)
          rw [hsum_eq]
          by_cases hjm : j = m
          · subst hjm; simp [show k - 1 + t j + (n - k - t j) = n - 1 by omega]
          · have hne : k - 1 + t j + (n - k - t m) ≠ n - 1 := fun heq ↦ hjm (ht_inj (by omega))
            simp [hjm, hne]
        dsimp only [u] at hsum1 hsum2 hsum3 hsum4 ⊢
        rw [hsum1, hsum2, hsum3, hsum4]
        split_ifs with hjm
        · subst hjm; ring
        · ring
      · obtain ⟨j, hj⟩ := hr
        have hr' : ∃ j', h j' = (r : ℕ) := ⟨j, hj⟩
        simp only [hr', hs, ↓reduceDIte]
        have hch_eq : ∀ (h_ex : ∃ j', h j' = (r : ℕ)), Classical.choose h_ex = j :=
          fun h_ex ↦ hh_inj ((Classical.choose_spec h_ex).trans hj.symm)
        have hterm_split : ∀ i : Fin n,
            (α i ^ (r : ℕ) + (η j : F) * α i ^ (k - 1 + t j)) * ((u i : F) * α i ^ (s : ℕ)) =
            (u i : F) * α i ^ h j * α i ^ (s : ℕ) +
            (η j : F) * ((u i : F) * α i ^ (k - 1 + t j) * α i ^ (s : ℕ)) := by
          intro i
          rw [← hj]
          ring
        simp_rw [hch_eq, hterm_split, Finset.sum_add_distrib, ← Finset.mul_sum]
        have htj := ht_bounds j
        have hs_lt : (s : ℕ) < n - k := s.isLt
        have hsum1 : ∑ i : Fin n, (u i : F) * α i ^ h j * α i ^ (s : ℕ) = 0 := by
          have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := h j) (b := s.val)
            (by omega) (by omega)
          rw [hsum_eq, ite_eq_right_iff]
          intro hbad; omega
        have hsum2 : ∑ i : Fin n, (u i : F) * α i ^ (k - 1 + t j) * α i ^ (s : ℕ) = 0 := by
          have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := k - 1 + t j) (b := s.val)
            (by omega) (by omega)
          rw [hsum_eq, ite_eq_right_iff]
          intro hbad
          exact absurd ⟨j, by dsimp only [h']; omega⟩ hs
        dsimp only [u] at hsum1 hsum2 ⊢
        rw [hsum1, hsum2]
        ring
      · obtain ⟨m, hm⟩ := hs
        have hs' : ∃ m', h' m' = (s : ℕ) := ⟨m, hm⟩
        simp only [hr, hs', ↓reduceDIte]
        have hchs_eq : ∀ (h_ex : ∃ m', h' m' = (s : ℕ)), Classical.choose h_ex = m :=
          fun h_ex ↦ hh'_inj ((Classical.choose_spec h_ex).trans hm.symm)
        have hexp_s : n - k - 1 + t' m = n - 1 - h m := by
          have := hh_lt m; dsimp only [t']; omega
        have hterm_split : ∀ i : Fin n,
            α i ^ (r : ℕ) * ((u i : F) * (α i ^ (s : ℕ) + (η' m : F) * α i ^ (n - k - 1 + t' m))) =
            (u i : F) * α i ^ (r : ℕ) * α i ^ (n - k - t m) +
            (-(η m : F)) * ((u i : F) * α i ^ (r : ℕ) * α i ^ (n - 1 - h m)) := by
          intro i
          rw [← hm, hexp_s]
          simp only [η', Units.val_neg]
          ring
        simp_rw [hchs_eq, hterm_split, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hhm := hh_lt m
        have htm := ht_bounds m
        have hr_lt : (r : ℕ) < k := r.isLt
        have hsum1 : ∑ i : Fin n, (u i : F) * α i ^ (r : ℕ) * α i ^ (n - k - t m) = 0 := by
          have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := r.val) (b := n - k - t m)
            (by omega) (by omega)
          rw [hsum_eq, ite_eq_right_iff]
          intro hbad; omega
        have hsum2 : ∑ i : Fin n, (u i : F) * α i ^ (r : ℕ) * α i ^ (n - 1 - h m) = 0 := by
          have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := r.val) (b := n - 1 - h m)
            (by omega) (by omega)
          rw [hsum_eq, ite_eq_right_iff]
          intro hbad
          exact absurd ⟨m, by omega⟩ hr
        dsimp only [u] at hsum1 hsum2 ⊢
        rw [hsum1, hsum2]
        ring
      · simp only [hr, hs, ↓reduceDIte]
        have hterm : ∀ i : Fin n,
            α i ^ (r : ℕ) * ((u i : F) * α i ^ (s : ℕ)) =
            (u i : F) * α i ^ (r : ℕ) * α i ^ (s : ℕ) := fun i ↦ by ring
        simp_rw [hterm]
        have hr_lt : (r : ℕ) < k := r.isLt
        have hs_lt : (s : ℕ) < n - k := s.isLt
        have hsum_eq := sum_trsDualMultiplier_mul_pow_eq hα hG (a := r.val) (b := s.val)
          (by omega) (by omega)
        dsimp only [u] at hsum_eq ⊢
        rw [hsum_eq, ite_eq_right_iff]
        intro hbad; omega
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hdim := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin] at hdim
    dsimp only [C, D] at hdim ⊢
    rw [finrank_trsCode hα t h η hk1 hkn (by simp) ht_bounds] at hdim
    rw [finrank_tgrsCode hα u t' h' η' (by omega) (Nat.sub_le n k) (by simp) ht'_bounds]
    omega

/-- Explicit `(n - k) × n` parity-check matrix for a full-hook TRS code (`h j = j.1`, `ℓ = k`)
over an `n`-element multiplicative subgroup of `Fˣ`. -/
def trsSubgroupParityCheckMatrix {F : Type*} [Field F] (n k : ℕ) (α : Fin n → F)
    (hn0 : (n : F) ≠ 0) (t : Fin k → ℕ) (η : Fin k → Fˣ) :
    Matrix (Fin (n - k)) (Fin n) F :=
  Matrix.of fun m : Fin (n - k) ↦ fun j : Fin n ↦
    (↑(Units.mk0 (n : F) hn0)⁻¹ : F) * (α j ^ (m.val + 1) -
      ∑ i : Fin k, if n - k - t i = m.val then (η i : F) * α j ^ ((n - i.val) % n) else 0)

/-- Constructor equation for `trsSubgroupParityCheckMatrix`. -/
theorem trsSubgroupParityCheckMatrix_def {F : Type*} [Field F] (n k : ℕ) (α : Fin n → F)
    (hn0 : (n : F) ≠ 0) (t : Fin k → ℕ) (η : Fin k → Fˣ) :
    trsSubgroupParityCheckMatrix n k α hn0 t η =
      Matrix.of fun m : Fin (n - k) ↦ fun j : Fin n ↦
        (↑(Units.mk0 (n : F) hn0)⁻¹ : F) * (α j ^ (m.val + 1) -
          ∑ i : Fin k, if n - k - t i = m.val then (η i : F) * α j ^ ((n - i.val) % n) else 0) :=
  (rfl)

/-- Entry formula for `trsSubgroupParityCheckMatrix`. -/
@[simp, grind =]
theorem trsSubgroupParityCheckMatrix_apply {F : Type*} [Field F] (n k : ℕ) (α : Fin n → F)
    (hn0 : (n : F) ≠ 0) (t : Fin k → ℕ) (η : Fin k → Fˣ) (m : Fin (n - k)) (j : Fin n) :
    trsSubgroupParityCheckMatrix n k α hn0 t η m j =
      ((n : F))⁻¹ * (α j ^ (m.val + 1) -
        ∑ i : Fin k, if n - k - t i = m.val then (η i : F) * α j ^ ((n - i.val) % n) else 0) := by
  simp [trsSubgroupParityCheckMatrix_def]

/-- Sparse `(n - k) × n` Vandermonde coefficient matrix for `trsSubgroupParityCheckMatrix`. -/
def trsSubgroupParityCheckCoeffMatrix {F : Type*} [Field F] (n k : ℕ)
    (t : Fin k → ℕ) (η : Fin k → Fˣ) : Matrix (Fin (n - k)) (Fin n) F :=
  Matrix.of fun m : Fin (n - k) ↦ fun e : Fin n ↦
    (if m.val + 1 = e.val then (1 : F) else 0) -
      ∑ i : Fin k, if n - k - t i = m.val ∧ (n - i.val) % n = e.val then (η i : F) else 0

/-- Constructor equation for `trsSubgroupParityCheckCoeffMatrix`. -/
theorem trsSubgroupParityCheckCoeffMatrix_def {F : Type*} [Field F] (n k : ℕ)
    (t : Fin k → ℕ) (η : Fin k → Fˣ) :
    trsSubgroupParityCheckCoeffMatrix n k t η =
      Matrix.of fun m : Fin (n - k) ↦ fun e : Fin n ↦
        (if m.val + 1 = e.val then (1 : F) else 0) -
          ∑ i : Fin k, if n - k - t i = m.val ∧ (n - i.val) % n = e.val then (η i : F) else 0 :=
              (rfl)

/-- Entry formula for `trsSubgroupParityCheckCoeffMatrix`. -/
@[simp, grind =]
theorem trsSubgroupParityCheckCoeffMatrix_apply {F : Type*} [Field F] (n k : ℕ)
    (t : Fin k → ℕ) (η : Fin k → Fˣ) (m : Fin (n - k)) (e : Fin n) :
    trsSubgroupParityCheckCoeffMatrix n k t η m e =
      (if m.val + 1 = e.val then (1 : F) else 0) -
        ∑ i : Fin k, if n - k - t i = m.val ∧ (n - i.val) % n = e.val then (η i : F) else 0 := (rfl)

/-- Factorization of `trsSubgroupParityCheckMatrix` through the square Vandermonde matrix
`grsVandermonde α 1 n` via `trsSubgroupParityCheckCoeffMatrix`. -/
theorem trsSubgroupParityCheckMatrix_eq_smul_coeffMatrix_mul_vandermonde {F : Type*} [Field F]
    {n k : ℕ} (α : Fin n → F) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn0 : (n : F) ≠ 0)
    (t : Fin k → ℕ) (η : Fin k → Fˣ) :
    trsSubgroupParityCheckMatrix n k α hn0 t η =
      ((n : F)⁻¹ • trsSubgroupParityCheckCoeffMatrix n k t η) * grsVandermonde α 1 n := by
  ext m j
  rw [trsSubgroupParityCheckMatrix_apply, Matrix.mul_apply]
  have hm_lt : m.val < n - k := m.isLt
  have hn_pos : 0 < n := by omega
  let e₀ : Fin n := ⟨m.val + 1, by omega⟩
  simp only [Matrix.smul_apply, trsSubgroupParityCheckCoeffMatrix_apply, grsVandermonde_apply,
    Pi.one_apply, Units.val_one, one_mul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib]
  refine congrArg (((n : F))⁻¹ * ·) (congrArg₂ (· - ·) ?_ ?_)
  · rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ hne
      have hne' : m.val + 1 ≠ e.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ e₀) hmem
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ei : Fin n := ⟨(n - i.val) % n, Nat.mod_lt _ hn_pos⟩
    rw [Finset.sum_eq_single ei]
    · by_cases hti : n - k - t i = m.val <;> simp [ei, hti]
    · intro e _ hne
      have hne' : ¬ (n - k - t i = m.val ∧ (n - i.val) % n = e.val) :=
        fun hconj ↦ hne (Fin.ext hconj.2.symm)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ ei) hmem

/-- **Subgroup parity-check matrix theorem**: for an injective enumeration `α : Fin n → F` of a
multiplicative subgroup of `Fˣ` and full hooks `h j = j.1`, `trsSubgroupParityCheckMatrix` is a
parity-check matrix for `trsCode α k t (fun j : Fin k ↦ j.1) η`. -/
theorem isParityCheckMatrix_trsSubgroupParityCheckMatrix {F : Type*} [Field F] {n k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_bounds : ∀ j : Fin k, 1 ≤ t j ∧ t j ≤ n - k)
    (η : Fin k → Fˣ) :
    (trsCode α k t (fun j : Fin k ↦ j.val) η).IsParityCheckMatrix
      (trsSubgroupParityCheckMatrix n k α (natCast_ne_zero_of_subgroup hα hG) t η) := by
  rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    euclideanDual_trsCode_of_subgroup hα hG hk1 hkn Fin.val_injective (fun j ↦ j.isLt)
      ht_inj ht_bounds η]
  have hmat : trsSubgroupParityCheckMatrix n k α (natCast_ne_zero_of_subgroup hα hG) t η =
      tgrsGeneratorMatrix α (trsDualMultiplier hα hG) (n - k)
        (fun j : Fin k ↦ k - j.val) (fun j : Fin k ↦ n - k - t j) (fun j : Fin k ↦ -η j) := by
    ext m j
    rw [trsSubgroupParityCheckMatrix_apply, tgrsGeneratorMatrix_apply, coe_trsDualMultiplier,
      div_eq_mul_inv, mul_comm (α j) ((n : F)⁻¹), mul_assoc, mul_add, ← pow_succ']
    refine congrArg (((n : F))⁻¹ * ·) ?_
    rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congrArg (α j ^ (m.val + 1) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    split_ifs with hti
    · simp only [Units.val_neg]
      have hi_lt : i.val < k := i.isLt
      have hexp1 : n - k - 1 + (k - i.val) = n - i.val - 1 := by omega
      have hexp2 : n - i.val - 1 + 1 = n - i.val := by omega
      have hpow : α j ^ (n - i.val) = α j ^ ((n - i.val) % n) :=
        pow_eq_pow_mod_of_subgroup hα hG j (n - i.val)
      calc -((η i : F) * α j ^ ((n - i.val) % n))
          = -((η i : F) * α j ^ (n - i.val)) := by rw [hpow]
        _ = -((η i : F) * α j ^ (n - i.val - 1 + 1)) := by rw [hexp2]
        _ = -((η i : F) * (α j * α j ^ (n - i.val - 1))) := by rw [pow_succ']
        _ = α j * (-(η i : F) * α j ^ (n - k - 1 + (k - i.val))) := by rw [hexp1]; ring
    · simp
  rw [hmat]
  exact isGeneratorMatrix_tgrsGeneratorMatrix α (trsDualMultiplier hα hG) (n - k)
    (fun j : Fin k ↦ k - j.val) (fun j : Fin k ↦ n - k - t j) (fun j : Fin k ↦ -η j)

/-- **Coefficient-matrix LCD criterion for full-hook subgroup TRS codes**: under the subgroup and
parameter hypotheses, `trsCode α k t (fun j : Fin k ↦ j.1) η` is LCD if and only if the stacked
coefficient matrices `trsCoeffMatrix` and `trsSubgroupParityCheckCoeffMatrix` have trivial
row-combination kernel. -/
theorem isLCD_trsCode_iff_forall_vecMul_eq_zero {F : Type*} [Field F] {n k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α)
    (hG : ∃ G : Subgroup Fˣ, Set.range α = Units.val '' (G : Set Fˣ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {t : Fin k → ℕ}
    (ht_inj : Function.Injective t) (ht_bounds : ∀ j : Fin k, 1 ≤ t j ∧ t j ≤ n - k)
    (η : Fin k → Fˣ) :
    (trsCode α k t (fun j : Fin k ↦ j.val) η).IsLCD ↔
      ∀ (a : Fin k → F) (b : Fin (n - k) → F),
        a ᵥ* trsCoeffMatrix n k t (fun j : Fin k ↦ j.val) η +
          b ᵥ* trsSubgroupParityCheckCoeffMatrix n k t η = 0 →
            a = 0 ∧ b = 0 := by
  let h : Fin k → ℕ := fun j ↦ j.val
  let hn0 : (n : F) ≠ 0 := natCast_ne_zero_of_subgroup hα hG
  let G_C := trsGeneratorMatrix α k t h η
  let H_C := trsSubgroupParityCheckMatrix n k α hn0 t η
  let A_C := trsCoeffMatrix n k t h η
  let A_H := trsSubgroupParityCheckCoeffMatrix n k t η
  have hGC : (trsCode α k t h η).IsGeneratorMatrix G_C :=
    isGeneratorMatrix_trsGeneratorMatrix α k t h η
  have hHC : (trsCode α k t h η).IsParityCheckMatrix H_C :=
    isParityCheckMatrix_trsSubgroupParityCheckMatrix hα hG hk1 hkn ht_inj ht_bounds η
  rw [LinearCode.isLCD_iff_rank_fromRows_eq hGC hHC, Fintype.card_fin]
  have hrank_stack : (Matrix.fromRows G_C H_C).rank = (stackGenMatrix hkn G_C H_C).rank := by
    rw [stackGenMatrix_def, Matrix.rank_reindex]
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  let d : Fin n → F := Sum.elim (fun _ ↦ (1 : F)) (fun _ ↦ (n : F)⁻¹) ∘ e.symm
  have hfac : stackGenMatrix hkn G_C H_C =
      Matrix.diagonal d * (stackGenMatrix hkn A_C A_H * grsVandermonde α 1 n) := by
    have hG_fac : G_C = A_C * grsVandermonde α 1 n :=
      trsGeneratorMatrix_eq_trsCoeffMatrix_mul_vandermonde α hkn t h η (fun j ↦ (ht_bounds j).2)
    have hH_fac : H_C = ((n : F)⁻¹ • A_H) * grsVandermonde α 1 n :=
      trsSubgroupParityCheckMatrix_eq_smul_coeffMatrix_mul_vandermonde α hk1 hkn hn0 t η
    rw [hG_fac, hH_fac, ← stackGenMatrix_mul, ← Matrix.mul_assoc]
    refine congrArg (· * grsVandermonde α 1 n) ?_
    ext i j
    rw [Matrix.diagonal_mul]
    obtain ⟨x, rfl⟩ := e.surjective i
    cases x with
    | inl r =>
      have hr : e (Sum.inl r) = Fin.cast (Nat.add_sub_of_le hkn) (r.castAdd (n - k)) := rfl
      have hd_r : d (e (Sum.inl r)) = 1 := by simp [d]
      rw [hd_r, one_mul, hr, stackGenMatrix_apply_castAdd, stackGenMatrix_apply_castAdd]
    | inr s =>
      have hs : e (Sum.inr s) = Fin.cast (Nat.add_sub_of_le hkn) (s.natAdd k) := rfl
      have hd_s : d (e (Sum.inr s)) = (n : F)⁻¹ := by simp [d]
      rw [hd_s, hs, stackGenMatrix_apply_natAdd, stackGenMatrix_apply_natAdd, Matrix.smul_apply,
        smul_eq_mul]
  have hd_unit : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨x, rfl⟩ := e.surjective i
    cases x with
    | inl r => simp [d]
    | inr s => simp [d, inv_ne_zero hn0]
  have hV_unit : IsUnit (grsVandermonde α 1 n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_grsVandermonde_one hα)
  have hrank_eq : (stackGenMatrix hkn G_C H_C).rank = (stackGenMatrix hkn A_C A_H).rank := by
    rw [hfac, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd_unit,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV_unit]
  have hrank_isUnit :
      (stackGenMatrix hkn A_C A_H).rank = n ↔ IsUnit (stackGenMatrix hkn A_C A_H) := by
    rw [← Matrix.finrank_span_range_row, ← Matrix.generatedBy_eq_span_rows]
    have htop : Module.finrank F (stackGenMatrix hkn A_C A_H).generatedBy = n ↔
        (stackGenMatrix hkn A_C A_H).generatedBy = ⊤ :=
      ⟨fun hfin ↦ Submodule.eq_top_of_finrank_eq (hfin.trans (by simp)),
       fun htop ↦ by rw [htop, finrank_top, Module.finrank_fin_fun]⟩
    rw [htop, Matrix.generatedBy_def, LinearMap.range_eq_top]
    exact Matrix.vecMul_surjective_iff_isUnit
  rw [hrank_stack, hrank_eq, hrank_isUnit, isUnit_stackGenMatrix_iff_forall_vecMul_eq_zero]

end SubgroupDuality

/-! ### Concrete positive and sharpness witnesses over `GaloisField 5 2` and `ZMod 5` -/

section ConcreteWitnesses

local instance instFactPrimeFiveMDS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem injective_galoisField_five_two_fin5 :
    Function.Injective (fun i : Fin 5 ↦ (i.val : GaloisField 5 2)) := by
  intro i j hij
  have halg : algebraMap (ZMod 5) (GaloisField 5 2) (i.val : ZMod 5) =
      algebraMap (ZMod 5) (GaloisField 5 2) (j.val : ZMod 5) := by
    simpa only [map_natCast] using hij
  have hz : (i.val : ZMod 5) = (j.val : ZMod 5) :=
    (algebraMap (ZMod 5) (GaloisField 5 2)).injective halg
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hz (by decide)

/-- **Positive subfield-chain MDS witness over `𝔽_{25}`**: in `GaloisField 5 2`, there exists a
twist unit `η₀ ∉ ⊥` (outside the prime subfield isomorphic to `ZMod 5`) such that the `[5, 2]`
single-twist TRS code evaluated on `0, 1, 2, 3, 4 ∈ ⊥` is Maximum Distance Separable. -/
theorem exists_isMDS_trsCode_galoisField_five_two :
    ∃ η₀ : (GaloisField 5 2)ˣ,
      (η₀ : GaloisField 5 2) ∉ (⊥ : Subfield (GaloisField 5 2)) ∧
      @IsMDS (GaloisField 5 2) (Fin 5) _ (Classical.decEq _) _
        (trsCode (fun i : Fin 5 ↦ (i.val : GaloisField 5 2)) 2
          (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ η₀)) := by
  let _ : DecidableEq (GaloisField 5 2) := Classical.decEq _
  have hex : ∃ x : GaloisField 5 2, x ∉ (⊥ : Subfield (GaloisField 5 2)) := by
    rw [Subfield.bot_eq_of_zmod_algebra 5]
    by_contra hsurj
    push Not at hsurj
    have hsurj' : Function.Surjective (algebraMap (ZMod 5) (GaloisField 5 2)) :=
      fun x ↦ RingHom.mem_fieldRange.mp (hsurj x)
    have hle := Nat.card_le_card_of_surjective _ hsurj'
    have h25 : Nat.card (GaloisField 5 2) = 25 := by
      rw [GaloisField.card 5 2 (by decide)]
      norm_num
    have h5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
    omega
  obtain ⟨x, hx⟩ := hex
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (⊥ : Subfield (GaloisField 5 2)).zero_mem)
  let η₀ : (GaloisField 5 2)ˣ := Units.mk0 x hx0
  let K : Fin 2 → Subfield (GaloisField 5 2) := ![⊥, ⊤]
  have hK : Monotone K := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [K]
  refine ⟨η₀, hx, isMDS_trsCode_of_subfieldChain K hK (by omega) (by omega)
    injective_galoisField_five_two_fin5
    (fun i ↦ natCast_mem (⊥ : Subfield (GaloisField 5 2)) i.val)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ by omega) (fun _ ↦ ⟨by omega, by omega⟩)
    (fun j ↦ ⟨by fin_cases j; simp [K], by fin_cases j; simpa [K, η₀] using hx⟩)⟩

/-- **Sharpness witness over `𝔽_{25}`**: when the twist coefficient `η₀ = -1` lies in the prime
subfield `⊥ : Subfield (GaloisField 5 2)`, the same `[5, 2]` TRS code evaluated on `0, 1, 2, 3, 4`
contains the weight-`3` codeword `ev(1 - X^2) = (1, 0, 2, 2, 0)` and fails to be MDS. -/
theorem not_isMDS_trsCode_galoisField_five_two_neg_one :
    ((-1 : (GaloisField 5 2)ˣ) : GaloisField 5 2) ∈ (⊥ : Subfield (GaloisField 5 2)) ∧
      ¬ @IsMDS (GaloisField 5 2) (Fin 5) _ (Classical.decEq _) _
        (trsCode (fun i : Fin 5 ↦ (i.val : GaloisField 5 2)) 2
          (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ (-1 : (GaloisField 5 2)ˣ))) := by
  let _ : DecidableEq (GaloisField 5 2) := Classical.decEq _
  refine ⟨neg_mem (one_mem _), fun hmds ↦ ?_⟩
  let α : Fin 5 → GaloisField 5 2 := fun i ↦ (i.val : GaloisField 5 2)
  let t : Fin 1 → ℕ := fun _ ↦ 1
  let h : Fin 1 → ℕ := fun _ ↦ 0
  let η : Fin 1 → (GaloisField 5 2)ˣ := fun _ ↦ -1
  have hdist : (trsCode α 2 t h η : Set (Fin 5 → GaloisField 5 2)).hammingMinDist = 4 := by
    rw [hmds.hammingMinDist_eq, Fintype.card_fin,
      finrank_trsCode (n := 5) (k := 2) injective_galoisField_five_two_fin5 t h η
        (by omega) (by omega) (by simp) (fun _ ↦ by dsimp only [t]; exact ⟨by omega, by omega⟩)]
  let p : Polynomial.degreeLT (GaloisField 5 2) 2 := ⟨1, Polynomial.mem_degreeLT.mpr (by simp)⟩
  let x : Fin 5 → GaloisField 5 2 := tgrsEvalLinearMap α 1 2 t h η p
  have hx_mem : x ∈ trsCode α 2 t h η :=
    mem_trsCode.mpr ⟨p, fun i ↦ by simp [x, tgrsEvalLinearMap_apply]⟩
  have hx_formula : ∀ i : Fin 5, x i = 1 - (i.val : GaloisField 5 2) ^ 2 := by
    intro i
    simp [x, tgrsEvalLinearMap_apply, twistedPolyLinearMap_apply, p, t, h, η, α, sub_eq_add_neg]
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 := congrFun hx0 0
    rw [hx_formula 0, Pi.zero_apply] at h0
    simp at h0
  have hfive : (5 : GaloisField 5 2) = 0 := CharP.cast_eq_zero (GaloisField 5 2) 5
  have hx1 : x 1 = 0 := by rw [hx_formula 1]; norm_num
  have hx4 : x 4 = 0 := by
    rw [hx_formula 4]
    have h15 : (1 : GaloisField 5 2) - ((4 : Fin 5).val : GaloisField 5 2) ^ 2 =
        -(3 * (5 : GaloisField 5 2)) := by
      simp
      ring
    rw [h15, hfive, mul_zero, neg_zero]
  have hsupp : Finset.univ.filter (fun i : Fin 5 ↦ x i ≠ 0) ⊆ ({0, 2, 3} : Finset (Fin 5)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    fin_cases i
    · simp
    · exact absurd hx1 hi.2
    · simp
    · simp
    · exact absurd hx4 hi.2
  have hwt : hammingNorm x ≤ 3 :=
    (Finset.card_le_card hsupp).trans (by decide)
  have hlb := Set.hammingMinDist_le_hammingNorm (trsCode α 2 t h η).zero_mem hx_mem hx_ne
  omega

/-- **Sharpness witness over `ZMod 5`**: over the base field `ZMod 5` itself, the `[4, 2]` TRS code
evaluated on `(1, 2, 4, 3)` with `t = (1)`, `h = (0)`, and `η = (-1)` has minimum distance
`2 < 3` and is not MDS. -/
private theorem not_isMDS_trsCode_zmod_five_witness :
    ¬ IsMDS (trsCode (![1, 2, 4, 3] : Fin 4 → ZMod 5) 2
      (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ (-1 : (ZMod 5)ˣ))) := by
  intro hmds
  let α : Fin 4 → ZMod 5 := ![1, 2, 4, 3]
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hdist : (trsCode α 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ (-1 : (ZMod 5)ˣ)) : Set (Fin 4 → ZMod 5)).hammingMinDist = 3 := by
    rw [hmds.hammingMinDist_eq, Fintype.card_fin,
      finrank_trsCode (n := 4) (k := 2) hα _ _ _
        (by omega) (by omega) (by simp) (fun _ ↦ ⟨by omega, by omega⟩)]
  let p : Polynomial.degreeLT (ZMod 5) 2 := ⟨1, Polynomial.mem_degreeLT.mpr (by simp)⟩
  let x : Fin 4 → ZMod 5 :=
    tgrsEvalLinearMap α 1 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ (-1 : (ZMod 5)ˣ)) p
  have hx_mem : x ∈ trsCode α 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ (-1 : (ZMod 5)ˣ)) :=
    mem_trsCode.mpr ⟨p, fun i ↦ by simp [x, tgrsEvalLinearMap_apply]⟩
  have hx_val : x = ![0, 2, 0, 2] := by
    ext i
    fin_cases i
    · simp [x, α, tgrsEvalLinearMap_apply, twistedPolyLinearMap_apply, p]
    · have h1 : (1 : ZMod 5) + -(2 : ZMod 5) ^ 2 = 2 := by decide
      simpa [x, α, tgrsEvalLinearMap_apply, twistedPolyLinearMap_apply, p] using h1
    · have h2 : (1 : ZMod 5) + -(4 : ZMod 5) ^ 2 = 0 := by decide
      simpa [x, α, tgrsEvalLinearMap_apply, twistedPolyLinearMap_apply, p] using h2
    · have h3 : (1 : ZMod 5) + -(3 : ZMod 5) ^ 2 = 2 := by decide
      simpa [x, α, tgrsEvalLinearMap_apply, twistedPolyLinearMap_apply, p] using h3
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h1 := congrFun (hx_val.symm.trans hx0) 1
    revert h1
    decide
  have hwt : hammingNorm x = 2 := by
    rw [hx_val]
    decide
  have hlb := Set.hammingMinDist_le_hammingNorm
    (trsCode α 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ (-1 : (ZMod 5)ˣ))).zero_mem
    hx_mem hx_ne
  omega

/-- The evaluation vector `![1, 2, 3, 4] : Fin 4 → ZMod 5` is injective. -/
theorem injective_zmod_five_units_vec :
    Function.Injective (![1, 2, 3, 4] : Fin 4 → ZMod 5) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- The evaluation vector `![1, 2, 3, 4] : Fin 4 → ZMod 5` enumerates `(ZMod 5)ˣ`. -/
theorem range_zmod_five_units_vec :
    ∃ G : Subgroup (ZMod 5)ˣ,
      Set.range (![1, 2, 3, 4] : Fin 4 → ZMod 5) = Units.val '' (G : Set (ZMod 5)ˣ) := by
  refine ⟨⊤, ?_⟩
  ext x
  simp only [Set.mem_range, Subgroup.coe_top, Set.image_univ]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨Units.mk0 1 (by decide), rfl⟩
    · exact ⟨Units.mk0 2 (by decide), rfl⟩
    · exact ⟨Units.mk0 3 (by decide), rfl⟩
    · exact ⟨Units.mk0 4 (by decide), rfl⟩
  · rintro ⟨u, rfl⟩
    have hu : (u : ZMod 5) ≠ 0 := u.ne_zero
    generalize hval : (u : ZMod 5) = z at *
    fin_cases z
    · exact absurd rfl hu
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- **Multiplicative-subgroup Euclidean duality witness over `ZMod 5`**: on `α = [1, 2, 3, 4]`
enumerating `(ZMod 5)ˣ`, the Euclidean dual of the `[4, 2]` TRS code with `t = (1)`, `h = (0)`,
and `η = (2)` equals the `[4, 2]` TGRS code with multipliers `trsDualMultiplier`, `t' = (2)`,
`h' = (1)`, and `η' = (-2)`. -/
private theorem euclideanDual_trsCode_zmod_five_witness :
    (trsCode (![1, 2, 3, 4] : Fin 4 → ZMod 5) 2
      (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ Units.mk0 (2 : ZMod 5) (by decide))).euclideanDual =
      tgrsCode (![1, 2, 3, 4] : Fin 4 → ZMod 5)
        (trsDualMultiplier injective_zmod_five_units_vec range_zmod_five_units_vec) 2
        (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1)
        (fun _ ↦ -Units.mk0 (2 : ZMod 5) (by decide)) :=
  euclideanDual_trsCode_of_subgroup injective_zmod_five_units_vec range_zmod_five_units_vec
    (by omega) (by omega) (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ by omega)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨by omega, by omega⟩) _

/-- **Positive full-hook subgroup LCD witness over `ZMod 5`**: on `α = [1, 2, 3, 4]` with full
hooks `h = (0, 1)`, twists `t = (1, 2)`, and twist coefficients `η = (1, 2)`, the `[4, 2]` TRS code
over `ZMod 5` is linear complementary dual. -/
private theorem isLCD_trsCode_zmod_five_subgroup_witness :
    (trsCode (![1, 2, 3, 4] : Fin 4 → ZMod 5) 2
      ![1, 2] (fun j : Fin 2 ↦ j.val)
      ![1, Units.mk0 (2 : ZMod 5) (by decide)]).IsLCD := by
  rw [isLCD_trsCode_iff_forall_vecMul_eq_zero
    injective_zmod_five_units_vec range_zmod_five_units_vec
    (by omega) (by omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide)
    (fun j ↦ by fin_cases j <;> decide)]
  intro a b hab
  have h0 : a 0 + -b 1 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, trsCoeffMatrix_apply,
      trsSubgroupParityCheckCoeffMatrix_apply] using congrFun hab 0
  have h1 : a 1 + b 0 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, trsCoeffMatrix_apply,
      trsSubgroupParityCheckCoeffMatrix_apply] using congrFun hab 1
  have h2 : a 0 + b 1 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, trsCoeffMatrix_apply,
      trsSubgroupParityCheckCoeffMatrix_apply] using congrFun hab 2
  have h3 : a 1 * 2 + -(b 0 * 2) = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, trsCoeffMatrix_apply,
      trsSubgroupParityCheckCoeffMatrix_apply] using congrFun hab 3
  have ha0 : a 0 = 0 := by
    have hsum : (2 : ZMod 5) * a 0 = 0 := by linear_combination h0 + h2
    exact (mul_eq_zero.mp hsum).resolve_left (by decide)
  have hb1 : b 1 = 0 := by simpa [ha0] using h2
  have ha1 : a 1 = 0 := by
    have hsum : (4 : ZMod 5) * a 1 = 0 := by linear_combination 2 * h1 + h3
    exact (mul_eq_zero.mp hsum).resolve_left (by decide)
  have hb0 : b 0 = 0 := by simpa [ha1] using h1
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases j <;> assumption

/-- **Negative full-hook subgroup LCD witness over `ZMod 5`**: on `α = [1, 2, 3, 4]` with full
hooks `h = (0, 1)`, twists `t = (1, 2)`, and twist coefficients `η = (2, 2)`, the codeword
`ev(1 + 2 X^2) = (3, 4, 4, 3)` is orthogonal to the code, so the code is not LCD. -/
private theorem not_isLCD_trsCode_zmod_five_subgroup_witness :
    ¬ (trsCode (![1, 2, 3, 4] : Fin 4 → ZMod 5) 2
      ![1, 2] (fun j : Fin 2 ↦ j.val)
      ![Units.mk0 (2 : ZMod 5) (by decide), Units.mk0 (2 : ZMod 5) (by decide)]).IsLCD := by
  rw [isLCD_trsCode_iff_forall_vecMul_eq_zero
    injective_zmod_five_units_vec range_zmod_five_units_vec
    (by omega) (by omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide)
    (fun j ↦ by fin_cases j <;> decide)]
  intro hforall
  have hab :
      ![(2 : ZMod 5), 0] ᵥ*
        trsCoeffMatrix 4 2 ![1, 2] (fun j : Fin 2 ↦ j.val)
          ![Units.mk0 (2 : ZMod 5) (by decide), Units.mk0 (2 : ZMod 5) (by decide)] +
      ![(0 : ZMod 5), 1] ᵥ*
        trsSubgroupParityCheckCoeffMatrix 4 2 ![1, 2]
          ![Units.mk0 (2 : ZMod 5) (by decide), Units.mk0 (2 : ZMod 5) (by decide)] = 0 := by
    ext j
    rw [Pi.add_apply, Matrix.vecMul_apply, Matrix.vecMul_apply, dotProduct, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases j
    · simp [trsCoeffMatrix_apply, trsSubgroupParityCheckCoeffMatrix_apply]
    · simp [trsCoeffMatrix_apply, trsSubgroupParityCheckCoeffMatrix_apply]
    · have h2 : (2 : ZMod 5) * 2 + 0 * 0 + (0 * 0 + 1 * 1) = 0 := by decide
      simpa [trsCoeffMatrix_apply, trsSubgroupParityCheckCoeffMatrix_apply] using h2
    · simp [trsCoeffMatrix_apply, trsSubgroupParityCheckCoeffMatrix_apply]
  obtain ⟨ha, _⟩ := hforall _ _ hab
  exact absurd (congrFun ha 0) (by decide)

end ConcreteWitnesses

end PaperLib.InformationTheory.Coding
