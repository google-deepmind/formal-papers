module

public import PaperLib.LinearAlgebra.Matrix.DOptimal
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Ehlich's Positive-Definite Off-Diagonal Bound and the `2 mod 4` `{±1}`-Determinant Bound

Ehlich's extremal determinant theorem (1964) for real positive-definite matrices with prescribed
diagonal `m` and off-diagonal lower bound `|H i j| ≥ d` (`0 < d < m`), its `{±1}`-signing equality
characterization, the Ehlich–Wojtas determinant bound `M.det ≤ ehlichBound v` for `(2v) × (2v)`
integer `{±1}`-matrices at odd `v`, the Ehlich–Cohn sum-of-two-squares necessary condition
`x ^ 2 + y ^ 2 = 2 * v - 1` for attaining `ehlichBound v`, the concrete strictness witness
`maxPmOneDet 22 < ehlichBound 11`, and sufficiency theorems for commuting two-block and Whiteman
arrays.

## Main declarations

- `Matrix.ehlichBound`, `Matrix.ehlichBound_def`, `Matrix.ehlichBound_pos`: the Ehlich bound
  `2 ^ v * (2 * v - 1) * (v - 1) ^ (v - 1)` for order `2 * v`.
- `Matrix.PosDef.det_le_ehlich`, `Matrix.PosDef.det_eq_ehlich_iff`: Ehlich's positive-definite
  off-diagonal determinant inequality and `{±1}`-signing equality characterization.
- `Matrix.IsPmOneMatrix.det_le_ehlichBound`, `Matrix.maxPmOneDet_two_mul_le_ehlichBound`:
  Ehlich–Wojtas `2 mod 4` determinant upper bound for odd `v`.
- `Matrix.IsPmOneMatrix.exists_sum_two_sq_of_det_eq_ehlichBound`,
  `Matrix.exists_sum_two_sq_of_maxPmOneDet_two_mul_eq_ehlichBound`,
  `Matrix.maxPmOneDet_two_mul_lt_ehlichBound_of_not_sum_two_sq`,
  `Matrix.maxPmOneDet_twenty_two_lt_ehlichBound`: Ehlich–Cohn sum-of-two-squares obstruction and
  strict inequality at order `22` (`v = 11`).
- `Matrix.isDOptimalMatrix_twoBlockArray_of_comm`,
  `Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_twoBlockArray`,
  `Matrix.isDOptimalMatrix_whitemanArray`,
  `Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_whitemanArray`, `Matrix.maxPmOneDet_six`:
  D-optimality sufficiency criteria for commuting two-block and Whiteman arrays, instantiated at
  order `6` (`maxPmOneDet 6 = 160`).

## References

* Dragomir Ž. Djoković, *A few new orders for D-optimal matrices*, arXiv:2210.03931 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Finset Matrix ComplexOrder MatrixOrder

/-! ### 1. The Ehlich Determinant Bound Function -/

/-- Ehlich's determinant bound `2 ^ v * (2 * v - 1) * (v - 1) ^ (v - 1)` for `(2v) × (2v)`
`{±1}`-matrices at odd `v`. -/
def ehlichBound (v : ℕ) : ℤ :=
  2 ^ v * (2 * (v : ℤ) - 1) * ((v : ℤ) - 1) ^ (v - 1)

theorem ehlichBound_def (v : ℕ) :
    ehlichBound v = 2 ^ v * (2 * (v : ℤ) - 1) * ((v : ℤ) - 1) ^ (v - 1) := by rfl

@[simp] theorem ehlichBound_one : ehlichBound 1 = 2 := by norm_num [ehlichBound_def]

@[simp] theorem ehlichBound_two : ehlichBound 2 = 12 := by norm_num [ehlichBound_def]

@[simp] theorem ehlichBound_three : ehlichBound 3 = 160 := by norm_num [ehlichBound_def]

/-- `Matrix.ehlichBound v` is strictly positive for all `1 ≤ v`. -/
theorem ehlichBound_pos {v : ℕ} (hv : 1 ≤ v) : 0 < ehlichBound v := by
  rcases eq_or_lt_of_le hv with rfl | hv2
  · simp
  · rw [ehlichBound_def]
    have h1 : (0 : ℤ) < 2 ^ v := by positivity
    have h2 : (0 : ℤ) < 2 * (v : ℤ) - 1 := by omega
    have h3 : (0 : ℤ) < ((v : ℤ) - 1) ^ (v - 1) := pow_pos (by omega) _
    positivity

/-! ### 2. Ehlich's Positive-Definite Off-Diagonal Determinant Theorem -/

section PosDefEhlich

@[simp] private lemma mulVec_single_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) : (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct_single]

private def ehlichFeasible (k : ℕ) (m d : ℝ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {H | H.PosSemidef ∧ (∀ i, H i i = m) ∧ ∀ i j, i ≠ j → d ≤ |H i j|}

private lemma det_signed_ehlichModel {k : ℕ} (hk : 1 ≤ k) {m d : ℝ} {ε : Fin k → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {H : Matrix (Fin k) (Fin k) ℝ}
    (hdiag : ∀ i, H i i = m) (hoff : ∀ i j, i ≠ j → H i j = ε i * ε j * d) :
    H.det = (m - d) ^ (k - 1) * (m + (k - 1 : ℝ) * d) := by
  have hεsq : ∀ i, ε i * ε i = 1 := fun i ↦ by rcases hε i with h | h <;> simp [h]
  let D : Matrix (Fin k) (Fin k) ℝ := diagonal ε
  let M₀ : Matrix (Fin k) (Fin k) ℝ := (m - d) • 1 + d • allOnesSquare (Fin k) ℝ
  have hHM : H = D * M₀ * D := by
    ext i j
    simp only [D, M₀, diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, allOnesSquare_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hdiag i]; linear_combination -m * hεsq i
    · simp only [hij, ↓reduceIte, hoff i j hij]; ring
  have hdetD : D.det * D.det = 1 := by
    simp only [D, det_diagonal, ← Finset.prod_mul_distrib, hεsq, Finset.prod_const_one]
  have hdetM₀ : M₀.det = (m - d) ^ (k - 1) * (m + (k - 1 : ℝ) * d) := by
    have h := det_smul_one_add_smul_allOnesSquare (n := Fin k) (by simp; omega) (m - d) d
    simp only [Fintype.card_fin, nsmul_eq_mul] at h
    dsimp only [M₀]; rw [h]; ring
  calc
    H.det = D.det * M₀.det * D.det := by rw [hHM, det_mul, det_mul]
    _ = (D.det * D.det) * M₀.det := by ring
    _ = (m - d) ^ (k - 1) * (m + (k - 1 : ℝ) * d) := by rw [hdetD, one_mul, hdetM₀]

private lemma ehlichModel_mem_and_posDef {k : ℕ} {m d : ℝ} (hd : 0 < d) (hdm : d < m) :
    ((m - d) • (1 : Matrix (Fin k) (Fin k) ℝ) + d • allOnesSquare (Fin k) ℝ).PosDef ∧
      ((m - d) • (1 : Matrix (Fin k) (Fin k) ℝ) + d • allOnesSquare (Fin k) ℝ) ∈
        ehlichFeasible k m d := by
  let H₀ : Matrix (Fin k) (Fin k) ℝ := (m - d) • 1 + d • allOnesSquare (Fin k) ℝ
  have hsymm : H₀.IsHermitian := by
    ext i j; simp [H₀, Matrix.one_apply, eq_comm]
  have hPD : H₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hsum_pos : 0 < ∑ i : Fin k, x i * x i :=
      Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hquad : star x ⬝ᵥ (H₀ *ᵥ x) =
        (m - d) * (∑ i : Fin k, x i * x i) + d * (∑ i : Fin k, x i) ^ 2 := by
      simp only [H₀, star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      congr 2
      simp [dotProduct, Matrix.mulVec, sq, ← Finset.sum_mul]
    rw [hquad]
    have h1 : 0 < (m - d) * ∑ i : Fin k, x i * x i := mul_pos (sub_pos.mpr hdm) hsum_pos
    have h2 : 0 ≤ d * (∑ i : Fin k, x i) ^ 2 := by positivity
    linarith
  refine ⟨hPD, hPD.posSemidef, fun i ↦ by simp, fun i j hij ↦ ?_⟩
  simp [one_apply_ne hij, abs_of_pos hd]

private lemma isCompact_ehlichFeasible (k : ℕ) {m d : ℝ} (hd : 0 < d) (hdm : d < m) :
    IsCompact (ehlichFeasible k m d) := by
  have hm : 0 ≤ m := by linarith
  let box : Set (Matrix (Fin k) (Fin k) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-m) m
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have hclosed_psd : IsClosed {H : Matrix (Fin k) (Fin k) ℝ | H.PosSemidef} := by
      have heq_psd : {H : Matrix (Fin k) (Fin k) ℝ | H.PosSemidef} =
          (⋂ (i : Fin k) (j : Fin k), {H | H j i = H i j}) ∩
            ⋂ x : Fin k → ℝ, {H | 0 ≤ star x ⬝ᵥ (H *ᵥ x)} := by
        ext H
        simp [posSemidef_iff_dotProduct_mulVec, IsHermitian, ← Matrix.ext_iff]
      rw [heq_psd]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (by fun_prop) (by fun_prop)
      · refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
        simp only [star_trivial, dotProduct, Matrix.mulVec]
        fun_prop
    have hclosed_diag : IsClosed {H : Matrix (Fin k) (Fin k) ℝ | ∀ i, H i i = m} := by
      have : {H : Matrix (Fin k) (Fin k) ℝ | ∀ i, H i i = m} =
          ⋂ i : Fin k, {H | H i i = m} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
    have hclosed_off : IsClosed {H : Matrix (Fin k) (Fin k) ℝ | ∀ i j, i ≠ j → d ≤ |H i j|} := by
      have : {H : Matrix (Fin k) (Fin k) ℝ | ∀ i j, i ≠ j → d ≤ |H i j|} =
          ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {H | d ≤ |H i j|} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (Continuous.abs (by fun_prop))
    exact hclosed_psd.inter (hclosed_diag.inter hclosed_off)
  · intro H ⟨hPSD, hdiag, _⟩ i _ j _
    by_cases hij : i = j
    · subst hij; rw [hdiag i]; constructor <;> linarith
    · have hsymm : H j i = H i j := by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hPSD.1 i) j
      have hp := hPSD.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j 1)
      have hm' := hPSD.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j 1)
      simp only [star_trivial, add_dotProduct, sub_dotProduct, mulVec_add, mulVec_sub,
        dotProduct_add, dotProduct_sub, single_dotProduct, one_mul,
        mulVec_single_one_apply] at hp hm'
      rw [hdiag i, hdiag j, hsymm] at hp hm'
      exact ⟨by linarith, by linarith⟩

private def twoOutEquiv {k : ℕ} {r s : Fin k} (hrs : r ≠ s) :
    {x : Fin k // x ≠ r ∧ x ≠ s} ⊕ Fin 2 ≃ Fin k where
  toFun
    | .inl x => x.val
    | .inr i => if i = 0 then r else s
  invFun x :=
    if hxr : x = r then .inr 0
    else if hxs : x = s then .inr 1
    else .inl ⟨x, hxr, hxs⟩
  left_inv
    | .inl ⟨x, hxr, hxs⟩ => by simp [hxr, hxs]
    | .inr ⟨0, _⟩ => by simp
    | .inr ⟨1, _⟩ => by simp [hrs.symm]
  right_inv x := by
    by_cases hxr : x = r
    · subst hxr; simp
    · by_cases hxs : x = s
      · subst hxs; simp [hxr]
      · simp [hxr, hxs]

private lemma ehlich_scalar_cloning {m d α γ β t : ℝ} (hd : 0 < d) (hdm : d < m)
    (hα_pos : 0 < α) (hαγ : α ≤ γ) (hγm : γ < m) (ht : d ≤ |t|) (hcs : β ^ 2 ≤ α * γ)
    (hineq : (m - α) ^ 2 - (max d α - α) ^ 2 ≤ (m - α) * (m - γ) - (t - β) ^ 2) :
    (d ≤ α ∧ γ = α ∧ t = β) ∨
      (α < d ∧ γ = α ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ β = ε * α ∧ t = ε * d) := by
  by_cases hdα : d ≤ α
  · rw [max_eq_right hdα] at hineq
    have hγα : γ = α := by nlinarith
    have htβ : t = β := by subst γ; nlinarith
    exact Or.inl ⟨hdα, hγα, htβ⟩
  · push Not at hdα
    rw [max_eq_left hdα.le] at hineq
    by_cases hprod : d ^ 2 ≤ α * γ
    · have hdγ : d < γ := by nlinarith
      have hstrict : (d - α) ^ 2 < (m - α) * (γ - α) := by
        rw [sq]
        exact mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
      exfalso; nlinarith [sq_nonneg (t - β)]
    · push Not at hprod
      have hγα : γ = α := by
        let x := Real.sqrt α
        let y := Real.sqrt γ
        have hx2 : x ^ 2 = α := Real.sq_sqrt hα_pos.le
        have hy2 : y ^ 2 = γ := Real.sq_sqrt (by linarith)
        have hxy_nonneg : 0 ≤ x * y := by positivity
        have hxy_sq : (x * y) ^ 2 = α * γ := by rw [mul_pow, hx2, hy2]
        have hβ_abs : |β| ≤ x * y := by
          rw [← abs_of_nonneg hxy_nonneg, ← sq_le_sq]; linarith
        have hxy_lt_d : x * y < d := by nlinarith
        have htb_abs : d - x * y ≤ |t - β| := by
          have h1 : |t| - |β| ≤ |t - β| := abs_sub_abs_le_abs_sub t β
          linarith
        have htb_sq : (d - x * y) ^ 2 ≤ (t - β) ^ 2 := by
          rw [← sq_abs (t - β)]
          exact pow_le_pow_left₀ (by linarith) htb_abs 2
        have hid : (d - x ^ 2) * (y ^ 2 - x ^ 2) + (d - x * y) ^ 2 - (d - x ^ 2) ^ 2 =
            d * (y - x) ^ 2 := by ring
        rw [hx2, hy2] at hid
        have hmd : 0 ≤ (m - d) * (γ - α) := mul_nonneg (by linarith) (by linarith)
        have hdyx : 0 ≤ d * (y - x) ^ 2 := by positivity
        nlinarith
      subst γ
      have htb_sq : (t - β) ^ 2 ≤ (d - α) ^ 2 := by nlinarith
      have htb_bounds : -(d - α) ≤ t - β ∧ t - β ≤ d - α :=
        abs_le_of_sq_le_sq' htb_sq (by linarith)
      have hβ_bounds : -α ≤ β ∧ β ≤ α :=
        abs_le_of_sq_le_sq' (by nlinarith) hα_pos.le
      refine Or.inr ⟨hdα, rfl, ?_⟩
      rcases le_or_gt 0 t with ht_pos | ht_neg
      · have ht_ge : d ≤ t := by rwa [abs_of_nonneg ht_pos] at ht
        exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
      · have ht_le : t ≤ -d := by have := abs_of_neg ht_neg; linarith
        exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩

private def twoOutSub {k : ℕ} (r s : Fin k) (H : Matrix (Fin k) (Fin k) ℝ) :
    Matrix {x : Fin k // x ≠ r ∧ x ≠ s} {x : Fin k // x ≠ r ∧ x ≠ s} ℝ :=
  H.submatrix Subtype.val Subtype.val

private lemma cloning_dichotomy_ordered {k : ℕ} (hk : 3 ≤ k) {m d : ℝ} (hd : 0 < d)
    (hdm : d < m) {H : Matrix (Fin k) (Fin k) ℝ} (hPD : H.PosDef)
    (hmem : H ∈ ehlichFeasible k m d) (hmax : IsMaxOn Matrix.det (ehlichFeasible k m d) H)
    {r s : Fin k} (hrs : r ≠ s)
    (hord : (fun x : {x : Fin k // x ≠ r ∧ x ≠ s} ↦ H x.val r) ⬝ᵥ
        ((twoOutSub r s H)⁻¹ *ᵥ fun x ↦ H x.val r) ≤
      (fun x : {x : Fin k // x ≠ r ∧ x ≠ s} ↦ H x.val s) ⬝ᵥ
        ((twoOutSub r s H)⁻¹ *ᵥ fun x ↦ H x.val s)) :
    H⁻¹ r s = 0 ∨ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      H *ᵥ (Pi.single r 1 - ε • Pi.single s 1) =
        (m - d) • (Pi.single r 1 - ε • Pi.single s 1) := by
  let I := {x : Fin k // x ≠ r ∧ x ≠ s}
  let e : I ⊕ Fin 2 ≃ Fin k := twoOutEquiv hrs
  have hcardI : 0 < Fintype.card I := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega
  have hneI : Nonempty I := Fintype.card_pos_iff.mp hcardI
  let W : Matrix I I ℝ := twoOutSub r s H
  have hW : W.PosDef := hPD.submatrix Subtype.val_injective
  cases hW.isUnit.nonempty_invertible
  let u : I → ℝ := fun x ↦ H x.val r
  let v : I → ℝ := fun x ↦ H x.val s
  let t : ℝ := H r s
  let B : Matrix I (Fin 2) ℝ := Matrix.of fun x j ↦ if j = 0 then u x else v x
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then m else t
  have hsymm : ∀ i j, H j i = H i j := fun i j ↦ by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hPD.1 i) j
  have hH_re : H.submatrix e e = fromBlocks W B Bᵀ T := by
    ext (x | i) (y | j)
    · rfl
    · fin_cases j <;> simp [e, twoOutEquiv, B, u, v]
    · fin_cases i <;> simp [e, twoOutEquiv, B, u, v, hsymm]
    · fin_cases i <;> fin_cases j <;> simp [e, twoOutEquiv, T, t, hmem.2.1, hsymm]
  have hH_re_PD : (fromBlocks W B Bᵀ T).PosDef := hH_re ▸ hPD.submatrix e.injective
  let α : ℝ := u ⬝ᵥ (W⁻¹ *ᵥ u)
  let γ : ℝ := v ⬝ᵥ (W⁻¹ *ᵥ v)
  let β : ℝ := u ⬝ᵥ (W⁻¹ *ᵥ v)
  have hu_ne : u ≠ 0 := by
    obtain ⟨x₀⟩ := hneI
    intro h0
    have h1 : u x₀ = 0 := congr_fun h0 x₀
    have h2 : d ≤ |u x₀| := hmem.2.2 x₀.val r x₀.property.1
    simp [h1] at h2; linarith
  have hα_pos : 0 < α := by
    simpa [α, star_trivial] using hW.inv.dotProduct_mulVec_pos hu_ne
  have hcs : β ^ 2 ≤ α * γ := by
    simpa [α, γ, β, star_trivial, sq] using hW.inv.star_dotProduct_mulVec_mul_le u v
  have hW_symm : ∀ x y, W⁻¹ y x = W⁻¹ x y := fun x y ↦ by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hW.inv.1 x) y
  have hβ_symm : v ⬝ᵥ (W⁻¹ *ᵥ u) = β := by
    have h := hW.inv.1.star_dotProduct_mulVec_comm u v
    simp only [star_trivial] at h
    exact h.symm
  let S : Matrix (Fin 2) (Fin 2) ℝ := T - Bᵀ * W⁻¹ * B
  have hBWB : ∀ a b : Fin 2,
      (Bᵀ * W⁻¹ * B) a b = (fun x ↦ B x a) ⬝ᵥ (W⁻¹ *ᵥ fun y ↦ B y b) := fun a b ↦ by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
  have hS_entries : S 0 0 = m - α ∧ S 1 1 = m - γ ∧ S 0 1 = t - β ∧ S 1 0 = t - β := by
    have hB0 : (fun x ↦ B x 0) = u := rfl
    have hB1 : (fun x ↦ B x 1) = v := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S, T, hBWB, hB0, hB1, α, γ, β, hβ_symm]
  have hS_PSD : S.PosSemidef := by
    have h := (hW.fromBlocks₁₁ B T).mp (by simpa [conjTranspose_eq_transpose_of_trivial] using
      hH_re_PD.posSemidef)
    simpa [S, conjTranspose_eq_transpose_of_trivial] using h
  have hdet_H : H.det = W.det * ((m - α) * (m - γ) - (t - β) ^ 2) := by
    rw [← det_submatrix_equiv_self e H, hH_re, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    congr 1
    rw [show T - Bᵀ * W⁻¹ * B = S from rfl, det_fin_two, hS_entries.1, hS_entries.2.1,
      hS_entries.2.2.1, hS_entries.2.2.2, sq]
  have hS_det_pos : 0 < (m - α) * (m - γ) - (t - β) ^ 2 := by
    have hpos := hPD.det_pos
    rw [hdet_H] at hpos
    exact pos_of_mul_pos_right hpos hW.det_pos.le
  have hS00 : 0 ≤ m - α := by
    simpa [hS_entries.1, star_trivial, Matrix.mulVec] using
      hS_PSD.dotProduct_mulVec_nonneg (Pi.single 0 1)
  have hS11 : 0 ≤ m - γ := by
    simpa [hS_entries.2.1, star_trivial, Matrix.mulVec] using
      hS_PSD.dotProduct_mulVec_nonneg (Pi.single 1 1)
  have hγm : γ < m := by
    by_contra hle; have h0 : m - γ = 0 := by linarith
    rw [h0] at hS_det_pos; nlinarith [sq_nonneg (t - β)]
  let s₀ : ℝ := max d α
  have hs₀_lt_m : s₀ < m := max_lt hdm (by linarith)
  let B' : Matrix I (Fin 2) ℝ := Matrix.of fun x _ ↦ u x
  let T' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then m else s₀
  let S' : Matrix (Fin 2) (Fin 2) ℝ := T' - B'ᵀ * W⁻¹ * B'
  have hB'WB' : ∀ a b : Fin 2, (B'ᵀ * W⁻¹ * B') a b = α := fun a b ↦ by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, B', α]
  have hS'_eq : S' = Matrix.of fun a b : Fin 2 ↦ if a = b then m - α else s₀ - α := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [S', T', hB'WB']
  have hS'_PSD : S'.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext a b; fin_cases a <;> fin_cases b <;>
      simp [hS'_eq]) fun z ↦ ?_
    simp only [hS'_eq, star_trivial, Fin.sum_univ_two, dotProduct, Matrix.mulVec, of_apply,
      ite_true, Fin.isValue, one_ne_zero, zero_ne_one, ite_false]
    have h1 : 0 ≤ m - s₀ := by linarith
    have h2 : 0 ≤ s₀ - α := sub_nonneg.mpr (le_max_right d α)
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 0 + z 1)]
  let H'_re : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℝ := fromBlocks W B' B'ᵀ T'
  let H' : Matrix (Fin k) (Fin k) ℝ := H'_re.submatrix e.symm e.symm
  have hH'_mem : H' ∈ ehlichFeasible k m d := by
    have hPSD_re : H'_re.PosSemidef := by
      have := (hW.fromBlocks₁₁ B' T').mpr (by simpa [S', conjTranspose_eq_transpose_of_trivial]
        using hS'_PSD)
      simpa [H'_re, conjTranspose_eq_transpose_of_trivial] using this
    refine ⟨hPSD_re.submatrix _, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · generalize hxi : e.symm i = xi
      rcases xi with x | a
      · simp [H', H'_re, hxi, W, twoOutSub, hmem.2.1]
      · fin_cases a <;> simp [H', H'_re, hxi, T']
    · have heij : e.symm i ≠ e.symm j := e.symm.injective.ne hij
      generalize hxi : e.symm i = xi
      generalize hxj : e.symm j = xj
      rw [hxi, hxj] at heij
      rcases xi with x | a <;> rcases xj with y | b
      · simp only [H', H'_re, submatrix_apply, hxi, hxj, fromBlocks_apply₁₁, W, twoOutSub]
        exact hmem.2.2 x.val y.val (Subtype.coe_ne_coe.mpr (by simpa using heij))
      · simp only [H', H'_re, submatrix_apply, hxi, hxj, fromBlocks_apply₁₂, B', of_apply]
        exact hmem.2.2 x.val r x.property.1
      · simp only [H', H'_re, submatrix_apply, hxi, hxj, fromBlocks_apply₂₁, transpose_apply,
          B', of_apply]
        exact hmem.2.2 y.val r y.property.1
      · have hab : a ≠ b := by simpa using heij
        simp only [H', H'_re, submatrix_apply, hxi, hxj, fromBlocks_apply₂₂, T', of_apply,
          hab, ↓reduceIte]
        have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hd (le_max_left d α)
        rw [abs_of_pos hs₀_pos]
        exact le_max_left d α
  have hdet_H' : H'.det = W.det * ((m - α) ^ 2 - (s₀ - α) ^ 2) := by
    dsimp only [H', H'_re]
    rw [det_submatrix_equiv_self, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
      show T' - B'ᵀ * W⁻¹ * B' = S' from rfl, hS'_eq, det_fin_two]
    simp [sq]
  have hineq : (m - α) ^ 2 - (max d α - α) ^ 2 ≤ (m - α) * (m - γ) - (t - β) ^ 2 := by
    have hle : H'.det ≤ H.det := hmax hH'_mem
    rw [hdet_H', hdet_H] at hle
    exact le_of_mul_le_mul_left hle hW.det_pos
  rcases ehlich_scalar_cloning hd hdm hα_pos hord hγm (hmem.2.2 r s hrs) hcs hineq with
    ⟨_, _, htβ⟩ | ⟨_, hγα, ε, hε, hβ, ht_eq⟩
  · left
    let z_re : I ⊕ Fin 2 → ℝ := Sum.elim (-(W⁻¹ *ᵥ v)) (Pi.single 1 1)
    have hmul_re : fromBlocks W B Bᵀ T *ᵥ z_re = (m - γ) • Pi.single (.inr 1) 1 := by
      have hWW : W *ᵥ (-(W⁻¹ *ᵥ v)) = -v := by
        rw [mulVec_neg, mulVec_mulVec,
          mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hW.det_pos.ne'), one_mulVec]
      have hB1 : B *ᵥ (Pi.single 1 1 : Fin 2 → ℝ) = v := by
        ext y; simp [B, Matrix.mulVec]
      have hBT0 : (Bᵀ *ᵥ (-(W⁻¹ *ᵥ v))) 0 = -β := by
        simp [Matrix.mulVec, dotProduct, B, β]
      have hBT1 : (Bᵀ *ᵥ (-(W⁻¹ *ᵥ v))) 1 = -γ := by
        simp [Matrix.mulVec, dotProduct, B, γ]
      rw [fromBlocks_mulVec]
      ext (x | a)
      · simp [z_re, hWW, hB1]
      · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, z_re]
        rw [show Sum.elim (-(W⁻¹ *ᵥ v)) (Pi.single (1 : Fin 2) 1) ∘ Sum.inl = -(W⁻¹ *ᵥ v) from rfl,
          show Sum.elim (-(W⁻¹ *ᵥ v)) (Pi.single (1 : Fin 2) 1) ∘ Sum.inr = Pi.single 1 1 from rfl]
        fin_cases a <;> dsimp
        · rw [hBT0]; simp [T, Matrix.mulVec, t, htβ]
        · rw [hBT1]; simp [T, Matrix.mulVec]; ring
    let z : Fin k → ℝ := z_re ∘ e.symm
    have hmul_H : H *ᵥ z = (m - γ) • Pi.single s 1 := by
      ext i
      have h1 := congr_fun hmul_re (e.symm i)
      rw [← hH_re] at h1
      have hsub : ((H.submatrix e e) *ᵥ z_re) (e.symm i) = (H *ᵥ z) i := by
        simp [z, Matrix.mulVec, dotProduct, ← e.sum_comp]
      rw [hsub] at h1
      have hrhs : ((m - γ) • (Pi.single (.inr 1) 1 : I ⊕ Fin 2 → ℝ)) (e.symm i) =
          ((m - γ) • (Pi.single s 1 : Fin k → ℝ)) i := by
        have hes : e.symm s = .inr 1 := e.symm_apply_eq.mpr (by simp [e, twoOutEquiv])
        by_cases his : i = s
        · rw [his, hes]; simp
        · have hne : e.symm i ≠ .inr 1 := fun h ↦ his (by
            have h' := congr_arg e h
            rw [e.apply_symm_apply] at h'
            simpa [e, twoOutEquiv] using h')
          simp [his, hne]
      exact h1.trans hrhs
    have hz_inv : z = (m - γ) • (H⁻¹ *ᵥ Pi.single s 1) := by
      have h := congr_arg (H⁻¹ *ᵥ ·) hmul_H
      rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), one_mulVec,
        mulVec_smul] at h
    have hzr : z r = 0 := by
      have : e.symm r = .inr 0 := e.symm_apply_eq.mpr (by simp [e, twoOutEquiv])
      simp [z, this, z_re]
    have h0 := congr_fun hz_inv r
    rw [hzr, Pi.smul_apply, mulVec_single_one_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (by linarith)
  · right
    have hεsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have huv_quad : (u - ε • v) ⬝ᵥ (W⁻¹ *ᵥ (u - ε • v)) = 0 := by
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      have hα_def : u ⬝ᵥ (W⁻¹ *ᵥ u) = α := rfl
      have hγ_def : v ⬝ᵥ (W⁻¹ *ᵥ v) = γ := rfl
      have hβ_def : u ⬝ᵥ (W⁻¹ *ᵥ v) = β := rfl
      have hγα' : γ = α := hγα
      rw [hα_def, hγ_def, hβ_def, hβ_symm, hγα', hβ]
      linear_combination -α * hεsq
    have huv : u = ε • v := by
      refine sub_eq_zero.mp ?_
      by_contra hne
      exact (hW.inv.dotProduct_mulVec_pos hne).ne' (by simpa [star_trivial] using huv_quad)
    refine ⟨ε, hε, ?_⟩
    ext i
    by_cases hir : i = r
    · rw [hir]
      simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, mulVec_single_one_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hrs, smul_eq_mul, mul_one, mul_zero, sub_zero,
        hmem.2.1]
      rw [ht_eq, show ε * (ε * d) = ε ^ 2 * d by ring, hεsq, one_mul]
    · by_cases his : i = s
      · rw [his]
        simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, mulVec_single_one_apply,
          Pi.single_eq_of_ne hrs.symm, Pi.single_eq_same, smul_eq_mul, mul_one, zero_sub,
          hmem.2.1, hsymm r s]
        rw [ht_eq]; ring
      · have hxi : u ⟨i, hir, his⟩ = ε * v ⟨i, hir, his⟩ := congr_fun huv ⟨i, hir, his⟩
        simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, mulVec_single_one_apply,
          Pi.single_eq_of_ne hir, Pi.single_eq_of_ne his, smul_eq_mul, sub_self, mul_zero]
        exact sub_eq_zero.mpr hxi

private lemma cloning_dichotomy {k : ℕ} (hk : 3 ≤ k) {m d : ℝ} (hd : 0 < d) (hdm : d < m)
    {H : Matrix (Fin k) (Fin k) ℝ} (hPD : H.PosDef) (hmem : H ∈ ehlichFeasible k m d)
    (hmax : IsMaxOn Matrix.det (ehlichFeasible k m d) H) {r s : Fin k} (hrs : r ≠ s) :
    H⁻¹ r s = 0 ∨ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      H *ᵥ (Pi.single r 1 - ε • Pi.single s 1) =
        (m - d) • (Pi.single r 1 - ε • Pi.single s 1) := by
  let α_of := fun a b : Fin k ↦
    (fun x : {x : Fin k // x ≠ a ∧ x ≠ b} ↦ H x.val a) ⬝ᵥ
      ((twoOutSub a b H)⁻¹ *ᵥ fun x ↦ H x.val a)
  let hswap : {x : Fin k // x ≠ r ∧ x ≠ s} ≃ {x : Fin k // x ≠ s ∧ x ≠ r} :=
    Equiv.subtypeEquivRight fun _ ↦ and_comm
  have hsymm_α : ∀ a b : Fin k,
      (fun x : {x : Fin k // x ≠ s ∧ x ≠ r} ↦ H x.val a) ⬝ᵥ
        ((twoOutSub s r H)⁻¹ *ᵥ fun x ↦ H x.val b) =
      (fun x : {x : Fin k // x ≠ r ∧ x ≠ s} ↦ H x.val a) ⬝ᵥ
        ((twoOutSub r s H)⁻¹ *ᵥ fun x ↦ H x.val b) := by
    intro a b
    have hsub : twoOutSub s r H = (twoOutSub r s H).submatrix hswap.symm hswap.symm := by
      ext x y; rfl
    have hinv : (twoOutSub s r H)⁻¹ =
        ((twoOutSub r s H)⁻¹).submatrix hswap.symm hswap.symm := by
      rw [hsub, inv_submatrix_equiv]
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec, submatrix_apply]
    rw [← hswap.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [← hswap.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rfl
  rcases le_total (α_of r s) (α_of s r) with hle | hge
  · dsimp only [α_of] at hle; rw [hsymm_α s s] at hle
    exact cloning_dichotomy_ordered hk hd hdm hPD hmem hmax hrs hle
  · dsimp only [α_of] at hge; rw [← hsymm_α r r] at hge
    rcases cloning_dichotomy_ordered hk hd hdm hPD hmem hmax hrs.symm hge with h0 | ⟨ε, hε, heig⟩
    · left
      have hsymm_inv : H⁻¹ r s = H⁻¹ s r := by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hPD.inv.1 s) r
      exact hsymm_inv.trans h0
    · right
      refine ⟨ε, hε, ?_⟩
      have hmul := congr_arg ((-ε) • ·) heig
      rw [← mulVec_smul, smul_comm] at hmul
      have hvec : (-ε) • (Pi.single s (1 : ℝ) - ε • Pi.single r 1) =
          Pi.single r 1 - ε • Pi.single s 1 := by
        have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
        rw [smul_sub, smul_smul, neg_mul, hεsq, neg_one_smul, sub_neg_eq_add, add_comm, neg_smul,
          ← sub_eq_add_neg]
      rwa [hvec] at hmul

private lemma eq_sign_mul_of_isMaxOn_ehlichFeasible {k : ℕ} (hk : 3 ≤ k) {m d : ℝ}
    (hd : 0 < d) (hdm : d < m) {H : Matrix (Fin k) (Fin k) ℝ}
    (hmem : H ∈ ehlichFeasible k m d) (hmax : IsMaxOn Matrix.det (ehlichFeasible k m d) H) :
    ∃ ε : Fin k → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, i ≠ j → H i j = ε i * ε j * d := by
  obtain ⟨hH₀_PD, hH₀_mem⟩ := ehlichModel_mem_and_posDef (k := k) hd hdm
  have hPD : H.PosDef := hmem.1.posDef_iff_det_ne_zero.mpr
    (lt_of_lt_of_le hH₀_PD.det_pos (hmax hH₀_mem)).ne'
  let r₀ : Fin k := ⟨0, by omega⟩
  let Rel : Fin k → Prop := fun s ↦ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    H *ᵥ (Pi.single r₀ 1 - ε • Pi.single s 1) =
      (m - d) • (Pi.single r₀ 1 - ε • Pi.single s 1)
  have hRel_r₀ : Rel r₀ := ⟨1, Or.inl rfl, by simp⟩
  have hRel_all : ∀ s : Fin k, Rel s := by
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨q₀, hq₀⟩ := hnot_all
    have hinv_symm : ∀ a b, H⁻¹ b a = H⁻¹ a b := fun a b ↦ by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hPD.inv.1 a) b
    have hinv_r₀ : ∀ q, ¬ Rel q → H⁻¹ q r₀ = 0 := fun q hq ↦ by
      have hne : r₀ ≠ q := fun h ↦ hq (h ▸ hRel_r₀)
      rcases cloning_dichotomy hk hd hdm hPD hmem hmax hne with h0 | heig
      · exact (hinv_symm r₀ q).trans h0
      · exact absurd heig hq
    have hinv_zero : ∀ s q, Rel s → ¬ Rel q → H⁻¹ q s = 0 := by
      intro s q ⟨ε, hε, heig⟩ hq
      have hqr₀ : q ≠ r₀ := fun h ↦ hq (h ▸ hRel_r₀)
      have hqs : q ≠ s := fun h ↦ hq (h ▸ ⟨ε, hε, heig⟩)
      let w := Pi.single r₀ (1 : ℝ) - ε • Pi.single s 1
      have hw : w = (m - d) • (H⁻¹ *ᵥ w) := by
        have h := congr_arg (H⁻¹ *ᵥ ·) heig
        rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'),
          one_mulVec, mulVec_smul] at h
      have hwq := congr_fun hw q
      have hwq0 : w q = 0 := by simp [w, hqr₀, hqs]
      rw [hwq0] at hwq
      dsimp only [w] at hwq
      rw [Pi.smul_apply, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        mulVec_single_one_apply, mulVec_single_one_apply, hinv_r₀ q hq, zero_sub,
        smul_eq_mul, smul_eq_mul] at hwq
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hmd_ne : m - d ≠ 0 := by linarith
      have hprod0 : ε * H⁻¹ q s = 0 :=
        neg_eq_zero.mp ((mul_eq_zero.mp hwq.symm).resolve_left hmd_ne)
      exact (mul_eq_zero.mp hprod0).resolve_left hε_ne
    classical
    let y : Fin k → ℝ := H *ᵥ Pi.single r₀ 1
    let y₁ : Fin k → ℝ := fun i ↦ if Rel i then y i else 0
    let y₂ : Fin k → ℝ := fun i ↦ if Rel i then 0 else y i
    have hy_sum : y₁ + y₂ = y := by ext i; by_cases h : Rel i <;> simp [y₁, y₂, h]
    have hinv_y : H⁻¹ *ᵥ y₁ + H⁻¹ *ᵥ y₂ = Pi.single r₀ 1 := by
      rw [← mulVec_add, hy_sum]
      dsimp only [y]
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), one_mulVec]
    have hy₂_orth : ∀ q, ¬ Rel q → (H⁻¹ *ᵥ y₂) q = 0 := fun q hq ↦ by
      have hqr₀ : q ≠ r₀ := fun h ↦ hq (h ▸ hRel_r₀)
      have hy₁_q : (H⁻¹ *ᵥ y₁) q = 0 := by
        simp only [Matrix.mulVec, dotProduct, y₁]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : Rel i
        · simp [hi, hinv_zero i q hi hq]
        · simp [hi]
      have hsum_q := congr_fun hinv_y q
      simpa [Pi.add_apply, hy₁_q, hqr₀] using hsum_q
    have hy₂_quad : y₂ ⬝ᵥ (H⁻¹ *ᵥ y₂) = 0 := by
      simp only [dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : Rel i
      · simp [y₂, hi]
      · simp [hy₂_orth i hi]
    have hy₂_zero : y₂ = 0 := by
      by_contra hne
      exact (hPD.inv.dotProduct_mulVec_pos hne).ne' (by simpa [star_trivial] using hy₂_quad)
    have hHq₀ : H q₀ r₀ = 0 := by
      have h := congr_fun hy₂_zero q₀
      simpa [y₂, hq₀, y] using h
    have hq₀_ne : q₀ ≠ r₀ := fun h ↦ hq₀ (h ▸ hRel_r₀)
    have hd_le := hmem.2.2 q₀ r₀ hq₀_ne
    rw [hHq₀, abs_zero] at hd_le
    linarith
  classical
  let ε : Fin k → ℝ := fun s ↦ if s = r₀ then 1 else (hRel_all s).choose
  have hε_pm : ∀ s, ε s = 1 ∨ ε s = -1 := fun s ↦ by
    by_cases hs : s = r₀
    · simp [ε, hs]
    · simpa [ε, hs] using (hRel_all s).choose_spec.1
  have hε_eig : ∀ s, H *ᵥ (Pi.single r₀ 1 - ε s • Pi.single s 1) =
      (m - d) • (Pi.single r₀ 1 - ε s • Pi.single s 1) := fun s ↦ by
    by_cases hs : s = r₀
    · subst hs; simp [ε]
    · simpa [ε, hs] using (hRel_all s).choose_spec.2
  have hsymm : ∀ i j, H j i = H i j := fun i j ↦ by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hPD.1 i) j
  have hε_sq : ∀ s, ε s * ε s = 1 := fun s ↦ by rcases hε_pm s with h | h <;> simp [h]
  have hr₀_entry : ∀ s, s ≠ r₀ → H r₀ s = ε s * d := fun s hs ↦ by
    have h := congr_fun (hε_eig s) r₀
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, mulVec_single_one_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hs.symm, smul_eq_mul, mul_one, mul_zero, sub_zero,
      hmem.2.1] at h
    linear_combination -ε s * h - H r₀ s * hε_sq s
  refine ⟨ε, hε_pm, fun i j hij ↦ ?_⟩
  by_cases hir₀ : i = r₀
  · subst hir₀; simp [ε, hr₀_entry j hij.symm]
  · by_cases hjr₀ : j = r₀
    · subst hjr₀; rw [hsymm r₀ i, hr₀_entry i hir₀]; simp [ε]
    · have h := congr_fun (hε_eig j) i
      simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, mulVec_single_one_apply,
        Pi.single_eq_of_ne hir₀, Pi.single_eq_of_ne hij, smul_eq_mul, sub_self, mul_zero] at h
      rw [hsymm r₀ i, hr₀_entry i hir₀] at h
      linear_combination -ε j * h - H i j * hε_sq j

/-- **Ehlich's positive-definite off-diagonal determinant bound** (Ehlich 1964, Hilfssatz 2.2):
for `1 ≤ k`, every real `k × k` positive-definite matrix `H` with diagonal `m` and off-diagonal
entries satisfying `d ≤ |H i j|` (`0 < d < m`) has
`H.det ≤ (m - d) ^ (k - 1) * (m + (k - 1) * d)`. -/
theorem PosDef.det_le_ehlich {k : ℕ} (hk : 1 ≤ k) {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) {m d : ℝ} (hd : 0 < d) (hdm : d < m) (hdiag : ∀ i, H i i = m)
    (hoff : ∀ i j, i ≠ j → d ≤ |H i j|) :
    H.det ≤ (m - d) ^ (k - 1) * (m + (k - 1 : ℝ) * d) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [hdiag 0]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
    · have hsymm : H 1 0 = H 0 1 := by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hH.1 0) 1
      have hd01 : d ^ 2 ≤ (H 0 1) ^ 2 := by
        rw [← sq_abs (H 0 1)]
        exact pow_le_pow_left₀ hd.le (hoff 0 1 (by decide)) 2
      rw [det_fin_two, hdiag 0, hdiag 1, hsymm]
      norm_num; nlinarith
    · have hk3' : 3 ≤ k := Nat.succ_le_of_lt hk3
      obtain ⟨_, hH₀_mem⟩ := ehlichModel_mem_and_posDef (k := k) hd hdm
      have hcont : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
        rw [show (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) = fun M ↦ M.det from rfl]
        simp only [det_apply]
        fun_prop
      obtain ⟨Hstar, hstar_mem, hstar_max⟩ :=
        (isCompact_ehlichFeasible k hd hdm).exists_isMaxOn ⟨_, hH₀_mem⟩ hcont.continuousOn
      obtain ⟨ε, hε, hstar_off⟩ :=
        eq_sign_mul_of_isMaxOn_ehlichFeasible hk3' hd hdm hstar_mem hstar_max
      have hstar_det := det_signed_ehlichModel hk hε hstar_mem.2.1 hstar_off
      exact hstar_det ▸ hstar_max ⟨hH.posSemidef, hdiag, hoff⟩

/-- **Equality in Ehlich's positive-definite off-diagonal bound**: equality holds if and only if
there exist signs `ε : Fin k → {1, -1}` such that `H i j = ε i * ε j * d` for all `i ≠ j`. -/
theorem PosDef.det_eq_ehlich_iff {k : ℕ} (hk : 1 ≤ k) {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) {m d : ℝ} (hd : 0 < d) (hdm : d < m) (hdiag : ∀ i, H i i = m)
    (hoff : ∀ i j, i ≠ j → d ≤ |H i j|) :
    H.det = (m - d) ^ (k - 1) * (m + (k - 1 : ℝ) * d) ↔
      ∃ ε : Fin k → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, i ≠ j → H i j = ε i * ε j * d := by
  refine ⟨fun heq ↦ ?_, fun ⟨ε, hε, hoff_eq⟩ ↦ det_signed_ehlichModel hk hε hdiag hoff_eq⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
    · have hsymm : H 1 0 = H 0 1 := by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hH.1 0) 1
      rw [det_fin_two, hdiag 0, hdiag 1, hsymm] at heq
      have hsq : (H 0 1) ^ 2 = d ^ 2 := by norm_num at heq; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h01 | h01
      · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp_all
      · refine ⟨![1, -1], fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp_all
    · have hk3' : 3 ≤ k := Nat.succ_le_of_lt hk3
      have hmem : H ∈ ehlichFeasible k m d := ⟨hH.posSemidef, hdiag, hoff⟩
      have hmax : IsMaxOn Matrix.det (ehlichFeasible k m d) H := by
        intro H' hH'
        by_cases hdet0 : H'.det ≤ 0
        · exact hdet0.trans hH.det_pos.le
        · push Not at hdet0
          have hPD' : H'.PosDef := hH'.1.posDef_iff_det_ne_zero.mpr hdet0.ne'
          exact heq.symm ▸ hPD'.det_le_ehlich hk hd hdm hH'.2.1 hH'.2.2
      exact eq_sign_mul_of_isMaxOn_ehlichFeasible hk3' hd hdm hmem hmax

end PosDefEhlich

/-! ### 3. Ehlich–Wojtas `2 mod 4` Bound and Sum-of-Two-Squares Obstruction -/

section EhlichWojtas

private def rowNegCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℕ :=
  #(Finset.univ.filter fun l : Fin n ↦ M i l = -1)

private lemma abs_gram_ge_two_of_same_parity {v : ℕ} (hv : Odd v)
    {M : Matrix (Fin (2 * v)) (Fin (2 * v)) ℤ} (hM : M.IsPmOneMatrix) {i j : Fin (2 * v)}
    (hpar : Even (rowNegCount M i) ↔ Even (rowNegCount M j)) :
    2 ≤ |(M * Mᵀ) i j| := by
  let p : Fin (2 * v) → Fin (2 * v) → ℤ := fun r l ↦ if M r l = -1 then 1 else 0
  have hp_eq : ∀ r l, M r l = 1 - 2 * p r l := fun r l ↦ by
    rcases hM.apply_eq_one_or_neg_one r l with h | h <;> simp [p, h]
  have hp_sum : ∀ r, ∑ l : Fin (2 * v), p r l = (rowNegCount M r : ℤ) := fun r ↦ by
    simp [p, rowNegCount]
  have hgram : (M * Mᵀ) i j =
      2 * (v : ℤ) - 2 * ((rowNegCount M i : ℤ) + (rowNegCount M j : ℤ)) +
        4 * ∑ l : Fin (2 * v), p i l * p j l := by
    calc
      (M * Mᵀ) i j = ∑ l : Fin (2 * v), (1 - 2 * p i l) * (1 - 2 * p j l) := by
        simp [Matrix.mul_apply, ← hp_eq]
      _ = ∑ l : Fin (2 * v), (1 - 2 * p i l - 2 * p j l + 4 * (p i l * p j l)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 2 * (v : ℤ) - 2 * ((rowNegCount M i : ℤ) + (rowNegCount M j : ℤ)) +
            4 * ∑ l : Fin (2 * v), p i l * p j l := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
  obtain ⟨q, rfl⟩ := hv
  have hpar_sum : ∃ t : ℤ, (rowNegCount M i : ℤ) + (rowNegCount M j : ℤ) = 2 * t := by
    by_cases he : Even (rowNegCount M i)
    · obtain ⟨a, ha⟩ := he; obtain ⟨b, hb⟩ := hpar.mp ⟨a, ha⟩
      exact ⟨a + b, by omega⟩
    · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp he
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp (hpar.not.mp he)
      exact ⟨a + b + 1, by omega⟩
  obtain ⟨t, ht⟩ := hpar_sum
  rw [ht] at hgram
  set S := ∑ l : Fin (2 * (2 * q + 1)), p i l * p j l
  have hmod : (M * Mᵀ) i j = 2 + 4 * ((q : ℤ) - t + S) := by push_cast at hgram; linarith
  rw [hmod]
  rcases le_or_gt 0 ((q : ℤ) - t + S) with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

private def ehlichBlockVal (v x : ℕ) : ℝ :=
  if x = 0 then 1 else ((2 * (v : ℝ) - 2) ^ (x - 1) * ((2 * (v : ℝ)) + (x - 1 : ℝ) * 2))

@[simp] private lemma ehlichBlockVal_zero (v : ℕ) : ehlichBlockVal v 0 = 1 := rfl

private lemma ehlichBlockVal_eq_of_pos {v x : ℕ} (hx : 1 ≤ x) :
    ehlichBlockVal v x = 2 ^ x * ((v : ℝ) - 1) ^ (x - 1) * ((v : ℝ) + (x : ℝ) - 1) := by
  have hx0 : x ≠ 0 := by omega
  simp only [ehlichBlockVal, hx0, ↓reduceIte]
  have h1 : (2 * (v : ℝ) - 2) ^ (x - 1) = 2 ^ (x - 1) * ((v : ℝ) - 1) ^ (x - 1) := by
    rw [← mul_pow]; congr 1; ring
  have h2 : (2 : ℝ) ^ x = 2 ^ (x - 1) * 2 := by
    conv_lhs => rw [show x = (x - 1) + 1 by omega, pow_succ]
  rw [h1, h2]; ring

private lemma ehlichBlockVal_self {v : ℕ} (hv : 1 ≤ v) :
    ehlichBlockVal v v = (ehlichBound v : ℝ) := by
  rw [ehlichBlockVal_eq_of_pos hv, ehlichBound_def]
  push_cast; ring

private lemma ehlichBlockVal_two_mul_lt {v : ℕ} (hv : 3 ≤ v) :
    ehlichBlockVal v (2 * v) < ehlichBlockVal v v * ehlichBlockVal v v := by
  rw [ehlichBlockVal_eq_of_pos (by omega), ehlichBlockVal_eq_of_pos (by omega)]
  have hpow_pos : (0 : ℝ) < 2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 2) := by
    have : (0 : ℝ) < (v : ℝ) - 1 := by exact_mod_cast (show 0 < (v : ℤ) - 1 by omega)
    positivity
  have h2 : (2 : ℝ) ^ v * 2 ^ v = 2 ^ (2 * v) := by rw [← pow_add, two_mul]
  have hv1 : ((v : ℝ) - 1) ^ (2 * v - 1) = ((v : ℝ) - 1) ^ (2 * v - 2) * ((v : ℝ) - 1) := by
    conv_lhs => rw [show 2 * v - 1 = (2 * v - 2) + 1 by omega, pow_succ]
  have hv2 : ((v : ℝ) - 1) ^ (v - 1) * ((v : ℝ) - 1) ^ (v - 1) =
      ((v : ℝ) - 1) ^ (2 * v - 2) := by
    rw [← pow_add, show (v - 1) + (v - 1) = 2 * v - 2 by omega]
  have hquad : ((v : ℝ) - 1) * ((v : ℝ) + (2 * v : ℕ) - 1) <
      ((v : ℝ) + (v : ℝ) - 1) * ((v : ℝ) + (v : ℝ) - 1) := by
    push_cast
    have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
    nlinarith
  calc
    2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 1) * ((v : ℝ) + (2 * v : ℕ) - 1)
        = (2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 2)) *
            (((v : ℝ) - 1) * ((v : ℝ) + (2 * v : ℕ) - 1)) := by rw [hv1]; ring
    _ < (2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 2)) *
          (((v : ℝ) + (v : ℝ) - 1) * ((v : ℝ) + (v : ℝ) - 1)) :=
        mul_lt_mul_of_pos_left hquad hpow_pos
    _ = (2 ^ v * ((v : ℝ) - 1) ^ (v - 1) * ((v : ℝ) + (v : ℝ) - 1)) *
          (2 ^ v * ((v : ℝ) - 1) ^ (v - 1) * ((v : ℝ) + (v : ℝ) - 1)) := by
        rw [← h2, ← hv2]; ring

private lemma ehlichBlockVal_mul_lt {v a b : ℕ} (hv : 3 ≤ v) (hab : a + b = 2 * v)
    (hne : a ≠ v) : ehlichBlockVal v a * ehlichBlockVal v b < (ehlichBound v : ℝ) ^ 2 := by
  have hself : (ehlichBound v : ℝ) ^ 2 = ehlichBlockVal v v * ehlichBlockVal v v := by
    rw [ehlichBlockVal_self (by omega), sq]
  rw [hself]
  by_cases ha0 : a = 0
  · subst a; simp only [zero_add] at hab; subst b
    simpa using ehlichBlockVal_two_mul_lt hv
  · by_cases hb0 : b = 0
    · subst b; rw [add_zero] at hab; subst a
      simpa using ehlichBlockVal_two_mul_lt hv
    · rw [ehlichBlockVal_eq_of_pos (by omega), ehlichBlockVal_eq_of_pos (by omega),
        ehlichBlockVal_eq_of_pos (by omega)]
      have hpow_pos : (0 : ℝ) < 2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 2) := by
        have : (0 : ℝ) < (v : ℝ) - 1 := by exact_mod_cast (show 0 < (v : ℤ) - 1 by omega)
        positivity
      have h2ab : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (2 * v) := by rw [← pow_add, hab]
      have h2vv : (2 : ℝ) ^ v * 2 ^ v = 2 ^ (2 * v) := by rw [← pow_add, two_mul]
      have hvab : ((v : ℝ) - 1) ^ (a - 1) * ((v : ℝ) - 1) ^ (b - 1) =
          ((v : ℝ) - 1) ^ (2 * v - 2) := by
        rw [← pow_add, show (a - 1) + (b - 1) = 2 * v - 2 by omega]
      have hvvv : ((v : ℝ) - 1) ^ (v - 1) * ((v : ℝ) - 1) ^ (v - 1) =
          ((v : ℝ) - 1) ^ (2 * v - 2) := by
        rw [← pow_add, show (v - 1) + (v - 1) = 2 * v - 2 by omega]
      have hb_cast : (b : ℝ) = 2 * (v : ℝ) - (a : ℝ) := by
        have : (a : ℝ) + (b : ℝ) = 2 * (v : ℝ) := by exact_mod_cast hab
        linarith
      have hneR : (a : ℝ) - (v : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
      have hquad : ((v : ℝ) + (a : ℝ) - 1) * ((v : ℝ) + (b : ℝ) - 1) <
          ((v : ℝ) + (v : ℝ) - 1) * ((v : ℝ) + (v : ℝ) - 1) := by
        rw [hb_cast]
        have hpos_sq : 0 < ((a : ℝ) - (v : ℝ)) ^ 2 := sq_pos_of_ne_zero hneR
        nlinarith
      calc
        (2 ^ a * ((v : ℝ) - 1) ^ (a - 1) * ((v : ℝ) + (a : ℝ) - 1)) *
            (2 ^ b * ((v : ℝ) - 1) ^ (b - 1) * ((v : ℝ) + (b : ℝ) - 1))
            = (2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 2)) *
                (((v : ℝ) + (a : ℝ) - 1) * ((v : ℝ) + (b : ℝ) - 1)) := by
              calc
                _ = (2 ^ a * 2 ^ b) * (((v : ℝ) - 1) ^ (a - 1) * ((v : ℝ) - 1) ^ (b - 1)) *
                      (((v : ℝ) + (a : ℝ) - 1) * ((v : ℝ) + (b : ℝ) - 1)) := by ring
                _ = _ := by rw [h2ab, hvab]
        _ < (2 ^ (2 * v) * ((v : ℝ) - 1) ^ (2 * v - 2)) *
              (((v : ℝ) + (v : ℝ) - 1) * ((v : ℝ) + (v : ℝ) - 1)) :=
            mul_lt_mul_of_pos_left hquad hpow_pos
        _ = (2 ^ v * ((v : ℝ) - 1) ^ (v - 1) * ((v : ℝ) + (v : ℝ) - 1)) *
              (2 ^ v * ((v : ℝ) - 1) ^ (v - 1) * ((v : ℝ) + (v : ℝ) - 1)) := by
            rw [← h2vv, ← hvvv]; ring

private lemma ehlichBlockVal_mul_le {v a b : ℕ} (hv : 3 ≤ v) (hab : a + b = 2 * v) :
    ehlichBlockVal v a * ehlichBlockVal v b ≤ (ehlichBound v : ℝ) ^ 2 := by
  by_cases h : a = v
  · subst a
    have hb : b = v := by omega
    subst b; rw [ehlichBlockVal_self (by omega), sq]
  · exact (ehlichBlockVal_mul_lt hv hab h).le

private lemma offDiag_zero_of_det_fromBlocks_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hPD : (fromBlocks A B Bᵀ D).PosDef) (heq : (fromBlocks A B Bᵀ D).det = A.det * D.det) :
    B = 0 := by
  have hA : A.PosDef := hPD.submatrix Sum.inl_injective
  cases hA.isUnit.nonempty_invertible
  let Q : Matrix n n ℝ := Bᵀ * A⁻¹ * B
  let S : Matrix n n ℝ := D - Q
  have hQ : Q.PosSemidef := by
    simpa [Q, conjTranspose_eq_transpose_of_trivial] using
      hA.inv.posSemidef.conjTranspose_mul_mul_same B
  have hS_PSD : S.PosSemidef := by
    have h := (hA.fromBlocks₁₁ B D).mp (by simpa [conjTranspose_eq_transpose_of_trivial] using
      hPD.posSemidef)
    simpa [S, Q, conjTranspose_eq_transpose_of_trivial] using h
  have hdet_S : S.det = D.det := by
    have h1 := heq
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at h1
    exact mul_left_cancel₀ hA.det_pos.ne' h1
  have hD : D.PosDef := hPD.submatrix Sum.inr_injective
  have hS : S.PosDef := hS_PSD.posDef_iff_det_ne_zero.mpr (hdet_S ▸ hD.det_pos.ne')
  let N : Matrix n n ℝ := CFC.sqrt Q * S⁻¹ * CFC.sqrt Q
  have hroot : (CFC.sqrt Q).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hN : N.PosSemidef := by
    simpa only [N, hroot.eq] using hS.inv.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt Q)
  have hdet1N : (1 + N).det = 1 := by
    have hpencil : (1 + N).det = (1 + S⁻¹ * Q).det := by
      simpa [N] using hQ.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul S⁻¹ (-1)
    have hfactor : S + Q = S * (1 + S⁻¹ * Q) := by
      simp [mul_add, ← Matrix.mul_assoc,
        mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
    have hSQ : S + Q = D := sub_add_cancel D Q
    have hmul : S.det * (1 + N).det = S.det * 1 := by
      rw [mul_one, hpencil, ← det_mul, ← hfactor, hSQ, hdet_S]
    exact mul_left_cancel₀ hS.det_pos.ne' hmul
  have hev_zero : (RCLike.ofReal : ℝ → ℝ) ∘ hN.1.eigenvalues = 0 := by
    ext i
    have hpencil : (1 : Matrix n n ℝ) + N = 1 - (-1 : ℝ) • N := by simp
    rw [hpencil, hN.1.det_one_sub_smul] at hdet1N
    simp only [neg_mul, one_mul, sub_neg_eq_add] at hdet1N
    have h1le : ∀ j ∈ (Finset.univ : Finset n), 1 ≤ 1 + hN.1.eigenvalues j :=
      fun j _ ↦ le_add_of_nonneg_right (hN.eigenvalues_nonneg j)
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + hN.1.eigenvalues j) :=
      Finset.one_le_prod₀ fun j _ ↦ h1le j (Finset.mem_univ j)
    have hmul := Finset.mul_prod_erase (Finset.univ : Finset n)
      (fun j ↦ 1 + hN.1.eigenvalues j) (Finset.mem_univ i)
    have hle1 : 1 + hN.1.eigenvalues i ≤ 1 := by
      have hpos : 0 ≤ 1 + hN.1.eigenvalues i := zero_le_one.trans (h1le i (Finset.mem_univ i))
      calc
        1 + hN.1.eigenvalues i = (1 + hN.1.eigenvalues i) * 1 := (mul_one _).symm
        _ ≤ (1 + hN.1.eigenvalues i) * ∏ j ∈ Finset.univ.erase i, (1 + hN.1.eigenvalues j) :=
          mul_le_mul_of_nonneg_left hrest hpos
        _ = ∏ j : n, (1 + hN.1.eigenvalues j) := hmul
        _ = 1 := hdet1N
    have hge1 : 1 ≤ 1 + hN.1.eigenvalues i := h1le i (Finset.mem_univ i)
    simp only [Function.comp_apply, Pi.zero_apply, RCLike.ofReal_real_eq_id, id_eq]
    linarith
  have hN_zero : N = 0 := by
    have hspec := hN.1.spectral_theorem
    change N = _ at hspec
    rw [hev_zero] at hspec
    simpa [Pi.zero_def] using hspec
  have hsqrt_zero : CFC.sqrt Q = 0 := by
    have hrootT : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hroot.eq
    ext i j
    have hcol : (fun k ↦ CFC.sqrt Q k j) = 0 := by
      by_contra hne
      have hpos := hS.inv.dotProduct_mulVec_pos hne
      have h0 : star (fun k ↦ CFC.sqrt Q k j) ⬝ᵥ (S⁻¹ *ᵥ fun k ↦ CFC.sqrt Q k j) = N j j := by
        have hN_eq : N = (CFC.sqrt Q)ᵀ * S⁻¹ * CFC.sqrt Q := by rw [hrootT]
        rw [hN_eq, Matrix.mul_assoc]
        simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
      rw [hN_zero] at h0
      exact hpos.ne' h0
    exact congr_fun hcol i
  have hQ_zero : Q = 0 := by
    rw [← hQ.sqrt_mul_transpose_sqrt, hsqrt_zero, zero_mul]
  ext i j
  have hcol : (fun k ↦ B k j) = 0 := by
    by_contra hne
    have hpos := hA.inv.dotProduct_mulVec_pos hne
    have h0 : star (fun k ↦ B k j) ⬝ᵥ (A⁻¹ *ᵥ fun k ↦ B k j) = Q j j := by
      have hQ_eq : Q = Bᵀ * (A⁻¹ * B) := by simp [Q, Matrix.mul_assoc]
      rw [hQ_eq]
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
    rw [hQ_zero] at h0
    exact hpos.ne' h0
  exact congr_fun hcol i

private lemma det_le_ehlichBlockVal {v k : ℕ} (hv : 2 ≤ v) {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) (hdiag : ∀ i, H i i = 2 * (v : ℝ))
    (hoff : ∀ i j, i ≠ j → (2 : ℝ) ≤ |H i j|) :
    H.det ≤ ehlichBlockVal v k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h2v : (2 : ℝ) < 2 * (v : ℝ) := by
      have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    simpa [ehlichBlockVal, hk.ne'] using hH.det_le_ehlich hk (by norm_num) h2v hdiag hoff

private lemma exists_parity_gram_blocks {v : ℕ} (hv : Odd v)
    {M : Matrix (Fin (2 * v)) (Fin (2 * v)) ℤ} (hM : M.IsPmOneMatrix) (hdet_ne : M.det ≠ 0) :
    ∃ (a b : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin (2 * v))
      (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin a) (Fin b) ℝ)
      (D : Matrix (Fin b) (Fin b) ℝ),
      a + b = 2 * v ∧
      ((M * Mᵀ).submatrix σ σ).map (Int.castRingHom ℝ) = Matrix.fromBlocks A B Bᵀ D ∧
      (Matrix.fromBlocks A B Bᵀ D).PosDef ∧
      (Matrix.fromBlocks A B Bᵀ D).det = (M.det : ℝ) ^ 2 ∧
      ((∀ i, A i i = 2 * (v : ℝ)) ∧ ∀ i j, i ≠ j → (2 : ℝ) ≤ |A i j|) ∧
      ((∀ i, D i i = 2 * (v : ℝ)) ∧ ∀ i j, i ≠ j → (2 : ℝ) ≤ |D i j|) := by
  classical
  let P : Set (Fin (2 * v)) := {i | Even (rowNegCount M i)}
  let a := Fintype.card P
  let b := Fintype.card (Pᶜ : Set (Fin (2 * v)))
  let ee : Fin a ≃ P := (Fintype.equivFin P).symm
  let eo : Fin b ≃ (Pᶜ : Set (Fin (2 * v))) := (Fintype.equivFin (Pᶜ : Set (Fin (2 * v)))).symm
  let σ : Fin a ⊕ Fin b ≃ Fin (2 * v) := (Equiv.sumCongr ee eo).trans (Equiv.Set.sumCompl P)
  have hab : a + b = 2 * v := by
    have hc := Fintype.card_congr σ
    simpa [a, b] using hc
  let MR : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := M.map (Int.castRingHom ℝ)
  let G : Matrix (Fin (2 * v)) (Fin (2 * v)) ℝ := MR * MRᵀ
  have hG_entry : ∀ x y, G x y = ((M * Mᵀ) x y : ℝ) := fun x y ↦ by
    simp [G, MR, Matrix.mul_apply]
  have hG_diag : ∀ x, G x x = 2 * (v : ℝ) := fun x ↦ by
    rw [hG_entry]
    simp [Matrix.mul_apply, hM.mul_self_eq_one]
  have hG_PSD : G.PosSemidef := by
    simpa [G, conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose MR
  have hG_det : G.det = (M.det : ℝ) ^ 2 := by
    have hmap : MR.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
    simp [G, det_mul, hmap, sq]
  have hG_PD : G.PosDef := hG_PSD.posDef_iff_det_ne_zero.mpr (by
    rw [hG_det]; exact pow_ne_zero 2 (Int.cast_ne_zero.mpr hdet_ne))
  let A : Matrix (Fin a) (Fin a) ℝ := G.submatrix (σ ∘ Sum.inl) (σ ∘ Sum.inl)
  let B : Matrix (Fin a) (Fin b) ℝ := G.submatrix (σ ∘ Sum.inl) (σ ∘ Sum.inr)
  let D : Matrix (Fin b) (Fin b) ℝ := G.submatrix (σ ∘ Sum.inr) (σ ∘ Sum.inr)
  have hG_symm : ∀ x y, G y x = G x y := fun x y ↦ by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hG_PSD.1 x) y
  have hG_re : G.submatrix σ σ = Matrix.fromBlocks A B Bᵀ D := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [B, hG_symm]
    · rfl
  have hmap_sub : ((M * Mᵀ).submatrix σ σ).map (Int.castRingHom ℝ) = G.submatrix σ σ := by
    ext x y; simp [hG_entry]
  refine ⟨a, b, σ, A, B, D, hab, hmap_sub.trans hG_re, hG_re ▸ hG_PD.submatrix σ.injective, ?_,
    ⟨fun i ↦ hG_diag _, fun i j _ ↦ ?_⟩, ⟨fun i ↦ hG_diag _, fun i j _ ↦ ?_⟩⟩
  · rw [← hG_re, det_submatrix_equiv_self, hG_det]
  · rw [show A i j = G (σ (.inl i)) (σ (.inl j)) from rfl, hG_entry]
    exact_mod_cast abs_gram_ge_two_of_same_parity hv hM (iff_of_true (ee i).property
        (ee j).property)
  · rw [show D i j = G (σ (.inr i)) (σ (.inr j)) from rfl, hG_entry]
    exact_mod_cast abs_gram_ge_two_of_same_parity hv hM (iff_of_false (eo i).property
        (eo j).property)

/-- **Ehlich–Wojtas determinant bound**: for odd `v`, every `(2v) × (2v)` integer `{±1}`-matrix
satisfies `M.det ≤ ehlichBound v`. -/
theorem IsPmOneMatrix.det_le_ehlichBound {v : ℕ} (hv : Odd v)
    {M : Matrix (Fin (2 * v)) (Fin (2 * v)) ℤ} (hM : M.IsPmOneMatrix) :
    M.det ≤ ehlichBound v := by
  have hv1 : 1 ≤ v := Odd.pos hv
  rcases eq_or_lt_of_le hv1 with rfl | hv_gt1
  · simpa using hM.det_le_maxPmOneDet
  · have hv3 : 3 ≤ v := by obtain ⟨q, rfl⟩ := hv; omega
    by_cases hdet_le : M.det ≤ 0
    · exact hdet_le.trans (ehlichBound_pos hv1).le
    push Not at hdet_le
    obtain ⟨a, b, _, A, B, D, hab, _, hFB_PD, hFB_det, ⟨hA_diag, hA_off⟩, ⟨hD_diag, hD_off⟩⟩ :=
      exists_parity_gram_blocks hv hM hdet_le.ne'
    have hA_PD : A.PosDef := hFB_PD.submatrix Sum.inl_injective
    have hD_PD : D.PosDef := hFB_PD.submatrix Sum.inr_injective
    have hA_le : A.det ≤ ehlichBlockVal v a :=
      det_le_ehlichBlockVal (by omega) hA_PD hA_diag hA_off
    have hD_le : D.det ≤ ehlichBlockVal v b :=
      det_le_ehlichBlockVal (by omega) hD_PD hD_diag hD_off
    have hHF : (Matrix.fromBlocks A B Bᵀ D).det ≤ A.det * D.det := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hFB_PD.posSemidef.det_fromBlocks_le
    have hsq_R : (M.det : ℝ) ^ 2 ≤ (ehlichBound v : ℝ) ^ 2 := by
      calc
        (M.det : ℝ) ^ 2 = (Matrix.fromBlocks A B Bᵀ D).det := hFB_det.symm
        _ ≤ A.det * D.det := hHF
        _ ≤ ehlichBlockVal v a * ehlichBlockVal v b :=
          mul_le_mul hA_le hD_le hD_PD.det_pos.le (hA_PD.det_pos.le.trans hA_le)
        _ ≤ (ehlichBound v : ℝ) ^ 2 := ehlichBlockVal_mul_le hv3 hab
    have hsq_Z : M.det ^ 2 ≤ ehlichBound v ^ 2 := by exact_mod_cast hsq_R
    exact (abs_le_of_sq_le_sq' hsq_Z (ehlichBound_pos hv1).le).2

/-- **Ehlich–Wojtas upper bound on `maxPmOneDet (2 * v)`**: for odd `v`,
`maxPmOneDet (2 * v) ≤ ehlichBound v`. -/
theorem maxPmOneDet_two_mul_le_ehlichBound {v : ℕ} (hv : Odd v) :
    maxPmOneDet (2 * v) ≤ ehlichBound v := by
  obtain ⟨M, hM, hdet⟩ := exists_isDOptimalMatrix (2 * v)
  exact hdet ▸ hM.isPmOneMatrix.det_le_ehlichBound hv

private lemma signed_block_entry_eq {v k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hdiag : ∀ x, H x x = 2 * (v : ℝ)) {ε : Fin k → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hoff : ∀ x y, x ≠ y → H x y = ε x * ε y * 2) (e : Fin v ≃ Fin k) (i j : Fin v) :
    ε (e i) * ε (e j) * H (e i) (e j) =
      ((((2 * (v : ℤ) - 2) • (1 : Matrix (Fin v) (Fin v) ℤ) +
        (2 : ℤ) • allOnesSquare (Fin v) ℤ) i j : ℤ) : ℝ) := by
  by_cases hij : i = j
  · subst hij
    have hsq : ε (e i) * ε (e i) = 1 := by rcases hε (e i) with h | h <;> simp [h]
    simp only [hdiag (e i), Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      allOnesSquare_apply, ↓reduceIte, smul_eq_mul, mul_one]
    push_cast
    linear_combination 2 * (v : ℝ) * hsq
  · have heij : e i ≠ e j := e.injective.ne hij
    have hsq1 : ε (e i) * ε (e i) = 1 := by rcases hε (e i) with h | h <;> simp [h]
    have hsq2 : ε (e j) * ε (e j) = 1 := by rcases hε (e j) with h | h <;> simp [h]
    rw [hoff _ _ heij]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesSquare_apply,
      hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add]
    push_cast
    linear_combination 2 * ε (e j) * ε (e j) * hsq1 + 2 * hsq2

/-- **Ehlich–Cohn sum-of-two-squares necessary condition**: if `v` is odd and `M` is a
`(2v) × (2v)` integer `{±1}`-matrix attaining `M.det = ehlichBound v`, then `2 * v - 1` is a sum
of two integer squares. -/
theorem IsPmOneMatrix.exists_sum_two_sq_of_det_eq_ehlichBound {v : ℕ} (hv : Odd v)
    {M : Matrix (Fin (2 * v)) (Fin (2 * v)) ℤ} (hM : M.IsPmOneMatrix)
    (hdet : M.det = ehlichBound v) :
    ∃ x y : ℤ, x ^ 2 + y ^ 2 = 2 * (v : ℤ) - 1 := by
  have hv1 : 1 ≤ v := Odd.pos hv
  rcases eq_or_lt_of_le hv1 with rfl | hv_gt1
  · exact ⟨1, 0, by norm_num⟩
  · have hv3 : 3 ≤ v := by obtain ⟨q, rfl⟩ := hv; omega
    obtain ⟨a, b, σ, A, B, D, hab, hsub_eq, hFB_PD, hFB_det, ⟨hA_diag, hA_off⟩,
      ⟨hD_diag, hD_off⟩⟩ := exists_parity_gram_blocks hv hM (hdet ▸ (ehlichBound_pos hv1).ne')
    rw [hdet] at hFB_det
    have hA_PD : A.PosDef := hFB_PD.submatrix Sum.inl_injective
    have hD_PD : D.PosDef := hFB_PD.submatrix Sum.inr_injective
    have hA_le : A.det ≤ ehlichBlockVal v a :=
      det_le_ehlichBlockVal (by omega) hA_PD hA_diag hA_off
    have hD_le : D.det ≤ ehlichBlockVal v b :=
      det_le_ehlichBlockVal (by omega) hD_PD hD_diag hD_off
    have hHF : (Matrix.fromBlocks A B Bᵀ D).det ≤ A.det * D.det := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hFB_PD.posSemidef.det_fromBlocks_le
    have hprod_le : A.det * D.det ≤ ehlichBlockVal v a * ehlichBlockVal v b :=
      mul_le_mul hA_le hD_le hD_PD.det_pos.le (hA_PD.det_pos.le.trans hA_le)
    have ha_eq : a = v := by
      by_contra hne; linarith [ehlichBlockVal_mul_lt hv3 hab hne]
    have hb_eq : b = v := by omega
    have hmul_le := ehlichBlockVal_mul_le hv3 hab
    have hB0 : B = 0 := offDiag_zero_of_det_fromBlocks_eq hFB_PD (by linarith)
    have hval_a : ehlichBlockVal v a = (ehlichBound v : ℝ) := by
      rw [ha_eq, ehlichBlockVal_self hv1]
    have hval_b : ehlichBlockVal v b = (ehlichBound v : ℝ) := by
      rw [hb_eq, ehlichBlockVal_self hv1]
    have hA_det_eq : A.det = ehlichBlockVal v a := by
      rw [hval_a] at hA_le ⊢; rw [hval_b] at hD_le
      nlinarith [hA_PD.det_pos, hD_PD.det_pos]
    have hD_det_eq : D.det = ehlichBlockVal v b := by
      rw [hval_a] at hA_le; rw [hval_b] at hD_le ⊢
      nlinarith [hA_PD.det_pos, hD_PD.det_pos]
    have h2v : (2 : ℝ) < 2 * (v : ℝ) := by
      have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
      linarith
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hA_ehlich : A.det = (2 * (v : ℝ) - 2) ^ (a - 1) * (2 * (v : ℝ) + (a - 1 : ℝ) * 2) := by
      rw [hA_det_eq]; simp [ehlichBlockVal, ha0]
    have hD_ehlich : D.det = (2 * (v : ℝ) - 2) ^ (b - 1) * (2 * (v : ℝ) + (b - 1 : ℝ) * 2) := by
      rw [hD_det_eq]; simp [ehlichBlockVal, hb0]
    obtain ⟨εA, hεA_pm, hA_sign⟩ :=
      (hA_PD.det_eq_ehlich_iff (by omega) (by norm_num) h2v hA_diag hA_off).mp hA_ehlich
    obtain ⟨εD, hεD_pm, hD_sign⟩ :=
      (hD_PD.det_eq_ehlich_iff (by omega) (by norm_num) h2v hD_diag hD_off).mp hD_ehlich
    classical
    let e₁ : Fin v ≃ Fin a := finCongr ha_eq.symm
    let e₂ : Fin v ≃ Fin b := finCongr hb_eq.symm
    let τ : Fin v ⊕ Fin v ≃ Fin (2 * v) := (Equiv.sumCongr e₁ e₂).trans σ
    let s₁ : Fin v → ℤ := fun i ↦ if εA (e₁ i) = 1 then 1 else -1
    let s₂ : Fin v → ℤ := fun i ↦ if εD (e₂ i) = 1 then 1 else -1
    have hs₁_pm : ∀ i, s₁ i = 1 ∨ s₁ i = -1 := fun i ↦ by
      by_cases h : εA (e₁ i) = 1 <;> simp [s₁, h]
    have hs₂_pm : ∀ i, s₂ i = 1 ∨ s₂ i = -1 := fun i ↦ by
      by_cases h : εD (e₂ i) = 1 <;> simp [s₂, h]
    have hs₁_cast : ∀ i, (s₁ i : ℝ) = εA (e₁ i) := fun i ↦ by
      rcases hεA_pm (e₁ i) with h | h
      · simp [s₁, h]
      · simp [s₁, h, show (-1 : ℝ) ≠ 1 by norm_num]
    have hs₂_cast : ∀ i, (s₂ i : ℝ) = εD (e₂ i) := fun i ↦ by
      rcases hεD_pm (e₂ i) with h | h
      · simp [s₂, h]
      · simp [s₂, h, show (-1 : ℝ) ≠ 1 by norm_num]
    let N : Matrix (Fin v ⊕ Fin v) (Fin v ⊕ Fin v) ℤ :=
      diagonal (Sum.elim s₁ s₂) * M.submatrix τ τ
    have hN_pm : N.IsPmOneMatrix := isPmOneMatrix_iff.mpr fun r c ↦ by
      simp only [N, diagonal_mul]
      have hs : Sum.elim s₁ s₂ r = 1 ∨ Sum.elim s₁ s₂ r = -1 := by
        rcases r with i | i; exacts [hs₁_pm i, hs₂_pm i]
      rcases hs with h1 | h1 <;> rcases hM.apply_eq_one_or_neg_one (τ r) (τ c) with h2 | h2 <;>
        simp [h1, h2]
    have hN_det_ne : N.det ≠ 0 := by
      rw [show N = diagonal (Sum.elim s₁ s₂) * M.submatrix τ τ from rfl, det_mul, det_diagonal,
        det_submatrix_equiv_self, hdet]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_) (ehlichBound_pos hv1).ne'
      rcases r with i | i
      · rcases hs₁_pm i with h | h <;> simp [h]
      · rcases hs₂_pm i with h | h <;> simp [h]
    let K : Matrix (Fin v) (Fin v) ℤ :=
      (2 * (v : ℤ) - 2) • 1 + (2 : ℤ) • allOnesSquare (Fin v) ℤ
    have hNNT_entry : ∀ r₁ r₂ : Fin v ⊕ Fin v,
        (N * Nᵀ) r₁ r₂ = Sum.elim s₁ s₂ r₁ * Sum.elim s₁ s₂ r₂ * (M * Mᵀ) (τ r₁) (τ r₂) := by
      intro r₁ r₂
      have hN_entry : ∀ r c, N r c = Sum.elim s₁ s₂ r * M (τ r) (τ c) := fun r c ↦ by
        simp [N, diagonal_mul]
      calc
        (N * Nᵀ) r₁ r₂ = ∑ c : Fin v ⊕ Fin v,
            (Sum.elim s₁ s₂ r₁ * M (τ r₁) (τ c)) * (Sum.elim s₁ s₂ r₂ * M (τ r₂) (τ c)) := by
          simp [Matrix.mul_apply, hN_entry]
        _ = Sum.elim s₁ s₂ r₁ * Sum.elim s₁ s₂ r₂ *
              ∑ c : Fin v ⊕ Fin v, M (τ r₁) (τ c) * M (τ r₂) (τ c) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = Sum.elim s₁ s₂ r₁ * Sum.elim s₁ s₂ r₂ * (M * Mᵀ) (τ r₁) (τ r₂) := by
          rw [τ.sum_comp (fun l ↦ M (τ r₁) l * M (τ r₂) l)]; simp [Matrix.mul_apply]
    have hsub_entry : ∀ x y : Fin a ⊕ Fin b,
        (((M * Mᵀ) (σ x) (σ y) : ℤ) : ℝ) = (Matrix.fromBlocks A B Bᵀ D) x y := fun x y ↦ by
      simpa using congr_fun (congr_fun hsub_eq x) y
    have hNNT : N * Nᵀ = Matrix.fromBlocks K 0 0 K := by
      ext r₁ r₂
      rcases r₁ with i | i <;> rcases r₂ with j | j <;> apply Int.cast_injective (α := ℝ) <;>
        rw [hNNT_entry] <;> push_cast
      · simpa [τ, hs₁_cast, K] using
          (congr_arg (εA (e₁ i) * εA (e₁ j) * ·) (hsub_entry (.inl (e₁ i)) (.inl (e₁ j)))).trans
            (signed_block_entry_eq hA_diag hεA_pm hA_sign e₁ i j)
      · have h0 := hsub_entry (.inl (e₁ i)) (.inr (e₂ j))
        simp [hB0] at h0; simp [τ, h0]
      · have h0 := hsub_entry (.inr (e₂ i)) (.inl (e₁ j))
        simp [hB0] at h0; simp [τ, h0]
      · simpa [τ, hs₂_cast, K] using
          (congr_arg (εD (e₂ i) * εD (e₂ j) * ·) (hsub_entry (.inr (e₂ i)) (.inr (e₂ j)))).trans
            (signed_block_entry_eq hD_diag hεD_pm hD_sign e₂ i j)
    let w₁ : Fin v ⊕ Fin v → ℤ := fun c ↦ ∑ i : Fin v, N (.inl i) c
    let w₂ : Fin v ⊕ Fin v → ℤ := fun c ↦ ∑ i : Fin v, N (.inr i) c
    let W : Matrix (Fin v ⊕ Fin v) (Fin v ⊕ Fin v) ℤ :=
      Matrix.of fun c d ↦ w₁ c * w₁ d + w₂ c * w₂ d
    have hNW_eq : ∀ (r d : Fin v ⊕ Fin v),
        (N * W) r d =
          (∑ j : Fin v, (N * Nᵀ) r (.inl j)) * w₁ d +
            (∑ j : Fin v, (N * Nᵀ) r (.inr j)) * w₂ d := fun r d ↦ by
      have hpart : ∀ g : Fin v → Fin v ⊕ Fin v,
          (∑ x : Fin v ⊕ Fin v, N r x * (∑ j : Fin v, N (g j) x) *
            (∑ i : Fin v, N (g i) d)) =
            (∑ j : Fin v, (N * Nᵀ) r (g j)) * (∑ i : Fin v, N (g i) d) := by
        intro g
        rw [Finset.sum_mul]
        have heq : (∑ x : Fin v ⊕ Fin v, N r x * (∑ j : Fin v, N (g j) x) *
            (∑ i : Fin v, N (g i) d)) =
            ∑ x : Fin v ⊕ Fin v, ∑ j : Fin v, N r x * N (g j) x * (∑ i : Fin v, N (g i) d) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          calc
            N r x * (∑ j : Fin v, N (g j) x) * (∑ i : Fin v, N (g i) d)
                = (∑ j : Fin v, N r x * N (g j) x) * (∑ i : Fin v, N (g i) d) := by
                  rw [Finset.mul_sum (a := N r x)]
            _ = ∑ j : Fin v, N r x * N (g j) x * (∑ i : Fin v, N (g i) d) :=
                  Finset.sum_mul _ _ _
        rw [heq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      calc
        (N * W) r d = ∑ x : Fin v ⊕ Fin v, N r x * (w₁ x * w₁ d + w₂ x * w₂ d) := by
          simp [W, Matrix.mul_apply]
        _ = (∑ x : Fin v ⊕ Fin v, N r x * w₁ x * w₁ d) +
              (∑ x : Fin v ⊕ Fin v, N r x * w₂ x * w₂ d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ j : Fin v, (N * Nᵀ) r (.inl j)) * w₁ d +
              (∑ j : Fin v, (N * Nᵀ) r (.inr j)) * w₂ d := by
          rw [hpart Sum.inl, hpart Sum.inr]
    have hK_entry : ∀ i j : Fin v, K i j = (if i = j then 2 * (v : ℤ) - 2 else 0) + 2 :=
      fun i j ↦ by
        simp only [K, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesSquare_apply,
          smul_eq_mul]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    have hK_row : ∀ i : Fin v, ∑ j : Fin v, K i j = 2 * (2 * (v : ℤ) - 1) := fun i ↦ by
      simp only [hK_entry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hmul_eq :
        N * ((2 * (v : ℤ) - 1) • (Nᵀ * N)) =
          N * (((2 * (v : ℤ) - 1) * (2 * (v : ℤ) - 2)) • 1 + W) := by
      rw [mul_smul_comm, ← Matrix.mul_assoc, hNNT, mul_add, mul_smul_comm, mul_one]
      ext r d
      rcases r with i | i
      · have hKN : (Matrix.fromBlocks K 0 0 K * N) (.inl i) d =
            (2 * (v : ℤ) - 2) * N (.inl i) d + 2 * w₁ d := by
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
            fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
            hK_entry, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, w₁, Finset.mul_sum]
        have hNW : (N * W) (.inl i) d = 2 * (2 * (v : ℤ) - 1) * w₁ d := by
          rw [hNW_eq, hNNT]; simp [hK_row i]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hKN, hNW]; ring
      · have hKN : (Matrix.fromBlocks K 0 0 K * N) (.inr i) d =
            (2 * (v : ℤ) - 2) * N (.inr i) d + 2 * w₂ d := by
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₂₁,
            fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
            hK_entry, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, w₂, Finset.mul_sum]
        have hNW : (N * W) (.inr i) d = 2 * (2 * (v : ℤ) - 1) * w₂ d := by
          rw [hNW_eq, hNNT]; simp [hK_row i]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hKN, hNW]; ring
    have hcancel :
        (2 * (v : ℤ) - 1) • (Nᵀ * N) = ((2 * (v : ℤ) - 1) * (2 * (v : ℤ) - 2)) • 1 + W := by
      have hadj := congr_arg (N.adjugate * ·) hmul_eq
      simp only [← Matrix.mul_assoc, adjugate_mul, smul_mul, one_mul] at hadj
      ext c d
      have hcd := congr_fun (congr_fun hadj c) d
      simp only [Matrix.smul_apply, smul_eq_mul] at hcd
      exact mul_left_cancel₀ hN_det_ne hcd
    let c₀ : Fin v ⊕ Fin v := .inl ⟨0, by omega⟩
    have hc₀ := congr_fun (congr_fun hcancel c₀) c₀
    have hcol_norm : (Nᵀ * N) c₀ c₀ = 2 * (v : ℤ) := by
      simp only [Matrix.mul_apply, transpose_apply, hN_pm.mul_self_eq_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      ring
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, hcol_norm, W, of_apply] at hc₀
    set u := w₁ c₀
    set w := w₂ c₀
    have huw : u ^ 2 + w ^ 2 = 2 * (2 * (v : ℤ) - 1) := by
      have hc₀' : (2 * (v : ℤ) - 1) * (2 * (v : ℤ)) =
          (2 * (v : ℤ) - 1) * (2 * (v : ℤ) - 2) + (u * u + w * w) := hc₀
      linarith [show u ^ 2 = u * u from sq u, show w ^ 2 = w * w from sq w]
    obtain ⟨qu, ru, hru, hu_eq⟩ : ∃ q r : ℤ, (r = 0 ∨ r = 1) ∧ u = 2 * q + r :=
      ⟨u / 2, u % 2, by omega, by omega⟩
    obtain ⟨qw, rw', hrw, hw_eq⟩ : ∃ q r : ℤ, (r = 0 ∨ r = 1) ∧ w = 2 * q + r :=
      ⟨w / 2, w % 2, by omega, by omega⟩
    rw [hu_eq, hw_eq] at huw
    rcases hru with rfl | rfl <;> rcases hrw with rfl | rfl
    · refine ⟨qu + qw, qu - qw, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_⟩
      linear_combination huw
    · exfalso
      have hpar : 4 * (qu ^ 2 + qw ^ 2 + qw) + 1 = 2 * (2 * (v : ℤ) - 1) := by
        linear_combination huw
      set T := qu ^ 2 + qw ^ 2 + qw; omega
    · exfalso
      have hpar : 4 * (qu ^ 2 + qu + qw ^ 2) + 1 = 2 * (2 * (v : ℤ) - 1) := by
        linear_combination huw
      set T := qu ^ 2 + qu + qw ^ 2; omega
    · refine ⟨qu + qw + 1, qu - qw, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_⟩
      linear_combination huw

/-- **Ehlich–Cohn necessary condition for `maxPmOneDet (2 * v) = ehlichBound v`**: if `v` is odd
and `maxPmOneDet (2 * v) = ehlichBound v`, then `2 * v - 1` is a sum of two integer squares. -/
theorem exists_sum_two_sq_of_maxPmOneDet_two_mul_eq_ehlichBound {v : ℕ} (hv : Odd v)
    (heq : maxPmOneDet (2 * v) = ehlichBound v) :
    ∃ x y : ℤ, x ^ 2 + y ^ 2 = 2 * (v : ℤ) - 1 := by
  obtain ⟨M, hM, hdet⟩ := exists_isDOptimalMatrix (2 * v)
  exact hM.isPmOneMatrix.exists_sum_two_sq_of_det_eq_ehlichBound hv (hdet.trans heq)

/-- If `v` is odd and `2 * v - 1` is not a sum of two integer squares, then
`maxPmOneDet (2 * v) < ehlichBound v`. -/
theorem maxPmOneDet_two_mul_lt_ehlichBound_of_not_sum_two_sq {v : ℕ} (hv : Odd v)
    (hno : ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 2 * (v : ℤ) - 1) :
    maxPmOneDet (2 * v) < ehlichBound v :=
  lt_of_le_of_ne (maxPmOneDet_two_mul_le_ehlichBound hv) fun heq ↦
    hno (exists_sum_two_sq_of_maxPmOneDet_two_mul_eq_ehlichBound hv heq)

/-- Strict inequality at order `22` (`v = 11`, where `2 * 11 - 1 = 21` is divisible by `3` to the
first power and hence not a sum of two integer squares): `maxPmOneDet 22 < ehlichBound 11`. -/
theorem maxPmOneDet_twenty_two_lt_ehlichBound : maxPmOneDet 22 < ehlichBound 11 := by
  have hno : ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 2 * ((11 : ℕ) : ℤ) - 1 := by
    rintro ⟨x, y, hxy⟩
    obtain ⟨qx, rx, hrx, rfl⟩ : ∃ q r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ x = 3 * q + r :=
      ⟨x / 3, x % 3, by omega, by omega⟩
    obtain ⟨qy, ry, hry, rfl⟩ : ∃ q r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ y = 3 * q + r :=
      ⟨y / 3, y % 3, by omega, by omega⟩
    norm_num at hxy
    have h9 : 9 * (qx ^ 2 + qy ^ 2) + 6 * (qx * rx + qy * ry) + (rx ^ 2 + ry ^ 2) = 21 := by
      linear_combination hxy
    set A := qx ^ 2 + qy ^ 2
    set B := qx * rx + qy * ry
    rcases hrx with rfl | rfl | rfl <;> rcases hry with rfl | rfl | rfl <;> omega
  simpa using maxPmOneDet_two_mul_lt_ehlichBound_of_not_sum_two_sq (v := 11) (by decide) hno

end EhlichWojtas

/-! ### 4. Sufficiency of Commuting Two-Block and Whiteman Arrays -/

section TwoBlockOptimal

private lemma isDOptimalMatrix_of_det_eq_ehlichBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℕ} (hv : Odd v) (hcard : Fintype.card ι = 2 * v) {M : Matrix ι ι ℤ}
    (hM : M.IsPmOneMatrix) (hdet : M.det = ehlichBound v) :
    M.IsDOptimalMatrix := by
  let e : ι ≃ Fin (2 * v) := Fintype.equivOfCardEq (by simp [hcard])
  rw [← isDOptimalMatrix_reindex_iff e, isDOptimalMatrix_iff]
  refine ⟨hM.reindex e e, fun N hN ↦ ?_⟩
  rw [det_reindex_self, hdet]
  exact hN.det_le_ehlichBound hv

private lemma det_twoBlockArray_eq_ehlichBound {n : Type*} [Fintype n] [DecidableEq n]
    {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {A B : Matrix n n ℤ}
    (hcomm : A * B = B * A)
    (hgram : A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • allOnesSquare n ℤ) :
    (twoBlockArray A B).det = ehlichBound v := by
  have hv1 : 1 ≤ v := Odd.pos hv
  have h2smul :
      (2 • allOnesSquare n ℤ : Matrix n n ℤ) = (2 : ℤ) • allOnesSquare n ℤ := by ext; simp
  rw [det_twoBlockArray_of_comm hcomm, hgram, h2smul,
    det_smul_one_add_smul_allOnesSquare (by omega), hcard, nsmul_eq_mul, ehlichBound_def]
  have h1 : (2 * (v : ℤ) - 2) ^ (v - 1) = 2 ^ (v - 1) * ((v : ℤ) - 1) ^ (v - 1) := by
    rw [← mul_pow]; congr 1; ring
  have h2 : (2 : ℤ) ^ v = 2 ^ (v - 1) * 2 := by
    conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
  rw [h1, h2]; ring

/-- **D-optimality of commuting two-block `{±1}`-arrays**: for odd `v = Fintype.card n`, if
`A, B : Matrix n n ℤ` are commuting `{±1}`-matrices satisfying
`A * Aᵀ + B * Bᵀ = (2 * v - 2) • 1 + 2 • allOnesSquare n ℤ`, then `Matrix.twoBlockArray A B`
is D-optimal. -/
theorem isDOptimalMatrix_twoBlockArray_of_comm {n : Type*} [Fintype n] [DecidableEq n]
    {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {A B : Matrix n n ℤ}
    (hA : A.IsPmOneMatrix) (hB : B.IsPmOneMatrix) (hcomm : A * B = B * A)
    (hgram : A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • allOnesSquare n ℤ) :
    (twoBlockArray A B).IsDOptimalMatrix :=
  isDOptimalMatrix_of_det_eq_ehlichBound hv (by simp [hcard, two_mul]) (hA.twoBlockArray hB)
    (det_twoBlockArray_eq_ehlichBound hv hcard hcomm hgram)

/-- Existence of commuting `{±1}`-blocks `A, B` of odd order `v` with
`A * Aᵀ + B * Bᵀ = (2 * v - 2) • 1 + 2 • allOnesSquare n ℤ` implies
`maxPmOneDet (2 * v) = ehlichBound v`. -/
theorem maxPmOneDet_two_mul_eq_ehlichBound_of_twoBlockArray {n : Type*} [Fintype n]
    [DecidableEq n] {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {A B : Matrix n n ℤ}
    (hA : A.IsPmOneMatrix) (hB : B.IsPmOneMatrix) (hcomm : A * B = B * A)
    (hgram : A * Aᵀ + B * Bᵀ = (2 * (v : ℤ) - 2) • 1 + 2 • allOnesSquare n ℤ) :
    maxPmOneDet (2 * v) = ehlichBound v := by
  have hopt := isDOptimalMatrix_twoBlockArray_of_comm hv hcard hA hB hcomm hgram
  have hmax := hopt.det_eq_maxPmOneDet
  rw [Fintype.card_sum, hcard, ← two_mul,
    det_twoBlockArray_eq_ehlichBound hv hcard hcomm hgram] at hmax
  exact hmax.symm

private lemma det_whitemanArray_eq_ehlichBound {n : Type*} [Fintype n] [DecidableEq n]
    {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {S : Matrix n n ℤ}
    (hgram : S * Sᵀ = ((v : ℤ) - 1) • 1 + allOnesSquare n ℤ) :
    (whitemanArray S).det = ehlichBound v := by
  have hv1 : 1 ≤ v := Odd.pos hv
  have hS_sq : S.det ^ 2 = (2 * (v : ℤ) - 1) * ((v : ℤ) - 1) ^ (v - 1) := by
    have h1 : (S * Sᵀ).det = S.det ^ 2 := by rw [det_mul, det_transpose, sq]
    have h2 : (((v : ℤ) - 1) • (1 : Matrix n n ℤ) + (1 : ℤ) • allOnesSquare n ℤ).det =
        (((v : ℤ) - 1) + Fintype.card n • (1 : ℤ)) *
          ((v : ℤ) - 1) ^ (Fintype.card n - 1) :=
      det_smul_one_add_smul_allOnesSquare (by omega) ((v : ℤ) - 1) 1
    rw [one_smul, hcard, nsmul_eq_mul, mul_one] at h2
    rw [← h1, hgram, h2]; ring
  rw [det_whitemanArray, hcard, hS_sq, ehlichBound_def, mul_assoc]

/-- **D-optimality of Whiteman `{±1}`-arrays**: for odd `v = Fintype.card n`, if
`S : Matrix n n ℤ` is a `{±1}`-matrix satisfying `S * Sᵀ = (v - 1) • 1 + allOnesSquare n ℤ`,
then `Matrix.whitemanArray S` is D-optimal. -/
theorem isDOptimalMatrix_whitemanArray {n : Type*} [Fintype n] [DecidableEq n]
    {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {S : Matrix n n ℤ}
    (hS : S.IsPmOneMatrix) (hgram : S * Sᵀ = ((v : ℤ) - 1) • 1 + allOnesSquare n ℤ) :
    (whitemanArray S).IsDOptimalMatrix :=
  isDOptimalMatrix_of_det_eq_ehlichBound hv (by simp [hcard, two_mul]) hS.whitemanArray
    (det_whitemanArray_eq_ehlichBound hv hcard hgram)

/-- Existence of a `{±1}`-matrix `S` of odd order `v` with
`S * Sᵀ = (v - 1) • 1 + allOnesSquare n ℤ` implies `maxPmOneDet (2 * v) = ehlichBound v`. -/
theorem maxPmOneDet_two_mul_eq_ehlichBound_of_whitemanArray {n : Type*} [Fintype n]
    [DecidableEq n] {v : ℕ} (hv : Odd v) (hcard : Fintype.card n = v) {S : Matrix n n ℤ}
    (hS : S.IsPmOneMatrix) (hgram : S * Sᵀ = ((v : ℤ) - 1) • 1 + allOnesSquare n ℤ) :
    maxPmOneDet (2 * v) = ehlichBound v := by
  have hopt := isDOptimalMatrix_whitemanArray hv hcard hS hgram
  have hmax := hopt.det_eq_maxPmOneDet
  rw [Fintype.card_sum, hcard, ← two_mul,
    det_whitemanArray_eq_ehlichBound hv hcard hgram] at hmax
  exact hmax.symm

/-- Exact maximum `{±1}`-determinant at order `6`: `maxPmOneDet 6 = 160`. -/
@[simp] theorem maxPmOneDet_six : maxPmOneDet 6 = 160 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if i = j then -1 else 1
  let B : Matrix (Fin 3) (Fin 3) ℤ := allOnesSquare (Fin 3) ℤ
  have hA : A.IsPmOneMatrix := isPmOneMatrix_iff.mpr fun i j ↦ by
    by_cases h : i = j <;> simp [A, h]
  have hcomm : A * B = B * A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, Matrix.mul_apply, Fin.sum_univ_three, allOnesSquare_apply, of_apply] <;>
      decide
  have hgram : A * Aᵀ + B * Bᵀ = (2 * (3 : ℤ) - 2) • 1 + 2 • allOnesSquare (Fin 3) ℤ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, allOnesSquare_apply, smul_eq_mul, nsmul_eq_mul, transpose_apply,
        of_apply] <;>
      decide
  have hB : B.IsPmOneMatrix := isPmOneMatrix_allOnesSquare (n := Fin 3) (R := ℤ)
  simpa using maxPmOneDet_two_mul_eq_ehlichBound_of_twoBlockArray (n := Fin 3) (v := 3)
    (by decide) (by simp) hA hB hcomm hgram

end TwoBlockOptimal

end Matrix
