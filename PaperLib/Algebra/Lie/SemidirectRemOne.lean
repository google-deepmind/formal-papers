module

public import PaperLib.Algebra.Lie.JordanKronecker
public import PaperLib.Algebra.Lie.SpecialLinearSemidirect

import PaperLib.Algebra.Lie.SemidirectKrylov
import PaperLib.Algebra.Lie.SemidirectZariski

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Zariski-Open Kronecker Density for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$ (Remainder 1)

This module proves Vorushilov's Kronecker-type theorem in the remainder-1 regime
`n = k * d + 1` (`1 ≤ k`, `1 ≤ d`) over an algebraically closed field `K` of characteristic zero:
`PaperLib.SemidirectKronecker.isKroneckerType_of_rem_one_zariski`.

## Source correspondence

Companion exposition
:
* `isKroneckerType_of_rem_one_zariski`.
-/

public section

namespace PaperLib.SemidirectKronecker

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinearSemidirect PaperLib.LieAlgebra Matrix
open scoped Polynomial

/-! ### 4. Regime 2: `n = k * d + 1` (`1 ≤ k`, `1 ≤ d`) -/

section RegimeTwo

private lemma binary_sum_unique {n i j i' j' : ℕ}
    (hij : i < j) (_hjn : j < n) (hij' : i' < j') (_hjn' : j' < n)
    (heq : 2 ^ i + 2 ^ j = 2 ^ i' + 2 ^ j') : i = i' ∧ j = j' := by
  have hj_eq : j = j' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (ne_of_lt (calc
        2 ^ i + 2 ^ j < 2 ^ j + 2 ^ j :=
          Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) hij) (2 ^ j)
        _ = 2 ^ (j + 1) := by rw [pow_succ]; omega
        _ ≤ 2 ^ j' := Nat.pow_le_pow_right (by omega) hlt
        _ ≤ 2 ^ i' + 2 ^ j' := Nat.le_add_left _ _))
    · exact absurd heq.symm (ne_of_lt (calc
        2 ^ i' + 2 ^ j' < 2 ^ j' + 2 ^ j' :=
          Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) hij') (2 ^ j')
        _ = 2 ^ (j' + 1) := by rw [pow_succ]; omega
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
        _ ≤ 2 ^ i + 2 ^ j := Nat.le_add_left _ _))
  subst hj_eq
  have hi_eq : 2 ^ i = 2 ^ i' := by omega
  exact ⟨Nat.pow_right_injective (by omega : 2 ≤ 2) hi_eq, rfl⟩

private lemma binary_sum_lt_shift {n i j r : ℕ} (hij : i < j) (hjn : j < n) :
    2 ^ i + 2 ^ j < 2 ^ (n + 1) + r := by
  have h1 : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hij
  have h2 : 2 ^ (j + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hjn
  have h3 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
  have h4 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
  omega

private lemma vandermonde_eq_zero_of_distinct {K : Type*} [Field K] {d : ℕ}
    {δ c : Fin d → K} (hdist : Function.Injective δ)
    (hsum : ∀ r : Fin d, ∑ s : Fin d, c s * δ s ^ r.val = 0) : ∀ s : Fin d, c s = 0 := by
  let V := (Matrix.vandermonde δ)ᵀ
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h ↦ absurd (hdist h) (ne_of_gt hj))
  have hVc : V *ᵥ c = 0 := by
    ext r
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    simpa [mul_comm] using hsum r
  have hmul := congrArg (V⁻¹ *ᵥ ·) hVc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  intro s
  exact congrFun hmul s

private lemma krylovMat_shift_ker_eq {K : Type*} [Field K] {n k d : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (D : Matrix (Fin n) (Fin n) K) (t : K) (v : Fin n → K) :
    krylovMat d W (D - t • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ v = 0 →
      krylovMat d W D *ᵥ v = 0 := by
  intro hv
  have hstep : ∀ r : ℕ, r < d →
      (∀ s ≤ r, W *ᵥ ((D - t • (1 : Matrix (Fin n) (Fin n) K)) ^ s *ᵥ v) = 0) →
      W *ᵥ (D ^ r *ᵥ v) = 0 := by
    intro r hr hle
    have hcomb : ∀ m : ℕ, ∃ c : Fin (m + 1) → K,
        D ^ m = ∑ s : Fin (m + 1), c s • (D - t • (1 : Matrix (Fin n) (Fin n) K)) ^ s.val := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ ↦ 1, ?_⟩; simp
      | succ m ih =>
        obtain ⟨c, hc⟩ := ih
        have hD : D = (D - t • (1 : Matrix (Fin n) (Fin n) K)) + t • 1 := by abel
        refine ⟨fun s ↦
            (if h : s.val = 0 then 0 else c ⟨s.val - 1, by omega⟩) +
            (if h : s.val < m + 1 then t * c ⟨s.val, h⟩ else 0), ?_⟩
        conv_lhs => rw [pow_succ', hc]
        conv_lhs => lhs; rw [hD]
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, add_smul, Finset.sum_add_distrib]
        congr 1
        · conv_rhs => rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceDIte, zero_smul, zero_add, Fin.val_succ,
            Nat.succ_ne_zero, Nat.add_sub_cancel]
          apply Finset.sum_congr rfl
          intro s _
          rw [Matrix.mul_smul, ← pow_succ']
        · conv_rhs => rw [Fin.sum_univ_castSucc]
          have hlast : ¬((Fin.last (m + 1)).val < m + 1) := by simp
          simp only [hlast, ↓reduceDIte, zero_smul, add_zero]
          apply Finset.sum_congr rfl
          intro s _
          simp [s.isLt]
    obtain ⟨c, hc⟩ := hcomb r
    rw [hc, Matrix.sum_mulVec, Matrix.mulVec_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hle s.val (Nat.lt_succ_iff.mp s.isLt), smul_zero]
  ext ⟨r, g⟩
  have h1 := hstep r.val r.isLt (fun s hs ↦ by
    ext g'
    have h0 := congrFun hv (⟨s, by omega⟩, g')
    rw [krylovMat_mulVec_apply, ← Matrix.mulVec_mulVec] at h0
    exact h0)
  rw [krylovMat_mulVec_apply, ← Matrix.mulVec_mulVec]
  exact congrFun h1 g

private lemma witness_minor_det_ne_zero {K : Type*} [Field K] [CharZero K] {k d : ℕ}
    (_hk : 1 ≤ k) (hd : 1 ≤ d) (hcard : (Fintype.card (Fin (k * d + 1)) : K) ≠ 0) :
    let eN : Fin (d * k + 1) ≃ Fin (k * d + 1) := finCongr (by ring)
    let eRow : Fin d × Fin k ≃ Fin (d * k) := finProdFinEquiv
    let D₀ : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K :=
      Matrix.diagonal fun i ↦ ((2 ^ i.val : ℕ) : K)
    let D₁ : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K :=
      Matrix.diagonal fun i ↦ ((4 ^ i.val : ℕ) : K)
    let X₀s : SpecialLinear.sl (Fin (k * d + 1)) K := tracelessShift hcard D₀
    let X₁s : SpecialLinear.sl (Fin (k * d + 1)) K := tracelessShift hcard D₁
    let cNat : ℕ → ℕ := fun p ↦ 2 ^ (k * d + 1 + 1) + p
    let W₀s : Matrix (Fin k) (Fin (k * d + 1)) K := Matrix.of fun g i ↦
      let p := (eN.symm i).val
      if p < d * k then (if g.val = p / d then 1 else 0) else 1
    let W₁s : Matrix (Fin k) (Fin (k * d + 1)) K := Matrix.of fun g i ↦
      ((cNat (eN.symm i).val : ℕ) : K) * W₀s g i
    ∀ (μ lam : K) (j : Fin (d * k + 1)),
      (∀ a : Fin (d * k), μ + (cNat (j.succAbove a).val : K) * lam ≠ 0) →
      (∀ a b : Fin (d * k), a ≠ b →
        μ * ((2 ^ (eN (j.succAbove a)).val : ℕ) : K) +
          lam * ((4 ^ (eN (j.succAbove a)).val : ℕ) : K) ≠
        μ * ((2 ^ (eN (j.succAbove b)).val : ℕ) : K) +
          lam * ((4 ^ (eN (j.succAbove b)).val : ℕ) : K)) →
      (Matrix.of fun u c : Fin (d * k) ↦
        krylovMat d (μ • W₀s + lam • W₁s) (μ • X₀s.val + lam • X₁s.val)
          (eRow.symm u) (eN (j.succAbove c))).det ≠ 0 := by
  intro eN eRow D₀ D₁ X₀s X₁s cNat W₀s W₁s μ lam j hω hδ hdet0
  let W := μ • W₀s + lam • W₁s
  let X := μ • X₀s.val + lam • X₁s.val
  let M : Matrix (Fin (d * k)) (Fin (d * k)) K :=
    Matrix.of fun u c ↦ krylovMat d W X (eRow.symm u) (eN (j.succAbove c))
  obtain ⟨z, hz_ne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let v : Fin (k * d + 1) → K := fun i ↦ Fin.insertNth (α := fun _ ↦ K) j (0 : K) z (eN.symm i)
  have hv_j : v (eN j) = 0 := by
    simp only [v, Equiv.symm_apply_apply, Fin.insertNth_apply_same]
  have hv_succ : ∀ c : Fin (d * k), v (eN (j.succAbove c)) = z c := fun c ↦ by
    simp only [v, Equiv.symm_apply_apply, Fin.insertNth_apply_succAbove]
  have hkvX : krylovMat d W X *ᵥ v = 0 := by
    ext rg
    have hu := congrFun hz (eRow rg)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply,
      Equiv.symm_apply_apply] at hu ⊢
    rw [← Equiv.sum_comp eN, Fin.sum_univ_succAbove _ j, hv_j, mul_zero, zero_add]
    simpa only [hv_succ] using hu
  let D : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K := μ • D₀ + lam • D₁
  let tShift : K :=
    (μ * D₀.trace + lam * D₁.trace) / (Fintype.card (Fin (k * d + 1)) : K)
  have hX_eq : X = D - tShift • (1 : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K) := by
    ext a b
    simp only [X, D, tShift, X₀s, X₁s, val_tracelessShift, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hkvD : krylovMat d W D *ᵥ v = 0 :=
    krylovMat_shift_ker_eq W D tShift v (hX_eq ▸ hkvX)
  let ω : Fin (d * k + 1) → K := fun p ↦ μ + (cNat p.val : K) * lam
  let δ : Fin (d * k + 1) → K := fun p ↦
    μ * ((2 ^ (eN p).val : ℕ) : K) + lam * ((4 ^ (eN p).val : ℕ) : K)
  have hD_diag : D = Matrix.diagonal fun i ↦ δ (eN.symm i) := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [D, D₀, D₁, δ]
    · simp [D, D₀, D₁, h]
  have hW_apply : ∀ (g : Fin k) (p : Fin (d * k + 1)), W g (eN p) = ω p * W₀s g (eN p) := by
    intro g p
    simp only [W, W₁s, ω, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Equiv.symm_apply_apply]
    ring
  have hkv_eq : ∀ (g : Fin k) (r : Fin d),
      ∑ p : Fin (d * k + 1), W₀s g (eN p) * (ω p * v (eN p)) * δ p ^ r.val = 0 := by
    intro g r
    have h0 := congrFun hkvD (r, g)
    rw [krylovMat_mulVec_apply, ← Matrix.mulVec_mulVec, hD_diag, Matrix.diagonal_pow] at h0
    have hDv : Matrix.diagonal ((fun i ↦ δ (eN.symm i)) ^ r.val) *ᵥ v =
        fun i ↦ δ (eN.symm i) ^ r.val * v i := by
      ext i; rw [Matrix.mulVec_diagonal, Pi.pow_apply]
    rw [hDv] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [← Equiv.sum_comp eN] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Equiv.symm_apply_apply, hW_apply]
    ring
  let idx : Fin k → Fin d → Fin (d * k + 1) := fun g s ↦
    ⟨g.val * d + s.val, by
      have hg : g.val + 1 ≤ k := g.isLt
      have hs : s.val < d := s.isLt
      nlinarith⟩
  have hW₀_last : ∀ g : Fin k, W₀s g (eN (Fin.last (d * k))) = 1 := fun g ↦ by
    simp only [W₀s, Matrix.of_apply, Equiv.symm_apply_apply, Fin.val_last, lt_irrefl, ↓reduceIte]
  have hW₀_idx : ∀ (g g' : Fin k) (s : Fin d),
      W₀s g (eN (idx g' s)) = if g.val = g'.val then 1 else 0 := by
    intro g g' s
    have hlt : g'.val * d + s.val < d * k := by
      have hg : g'.val + 1 ≤ k := g'.isLt
      have hs : s.val < d := s.isLt
      nlinarith
    have hdiv : (g'.val * d + s.val) / d = g'.val := by
      rw [mul_comm g'.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt s.isLt, add_zero]
    simp only [W₀s, idx, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceIte, hdiv]
  have hgroup_sum : ∀ (g : Fin k) (r : Fin d),
      (∑ s : Fin d, (ω (idx g s) * v (eN (idx g s))) * δ (idx g s) ^ r.val) +
        (ω (Fin.last (d * k)) * v (eN (Fin.last (d * k)))) *
          δ (Fin.last (d * k)) ^ r.val = 0 := by
    intro g r
    have h0 := hkv_eq g r
    rw [Fin.sum_univ_castSucc, hW₀_last, one_mul] at h0
    rw [← h0]
    congr 1
    let eG : Fin k × Fin d ≃ Fin (d * k) := finProdFinEquiv.trans (finCongr (mul_comm k d))
    rw [← Equiv.sum_comp eG, Fintype.sum_prod_type]
    have hcast : ∀ (g' : Fin k) (s : Fin d), (eG (g', s)).castSucc = idx g' s := fun g' s ↦ by
      ext; simp [eG, idx, finProdFinEquiv]; ring
    simp only [hcast, hW₀_idx]
    rw [Finset.sum_eq_single g]
    · simp only [↓reduceIte, one_mul]
    · intro g' _ hne
      have hne' : g.val ≠ g'.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ g) h
  have hv_zero_of_ne : ∀ (q : Fin d → Fin (d * k + 1)),
      Function.Injective q → (∀ s : Fin d, q s ≠ j) →
      (∀ r : Fin d, ∑ s : Fin d, (ω (q s) * v (eN (q s))) * δ (q s) ^ r.val = 0) →
      ∀ s : Fin d, v (eN (q s)) = 0 := by
    intro q hq_inj hq_ne hsum s
    have hδ_inj : Function.Injective (fun t ↦ δ (q t)) := by
      intro a b hab
      by_contra hne
      obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (hq_ne a)
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (hq_ne b)
      have hab' : a' ≠ b' := fun h ↦ hne (hq_inj (by rw [← ha', ← hb', h]))
      exact hδ a' b' hab' (by simpa only [δ, ha', hb'] using hab)
    have hmul0 := vandermonde_eq_zero_of_distinct hδ_inj hsum s
    obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (hq_ne s)
    have hωs : ω (q s) ≠ 0 := by rw [← hs']; exact hω s'
    exact (mul_eq_zero.mp hmul0).resolve_left hωs
  have hv_all_zero : ∀ p : Fin (d * k + 1), v (eN p) = 0 := by
    have hv_last : v (eN (Fin.last (d * k))) = 0 := by
      by_cases hj : j = Fin.last (d * k)
      · rw [← hj]; exact hv_j
      · have hjlt : j.val < d * k := by
          have := j.isLt
          have hne : j.val ≠ d * k := fun h ↦ hj (Fin.ext h)
          omega
        let g₀ : Fin k := ⟨j.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)⟩
        let s₀ : Fin d := ⟨j.val % d, Nat.mod_lt j.val hd⟩
        have hidx0 : idx g₀ s₀ = j := by
          ext; dsimp only [idx, g₀, s₀]; rw [mul_comm]; exact Nat.div_add_mod j.val d
        let q : Fin d → Fin (d * k + 1) := fun s ↦ if s = s₀ then Fin.last (d * k) else idx g₀ s
        have hq_inj : Function.Injective q := by
          intro a b hab
          by_cases ha : a = s₀ <;> by_cases hb : b = s₀
          · rw [ha, hb]
          · exfalso
            simp only [q, ha, hb, ↓reduceIte] at hab
            have hlt : (idx g₀ b).val < d * k := by
              have hg : g₀.val + 1 ≤ k := g₀.isLt
              have hb' : b.val < d := b.isLt
              dsimp only [idx]; nlinarith
            have heq := congrArg Fin.val hab
            simp only [Fin.val_last] at heq; omega
          · exfalso
            simp only [q, ha, hb, ↓reduceIte] at hab
            have hlt : (idx g₀ a).val < d * k := by
              have hg : g₀.val + 1 ≤ k := g₀.isLt
              have ha' : a.val < d := a.isLt
              dsimp only [idx]; nlinarith
            have heq := congrArg Fin.val hab
            simp only [Fin.val_last] at heq; omega
          · simp only [q, ha, hb, ↓reduceIte] at hab
            have heq := congrArg Fin.val hab
            dsimp only [idx] at heq
            exact Fin.ext (by omega)
        have hq_ne : ∀ s : Fin d, q s ≠ j := by
          intro s
          by_cases hs : s = s₀
          · simp only [q, hs, ↓reduceIte]; exact Ne.symm hj
          · simp only [q, hs, ↓reduceIte]
            intro heq
            have hval := congrArg Fin.val (heq.trans hidx0.symm)
            dsimp only [idx] at hval
            exact hs (Fin.ext (by omega))
        have hq_sum : ∀ r : Fin d,
            ∑ s : Fin d, (ω (q s) * v (eN (q s))) * δ (q s) ^ r.val = 0 := by
          intro r
          have h0 := hgroup_sum g₀ r
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)] at h0
          have h1 : (ω (idx g₀ s₀) * v (eN (idx g₀ s₀))) * δ (idx g₀ s₀) ^ r.val = 0 := by
            rw [hidx0, hv_j, mul_zero, zero_mul]
          rw [h1, zero_add] at h0
          have h2 : ∑ s ∈ Finset.univ.erase s₀, (ω (q s) * v (eN (q s))) * δ (q s) ^ r.val =
              ∑ s ∈ Finset.univ.erase s₀,
                (ω (idx g₀ s) * v (eN (idx g₀ s))) * δ (idx g₀ s) ^ r.val := by
            apply Finset.sum_congr rfl
            intro s hs
            have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
            simp only [q, hne, ↓reduceIte]
          rw [h2, add_comm]
          simpa only [q, ↓reduceIte] using h0
        have hres := hv_zero_of_ne q hq_inj hq_ne hq_sum s₀
        simpa only [q, ↓reduceIte] using hres
    intro p
    by_cases hpj : p = j
    · rw [hpj]; exact hv_j
    · by_cases hplast : p = Fin.last (d * k)
      · rw [hplast]; exact hv_last
      · have hplt : p.val < d * k := by
          have := p.isLt
          have hne : p.val ≠ d * k := fun h ↦ hplast (Fin.ext h)
          omega
        let g : Fin k := ⟨p.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)⟩
        let s : Fin d := ⟨p.val % d, Nat.mod_lt p.val hd⟩
        have hidxp : idx g s = p := by
          ext; dsimp only [idx, g, s]; rw [mul_comm]; exact Nat.div_add_mod p.val d
        by_cases hjg : ∃ s' : Fin d, idx g s' = j
        · obtain ⟨s₀, hs₀⟩ := hjg
          have hj_ne_last : j ≠ Fin.last (d * k) := by
            intro h
            have hlt : (idx g s₀).val < d * k := by
              have hg : g.val + 1 ≤ k := g.isLt
              have hs' : s₀.val < d := s₀.isLt
              dsimp only [idx]; nlinarith
            have heq := congrArg Fin.val (hs₀.trans h)
            simp only [Fin.val_last] at heq; omega
          let q : Fin d → Fin (d * k + 1) := fun t ↦ if t = s₀ then Fin.last (d * k) else idx g t
          have hq_inj : Function.Injective q := by
            intro a b hab
            by_cases ha : a = s₀ <;> by_cases hb : b = s₀
            · rw [ha, hb]
            · exfalso
              simp only [q, ha, hb, ↓reduceIte] at hab
              have hlt : (idx g b).val < d * k := by
                have hg : g.val + 1 ≤ k := g.isLt
                have hb' : b.val < d := b.isLt
                dsimp only [idx]; nlinarith
              have heq := congrArg Fin.val hab
              simp only [Fin.val_last] at heq; omega
            · exfalso
              simp only [q, ha, hb, ↓reduceIte] at hab
              have hlt : (idx g a).val < d * k := by
                have hg : g.val + 1 ≤ k := g.isLt
                have ha' : a.val < d := a.isLt
                dsimp only [idx]; nlinarith
              have heq := congrArg Fin.val hab
              simp only [Fin.val_last] at heq; omega
            · simp only [q, ha, hb, ↓reduceIte] at hab
              have heq := congrArg Fin.val hab
              dsimp only [idx] at heq
              exact Fin.ext (by omega)
          have hq_ne : ∀ t : Fin d, q t ≠ j := by
            intro t
            by_cases ht : t = s₀
            · simp only [q, ht, ↓reduceIte]; exact Ne.symm hj_ne_last
            · simp only [q, ht, ↓reduceIte]
              intro heq
              have hval := congrArg Fin.val (heq.trans hs₀.symm)
              dsimp only [idx] at hval
              exact ht (Fin.ext (by omega))
          have hq_sum : ∀ r : Fin d,
              ∑ t : Fin d, (ω (q t) * v (eN (q t))) * δ (q t) ^ r.val = 0 := by
            intro r
            have h0 := hgroup_sum g r
            rw [hv_last, mul_zero, zero_mul, add_zero] at h0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)] at h0
            have h1 : (ω (idx g s₀) * v (eN (idx g s₀))) * δ (idx g s₀) ^ r.val = 0 := by
              rw [hs₀, hv_j, mul_zero, zero_mul]
            rw [h1, zero_add] at h0
            have h2 : ∑ t ∈ Finset.univ.erase s₀, (ω (q t) * v (eN (q t))) * δ (q t) ^ r.val =
                ∑ t ∈ Finset.univ.erase s₀,
                  (ω (idx g t) * v (eN (idx g t))) * δ (idx g t) ^ r.val := by
              apply Finset.sum_congr rfl
              intro t ht
              have hne : t ≠ s₀ := (Finset.mem_erase.mp ht).1
              simp only [q, hne, ↓reduceIte]
            simp only [q, ↓reduceIte, hv_last, mul_zero, zero_mul, zero_add]
            rw [h2, h0]
          have hs_ne : s ≠ s₀ := fun h ↦ hpj (by rw [← hidxp, h, hs₀])
          have hres := hv_zero_of_ne q hq_inj hq_ne hq_sum s
          simpa only [q, hs_ne, ↓reduceIte, hidxp] using hres
        · push Not at hjg
          have hidx_inj : Function.Injective (idx g) := by
            intro a b hab
            have heq := congrArg Fin.val hab
            dsimp only [idx] at heq
            exact Fin.ext (by omega)
          have hsum : ∀ r : Fin d,
              ∑ t : Fin d, (ω (idx g t) * v (eN (idx g t))) * δ (idx g t) ^ r.val = 0 := by
            intro r
            have h0 := hgroup_sum g r
            rw [hv_last, mul_zero, zero_mul, add_zero] at h0
            exact h0
          have hres := hv_zero_of_ne (idx g) hidx_inj hjg hsum s
          rwa [hidxp] at hres
  apply hz_ne
  ext c
  rw [← hv_succ c, hv_all_zero]
  rfl

/-- **Vorushilov Regime 2 (`n = k * d + 1`, `1 ≤ k`, `1 ≤ d`)**: over an algebraically closed
field `K` of characteristic zero, `SpecialLinearSemidirect (Fin n) (Fin k) K` is of Kronecker type
whenever `n = k * d + 1` with `1 ≤ k` and `1 ≤ d`. -/
theorem isKroneckerType_of_rem_one_zariski
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] {n k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hn : n = k * d + 1) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  classical
  subst hn
  have hn1 : 1 ≤ k * d + 1 := by omega
  have hcard : (Fintype.card (Fin (k * d + 1)) : K) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  let eN : Fin (d * k + 1) ≃ Fin (k * d + 1) := finCongr (by ring)
  let eRow : Fin d × Fin k ≃ Fin (d * k) := finProdFinEquiv
  let degRow : Fin (d * k) → ℕ := fun u ↦ (eRow.symm u).1.val + 1
  let D : ℕ := ∑ u : Fin (d * k), degRow u
  have hDpos : 1 ≤ D := by
    have h0 : 1 ≤ degRow ⟨0, Nat.mul_pos hd hk⟩ := by dsimp [degRow]; omega
    exact h0.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  -- Symbolic matrices over `MvPolynomial V K`.
  let V := ({p : Fin (k * d + 1) × Fin (k * d + 1) // p ≠ (⟨0, hn1⟩, ⟨0, hn1⟩)} ⊕
      (Fin k × Fin (k * d + 1))) ⊕
    ({p : Fin (k * d + 1) × Fin (k * d + 1) // p ≠ (⟨0, hn1⟩, ⟨0, hn1⟩)} ⊕
      (Fin k × Fin (k * d + 1)))
  let Wp : Matrix (Fin k) (Fin (k * d + 1)) (MvPolynomial V K)[X] :=
    Matrix.of fun r c ↦
      Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr (r, c)))) +
        Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (r, c)))) * Polynomial.X
  let Xp : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) (MvPolynomial V K)[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (slEntryPoly hn1 true i j) +
        Polynomial.C (slEntryPoly hn1 false i j) * Polynomial.X
  let minorPoly : Fin (d * k + 1) → Matrix (Fin (d * k)) (Fin (d * k)) (MvPolynomial V K)[X] :=
    fun j ↦ Matrix.of fun u c ↦
      (Wp * Xp ^ (eRow.symm u).1.val) (eRow.symm u).2 (eN (j.succAbove c))
  -- Concrete evaluation helper for any `(X₀, X₁, W₀, W₁)`.
  let minorEvalPoly :
      SpecialLinear.sl (Fin (k * d + 1)) K → SpecialLinear.sl (Fin (k * d + 1)) K →
      Matrix (Fin k) (Fin (k * d + 1)) K → Matrix (Fin k) (Fin (k * d + 1)) K →
      Fin (d * k + 1) → Matrix (Fin (d * k)) (Fin (d * k)) K[X] :=
    fun X₀ X₁ W₀ W₁ j ↦
      let Wpe : Matrix (Fin k) (Fin (k * d + 1)) K[X] :=
        Matrix.of fun r c ↦ Polynomial.C (W₁ r c) + Polynomial.C (W₀ r c) * Polynomial.X
      let Xpe : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K[X] :=
        Matrix.of fun i l ↦ Polynomial.C (X₁.val i l) + Polynomial.C (X₀.val i l) * Polynomial.X
      Matrix.of fun u c ↦ (Wpe * Xpe ^ (eRow.symm u).1.val) (eRow.symm u).2 (eN (j.succAbove c))
  have hminorEval_eq : ∀ (X₀ X₁ : SpecialLinear.sl (Fin (k * d + 1)) K)
      (W₀ W₁ : Matrix (Fin k) (Fin (k * d + 1)) K) (j : Fin (d * k + 1)),
      let ev := MvPolynomial.eval (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁))
      (minorPoly j).det.map ev = (minorEvalPoly X₀ X₁ W₀ W₁ j).det := by
    intro X₀ X₁ W₀ W₁ j
    let ev := MvPolynomial.eval (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁))
    change ((minorPoly j).det).map ev = _
    have hmap : ∀ M : Matrix (Fin (d * k)) (Fin (d * k)) (MvPolynomial V K)[X],
        M.det.map ev = (M.map (Polynomial.mapRingHom ev)).det := fun M ↦
      RingHom.map_det (Polynomial.mapRingHom ev) M
    rw [hmap]
    congr 1
    apply Matrix.ext
    intro u c
    let φ := Polynomial.mapRingHom ev
    have hWp : Wp.map φ = Matrix.of fun r s ↦
        Polynomial.C (W₁ r s) + Polynomial.C (W₀ r s) * Polynomial.X := by
      apply Matrix.ext; intro r s
      simp only [Matrix.map_apply, Wp, Matrix.of_apply, φ, Polynomial.coe_mapRingHom,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        ev, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, coordsOf_inr]
    have hXp : Xp.map φ = Matrix.of fun i l ↦
        Polynomial.C (X₁.val i l) + Polynomial.C (X₀.val i l) * Polynomial.X := by
      apply Matrix.ext; intro i l
      simp only [Matrix.map_apply, Xp, Matrix.of_apply, φ, Polynomial.coe_mapRingHom,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        ev, eval_slEntryPoly, ↓reduceIte, Bool.false_eq_true]
    simp only [Matrix.map_apply, minorPoly, minorEvalPoly, Matrix.of_apply]
    have hprod : (Wp * Xp ^ (eRow.symm u).1.val).map φ =
        (Matrix.of fun r s ↦ Polynomial.C (W₁ r s) + Polynomial.C (W₀ r s) * Polynomial.X) *
        (Matrix.of fun i l ↦ Polynomial.C (X₁.val i l) +
          Polynomial.C (X₀.val i l) * Polynomial.X) ^ (eRow.symm u).1.val := by
      rw [Matrix.map_mul, Matrix.map_pow, hWp, hXp]
    have hentry := congrFun (congrFun hprod (eRow.symm u).2) (eN (j.succAbove c))
    simpa only [Matrix.map_apply] using hentry
  have hminorEval_deg : ∀ (X₀ X₁ : SpecialLinear.sl (Fin (k * d + 1)) K)
      (W₀ W₁ : Matrix (Fin k) (Fin (k * d + 1)) K)
      (j : Fin (d * k + 1)) (u c : Fin (d * k)),
      ((minorEvalPoly X₀ X₁ W₀ W₁ j) u c).natDegree ≤ degRow u := by
    intro X₀ X₁ W₀ W₁ j u c
    let Wpe : Matrix (Fin k) (Fin (k * d + 1)) K[X] :=
      Matrix.of fun r c ↦ Polynomial.C (W₁ r c) + Polynomial.C (W₀ r c) * Polynomial.X
    let Xpe : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K[X] :=
      Matrix.of fun i l ↦ Polynomial.C (X₁.val i l) + Polynomial.C (X₀.val i l) * Polynomial.X
    change ((Wpe * Xpe ^ (eRow.symm u).1.val) (eRow.symm u).2 (eN (j.succAbove c))).natDegree ≤
      (eRow.symm u).1.val + 1
    have hWdeg : ∀ r s, (Wpe r s).natDegree ≤ 1 := fun r s ↦ natDegree_linPoly_le _ _
    have hXdeg := (evalHomog_linMatPow X₀.val X₁.val (eRow.symm u).1.val).1
    have h := natDegree_matMul_le Wpe (Xpe ^ (eRow.symm u).1.val) hWdeg hXdeg
      (eRow.symm u).2 (eN (j.succAbove c))
    omega
  have hminorEval_homog : ∀ (X₀ X₁ : SpecialLinear.sl (Fin (k * d + 1)) K)
      (W₀ W₁ : Matrix (Fin k) (Fin (k * d + 1)) K)
      (j : Fin (d * k + 1)) (μ lam : K),
      homogEval D (fun t ↦ (minorEvalPoly X₀ X₁ W₀ W₁ j).det.coeff t.val) μ lam =
        (Matrix.of fun u c : Fin (d * k) ↦
          krylovMat d (μ • W₀ + lam • W₁) (μ • X₀.val + lam • X₁.val)
            (eRow.symm u) (eN (j.succAbove c))).det := by
    intro X₀ X₁ W₀ W₁ j μ lam
    rw [← evalHomog_eq_homogEval, evalHomog_det degRow _ (hminorEval_deg X₀ X₁ W₀ W₁ j)]
    congr 1; apply Matrix.ext; intro u c
    simp only [Matrix.of_apply, minorEvalPoly, krylovMat_apply]
    have hWdeg : ∀ r s, (Polynomial.C (W₁ r s) + Polynomial.C (W₀ r s) * Polynomial.X).natDegree ≤
        1 := fun r s ↦ natDegree_linPoly_le _ _
    have hXpow := evalHomog_linMatPow X₀.val X₁.val (eRow.symm u).1.val
    have hWev : (Matrix.of fun r s ↦ evalHomog 1
        (Polynomial.C (W₁ r s) + Polynomial.C (W₀ r s) * Polynomial.X) μ lam) =
        μ • W₀ + lam • W₁ := by ext r s; simp [evalHomog_one_lin]
    have hmul := evalHomog_matMul
      (Matrix.of fun r s ↦ Polynomial.C (W₁ r s) + Polynomial.C (W₀ r s) * Polynomial.X)
      ((Matrix.of fun i l ↦ Polynomial.C (X₁.val i l) +
          Polynomial.C (X₀.val i l) * Polynomial.X) ^ (eRow.symm u).1.val)
      hWdeg hXpow.1 μ lam
    have hdeg_eq : degRow u = 1 + (eRow.symm u).1.val := by dsimp [degRow]; omega
    rw [hdeg_eq]
    have hentry := congrFun (congrFun hmul (eRow.symm u).2) (eN (j.succAbove c))
    simp only [Matrix.of_apply] at hentry
    rw [hentry, hWev, hXpow.2 μ lam]
  -- Construct concrete witness `(X₀*, X₁*, W₀*, W₁*)`.
  let D₀ : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K :=
    Matrix.diagonal fun i ↦ ((2 ^ i.val : ℕ) : K)
  let D₁ : Matrix (Fin (k * d + 1)) (Fin (k * d + 1)) K :=
    Matrix.diagonal fun i ↦ ((4 ^ i.val : ℕ) : K)
  let X₀s : SpecialLinear.sl (Fin (k * d + 1)) K := tracelessShift hcard D₀
  let X₁s : SpecialLinear.sl (Fin (k * d + 1)) K := tracelessShift hcard D₁
  let cNat : ℕ → ℕ := fun p ↦ 2 ^ (k * d + 1 + 1) + p
  let W₀s : Matrix (Fin k) (Fin (k * d + 1)) K := Matrix.of fun g i ↦
    let p := (eN.symm i).val
    if p < d * k then (if g.val = p / d then 1 else 0) else 1
  let W₁s : Matrix (Fin k) (Fin (k * d + 1)) K := Matrix.of fun g i ↦
    ((cNat (eN.symm i).val : ℕ) : K) * W₀s g i
  have hwitness_det := witness_minor_det_ne_zero hk hd hcard
  -- Show that at every `(μ, lam) ≠ (0, 0)`, at least one minor of the witness is nonzero.
  have hwitness_exists : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      ∃ j : Fin (d * k + 1),
        homogEval D (fun t ↦ (minorEvalPoly X₀s X₁s W₀s W₁s j).det.coeff t.val) μ lam ≠ 0 := by
    intro μ lam hne
    by_cases hlam : lam = 0
    · subst hlam
      have hμ : μ ≠ 0 := fun h ↦ hne (Prod.ext h rfl)
      refine ⟨Fin.last (d * k), ?_⟩
      rw [hminorEval_homog]
      apply hwitness_det μ 0 (Fin.last (d * k))
      · intro a; simpa using hμ
      · intro a b hab heq
        simp only [zero_mul, add_zero] at heq
        have h2 := mul_left_cancel₀ hμ heq
        have h2n : 2 ^ (eN ((Fin.last (d * k)).succAbove a)).val =
            2 ^ (eN ((Fin.last (d * k)).succAbove b)).val := Nat.cast_injective h2
        have hval := Nat.pow_right_injective (by omega : 2 ≤ 2) h2n
        exact hab ((Fin.succAbove_right_injective) (eN.injective (Fin.ext hval)))
    · have hcoll : ∀ (p q : Fin (d * k + 1)), p ≠ q →
          ((μ * ((2 ^ (eN p).val : ℕ) : K) + lam * ((4 ^ (eN p).val : ℕ) : K) =
            μ * ((2 ^ (eN q).val : ℕ) : K) + lam * ((4 ^ (eN q).val : ℕ) : K)) ↔
           μ + ((2 ^ (eN p).val + 2 ^ (eN q).val : ℕ) : K) * lam = 0) := by
        intro p q hpq
        have h4 : ∀ m : ℕ, ((4 ^ m : ℕ) : K) = ((2 ^ m : ℕ) : K) ^ 2 := fun m ↦ by
          push_cast; rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        have hsub_ne : ((2 ^ (eN p).val : ℕ) : K) - ((2 ^ (eN q).val : ℕ) : K) ≠ 0 := by
          intro h0
          have h2 : (2 ^ (eN p).val : ℕ) = 2 ^ (eN q).val := Nat.cast_injective (sub_eq_zero.mp h0)
          exact hpq (eN.injective (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) h2)))
        have hfac : (μ * ((2 ^ (eN p).val : ℕ) : K) + lam * ((4 ^ (eN p).val : ℕ) : K)) -
            (μ * ((2 ^ (eN q).val : ℕ) : K) + lam * ((4 ^ (eN q).val : ℕ) : K)) =
            (((2 ^ (eN p).val : ℕ) : K) - ((2 ^ (eN q).val : ℕ) : K)) *
              (μ + ((2 ^ (eN p).val + 2 ^ (eN q).val : ℕ) : K) * lam) := by
          rw [h4, h4]; push_cast; ring
        constructor
        · intro heq
          have h0 : _ = (0 : K) := sub_eq_zero.mpr heq
          rw [hfac] at h0
          exact (mul_eq_zero.mp h0).resolve_left hsub_ne
        · intro h0
          apply sub_eq_zero.mp
          rw [hfac, h0, mul_zero]
      by_cases hω_ex : ∃ r : Fin (d * k + 1), μ + (cNat r.val : K) * lam = 0
      · obtain ⟨r₀, hr₀⟩ := hω_ex
        refine ⟨r₀, ?_⟩
        rw [hminorEval_homog]
        apply hwitness_det μ lam r₀
        · intro a h0
          have heq : (cNat (r₀.succAbove a).val : K) * lam = (cNat r₀.val : K) * lam := by
            linear_combination h0 - hr₀
          have hnat : cNat (r₀.succAbove a).val = cNat r₀.val :=
            Nat.cast_injective (mul_right_cancel₀ hlam heq)
          have hval : (r₀.succAbove a).val = r₀.val := by dsimp [cNat] at hnat; omega
          exact Fin.succAbove_ne r₀ a (Fin.ext hval)
        · intro a b hab heq
          have hsum0 := (hcoll _ _ (fun h ↦ hab (Fin.succAbove_right_injective h))).mp heq
          have hce :
              ((2 ^ (eN (r₀.succAbove a)).val + 2 ^ (eN (r₀.succAbove b)).val : ℕ) : K) * lam =
              (cNat r₀.val : K) * lam := by linear_combination hsum0 - hr₀
          have hnat : 2 ^ (eN (r₀.succAbove a)).val + 2 ^ (eN (r₀.succAbove b)).val = cNat r₀.val :=
            Nat.cast_injective (mul_right_cancel₀ hlam hce)
          have hne_val : (eN (r₀.succAbove a)).val ≠ (eN (r₀.succAbove b)).val := fun h ↦
            hab (Fin.succAbove_right_injective (eN.injective (Fin.ext h)))
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · exact absurd hnat (ne_of_lt (binary_sum_lt_shift hlt (eN _).isLt))
          · rw [add_comm] at hnat
            exact absurd hnat (ne_of_lt (binary_sum_lt_shift hgt (eN _).isLt))
      · push Not at hω_ex
        by_cases hδ_ex : ∃ p q : Fin (d * k + 1), p < q ∧
            μ + ((2 ^ (eN p).val + 2 ^ (eN q).val : ℕ) : K) * lam = 0
        · obtain ⟨p₀, q₀, hpq₀, h0⟩ := hδ_ex
          refine ⟨p₀, ?_⟩
          rw [hminorEval_homog]
          apply hwitness_det μ lam p₀
          · intro a; exact hω_ex _
          · intro a b hab heq
            have h1 := (hcoll _ _ (fun h ↦ hab (Fin.succAbove_right_injective h))).mp heq
            have hce :
                ((2 ^ (eN (p₀.succAbove a)).val + 2 ^ (eN (p₀.succAbove b)).val : ℕ) : K) * lam =
                ((2 ^ (eN p₀).val + 2 ^ (eN q₀).val : ℕ) : K) * lam := by linear_combination h1 - h0
            have hnat : 2 ^ (eN (p₀.succAbove a)).val + 2 ^ (eN (p₀.succAbove b)).val =
                2 ^ (eN p₀).val + 2 ^ (eN q₀).val :=
              Nat.cast_injective (mul_right_cancel₀ hlam hce)
            have hp0_lt : (eN p₀).val < (eN q₀).val := by simpa [eN] using hpq₀
            have hne_val : (eN (p₀.succAbove a)).val ≠ (eN (p₀.succAbove b)).val := fun h ↦
              hab (Fin.succAbove_right_injective (eN.injective (Fin.ext h)))
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have hu := (binary_sum_unique hlt (eN _).isLt hp0_lt (eN _).isLt hnat).1
              exact Fin.succAbove_ne p₀ a (eN.injective (Fin.ext hu))
            · rw [add_comm] at hnat
              have hu := (binary_sum_unique hgt (eN _).isLt hp0_lt (eN _).isLt hnat).1
              exact Fin.succAbove_ne p₀ b (eN.injective (Fin.ext hu))
        · push Not at hδ_ex
          refine ⟨Fin.last (d * k), ?_⟩
          rw [hminorEval_homog]
          apply hwitness_det μ lam (Fin.last (d * k))
          · intro a; exact hω_ex _
          · intro a b hab heq
            have h1 := (hcoll _ _ (fun h ↦ hab (Fin.succAbove_right_injective h))).mp heq
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact hδ_ex _ _ (Fin.succAbove_lt_succAbove_iff.mpr hlt) h1
            · rw [add_comm (2 ^ (eN ((Fin.last (d * k)).succAbove a)).val)] at h1
              exact hδ_ex _ _ (Fin.succAbove_lt_succAbove_iff.mpr hgt) h1
  -- Specifically, `j = last` is nonzero at `(1, 0)`.
  have hlast_10 : homogEval D (fun t ↦
      (minorEvalPoly X₀s X₁s W₀s W₁s (Fin.last (d * k))).det.coeff t.val) 1 0 ≠ 0 := by
    rw [hminorEval_homog]
    apply hwitness_det 1 0 (Fin.last (d * k))
    · intro a; simp
    · intro a b hab heq
      simp only [one_mul, zero_mul, add_zero] at heq
      have h2n : 2 ^ (eN ((Fin.last (d * k)).succAbove a)).val =
          2 ^ (eN ((Fin.last (d * k)).succAbove b)).val := Nat.cast_injective heq
      exact hab (Fin.succAbove_right_injective
        (eN.injective (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) h2n))))
  -- Choose scalars `β : Fin (d * k + 1) → K` so `M_last*` and `∑ β_j M_j*` have no common root.
  let fLast : K[X] := (minorEvalPoly X₀s X₁s W₀s W₁s (Fin.last (d * k))).det
  have hfLast_ne : fLast ≠ 0 := by
    intro h0
    apply hlast_10
    simp [homogEval_def, fLast, h0]
  let R : Finset K := fLast.roots.toFinset
  let prodAvoid : MvPolynomial (Fin (d * k + 1)) K :=
    ∏ t ∈ R, ∑ j : Fin (d * k + 1),
      MvPolynomial.C (homogEval D
        (fun s ↦ (minorEvalPoly X₀s X₁s W₀s W₁s j).det.coeff s.val) t 1) * MvPolynomial.X j
  have hprodAvoid_ne : prodAvoid ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro t _
    obtain ⟨j₀, hj₀⟩ := hwitness_exists t 1 (by simp)
    intro hlin0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (d * k + 1)) K ↦
      p.coeff (Finsupp.single j₀ 1)) hlin0
    simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · simp only [↓reduceIte, mul_one] at hcoeff; exact hj₀ hcoeff
    · intro j _ hne
      have : Finsupp.single j₀ 1 ≠ Finsupp.single j 1 := fun h ↦
        hne.symm ((Finsupp.single_left_injective (by omega : (1 : ℕ) ≠ 0)) h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hex_β : ∃ β : Fin (d * k + 1) → K, MvPolynomial.eval β prodAvoid ≠ 0 := by
    by_contra h
    push Not at h
    exact hprodAvoid_ne (MvPolynomial.funext fun β ↦ by rw [h β, map_zero])
  obtain ⟨β, hβ⟩ := hex_β
  have hβ_avoid : ∀ t ∈ R, ∑ j : Fin (d * k + 1), β j *
      homogEval D (fun s ↦ (minorEvalPoly X₀s X₁s W₀s W₁s j).det.coeff s.val) t 1 ≠ 0 := by
    intro t ht
    simp only [prodAvoid, map_prod, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X] at hβ
    have hne := (Finset.prod_ne_zero_iff.mp hβ) t ht
    simpa [mul_comm] using hne
  -- Build the Sylvester resultant polynomial `P` in `MvPolynomial V K`.
  let coeff1 : Fin (D + 1) → MvPolynomial V K := fun s ↦
    (minorPoly (Fin.last (d * k))).det.coeff s.val
  let coeff2 : Fin (D + 1) → MvPolynomial V K := fun s ↦
    ∑ j : Fin (d * k + 1), MvPolynomial.C (β j) * (minorPoly j).det.coeff s.val
  let P : MvPolynomial V K := (sylvesterMat D coeff1 coeff2).det
  have hP_eval : ∀ (X₀ X₁ : SpecialLinear.sl (Fin (k * d + 1)) K)
      (W₀ W₁ : Matrix (Fin k) (Fin (k * d + 1)) K),
      let ev := MvPolynomial.eval (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁))
      ev P = (sylvesterMat D
        (fun s ↦ (minorEvalPoly X₀ X₁ W₀ W₁ (Fin.last (d * k))).det.coeff s.val)
        (fun s ↦ ∑ j : Fin (d * k + 1), β j *
          (minorEvalPoly X₀ X₁ W₀ W₁ j).det.coeff s.val)).det := by
    intro X₀ X₁ W₀ W₁
    let ev := MvPolynomial.eval (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁))
    change ev (sylvesterMat D coeff1 coeff2).det = _
    rw [RingHom.map_det]
    change ((sylvesterMat D coeff1 coeff2).map ev).det = _
    rw [map_sylvesterMat]
    congr 1; congr 1
    · funext s
      simp only [coeff1, ← Polynomial.coeff_map]
      rw [hminorEval_eq X₀ X₁ W₀ W₁]
    · funext s
      simp only [coeff2, map_sum, map_mul, ← Polynomial.coeff_map]
      apply Finset.sum_congr rfl
      intro j _
      rw [hminorEval_eq X₀ X₁ W₀ W₁]
      simp only [ev, MvPolynomial.eval_C]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have h0 := hP_eval X₀s X₁s W₀s W₁s
    dsimp only at h0
    rw [hP0, map_zero] at h0
    have hdet_ne : (sylvesterMat D
        (fun s ↦ (minorEvalPoly X₀s X₁s W₀s W₁s (Fin.last (d * k))).det.coeff s.val)
        (fun s ↦ ∑ j : Fin (d * k + 1), β j *
          (minorEvalPoly X₀s X₁s W₀s W₁s j).det.coeff s.val)).det ≠ 0 := by
      apply det_sylvesterMat_ne_zero_of_no_common_root hDpos
      intro μ lam hne
      by_cases hlam : lam = 0
      · subst hlam
        have hμ : μ ≠ 0 := fun h ↦ hne (Prod.ext h rfl)
        left
        have hscale : homogEval D (fun s ↦ fLast.coeff s.val) μ 0 =
            μ ^ D * homogEval D (fun s ↦ fLast.coeff s.val) 1 0 := by
          simp only [homogEval_def, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : s.val = D
          · simp [hs]; ring
          · have hpos : D - s.val ≠ 0 := by have := s.isLt; omega
            simp [zero_pow hpos]
        exact hscale ▸ mul_ne_zero (pow_ne_zero D hμ) hlast_10
      · by_cases h1 : homogEval D (fun s ↦ fLast.coeff s.val) μ lam ≠ 0
        · exact Or.inl h1
        · push Not at h1
          right
          have hhom : ∀ (f : Fin (D + 1) → K),
              homogEval D f μ lam = lam ^ D * homogEval D f (μ / lam) 1 := fun f ↦ by
            simp only [homogEval_def, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            have hs : s.val ≤ D := Nat.lt_succ_iff.mp s.isLt
            have hpow : lam ^ D = lam ^ s.val * lam ^ (D - s.val) := by
              rw [← pow_add, Nat.add_sub_of_le hs]
            rw [div_pow, hpow, one_pow, mul_one]
            field_simp [pow_ne_zero s.val hlam]
          have hroot_hom : homogEval D (fun s ↦ fLast.coeff s.val) (μ / lam) 1 = 0 := by
            rw [hhom] at h1
            exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero D hlam)
          have hdeg_last : fLast.natDegree ≤ D :=
            natDegree_det_le degRow _ (hminorEval_deg X₀s X₁s W₀s W₁s (Fin.last (d * k)))
          have hroot_eval : fLast.eval (μ / lam) = 0 := by
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_last),
              ← Fin.sum_univ_eq_sum_range]
            simpa [homogEval_def] using hroot_hom
          have hmemR : μ / lam ∈ R := by
            simp [R, Polynomial.mem_roots hfLast_ne, Polynomial.IsRoot.def, hroot_eval]
          have h2_eq : homogEval D
              (fun s ↦ ∑ j : Fin (d * k + 1), β j *
                (minorEvalPoly X₀s X₁s W₀s W₁s j).det.coeff s.val) μ lam =
              lam ^ D * ∑ j : Fin (d * k + 1), β j *
                homogEval D (fun s ↦ (minorEvalPoly X₀s X₁s W₀s W₁s j).det.coeff s.val)
                  (μ / lam) 1 := by
            rw [hhom]
            congr 1
            simp only [homogEval_def, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro s _
            ring
          rw [h2_eq]
          exact mul_ne_zero (pow_ne_zero D hlam) (hβ_avoid _ hmemR)
    exact hdet_ne h0.symm
  -- Apply Master Bridge with constant dimension `r = k`.
  refine isKroneckerType_of_mvPolynomial K hn1 P hP_ne k ?_
  intro X₀ X₁ W₀ W₁ hPv μ lam hne
  have hPv' := hP_eval X₀ X₁ W₀ W₁
  dsimp only at hPv'
  rw [hPv'] at hPv
  have hnz := exists_homogEval_ne_zero_of_det_sylvesterMat_ne_zero hDpos hPv hne
  have hex_minor : ∃ j : Fin (d * k + 1),
      (Matrix.of fun u c : Fin (d * k) ↦
        krylovMat d (μ • W₀ + lam • W₁) (μ • X₀.val + lam • X₁.val)
          (eRow.symm u) (eN (j.succAbove c))).det ≠ 0 := by
    rcases hnz with h1 | h2
    · exact ⟨Fin.last (d * k), by rwa [← hminorEval_homog]⟩
    · by_contra hall
      push Not at hall
      apply h2
      have hlin : homogEval D
          (fun s ↦ ∑ j : Fin (d * k + 1), β j *
            (minorEvalPoly X₀ X₁ W₀ W₁ j).det.coeff s.val) μ lam =
          ∑ j : Fin (d * k + 1), β j *
            homogEval D (fun s ↦ (minorEvalPoly X₀ X₁ W₀ W₁ j).det.coeff s.val) μ lam := by
        simp only [homogEval_def, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro s _
        ring
      rw [hlin]
      apply Finset.sum_eq_zero
      intro j _
      rw [hminorEval_homog, hall j, mul_zero]
  obtain ⟨j₀, hj₀⟩ := hex_minor
  let W := μ • W₀ + lam • W₁
  let X := μ • X₀.val + lam • X₁.val
  have hker_le : Module.finrank K (LinearMap.ker (krylovMat d W X).mulVecLin) ≤ 1 := by
    -- Inject `ker (krylovMat d W X).mulVecLin` into `K` via `v ↦ v (eN j₀)`.
    let proj : LinearMap.ker (krylovMat d W X).mulVecLin →ₗ[K] K :=
      { toFun := fun v ↦ v.val (eN j₀)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hproj_inj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hv0 : v.val (eN j₀) = 0 := LinearMap.mem_ker.mp hv
      let B : Matrix (Fin (d * k)) (Fin (d * k)) K :=
        Matrix.of fun u c ↦ krylovMat d W X (eRow.symm u) (eN (j₀.succAbove c))
      let w : Fin (d * k) → K := fun c ↦ v.val (eN (j₀.succAbove c))
      have hBw : B *ᵥ w = 0 := by
        ext u
        have hkv := congrFun (LinearMap.mem_ker.mp v.property) (eRow.symm u)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hkv
        rw [← Equiv.sum_comp eN, Fin.sum_univ_succAbove _ j₀, hv0, mul_zero, zero_add] at hkv
        exact hkv
      have hw0 : w = 0 := by
        have hmul := congrArg (B⁻¹ *ᵥ ·) hBw
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj₀),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        exact hmul
      apply Subtype.ext
      ext i
      have hi := eN.apply_symm_apply i
      rw [← hi]
      by_cases h : eN.symm i = j₀
      · rw [h]; exact hv0
      · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq h
        rw [← hc]
        exact congrFun hw0 c
    calc Module.finrank K (LinearMap.ker (krylovMat d W X).mulVecLin)
        ≤ Module.finrank K K := LinearMap.finrank_le_finrank_of_injective hproj_inj
      _ = 1 := Module.finrank_self K
  exact finrank_slRaisKer_of_finrank_ker_krylovMat_le_one d W X hker_le

end RegimeTwo

end PaperLib.SemidirectKronecker
