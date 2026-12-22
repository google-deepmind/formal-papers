module

public import PaperLib.LinearAlgebra.Alternating.KroneckerPencilSplitting
public import PaperLib.LinearAlgebra.Alternating.PencilPolyKernel
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pure Kronecker Decomposition of Constant-Corank Alternating Pencils

Over an algebraically closed field `K`, an alternating bilinear pencil `(A, B)` on a
finite-dimensional vector space `V` whose linear combinations `μ • A + lam • B` for all
`(μ, lam) ≠ (0, 0)` have constant kernel dimension `r` decomposes purely into `r` Kronecker
blocks (`exists_pureKronecker_of_const_finrank_ker`).

## Main results

* `PaperLib.KroneckerPencil.exists_pureKronecker_of_const_finrank_ker`: constant corank across the
  projective line `ℙ¹(K)` implies simultaneous equivalence to a canonical pure Kronecker pencil.

## Source correspondence

Companion exposition:
* `step_m_pos` (private helper).
* `exists_pureKronecker_of_const_finrank_ker`.
-/

public section

namespace PaperLib.KroneckerPencil

open LinearMap (BilinForm)
open LinearMap.BilinForm
open SkewPencilBlock
open scoped Matrix

universe u v

section Helpers

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Inductive step when the minimal nonzero polynomial kernel has degree `m ≥ 1`. -/
private lemma step_m_pos [FiniteDimensional K V]
    {A B : BilinForm K V} (hA : A.IsAlt) (hB : B.IsAlt) {r m : ℕ} (hm : 1 ≤ m)
    (hr : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      Module.finrank K (LinearMap.ker (μ • A + lam • B)) = r + 1)
    {c : ℕ → V} (hc : IsPencilPolyKernel A B m c) (hc_nz : ∃ k ≤ m, c k ≠ 0)
    (hmin : ∀ m' < m, ∀ c' : ℕ → V, IsPencilPolyKernel A B m' c' → ∀ k ≤ m', c' k = 0)
    (ih : ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {A' B' : BilinForm K W}, A'.IsAlt → B'.IsAlt →
      (∀ μ lam : K, (μ, lam) ≠ (0, 0) →
        Module.finrank K (LinearMap.ker (μ • A' + lam • B')) = r) →
      ∃ blocks : List (SkewPencilBlock K),
        (∀ b ∈ blocks, b.IsKronecker) ∧
        Nonempty (SkewPencilEquiv A' B' (canonicalPencilA blocks) (canonicalPencilB blocks))) :
    ∃ blocks : List (SkewPencilBlock K),
      (∀ b ∈ blocks, b.IsKronecker) ∧
      Nonempty (SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks)) := by
  rcases (isPencilPolyKernel_iff A B m c).mp hc with ⟨hc1, hc21, hc22⟩
  -- 1. Build the reversed alternating chain `u : Fin (m + 1) → V`.
  let u : Fin (m + 1) → V := fun i ↦ (-1 : K) ^ i.val • c (m - i.val)
  have hcm_ne : c m ≠ 0 := by
    intro hcm
    obtain ⟨k, hkm, hck⟩ := hc_nz
    have hlt : k ≤ m - 1 := by
      rcases eq_or_lt_of_le hkm with rfl | hklt
      · exact absurd hcm hck
      · omega
    have hc' : IsPencilPolyKernel A B (m - 1) c := by
      rw [isPencilPolyKernel_iff]
      refine ⟨fun n hn ↦ ?_, hc21, hc22⟩
      by_cases hnm : n = m
      · subst hnm; exact hcm
      · exact hc1 n (by omega)
    exact hck (hmin (m - 1) (by omega) c hc' k hlt)
  have hc0_ne : c 0 ≠ 0 := by
    intro hc0
    let c' : ℕ → V := fun n ↦ c (n + 1)
    have hc' : IsPencilPolyKernel A B (m - 1) c' := by
      rw [isPencilPolyKernel_iff]
      refine ⟨fun n hn ↦ hc1 (n + 1) (by omega), ?_, fun n ↦ hc22 (n + 1)⟩
      have h0 := hc22 0
      rw [hc0, map_zero, add_zero] at h0
      exact h0
    have hcm' : c' (m - 1) = c m := by
      simp [c', show m - 1 + 1 = m by omega]
    exact hcm_ne (hcm'.symm.trans (hmin (m - 1) (by omega) c' hc' (m - 1) le_rfl))
  have hu0_ne : u 0 ≠ 0 := by simpa [u] using hcm_ne
  have hum_ne : u ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
    simp only [u, Nat.sub_self, smul_ne_zero_iff]
    exact ⟨pow_ne_zero m (by norm_num), hc0_ne⟩
  have hBu0 : B (u 0) = 0 := by
    have h := hc22 m
    rw [hc1 (m + 1) (Nat.lt_succ_self m), map_zero, zero_add] at h
    simpa [u] using h
  have hAum : A (u ⟨m, Nat.lt_succ_self m⟩) = 0 := by
    simp [u, hc21]
  have hAu_eq_Bu : ∀ i : Fin m, A (u i.castSucc) = B (u i.succ) := by
    intro i
    have h := hc22 (m - (i.val + 1))
    have hidx : m - (i.val + 1) + 1 = m - i.val := by omega
    rw [hidx] at h
    have h1 : A (c (m - i.val)) = -B (c (m - (i.val + 1))) := eq_neg_of_add_eq_zero_left h
    simp only [u, Fin.val_castSucc, Fin.val_succ, map_smul, h1, smul_neg, pow_succ]
    rw [mul_smul, neg_one_smul, smul_neg]
  -- 2. Linear independence of `φ i := A (u i.castSucc)` (`i : Fin m`) and of `u`.
  let φ : Fin m → Module.Dual K V := fun i ↦ A (u i.castSucc)
  have hφ_li : LinearIndependent K φ := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro d hd
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ d i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let kFin : Fin m := S.max' hS
    have hk_ne : d kFin ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hk_max : ∀ i : Fin m, kFin.val < i.val → d i = 0 := by
      intro i hi
      by_contra hdi
      have hle : i ≤ kFin := S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
      exact Nat.not_lt_of_ge hle hi
    let k : ℕ := kFin.val
    let y : ℕ → V := fun s ↦
      if hs : s ≤ k then
        (-1 : K) ^ s • ∑ i : Fin m,
          if s ≤ i.val ∧ i.val ≤ k then d i • u ⟨i.val - s, by omega⟩ else 0
      else 0
    have hy : IsPencilPolyKernel A B k y := by
      rw [isPencilPolyKernel_iff]
      refine ⟨fun n hn ↦ by simp [y, Nat.not_le.mpr hn], ?_, fun s ↦ ?_⟩
      · simp only [y, Nat.zero_le, ↓reduceDIte, pow_zero, one_smul, map_sum, Nat.sub_zero,
          true_and]
        have hsum : (∑ i : Fin m, A (if i.val ≤ k then d i • u ⟨i.val, by omega⟩ else 0)) =
            ∑ i : Fin m, d i • φ i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hik : i.val ≤ k
          · simp [hik, φ]; rfl
          · simp [hik, hk_max i (by omega)]
        rw [hsum, hd]
      · by_cases hsk : s < k
        · have hs1 : s + 1 ≤ k := hsk
          have hs0 : s ≤ k := le_of_lt hsk
          simp only [y, hs1, hs0, ↓reduceDIte, map_smul, map_sum]
          have hAterm : ∑ i : Fin m,
              A (if s + 1 ≤ i.val ∧ i.val ≤ k then d i • u ⟨i.val - (s + 1), by omega⟩ else 0) =
              ∑ i : Fin m,
                B (if s ≤ i.val ∧ i.val ≤ k then d i • u ⟨i.val - s, by omega⟩ else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs with h1 h2 h2
            · rw [map_smul A, map_smul B]
              apply congrArg (d i • ·)
              have hlt : i.val - (s + 1) < m := by omega
              have hEq := hAu_eq_Bu ⟨i.val - (s + 1), hlt⟩
              have hidx : (⟨i.val - (s + 1), hlt⟩ : Fin m).succ = ⟨i.val - s, by omega⟩ := by
                ext; simp; omega
              rw [← hidx]
              exact hEq
            · omega
            · have heq : i.val = s := by omega
              have hzero : (⟨i.val - s, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp [heq]
              rw [map_zero, map_smul, hzero, hBu0, smul_zero]
            · rw [map_zero, map_zero]
          rw [hAterm, pow_succ, mul_comm, mul_smul, neg_one_smul, neg_add_cancel]
        · by_cases hseq : s = k
          · subst hseq
            have hlt : ¬(k + 1 ≤ k) := by omega
            simp only [y, hlt, le_rfl, ↓reduceDIte, map_zero, zero_add, map_smul, map_sum]
            rw [Finset.sum_eq_zero]
            · simp
            · intro i _
              split_ifs with hik
              · have heq : i.val = k := by omega
                have hzero : (⟨i.val - k, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp [heq]
                rw [map_smul, hzero, hBu0, smul_zero]
              · rw [map_zero]
          · have h1 : ¬(s + 1 ≤ k) := by omega
            have h0 : ¬(s ≤ k) := by omega
            simp [y, h1, h0]
    have hyk : y k = (-1 : K) ^ k • (d kFin • u 0) := by
      simp only [y, le_rfl, ↓reduceDIte]
      congr 1
      rw [Finset.sum_eq_single kFin]
      · simp only [k, le_rfl, and_self, ↓reduceIte, Nat.sub_self]
        rfl
      · intro i _ hne
        have hnot : ¬(k ≤ i.val ∧ i.val ≤ k) := fun h ↦ hne (Fin.ext (by omega))
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hyk_ne : y k ≠ 0 := by
      rw [hyk]
      exact smul_ne_zero (pow_ne_zero k (by norm_num)) (smul_ne_zero hk_ne hu0_ne)
    exact hyk_ne (hmin k kFin.isLt y hy k le_rfl)
  have hu_li : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hA0 : ∑ i : Fin m, a i.castSucc • φ i = 0 := by
      have h := congrArg A ha
      rw [map_sum, map_zero, Fin.sum_univ_castSucc] at h
      have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
      simp only [map_smul, hlast, hAum, smul_zero, add_zero] at h
      exact h
    have hlt := Fintype.linearIndependent_iff.mp hφ_li (fun i ↦ a i.castSucc) hA0
    intro i
    by_cases him : i.val < m
    · exact hlt ⟨i.val, him⟩
    · have himEq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      subst himEq
      rw [Fin.sum_univ_castSucc] at ha
      have hzero : ∑ j : Fin m, a j.castSucc • u j.castSucc = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hlt j, zero_smul]
      rw [hzero, zero_add] at ha
      exact (smul_eq_zero.mp ha).resolve_right hum_ne
  -- 3. Total isotropy of `U = span(u)`.
  have hAuu : ∀ i j : Fin (m + 1), A (u i) (u j) = 0 := by
    have hdown : ∀ t : ℕ, t ≤ m → ∀ j : Fin (m + 1),
        A (u ⟨m - t, by omega⟩) (u j) = 0 := by
      intro t
      induction t with
      | zero =>
        intro _ j
        simp [hAum]
      | succ t ih =>
        intro ht j
        have hlt : m - (t + 1) < m := by omega
        have hstep := LinearMap.congr_fun (hAu_eq_Bu ⟨m - (t + 1), hlt⟩) (u j)
        have hsucc : (⟨m - (t + 1), hlt⟩ : Fin m).succ = ⟨m - t, by omega⟩ := by
          ext; simp; omega
        rw [hsucc] at hstep
        change A (u (⟨m - (t + 1), hlt⟩ : Fin m).castSucc) (u j) = 0
        rw [hstep, isAlt_swap hB]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp [hBu0]
        · rw [← LinearMap.congr_fun (hAu_eq_Bu j') (u ⟨m - t, by omega⟩),
            isAlt_swap hA, neg_neg]
          exact ih (by omega) j'.castSucc
    intro i j
    have hi : m - (m - i.val) = i.val := by omega
    have h := hdown (m - i.val) (by omega) j
    rwa [show (⟨m - (m - i.val), by omega⟩ : Fin (m + 1)) = i from Fin.ext hi] at h
  have hBuu : ∀ i j : Fin (m + 1), B (u i) (u j) = 0 := by
    intro i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [hBu0]
    · rw [← LinearMap.congr_fun (hAu_eq_Bu i') (u j), hAuu]
  -- 4. Subspaces `U`, `Uperp`, dual vectors `w_0..w_{m-1}`, and quotient `Vbar = Uperp ⧸ U'`.
  let U : Submodule K V := Submodule.span K (Set.range u)
  let Uperp : Submodule K V := ⨅ i : Fin m, LinearMap.ker (φ i)
  have hU_le_Uperp : U ≤ Uperp := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (Submodule.mem_iInf _).mpr fun i ↦ by
      rw [LinearMap.mem_ker]
      exact hAuu i.castSucc j
  have hAU_perp : ∀ x ∈ U, ∀ y ∈ Uperp, A x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨a, rfl⟩ := hx
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases him : i.val < m
    · have hyi := ((Submodule.mem_iInf _).mp hy) ⟨i.val, him⟩
      rw [LinearMap.mem_ker] at hyi
      have hEq : u i = u (⟨i.val, him⟩ : Fin m).castSucc := rfl
      rw [hEq, show A (u (⟨i.val, him⟩ : Fin m).castSucc) y = φ ⟨i.val, him⟩ y from rfl, hyi,
        mul_zero]
    · have himEq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [himEq, hAum, LinearMap.zero_apply, mul_zero]
  have hBU_perp : ∀ x ∈ U, ∀ y ∈ Uperp, B x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨a, rfl⟩ := hx
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [hBu0]
    · rw [← LinearMap.congr_fun (hAu_eq_Bu i') y]
      have hyi := ((Submodule.mem_iInf _).mp hy) i'
      rw [LinearMap.mem_ker] at hyi
      rw [show A (u i'.castSucc) y = φ i' y from rfl, hyi, mul_zero]
  obtain ⟨w, hw⟩ := exists_dual_vectors_of_linearIndependent φ hφ_li
  have hfunc_decomp : ∀ η : Module.Dual K V, (∀ y ∈ Uperp, η y = 0) →
      η = ∑ i : Fin m, η (w i) • φ i := by
    intro η hη
    ext v
    have hv_mem : v - ∑ j : Fin m, φ j v • w j ∈ Uperp := by
      refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
      rw [LinearMap.mem_ker, map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, hw, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
    have h0 := hη _ hv_mem
    rw [map_sub, map_sum, sub_eq_zero] at h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simpa [map_smul, smul_eq_mul, mul_comm] using h0
  let U' : Submodule K Uperp := U.comap Uperp.subtype
  let Vbar := Uperp ⧸ U'
  let q : Uperp →ₗ[K] Vbar := U'.mkQ
  let Abar : BilinForm K Vbar :=
    U'.liftQ
      { toFun := fun x ↦ U'.liftQ ((A.restrict Uperp) x) (fun y hy ↦ by
          rw [LinearMap.mem_ker]
          change A (x : V) (y : V) = 0
          rw [isAlt_swap hA, hAU_perp y hy x x.property, neg_zero])
        map_add' := fun x₁ x₂ ↦ by ext y; simp
        map_smul' := fun r x ↦ by ext y; simp }
      (fun x hx ↦ by
        rw [LinearMap.mem_ker]
        ext y
        exact hAU_perp x hx y y.property)
  let Bbar : BilinForm K Vbar :=
    U'.liftQ
      { toFun := fun x ↦ U'.liftQ ((B.restrict Uperp) x) (fun y hy ↦ by
          rw [LinearMap.mem_ker]
          change B (x : V) (y : V) = 0
          rw [isAlt_swap hB, hBU_perp y hy x x.property, neg_zero])
        map_add' := fun x₁ x₂ ↦ by ext y; simp
        map_smul' := fun r x ↦ by ext y; simp }
      (fun x hx ↦ by
        rw [LinearMap.mem_ker]
        ext y
        exact hBU_perp x hx y y.property)
  have hAbar_apply : ∀ x y : Uperp, Abar (q x) (q y) = A x y := fun _ _ ↦ rfl
  have hBbar_apply : ∀ x y : Uperp, Bbar (q x) (q y) = B x y := fun _ _ ↦ rfl
  have hAbar_alt : Abar.IsAlt := fun z ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U' z
    exact hA (x : V)
  have hBbar_alt : Bbar.IsAlt := fun z ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U' z
    exact hB (x : V)
  -- 5. Verify constant corank `r` on `(Vbar, Abar, Bbar)`.
  have hbar_finrank : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      Module.finrank K (LinearMap.ker (μ • Abar + lam • Bbar)) = r := by
    intro μ lam hne
    let L : BilinForm K V := μ • A + lam • B
    let Lbar : BilinForm K Vbar := μ • Abar + lam • Bbar
    have hLbar_apply : ∀ x y : Uperp, Lbar (q x) (q y) = L x y := fun x y ↦ by
      simp [Lbar, L, hAbar_apply, hBbar_apply]
    have hkerL_le : LinearMap.ker L ≤ Uperp := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
      have hrel : ∀ j : Fin (m + 1), μ * A (u j) x + lam * B (u j) x = 0 := by
        intro j
        have h := LinearMap.congr_fun hx (u j)
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply] at h
        rw [isAlt_swap hA, isAlt_swap hB] at h
        linear_combination -h
      by_cases hμ : μ ≠ 0
      · have hrec : ∀ n : ℕ, (hn : n < m) → φ ⟨n, hn⟩ x = 0 := by
          intro n
          induction n with
          | zero =>
            intro hn
            have h0 := hrel 0
            rw [hBu0, LinearMap.zero_apply, mul_zero, add_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left hμ
          | succ n ihn =>
            intro hn
            have h1 := hrel ⟨n + 1, by omega⟩
            have hBstep : B (u ⟨n + 1, by omega⟩) x = φ ⟨n, by omega⟩ x :=
              (LinearMap.congr_fun (hAu_eq_Bu ⟨n, by omega⟩) x).symm
            rw [hBstep, ihn (by omega), mul_zero, add_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left hμ
        rw [LinearMap.mem_ker]
        exact hrec i.val i.isLt
      · push Not at hμ
        have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
        rw [LinearMap.mem_ker]
        have h1 := hrel i.succ
        rw [hμ, zero_mul, zero_add, ← LinearMap.congr_fun (hAu_eq_Bu i) x] at h1
        exact (mul_eq_zero.mp h1).resolve_left hlam
    let Ψ : LinearMap.ker L →ₗ[K] LinearMap.ker Lbar :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨q ⟨x, hkerL_le hx⟩, by
          rw [LinearMap.mem_ker]
          ext y
          change Lbar (q ⟨x, hkerL_le hx⟩) (q y) = 0
          rw [hLbar_apply, LinearMap.mem_ker.mp hx]; rfl⟩
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    have hΨ_surj : Function.Surjective Ψ := by
      rintro ⟨zbar, hzbar⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U' zbar
      have hLx_vanish : ∀ y ∈ Uperp, L (x : V) y = 0 := by
        intro y hy
        have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hzbar) (q ⟨y, hy⟩)
        change Lbar (q x) (q ⟨y, hy⟩) = 0 at h
        rwa [hLbar_apply] at h
      have hLx_eq := hfunc_decomp (L (x : V)) hLx_vanish
      let d : Fin m → K := fun i ↦ L (x : V) (w i)
      have hex_a : ∃ a : Fin (m + 1) → K,
          ∀ i : Fin m, μ * a i.castSucc + lam * a i.succ = d i := by
        by_cases hμ : μ ≠ 0
        · let a : Fin (m + 1) → K := fun i ↦
            ∑ t ∈ Finset.range (m - i.val),
              (-lam) ^ t * (μ⁻¹) ^ (t + 1) *
                (if h : i.val + t < m then d ⟨i.val + t, h⟩ else 0)
          refine ⟨a, fun i ↦ ?_⟩
          have hrange : m - i.val = (m - (i.val + 1)) + 1 := by omega
          have ha_i : a i.castSucc =
              μ⁻¹ * d i + (-lam * μ⁻¹) * a i.succ := by
            simp only [a, Fin.val_castSucc, Fin.val_succ]
            rw [hrange, Finset.sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, one_mul, zero_add, pow_one, add_zero, i.isLt, ↓reduceDIte]
            rw [add_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            have hif : (if h : i.val + (t + 1) < m then d ⟨i.val + (t + 1), h⟩ else 0) =
                (if h : i.val + 1 + t < m then d ⟨i.val + 1 + t, h⟩ else 0) := by
              split_ifs with h1 h2
              · congr 1; ext; dsimp only; omega
              · omega
              · omega
              · rfl
            rw [hif, pow_succ, pow_succ]
            ring
          rw [ha_i]
          field_simp [hμ]
          ring
        · push Not at hμ
          have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
          let a : Fin (m + 1) → K := fun i ↦
            if hi : i.val = 0 then 0 else lam⁻¹ * d ⟨i.val - 1, by omega⟩
          refine ⟨a, fun i ↦ ?_⟩
          simp only [hμ, zero_mul, zero_add, a, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
            Nat.add_sub_cancel]
          field_simp [hlam]
      obtain ⟨a, ha⟩ := hex_a
      let u_corr : V := ∑ i : Fin (m + 1), a i • u i
      have hu_corr_mem : u_corr ∈ U :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hLu_corr : L u_corr = L (x : V) := by
        rw [hLx_eq]
        have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
        have hAcorr : A u_corr = ∑ i : Fin m, a i.castSucc • φ i := by
          simp only [u_corr, map_sum, map_smul]
          rw [Fin.sum_univ_castSucc, hlast, hAum, smul_zero, add_zero]
        have hBcorr : B u_corr = ∑ i : Fin m, a i.succ • φ i := by
          simp only [u_corr, map_sum, map_smul]
          rw [Fin.sum_univ_succ, hBu0, smul_zero, zero_add]
          apply Finset.sum_congr rfl
          intro i _
          rw [← hAu_eq_Bu i]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, hAcorr, hBcorr,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul, smul_smul, ← add_smul, ha i]; rfl
      refine ⟨⟨(x : V) - u_corr, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hLu_corr, sub_self]
      · ext
        change q ⟨(x : V) - u_corr, _⟩ = q x
        rw [show (⟨(x : V) - u_corr, _⟩ : Uperp) = x - ⟨u_corr, hU_le_Uperp hu_corr_mem⟩ by
          ext; rfl, map_sub]
        have h0 : q ⟨u_corr, hU_le_Uperp hu_corr_mem⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero U').mpr hu_corr_mem
        rw [h0, sub_zero]
    -- Show `finrank K (ker Ψ) = 1`.
    let v₀ : V := ∑ i : Fin (m + 1), ((-lam) ^ (m - i.val) * μ ^ i.val) • u i
    have hv₀_memU : v₀ ∈ U :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv₀_kerL : v₀ ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
      have hAv₀ : A v₀ = ∑ i : Fin m, ((-lam) ^ (m - i.val) * μ ^ i.val) • φ i := by
        simp only [v₀, map_sum, map_smul]
        rw [Fin.sum_univ_castSucc, hlast, hAum, smul_zero, add_zero]
        simp only [Fin.val_castSucc]; rfl
      have hBv₀ : B v₀ = ∑ i : Fin m, ((-lam) ^ (m - (i.val + 1)) * μ ^ (i.val + 1)) • φ i := by
        simp only [v₀, map_sum, map_smul]
        rw [Fin.sum_univ_succ, hBu0, smul_zero, zero_add]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hAu_eq_Bu i]; rfl
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, hAv₀, hBv₀,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [smul_smul, smul_smul, ← add_smul]
      have hpow : m - i.val = (m - (i.val + 1)) + 1 := by omega
      rw [hpow, pow_succ, pow_succ]
      have hc0 : μ * ((-lam) ^ (m - (i.val + 1)) * -lam * μ ^ i.val) +
          lam * ((-lam) ^ (m - (i.val + 1)) * (μ ^ i.val * μ)) = 0 := by ring
      rw [hc0, zero_smul]
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hcoeff := Fintype.linearIndependent_iff.mp hu_li
        (fun i ↦ (-lam) ^ (m - i.val) * μ ^ i.val) h0
      by_cases hμ : μ ≠ 0
      · have hm0 := hcoeff ⟨m, Nat.lt_succ_self m⟩
        simp only [Nat.sub_self, pow_zero, one_mul] at hm0
        exact pow_ne_zero m hμ hm0
      · push Not at hμ
        have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
        have h00 := hcoeff 0
        simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one] at h00
        exact pow_ne_zero m (neg_ne_zero.mpr hlam) h00
    let v₀_ker : LinearMap.ker L := ⟨v₀, hv₀_kerL⟩
    have hv₀_kerΨ : LinearMap.ker Ψ = K ∙ v₀_ker := by
      apply le_antisymm
      · intro ⟨x, hx⟩ hxΨ
        rw [LinearMap.mem_ker] at hxΨ
        have hqx : q ⟨x, hkerL_le hx⟩ = 0 := congrArg Subtype.val hxΨ
        have hxU : x ∈ U := (Submodule.Quotient.mk_eq_zero U').mp hqx
        rw [Submodule.mem_span_range_iff_exists_fun] at hxU
        obtain ⟨a, rfl⟩ := hxU
        have hLx : ∑ i : Fin m, (μ * a i.castSucc + lam * a i.succ) • φ i = 0 := by
          have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
          have hA1 : A (∑ i : Fin (m + 1), a i • u i) = ∑ i : Fin m, a i.castSucc • φ i := by
            simp only [map_sum, map_smul]
            rw [Fin.sum_univ_castSucc, hlast, hAum, smul_zero, add_zero]
          have hB1 : B (∑ i : Fin (m + 1), a i • u i) = ∑ i : Fin m, a i.succ • φ i := by
            simp only [map_sum, map_smul]
            rw [Fin.sum_univ_succ, hBu0, smul_zero, zero_add]
            apply Finset.sum_congr rfl
            intro i _
            rw [← hAu_eq_Bu i]
          have h0 := LinearMap.mem_ker.mp hx
          simp only [L, LinearMap.add_apply, LinearMap.smul_apply, hA1, hB1,
            Finset.smul_sum, ← Finset.sum_add_distrib] at h0
          simpa [smul_smul, ← add_smul] using h0
        have hrel := Fintype.linearIndependent_iff.mp hφ_li _ hLx
        rw [Submodule.mem_span_singleton]
        by_cases hμ : μ ≠ 0
        · refine ⟨a ⟨m, Nat.lt_succ_self m⟩ / μ ^ m, ?_⟩
          ext
          change (a ⟨m, Nat.lt_succ_self m⟩ / μ ^ m) • v₀ = ∑ i, a i • u i
          simp only [v₀, Finset.smul_sum, smul_smul]
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          have hdown : ∀ t : ℕ, (ht : t ≤ m) →
              a ⟨m - t, by omega⟩ =
                (a ⟨m, Nat.lt_succ_self m⟩ / μ ^ m) * ((-lam) ^ t * μ ^ (m - t)) := by
            intro t
            induction t with
            | zero =>
              intro _
              simp only [Nat.sub_zero, pow_zero, one_mul]
              field_simp [hμ]
            | succ t iht =>
              intro ht
              have hstep := hrel ⟨m - (t + 1), by omega⟩
              have hcast : (⟨m - (t + 1), by omega⟩ : Fin m).castSucc =
                  ⟨m - (t + 1), by omega⟩ := rfl
              have hsucc : (⟨m - (t + 1), by omega⟩ : Fin m).succ = ⟨m - t, by omega⟩ := by
                ext; simp; omega
              rw [hcast, hsucc, iht (by omega)] at hstep
              have ha_eq : a ⟨m - (t + 1), by omega⟩ =
                  (-lam / μ) * ((a ⟨m, Nat.lt_succ_self m⟩ / μ ^ m) *
                    ((-lam) ^ t * μ ^ (m - t))) := by
                have h1 : μ * a ⟨m - (t + 1), by omega⟩ =
                    -lam * ((a ⟨m, Nat.lt_succ_self m⟩ / μ ^ m) *
                      ((-lam) ^ t * μ ^ (m - t))) := by linear_combination hstep
                calc a ⟨m - (t + 1), by omega⟩
                    = μ⁻¹ * (μ * a ⟨m - (t + 1), by omega⟩) := by field_simp [hμ]
                  _ = (-lam / μ) * ((a ⟨m, Nat.lt_succ_self m⟩ / μ ^ m) *
                      ((-lam) ^ t * μ ^ (m - t))) := by rw [h1]; field_simp [hμ]
              rw [ha_eq]
              have hpow : m - t = (m - (t + 1)) + 1 := by omega
              rw [hpow, pow_succ (-lam), pow_succ μ]
              field_simp [hμ]
          have h := hdown (m - i.val) (by omega)
          have hi : m - (m - i.val) = i.val := by omega
          simpa [hi] using h.symm
        · push Not at hμ
          have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
          have hzero_succ : ∀ i : Fin m, a i.succ = 0 := fun i ↦ by
            have h := hrel i
            rw [hμ, zero_mul, zero_add] at h
            exact (mul_eq_zero.mp h).resolve_left hlam
          refine ⟨a 0 / (-lam) ^ m, ?_⟩
          ext
          change (a 0 / (-lam) ^ m) • v₀ = ∑ i, a i • u i
          rw [Fin.sum_univ_succ]
          have htail : ∑ i : Fin m, a i.succ • u i.succ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [hzero_succ i, zero_smul]
          rw [htail, add_zero]
          simp only [v₀, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one,
            Fin.val_succ, hμ, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_smul,
            Finset.sum_const_zero, add_zero, smul_smul]
          congr 1
          field_simp [neg_ne_zero.mpr hlam]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        ext
        exact (Submodule.Quotient.mk_eq_zero U').mpr hv₀_memU
    have hker_dim : Module.finrank K (LinearMap.ker Ψ) = 1 := by
      rw [hv₀_kerΨ, finrank_span_singleton
        (show v₀_ker ≠ 0 from fun h ↦ hv₀_ne (congrArg Subtype.val h))]
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, hker_dim, hr μ lam hne] at hrn
    change Module.finrank K (LinearMap.ker Lbar) = r
    omega
  -- 6. Apply induction hypothesis to `(Vbar, Abar, Bbar)`.
  obtain ⟨blocks', hKron', ⟨eBar⟩⟩ := ih hAbar_alt hBbar_alt hbar_finrank
  -- 7. Minimality bound: every block in `blocks'` has `m ≤ b.halfIndex`.
  have hmin_blocks : ∀ b ∈ blocks', m ≤ b.halfIndex := by
    intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hb
    have hKb : (blocks'.get idx).IsKronecker := hKron' _ hb
    set M := (blocks'.get idx).halfIndex
    have hMlt : M < m := hlt
    have hbEq : blocks'.get idx = kronecker M := by
      cases h : blocks'.get idx with
      | kronecker M' =>
        have hM : M = M' := by change (blocks'.get idx).halfIndex = M'; rw [h]; simp
        rw [hM]
      | jordanFinite _ _ => rw [h] at hKb; simp at hKb
      | jordanInfty _ => rw [h] at hKb; simp at hKb
    -- Build canonical degree-`M` polynomial kernel chain on block `idx`.
    let zCan : ℕ → SkewPencilCarrier K blocks' := fun s ↦
      if hs : s ≤ M then
        Pi.single idx (Pi.single ⟨M - s, by rw [hbEq]; simp only [dim_kronecker]; omega⟩
          ((-1 : K) ^ s))
      else 0
    have hzCan :
        IsPencilPolyKernel (canonicalPencilA blocks') (canonicalPencilB blocks') M zCan := by
      rw [isPencilPolyKernel_iff]
      refine ⟨fun n hn ↦ by simp [zCan, Nat.not_le.mpr hn], ?_, fun s ↦ ?_⟩
      · apply LinearMap.ext
        intro x
        change canonicalPencilA blocks' (zCan 0) x = 0
        rw [canonicalPencilA_apply]
        simp only [zCan, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, pow_zero]
        rw [Finset.sum_eq_single idx]
        · rw [Pi.single_eq_same]
          simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro k _
          apply mul_eq_zero_of_left
          generalize_proofs hp
          revert hp k
          rw [hbEq]
          intro k _
          simp only [kronecker_matA_apply]
          have h2 : ¬(k.val < M ∧ M = M + 1 + k.val) := by omega
          simp [h2]
        · intro idx' _ hne
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · apply LinearMap.ext
        intro x
        change canonicalPencilA blocks' (zCan (s + 1)) x + canonicalPencilB blocks' (zCan s) x = 0
        rw [canonicalPencilA_apply, canonicalPencilB_apply, ← Finset.sum_add_distrib]
        by_cases hs : s < M
        · have hs1 : s + 1 ≤ M := hs
          have hs0 : s ≤ M := le_of_lt hs
          rw [Finset.sum_eq_single idx]
          · simp only [zCan, hs1, hs0, ↓reduceDIte, Pi.single_eq_same]
            simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hAB : ∀ k : Fin (blocks'.get idx).dim,
                (blocks'.get idx).matA
                  ⟨M - (s + 1), by rw [hbEq]; simp only [dim_kronecker]; omega⟩ k =
                (blocks'.get idx).matB
                  ⟨M - s, by rw [hbEq]; simp only [dim_kronecker]; omega⟩ k := by
              intro k
              generalize_proofs hp1 hp2
              revert hp1 hp2 k
              rw [hbEq]
              intro k _ _
              simp only [kronecker_matA_apply, kronecker_matB_apply]
              have hlt1 : M - (s + 1) < M := by omega
              have hpos2 : 0 < M - s ∧ M - s ≤ M := by omega
              have hcond : (k.val = M + 1 + (M - (s + 1))) ↔ (k.val + 1 = M + 1 + (M - s)) := by
                omega
              have h1' : ¬(k.val < M ∧ M - (s + 1) = M + 1 + k.val) := by omega
              have h2' : ¬(0 < k.val ∧ k.val ≤ M ∧ M - s + 1 = M + 1 + k.val) := by omega
              simp [hlt1, hpos2, hcond, h1', h2']
            simp only [hAB, pow_succ]
            ring
          · intro idx' _ hne
            simp [zCan, hs1, hs0, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hseq : s = M
          · subst hseq
            have h1 : ¬(M + 1 ≤ M) := by omega
            rw [Finset.sum_eq_single idx]
            · simp only [zCan, h1, le_rfl, ↓reduceDIte, Pi.zero_apply, zero_dotProduct, zero_add,
                Pi.single_eq_same, Nat.sub_self]
              simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              apply mul_eq_zero_of_right
              apply Finset.sum_eq_zero
              intro k _
              apply mul_eq_zero_of_left
              generalize_proofs hp
              revert hp k
              rw [hbEq]
              intro k _
              simp only [kronecker_matB_apply]
              have h2' : ¬(0 < k.val ∧ k.val ≤ M ∧ 0 + 1 = M + 1 + k.val) := by omega
              simp [h2']
            · intro idx' _ hne
              simp [zCan, h1, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h1 : ¬(s + 1 ≤ M) := by omega
            have h0 : ¬(s ≤ M) := by omega
            simp [zCan, h1, h0]
    let zBar : ℕ → Vbar := fun s ↦ eBar.symm (zCan s)
    have hzBar : IsPencilPolyKernel Abar Bbar M zBar :=
      (eBar.symm.isPencilPolyKernel_comp_iff M zCan).mpr hzCan
    rcases (isPencilPolyKernel_iff Abar Bbar M zBar).mp hzBar with ⟨hzBar1, hzBar21, hzBar22⟩
    have hzBarM_ne : zBar M ≠ 0 := by
      intro h0
      have h1 : zCan M = 0 := by
        simpa [zBar] using congrArg eBar h0
      have h2 := congrFun (congrFun h1 idx) ⟨0, by rw [hbEq]; simp⟩
      simp only [zCan, le_rfl, ↓reduceDIte, Nat.sub_self, Pi.single_eq_same,
        Pi.zero_apply] at h2
      exact pow_ne_zero M (by norm_num) h2
    -- Lift `zBar s` (`s ≤ M`) to `zLift s ∈ Uperp`.
    have hlift_ex : ∀ s : ℕ, ∃ v : Uperp, q v = zBar s ∧ (M < s → v = 0) := fun s ↦ by
      by_cases hs : s ≤ M
      · obtain ⟨v, hv⟩ := Submodule.mkQ_surjective U' (zBar s)
        exact ⟨v, hv, fun hlt ↦ absurd hs (not_le_of_gt hlt)⟩
      · refine ⟨0, ?_, fun _ ↦ rfl⟩
        rw [map_zero, hzBar1 s (Nat.lt_of_not_ge hs)]
    choose zLift hzLift_q hzLift_zero using hlift_ex
    let η : ℕ → Module.Dual K V := fun s ↦
      if s = 0 then A (zLift 0 : V) else A (zLift s : V) + B (zLift (s - 1) : V)
    have hη_vanish : ∀ s : ℕ, ∀ y ∈ Uperp, η s y = 0 := by
      intro s y hy
      by_cases hs : s = 0
      · subst hs
        have h0 := LinearMap.congr_fun hzBar21 (q ⟨y, hy⟩)
        simpa [η, ← hzLift_q 0, hAbar_apply] using h0
      · have h0 := LinearMap.congr_fun (hzBar22 (s - 1)) (q ⟨y, hy⟩)
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at h0
        simpa [η, hs, ← hzLift_q s, ← hzLift_q (s - 1), hAbar_apply, hBbar_apply] using h0
    let p : ℕ → ℕ → K := fun i s ↦
      if hi : i < m then η s (w ⟨i, hi⟩) else 0
    have hp_zero : ∀ i s, m < s → p i s = 0 := by
      intro i s hs
      have h1 : M < s := by omega
      have h2 : M < s - 1 := by omega
      have hs0 : s ≠ 0 := by omega
      simp [p, η, hs0, hzLift_zero s h1, hzLift_zero (s - 1) h2]
    -- Closed-form coefficients `a i s` supported on `s < m` solving
    -- `a i s + a (i + 1) (s - 1) = p i s`.
    let a : Fin (m + 1) → ℕ → K := fun i s ↦
      if i.val + s < m then
        ∑ t ∈ Finset.range (s + 1), (-1 : K) ^ t * p (i.val + t) (s - t)
      else if s < m then
        ∑ t ∈ Finset.range (m - s), (-1 : K) ^ t * p (i.val - (t + 1)) (s + (t + 1))
      else 0
    have ha_zero : ∀ i s, m ≤ s → a i s = 0 := by
      intro i s hs
      have h1 : ¬(i.val + s < m) := by omega
      have h2 : ¬(s < m) := by omega
      simp [a, h1, h2]
    have ha_0 : ∀ i : Fin m, a i.castSucc 0 = p i.val 0 := by
      intro i
      simp [a, i.isLt]
    have ha_step : ∀ (i : Fin m) (s : ℕ),
        a i.castSucc (s + 1) + a i.succ s = p i.val (s + 1) := by
      intro i s
      by_cases hsum : i.val + (s + 1) < m
      · have hsum2 : (i.val + 1) + s < m := by omega
        simp only [a, Fin.val_castSucc, Fin.val_succ, hsum, hsum2, ↓reduceIte]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, add_zero, Nat.sub_zero]
        have htail : ∑ t ∈ Finset.range (s + 1),
            (-1 : K) ^ (t + 1) * p (i.val + (t + 1)) (s + 1 - (t + 1)) =
            -∑ t ∈ Finset.range (s + 1), (-1 : K) ^ t * p (i.val + 1 + t) (s - t) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro t _
          have h1 : i.val + (t + 1) = i.val + 1 + t := by omega
          have h2 : s + 1 - (t + 1) = s - t := by omega
          rw [h1, h2, pow_succ]
          ring
        rw [htail]; ring
      · by_cases hs1 : s + 1 < m
        · have hs0 : s < m := by omega
          have hsum2 : ¬((i.val + 1) + s < m) := by omega
          simp only [a, Fin.val_castSucc, Fin.val_succ, hsum, hsum2, hs1, hs0, ↓reduceIte]
          have hrange : m - s = (m - (s + 1)) + 1 := by omega
          rw [hrange, Finset.sum_range_succ']
          simp only [pow_zero, one_mul, zero_add, Nat.add_sub_cancel]
          have htail : ∑ t ∈ Finset.range (m - (s + 1)),
              (-1 : K) ^ (t + 1) * p (i.val + 1 - (t + 1 + 1)) (s + (t + 1 + 1)) =
              -∑ t ∈ Finset.range (m - (s + 1)),
                (-1 : K) ^ t * p (i.val - (t + 1)) (s + 1 + (t + 1)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t _
            have h1 : i.val + 1 - (t + 1 + 1) = i.val - (t + 1) := by omega
            have h2 : s + (t + 1 + 1) = s + 1 + (t + 1) := by omega
            rw [h1, h2, pow_succ]
            ring
          rw [htail]; ring
        · by_cases hseq : s + 1 = m
          · have hs0 : s < m := by omega
            have hsum2 : ¬((i.val + 1) + s < m) := by omega
            simp only [a, Fin.val_castSucc, Fin.val_succ, hsum, hsum2, hs1, hs0, ↓reduceIte,
              zero_add]
            have hrange : m - s = 1 := by omega
            rw [hrange, Finset.range_one, Finset.sum_singleton]
            simp only [pow_zero, one_mul, Nat.add_sub_cancel]
          · have hs0 : ¬(s < m) := by omega
            have hsum2 : ¬((i.val + 1) + s < m) := by omega
            simp only [a, Fin.val_castSucc, Fin.val_succ, hsum, hsum2, hs1, hs0, ↓reduceIte,
              add_zero]
            exact (hp_zero i.val (s + 1) (by omega)).symm
    let z' : ℕ → V := fun s ↦ (zLift s : V) - ∑ i : Fin (m + 1), a i s • u i
    have hz' : IsPencilPolyKernel A B (m - 1) z' := by
      rw [isPencilPolyKernel_iff]
      refine ⟨fun s hs ↦ ?_, ?_, fun s ↦ ?_⟩
      · have hsm : m ≤ s := by omega
        have hMlt' : M < s := by omega
        simp only [z', hzLift_zero s hMlt', ZeroMemClass.coe_zero, zero_sub]
        have h0 : ∑ i : Fin (m + 1), a i s • u i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [ha_zero i s hsm, zero_smul]
        rw [h0, neg_zero]
      · have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
        simp only [z', map_sub, map_sum, map_smul]
        rw [Fin.sum_univ_castSucc, hlast, hAum, smul_zero, add_zero]
        have hη0 : A (zLift 0 : V) = ∑ i : Fin m, p i.val 0 • φ i := by
          have h := hfunc_decomp (η 0) (hη_vanish 0)
          simpa [η, p] using h
        rw [hη0]
        have hsum_eq : ∑ i : Fin m, p i.val 0 • φ i =
            ∑ i : Fin m, a i.castSucc 0 • A (u i.castSucc) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ha_0 i]
        rw [hsum_eq, sub_self]
      · simp only [z', map_sub, map_sum, map_smul]
        have hA1 : ∑ i : Fin (m + 1), a i (s + 1) • A (u i) =
            ∑ i : Fin m, a i.castSucc (s + 1) • φ i := by
          have hlast : (Fin.last m : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
          rw [Fin.sum_univ_castSucc, hlast, hAum, smul_zero, add_zero]
        have hB1 : ∑ i : Fin (m + 1), a i s • B (u i) =
            ∑ i : Fin m, a i.succ s • φ i := by
          rw [Fin.sum_univ_succ, hBu0, smul_zero, zero_add]
          apply Finset.sum_congr rfl
          intro i _
          rw [← hAu_eq_Bu i]
        have hηs : A (zLift (s + 1) : V) + B (zLift s : V) =
            ∑ i : Fin m, p i.val (s + 1) • φ i := by
          have h := hfunc_decomp (η (s + 1)) (hη_vanish (s + 1))
          simpa [η, p] using h
        rw [hA1, hB1]
        have hsum : (A (zLift (s + 1) : V) - ∑ i : Fin m, a i.castSucc (s + 1) • φ i) +
            (B (zLift s : V) - ∑ i : Fin m, a i.succ s • φ i) =
            (A (zLift (s + 1) : V) + B (zLift s : V)) -
              ∑ i : Fin m, (a i.castSucc (s + 1) + a i.succ s) • φ i := by
          simp only [add_smul, Finset.sum_add_distrib]
          abel
        rw [hsum, hηs]
        simp only [ha_step, sub_self]
    have hz'M_ne : z' M ≠ 0 := by
      intro h0
      have hmemU : (zLift M : V) ∈ U := by
        have heq : (zLift M : V) = ∑ i : Fin (m + 1), a i M • u i := sub_eq_zero.mp h0
        rw [heq]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hq0 : q (zLift M) = 0 := (Submodule.Quotient.mk_eq_zero U').mpr hmemU
      exact hzBarM_ne (hzLift_q M ▸ hq0)
    exact hz'M_ne (hmin (m - 1) (by omega) z' hz' M (by omega))
  -- 8. Correct `w` by `y_j ∈ Uperp` so `(B w'_j - A w'_{j+1})|_{Uperp} = 0`.
  let ψBar : Fin (m - 1) → Module.Dual K Vbar := fun j ↦
    U'.liftQ (((A (w ⟨j.val + 1, by omega⟩) - B (w ⟨j.val, by omega⟩)).comp Uperp.subtype))
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.sub_apply]
        have hxU : (x : V) ∈ U := hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hxU
        obtain ⟨a, ha⟩ := hxU
        rw [← ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero
        intro i _
        simp only [map_smul, smul_eq_mul]
        rw [isAlt_swap hA, isAlt_swap hB]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · have hA0 : A (u 0) (w ⟨j.val + 1, by omega⟩) = 0 := by
            have h := hw ⟨0, hm⟩ ⟨j.val + 1, by omega⟩
            have hne : (⟨0, hm⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; simp at this
            simpa [φ, hne] using h
          simp [hA0, hBu0]
        · rw [← LinearMap.congr_fun (hAu_eq_Bu i') (w ⟨j.val, by omega⟩)]
          by_cases him : i'.val + 1 < m
          · have h1 := hw ⟨i'.val + 1, him⟩ ⟨j.val + 1, by omega⟩
            have h2 := hw i' ⟨j.val, by omega⟩
            have hiff : (⟨i'.val + 1, him⟩ : Fin m) = ⟨j.val + 1, by omega⟩ ↔
                i' = ⟨j.val, by omega⟩ := by
              simp [Fin.ext_iff]
            have hA1 : A (u i'.succ) (w ⟨j.val + 1, by omega⟩) =
                if i' = ⟨j.val, by omega⟩ then 1 else 0 := by
              have hsucc : (⟨i'.val + 1, him⟩ : Fin m).castSucc = i'.succ := rfl
              rw [← hsucc]
              simpa [φ, hiff] using h1
            have hA2 : A (u i'.castSucc) (w ⟨j.val, by omega⟩) =
                if i' = ⟨j.val, by omega⟩ then 1 else 0 := h2
            rw [hA1, hA2]; ring
          · have hiEq : i'.succ = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (by have := i'.isLt; simp; omega)
            have hne : i' ≠ ⟨j.val, by omega⟩ := by
              intro heq; have h1 := congrArg Fin.val heq; simp at h1; omega
            have hA2 := hw i' ⟨j.val, by omega⟩
            simp only [hne, ↓reduceIte] at hA2
            rw [hiEq, hAum, LinearMap.zero_apply,
              show A (u i'.castSucc) (w ⟨j.val, by omega⟩) = 0 from hA2]
            ring)
  let ψCan : Fin (m - 1) → Module.Dual K (SkewPencilCarrier K blocks') := fun j ↦
    (ψBar j).comp eBar.toLinearEquiv.symm.toLinearMap
  obtain ⟨yCan, hyCan⟩ := exists_canonical_kronecker_solution hm blocks' hKron' hmin_blocks ψCan
  have hy_lift : ∀ j : Fin m, ∃ y : Uperp, q y = eBar.toLinearEquiv.symm (yCan j) := fun j ↦
    Submodule.mkQ_surjective U' (eBar.toLinearEquiv.symm (yCan j))
  choose yLift hyLift using hy_lift
  let w' : Fin m → V := fun j ↦ w j + (yLift j : V)
  have hw'_dual : ∀ i j : Fin m, φ i (w' j) = if i = j then 1 else 0 := by
    intro i j
    simp only [w', map_add, hw]
    have hyi := ((Submodule.mem_iInf _).mp (yLift j).property) i
    rw [LinearMap.mem_ker] at hyi
    rw [hyi, add_zero]
  have hw'_chain_perp : ∀ (j : Fin (m - 1)) (z : V), z ∈ Uperp →
      B (w' ⟨j.val, by omega⟩) z = A (w' ⟨j.val + 1, by omega⟩) z := by
    intro j z hz
    have hcan := LinearMap.congr_fun (hyCan j) (eBar (q ⟨z, hz⟩))
    have hBeq : canonicalPencilB blocks' (yCan ⟨j.val, by omega⟩) (eBar (q ⟨z, hz⟩)) =
        B (yLift ⟨j.val, by omega⟩ : V) z := by
      have h1 : yCan ⟨j.val, by omega⟩ = eBar (q (yLift ⟨j.val, by omega⟩)) := by
        rw [hyLift]; exact (eBar.toLinearEquiv.apply_symm_apply _).symm
      rw [h1]
      change canonicalPencilB blocks' (eBar (q (yLift ⟨j.val, by omega⟩)))
        (eBar (q ⟨z, hz⟩)) = _
      rw [eBar.map_second, hBbar_apply]
    have hAeq : canonicalPencilA blocks' (yCan ⟨j.val + 1, by omega⟩) (eBar (q ⟨z, hz⟩)) =
        A (yLift ⟨j.val + 1, by omega⟩ : V) z := by
      have h1 : yCan ⟨j.val + 1, by omega⟩ = eBar (q (yLift ⟨j.val + 1, by omega⟩)) := by
        rw [hyLift]; exact (eBar.toLinearEquiv.apply_symm_apply _).symm
      rw [h1]
      change canonicalPencilA blocks' (eBar (q (yLift ⟨j.val + 1, by omega⟩)))
        (eBar (q ⟨z, hz⟩)) = _
      rw [eBar.map_first, hAbar_apply]
    have hψeq : ψCan j (eBar (q ⟨z, hz⟩)) =
        A (w ⟨j.val + 1, by omega⟩) z - B (w ⟨j.val, by omega⟩) z := by
      simp only [ψCan, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hsymm : eBar.toLinearEquiv.symm (eBar (q ⟨z, hz⟩)) = q ⟨z, hz⟩ :=
        eBar.toLinearEquiv.symm_apply_apply _
      rw [hsymm]
      rfl
    simp only [LinearMap.sub_apply] at hcan
    rw [hBeq, hAeq, hψeq] at hcan
    simp only [w', map_add, LinearMap.add_apply]
    linear_combination hcan
  -- 9. Shift `w'` by `U` so `w''` is totally isotropic for both `A` and `B`.
  let α : Fin m → Fin m → K := fun i j ↦ -A (w' i) (w' j)
  let β : Fin m → Fin m → K := fun i j ↦ -B (w' i) (w' j)
  obtain ⟨cc, hccA, hccB⟩ := exists_isotropic_shift_coeffs α β
    (fun i ↦ by dsimp only [α]; rw [hA, neg_zero])
    (fun i j ↦ by dsimp only [α]; rw [isAlt_swap hA])
    (fun i ↦ by dsimp only [β]; rw [hB, neg_zero])
    (fun i j ↦ by dsimp only [β]; rw [isAlt_swap hB])
  let w'' : Fin m → V := fun j ↦ w' j + ∑ k : Fin (m + 1), cc j k • u k
  have hw''_dual : ∀ i j : Fin m, φ i (w'' j) = if i = j then 1 else 0 := by
    intro i j
    simp only [w'', map_add, hw'_dual, map_sum, map_smul, smul_eq_mul]
    have h0 : ∑ k : Fin (m + 1), cc j k * φ i (u k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show φ i (u k) = A (u i.castSucc) (u k) from rfl, hAuu, mul_zero]
    rw [h0, add_zero]
  have hBu_w'' : ∀ (i : Fin m) (j : Fin m),
      B (u i.succ) (w'' j) = if i = j then 1 else 0 := by
    intro i j
    rw [← LinearMap.congr_fun (hAu_eq_Bu i) (w'' j)]
    exact hw''_dual i j
  have hw''_isoA : ∀ i j : Fin m, A (w'' i) (w'' j) = 0 := by
    intro i j
    have hAu_w' : ∀ k : Fin (m + 1), A (u k) (w' j) =
        if hk : k.val < m then (if (⟨k.val, hk⟩ : Fin m) = j then 1 else 0) else 0 := by
      intro k
      by_cases hk : k.val < m
      · simp only [hk, ↓reduceDIte]
        exact hw'_dual ⟨k.val, hk⟩ j
      · have hkEq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := k.isLt; dsimp only; omega)
        simp only [hk, ↓reduceDIte]
        rw [hkEq, hAum, LinearMap.zero_apply]
    have hAw'_u : ∀ k : Fin (m + 1), A (w' i) (u k) =
        -(if hk : k.val < m then (if (⟨k.val, hk⟩ : Fin m) = i then 1 else 0) else 0) := by
      intro k
      rw [isAlt_swap hA]
      congr 1
      by_cases hk : k.val < m
      · simp only [hk, ↓reduceDIte]
        exact hw'_dual ⟨k.val, hk⟩ i
      · have hkEq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := k.isLt; dsimp only; omega)
        simp only [hk, ↓reduceDIte]
        rw [hkEq, hAum, LinearMap.zero_apply]
    simp only [w'', map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hAuu, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum1 : ∑ k : Fin (m + 1), cc j k * A (w' i) (u k) = -cc j i.castSucc := by
      rw [Fin.sum_univ_castSucc, hAw'_u (Fin.last m)]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, neg_zero, mul_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp [hAw'_u]
      · intro k _ hne; simp [hAw'_u, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ k : Fin (m + 1), cc i k * A (u k) (w' j) = cc i j.castSucc := by
      rw [Fin.sum_univ_castSucc, hAu_w' (Fin.last m)]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [hAu_w']
      · intro k _ hne; simp [hAu_w', hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2]
    have hcc := hccA i j
    simp only [α] at hcc
    linear_combination hcc
  have hw''_isoB : ∀ i j : Fin m, B (w'' i) (w'' j) = 0 := by
    intro i j
    have hBu_w' : ∀ k : Fin (m + 1), B (u k) (w' j) =
        if hk : 0 < k.val then (if (⟨k.val - 1, by omega⟩ : Fin m) = j then 1 else 0) else 0 := by
      intro k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simp [hBu0]
      · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [← LinearMap.congr_fun (hAu_eq_Bu k') (w' j)]
        exact hw'_dual k' j
    have hBw'_u : ∀ k : Fin (m + 1), B (w' i) (u k) =
        -(if hk : 0 < k.val then
            (if (⟨k.val - 1, by omega⟩ : Fin m) = i then 1 else 0) else 0) := by
      intro k
      rw [isAlt_swap hB]
      congr 1
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simp [hBu0]
      · simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [← LinearMap.congr_fun (hAu_eq_Bu k') (w' i)]
        exact hw'_dual k' i
    simp only [w'', map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hBuu, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum1 : ∑ k : Fin (m + 1), cc j k * B (w' i) (u k) = -cc j i.succ := by
      rw [Fin.sum_univ_succ, hBw'_u 0]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, neg_zero, mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp [hBw'_u]
      · intro k _ hne; simp [hBw'_u, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ k : Fin (m + 1), cc i k * B (u k) (w' j) = cc i j.succ := by
      rw [Fin.sum_univ_succ, hBu_w' 0]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, mul_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp [hBu_w']
      · intro k _ hne; simp [hBu_w', hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2]
    have hcc := hccB i j
    simp only [β] at hcc
    linear_combination hcc
  have hw''_chain_all : ∀ j : Fin (m - 1),
      B (w'' ⟨j.val, by omega⟩) = A (w'' ⟨j.val + 1, by omega⟩) := by
    intro j
    ext v
    have hv_perp : v - ∑ l : Fin m, φ l v • w'' l ∈ Uperp := by
      refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
      rw [LinearMap.mem_ker, map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, hw''_dual, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
    have h_on_perp : B (w'' ⟨j.val, by omega⟩) (v - ∑ l : Fin m, φ l v • w'' l) =
        A (w'' ⟨j.val + 1, by omega⟩) (v - ∑ l : Fin m, φ l v • w'' l) := by
      have hB1 : B (w'' ⟨j.val, by omega⟩) (v - ∑ l : Fin m, φ l v • w'' l) =
          B (w' ⟨j.val, by omega⟩) (v - ∑ l : Fin m, φ l v • w'' l) := by
        simp only [w'', map_add, LinearMap.add_apply]
        have hu0 : B (∑ k : Fin (m + 1), cc ⟨j.val, by omega⟩ k • u k)
            (v - ∑ l : Fin m, φ l v • w'' l) = 0 :=
          hBU_perp _ (Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) _ hv_perp
        rw [hu0, add_zero]
      have hA1 : A (w'' ⟨j.val + 1, by omega⟩) (v - ∑ l : Fin m, φ l v • w'' l) =
          A (w' ⟨j.val + 1, by omega⟩) (v - ∑ l : Fin m, φ l v • w'' l) := by
        simp only [w'', map_add, LinearMap.add_apply]
        have hu0 : A (∑ k : Fin (m + 1), cc ⟨j.val + 1, by omega⟩ k • u k)
            (v - ∑ l : Fin m, φ l v • w'' l) = 0 :=
          hAU_perp _ (Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) _ hv_perp
        rw [hu0, add_zero]
      rw [hB1, hA1]
      exact hw'_chain_perp j _ hv_perp
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, hw''_isoB, hw''_isoA, mul_zero,
      Finset.sum_const_zero, sub_zero] at h_on_perp
    exact h_on_perp
  -- 10. Assemble `K₁ = span(u, w'')`, its orthogonal complement `W`, and `W ≃ Vbar`.
  exact step_m_pos_assemble hA hB hm hu_li hAum hBu0 hAuu hBuu hw''_dual hBu_w'' hw''_isoA
    hw''_isoB hw''_chain_all hU_le_Uperp hAU_perp hBU_perp hKron' hAbar_apply hBbar_apply eBar

end Helpers

/-- **Pure Kronecker decomposition theorem for constant-corank alternating pencils**: over an
algebraically closed field `K`, if `(A, B)` is a pencil of alternating bilinear forms on a
finite-dimensional vector space `V` such that `ker (μ • A + lam • B)` has constant dimension `r`
for every `(μ, lam) ≠ (0, 0)`, then `(A, B)` is simultaneously equivalent to a canonical pencil
consisting exclusively of Kronecker blocks. -/
theorem exists_pureKronecker_of_const_finrank_ker
    {K : Type u} [Field K] [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : BilinForm K V} (hA : A.IsAlt) (hB : B.IsAlt) {r : ℕ}
    (hr : ∀ μ lam : K, (μ, lam) ≠ (0, 0) →
      Module.finrank K (LinearMap.ker (μ • A + lam • B)) = r) :
    ∃ blocks : List (SkewPencilBlock K),
      (∀ b ∈ blocks, b.IsKronecker) ∧
      Nonempty (SkewPencilEquiv A B (canonicalPencilA blocks) (canonicalPencilB blocks)) := by
  induction r generalizing V with
  | zero =>
    have hV0 : Module.finrank K V = 0 := finrank_eq_zero_of_ker_eq_bot hr
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hV0
    refine ⟨[], fun _ h ↦ absurd h (List.not_mem_nil), ⟨?_⟩⟩
    refine
      { toLinearEquiv :=
          { toFun := fun _ i ↦ Fin.elim0 i
            invFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ by ext i; exact Fin.elim0 i
            map_smul' := fun _ _ ↦ by ext i; exact Fin.elim0 i
            left_inv := fun x ↦ Subsingleton.elim 0 x
            right_inv := fun f ↦ by ext i; exact Fin.elim0 i }
        map_first' := fun x y ↦ by
          rw [Subsingleton.elim x 0, map_zero, map_zero]
          simp
        map_second' := fun x y ↦ by
          rw [Subsingleton.elim x 0, map_zero, map_zero]
          simp }
  | succ r ih =>
    have hker : ∀ t : K, 0 < Module.finrank K (LinearMap.ker ((1 : K) • A + t • B)) := fun t ↦ by
      rw [hr 1 t (by simp)]
      exact Nat.succ_pos r
    have hex : ∃ m : ℕ, ∃ c : ℕ → V, IsPencilPolyKernel A B m c ∧ ∃ k ≤ m, c k ≠ 0 :=
      exists_nonzero_isPencilPolyKernel hker
    classical
    set m : ℕ := Nat.find hex with hm_def
    obtain ⟨c, hc, hc_nz⟩ := Nat.find_spec hex
    rw [← hm_def] at hc hc_nz
    have hmin : ∀ m' < m, ∀ c' : ℕ → V, IsPencilPolyKernel A B m' c' → ∀ k ≤ m', c' k = 0 := by
      intro m' hm' c' hc' k hk
      by_contra hck
      exact Nat.find_min hex hm' ⟨c', hc', k, hk, hck⟩
    by_cases hm0 : m = 0
    · rw [hm0] at hc hc_nz
      rw [isPencilPolyKernel_iff] at hc
      obtain ⟨k, hk0, hck⟩ := hc_nz
      have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
      subst hk
      have hBc0 : B (c 0) = 0 := by
        have h := hc.2.2 0
        rw [hc.1 1 (by omega), map_zero, zero_add] at h
        exact h
      exact step_m_zero hA hB hr hck hc.2.1 hBc0 (fun hA' hB' hr' ↦ ih hA' hB' hr')
    · exact step_m_pos hA hB (Nat.pos_of_ne_zero hm0) hr hc hc_nz hmin
        (fun hA' hB' hr' ↦ ih hA' hB' hr')

end PaperLib.KroneckerPencil

