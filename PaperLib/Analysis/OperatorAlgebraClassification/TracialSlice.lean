/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CenterTrace
public import PaperLib.Analysis.OperatorAlgebraClassification.DiffuseHalving

/-!
# Spectral Central Slicing and Murray–von Neumann Projection Carving

This module provides finite-tracial spectral slicing and projection-carving tools:
* `VonNeumannAlgebra.spectral_center_interval_partition`: partitions `1` into `K` orthogonal
  central projections on which a central positive contraction `z ≤ 1` lies in `[j/K, (j+1)/K]`.
* `VonNeumannAlgebra.centralProd` and `VonNeumannAlgebra.exists_central_product_partition`:
  refines finitely many central partitions of unity into a single common central partition.
* `VonNeumannAlgebra.carve_equiv_subprojs_of_centerTrace_ge`: carves `m` pairwise orthogonal
  subprojections equivalent to a reference projection `g₀` out of a projection `e` whose
  center-valued trace dominates `m • centerTrace g₀`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

section TracialSlice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Partitions `1` into `K` pairwise orthogonal central projections `q j` such that
`((j : ℝ) / K) • q j ≤ q j * z ≤ (((j + 1 : ℕ) : ℝ) / K) • q j` on each slice. -/
theorem spectral_center_interval_partition {z : M} (hz : 0 ≤ z) (hz_cent : IsCentral z)
    (hz1 : z ≤ 1) {K : ℕ} (hK : 0 < K) :
    ∃ q : Fin K → M,
      (∀ j, StarProjection.IsCentralStarProjection (q j)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∑ j : Fin K, q j = 1) ∧
      (∀ j : Fin K, (((j.val : ℝ) / K : ℝ) : ℂ) • q j ≤ q j * z) ∧
      (∀ j : Fin K, q j * z ≤ ((((j.val + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) • q j) := by
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let P : ℕ → M := fun k ↦ if k = 0 then 1 else spectralProjGt z hz ((k : ℝ) * 1 / K)
  have hPc : ∀ k, StarProjection.IsCentralStarProjection (P k) := fun k ↦ by
    by_cases hk : k = 0
    · simp only [P, hk, ↓reduceIte]
      exact isCentralStarProjection_iff.mpr ⟨.one M, isCentral_one M⟩
    · simp only [P, hk, ↓reduceIte]
      exact isCentralStarProjection_spectralProjGt hz hz_cent _
  have hPp : ∀ k, IsStarProjection (P k) := fun k ↦ (hPc k).isStarProjection
  have hP_anti : ∀ k, StarProjection.ProjLe (P (k + 1)) (P k) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [P, StarProjection.projLe_one_right]
    · simp only [P, Nat.succ_ne_zero, ↓reduceIte, hk]
      refine projLe_spectralProjGt hz ?_
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle zero_le_one) hK_real.le
  have hP_le : ∀ {a b : ℕ}, a ≤ b → StarProjection.ProjLe (P b) (P a) := by
    intro a b hab
    induction hab with
    | refl => exact StarProjection.projLe_refl (hPp a)
    | @step b _ ih => exact projLe_trans (hP_anti b) ih
  have hPK : P K = 0 := by
    have hK_ne : K ≠ 0 := hK.ne'
    have hK1 : (K : ℝ) * 1 / K = 1 := by simp [hK_real.ne']
    simp only [P, hK_ne, ↓reduceIte, hK1]
    exact spectralProjGt_eq_zero_of_le hz (by simpa using hz1)
  let q : Fin K → M := fun j ↦ P j.val - P (j.val + 1)
  have hqc : ∀ j, StarProjection.IsCentralStarProjection (q j) := fun j ↦ by
    have hsp := projLe_isStarProjection_sub (hPp j.val) (hPp (j.val + 1)) (hP_anti j.val)
    exact isCentralStarProjection_iff.mpr ⟨hsp, isCentral_sub
      (isCentralStarProjection_iff.mp (hPc j.val)).2
      (isCentralStarProjection_iff.mp (hPc (j.val + 1))).2⟩
  have hqp : ∀ j, IsStarProjection (q j) := fun j ↦ (hqc j).isStarProjection
  have hqo : ∀ i j : Fin K, i ≠ j → q i * q j = 0 := by
    have hlt : ∀ i j : Fin K, i.val < j.val → q i * q j = 0 := fun i j hij ↦ by
      have h1 : StarProjection.ProjLe (P j.val) (P (i.val + 1)) := hP_le hij
      have h2 : StarProjection.ProjLe (P (j.val + 1)) (P (i.val + 1)) :=
        hP_le (Nat.le_succ_of_le hij)
      have h1' : StarProjection.ProjLe (P j.val) (P i.val) := hP_le hij.le
      have h2' : StarProjection.ProjLe (P (j.val + 1)) (P i.val) := hP_le (Nat.le_succ_of_le hij.le)
      dsimp only [q]
      rw [sub_mul, mul_sub, mul_sub,
        h1'.mul_eq_right (hPp j.val) (hPp i.val),
        h2'.mul_eq_right (hPp (j.val + 1)) (hPp i.val),
        h1.mul_eq_right (hPp j.val) (hPp (i.val + 1)),
        h2.mul_eq_right (hPp (j.val + 1)) (hPp (i.val + 1))]
      abel
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hqp j) (hqp i) (hlt j i h)
  have hq_sum : ∑ j : Fin K, q j = 1 := by
    rw [show (∑ j : Fin K, q j) = ∑ k ∈ Finset.range K, (P k - P (k + 1)) from
      Fin.sum_univ_eq_sum_range (fun k ↦ P k - P (k + 1)) K]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (P k - P (k + 1)) = P 0 - P n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    rw [htel K, hPK, sub_zero]; simp [P]
  let s : M := ∑ j : Fin K, (((j.val : ℝ) / K : ℝ) : ℂ) • q j
  have hs_abel : s = (((1 / K : ℝ) : ℂ) •
      ∑ k ∈ Finset.Ico 1 K, spectralProjGt z hz ((k : ℝ) * 1 / K)) := by
    have hcoeff : ∀ k : ℕ, (((k : ℝ) / K : ℝ) : ℂ) = (((1 / K : ℝ) : ℂ) * (k : ℂ)) :=
      fun k ↦ by push_cast; ring
    have h1 : s = (((1 / K : ℝ) : ℂ) • ∑ k ∈ Finset.range K, (k : ℂ) • (P k - P (k + 1))) := by
      dsimp only [s, q]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) / K : ℝ) : ℂ) • (P k - P (k + 1))) K,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k, mul_smul]
    have htel2 : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (k : ℂ) • (P k - P (k + 1)) =
          (∑ k ∈ Finset.Ico 1 n, P k) - ((n - 1 : ℕ) : ℂ) • P n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [Finset.sum_range_succ, ih]
          have hico : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : (n + 1) ∉ Finset.Ico 1 (n + 1) := by simp
          rw [hico, Finset.sum_insert hnot]
          simp only [Nat.add_sub_cancel, smul_sub]
          have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
          rw [hcast, add_smul, one_smul]; abel
    rw [h1, htel2 K, hPK, smul_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [P, hk0]
  obtain ⟨hlo, hhi⟩ := spectral_sandwich hz one_pos (by simpa using hz1) hK
  have hsz : s ≤ z := by rwa [hs_abel]
  have hzs : z - s ≤ ((1 / K : ℝ) : ℂ) • (1 : M) := by
    have hsplit : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
    rw [hsplit, Finset.sum_insert h0_not, smul_add, ← hs_abel] at hhi
    have hp0_le : (((1 / K : ℝ) : ℂ) • spectralProjGt z hz ((0 : ℕ) * 1 / K)) ≤
        ((1 / K : ℝ) : ℂ) • (1 : M) :=
      smul_le_smul_of_le (by positivity)
        (isStarProjection_le_one (isStarProjection_spectralProjGt z hz _))
    exact sub_le_iff_le_add.mpr (hhi.trans (add_le_add_left hp0_le s))
  have hqs : ∀ j : Fin K, q j * s = (((j.val : ℝ) / K : ℝ) : ℂ) • q j := fun j ↦ by
    dsimp only [s]
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [mul_smul_comm, (hqp j).isIdempotentElem.eq]
    · intro k _ hkj; rw [mul_smul_comm, hqo j k hkj.symm, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hconj : ∀ j : Fin K, ∀ x : M, star (q j) * x * q j = q j * x * q j := fun j x ↦ by
    rw [(hqp j).isSelfAdjoint.star_eq]
  have hqsq : ∀ j : Fin K, q j * s * q j = (((j.val : ℝ) / K : ℝ) : ℂ) • q j := fun j ↦ by
    rw [hqs j, smul_mul_assoc, (hqp j).isIdempotentElem.eq]
  have hqzq : ∀ j : Fin K, q j * z * q j = q j * z := fun j ↦ by
    rw [mul_assoc, (hqc j).mul_comm z, ← mul_assoc, (hqp j).isIdempotentElem.eq]
  refine ⟨q, hqc, hqo, hq_sum, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h1 := star_left_conjugate_nonneg (sub_nonneg.mpr hsz) (q j)
    have h2 : star (q j) * (z - s) * q j = q j * z * q j - q j * s * q j := by
      rw [(hqp j).isSelfAdjoint.star_eq]; noncomm_ring
    rw [h2, hqsq j, hqzq j] at h1
    exact sub_nonneg.mp h1
  · have h1 := star_left_conjugate_nonneg (sub_nonneg.mpr (sub_le_iff_le_add.mp hzs)) (q j)
    have h2 : star (q j) * (((1 / K : ℝ) : ℂ) • (1 : M) + s - z) * q j =
        q j * (((1 / K : ℝ) : ℂ) • (1 : M)) * q j + q j * s * q j - q j * z * q j := by
      rw [(hqp j).isSelfAdjoint.star_eq]; noncomm_ring
    have h3 : q j * (((1 / K : ℝ) : ℂ) • (1 : M)) * q j = ((1 / K : ℝ) : ℂ) • q j := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, (hqp j).isIdempotentElem.eq]
    rw [h2, h3, hqsq j, hqzq j] at h1
    have hcoeff : (((j.val : ℝ) / K : ℝ) : ℂ) + ((1 / K : ℝ) : ℂ) =
        ((((j.val + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) := by
      push_cast; ring
    have hsum : (((j.val : ℝ) / K : ℝ) : ℂ) • q j + ((1 / K : ℝ) : ℂ) • q j =
        ((((j.val + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) • q j := by
      rw [← add_smul, hcoeff]
    rw [add_comm (((1 / K : ℝ) : ℂ) • q j), hsum] at h1
    exact sub_nonneg.mp h1

/-- Ordered product of a finite sequence of elements in `M`. -/
def centralProd {M : VonNeumannAlgebra H} : {L : ℕ} → (Fin L → M) → M
  | 0, _ => 1
  | _ + 1, x => x 0 * centralProd (fun i ↦ x i.succ)

lemma centralProd_isCentralStarProjection : ∀ {L : ℕ} (x : Fin L → M),
    (∀ l, StarProjection.IsCentralStarProjection (x l)) →
    StarProjection.IsCentralStarProjection (centralProd x)
  | 0, _, _ => isCentralStarProjection_iff.mpr ⟨.one M, isCentral_one M⟩
  | _ + 1, x, hx =>
    isCentralStarProjection_mul' (hx 0)
      (centralProd_isCentralStarProjection (fun i ↦ x i.succ) fun i ↦ hx i.succ)

lemma centralProd_mul_eq_self : ∀ {L : ℕ} (x : Fin L → M),
    (∀ l, StarProjection.IsCentralStarProjection (x l)) →
    ∀ l : Fin L, centralProd x * x l = centralProd x
  | 0, _, _, l => Fin.elim0 l
  | _ + 1, x, hx, l => by
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · dsimp only [centralProd]
      rw [mul_assoc, ← (centralProd_isCentralStarProjection _ fun j ↦ hx j.succ).mul_comm (x 0),
        ← mul_assoc, (hx 0).isStarProjection.isIdempotentElem.eq]
    · dsimp only [centralProd]
      rw [mul_assoc, centralProd_mul_eq_self (fun j ↦ x j.succ) (fun j ↦ hx j.succ) i]

lemma centralProd_mul_zero_of_ne : ∀ {L : ℕ} (x y : Fin L → M),
    (∀ l, StarProjection.IsCentralStarProjection (x l)) →
    (∀ l, StarProjection.IsCentralStarProjection (y l)) →
    (∃ l₀ : Fin L, x l₀ * y l₀ = 0) →
    centralProd x * centralProd y = 0
  | 0, _, _, _, _, ⟨l₀, _⟩ => Fin.elim0 l₀
  | _ + 1, x, y, hx, hy, ⟨l₀, hl₀⟩ => by
    dsimp only [centralProd]
    have hcomm : centralProd (fun i ↦ x i.succ) * y 0 = y 0 * centralProd (fun i ↦ x i.succ) :=
      ((centralProd_isCentralStarProjection _ fun j ↦ hx j.succ).mul_comm (y 0)).symm
    have hmul : (x 0 * centralProd (fun i ↦ x i.succ)) *
        (y 0 * centralProd (fun i ↦ y i.succ)) =
        (x 0 * y 0) * (centralProd (fun i ↦ x i.succ) * centralProd (fun i ↦ y i.succ)) := by
      calc (x 0 * centralProd (fun i ↦ x i.succ)) * (y 0 * centralProd (fun i ↦ y i.succ))
          = x 0 * (centralProd (fun i ↦ x i.succ) * y 0) * centralProd (fun i ↦ y i.succ) := by
              simp only [mul_assoc]
        _ = x 0 * (y 0 * centralProd (fun i ↦ x i.succ)) * centralProd (fun i ↦ y i.succ) := by
              rw [hcomm]
        _ = (x 0 * y 0) * (centralProd (fun i ↦ x i.succ) * centralProd (fun i ↦ y i.succ)) := by
              simp only [mul_assoc]
    rw [hmul]
    refine Fin.cases (fun h0 ↦ by rw [h0, zero_mul]) (fun i hi ↦ ?_) l₀ hl₀
    rw [centralProd_mul_zero_of_ne (fun j ↦ x j.succ) (fun j ↦ y j.succ)
      (fun j ↦ hx j.succ) (fun j ↦ hy j.succ) ⟨i, hi⟩, mul_zero]

lemma sum_centralProd_eq_one : ∀ {L K : ℕ} (q : Fin L → Fin K → M),
    (∀ l, ∑ j : Fin K, q l j = 1) →
    ∑ f : Fin L → Fin K, centralProd (fun l ↦ q l (f l)) = 1
  | 0, K, q, _ => by
    have heq : (∑ f : Fin 0 → Fin K, centralProd (fun l ↦ q l (f l))) = (1 : M) := by
      simp [centralProd]
    exact heq
  | L + 1, K, q, hsum => by
    let eqv : (Fin (L + 1) → Fin K) ≃ Fin K × (Fin L → Fin K) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨a, g⟩ ↦ by ext <;> simp }
    have hrew : ∑ f : Fin (L + 1) → Fin K, centralProd (fun l ↦ q l (f l)) =
        ∑ p : Fin K × (Fin L → Fin K), q 0 p.1 * centralProd (fun i ↦ q i.succ (p.2 i)) := by
      rw [← Equiv.sum_comp eqv.symm]
      refine Finset.sum_congr rfl fun ⟨a, g⟩ _ ↦ ?_
      change centralProd (fun l ↦ q l (Fin.cases a g l)) = _
      simp [centralProd]
    rw [hrew, Fintype.sum_prod_type]
    calc ∑ j : Fin K, ∑ g : Fin L → Fin K, q 0 j * centralProd (fun i ↦ q i.succ (g i))
        = ∑ j : Fin K, q 0 j * ∑ g : Fin L → Fin K, centralProd (fun i ↦ q i.succ (g i)) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin K, q 0 j * 1 := by
          rw [sum_centralProd_eq_one (fun i ↦ q i.succ) fun i ↦ hsum i.succ]
      _ = ∑ j : Fin K, q 0 j := by simp
      _ = 1 := hsum 0

/-- Refines `L` central partitions of unity into a single common central partition indexed by
`Fin L → Fin K`. -/
theorem exists_central_product_partition {L K : ℕ} (q : Fin L → Fin K → M)
    (hqc : ∀ l j, StarProjection.IsCentralStarProjection (q l j))
    (hqo : ∀ l i j, i ≠ j → q l i * q l j = 0)
    (hqs : ∀ l, ∑ j : Fin K, q l j = 1) :
    ∃ w : (Fin L → Fin K) → M,
      (∀ f, StarProjection.IsCentralStarProjection (w f)) ∧
      (∀ f g, f ≠ g → w f * w g = 0) ∧
      (∑ f : Fin L → Fin K, w f = 1) ∧
      (∀ f l, w f * q l (f l) = w f) := by
  refine ⟨fun f ↦ centralProd (fun l ↦ q l (f l)),
    fun f ↦ centralProd_isCentralStarProjection _ fun l ↦ hqc l (f l),
    fun f g hne ↦ ?_, sum_centralProd_eq_one q hqs,
    fun f l ↦ centralProd_mul_eq_self _ (fun l' ↦ hqc l' (f l')) l⟩
  have hne' : ∃ l₀, f l₀ ≠ g l₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨l₀, hl₀⟩ := hne'
  exact centralProd_mul_zero_of_ne _ _ (fun l ↦ hqc l (f l)) (fun l ↦ hqc l (g l))
    ⟨l₀, hqo l₀ (f l₀) (g l₀) hl₀⟩

private lemma centerTrace_le_of_projLe {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {a b : M} (ha : IsStarProjection a) (hb : IsStarProjection b)
    (hle : StarProjection.ProjLe a b) :
    centerTrace hτ hfaith hτ_ul a ≤ centerTrace hτ hfaith hτ_ul b :=
  sub_nonneg.mp (by
    rw [← map_sub]
    exact (centerTrace hτ hfaith hτ_ul).map_nonneg
      (projLe_isStarProjection_sub hb ha hle).nonneg)

private lemma centerTrace_proj_nonneg {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {a : M} (ha : IsStarProjection a) : 0 ≤ centerTrace hτ hfaith hτ_ul a :=
  (centerTrace hτ hfaith hτ_ul).map_nonneg ha.nonneg

/-- Carves `m` pairwise orthogonal subprojections `p t ≤ e`, each equivalent to `g₀` via `v t`,
whenever `centerTrace e ≥ (m / K) • w` and `centerTrace g₀ = (1 / K) • w`. -/
theorem carve_equiv_subprojs_of_centerTrace_ge {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {w g₀ e : M} (hw : StarProjection.IsCentralStarProjection w)
    (hg₀ : IsStarProjection g₀) (hwg₀ : w * g₀ = g₀)
    (he : IsStarProjection e) (hwe : w * e = e)
    {K : ℕ} (hK : 0 < K)
    (hg₀_ct : centerTrace hτ hfaith hτ_ul g₀ = ((1 / (K : ℝ) : ℝ) : ℂ) • w) :
    ∀ m : ℕ, (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) • w ≤ centerTrace hτ hfaith hτ_ul e →
    ∃ (p v : Fin m → M),
      (∀ t, IsStarProjection (p t)) ∧
      (∀ t, StarProjection.ProjLe (p t) e) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → p t₁ * p t₂ = 0) ∧
      (∀ t, star (v t) * v t = g₀ ∧ v t * star (v t) = p t ∧
        v t * g₀ = v t ∧ p t * v t = v t) ∧
      centerTrace hτ hfaith hτ_ul (e - ∑ t : Fin m, p t) =
        centerTrace hτ hfaith hτ_ul e - (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) • w := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      fun t₁ ↦ Fin.elim0 t₁, fun t ↦ Fin.elim0 t, ?_⟩
    simp
  | succ m ih =>
    have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hm_le : (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) • w ≤ centerTrace hτ hfaith hτ_ul e := by
      have hw_nn : 0 ≤ w := hw.isStarProjection.nonneg
      have hdiff : (((((m + 1 : ℕ) : ℝ) / (K : ℝ) - (m : ℝ) / (K : ℝ)) : ℝ) : ℂ) • w =
          ((1 / (K : ℝ) : ℝ) : ℂ) • w := by
        congr 1; push_cast; ring
      have h1 : (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) • w ≤
          ((((m + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • w := by
        refine sub_nonneg.mp ?_
        rw [← sub_smul]
        have hpos : (0 : ℂ) ≤ ((1 / (K : ℝ) : ℝ) : ℂ) :=
          (by rw [Complex.le_def]; exact ⟨one_div_nonneg.mpr hK_real.le, rfl⟩)
        calc 0 ≤ ((1 / (K : ℝ) : ℝ) : ℂ) • w := smul_nonneg hpos hw_nn
          _ = (((((m + 1 : ℕ) : ℝ) / (K : ℝ) - (m : ℝ) / (K : ℝ)) : ℝ) : ℂ) • w := by
              rw [← hdiff]
          _ = (((((m + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) -
                (((m : ℝ) / (K : ℝ) : ℝ) : ℂ)) • w := by
              push_cast; rfl
      exact h1.trans hm
    obtain ⟨p, v, hp_proj, hp_le, hp_orth, hv_eq, hct_rem⟩ := ih hm_le
    let rem : M := e - ∑ t : Fin m, p t
    have hsum_proj : IsStarProjection (∑ t : Fin m, p t) :=
      isStarProjection_finset_sum Finset.univ p (fun t _ ↦ hp_proj t)
        (fun t₁ _ t₂ _ hne ↦ hp_orth t₁ t₂ hne)
    have hsum_le : StarProjection.ProjLe (∑ t : Fin m, p t) e := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ ↦ (hp_le t).mul_eq
    have hrem_proj : IsStarProjection rem := projLe_isStarProjection_sub he hsum_proj hsum_le
    have hrem_le : StarProjection.ProjLe rem e := by
      rw [StarProjection.projLe_iff]; dsimp only [rem]
      rw [sub_mul, he.isIdempotentElem.eq, hsum_le.mul_eq]
    have hw_rem : w * rem = rem := by
      dsimp only [rem]
      calc w * (e - ∑ t : Fin m, p t) = w * e - w * ∑ t : Fin m, p t := mul_sub _ _ _
        _ = e - ∑ t : Fin m, w * (p t * e) := by
            rw [hwe, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [(hp_le t).mul_eq]
        _ = e - ∑ t : Fin m, p t := by
            congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← mul_assoc, ← hw.mul_comm (p t), mul_assoc, hwe, (hp_le t).mul_eq]
    have hct_le : centerTrace hτ hfaith hτ_ul (w * g₀) ≤ centerTrace hτ hfaith hτ_ul (w * rem) := by
      rw [hwg₀, hw_rem, hg₀_ct, hct_rem]
      refine sub_nonneg.mp ?_
      have h1 : centerTrace hτ hfaith hτ_ul e - (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) • w -
          ((1 / (K : ℝ) : ℝ) : ℂ) • w =
          centerTrace hτ hfaith hτ_ul e - ((((m + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • w := by
        have hadd : (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) + ((1 / (K : ℝ) : ℝ) : ℂ) =
            ((((m + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [sub_sub, ← add_smul, hadd]
      rw [h1]
      exact sub_nonneg.mpr hm
    have hsub := murrayVonNeumannSubequiv_of_centerTrace_le hτ hfaith hτ_ul hw hg₀ hrem_proj hct_le
    rw [hwg₀, hw_rem] at hsub
    obtain ⟨q', hq'p, hq'le, u, hu_star, hu_mul⟩ :=
      StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    let v_new := q' * u * g₀
    have hv_new_props :=
      StarProjection.normalized_partialIsometry_of_star_mul hg₀ hq'p hu_star hu_mul
    have hq'_orth : ∀ t : Fin m, q' * p t = 0 := fun t ↦ by
      have hpt_rem : p t * rem = 0 := by
        dsimp only [rem]
        rw [mul_sub, (hp_le t).mul_eq, Finset.mul_sum, Finset.sum_eq_single t]
        · rw [(hp_proj t).isIdempotentElem.eq, sub_self]
        · intro t' _ ht'; exact hp_orth t t' ht'.symm
        · intro ht; exact absurd (Finset.mem_univ t) ht
      have hrem_pt : rem * p t = 0 :=
        StarProjection.mul_eq_zero_symm_of_isStarProjection (hp_proj t) hrem_proj hpt_rem
      calc q' * p t = (q' * rem) * p t := by rw [hq'le.mul_eq]
        _ = q' * (rem * p t) := mul_assoc _ _ _
        _ = 0 := by rw [hrem_pt, mul_zero]
    let p' : Fin (m + 1) → M := Fin.snoc p q'
    let v' : Fin (m + 1) → M := Fin.snoc v v_new
    refine ⟨p', v', ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.lastCases (by simpa [p'] using hq'p) (fun t ↦ by simpa [p'] using hp_proj t)
    · exact Fin.lastCases (by simpa [p'] using hq'le.trans hrem_le)
        (fun t ↦ by simpa [p'] using hp_le t)
    · refine Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun t _ ↦ ?_)
        (fun t₁ ↦ Fin.lastCases (fun _ ↦ ?_) (fun t₂ h ↦ ?_))
      · simp only [p', Fin.snoc_last, Fin.snoc_castSucc]; exact hq'_orth t
      · simp only [p', Fin.snoc_last, Fin.snoc_castSucc]
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection hq'p (hp_proj t₁) (hq'_orth t₁)
      · simp only [p', Fin.snoc_castSucc]
        exact hp_orth t₁ t₂ (fun heq ↦ h (congrArg Fin.castSucc heq))
    · refine Fin.lastCases ?_ (fun t ↦ ?_)
      · simp only [p', v', Fin.snoc_last]
        exact ⟨hv_new_props.1, hv_new_props.2.1, hv_new_props.2.2.2.1, hv_new_props.2.2.1⟩
      · simp only [p', v', Fin.snoc_castSucc]; exact hv_eq t
    · have hsum_snoc : ∑ t : Fin (m + 1), p' t = (∑ t : Fin m, p t) + q' := by
        rw [Fin.sum_univ_castSucc]
        simp [p']
      have hct_q' : centerTrace hτ hfaith hτ_ul q' = ((1 / (K : ℝ) : ℝ) : ℂ) • w := by
        calc centerTrace hτ hfaith hτ_ul q'
            = centerTrace hτ hfaith hτ_ul (v_new * star v_new) := by rw [hv_new_props.2.1]
          _ = centerTrace hτ hfaith hτ_ul (star v_new * v_new) :=
              centerTrace_mul_comm hτ hfaith hτ_ul _ _
          _ = centerTrace hτ hfaith hτ_ul g₀ := by rw [hv_new_props.1]
          _ = ((1 / (K : ℝ) : ℝ) : ℂ) • w := hg₀_ct
      have hdiff_eq : e - ∑ t : Fin (m + 1), p' t = (e - ∑ t : Fin m, p t) - q' := by
        rw [hsum_snoc]; abel
      rw [hdiff_eq, map_sub, hct_rem, hct_q']
      have hadd : (((m : ℝ) / (K : ℝ) : ℝ) : ℂ) + ((1 / (K : ℝ) : ℝ) : ℂ) =
          ((((m + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [sub_sub, ← add_smul, hadd]

lemma mul_le_mul_of_isCentralStarProjection {w a b : M}
    (hw : StarProjection.IsCentralStarProjection w) (hab : a ≤ b) : w * a ≤ w * b := by
  refine sub_nonneg.mp ?_
  rw [← mul_sub]
  have hconj : w * (b - a) = star w * (b - a) * w := by
    rw [hw.isStarProjection.isSelfAdjoint.star_eq, mul_assoc, hw.mul_comm (b - a),
      ← mul_assoc, hw.isStarProjection.isIdempotentElem.eq]
  rw [hconj]
  exact star_left_conjugate_nonneg (sub_nonneg.mpr hab) w

end TracialSlice

section MatrixBundle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

lemma sum_mul_unit_eq {L' : ℕ} {k' : Fin L' → ℕ}
    {e' : (l' : Fin L') → Fin (k' l') → Fin (k' l') → M}
    (he'_mul : ∀ l' r' s' t' w', e' l' r' s' * e' l' t' w' = if s' = t' then e' l' r' w' else 0)
    (he'_orth : ∀ l'₁ l'₂, l'₁ ≠ l'₂ → ∀ r' s' t' w', e' l'₁ r' s' * e' l'₂ t' w' = 0)
    {g₀ : M} (hg₀ : ∑ l' : Fin L', ∑ r' : Fin (k' l'), e' l' r' r' = g₀)
    (l' : Fin L') (r' s' : Fin (k' l')) :
    g₀ * e' l' r' s' = e' l' r' s' ∧ e' l' r' s' * g₀ = e' l' r' s' := by
  refine ⟨?_, ?_⟩
  · rw [← hg₀, Finset.sum_mul, Finset.sum_eq_single l']
    · rw [Finset.sum_mul, Finset.sum_eq_single r']
      · rw [he'_mul]; simp
      · intro t _ ht; rw [he'_mul]; simp [ht]
      · intro hr; exact absurd (Finset.mem_univ r') hr
    · intro l'₁ _ hl₁
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun t _ ↦ he'_orth l'₁ l' hl₁ _ _ _ _
    · intro hl; exact absurd (Finset.mem_univ l') hl
  · rw [← hg₀, Finset.mul_sum, Finset.sum_eq_single l']
    · rw [Finset.mul_sum, Finset.sum_eq_single s']
      · rw [he'_mul]; simp
      · intro t _ ht; rw [he'_mul]; simp [ht.symm]
      · intro hs; exact absurd (Finset.mem_univ s') hs
    · intro l'₂ _ hl₂
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun t _ ↦ he'_orth l' l'₂ hl₂.symm _ _ _ _
    · intro hl; exact absurd (Finset.mem_univ l') hl

/-- Matrix bundle packaging a base matrix-sum partition `e` with central slices `w`, carved partial
isometries `v` into corner projections `g₀`, and inner matrix-unit partitions `e'` under `g₀`. -/
structure MatrixBundle (M : VonNeumannAlgebra H) where
  /-- Number of base matrix blocks. -/ L : ℕ
  /-- Size of each base matrix block. -/ k : Fin L → ℕ
  /-- Base matrix units in `M`. -/ e : (l : Fin L) → Fin (k l) → Fin (k l) → M
  hk : ∀ l, 0 < k l
  he_star : ∀ l r s, star (e l r s) = e l s r
  he_mul : ∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0
  he_orth : ∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0
  he_sum : ∑ l : Fin L, ∑ r : Fin (k l), e l r r = 1
  /-- Finite index type of central slices. -/ ι : Type*
  [fintypeι : Fintype ι]
  [decEqι : DecidableEq ι]
  /-- Central orthogonal projections partitioning `1`. -/ w : ι → M
  hw_cent : ∀ f, StarProjection.IsCentralStarProjection (w f)
  hw_orth : ∀ f g, f ≠ g → w f * w g = 0
  hw_sum : ∑ f : ι, w f = 1
  /-- Corner projection in slice `w f`. -/ g₀ : ι → M
  hg₀_p : ∀ f, IsStarProjection (g₀ f)
  hwg₀ : ∀ f, w f * g₀ f = g₀ f
  /-- Multiplicity of carved copies of `g₀ f` in each base block. -/ m : ι → Fin L → ℕ
  hm_pos : ∀ f, ∃ l : Fin L, 0 < m f l
  /-- Carved orthogonal subprojections under `w f * e l 0 0`. -/
  p : (f : ι) → (l : Fin L) → Fin (m f l) → M
  /-- Partial isometries implementing `g₀ f ∼ p f l t`. -/
  v : (f : ι) → (l : Fin L) → Fin (m f l) → M
  hp_p : ∀ f l t, IsStarProjection (p f l t)
  hp_le : ∀ f l t,
    StarProjection.ProjLe (p f l t) (w f * e l ⟨0, hk l⟩ ⟨0, hk l⟩)
  hp_orth : ∀ f l t₁ t₂, t₁ ≠ t₂ → p f l t₁ * p f l t₂ = 0
  hv : ∀ f l t, star (v f l t) * v f l t = g₀ f ∧ v f l t * star (v f l t) = p f l t ∧
    v f l t * g₀ f = v f l t ∧ p f l t * v f l t = v f l t
  /-- Number of inner matrix blocks in slice `f`. -/ L' : ι → ℕ
  /-- Size of inner matrix blocks in slice `f`. -/ k' : (f : ι) → Fin (L' f) → ℕ
  /-- Inner matrix units under `g₀ f`. -/
  e' : (f : ι) → (l' : Fin (L' f)) → Fin (k' f l') → Fin (k' f l') → M
  hk' : ∀ f l', 0 < k' f l'
  he'_star : ∀ f l' r' s', star (e' f l' r' s') = e' f l' s' r'
  he'_mul : ∀ f l' r' s' t' w',
    e' f l' r' s' * e' f l' t' w' = if s' = t' then e' f l' r' w' else 0
  he'_orth : ∀ f l'₁ l'₂, l'₁ ≠ l'₂ → ∀ r' s' t' w', e' f l'₁ r' s' * e' f l'₂ t' w' = 0
  he'_sum : ∀ f, ∑ l' : Fin (L' f), ∑ r' : Fin (k' f l'), e' f l' r' r' = g₀ f

attribute [instance] MatrixBundle.fintypeι MatrixBundle.decEqι

namespace MatrixBundle

/-- Canonical minimal diagonal projection `e l 0 0` in block `l`. -/
def e0 (D : MatrixBundle M) (l : Fin D.L) : M :=
  D.e l ⟨0, D.hk l⟩ ⟨0, D.hk l⟩

lemma he0_proj (D : MatrixBundle M) (l : Fin D.L) : IsStarProjection (D.e0 l) :=
  ⟨by rw [IsIdempotentElem, e0, D.he_mul]; simp, D.he_star l _ _⟩

/-- Remainder projection in `w f * e0 l` after removing all carved `p f l t`. -/
def rem (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) : M :=
  D.w f * D.e0 l - ∑ t : Fin (D.m f l), D.p f l t

lemma hwe0_proj (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) :
    IsStarProjection (D.w f * D.e0 l) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    calc (D.w f * D.e0 l) * (D.w f * D.e0 l)
        = D.w f * ((D.e0 l * D.w f) * D.e0 l) := by simp only [mul_assoc]
      _ = D.w f * ((D.w f * D.e0 l) * D.e0 l) := by rw [(D.hw_cent f).mul_comm (D.e0 l)]
      _ = (D.w f * D.w f) * (D.e0 l * D.e0 l) := by simp only [mul_assoc]
      _ = D.w f * D.e0 l := by
          rw [(D.hw_cent f).isStarProjection.isIdempotentElem.eq,
            (D.he0_proj l).isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, (D.hw_cent f).isStarProjection.isSelfAdjoint.star_eq,
      (D.he0_proj l).isSelfAdjoint.star_eq, (D.hw_cent f).mul_comm]

lemma rem_isStarProjection (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) :
    IsStarProjection (D.rem f l) := by
  refine projLe_isStarProjection_sub (D.hwe0_proj f l) ?_ ?_
  · exact isStarProjection_finset_sum Finset.univ (fun t ↦ D.p f l t)
      (fun t _ ↦ D.hp_p f l t) (fun t₁ _ t₂ _ ht ↦ D.hp_orth f l t₁ t₂ ht)
  · rw [StarProjection.projLe_iff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ (D.hp_le f l t).mul_eq

lemma e0_mul_p (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) (t : Fin (D.m f l)) :
    D.e0 l * D.p f l t = D.p f l t ∧ D.p f l t * D.e0 l = D.p f l t := by
  have hle : StarProjection.ProjLe (D.p f l t) (D.e0 l) := by
    rw [StarProjection.projLe_iff]
    have hwe : D.p f l t * (D.w f * D.e0 l) = D.p f l t := (D.hp_le f l t).mul_eq
    calc D.p f l t * D.e0 l
        = (D.p f l t * (D.w f * D.e0 l)) * D.e0 l := by rw [hwe]
      _ = D.p f l t * (D.w f * (D.e0 l * D.e0 l)) := by simp only [mul_assoc]
      _ = D.p f l t * (D.w f * D.e0 l) := by rw [(D.he0_proj l).isIdempotentElem.eq]
      _ = D.p f l t := hwe
  exact ⟨hle.mul_eq_right (D.hp_p f l t) (D.he0_proj l), hle.mul_eq⟩

lemma w_mul_p (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) (t : Fin (D.m f l)) :
    D.w f * D.p f l t = D.p f l t := by
  have hwe : (D.w f * D.e0 l) * D.p f l t = D.p f l t :=
    (D.hp_le f l t).mul_eq_right (D.hp_p f l t) (D.hwe0_proj f l)
  calc D.w f * D.p f l t
      = D.w f * ((D.w f * D.e0 l) * D.p f l t) := by rw [hwe]
    _ = ((D.w f * D.w f) * D.e0 l) * D.p f l t := by simp only [mul_assoc]
    _ = (D.w f * D.e0 l) * D.p f l t := by
          rw [(D.hw_cent f).isStarProjection.isIdempotentElem.eq]
    _ = D.p f l t := hwe

lemma w_mul_rem (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) :
    D.w f * D.rem f l = D.rem f l := by
  dsimp only [rem]
  rw [mul_sub, ← mul_assoc, (D.hw_cent f).isStarProjection.isIdempotentElem.eq, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ D.w_mul_p f l t

lemma e0_mul_rem (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) :
    D.e0 l * D.rem f l = D.rem f l ∧ D.rem f l * D.e0 l = D.rem f l := by
  have hle : StarProjection.ProjLe (D.rem f l) (D.e0 l) := by
    rw [StarProjection.projLe_iff]; dsimp only [rem]
    rw [sub_mul, mul_assoc, (D.he0_proj l).isIdempotentElem.eq, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ (D.e0_mul_p f l t).2
  exact ⟨hle.mul_eq_right (D.rem_isStarProjection f l) (D.he0_proj l), hle.mul_eq⟩

lemma p_mul_rem (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) (t : Fin (D.m f l)) :
    D.p f l t * D.rem f l = 0 ∧ D.rem f l * D.p f l t = 0 := by
  have hpr : D.p f l t * D.rem f l = 0 := by
    dsimp only [rem]
    have hwe : D.p f l t * (D.w f * D.e0 l) = D.p f l t := (D.hp_le f l t).mul_eq
    rw [mul_sub, hwe, Finset.mul_sum, Finset.sum_eq_single t]
    · rw [(D.hp_p f l t).isIdempotentElem.eq, sub_self]
    · intro t' _ ht'; exact D.hp_orth f l t t' ht'.symm
    · intro ht; exact absurd (Finset.mem_univ t) ht
  exact ⟨hpr, StarProjection.mul_eq_zero_symm_of_isStarProjection
    (D.hp_p f l t) (D.rem_isStarProjection f l) hpr⟩

/-- Index type for copies of `g₀ f` carved across base blocks. -/
abbrev I (D : MatrixBundle M) (f : D.ι) : Type _ :=
  Σ l : Fin D.L, Fin (D.m f l) × Fin (D.k l)

theorem I_def (D : MatrixBundle M) (f : D.ι) :
  D.I f = (Σ l : Fin D.L, Fin (D.m f l) × Fin (D.k l)) := rfl

lemma nonempty_I (D : MatrixBundle M) (f : D.ι) : Nonempty (D.I f) := by
  obtain ⟨l, hl⟩ := D.hm_pos f
  exact ⟨⟨l, ⟨0, hl⟩, ⟨0, D.hk l⟩⟩⟩

/-- Partial isometry mapping `g₀ f` onto the `(l, t, r)`-th carved copy. -/
def u (D : MatrixBundle M) (f : D.ι) (i : D.I f) : M :=
  D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * D.v f i.1 i.2.1

theorem u_def (D : MatrixBundle M) (f : D.ι) (i : D.I f) :
  D.u f i = D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * D.v f i.1 i.2.1 := rfl

lemma u_mul_props (D : MatrixBundle M) (f : D.ι) (i : D.I f) :
    D.w f * D.u f i = D.u f i ∧ star (D.u f i) * D.w f = star (D.u f i) ∧
    D.u f i * D.g₀ f = D.u f i ∧ D.g₀ f * star (D.u f i) = star (D.u f i) := by
  have hwu : D.w f * D.u f i = D.u f i := by
    dsimp only [u]
    have hcw : D.w f * D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ =
        D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * D.w f :=
      ((D.hw_cent f).mul_comm (D.e i.1 i.2.2 ⟨0, D.hk i.1⟩)).symm
    calc D.w f * (D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * D.v f i.1 i.2.1)
        = D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * (D.w f * (D.p f i.1 i.2.1 * D.v f i.1 i.2.1)) := by
            rw [(D.hv f i.1 i.2.1).2.2.2, ← mul_assoc, hcw, mul_assoc]
      _ = D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * ((D.w f * D.p f i.1 i.2.1) * D.v f i.1 i.2.1) := by
            rw [mul_assoc (D.w f)]
      _ = D.e i.1 i.2.2 ⟨0, D.hk i.1⟩ * D.v f i.1 i.2.1 := by
            rw [D.w_mul_p f i.1 i.2.1, (D.hv f i.1 i.2.1).2.2.2]
  have huw : star (D.u f i) * D.w f = star (D.u f i) := by
    have h := congrArg star hwu
    rwa [star_mul, (D.hw_cent f).isStarProjection.isSelfAdjoint.star_eq] at h
  have hug : D.u f i * D.g₀ f = D.u f i := by
    dsimp only [u]; rw [mul_assoc, (D.hv f i.1 i.2.1).2.2.1]
  have hgu : D.g₀ f * star (D.u f i) = star (D.u f i) := by
    have h := congrArg star hug
    rwa [star_mul, (D.hg₀_p f).isSelfAdjoint.star_eq] at h
  exact ⟨hwu, huw, hug, hgu⟩

lemma star_u_mul_u (D : MatrixBundle M) (f : D.ι) (i₁ i₂ : D.I f) :
    star (D.u f i₁) * D.u f i₂ = if i₁ = i₂ then D.g₀ f else 0 := by
  rcases i₁ with ⟨l₁, t₁, r₁⟩; rcases i₂ with ⟨l₂, t₂, r₂⟩
  dsimp only [u]
  rw [star_mul, D.he_star]
  by_cases hl : l₁ = l₂
  · subst hl
    have hmul : (star (D.v f l₁ t₁) * D.e l₁ ⟨0, D.hk l₁⟩ r₁) *
        (D.e l₁ r₂ ⟨0, D.hk l₁⟩ * D.v f l₁ t₂) =
        star (D.v f l₁ t₁) * ((D.e l₁ ⟨0, D.hk l₁⟩ r₁ * D.e l₁ r₂ ⟨0, D.hk l₁⟩) *
          D.v f l₁ t₂) := by simp only [mul_assoc]
    rw [hmul, D.he_mul]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte]
      have hmid : star (D.v f l₁ t₁) * (D.e0 l₁ * D.v f l₁ t₂) =
          star (D.v f l₁ t₁) * (D.p f l₁ t₁ * D.p f l₁ t₂) * D.v f l₁ t₂ := by
        have hsv : star (D.v f l₁ t₁) * D.p f l₁ t₁ = star (D.v f l₁ t₁) := by
          have h := congrArg star (D.hv f l₁ t₁).2.2.2
          rwa [star_mul, (D.hp_p f l₁ t₁).isSelfAdjoint.star_eq] at h
        calc star (D.v f l₁ t₁) * (D.e0 l₁ * D.v f l₁ t₂)
            = (star (D.v f l₁ t₁) * D.p f l₁ t₁) *
                (D.e0 l₁ * (D.p f l₁ t₂ * D.v f l₁ t₂)) := by
                rw [hsv, (D.hv f l₁ t₂).2.2.2]
          _ = star (D.v f l₁ t₁) * ((D.p f l₁ t₁ * D.e0 l₁) * D.p f l₁ t₂) *
                D.v f l₁ t₂ := by simp only [mul_assoc]
          _ = star (D.v f l₁ t₁) * (D.p f l₁ t₁ * D.p f l₁ t₂) * D.v f l₁ t₂ := by
                rw [(D.e0_mul_p f l₁ t₁).2]
      change star (D.v f l₁ t₁) * (D.e0 l₁ * D.v f l₁ t₂) = _
      rw [hmid]
      by_cases ht : t₁ = t₂
      · subst ht
        simp only [↓reduceIte, (D.hp_p f l₁ t₁).isIdempotentElem.eq, mul_assoc,
          (D.hv f l₁ t₁).2.2.2, (D.hv f l₁ t₁).1]
      · have hne : (⟨l₁, (t₁, r₁)⟩ : D.I f) ≠ ⟨l₁, (t₂, r₁)⟩ := by intro h; cases h; exact ht rfl
        rw [D.hp_orth f l₁ t₁ t₂ ht, mul_zero, zero_mul]
        simp [hne]
    · have hne : (⟨l₁, (t₁, r₁)⟩ : D.I f) ≠ ⟨l₁, (t₂, r₂)⟩ := by intro h; cases h; exact hr rfl
      simp [hr, hne]
  · have hne : (⟨l₁, (t₁, r₁)⟩ : D.I f) ≠ ⟨l₂, (t₂, r₂)⟩ := fun h ↦ hl (congrArg Sigma.fst h)
    calc (star (D.v f l₁ t₁) * D.e l₁ ⟨0, D.hk l₁⟩ r₁) *
          (D.e l₂ r₂ ⟨0, D.hk l₂⟩ * D.v f l₂ t₂)
        = star (D.v f l₁ t₁) * ((D.e l₁ ⟨0, D.hk l₁⟩ r₁ * D.e l₂ r₂ ⟨0, D.hk l₂⟩) *
            D.v f l₂ t₂) := by simp only [mul_assoc]
      _ = 0 := by rw [D.he_orth l₁ l₂ hl, zero_mul, mul_zero]
      _ = if (⟨l₁, (t₁, r₁)⟩ : D.I f) = ⟨l₂, (t₂, r₂)⟩ then D.g₀ f else 0 := by simp [hne]

lemma star_u_mul_rem (D : MatrixBundle M) (f₁ f₂ : D.ι) (i : D.I f₁) (l : Fin D.L)
    (r : Fin (D.k l)) :
    star (D.u f₁ i) * D.e l r ⟨0, D.hk l⟩ * D.rem f₂ l = 0 := by
  by_cases hf : f₁ = f₂
  · subst hf
    rcases i with ⟨l', t', r'⟩
    dsimp only [u]
    rw [star_mul, D.he_star]
    by_cases hl : l' = l
    · subst hl
      have h1 : (star (D.v f₁ l' t') * D.e l' ⟨0, D.hk l'⟩ r') * D.e l' r ⟨0, D.hk l'⟩ *
          D.rem f₁ l' =
          star (D.v f₁ l' t') * (D.e l' ⟨0, D.hk l'⟩ r' * D.e l' r ⟨0, D.hk l'⟩) *
            D.rem f₁ l' := by simp only [mul_assoc]
      rw [h1, D.he_mul]
      split_ifs with hr
      · change (star (D.v f₁ l' t') * D.e0 l') * D.rem f₁ l' = 0
        have hsv : star (D.v f₁ l' t') * D.p f₁ l' t' = star (D.v f₁ l' t') := by
          have h := congrArg star (D.hv f₁ l' t').2.2.2
          rwa [star_mul, (D.hp_p f₁ l' t').isSelfAdjoint.star_eq] at h
        rw [mul_assoc, (D.e0_mul_rem f₁ l').1, ← hsv, mul_assoc, (D.p_mul_rem f₁ l' t').1,
          mul_zero]
      · rw [mul_zero, zero_mul]
    · calc (star (D.v f₁ l' t') * D.e l' ⟨0, D.hk l'⟩ r') * D.e l r ⟨0, D.hk l⟩ * D.rem f₁ l
          = star (D.v f₁ l' t') * ((D.e l' ⟨0, D.hk l'⟩ r' * D.e l r ⟨0, D.hk l⟩) *
              D.rem f₁ l) := by simp only [mul_assoc]
        _ = 0 := by rw [D.he_orth l' l hl, zero_mul, mul_zero]
  · have hcw : D.w f₁ * D.e l r ⟨0, D.hk l⟩ = D.e l r ⟨0, D.hk l⟩ * D.w f₁ :=
      ((D.hw_cent f₁).mul_comm (D.e l r ⟨0, D.hk l⟩)).symm
    calc star (D.u f₁ i) * D.e l r ⟨0, D.hk l⟩ * D.rem f₂ l
        = (star (D.u f₁ i) * D.w f₁) * D.e l r ⟨0, D.hk l⟩ * (D.w f₂ * D.rem f₂ l) := by
            rw [(D.u_mul_props f₁ i).2.1, D.w_mul_rem f₂ l]
      _ = star (D.u f₁ i) * ((D.w f₁ * D.e l r ⟨0, D.hk l⟩) * D.w f₂) * D.rem f₂ l := by
            simp only [mul_assoc]
      _ = star (D.u f₁ i) * (D.e l r ⟨0, D.hk l⟩ * (D.w f₁ * D.w f₂)) * D.rem f₂ l := by
            rw [hcw]; simp only [mul_assoc]
      _ = 0 := by rw [D.hw_orth f₁ f₂ hf, mul_zero, mul_zero, zero_mul]

noncomputable instance decRemNe (D : MatrixBundle M) (fl : D.ι × Fin D.L) :
    Decidable (D.rem fl.1 fl.2 ≠ 0) :=
  Classical.propDecidable _

/-- Index type of matrix blocks (corner blocks plus nonzero remainder blocks). -/
abbrev Block (D : MatrixBundle M) : Type _ :=
  (Σ f : D.ι, Fin (D.L' f)) ⊕ { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 }

/-- Matrix dimension of a given block index `b : D.Block`. -/
def blockSize (D : MatrixBundle M) : D.Block → ℕ
  | Sum.inl ⟨f, l'⟩ => Fintype.card (D.I f) * D.k' f l'
  | Sum.inr ⟨⟨_, l⟩, _⟩ => D.k l

lemma blockSize_pos (D : MatrixBundle M) (b : D.Block) : 0 < D.blockSize b := by
  rcases b with ⟨f, l'⟩ | ⟨⟨f, l⟩, _⟩
  · have : Nonempty (D.I f) := D.nonempty_I f
    exact Nat.mul_pos Fintype.card_pos (D.hk' f l')
  · exact D.hk l

/-- Matrix units in `M` corresponding to a corner block `(f, l')`. -/
noncomputable def blockUnitInl (D : MatrixBundle M) (f : D.ι) (l' : Fin (D.L' f))
    (r s : Fin (Fintype.card (D.I f) * D.k' f l')) : M :=
  let eqI : Fin (Fintype.card (D.I f)) ≃ D.I f := (Fintype.equivFin (D.I f)).symm
  let eqP : Fin (Fintype.card (D.I f) * D.k' f l') ≃
      Fin (Fintype.card (D.I f)) × Fin (D.k' f l') := finProdFinEquiv.symm
  let p₁ := eqP r; let p₂ := eqP s
  D.u f (eqI p₁.1) * D.e' f l' p₁.2 p₂.2 * star (D.u f (eqI p₂.1))


theorem blockUnitInl_def (D : MatrixBundle M) (f : D.ι) (l' : Fin (D.L' f))
    (r s : Fin (Fintype.card (D.I f) * D.k' f l')) :
    D.blockUnitInl f l' r s = (
  let eqI : Fin (Fintype.card (D.I f)) ≃ D.I f := (Fintype.equivFin (D.I f)).symm
  let eqP : Fin (Fintype.card (D.I f) * D.k' f l') ≃
      Fin (Fintype.card (D.I f)) × Fin (D.k' f l') := finProdFinEquiv.symm
  let p₁ := eqP r; let p₂ := eqP s
  D.u f (eqI p₁.1) * D.e' f l' p₁.2 p₂.2 * star (D.u f (eqI p₂.1))) := rfl

/-- Matrix units in `M` corresponding to a remainder block `(f, l)`. -/
def blockUnitInr (D : MatrixBundle M) (f : D.ι) (l : Fin D.L)
    (r s : Fin (D.k l)) : M :=
  D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ s

theorem blockUnitInr_def (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) (r s : Fin (D.k l)) :
  D.blockUnitInr f l r s = D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ s := rfl

/-- Combined matrix unit family indexed by `b : D.Block`. -/
noncomputable def blockUnit (D : MatrixBundle M) (b : D.Block) :
    Fin (D.blockSize b) → Fin (D.blockSize b) → M :=
  match b with
  | Sum.inl ⟨f, l'⟩ => D.blockUnitInl f l'
  | Sum.inr ⟨⟨f, l⟩, _⟩ => D.blockUnitInr f l

@[simp] lemma blockUnit_inl (D : MatrixBundle M) (f : D.ι) (l' : Fin (D.L' f)) :
    D.blockUnit (Sum.inl ⟨f, l'⟩) = D.blockUnitInl f l' := rfl

@[simp] lemma blockUnit_inr (D : MatrixBundle M) (f : D.ι) (l : Fin D.L)
    (h : D.rem f l ≠ 0) :
    D.blockUnit (Sum.inr ⟨(f, l), h⟩) = D.blockUnitInr f l := rfl

private lemma blockUnitInl_star (D : MatrixBundle M) (f : D.ι) (l' : Fin (D.L' f))
    (r s : Fin (Fintype.card (D.I f) * D.k' f l')) :
    star (D.blockUnitInl f l' r s) = D.blockUnitInl f l' s r := by
  dsimp only [blockUnitInl]
  rw [star_mul, star_mul, star_star, D.he'_star, mul_assoc]

private lemma blockUnitInr_star (D : MatrixBundle M) (f : D.ι) (l : Fin D.L)
    (r s : Fin (D.k l)) :
    star (D.blockUnitInr f l r s) = D.blockUnitInr f l s r := by
  dsimp only [blockUnitInr]
  rw [star_mul, star_mul, D.he_star, D.he_star,
    (D.rem_isStarProjection f l).isSelfAdjoint.star_eq, mul_assoc]

lemma blockUnit_star (D : MatrixBundle M) (b : D.Block) (r s : Fin (D.blockSize b)) :
    star (D.blockUnit b r s) = D.blockUnit b s r := by
  rcases b with ⟨f, l'⟩ | ⟨⟨f, l⟩, h⟩
  · exact D.blockUnitInl_star f l' r s
  · exact D.blockUnitInr_star f l r s

private lemma blockUnitInl_mul (D : MatrixBundle M) (f : D.ι) (l' : Fin (D.L' f))
    (r s t w : Fin (Fintype.card (D.I f) * D.k' f l')) :
    D.blockUnitInl f l' r s * D.blockUnitInl f l' t w =
      if s = t then D.blockUnitInl f l' r w else 0 := by
  dsimp only [blockUnitInl]
  set eqI := (Fintype.equivFin (D.I f)).symm
  set eqP := (finProdFinEquiv (m := Fintype.card (D.I f)) (n := D.k' f l')).symm
  have hsplit : (D.u f (eqI (eqP r).1) * D.e' f l' (eqP r).2 (eqP s).2 *
        star (D.u f (eqI (eqP s).1))) *
      (D.u f (eqI (eqP t).1) * D.e' f l' (eqP t).2 (eqP w).2 *
        star (D.u f (eqI (eqP w).1))) =
      D.u f (eqI (eqP r).1) * (D.e' f l' (eqP r).2 (eqP s).2 *
        (star (D.u f (eqI (eqP s).1)) * D.u f (eqI (eqP t).1)) *
        D.e' f l' (eqP t).2 (eqP w).2) * star (D.u f (eqI (eqP w).1)) := by
    simp only [mul_assoc]
  rw [hsplit, D.star_u_mul_u]
  by_cases h1 : (eqP s).1 = (eqP t).1
  · have hI : eqI (eqP s).1 = eqI (eqP t).1 := congrArg eqI h1
    simp only [hI, ↓reduceIte]
    rw [(sum_mul_unit_eq (D.he'_mul f) (D.he'_orth f)
      (D.he'_sum f) l' (eqP r).2 (eqP s).2).2, D.he'_mul]
    by_cases h2 : (eqP s).2 = (eqP t).2
    · have hst : s = t := eqP.injective (Prod.ext h1 h2)
      simp only [hst, ↓reduceIte]
    · have hst : s ≠ t := fun h ↦ h2 (congrArg Prod.snd (congrArg eqP h))
      simp only [h2, hst, ↓reduceIte, mul_zero, zero_mul]
  · have hI : eqI (eqP s).1 ≠ eqI (eqP t).1 := fun h ↦ h1 (eqI.injective h)
    have hst : s ≠ t := fun h ↦ h1 (congrArg Prod.fst (congrArg eqP h))
    simp only [hI, hst, ↓reduceIte, mul_zero, zero_mul]

private lemma blockUnitInr_mul (D : MatrixBundle M) (f : D.ι) (l : Fin D.L)
    (r s t w : Fin (D.k l)) :
    D.blockUnitInr f l r s * D.blockUnitInr f l t w =
      if s = t then D.blockUnitInr f l r w else 0 := by
  dsimp only [blockUnitInr]
  have hsplit : (D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ s) *
      (D.e l t ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ w) =
      D.e l r ⟨0, D.hk l⟩ * (D.rem f l *
        (D.e l ⟨0, D.hk l⟩ s * D.e l t ⟨0, D.hk l⟩) * D.rem f l) *
        D.e l ⟨0, D.hk l⟩ w := by simp only [mul_assoc]
  rw [hsplit, D.he_mul]
  split_ifs with hst
  · change D.e l r ⟨0, D.hk l⟩ * (D.rem f l * D.e0 l * D.rem f l) * D.e l ⟨0, D.hk l⟩ w = _
    rw [(D.e0_mul_rem f l).2, (D.rem_isStarProjection f l).isIdempotentElem.eq]
  · rw [mul_zero, zero_mul, mul_zero, zero_mul]

lemma blockUnit_mul (D : MatrixBundle M) (b : D.Block)
    (r s t w : Fin (D.blockSize b)) :
    D.blockUnit b r s * D.blockUnit b t w = if s = t then D.blockUnit b r w else 0 := by
  rcases b with ⟨f, l'⟩ | ⟨⟨f, l⟩, h⟩
  · exact D.blockUnitInl_mul f l' r s t w
  · exact D.blockUnitInr_mul f l r s t w

private lemma blockUnitInl_orth (D : MatrixBundle M) {f₁ f₂ : D.ι}
    {l'₁ : Fin (D.L' f₁)} {l'₂ : Fin (D.L' f₂)}
    (hb : (⟨f₁, l'₁⟩ : Σ f, Fin (D.L' f)) ≠ ⟨f₂, l'₂⟩)
    (r s : Fin (Fintype.card (D.I f₁) * D.k' f₁ l'₁))
    (t w : Fin (Fintype.card (D.I f₂) * D.k' f₂ l'₂)) :
    D.blockUnitInl f₁ l'₁ r s * D.blockUnitInl f₂ l'₂ t w = 0 := by
  dsimp only [blockUnitInl]
  by_cases hf : f₁ = f₂
  · subst hf
    have hl' : l'₁ ≠ l'₂ := fun h ↦ hb (Sigma.ext rfl (heq_of_eq h))
    set eqI := (Fintype.equivFin (D.I f₁)).symm
    set eqP₁ := (finProdFinEquiv (m := Fintype.card (D.I f₁)) (n := D.k' f₁ l'₁)).symm
    set eqP₂ := (finProdFinEquiv (m := Fintype.card (D.I f₁)) (n := D.k' f₁ l'₂)).symm
    have hsplit : (D.u f₁ (eqI (eqP₁ r).1) * D.e' f₁ l'₁ (eqP₁ r).2 (eqP₁ s).2 *
          star (D.u f₁ (eqI (eqP₁ s).1))) *
        (D.u f₁ (eqI (eqP₂ t).1) * D.e' f₁ l'₂ (eqP₂ t).2 (eqP₂ w).2 *
          star (D.u f₁ (eqI (eqP₂ w).1))) =
        D.u f₁ (eqI (eqP₁ r).1) * (D.e' f₁ l'₁ (eqP₁ r).2 (eqP₁ s).2 *
          (star (D.u f₁ (eqI (eqP₁ s).1)) * D.u f₁ (eqI (eqP₂ t).1)) *
          D.e' f₁ l'₂ (eqP₂ t).2 (eqP₂ w).2) * star (D.u f₁ (eqI (eqP₂ w).1)) := by
      simp only [mul_assoc]
    rw [hsplit, D.star_u_mul_u]
    split_ifs
    · rw [(sum_mul_unit_eq (D.he'_mul f₁) (D.he'_orth f₁)
        (D.he'_sum f₁) l'₁ (eqP₁ r).2 (eqP₁ s).2).2,
        D.he'_orth f₁ l'₁ l'₂ hl', mul_zero, zero_mul]
    · rw [mul_zero, zero_mul, mul_zero, zero_mul]
  · set eqI₁ := (Fintype.equivFin (D.I f₁)).symm
    set eqI₂ := (Fintype.equivFin (D.I f₂)).symm
    set eqP₁ := (finProdFinEquiv (m := Fintype.card (D.I f₁)) (n := D.k' f₁ l'₁)).symm
    set eqP₂ := (finProdFinEquiv (m := Fintype.card (D.I f₂)) (n := D.k' f₂ l'₂)).symm
    calc (D.u f₁ (eqI₁ (eqP₁ r).1) * D.e' f₁ l'₁ (eqP₁ r).2 (eqP₁ s).2 *
            star (D.u f₁ (eqI₁ (eqP₁ s).1))) *
          (D.u f₂ (eqI₂ (eqP₂ t).1) * D.e' f₂ l'₂ (eqP₂ t).2 (eqP₂ w).2 *
            star (D.u f₂ (eqI₂ (eqP₂ w).1)))
        = D.u f₁ (eqI₁ (eqP₁ r).1) * D.e' f₁ l'₁ (eqP₁ r).2 (eqP₁ s).2 *
            ((star (D.u f₁ (eqI₁ (eqP₁ s).1)) * D.w f₁) *
              (D.w f₂ * D.u f₂ (eqI₂ (eqP₂ t).1))) *
            D.e' f₂ l'₂ (eqP₂ t).2 (eqP₂ w).2 * star (D.u f₂ (eqI₂ (eqP₂ w).1)) := by
            rw [(D.u_mul_props f₁ _).2.1, (D.u_mul_props f₂ _).1]; simp only [mul_assoc]
      _ = 0 := by
            have h0 : (star (D.u f₁ (eqI₁ (eqP₁ s).1)) * D.w f₁) *
                (D.w f₂ * D.u f₂ (eqI₂ (eqP₂ t).1)) = 0 := by
              calc _ = star (D.u f₁ (eqI₁ (eqP₁ s).1)) * (D.w f₁ * D.w f₂) *
                    D.u f₂ (eqI₂ (eqP₂ t).1) := by simp only [mul_assoc]
                _ = 0 := by rw [D.hw_orth f₁ f₂ hf, mul_zero, zero_mul]
            rw [h0]; simp

private lemma blockUnitInl_Inr (D : MatrixBundle M) (f₁ f₂ : D.ι)
    (l'₁ : Fin (D.L' f₁)) (l₂ : Fin D.L)
    (r s : Fin (Fintype.card (D.I f₁) * D.k' f₁ l'₁)) (t w : Fin (D.k l₂)) :
    D.blockUnitInl f₁ l'₁ r s * D.blockUnitInr f₂ l₂ t w = 0 := by
  dsimp only [blockUnitInl, blockUnitInr]
  set eqI := (Fintype.equivFin (D.I f₁)).symm
  set eqP := (finProdFinEquiv (m := Fintype.card (D.I f₁)) (n := D.k' f₁ l'₁)).symm
  have hsplit : (D.u f₁ (eqI (eqP r).1) * D.e' f₁ l'₁ (eqP r).2 (eqP s).2 *
        star (D.u f₁ (eqI (eqP s).1))) *
      (D.e l₂ t ⟨0, D.hk l₂⟩ * D.rem f₂ l₂ * D.e l₂ ⟨0, D.hk l₂⟩ w) =
      D.u f₁ (eqI (eqP r).1) * D.e' f₁ l'₁ (eqP r).2 (eqP s).2 *
        (star (D.u f₁ (eqI (eqP s).1)) * D.e l₂ t ⟨0, D.hk l₂⟩ * D.rem f₂ l₂) *
        D.e l₂ ⟨0, D.hk l₂⟩ w := by simp only [mul_assoc]
  rw [hsplit, D.star_u_mul_rem, mul_zero, zero_mul]

private lemma blockUnitInr_Inl (D : MatrixBundle M) (f₁ f₂ : D.ι)
    (l₁ : Fin D.L) (l'₂ : Fin (D.L' f₂))
    (r s : Fin (D.k l₁)) (t w : Fin (Fintype.card (D.I f₂) * D.k' f₂ l'₂)) :
    D.blockUnitInr f₁ l₁ r s * D.blockUnitInl f₂ l'₂ t w = 0 := by
  have hst := congrArg star (D.blockUnitInl_Inr f₂ f₁ l'₂ l₁ w t s r)
  rw [star_mul, star_zero, D.blockUnitInl_star, D.blockUnitInr_star] at hst
  exact hst

private lemma blockUnitInr_orth (D : MatrixBundle M) {f₁ f₂ : D.ι} {l₁ l₂ : Fin D.L}
    (hb : (f₁, l₁) ≠ (f₂, l₂)) (r s : Fin (D.k l₁)) (t w : Fin (D.k l₂)) :
    D.blockUnitInr f₁ l₁ r s * D.blockUnitInr f₂ l₂ t w = 0 := by
  dsimp only [blockUnitInr]
  by_cases hl : l₁ = l₂
  · subst hl
    have hf : f₁ ≠ f₂ := fun heq ↦ hb (Prod.ext heq rfl)
    have hrem1 : D.rem f₁ l₁ = D.rem f₁ l₁ * D.w f₁ :=
      (((D.hw_cent f₁).mul_comm (D.rem f₁ l₁)).trans (D.w_mul_rem f₁ l₁)).symm
    have hcw1 : D.w f₁ * (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩) =
        (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩) * D.w f₁ :=
      ((D.hw_cent f₁).mul_comm _).symm
    have hmid : (D.rem f₁ l₁ * (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩)) *
        D.rem f₂ l₁ = 0 := by
      calc (D.rem f₁ l₁ * (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩)) * D.rem f₂ l₁
          = ((D.rem f₁ l₁ * D.w f₁) *
              (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩)) * (D.w f₂ * D.rem f₂ l₁) := by
              nth_rw 1 [hrem1]; nth_rw 1 [← D.w_mul_rem f₂ l₁]
        _ = D.rem f₁ l₁ * ((D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩) *
              (D.w f₁ * D.w f₂)) * D.rem f₂ l₁ := by
              rw [mul_assoc (D.rem f₁ l₁) (D.w f₁), hcw1]
              simp only [mul_assoc]
        _ = 0 := by rw [D.hw_orth f₁ f₂ hf]; simp
    calc (D.e l₁ r ⟨0, D.hk l₁⟩ * D.rem f₁ l₁ * D.e l₁ ⟨0, D.hk l₁⟩ s) *
          (D.e l₁ t ⟨0, D.hk l₁⟩ * D.rem f₂ l₁ * D.e l₁ ⟨0, D.hk l₁⟩ w)
        = D.e l₁ r ⟨0, D.hk l₁⟩ * ((D.rem f₁ l₁ *
            (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₁ t ⟨0, D.hk l₁⟩)) * D.rem f₂ l₁) *
            D.e l₁ ⟨0, D.hk l₁⟩ w := by simp only [mul_assoc]
      _ = 0 := by rw [hmid, mul_zero, zero_mul]
  · calc (D.e l₁ r ⟨0, D.hk l₁⟩ * D.rem f₁ l₁ * D.e l₁ ⟨0, D.hk l₁⟩ s) *
          (D.e l₂ t ⟨0, D.hk l₂⟩ * D.rem f₂ l₂ * D.e l₂ ⟨0, D.hk l₂⟩ w)
        = D.e l₁ r ⟨0, D.hk l₁⟩ * (D.rem f₁ l₁ *
            (D.e l₁ ⟨0, D.hk l₁⟩ s * D.e l₂ t ⟨0, D.hk l₂⟩) * D.rem f₂ l₂) *
            D.e l₂ ⟨0, D.hk l₂⟩ w := by simp only [mul_assoc]
      _ = 0 := by rw [D.he_orth l₁ l₂ hl, mul_zero, zero_mul, mul_zero, zero_mul]

lemma blockUnit_orth (D : MatrixBundle M) {b₁ b₂ : D.Block} (hb : b₁ ≠ b₂)
    (r s : Fin (D.blockSize b₁)) (t w : Fin (D.blockSize b₂)) :
    D.blockUnit b₁ r s * D.blockUnit b₂ t w = 0 := by
  rcases b₁ with ⟨f₁, l'₁⟩ | ⟨⟨f₁, l₁⟩, h₁⟩ <;> rcases b₂ with ⟨f₂, l'₂⟩ | ⟨⟨f₂, l₂⟩, h₂⟩
  · exact D.blockUnitInl_orth (fun h ↦ hb (congrArg Sum.inl h)) r s t w
  · exact D.blockUnitInl_Inr f₁ f₂ l'₁ l₂ r s t w
  · exact D.blockUnitInr_Inl f₁ f₂ l₁ l'₂ r s t w
  · exact D.blockUnitInr_orth (fun h ↦ hb (congrArg Sum.inr (Subtype.ext h))) r s t w

lemma blockUnit_sum_inl_f (D : MatrixBundle M) (f : D.ι) :
    ∑ l' : Fin (D.L' f), ∑ r : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)),
      D.blockUnit (Sum.inl ⟨f, l'⟩) r r =
      ∑ l : Fin D.L, ∑ r : Fin (D.k l), D.e l r ⟨0, D.hk l⟩ *
        (∑ t : Fin (D.m f l), D.p f l t) * D.e l ⟨0, D.hk l⟩ r := by
  have h1 : ∀ l' : Fin (D.L' f),
      ∑ r : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)),
        D.blockUnit (Sum.inl ⟨f, l'⟩) r r =
      ∑ i : D.I f, ∑ r' : Fin (D.k' f l'),
        D.u f i * D.e' f l' r' r' * star (D.u f i) := fun l' ↦ by
    change ∑ r : Fin (Fintype.card (D.I f) * D.k' f l'), D.blockUnitInl f l' r r = _
    dsimp only [blockUnitInl]
    set eqI := (Fintype.equivFin (D.I f)).symm
    set eqP := (finProdFinEquiv (m := Fintype.card (D.I f)) (n := D.k' f l')).symm
    rw [Equiv.sum_comp eqP (fun pq : Fin (Fintype.card (D.I f)) × Fin (D.k' f l') ↦
      D.u f (eqI pq.1) * D.e' f l' pq.2 pq.2 * star (D.u f (eqI pq.1))),
      Fintype.sum_prod_type]
    exact Equiv.sum_comp eqI (fun i : D.I f ↦ ∑ r' : Fin (D.k' f l'),
      D.u f i * D.e' f l' r' r' * star (D.u f i))
  calc ∑ l' : Fin (D.L' f), ∑ r : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)),
          D.blockUnit (Sum.inl ⟨f, l'⟩) r r
      = ∑ l' : Fin (D.L' f), ∑ i : D.I f, ∑ r' : Fin (D.k' f l'),
          D.u f i * D.e' f l' r' r' * star (D.u f i) :=
          Finset.sum_congr rfl fun l' _ ↦ h1 l'
    _ = ∑ i : D.I f, D.u f i * (∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'),
          D.e' f l' r' r') * star (D.u f i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : D.I f, D.u f i * D.g₀ f * star (D.u f i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [D.he'_sum f]
    _ = ∑ i : D.I f, D.u f i * star (D.u f i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(D.u_mul_props f i).2.2.1]
    _ = ∑ l : Fin D.L, ∑ t : Fin (D.m f l), ∑ r : Fin (D.k l),
          D.e l r ⟨0, D.hk l⟩ * D.p f l t * D.e l ⟨0, D.hk l⟩ r := by
          dsimp only [u]
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [star_mul, D.he_star]
          calc (D.e l r ⟨0, D.hk l⟩ * D.v f l t) * (star (D.v f l t) * D.e l ⟨0, D.hk l⟩ r)
              = D.e l r ⟨0, D.hk l⟩ * (D.v f l t * star (D.v f l t)) *
                  D.e l ⟨0, D.hk l⟩ r := by simp only [mul_assoc]
            _ = D.e l r ⟨0, D.hk l⟩ * D.p f l t * D.e l ⟨0, D.hk l⟩ r := by
                rw [(D.hv f l t).2.1]
    _ = ∑ l : Fin D.L, ∑ r : Fin (D.k l), D.e l r ⟨0, D.hk l⟩ *
          (∑ t : Fin (D.m f l), D.p f l t) * D.e l ⟨0, D.hk l⟩ r := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]

lemma blockUnit_sum (D : MatrixBundle M) :
    ∑ b : D.Block, ∑ r : Fin (D.blockSize b), D.blockUnit b r r = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have hinr : ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 },
      ∑ r : Fin (D.blockSize (Sum.inr x)), D.blockUnit (Sum.inr x) r r =
      ∑ f : D.ι, ∑ l : Fin D.L, ∑ r : Fin (D.k l),
        D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ r := by
    let g : D.ι × Fin D.L → M := fun fl ↦
      ∑ r : Fin (D.k fl.2), D.e fl.2 r ⟨0, D.hk fl.2⟩ * D.rem fl.1 fl.2 *
        D.e fl.2 ⟨0, D.hk fl.2⟩ r
    have hg0 : ∀ fl : D.ι × Fin D.L, D.rem fl.1 fl.2 = 0 → g fl = 0 := fun fl h0 ↦ by
      simp [g, h0]
    have hsub : ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 }, g x.val =
        ∑ fl : D.ι × Fin D.L, g fl := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun fl : D.ι × Fin D.L ↦ D.rem fl.1 fl.2 ≠ 0)
        (by simp) g, Finset.sum_filter]
      refine Finset.sum_congr rfl fun fl _ ↦ ?_
      split_ifs with h
      · rfl
      · rw [not_not] at h; exact (hg0 fl h).symm
    calc ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 },
            ∑ r : Fin (D.blockSize (Sum.inr x)), D.blockUnit (Sum.inr x) r r
        = ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 }, g x.val := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rcases x with ⟨⟨f, l⟩, hx⟩
            change ∑ r : Fin (D.k l), D.blockUnitInr f l r r = g (f, l)
            rfl
      _ = ∑ fl : D.ι × Fin D.L, g fl := hsub
      _ = ∑ f : D.ι, ∑ l : Fin D.L, g (f, l) := Fintype.sum_prod_type g
  rw [hinr]
  simp_rw [D.blockUnit_sum_inl_f]
  rw [← Finset.sum_add_distrib]
  calc ∑ f : D.ι, ((∑ l : Fin D.L, ∑ r : Fin (D.k l),
            D.e l r ⟨0, D.hk l⟩ * (∑ t : Fin (D.m f l), D.p f l t) * D.e l ⟨0, D.hk l⟩ r) +
          ∑ l : Fin D.L, ∑ r : Fin (D.k l),
            D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ r)
      = ∑ f : D.ι, ∑ l : Fin D.L, ∑ r : Fin (D.k l),
          D.w f * D.e l r r := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hadd : (∑ t : Fin (D.m f l), D.p f l t) + D.rem f l = D.w f * D.e0 l := by
            dsimp only [rem]; abel
          calc D.e l r ⟨0, D.hk l⟩ * (∑ t, D.p f l t) * D.e l ⟨0, D.hk l⟩ r +
                D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ r
              = D.e l r ⟨0, D.hk l⟩ * ((∑ t, D.p f l t) + D.rem f l) *
                  D.e l ⟨0, D.hk l⟩ r := by rw [mul_add, add_mul]
            _ = D.e l r ⟨0, D.hk l⟩ * (D.w f * D.e0 l) * D.e l ⟨0, D.hk l⟩ r := by rw [hadd]
            _ = D.w f * (D.e l r ⟨0, D.hk l⟩ * D.e0 l * D.e l ⟨0, D.hk l⟩ r) := by
                rw [← mul_assoc (D.e l r _), (D.hw_cent f).mul_comm (D.e l r _),
                  mul_assoc (D.w f), mul_assoc (D.w f)]
            _ = D.w f * D.e l r r := by
                change D.w f * (D.e l r ⟨0, D.hk l⟩ * D.e l ⟨0, D.hk l⟩ ⟨0, D.hk l⟩ *
                  D.e l ⟨0, D.hk l⟩ r) = _
                simp only [D.he_mul, ↓reduceIte]
    _ = (∑ f : D.ι, D.w f) * ∑ l : Fin D.L, ∑ r : Fin (D.k l), D.e l r r := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = 1 := by rw [D.hw_sum, D.he_sum, mul_one]

lemma orig_unit_in_span (D : MatrixBundle M) (S_alg : StarSubalgebra ℂ M)
    (hmem : ∀ b r s, D.blockUnit b r s ∈ S_alg) (l : Fin D.L) (r s : Fin (D.k l)) :
    D.e l r s ∈ S_alg := by
  have he_eq : D.e l r s = ∑ f : D.ι,
      ((∑ t : Fin (D.m f l), ∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'),
          D.u f ⟨l, t, r⟩ * D.e' f l' r' r' * star (D.u f ⟨l, t, s⟩)) +
        D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ s) := by
    calc D.e l r s = (∑ f : D.ι, D.w f) * D.e l r s := by rw [D.hw_sum, one_mul]
      _ = ∑ f : D.ι, D.w f * (D.e l r ⟨0, D.hk l⟩ * D.e0 l * D.e l ⟨0, D.hk l⟩ s) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            change D.w f * D.e l r s = D.w f * (D.e l r ⟨0, D.hk l⟩ *
              D.e l ⟨0, D.hk l⟩ ⟨0, D.hk l⟩ * D.e l ⟨0, D.hk l⟩ s)
            simp only [D.he_mul, ↓reduceIte]
      _ = ∑ f : D.ι, D.e l r ⟨0, D.hk l⟩ * ((∑ t : Fin (D.m f l), D.p f l t) + D.rem f l) *
            D.e l ⟨0, D.hk l⟩ s := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            have hadd : (∑ t : Fin (D.m f l), D.p f l t) + D.rem f l = D.w f * D.e0 l := by
              dsimp only [rem]; abel
            rw [hadd, ← mul_assoc (D.e l r _), (D.hw_cent f).mul_comm (D.e l r _),
              mul_assoc (D.w f), mul_assoc (D.w f)]
      _ = ∑ f : D.ι, ((∑ t : Fin (D.m f l), ∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'),
            D.u f ⟨l, t, r⟩ * D.e' f l' r' r' * star (D.u f ⟨l, t, s⟩)) +
            D.e l r ⟨0, D.hk l⟩ * D.rem f l * D.e l ⟨0, D.hk l⟩ s) := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [mul_add, add_mul]; congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            dsimp only [u]
            calc D.e l r ⟨0, D.hk l⟩ * D.p f l t * D.e l ⟨0, D.hk l⟩ s
                = D.e l r ⟨0, D.hk l⟩ * (D.v f l t * D.g₀ f * star (D.v f l t)) *
                    D.e l ⟨0, D.hk l⟩ s := by
                    rw [(D.hv f l t).2.2.1, (D.hv f l t).2.1]
              _ = (D.e l r ⟨0, D.hk l⟩ * D.v f l t) *
                    (∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'), D.e' f l' r' r') *
                    (star (D.v f l t) * D.e l ⟨0, D.hk l⟩ s) := by
                    rw [D.he'_sum f]; simp only [mul_assoc]
              _ = ∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'),
                    (D.e l r ⟨0, D.hk l⟩ * D.v f l t) * D.e' f l' r' r' *
                      star (D.e l s ⟨0, D.hk l⟩ * D.v f l t) := by
                    rw [star_mul, D.he_star]
                    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [he_eq]
  refine S_alg.sum_mem fun f _ ↦ S_alg.add_mem ?_ ?_
  · refine S_alg.sum_mem fun t _ ↦ S_alg.sum_mem fun l' _ ↦ S_alg.sum_mem fun r' _ ↦ ?_
    set eqI := Fintype.equivFin (D.I f)
    set eqP := finProdFinEquiv (m := Fintype.card (D.I f)) (n := D.k' f l')
    let idx1 := eqP (eqI ⟨l, t, r⟩, r')
    let idx2 := eqP (eqI ⟨l, t, s⟩, r')
    have hunit : D.blockUnitInl f l' idx1 idx2 =
        D.u f ⟨l, t, r⟩ * D.e' f l' r' r' * star (D.u f ⟨l, t, s⟩) := by
      dsimp only [blockUnitInl, idx1, idx2]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    rw [← hunit]
    exact hmem (Sum.inl ⟨f, l'⟩) idx1 idx2
  · by_cases hrem : D.rem f l = 0
    · rw [hrem, mul_zero, zero_mul]; exact S_alg.zero_mem
    · exact hmem (Sum.inr ⟨(f, l), hrem⟩) r s

end MatrixBundle

end MatrixBundle

end VonNeumannAlgebra
