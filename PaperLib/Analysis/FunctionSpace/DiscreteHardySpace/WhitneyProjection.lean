/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.WhitneyPartition

import Mathlib.LinearAlgebra.Lagrange

/-!
# Uniformly Bounded Weighted Polynomial Projection on Discrete Whitney Cubes

Constructs the linear map `whitneyPolyProj` on each cube `Q ∈ whitneyCubes d Ω` producing a
degree-`≤ d` polynomial `P` such that `h - P * η_Q` has vanishing moments of degree `≤ d` and
`‖P(j)‖ ≤ C(n, d) * max_{|β| ≤ d} |(#Q)⁻¹ ∑ h(i) e_β^Q(i)|` uniformly in `Ω` and `Q`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Finset

namespace PaperLib


section WeightedPolyProj

private lemma zero_mem_polyIndexSet (n d : ℕ) : (0 : Fin n → ℕ) ∈ polyIndexSet n d := by
  rw [mem_polyIndexSet_iff]; simp

/-- A multivariate polynomial of total degree `≤ d` vanishing on a shifted `(d + 1)^n` grid
has all zero coefficients. -/
private lemma poly_eq_zero_of_grid_eval_eq_zero : ∀ (n d : ℕ) (u : Fin n → ℝ)
    (v : {β // β ∈ polyIndexSet n d} → ℝ),
    (∀ a : Fin n → Fin (d + 1),
      ∑ β : {β // β ∈ polyIndexSet n d},
        v β * ∏ l : Fin n, (u l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l = 0) →
    v = 0
  | 0, d, _, v, hev => by
      funext ⟨β, hβ⟩
      have h0 : β = 0 := funext fun l ↦ Fin.elim0 l
      subst h0
      have h := hev (fun l ↦ Fin.elim0 l)
      have huniq : ∀ x : {γ // γ ∈ polyIndexSet 0 d}, x = ⟨0, hβ⟩ := fun ⟨γ, _⟩ ↦
        Subtype.ext (funext fun l ↦ Fin.elim0 l)
      rw [Finset.sum_eq_single ⟨0, hβ⟩ (fun x _ hx ↦ False.elim (hx (huniq x)))
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))] at h
      simpa using h
  | n + 1, d, u, v, hev => by
      funext ⟨β₀, hβ₀⟩
      let u' : Fin n → ℝ := fun i ↦ u i.succ
      let c_k (k : ℕ) (a' : Fin n → Fin (d + 1)) : ℝ :=
        ∑ β : {β // β ∈ polyIndexSet (n + 1) d},
          if β.val 0 = k then
            v β * ∏ i : Fin n, (u' i + (a' i : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val i.succ
          else 0
      -- For each fixed tail a', P(X) = ∑_{k ≤ d} c_k(a') X^k vanishes at d + 1 distinct points
      have hc_zero : ∀ (a' : Fin n → Fin (d + 1)) (k : ℕ), k ≤ d → c_k k a' = 0 := by
        intro a' k hk
        let P : Polynomial ℝ :=
          ∑ r ∈ Finset.range (d + 1), Polynomial.C (c_k r a') * Polynomial.X ^ r
        have hdeg : P.natDegree < Fintype.card (Fin (d + 1)) := by
          rw [Fintype.card_fin]
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.zero_lt_succ d, fun r hr ↦ ?_⟩
          have hr_lt : r < d + 1 := Finset.mem_range.mp hr
          exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c_k r a') r) hr_lt
        let f : Fin (d + 1) → ℝ := fun a0 ↦ u 0 + (a0 : ℝ) / ((d + 1 : ℕ) : ℝ)
        have hf_inj : Function.Injective f := by
          intro x y hxy
          have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
          have h1 : (x : ℝ) / ((d + 1 : ℕ) : ℝ) = (y : ℝ) / ((d + 1 : ℕ) : ℝ) := by
            dsimp only [f] at hxy; linarith
          have h2 : (x : ℝ) = (y : ℝ) := (div_left_inj₀ hd_pos.ne').mp h1
          exact Fin.ext (by exact_mod_cast h2)
        have hP_eval : ∀ a0 : Fin (d + 1), Polynomial.eval (f a0) P = 0 := fun a0 ↦ by
          have hev_eq : Polynomial.eval (f a0) P =
              ∑ r ∈ Finset.range (d + 1), c_k r a' * (f a0) ^ r := by
            change Polynomial.evalRingHom (f a0) P = _
            dsimp only [P]; rw [map_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by simp
          rw [hev_eq]
          let a : Fin (n + 1) → Fin (d + 1) := Fin.cons a0 a'
          have hsum_eq : ∑ r ∈ Finset.range (d + 1), c_k r a' * (f a0) ^ r =
              ∑ β : {β // β ∈ polyIndexSet (n + 1) d},
                v β * ∏ l : Fin (n + 1), (u l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l := by
            dsimp only [c_k]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            have hβ0_lt : β.val 0 ∈ Finset.range (d + 1) := by
              rw [Finset.mem_range]
              have hle := mem_polyIndexSet_iff.mp β.property
              have h0 : β.val 0 ≤ ∑ l : Fin (n + 1), β.val l :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
              omega
            rw [Finset.sum_eq_single (β.val 0) (fun r _ hr ↦ by simp [Ne.symm hr])
              (fun hnot ↦ False.elim (hnot hβ0_lt))]
            simp only [↓reduceIte, Fin.prod_univ_succ, a, Fin.cons_zero, Fin.cons_succ, f, u']
            ring
          rw [hsum_eq]; exact hev a
        have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf_inj
          hP_eval hdeg
        have hcoeff : P.coeff k = c_k k a' := by
          change Polynomial.lcoeff ℝ k P = _
          dsimp only [P]; rw [map_sum]
          rw [Finset.sum_eq_single k (fun r _ hr ↦ by simp [hr.symm])
            (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
          simp
        rw [← hcoeff, hP0, Polynomial.coeff_zero]
      -- Now apply IH on n to the slice β.1 0 = β₀ 0
      let k₀ : ℕ := β₀ 0
      have hk₀_le : k₀ ≤ d := by
        have hle := mem_polyIndexSet_iff.mp hβ₀
        have h0 : β₀ 0 ≤ ∑ l : Fin (n + 1), β₀ l :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        omega
      let v' : {γ // γ ∈ polyIndexSet n d} → ℝ := fun γ ↦
        if hmem : Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d then v ⟨Fin.cons k₀ γ.val, hmem⟩ else 0
      have hv'_eval : ∀ a' : Fin n → Fin (d + 1),
          ∑ γ : {γ // γ ∈ polyIndexSet n d},
            v' γ * ∏ i : Fin n, (u' i + (a' i : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ γ.val i = 0 := by
        intro a'
        have h0 := hc_zero a' k₀ hk₀_le
        rw [← h0]
        dsimp only [c_k]
        rw [← Finset.sum_filter]
        have hlhs : (∑ γ : {γ // γ ∈ polyIndexSet n d},
            v' γ * ∏ i : Fin n, (u' i + (a' i : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ γ.val i) =
            ∑ γ ∈ Finset.univ.filter
              (fun γ : {γ // γ ∈ polyIndexSet n d} ↦
                Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d),
              v' γ * ∏ i : Fin n, (u' i + (a' i : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ γ.val i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          by_cases hmem : Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d
          · simp [hmem]
          · simp [v', hmem]
        rw [hlhs]
        refine Finset.sum_nbij'
          (fun γ ↦ if h : Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d then
            ⟨Fin.cons k₀ γ.val, h⟩ else ⟨0, zero_mem_polyIndexSet (n + 1) d⟩)
          (fun β ↦ ⟨fun i ↦ β.val i.succ, by
            rw [mem_polyIndexSet_iff]
            have hle := mem_polyIndexSet_iff.mp β.property
            rw [Fin.sum_univ_succ] at hle; omega⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro γ hγ
          have hmem : Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d := (Finset.mem_filter.mp hγ).2
          simp [hmem]
        · intro β hβ
          have hβ0 : β.val 0 = k₀ := (Finset.mem_filter.mp hβ).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have heq : Fin.cons k₀ (fun i ↦ β.val i.succ) = β.val := by
            ext l; refine Fin.cases ?_ ?_ l <;> simp [hβ0]
          rw [heq]; exact β.property
        · intro γ hγ
          have hmem : Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d := (Finset.mem_filter.mp hγ).2
          ext i; simp [hmem]
        · intro β hβ
          have hβ0 : β.val 0 = k₀ := (Finset.mem_filter.mp hβ).2
          have heq : Fin.cons k₀ (fun i ↦ β.val i.succ) = β.val := by
            ext l; refine Fin.cases ?_ ?_ l <;> simp [hβ0]
          have hmem : Fin.cons k₀ (fun i ↦ β.val i.succ) ∈ polyIndexSet (n + 1) d := by
            rw [heq]; exact β.property
          ext l; simp [heq]
        · intro γ hγ
          have hmem : Fin.cons k₀ γ.val ∈ polyIndexSet (n + 1) d := (Finset.mem_filter.mp hγ).2
          simp [v', hmem]
      have hv'0 : v' = 0 := poly_eq_zero_of_grid_eval_eq_zero n d u' v' hv'_eval
      let γ₀ : {γ // γ ∈ polyIndexSet n d} :=
        ⟨fun i ↦ β₀ i.succ, by
          rw [mem_polyIndexSet_iff]
          have hle := mem_polyIndexSet_iff.mp hβ₀
          rw [Fin.sum_univ_succ] at hle; omega⟩
      have hcons : Fin.cons k₀ γ₀.val = β₀ := by
        ext l; refine Fin.cases ?_ ?_ l <;> simp [k₀, γ₀]
      have hval := congrFun hv'0 γ₀
      simp only [v', hcons, hβ₀, ↓reduceDIte, Pi.zero_apply] at hval
      exact hval

/-- Uniform grid coercivity: `∃ c₀ > 0` depending only on `n, d` such that on every shifted
`(d + 1)^n` grid with shift `u ∈ [-1, 1]^n`, `c₀ ∑ v_β^2 ≤ ∑_a (P_v(u + a/(d+1)))^2`. -/
private lemma exists_grid_coercivity (n d : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ (u : Fin n → ℝ), (∀ l : Fin n, |u l| ≤ 1) →
      ∀ v : {β // β ∈ polyIndexSet n d} → ℝ,
        c₀ * ∑ β, (v β) ^ 2 ≤
          ∑ a : Fin n → Fin (d + 1),
            (∑ β : {β // β ∈ polyIndexSet n d},
              v β * ∏ l : Fin n, (u l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l) ^ 2 := by
  let B := {β // β ∈ polyIndexSet n d}
  let Ku : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  let Sv : Set (EuclideanSpace ℝ B) := Metric.sphere 0 1
  have hKu_cpt : IsCompact Ku := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSv_cpt : IsCompact Sv := isCompact_sphere 0 1
  have hK_cpt : IsCompact (Ku ×ˢ Sv) := hKu_cpt.prod hSv_cpt
  let β0 : B := ⟨0, zero_mem_polyIndexSet n d⟩
  let v0 : EuclideanSpace ℝ B := EuclideanSpace.single β0 (1 : ℝ)
  have hv0_mem : v0 ∈ Sv := by
    simp [Sv, v0]
  have hK_ne : (Ku ×ˢ Sv).Nonempty := ⟨(0, v0), ⟨fun _ _ ↦ by norm_num, hv0_mem⟩⟩
  let F : (Fin n → ℝ) × EuclideanSpace ℝ B → ℝ := fun p ↦
    ∑ a : Fin n → Fin (d + 1),
      (∑ β : B, p.2.ofLp β * ∏ l : Fin n, (p.1 l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l) ^ 2
  have hF_cont : Continuous F := by
    dsimp only [F]
    fun_prop
  obtain ⟨⟨u₀, w₀⟩, hp₀_mem, hp₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hF_cont.continuousOn
  have hF_pos : 0 < F (u₀, w₀) := by
    have hnn : 0 ≤ F (u₀, w₀) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hnn with heq | hpos
    · exfalso
      have hzero_a : ∀ a : Fin n → Fin (d + 1),
          ∑ β : B, w₀.ofLp β * ∏ l : Fin n, (u₀ l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l = 0 :=
        fun a ↦ by
          have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp heq.symm a
            (Finset.mem_univ a)
          exact sq_eq_zero_iff.mp hsq
      have hw0 : w₀.ofLp = 0 := poly_eq_zero_of_grid_eval_eq_zero n d u₀ w₀.ofLp hzero_a
      have hnorm1 : ‖w₀‖ = 1 := by simpa [Sv, Metric.mem_sphere] using hp₀_mem.2
      have hnorm0 : ‖w₀‖ = 0 := by
        have : w₀ = 0 := by ext β; exact congrFun hw0 β
        rw [this, norm_zero]
      linarith
    · exact hpos
  refine ⟨F (u₀, w₀), hF_pos, fun u hu v ↦ ?_⟩
  let w : EuclideanSpace ℝ B := WithLp.toLp 2 v
  have hnorm_sq : ‖w‖ ^ 2 = ∑ β : B, (v β) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun β _ ↦ by simp [w]
  by_cases hw : w = 0
  · have hv0 : ∀ β : B, v β = 0 := fun β ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ B ↦ x.ofLp β) hw
      simpa [w] using this
    simp [hv0]
  · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let w' : EuclideanSpace ℝ B := ‖w‖⁻¹ • w
    have hw'_mem : w' ∈ Sv := by
      simp [Sv, w', norm_smul, inv_mul_cancel₀ hwn_pos.ne']
    have hu_mem : u ∈ Ku := fun l _ ↦ abs_le.mp (hu l)
    have hmem_K : (u, w') ∈ Ku ×ˢ Sv := Set.mk_mem_prod hu_mem hw'_mem
    have hmin : F (u₀, w₀) ≤ F (u, w') := hp₀_min hmem_K
    have hhom : F (u, w') = (‖w‖ ^ 2)⁻¹ * F (u, w) := by
      dsimp only [F, w']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlin : (∑ β : B, (‖w‖⁻¹ • w).ofLp β *
            ∏ l : Fin n, (u l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l) =
          ‖w‖⁻¹ * ∑ β : B, w.ofLp β *
            ∏ l : Fin n, (u l + (a l : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ β.val l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ by simp [mul_assoc]
      rw [hlin, mul_pow, inv_pow]
    rw [hhom] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖w‖)
    rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hwn_pos).ne', one_mul, hnorm_sq] at hmul
    dsimp only [F, w] at hmul
    rw [mul_comm] at hmul
    exact hmul

/-- Uniform coercivity of the `L²(Q)` polynomial Gram form over `dyadicCube d Q.1 Q.2`. -/
private lemma exists_dyadicCube_poly_coercivity (n d : ℕ) :
    ∃ c > (0 : ℝ), ∀ (Q : (Fin n → ℤ) × ℕ) (v : {β // β ∈ polyIndexSet n d} → ℝ),
      c * ∑ β, (v β) ^ 2 ≤
        ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
          ∑ j ∈ dyadicCube d Q.1 Q.2,
            (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val j) ^ 2 := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_grid_coercivity n d
  let c : ℝ := c₀ / ((d + 1 : ℕ) : ℝ) ^ n
  refine ⟨c, by positivity, fun Q v ↦ ?_⟩
  let L : ℕ := dyadicSide d Q.2
  let r : ℕ := 4 * 2 ^ Q.2
  have hL_eq : L = (d + 1) * r := by
    dsimp only [L, r]; rw [dyadicSide_def, baseScale_def]; ring
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast dyadicSide_pos d Q.2
    linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  -- Bijection (t : Fin n → Fin r) × (a : Fin n → Fin (d + 1)) ↦ j(t, a) ∈ dyadicCube d Q.1 Q.2
  let φ : (Fin n → Fin r) × (Fin n → Fin (d + 1)) → Fin n → ℤ := fun p l ↦
    Q.1 l * (L : ℤ) + (p.2 l : ℤ) * (r : ℤ) + (p.1 l : ℤ)
  have hφ_mem : ∀ p, φ p ∈ dyadicCube d Q.1 Q.2 := fun p ↦ by
    rw [mem_dyadicCube_iff]; intro l
    have ha : (p.2 l : ℕ) < d + 1 := (p.2 l).isLt
    have ht : (p.1 l : ℕ) < r := (p.1 l).isLt
    have hL_z : (L : ℤ) = ((d + 1 : ℕ) : ℤ) * (r : ℤ) := by exact_mod_cast hL_eq
    dsimp only [φ, L] at *
    constructor <;> nlinarith
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ h
    have hcoord : ∀ l : Fin n, p₁.1 l = p₂.1 l ∧ p₁.2 l = p₂.2 l := fun l ↦ by
      have hl := congrFun h l
      dsimp only [φ] at hl
      have h1 : ((p₁.2 l : ℕ) : ℤ) * (r : ℤ) + (p₁.1 l : ℕ) =
          ((p₂.2 l : ℕ) : ℤ) * (r : ℤ) + (p₂.1 l : ℕ) := by linarith
      have hnat : (p₁.2 l : ℕ) * r + (p₁.1 l : ℕ) = (p₂.2 l : ℕ) * r + (p₂.1 l : ℕ) := by
        exact_mod_cast h1
      have hmod1 : ((p₁.2 l : ℕ) * r + (p₁.1 l : ℕ)) % r = (p₁.1 l : ℕ) := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (p₁.1 l).isLt]
      have hmod2 : ((p₂.2 l : ℕ) * r + (p₂.1 l : ℕ)) % r = (p₂.1 l : ℕ) := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (p₂.1 l).isLt]
      have ht_eq : (p₁.1 l : ℕ) = (p₂.1 l : ℕ) := by rw [← hmod1, hnat, hmod2]
      have ha_eq : (p₁.2 l : ℕ) = (p₂.2 l : ℕ) := by
        have : (p₁.2 l : ℕ) * r = (p₂.2 l : ℕ) * r := by omega
        exact Nat.eq_of_mul_eq_mul_right hr_pos this
      exact ⟨Fin.ext ht_eq, Fin.ext ha_eq⟩
    exact Prod.ext (funext fun l ↦ (hcoord l).1) (funext fun l ↦ (hcoord l).2)
  have hsum_ge : ∑ t : Fin n → Fin r, ∑ a : Fin n → Fin (d + 1),
      (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val (φ (t, a))) ^ 2 ≤
      ∑ j ∈ dyadicCube d Q.1 Q.2,
        (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val j) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    have hinj_on : Set.InjOn φ (Finset.univ : Finset ((Fin n → Fin r) × (Fin n → Fin (d + 1)))) :=
      fun _ _ _ _ h ↦ hφ_inj h
    rw [← Finset.sum_image (f := fun j ↦
      (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val j) ^ 2) hinj_on]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨p, _, rfl⟩; exact hφ_mem p)
      fun _ _ _ ↦ sq_nonneg _
  have hslice : ∀ t : Fin n → Fin r,
      c₀ * ∑ β, (v β) ^ 2 ≤ ∑ a : Fin n → Fin (d + 1),
        (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val (φ (t, a))) ^ 2 := by
    intro t
    let u : Fin n → ℝ := fun l ↦ (t l : ℝ) / (L : ℝ) - 1 / 2
    have hu : ∀ l : Fin n, |u l| ≤ 1 := fun l ↦ by
      have ht_le : (t l : ℝ) ≤ (L : ℝ) := by
        have : (t l : ℕ) ≤ L := by
          have := (t l).isLt; rw [hL_eq]; nlinarith
        exact_mod_cast this
      have hdiv_le : (t l : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr ht_le
      have hdiv_nn : 0 ≤ (t l : ℝ) / (L : ℝ) := by positivity
      dsimp only [u]; rw [abs_le]; constructor <;> linarith
    refine (hc₀ u hu v).trans_eq ?_
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) ?_
    refine Finset.sum_congr rfl fun β _ ↦ congrArg (v β * ·) ?_
    rw [rescaledMonomial_def]
    refine Finset.prod_congr rfl fun l _ ↦ congrArg (· ^ β.val l) ?_
    rw [dyadicCenter_apply]
    have hL_r : (L : ℝ) = ((d + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hL_eq
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hr_r_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [u, φ]
    change (t l : ℝ) / (L : ℝ) - 1 / 2 + (a l : ℝ) / ((d + 1 : ℕ) : ℝ) =
      (((Q.1 l * (L : ℤ) + (a l : ℕ) * (r : ℤ) + (t l : ℕ) : ℤ) : ℝ) -
        ((Q.1 l : ℝ) * (L : ℝ) + (L : ℝ) / 2)) / (L : ℝ)
    push_cast
    rw [hL_r]
    push_cast
    field_simp [hd1_ne, hr_r_pos.ne']
    ring
  have htot : (r : ℝ) ^ n * (c₀ * ∑ β, (v β) ^ 2) ≤
      ∑ j ∈ dyadicCube d Q.1 Q.2,
        (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val j) ^ 2 := by
    calc
      (r : ℝ) ^ n * (c₀ * ∑ β, (v β) ^ 2)
        = ∑ _t : Fin n → Fin r, (c₀ * ∑ β, (v β) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ t : Fin n → Fin r, ∑ a : Fin n → Fin (d + 1),
            (∑ β : {β // β ∈ polyIndexSet n d}, v β * rescaledMonomial d Q β.val (φ (t, a))) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ hslice t
      _ ≤ _ := hsum_ge
  have hcard_eq : ((dyadicCube d Q.1 Q.2).card : ℝ) = ((d + 1 : ℕ) : ℝ) ^ n * (r : ℝ) ^ n := by
    rw [card_dyadicCube, show dyadicSide d Q.2 = (d + 1) * r from hL_eq, mul_pow, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow]
  have hcard_pos : (0 : ℝ) < ((dyadicCube d Q.1 Q.2).card : ℝ) := by
    rw [card_dyadicCube]; exact_mod_cast pow_pos (by linarith [dyadicSide_pos d Q.2]) n
  rw [hcard_eq]
  have hdiv := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (by positivity :
    (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ n * (r : ℝ) ^ n))
  refine le_trans ?_ hdiv
  have hrn_ne : (r : ℝ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hr_pos.ne')
  have hdn_ne : ((d + 1 : ℕ) : ℝ) ^ n ≠ 0 := by positivity
  dsimp only [c]
  field_simp [hrn_ne, hdn_ne]
  exact le_rfl

/-- Normalized Gram linear operator `T_Q` on `EuclideanSpace ℂ {β // β ∈ polyIndexSet n d}`. -/
private noncomputable def gramOp {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) :
    EuclideanSpace ℂ {β // β ∈ polyIndexSet n d} →ₗ[ℂ]
      EuclideanSpace ℂ {β // β ∈ polyIndexSet n d} where
  toFun v := WithLp.toLp 2 fun β ↦
    (((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
      ∑ j ∈ supportCube d Q,
        (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
          (rescaledMonomial d Q β.val j : ℂ) *
          (∑ γ : {γ // γ ∈ polyIndexSet n d}, v.ofLp γ * (rescaledMonomial d Q γ.val j : ℂ))
  map_add' v w := by
    ext β
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext β
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hinner : ∀ j : Fin n → ℤ,
        (∑ γ : {γ // γ ∈ polyIndexSet n d}, c * v.ofLp γ * (rescaledMonomial d Q γ.val j : ℂ)) =
          c * ∑ γ : {γ // γ ∈ polyIndexSet n d}, v.ofLp γ * (rescaledMonomial d Q γ.val j : ℂ) :=
      fun j ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]
    rw [show (∑ j ∈ supportCube d Q,
        (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
          (rescaledMonomial d Q β.val j : ℂ) *
          (c * ∑ γ : {γ // γ ∈ polyIndexSet n d}, v.ofLp γ * (rescaledMonomial d Q γ.val j : ℂ))) =
        c * ∑ j ∈ supportCube d Q,
          (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
            (rescaledMonomial d Q β.val j : ℂ) *
            (∑ γ : {γ // γ ∈ polyIndexSet n d}, v.ofLp γ * (rescaledMonomial d Q γ.val j : ℂ)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring

/-- Uniform coercivity `c_G * ‖v‖ ≤ ‖gramOp d Ω Q v‖` for all `Ω`, `Q ∈ W(Ω)`. -/
private lemma exists_gramOp_coercive (n d : ℕ) (hn : 1 ≤ n) :
    ∃ cG > (0 : ℝ), ∀ (Ω : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ),
      Q ∈ whitneyCubes d Ω →
      ∀ v : EuclideanSpace ℂ {β // β ∈ polyIndexSet n d},
        cG * ‖v‖ ≤ ‖gramOp d Ω Q v‖ := by
  obtain ⟨c, hc_pos, hc⟩ := exists_dyadicCube_poly_coercivity n d
  let cG : ℝ := (3 * (11 : ℝ) ^ n + 1)⁻¹ * c
  refine ⟨cG, by positivity, fun Ω Q hQ v ↦ ?_⟩
  -- Compute Re ⟨v, gramOp v⟩ ≥ cG * ‖v‖^2
  let Pval : (Fin n → ℤ) → ℂ := fun j ↦
    ∑ γ : {γ // γ ∈ polyIndexSet n d}, v.ofLp γ * (rescaledMonomial d Q γ.val j : ℂ)
  have hre_inner : (inner ℂ v (gramOp d Ω Q v)).re =
      ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
        ∑ j ∈ supportCube d Q,
          whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) * ‖Pval j‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hrew : ∑ β : {β // β ∈ polyIndexSet n d},
        (gramOp d Ω Q v).ofLp β * star (v.ofLp β) =
      (((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
        ∑ j ∈ supportCube d Q,
          (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
            (Pval j * star (Pval j)) := by
      simp only [gramOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstar : star (Pval j) = ∑ β : {β // β ∈ polyIndexSet n d},
          (rescaledMonomial d Q β.val j : ℂ) * star (v.ofLp β) := by
        dsimp only [Pval]; simp [mul_comm]
      rw [hstar, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by dsimp only [Pval]; ring
    simp_rw [Pi.star_apply]
    rw [hrew]
    have hnormSq : ∀ j : Fin n → ℤ, Pval j * star (Pval j) = ((‖Pval j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnormSq, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlower : cG * ‖v‖ ^ 2 ≤ (inner ℂ v (gramOp d Ω Q v)).re := by
    rw [hre_inner]
    have hsub : ∑ j ∈ dyadicCube d Q.1 Q.2,
          (3 * (11 : ℝ) ^ n + 1)⁻¹ * ‖Pval j‖ ^ 2 ≤
        ∑ j ∈ supportCube d Q,
          whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) * ‖Pval j‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (whitneyWeight_ge_on_dyadicCube hn d Ω hQ hj) (sq_nonneg _)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (dyadicCube_subset_supportCube d Q)
        fun j _ _ ↦ mul_nonneg (whitneyWeight_nonneg hn d Ω hQ _) (sq_nonneg _)
    have hsplit_norm : ∀ j : Fin n → ℤ, ‖Pval j‖ ^ 2 =
        (∑ β : {β // β ∈ polyIndexSet n d}, (v.ofLp β).re * rescaledMonomial d Q β.val j) ^ 2 +
        (∑ β : {β // β ∈ polyIndexSet n d}, (v.ofLp β).im * rescaledMonomial d Q β.val j) ^ 2 :=
      fun j ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (Pval j).re = ∑ β : {β // β ∈ polyIndexSet n d},
            (v.ofLp β).re * rescaledMonomial d Q β.val j := by
          dsimp only [Pval]; simp [Complex.re_sum]
        have him : (Pval j).im = ∑ β : {β // β ∈ polyIndexSet n d},
            (v.ofLp β).im * rescaledMonomial d Q β.val j := by
          dsimp only [Pval]; simp [Complex.im_sum]
        rw [hre, him, sq, sq]
    have hv_norm : ‖v‖ ^ 2 =
        (∑ β : {β // β ∈ polyIndexSet n d}, (v.ofLp β).re ^ 2) +
        (∑ β : {β // β ∈ polyIndexSet n d}, (v.ofLp β).im ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have h1 := hc Q (fun β ↦ (v.ofLp β).re)
    have h2 := hc Q (fun β ↦ (v.ofLp β).im)
    have hcard_nn : (0 : ℝ) ≤ ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ := by positivity
    calc
      cG * ‖v‖ ^ 2
        = (3 * (11 : ℝ) ^ n + 1)⁻¹ * (c * ∑ β, (v.ofLp β).re ^ 2 + c * ∑ β, (v.ofLp β).im ^ 2) := by
          rw [hv_norm]; dsimp only [cG]; ring
      _ ≤ (3 * (11 : ℝ) ^ n + 1)⁻¹ *
            (((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
              ∑ j ∈ dyadicCube d Q.1 Q.2, ‖Pval j‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc
            c * ∑ β, (v.ofLp β).re ^ 2 + c * ∑ β, (v.ofLp β).im ^ 2
              ≤ ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
                  ∑ j ∈ dyadicCube d Q.1 Q.2,
                    (∑ β, (v.ofLp β).re * rescaledMonomial d Q β.val j) ^ 2 +
                ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
                  ∑ j ∈ dyadicCube d Q.1 Q.2,
                    (∑ β, (v.ofLp β).im * rescaledMonomial d Q β.val j) ^ 2 :=
                add_le_add h1 h2
            _ = ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
                  ∑ j ∈ dyadicCube d Q.1 Q.2, ‖Pval j‖ ^ 2 := by
                rw [← mul_add, ← Finset.sum_add_distrib]
                exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (hsplit_norm j).symm)
      _ = ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
            ∑ j ∈ dyadicCube d Q.1 Q.2, (3 * (11 : ℝ) ^ n + 1)⁻¹ * ‖Pval j‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ *
            ∑ j ∈ supportCube d Q,
              whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) * ‖Pval j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub hcard_nn
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0, mul_zero]; exact norm_nonneg _
  · have hcs : (inner ℂ v (gramOp d Ω Q v)).re ≤ ‖v‖ * ‖gramOp d Ω Q v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm v (gramOp d Ω Q v))
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    nlinarith [hlower, hcs]

/-- Right-hand side moment vector of a lattice function `h` on `Q`. -/
private noncomputable def momentVec {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (h : (Fin n → ℤ) → ℂ) : EuclideanSpace ℂ {β // β ∈ polyIndexSet n d} :=
  WithLp.toLp 2 fun β ↦
    (((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
      ∑ j ∈ supportCube d Q, h j * (rescaledMonomial d Q β.val j : ℂ)

/-- Linear inverse of `gramOp d Ω Q` (when `Q ∈ whitneyCubes d Ω` and `n ≥ 1`). -/
private noncomputable def gramOpEquiv {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) :
    EuclideanSpace ℂ {β // β ∈ polyIndexSet n d} ≃ₗ[ℂ]
      EuclideanSpace ℂ {β // β ∈ polyIndexSet n d} := by
  have hinj : Function.Injective (gramOp d Ω Q) := by
    obtain ⟨cG, hcG_pos, hcG⟩ := exists_gramOp_coercive n d hn
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hcG Ω Q hQ v
    rw [hv, norm_zero] at hle
    have : ‖v‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp this
  exact LinearEquiv.ofBijective (gramOp d Ω Q)
    ⟨hinj, (LinearMap.injective_iff_surjective).mp hinj⟩

public section

/-- Weighted degree-`≤ d` polynomial projection `P = whitneyPolyProj hn d Ω hQ h` of a lattice
function `h` onto `span{e_β^Q}_{|β| ≤ d}` with respect to the smooth Whitney weight `η_Q`. -/
noncomputable def whitneyPolyProj {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) (h : (Fin n → ℤ) → ℂ) :
    (Fin n → ℤ) → ℂ := fun j ↦
  ∑ β : {β // β ∈ polyIndexSet n d},
    ((gramOpEquiv hn d Ω hQ).symm (momentVec d Q h)).ofLp β *
      (rescaledMonomial d Q β.val j : ℂ)

/-- Linearity of `whitneyPolyProj` under finite sums. -/
theorem whitneyPolyProj_sum {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    whitneyPolyProj hn d Ω hQ (fun i ↦ ∑ a ∈ s, F a i) j =
      ∑ a ∈ s, whitneyPolyProj hn d Ω hQ (F a) j := by
  unfold whitneyPolyProj
  have hmv : momentVec d Q (fun i ↦ ∑ a ∈ s, F a i) = ∑ a ∈ s, momentVec d Q (F a) := by
    ext β
    simp only [momentVec, WithLp.ofLp_toLp]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp [WithLp.ofLp_sum]
  rw [hmv, map_sum]
  have hof : ∀ β : {β // β ∈ polyIndexSet n d},
      (∑ a ∈ s, (gramOpEquiv hn d Ω hQ).symm (momentVec d Q (F a))).ofLp β =
        ∑ a ∈ s, ((gramOpEquiv hn d Ω hQ).symm (momentVec d Q (F a))).ofLp β := fun β ↦ by
    simp [WithLp.ofLp_sum]
  simp_rw [hof, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `whitneyPolyProj` vanishes identically on functions with zero moments of degree `≤ d`. -/
theorem whitneyPolyProj_eq_zero_of_moments_zero {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω)
    {h : (Fin n → ℤ) → ℂ}
    (hzero : ∀ β : Fin n → ℕ, ∑ l : Fin n, β l ≤ d →
      ∑ j ∈ supportCube d Q, MeasureTheory.latticeMultiPow j β * h j = 0) :
    whitneyPolyProj hn d Ω hQ h = 0 := by
  have hmv0 : momentVec d Q h = 0 := by
    ext ⟨β, hβ⟩
    simp only [momentVec, WithLp.ofLp_toLp, PiLp.zero_apply]
    have hpoly : MeasureTheory.IsLatticePolyOfDeg d
        (fun j : Fin n → ℤ ↦ (rescaledMonomial d Q β j : ℂ)) := by
      have hdeg := mem_polyIndexSet_iff.mp hβ
      refine MeasureTheory.isLatticePolyOfDeg_mono hdeg ?_
      simp_rw [rescaledMonomial_def]
      simp_rw [Complex.ofReal_prod]
      refine MeasureTheory.isLatticePolyOfDeg_prod Finset.univ fun l _ ↦ ?_
      have hlin : MeasureTheory.IsLatticePolyOfDeg 1 (fun j : Fin n → ℤ ↦
          ((((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) / (dyadicSide d Q.2 : ℝ) : ℝ) : ℂ)) := by
        have hrew : (fun j : Fin n → ℤ ↦
              ((((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
                (dyadicSide d Q.2 : ℝ) : ℝ) : ℂ)) =
            (((dyadicSide d Q.2 : ℝ)⁻¹ : ℝ) : ℂ) •
              ((fun j : Fin n → ℤ ↦ (j l : ℂ)) -
                fun _ ↦ ((dyadicCenter d Q.1 Q.2).ofLp l : ℂ)) := by
          ext j; simp [div_eq_inv_mul]
        rw [hrew]
        exact MeasureTheory.IsLatticePolyOfDeg.smul _
          (MeasureTheory.isLatticePolyOfDeg_sub (MeasureTheory.IsLatticePolyOfDeg.coord l le_rfl)
            (MeasureTheory.IsLatticePolyOfDeg.const _))
      have hpow_eq : (fun j : Fin n → ℤ ↦
          ((((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
            (dyadicSide d Q.2 : ℝ) : ℝ) : ℂ)) ^ β l =
          fun j : Fin n → ℤ ↦
            (((((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
              (dyadicSide d Q.2 : ℝ)) ^ β l : ℝ) : ℂ) := by
        ext j; simp [Pi.pow_apply]
      rw [← hpow_eq]
      simpa [mul_one] using MeasureTheory.isLatticePolyOfDeg_pow hlin (β l)
    obtain ⟨s, c, hs_deg, hs_eq⟩ := hpoly.exists_finset_coeff
    have hsum0 : ∑ j ∈ supportCube d Q, h j * (rescaledMonomial d Q β j : ℂ) = 0 := by
      have hrew : ∀ j, h j * (rescaledMonomial d Q β j : ℂ) =
          ∑ γ ∈ s, c γ * (MeasureTheory.latticeMultiPow j γ * h j) := fun j ↦ by
        have := congrFun hs_eq j
        rw [this, Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ by ring
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      rw [← Finset.mul_sum, hzero γ (hs_deg γ hγ), mul_zero]
    rw [hsum0, mul_zero]
  ext j
  simp [whitneyPolyProj, hmv0]

/-- Moment cancellation: `h - whitneyPolyProj * η_Q` annihilates all lattice monomials of
degree `≤ d`. -/
theorem sum_sub_whitneyPolyProj_mul_weight_eq_zero {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω)
    (h : (Fin n → ℤ) → ℂ) {β : Fin n → ℕ} (hβ : ∑ l : Fin n, β l ≤ d) :
    ∑ j ∈ supportCube d Q, MeasureTheory.latticeMultiPow j β *
      (h j - whitneyPolyProj hn d Ω hQ h j *
        (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ)) = 0 := by
  -- First prove cancellation against every rescaledMonomial d Q γ (|γ| ≤ d)
  have hres_zero : ∀ γ : {γ // γ ∈ polyIndexSet n d},
      ∑ j ∈ supportCube d Q, (rescaledMonomial d Q γ.val j : ℂ) *
        (h j - whitneyPolyProj hn d Ω hQ h j *
          (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ)) = 0 := by
    intro γ
    have happ := congrArg (fun w : EuclideanSpace ℂ {γ // γ ∈ polyIndexSet n d} ↦ w.ofLp γ)
      ((gramOpEquiv hn d Ω hQ).apply_symm_apply (momentVec d Q h))
    change (gramOp d Ω Q ((gramOpEquiv hn d Ω hQ).symm (momentVec d Q h))).ofLp γ =
      (momentVec d Q h).ofLp γ at happ
    simp only [gramOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at happ
    have hrhs_m : (momentVec d Q h).ofLp γ =
        (((dyadicCube d Q.1 Q.2).card : ℝ) : ℂ)⁻¹ *
          ∑ j ∈ supportCube d Q, h j * (rescaledMonomial d Q γ.val j : ℂ) := by
      simp [momentVec]
    rw [hrhs_m] at happ
    have hcard_ne : (((dyadicCube d Q.1 Q.2).card : ℝ) : ℂ)⁻¹ ≠ 0 := by
      refine inv_ne_zero ?_
      rw [Complex.ofReal_ne_zero, Nat.cast_ne_zero, card_dyadicCube]
      exact pow_ne_zero n (by linarith [dyadicSide_pos d Q.2])
    have heq := mul_left_cancel₀ hcard_ne happ
    have hrew : ∑ j ∈ supportCube d Q, (rescaledMonomial d Q γ.val j : ℂ) *
        (h j - whitneyPolyProj hn d Ω hQ h j *
          (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ)) =
      (∑ j ∈ supportCube d Q, h j * (rescaledMonomial d Q γ.val j : ℂ)) -
      ∑ j ∈ supportCube d Q,
        (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ) *
          (rescaledMonomial d Q γ.val j : ℂ) *
          (∑ δ : {δ // δ ∈ polyIndexSet n d},
            ((gramOpEquiv hn d Ω hQ).symm (momentVec d Q h)).ofLp δ *
              (rescaledMonomial d Q δ.val j : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by unfold whitneyPolyProj; ring
    rw [hrew, heq, sub_self]
  -- Expand latticeMultiPow j β = ∏ l, (c_Q l + L * ((j l - c_Q l) / L))^{β l} in rescaledMonomials
  let f_rem : (Fin n → ℤ) → ℂ := fun j ↦
    h j - whitneyPolyProj hn d Ω hQ h j *
      (whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) : ℂ)
  have hexp_mon : ∀ (j : Fin n → ℤ),
      MeasureTheory.latticeMultiPow j β =
        ∑ γ ∈ Fintype.piFinset (fun l : Fin n ↦ Finset.range (β l + 1)),
          (∏ l : Fin n, ((β l).choose (γ l) : ℂ) *
            ((dyadicCenter d Q.1 Q.2).ofLp l : ℂ) ^ (β l - γ l) *
            ((dyadicSide d Q.2 : ℝ) : ℂ) ^ (γ l)) *
          (rescaledMonomial d Q γ j : ℂ) := fun j ↦ by
    rw [MeasureTheory.latticeMultiPow_def]
    have hL_ne : ((dyadicSide d Q.2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : dyadicSide d Q.2 ≠ 0)
    have hcoord : ∀ l : Fin n, (j l : ℂ) ^ β l =
        ∑ k ∈ Finset.range (β l + 1),
          ((β l).choose k : ℂ) * ((dyadicCenter d Q.1 Q.2).ofLp l : ℂ) ^ (β l - k) *
            ((dyadicSide d Q.2 : ℝ) : ℂ) ^ k *
            ((((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
              (dyadicSide d Q.2 : ℝ) : ℝ) : ℂ) ^ k := fun l ↦ by
      have hL_r_ne : (dyadicSide d Q.2 : ℝ) ≠ 0 := by
        exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : dyadicSide d Q.2 ≠ 0)
      have hsplit_r : (j l : ℝ) =
          (dyadicSide d Q.2 : ℝ) *
            (((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) / (dyadicSide d Q.2 : ℝ)) +
          (dyadicCenter d Q.1 Q.2).ofLp l := by
        field_simp [hL_r_ne]; ring
      have hsplit : (j l : ℂ) =
          (((dyadicSide d Q.2 : ℝ) : ℂ) *
            ((((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
              (dyadicSide d Q.2 : ℝ) : ℝ) : ℂ)) +
          ((dyadicCenter d Q.1 Q.2).ofLp l : ℂ) := by
        exact_mod_cast hsplit_r
      rw [hsplit, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]; ring
    simp_rw [hcoord]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [rescaledMonomial_def]
    simp_rw [Complex.ofReal_prod, Complex.ofReal_pow, ← Finset.prod_mul_distrib]
  simp_rw [hexp_mon, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [Fintype.mem_piFinset] at hγ
  have hγ_mem : γ ∈ polyIndexSet n d := by
    rw [mem_polyIndexSet_iff]
    exact (Finset.sum_le_sum fun l _ ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hγ l))).trans hβ
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hres_zero ⟨γ, hγ_mem⟩, mul_zero]

/-- Uniform `ℓ^∞` bound on `whitneyPolyProj` on `supportCube d Q`. -/
theorem exists_norm_whitneyPolyProj_le (n d : ℕ) (hn : 1 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (Ω : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ) (hQ : Q ∈ whitneyCubes d Ω)
      (h : (Fin n → ℤ) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ β ∈ polyIndexSet n d,
        ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q, h i * (rescaledMonomial d Q β i : ℂ)‖ ≤ M) →
      ∀ j ∈ supportCube d Q, ‖whitneyPolyProj hn d Ω hQ h j‖ ≤ C * M := by
  obtain ⟨cG, hcG_pos, hcG⟩ := exists_gramOp_coercive n d hn
  let D : ℕ := (polyIndexSet n d).card
  let C : ℝ := ((D : ℝ) * (2 : ℝ) ^ d) / cG + 1
  refine ⟨C, by positivity, fun Ω Q hQ h M hM hbd j hj ↦ ?_⟩
  let v := (gramOpEquiv hn d Ω hQ).symm (momentVec d Q h)
  have hv_norm : ‖v‖ ≤ cG⁻¹ * ‖momentVec d Q h‖ := by
    have h1 := hcG Ω Q hQ v
    have happ : gramOp d Ω Q v = momentVec d Q h :=
      (gramOpEquiv hn d Ω hQ).apply_symm_apply (momentVec d Q h)
    rw [happ] at h1
    exact (le_inv_mul_iff₀ hcG_pos).mpr h1
  have hmv_norm : ‖momentVec d Q h‖ ≤ √(D : ℝ) * M := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    calc
      ∑ β : {β // β ∈ polyIndexSet n d}, ‖(momentVec d Q h).ofLp β‖ ^ 2
        ≤ ∑ _β : {β // β ∈ polyIndexSet n d}, M ^ 2 := Finset.sum_le_sum fun β _ ↦ by
          have h1 := hbd β.val β.property
          dsimp only [momentVec, WithLp.ofLp_toLp]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (D : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hres_bd : ∀ β ∈ polyIndexSet n d, |rescaledMonomial d Q β j| ≤ (2 : ℝ) ^ d := fun β hβ ↦ by
    rw [rescaledMonomial_def]
    rw [Finset.abs_prod]
    have hcoord : ∀ l : Fin n,
        |((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) / (dyadicSide d Q.2 : ℝ)| ≤ 2 := fun l ↦ by
      have hjl := MeasureTheory.mem_discreteSymmCube_iff_abs.mp (supportCube_def d Q ▸ hj) l
      have hL_even : 2 * (dyadicSide d Q.2 / 2) = dyadicSide d Q.2 := dyadicSide_even d Q.2
      have hhalf : ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) / 2 := by
        have : (2 : ℝ) * ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) := by
          exact_mod_cast hL_even
        linarith
      have hL_pos : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
        exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
      have habs_r : |(j l : ℝ) - (supportCenter d Q l : ℝ)| ≤ (dyadicSide d Q.2 : ℝ) := by
        exact_mod_cast hjl
      rw [dyadicCenter_apply, abs_div, abs_of_pos hL_pos]
      refine (div_le_iff₀ hL_pos).mpr ?_
      simp only [supportCenter_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, hhalf] at habs_r
      linarith
    calc
      ∏ l : Fin n, |(((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
          (dyadicSide d Q.2 : ℝ)) ^ β l|
        = ∏ l : Fin n, |((j l : ℝ) - (dyadicCenter d Q.1 Q.2).ofLp l) /
            (dyadicSide d Q.2 : ℝ)| ^ β l :=
          Finset.prod_congr rfl fun l _ ↦ abs_pow _ _
      _ ≤ ∏ l : Fin n, (2 : ℝ) ^ β l := by
          refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hcoord a) _) ih
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (2 : ℝ) ^ (∑ l : Fin n, β l) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (mem_polyIndexSet_iff.mp hβ)
  have hsum_v : ∑ β : {β // β ∈ polyIndexSet n d}, ‖v.ofLp β‖ ≤ √(D : ℝ) * ‖v‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : {β // β ∈ polyIndexSet n d} ↦ (1 : ℝ)) (fun β ↦ ‖v.ofLp β‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one] at hcs
    have hsq : √(∑ β : {β // β ∈ polyIndexSet n d}, ‖v.ofLp β‖ ^ 2) = ‖v‖ := by
      rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]
    rwa [hsq] at hcs
  calc
    ‖whitneyPolyProj hn d Ω hQ h j‖
      ≤ ∑ β : {β // β ∈ polyIndexSet n d},
          ‖v.ofLp β * (rescaledMonomial d Q β.val j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ β : {β // β ∈ polyIndexSet n d}, ‖v.ofLp β‖ * (2 : ℝ) ^ d := by
        refine Finset.sum_le_sum fun β _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hres_bd β.val β.property) (norm_nonneg _)
    _ = (∑ β : {β // β ∈ polyIndexSet n d}, ‖v.ofLp β‖) * (2 : ℝ) ^ d := (Finset.sum_mul _ _ _).symm
    _ ≤ (√(D : ℝ) * (cG⁻¹ * (√(D : ℝ) * M))) * (2 : ℝ) ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hsum_v.trans (mul_le_mul_of_nonneg_left (hv_norm.trans
          (mul_le_mul_of_nonneg_left hmv_norm (inv_nonneg.mpr hcG_pos.le))) (Real.sqrt_nonneg _))
    _ = (((D : ℝ) * (2 : ℝ) ^ d) / cG) * M := by
        have hsqrt : √(D : ℝ) * √(D : ℝ) = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
        rw [show (√(D : ℝ) * (cG⁻¹ * (√(D : ℝ) * M))) * (2 : ℝ) ^ d =
          ((√(D : ℝ) * √(D : ℝ)) * (2 : ℝ) ^ d * cG⁻¹) * M by ring, hsqrt, div_eq_mul_inv]
    _ ≤ C * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        dsimp only [C]; linarith

end

end WeightedPolyProj

end PaperLib

