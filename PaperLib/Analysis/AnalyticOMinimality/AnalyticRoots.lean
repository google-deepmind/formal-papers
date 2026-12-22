module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Analytic.Complexification.Weierstrass

/-!
# Universal `L^*`-Term Selection for Roots of Monic Real Polynomials

Proves that for every degree `d : ℕ`, there exists a universal finite family of
`Real.anDivRootFamily`-term functions `ρ : Fin R → (Fin d → ℝ) → ℝ` that hits every real root of
every monic degree-`d` polynomial `t ^ d + ∑ α : Fin d, c α * t ^ (α : ℕ) = 0`.

The proof proceeds by strong induction on `d` using:
1. Tschirnhaus shift eliminating the degree `d - 1` coefficient.
2. Root-norm rescaling via `Real.nthRootUnaryFun` and `Real.wResDivFun`, mapping every
   nontrivial depressed polynomial into a compact normalized locus `K_{j₀}` inside
   `Real.unitCube (d - 1) × [-2, 2]`.
3. Purely algebraic multiplicity bound `1 ≤ m₀ < d` at every point of `K_{j₀}`, followed by
   real Weierstrass preparation (`AnalyticAt.exists_weierstrassPreparation_real`) and compactness.

## Main declarations

- `FirstOrder.Language.exists_fin_termFun_monic_roots`: universal finite `Real.anDivRootFamily`
  term cover for all real roots of monic degree-`d` polynomials.
-/

@[expose] public section

open Filter Topology

namespace FirstOrder.Language

/-! ### 1. Finite Tuple Merging Helpers for `IsTermFun` -/

private lemma exists_fin_termFun_concat {F : Real.FunctionFamily} {k : ℕ}
    {P₁ P₂ : (Fin k → ℝ) → ℝ → Prop}
    (h₁ : ∃ (R₁ : ℕ) (ρ₁ : Fin R₁ → (Fin k → ℝ) → ℝ),
      (∀ r, IsTermFun F (ρ₁ r)) ∧ ∀ c t, P₁ c t → ∃ r, ρ₁ r c = t)
    (h₂ : ∃ (R₂ : ℕ) (ρ₂ : Fin R₂ → (Fin k → ℝ) → ℝ),
      (∀ r, IsTermFun F (ρ₂ r)) ∧ ∀ c t, P₂ c t → ∃ r, ρ₂ r c = t) :
    ∃ (R : ℕ) (ρ : Fin R → (Fin k → ℝ) → ℝ),
      (∀ r, IsTermFun F (ρ r)) ∧ ∀ c t, P₁ c t ∨ P₂ c t → ∃ r, ρ r c = t := by
  rcases h₁ with ⟨R₁, ρ₁, hρ₁, hc₁⟩
  rcases h₂ with ⟨R₂, ρ₂, hρ₂, hc₂⟩
  refine ⟨R₁ + R₂, Fin.addCases ρ₁ ρ₂, fun r ↦ ?_, fun c t h ↦ ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
    · simpa using hρ₁ a
    · simpa using hρ₂ b
  · rcases h with h | h
    · obtain ⟨a, ha⟩ := hc₁ c t h
      exact ⟨Fin.castAdd R₂ a, by simpa using ha⟩
    · obtain ⟨b, hb⟩ := hc₂ c t h
      exact ⟨Fin.natAdd R₁ b, by simpa using hb⟩

private lemma exists_fin_termFun_biUnion {F : Real.FunctionFamily} {ι : Type*} {k : ℕ}
    (s : Finset ι) {P : ι → (Fin k → ℝ) → ℝ → Prop}
    (h : ∀ i ∈ s, ∃ (R : ℕ) (ρ : Fin R → (Fin k → ℝ) → ℝ),
      (∀ r, IsTermFun F (ρ r)) ∧ ∀ c t, P i c t → ∃ r, ρ r c = t) :
    ∃ (R : ℕ) (ρ : Fin R → (Fin k → ℝ) → ℝ),
      (∀ r, IsTermFun F (ρ r)) ∧ ∀ c t, (∃ i ∈ s, P i c t) → ∃ r, ρ r c = t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun r ↦ Fin.elim0 r, fun _ _ ⟨_, hi, _⟩ ↦ by simp at hi⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rcases exists_fin_termFun_concat h1 h2 with ⟨R, ρ, hρ, hc⟩
    refine ⟨R, ρ, hρ, fun c t ⟨i, hi, hP⟩ ↦ hc c t ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hP
    · exact Or.inr ⟨i, his, hP⟩

/-! ### 2. Tschirnhaus Shift, Cauchy Bound, and Multiplicity Bound -/

/-- Explicit binomial coefficients of the depressed monic polynomial obtained from
`t ^ d + ∑ α : Fin d, c α * t ^ α` by substituting `t = w - c(d - 1) / d`. -/
private noncomputable def tschirnhausCoeff (d : ℕ) (j : Fin (d - 1)) (c : Fin d → ℝ) : ℝ :=
  let s : ℝ := c ⟨d - 1, by have := j.isLt; omega⟩ / (d : ℝ)
  ((d.choose (j : ℕ) : ℝ) * (-s) ^ (d - (j : ℕ))) +
    ∑ α : Fin d,
      if (j : ℕ) ≤ (α : ℕ) then
        c α * (((α : ℕ).choose (j : ℕ) : ℝ) * (-s) ^ ((α : ℕ) - (j : ℕ)))
      else 0

private lemma isTermFun_tschirnhausCoeff {d : ℕ} (hd : 2 ≤ d) (j : Fin (d - 1)) :
    IsTermFun Real.anDivRootFamily (tschirnhausCoeff d j) := by
  have hs : IsTermFun Real.anDivRootFamily
      (fun c : Fin d → ℝ ↦ -(c ⟨d - 1, by omega⟩ / (d : ℝ))) :=
    (((IsTermFun.proj ⟨d - 1, by omega⟩).mul (IsTermFun.const ((d : ℝ)⁻¹))).neg).of_eq
      (by ext c; ring)
  have h1 : IsTermFun Real.anDivRootFamily
      (fun c : Fin d → ℝ ↦ (d.choose (j : ℕ) : ℝ) * (-(c ⟨d - 1, by omega⟩ / (d : ℝ))) ^
        (d - (j : ℕ))) :=
    (IsTermFun.const _).mul (hs.pow _)
  have h2 : IsTermFun Real.anDivRootFamily
      (fun c : Fin d → ℝ ↦ ∑ α : Fin d,
        if (j : ℕ) ≤ (α : ℕ) then
          c α * (((α : ℕ).choose (j : ℕ) : ℝ) *
            (-(c ⟨d - 1, by omega⟩ / (d : ℝ))) ^ ((α : ℕ) - (j : ℕ)))
        else 0) := by
    refine IsTermFun.sum Finset.univ _ fun α _ ↦ ?_
    by_cases hle : (j : ℕ) ≤ (α : ℕ)
    · simp only [hle, ↓reduceIte]
      exact (IsTermFun.proj α).mul ((IsTermFun.const _).mul (hs.pow _))
    · simp only [hle, ↓reduceIte]
      exact IsTermFun.zero
  exact h1.add h2

private lemma tschirnhaus_identity {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) (w : ℝ) :
    let s : ℝ := c ⟨d - 1, by omega⟩ / (d : ℝ)
    w ^ d + ∑ j : Fin (d - 1), tschirnhausCoeff d j c * w ^ (j : ℕ) =
      (w - s) ^ d + ∑ α : Fin d, c α * (w - s) ^ (α : ℕ) := by
  intro s
  have hd_pos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpow : ∀ n : ℕ, (w - s) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-s) ^ (n - k)) * w ^ k := by
    intro n
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  -- Expand RHS via the binomial theorem and collect coefficients of `w ^ k` for `k ≤ d`.
  have hrhs1 : (w - s) ^ d =
      w ^ d + (d : ℝ) * (-s) * w ^ (d - 1) +
        ∑ j : Fin (d - 1), ((d.choose (j : ℕ) : ℝ) * (-s) ^ (d - (j : ℕ))) * w ^ (j : ℕ) := by
    rw [hpow d, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, one_mul]
    have hd1 : d = (d - 1) + 1 := by omega
    rw [show Finset.range d = Finset.range ((d - 1) + 1) by rw [← hd1], Finset.sum_range_succ]
    have hsub1 : d - (d - 1) = 1 := by omega
    have hch1 : d.choose (d - 1) = d := by
      rw [Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1), Nat.choose_one_right]
    rw [hsub1, pow_one, hch1, ← Fin.sum_univ_eq_sum_range]
    ring
  have hrhs2 : ∑ α : Fin d, c α * (w - s) ^ (α : ℕ) =
      c ⟨d - 1, by omega⟩ * w ^ (d - 1) +
        ∑ j : Fin (d - 1), (∑ α : Fin d,
          (if (j : ℕ) ≤ (α : ℕ) then
            c α * (((α : ℕ).choose (j : ℕ) : ℝ) * (-s) ^ ((α : ℕ) - (j : ℕ)))
          else 0)) * w ^ (j : ℕ) := by
    have hterm : ∀ α : Fin d, c α * (w - s) ^ (α : ℕ) =
        ∑ k ∈ Finset.range d,
          if k ≤ (α : ℕ) then
            (c α * (((α : ℕ).choose k : ℝ) * (-s) ^ ((α : ℕ) - k))) * w ^ k
          else 0 := by
      intro α
      rw [hpow (α : ℕ), Finset.mul_sum]
      have hsub : Finset.range ((α : ℕ) + 1) ⊆ Finset.range d :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle : k ≤ (α : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hle, ↓reduceIte]; ring
      · intro k _ hk
        have hnot : ¬ k ≤ (α : ℕ) := fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [hnot]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hd1 : d = (d - 1) + 1 := by omega
    rw [show Finset.range d = Finset.range ((d - 1) + 1) by rw [← hd1], Finset.sum_range_succ]
    have hlast : ∑ α : Fin d,
        (if d - 1 ≤ (α : ℕ) then
          (c α * (((α : ℕ).choose (d - 1) : ℝ) * (-s) ^ ((α : ℕ) - (d - 1)))) * w ^ (d - 1)
        else 0) = c ⟨d - 1, by omega⟩ * w ^ (d - 1) := by
      rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
      · simp
      · intro α _ hne
        have hlt : (α : ℕ) < d - 1 := by
          have : (α : ℕ) ≠ d - 1 := fun h ↦ hne (Fin.ext h)
          omega
        simp [not_le.mpr hlt]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlast, ← Fin.sum_univ_eq_sum_range]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hle : (j : ℕ) ≤ (α : ℕ) <;> simp [hle]
  rw [hrhs1, hrhs2]
  have hcancel : (d : ℝ) * (-s) * w ^ (d - 1) + c ⟨d - 1, by omega⟩ * w ^ (d - 1) = 0 := by
    dsimp only [s]
    field_simp [hd_pos]
    ring
  have hsum : ∑ j : Fin (d - 1), tschirnhausCoeff d j c * w ^ (j : ℕ) =
      (∑ j : Fin (d - 1), ((d.choose (j : ℕ) : ℝ) * (-s) ^ (d - (j : ℕ))) * w ^ (j : ℕ)) +
      (∑ j : Fin (d - 1), (∑ α : Fin d,
        if (j : ℕ) ≤ (α : ℕ) then
          c α * (((α : ℕ).choose (j : ℕ) : ℝ) * (-s) ^ ((α : ℕ) - (j : ℕ)))
        else 0) * w ^ (j : ℕ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [tschirnhausCoeff]
    ring
  rw [hsum]
  linarith

/-- Cauchy root bound: every root of a monic polynomial with coefficients in `[-1, 1]` satisfies
`|u| ≤ 2`. -/
private lemma abs_le_two_of_monic_unitCube {d : ℕ} (hd : 2 ≤ d)
    {c' : Fin (d - 1) → ℝ} (hc' : c' ∈ Real.unitCube (d - 1)) {u : ℝ}
    (hroot : u ^ d + ∑ j : Fin (d - 1), c' j * u ^ (j : ℕ) = 0) :
    |u| ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hu1 : 1 < |u| := by linarith
  have hpos : 0 < |u| - 1 := by linarith
  have hpow_eq : u ^ d = -(∑ j : Fin (d - 1), c' j * u ^ (j : ℕ)) := by linarith
  have hle1 : |u| ^ d ≤ ∑ j : Fin (d - 1), |u| ^ (j : ℕ) := by
    calc |u| ^ d = |u ^ d| := (abs_pow u d).symm
      _ = |∑ j : Fin (d - 1), c' j * u ^ (j : ℕ)| := by rw [hpow_eq, abs_neg]
      _ ≤ ∑ j : Fin (d - 1), |c' j * u ^ (j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (d - 1), |u| ^ (j : ℕ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_pow]
          have hcj : |c' j| ≤ 1 := abs_le.mpr ((Real.mem_unitCube_iff.mp hc') j)
          nlinarith [pow_nonneg (abs_nonneg u) (j : ℕ)]
  have hle2 : ∑ j : Fin (d - 1), |u| ^ (j : ℕ) ≤ ∑ k ∈ Finset.range d, |u| ^ k := by
    rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ pow_nonneg (abs_nonneg u) _
  have hgeom : (∑ k ∈ Finset.range d, |u| ^ k) * (|u| - 1) = |u| ^ d - 1 := by
    simpa [mul_comm] using geom_sum_mul |u| d
  have hmul : |u| ^ d * (|u| - 1) ≤ |u| ^ d - 1 := by
    calc |u| ^ d * (|u| - 1)
        ≤ (∑ k ∈ Finset.range d, |u| ^ k) * (|u| - 1) :=
          mul_le_mul_of_nonneg_right (hle1.trans hle2) hpos.le
      _ = |u| ^ d - 1 := hgeom
  have hgt_mul : |u| ^ d < |u| ^ d * (|u| - 1) := by
    have hpow_pos : 0 < |u| ^ d := pow_pos (by linarith) d
    nlinarith
  linarith

/-- For any depressed monic degree-`d` polynomial (`d ≥ 2`) with at least one nonzero coefficient
`c' j₀ ≠ 0`, every real root `u₀` has analytic multiplicity `1 ≤ m₀ < d`. -/
private lemma exists_analyticOrderAt_lt_degree {d : ℕ} (hd : 2 ≤ d)
    (c' : Fin (d - 1) → ℝ) (j₀ : Fin (d - 1)) (hc'j₀ : c' j₀ ≠ 0) (u₀ : ℝ)
    (hroot : u₀ ^ d + ∑ j : Fin (d - 1), c' j * u₀ ^ (j : ℕ) = 0) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ m₀ < d ∧
      analyticOrderAt (fun u : ℝ ↦ u ^ d + ∑ j : Fin (d - 1), c' j * u ^ (j : ℕ)) u₀ = m₀ := by
  let p : Polynomial ℝ :=
    Polynomial.X ^ d + ∑ j : Fin (d - 1), Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ)
  have hp_eval : ∀ u : ℝ, p.eval u = u ^ d + ∑ j : Fin (d - 1), c' j * u ^ (j : ℕ) := fun u ↦ by
    change Polynomial.evalRingHom u p = _
    simp only [p, map_add, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C]
  have hp_coeff : ∀ k : ℕ, p.coeff k =
      (if k = d then (1 : ℝ) else 0) +
        if h : k < d - 1 then c' ⟨k, h⟩ else 0 := fun k ↦ by
    have hsum_coeff : (∑ j : Fin (d - 1), Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ)).coeff k =
        ∑ j : Fin (d - 1), (Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ)).coeff k :=
      map_sum (Polynomial.lcoeff ℝ k) _ _
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    congr 1
    by_cases hk : k < d - 1
    · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin (d - 1))]
      · simp
      · intro j _ hne
        have : k ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hk, Finset.sum_eq_zero]
      intro j _
      have : k ≠ (j : ℕ) := by omega
      simp [this]
  have hp_natDeg : p.natDegree = d := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_of_degree_le (Polynomial.degree_add_le _ _ |>.trans
        (max_le (Polynomial.degree_X_pow_le d) ?_))
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      exact (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (c' j)).trans
        (WithBot.coe_le_coe.mpr (show (j : ℕ) ≤ d by omega))
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hp_coeff d]
      have hnot : ¬ d < d - 1 := by omega
      simp [hnot]
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_natDeg, hp_coeff d]
    have hnot : ¬ d < d - 1 := by omega
    simp [hnot]
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  set m₀ : ℕ := p.rootMultiplicity u₀ with hm₀_def
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp_ne u₀
  rw [← hm₀_def] at hpq
  have hq_ne0 : q.eval u₀ ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.eval_zero] at hq_ne0; exact hq_ne0 rfl
  have hP_an : AnalyticAt ℝ
      (fun u : ℝ ↦ u ^ d + ∑ j : Fin (d - 1), c' j * u ^ (j : ℕ)) u₀ :=
    (analyticAt_id.pow d).add (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      analyticAt_const.mul (analyticAt_id.pow (j : ℕ)))
  have hq_an : AnalyticAt ℝ (fun u : ℝ ↦ q.eval u) u₀ := by
    have heq : (fun u : ℝ ↦ q.eval u) =
        fun u : ℝ ↦ ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * u ^ k := by
      ext u; exact Polynomial.eval_eq_sum_range (p := q) u
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)
  have hord : analyticOrderAt
      (fun u : ℝ ↦ u ^ d + ∑ j : Fin (d - 1), c' j * u ^ (j : ℕ)) u₀ = m₀ := by
    rw [hP_an.analyticOrderAt_eq_natCast]
    refine ⟨fun u ↦ q.eval u, hq_an, hq_ne0, Filter.Eventually.of_forall fun u ↦ ?_⟩
    rw [← hp_eval u, hpq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    simp [smul_eq_mul]
  have hm₀_pos : 1 ≤ m₀ :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr (by rw [Polynomial.IsRoot, hp_eval]; exact hroot)
  have hdeg_sum : d = m₀ + q.natDegree := by
    have hmon_pow : ((Polynomial.X - Polynomial.C u₀) ^ m₀).Monic :=
      (Polynomial.monic_X_sub_C u₀).pow m₀
    have h1 : p.natDegree = ((Polynomial.X - Polynomial.C u₀) ^ m₀).natDegree + q.natDegree := by
      rw [hpq, Polynomial.natDegree_mul hmon_pow.ne_zero hq_ne]
    rw [hp_natDeg, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
    exact h1
  have hm₀_lt : m₀ < d := by
    by_contra hge
    have hm_eq : m₀ = d := by omega
    have hq_deg0 : q.natDegree = 0 := by omega
    have hq_eqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hq_lc : q.coeff 0 = 1 := by
      have hlc : p.leadingCoeff = 1 := hp_monic
      rw [hpq, hm_eq, Polynomial.leadingCoeff_mul,
        ((Polynomial.monic_X_sub_C u₀).pow d).leadingCoeff, one_mul,
        Polynomial.leadingCoeff, hq_deg0] at hlc
      exact hlc
    have hp_pow : p = (Polynomial.X - Polynomial.C u₀) ^ d := by
      rw [hpq, hm_eq, hq_eqC, hq_lc, map_one, mul_one]
    by_cases hu0 : u₀ = 0
    · rw [hu0, map_zero, sub_zero] at hp_pow
      have hcj := congrArg (fun r : Polynomial ℝ ↦ r.coeff (j₀ : ℕ)) hp_pow
      rw [hp_coeff (j₀ : ℕ), Polynomial.coeff_X_pow] at hcj
      have hne1 : (j₀ : ℕ) ≠ d := by omega
      have hlt1 : (j₀ : ℕ) < d - 1 := j₀.isLt
      simp only [hne1, ↓reduceIte, zero_add, hlt1, ↓reduceDIte, Fin.eta] at hcj
      exact hc'j₀ hcj
    · have hcd1 := congrArg (fun r : Polynomial ℝ ↦ r.coeff (d - 1)) hp_pow
      rw [hp_coeff (d - 1)] at hcd1
      have hne1 : d - 1 ≠ d := by omega
      have hnotlt : ¬ d - 1 < d - 1 := lt_irrefl _
      simp only [hne1, ↓reduceIte, hnotlt, ↓reduceDIte, add_zero] at hcd1
      have hpow_coeff : ((Polynomial.X - Polynomial.C u₀) ^ d).coeff (d - 1) =
          -(d : ℝ) * u₀ := by
        rw [sub_eq_add_neg, add_pow]
        change (Polynomial.lcoeff ℝ (d - 1)) _ = _
        rw [map_sum]
        rw [Finset.sum_eq_single (d - 1)]
        · change (Polynomial.X ^ (d - 1) * (-Polynomial.C u₀) ^ (d - (d - 1)) *
            ((d.choose (d - 1) : ℕ) : Polynomial ℝ)).coeff (d - 1) = _
          have hsub1 : d - (d - 1) = 1 := by omega
          have hch1 : d.choose (d - 1) = d := by
            rw [Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1), Nat.choose_one_right]
          rw [hsub1, pow_one, hch1, ← map_neg, ← Polynomial.C_eq_natCast]
          have hmul : Polynomial.X ^ (d - 1) * Polynomial.C (-u₀) * Polynomial.C (d : ℝ) =
              Polynomial.C (-(d : ℝ) * u₀) * Polynomial.X ^ (d - 1) := by
            rw [mul_assoc, ← map_mul, mul_comm]; congr 1; congr 1; ring
          rw [hmul, Polynomial.coeff_C_mul_X_pow]
          simp
        · intro k hk hkne
          change (Polynomial.X ^ k * (-Polynomial.C u₀) ^ (d - k) *
            ((d.choose k : ℕ) : Polynomial ℝ)).coeff (d - 1) = 0
          rw [← map_neg, ← map_pow, ← Polynomial.C_eq_natCast]
          have hmul : Polynomial.X ^ k * Polynomial.C ((-u₀) ^ (d - k)) *
              Polynomial.C (d.choose k : ℝ) =
              Polynomial.C ((-u₀) ^ (d - k) * (d.choose k : ℝ)) * Polynomial.X ^ k := by
            rw [mul_assoc, ← map_mul, mul_comm]
          rw [hmul, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ (hkne h.symm).elim)]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      rw [hpow_coeff] at hcd1
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hmul0 : (d : ℝ) * u₀ = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).elim hd_ne hu0
  exact ⟨m₀, hm₀_pos, hm₀_lt, hord⟩

/-! ### 3. Universal Finite `L^*`-Term Cover for Monic Polynomial Roots -/

/-- **Universal Monic-Root Selection**: for every `d : ℕ`, there is a finite family of
`Real.anDivRootFamily`-term functions `ρ : Fin R → (Fin d → ℝ) → ℝ` such that every real root `t`
of `t ^ d + ∑ α : Fin d, c α * t ^ α = 0` equals `ρ r c` for some `r : Fin R`. -/
theorem exists_fin_termFun_monic_roots :
    ∀ d : ℕ, ∃ (R : ℕ) (ρ : Fin R → (Fin d → ℝ) → ℝ),
      (∀ r, IsTermFun Real.anDivRootFamily (ρ r)) ∧
      ∀ (c : Fin d → ℝ) (t : ℝ),
        t ^ d + ∑ α : Fin d, c α * t ^ (α : ℕ) = 0 →
          ∃ r : Fin R, ρ r c = t := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d'
    · -- `d = 0`: `t ^ 0 = 1 ≠ 0`.
      refine ⟨0, Fin.elim0, fun r ↦ Fin.elim0 r, fun _ t ht ↦ ?_⟩
      simp at ht
    · -- `d = 1`: `t + c 0 = 0 ⇒ t = -c 0`.
      refine ⟨1, fun _ c ↦ -c 0, fun _ ↦ (IsTermFun.proj 0).neg, fun c t ht ↦ ⟨0, ?_⟩⟩
      simp at ht
      linarith
    · -- `d = d' + 2 ≥ 2`.
      set d : ℕ := d' + 2
      have hd : 2 ≤ d := by omega
      -- Step 1: for each `j₀ : Fin (d - 1)`, cover roots on the compact normalized locus `K_{j₀}`.
      have hnorm : ∀ j₀ : Fin (d - 1),
          ∃ (R₀ : ℕ) (σ : Fin R₀ → (Fin (d - 1) → ℝ) → ℝ),
            (∀ r, IsTermFun Real.anDivRootFamily (σ r)) ∧
            ∀ (c' : Fin (d - 1) → ℝ) (u : ℝ),
              c' ∈ Real.unitCube (d - 1) → |c' j₀| = 1 →
              u ^ d + ∑ j : Fin (d - 1), c' j * u ^ (j : ℕ) = 0 →
                ∃ r : Fin R₀, σ r c' = u := by
        intro j₀
        let P : (Fin (d - 1) → ℝ) × ℝ → ℝ :=
          fun pt ↦ pt.2 ^ d + ∑ j : Fin (d - 1), pt.1 j * pt.2 ^ (j : ℕ)
        have hP_an : ∀ pt : (Fin (d - 1) → ℝ) × ℝ, AnalyticAt ℝ P pt := fun pt ↦
          (analyticAt_snd.pow d).add (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
            (((ContinuousLinearMap.proj (R := ℝ) j).comp
              (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)).analyticAt pt).mul
              (analyticAt_snd.pow (j : ℕ)))
        let K : Set ((Fin (d - 1) → ℝ) × ℝ) :=
          {pt | pt.1 ∈ Real.unitCube (d - 1) ∧ pt.2 ∈ Set.Icc (-2 : ℝ) 2 ∧
            |pt.1 j₀| = 1 ∧ P pt = 0}
        have hK_comp : IsCompact K := by
          have hbox : IsCompact (Real.unitCube (d - 1) ×ˢ Set.Icc (-2 : ℝ) 2) := by
            rw [Real.unitCube_def]
            exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
          have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun pt ↦
            (hP_an pt).continuousAt
          have hcl : IsClosed ({pt : (Fin (d - 1) → ℝ) × ℝ | |pt.1 j₀| = 1} ∩
              {pt : (Fin (d - 1) → ℝ) × ℝ | P pt = 0}) :=
            (isClosed_eq ((continuous_apply j₀).comp continuous_fst).abs continuous_const).inter
              (isClosed_eq hP_cont continuous_const)
          have hKeq : K = (Real.unitCube (d - 1) ×ˢ Set.Icc (-2 : ℝ) 2) ∩
              ({pt : (Fin (d - 1) → ℝ) × ℝ | |pt.1 j₀| = 1} ∩
               {pt : (Fin (d - 1) → ℝ) × ℝ | P pt = 0}) := by
            ext pt; simp [K]; tauto
          rw [hKeq]
          exact hbox.inter_right hcl
        have hloc : ∀ pt : K, ∃ (U : Set ((Fin (d - 1) → ℝ) × ℝ))
            (Rloc : ℕ) (σloc : Fin Rloc → (Fin (d - 1) → ℝ) → ℝ),
            IsOpen U ∧ pt.val ∈ U ∧
            (∀ r, IsTermFun Real.anDivRootFamily (σloc r)) ∧
            ∀ q ∈ U, P q = 0 → ∃ r : Fin Rloc, σloc r q.1 = q.2 := by
          rintro ⟨⟨c'₀, u₀⟩, hc'₀, _, habs1, hroot₀⟩
          have hne0 : c'₀ j₀ ≠ 0 := by
            intro h0; dsimp only at habs1; rw [h0, abs_zero] at habs1; norm_num at habs1
          obtain ⟨m₀, _, hm₀_lt, hord⟩ :=
            exists_analyticOrderAt_lt_degree hd c'₀ j₀ hne0 u₀ hroot₀
          obtain ⟨a, Ufun, ha_an, _, hU_an, hU0, hfac⟩ :=
            (hP_an (c'₀, u₀)).exists_weierstrassPreparation_real hord
          have hnhds : ∀ᶠ q : (Fin (d - 1) → ℝ) × ℝ in 𝓝 (c'₀, u₀),
              (∀ α : Fin m₀, AnalyticAt ℝ (a α) q.1) ∧ Ufun q ≠ 0 ∧
              P q = (TauCeti.Polynomial.monicOfCoeff fun α ↦ a α q.1).eval (q.2 - u₀) * Ufun q :=
            ((continuous_fst.tendsto (c'₀, u₀)).eventually
              (eventually_all.mpr fun α ↦ (ha_an α).eventually_analyticAt)).and
              ((hU_an.continuousAt.eventually_ne hU0).and hfac)
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
          rcases hnhds with ⟨Pc, hPc, Pu, hPu, hPcu⟩
          obtain ⟨εc, hεc, hball_c⟩ := Metric.mem_nhds_iff.mp hPc
          obtain ⟨εu, hεu, hball_u⟩ := Metric.mem_nhds_iff.mp hPu
          let rc : ℝ := εc / 2
          have hrc : 0 < rc := half_pos hεc
          let aB : Fin (d - 1) → ℝ := fun j ↦ c'₀ j - rc
          let bB : Fin (d - 1) → ℝ := fun j ↦ c'₀ j + rc
          have hB_sub : Real.compactBox aB bB ⊆ {c' | Pc c'} := fun c' hc' ↦ by
            refine hball_c ?_
            rw [Metric.mem_ball, dist_pi_lt_iff hεc]
            intro j
            have hcj := (Real.mem_compactBox_iff.mp hc') j
            rw [Real.dist_eq, abs_lt]
            dsimp only [aB, bB, rc] at hcj
            constructor <;> linarith
          have ha_box : ∀ α : Fin m₀, AnalyticOnNhd ℝ (a α) (Real.compactBox aB bB) :=
            fun α c' hc' ↦ (hPcu (hB_sub hc') (hball_u (Metric.mem_ball_self hεu))).1 α
          choose Ta hTa_term hTa_eq using fun α ↦
            IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (ha_box α)
          obtain ⟨R', ρ', hρ'_term, hρ'_cov⟩ := ih m₀ hm₀_lt
          let Vc : Set (Fin (d - 1) → ℝ) :=
            Set.pi Set.univ fun j ↦ Set.Ioo (aB j) (bB j)
          let Vu : Set ℝ := Set.Ioo (u₀ - εu) (u₀ + εu)
          refine ⟨Vc ×ˢ Vu, R', fun r c' ↦ u₀ + ρ' r (fun α ↦ Ta α c'),
            (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).prod isOpen_Ioo,
            ⟨fun j _ ↦ ⟨by dsimp [aB]; linarith, by dsimp [bB]; linarith⟩,
              ⟨by linarith, by linarith⟩⟩,
            fun r ↦ (IsTermFun.const u₀).add ((hρ'_term r).comp Ta fun α ↦
              (hTa_term α).mono Real.restrictedAnalyticFamily_subset_anDivRootFamily),
            fun ⟨c', u⟩ ⟨hc'V, huV⟩ hPq ↦ ?_⟩
          have hc'B : c' ∈ Real.compactBox aB bB :=
            Real.mem_compactBox_iff.mpr fun j ↦
              ⟨(hc'V j (Set.mem_univ j)).1.le, (hc'V j (Set.mem_univ j)).2.le⟩
          have hu_ball : u ∈ Metric.ball u₀ εu := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [huV.1], by linarith [huV.2]⟩
          have hprop := hPcu (hB_sub hc'B) (hball_u hu_ball)
          have hpoly0 :
              (TauCeti.Polynomial.monicOfCoeff fun α ↦ a α c').eval (u - u₀) = 0 :=
            (mul_eq_zero.mp (hprop.2.2.symm.trans hPq)).resolve_right hprop.2.1
          rw [TauCeti.Polynomial.eval_monicOfCoeff] at hpoly0
          have hTa_root : (u - u₀) ^ m₀ +
              ∑ α : Fin m₀, Ta α c' * (u - u₀) ^ (α : ℕ) = 0 := by
            simpa only [fun α ↦ hTa_eq α hc'B] using hpoly0
          obtain ⟨r, hr⟩ := hρ'_cov (fun α ↦ Ta α c') (u - u₀) hTa_root
          exact ⟨r, by linarith⟩
        choose U Rloc σloc hUopen hptU hσterm hσcov using hloc
        obtain ⟨Sfin, hSfin⟩ := hK_comp.elim_finite_subcover U hUopen
          (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hptU ⟨p, hp⟩⟩)
        have hbi := exists_fin_termFun_biUnion (F := Real.anDivRootFamily) Sfin
          (P := fun pt c' u ↦ (c', u) ∈ U pt ∧ P (c', u) = 0)
          (fun pt _ ↦ ⟨Rloc pt, σloc pt, hσterm pt, fun c' u ⟨hU, hP⟩ ↦ hσcov pt (c', u) hU hP⟩)
        rcases hbi with ⟨R₀, σ, hσ_term, hσ_cov⟩
        refine ⟨R₀, σ, hσ_term, fun c' u hc' habs1 hroot ↦ ?_⟩
        have hu2 : u ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp (abs_le_two_of_monic_unitCube hd hc' hroot)
        have hmemK : (c', u) ∈ K := ⟨hc', hu2, habs1, hroot⟩
        have hcov := hSfin hmemK
        simp only [Set.mem_iUnion] at hcov
        rcases hcov with ⟨pt, hptS, hUpt⟩
        exact hσ_cov c' u ⟨pt, hptS, hUpt, hroot⟩
      choose Rnorm σnorm hσnorm_term hσnorm_cov using hnorm
      -- Step 2: combine `w = 0` candidate with rescaled candidates for each `(j₀, sgn)`.
      let shift : (Fin d → ℝ) → ℝ := fun c ↦ c ⟨d - 1, by omega⟩ / (d : ℝ)
      have hshift_term : IsTermFun Real.anDivRootFamily shift :=
        ((IsTermFun.proj ⟨d - 1, by omega⟩).mul (IsTermFun.const ((d : ℝ)⁻¹))).of_eq
          (by ext c; dsimp only [shift]; ring)
      have hzero_cand : ∃ (R : ℕ) (ρ : Fin R → (Fin d → ℝ) → ℝ),
          (∀ r, IsTermFun Real.anDivRootFamily (ρ r)) ∧
          ∀ c t, (t + shift c = 0) → ∃ r, ρ r c = t :=
        ⟨1, fun _ c ↦ -shift c, fun _ ↦ hshift_term.neg, fun c t ht ↦ ⟨0, by linarith⟩⟩
      have hbranch : ∀ idx ∈ (Finset.univ : Finset (Fin (d - 1) × Bool)),
          ∃ (R : ℕ) (ρ : Fin R → (Fin d → ℝ) → ℝ),
            (∀ r, IsTermFun Real.anDivRootFamily (ρ r)) ∧
            ∀ c t,
              ((t + shift c) ^ d +
                ∑ j : Fin (d - 1), tschirnhausCoeff d j c * (t + shift c) ^ (j : ℕ) = 0) ∧
              (0 < if idx.2 then tschirnhausCoeff d idx.1 c else -tschirnhausCoeff d idx.1 c) ∧
              (∀ j : Fin (d - 1),
                |tschirnhausCoeff d j c| ^ ((d - (j : ℕ) : ℝ)⁻¹) ≤
                  |tschirnhausCoeff d idx.1 c| ^ ((d - (idx.1 : ℕ) : ℝ)⁻¹)) →
              ∃ r, ρ r c = t := by
        rintro ⟨j₀, sgn⟩ _
        let k₀ : ℕ := d - (j₀ : ℕ)
        have hk₀ : 1 ≤ k₀ := by omega
        let bSigned : (Fin d → ℝ) → ℝ := fun c ↦
          if sgn then tschirnhausCoeff d j₀ c else -tschirnhausCoeff d j₀ c
        have hbSigned_term : IsTermFun Real.anDivRootFamily bSigned := by
          cases sgn
          · exact (isTermFun_tschirnhausCoeff hd j₀).neg
          · exact isTermFun_tschirnhausCoeff hd j₀
        let lam : (Fin d → ℝ) → ℝ := fun c ↦ Real.nthRootUnaryFun k₀ ![bSigned c]
        have hlam_term : IsTermFun Real.anDivRootFamily lam :=
          IsTermFun.apply (Real.nthRootUnaryFun k₀) (Real.nthRootUnaryFun_mem_anDivRootFamily hk₀)
            (fun i c ↦ (![bSigned c] : Fin 1 → ℝ) i)
            (fun i ↦ by fin_cases i; exact hbSigned_term.of_eq (by ext; rfl))
        let cNorm : Fin (d - 1) → (Fin d → ℝ) → ℝ := fun j c ↦
          Real.wResDivFun ![tschirnhausCoeff d j c, (lam c) ^ (d - (j : ℕ))]
        have hcNorm_term : ∀ j, IsTermFun Real.anDivRootFamily (cNorm j) := fun j ↦
          IsTermFun.apply Real.wResDivFun Real.restrictedDivFun_mem_anDivRootFamily
            (fun i c ↦ (![tschirnhausCoeff d j c, (lam c) ^ (d - (j : ℕ))] : Fin 2 → ℝ) i)
            fun i ↦ by
              fin_cases i
              · exact (isTermFun_tschirnhausCoeff hd j).of_eq (by ext; rfl)
              · exact (hlam_term.pow _).of_eq (by ext; rfl)
        refine ⟨Rnorm j₀, fun r c ↦ -shift c + lam c * σnorm j₀ r (fun j ↦ cNorm j c),
          fun r ↦ hshift_term.neg.add
            (hlam_term.mul ((hσnorm_term j₀ r).comp cNorm hcNorm_term)), ?_⟩
        rintro c t ⟨hwroot, hpos, hmax⟩
        set w := t + shift c
        have hlam_eq : lam c = |tschirnhausCoeff d j₀ c| ^ ((k₀ : ℝ)⁻¹) := by
          dsimp only [lam]
          rw [Real.nthRootUnaryFun_of_pos k₀ (x := ![bSigned c]) hpos]
          have habs : bSigned c = |tschirnhausCoeff d j₀ c| := by
            cases sgn
            · simp only [bSigned, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
              rw [abs_of_neg (by linarith)]
            · simp only [bSigned, ↓reduceIte] at hpos ⊢
              rw [abs_of_pos hpos]
          change (bSigned c) ^ ((k₀ : ℝ)⁻¹) = _
          rw [habs]
        have hlam_pos : 0 < lam c := by
          rw [hlam_eq]
          have habs_pos : 0 < |tschirnhausCoeff d j₀ c| := by
            cases sgn
            · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
              rw [abs_of_neg (by linarith)]; linarith
            · simp only [↓reduceIte] at hpos
              rw [abs_of_pos hpos]; exact hpos
          exact Real.rpow_pos_of_pos habs_pos _
        have hlam_ne : lam c ≠ 0 := ne_of_gt hlam_pos
        have hle_pow : ∀ j : Fin (d - 1),
            |tschirnhausCoeff d j c| ≤ (lam c) ^ (d - (j : ℕ)) := by
          intro j
          have hmj := hmax j
          have hk_pos : (0 : ℝ) < (d - (j : ℕ) : ℕ) := Nat.cast_pos.mpr (by omega)
          have hcast_j : ((d - (j : ℕ) : ℕ) : ℝ) = (d : ℝ) - (j : ℕ) := by
            rw [Nat.cast_sub (by omega)]
          have hcast_j0 : (k₀ : ℝ) = (d : ℝ) - (j₀ : ℕ) := by
            dsimp only [k₀]; rw [Nat.cast_sub (by omega)]
          rw [← hcast_j0, ← hlam_eq] at hmj
          have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hmj hk_pos.le
          rw [← Real.rpow_mul (abs_nonneg _), ← hcast_j, inv_mul_cancel₀ hk_pos.ne',
            Real.rpow_one, Real.rpow_natCast] at hpow_le
          exact hpow_le
        have hcNorm_eq : ∀ j : Fin (d - 1),
            cNorm j c = tschirnhausCoeff d j c / (lam c) ^ (d - (j : ℕ)) := fun j ↦
          Real.restrictedDivFun_of_le_ne
            (x := ![tschirnhausCoeff d j c, (lam c) ^ (d - (j : ℕ))])
            (by simpa [abs_of_pos (pow_pos hlam_pos _)] using hle_pow j)
            (pow_ne_zero _ hlam_ne)
        have hcNorm_cube : (fun j ↦ cNorm j c) ∈ Real.unitCube (d - 1) := by
          rw [Real.mem_unitCube_iff]
          intro j
          rw [hcNorm_eq j]
          have habs : |tschirnhausCoeff d j c / (lam c) ^ (d - (j : ℕ))| ≤ 1 := by
            rw [abs_div, abs_of_pos (pow_pos hlam_pos _), div_le_one (pow_pos hlam_pos _)]
            exact hle_pow j
          exact abs_le.mp habs
        have hcNorm_j0 : |cNorm j₀ c| = 1 := by
          rw [hcNorm_eq j₀, abs_div, abs_of_pos (pow_pos hlam_pos _)]
          have hlam_k0 : (lam c) ^ k₀ = |tschirnhausCoeff d j₀ c| := by
            rw [hlam_eq, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
          change |tschirnhausCoeff d j₀ c| / (lam c) ^ k₀ = 1
          rw [hlam_k0, div_self (ne_of_gt (by rw [← hlam_k0]; exact pow_pos hlam_pos k₀))]
        have huroot : (w / lam c) ^ d +
            ∑ j : Fin (d - 1), cNorm j c * (w / lam c) ^ (j : ℕ) = 0 := by
          have hdiv : (w ^ d + ∑ j : Fin (d - 1), tschirnhausCoeff d j c * w ^ (j : ℕ)) /
              (lam c) ^ d = 0 := by rw [hwroot, zero_div]
          have hsum_div :
              (∑ j : Fin (d - 1), tschirnhausCoeff d j c * w ^ (j : ℕ)) / (lam c) ^ d =
              ∑ j : Fin (d - 1), (tschirnhausCoeff d j c * w ^ (j : ℕ)) / (lam c) ^ d := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
          rw [add_div, hsum_div] at hdiv
          rw [← hdiv, div_pow]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcNorm_eq j, div_pow]
          have hpow_add : (lam c) ^ (d - (j : ℕ)) * (lam c) ^ (j : ℕ) = (lam c) ^ d := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [div_mul_div_comm, hpow_add]
        obtain ⟨r, hr⟩ := hσnorm_cov j₀ (fun j ↦ cNorm j c) (w / lam c)
          hcNorm_cube hcNorm_j0 huroot
        refine ⟨r, ?_⟩
        dsimp only
        rw [hr, mul_div_cancel₀ _ hlam_ne]
        dsimp only [w]; ring
      rcases exists_fin_termFun_concat hzero_cand
          (exists_fin_termFun_biUnion Finset.univ hbranch) with ⟨R, ρ, hρ_term, hρ_cov⟩
      refine ⟨R, ρ, hρ_term, fun c t ht ↦ hρ_cov c t ?_⟩
      let w := t + shift c
      have hwroot : w ^ d + ∑ j : Fin (d - 1), tschirnhausCoeff d j c * w ^ (j : ℕ) = 0 := by
        have hid := tschirnhaus_identity hd c w
        have hws : w - shift c = t := by dsimp only [w]; ring
        rw [hid, hws]; exact ht
      by_cases hall0 : ∀ j : Fin (d - 1), tschirnhausCoeff d j c = 0
      · left
        have hwd : w ^ d = 0 := by
          simpa [hall0] using hwroot
        exact eq_zero_of_pow_eq_zero hwd
      · right
        push Not at hall0
        rcases hall0 with ⟨j₁, hj₁⟩
        have hne_univ : (Finset.univ : Finset (Fin (d - 1))).Nonempty :=
          ⟨j₁, Finset.mem_univ j₁⟩
        obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
          (fun j : Fin (d - 1) ↦ |tschirnhausCoeff d j c| ^ ((d - (j : ℕ) : ℝ)⁻¹)) hne_univ
        have hj₀_ne : tschirnhausCoeff d j₀ c ≠ 0 := by
          intro h0
          have h1 : 0 < |tschirnhausCoeff d j₁ c| ^ ((d - (j₁ : ℕ) : ℝ)⁻¹) :=
            Real.rpow_pos_of_pos (abs_pos.mpr hj₁) _
          have hle := hmax j₁ (Finset.mem_univ j₁)
          have h0pow : (0 : ℝ) ^ ((d - (j₀ : ℕ) : ℝ)⁻¹) = 0 :=
            Real.zero_rpow (inv_ne_zero (sub_ne_zero.mpr (by
              have : (j₀ : ℕ) < d := by omega
              exact_mod_cast this.ne')))
          rw [h0, abs_zero, h0pow] at hle
          linarith
        let sgn : Bool := decide (0 < tschirnhausCoeff d j₀ c)
        refine ⟨(j₀, sgn), Finset.mem_univ _, hwroot, ?_, fun j ↦ hmax j (Finset.mem_univ j)⟩
        by_cases hpos : 0 < tschirnhausCoeff d j₀ c
        · simp [sgn, hpos]
        · have hneg : tschirnhausCoeff d j₀ c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj₀_ne
          simp [sgn, hpos, hneg]

end FirstOrder.Language
