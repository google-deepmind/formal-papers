/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.Convex.ProperSeparation
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Borel Selection of Dominating Hyperplanes

This module proves Clerico's Borel hyperplane selection theorem (Clerico, *Borel Selection of
Dominating Hyperplanes*, 2026, Corollary 3) unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with its finite-dimensional inner-product
corollary and domain-authentic positive and sharpness witnesses.

1. **Sup-norm ball hyperplane domination duality**: given a nonempty index type `ℬ`, functions
   `g : ℬ → ℝ` and `φ : ℬ → Fin m → ℝ`, a center `c : Fin m → ℝ`, and radius `r ≥ 0`, there
   exists `γ : Fin m → ℝ` with `‖γ - c‖_∞ ≤ r` dominating `g` via `γ ⬝ᵥ φ` iff every
   `(m + 1)`-point convex combination of `(φ (b i), g (b i))` satisfies the corresponding
   `ℓ¹`-perturbed linear inequality around `c`.
2. **Borel hyperplane selection**: given standard Borel spaces `𝒜, ℬ`, an upper semi-analytic
   map `f : 𝒜 × ℬ → ℝ`, and a measurable map `φ : ℬ → Fin m → ℝ`, pointwise existence of a
   dominating hyperplane `f (a, b) ≤ γ a ⬝ᵥ φ b` implies existence of a Borel measurable selector
   `Γ : 𝒜 → Fin m → ℝ` satisfying `f (a, b) ≤ Γ a ⬝ᵥ φ b` everywhere.
3. **Finite-dimensional inner-product specialization**: on any finite-dimensional real
   inner-product space `E` equipped with its Borel σ-algebra, the same Borel selection holds for
   `⟪Γ a, φ b⟫`.
4. **Non-vacuity and sharpness witnesses**: (i) sharpness of `Fin (m + 1)` over `Fin m` in the
   sup-norm ball domination equivalence; (ii) a non-constant measurable hyperplane selection
   witness on `ℝ × ℝ`; and (iii) necessity of upper semi-analyticity of `f` for Borel selection.

## Main declarations

* `PaperLib.Convex.exists_supNormBall_dotProduct_ge_iff`: finite-dimensional sup-norm ball
  domination criterion via `(m + 1)`-point convex combinations.
* `PaperLib.MeasureTheory.exists_measurable_dotProduct_hyperplane_selection`: Borel selection of a
  dominating hyperplane in `Fin m → ℝ`.
* `PaperLib.MeasureTheory.exists_measurable_inner_hyperplane_selection`: Borel selection of a
  dominating hyperplane in a finite-dimensional real inner-product space `E`.
* `PaperLib.Convex.exists_supNormBall_dotProduct_ge_fin_one_sharp`,
  `PaperLib.MeasureTheory.exists_not_measurable_hyperplane_selection_without_upperSemianalytic`:
  sharpness witnesses.

## References

* Eugenio Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

private lemma sum_dite_lt_eq {M : Type*} [AddCommMonoid M] {k n : ℕ} (hkn : k ≤ n)
    (f : Fin k → M) :
    (∑ i : Fin n, if h : i.val < k then f ⟨i.val, h⟩ else 0) = ∑ j : Fin k, f j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k),
        if h : i.val < k then f ⟨i.val, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    split_ifs with h
    · exact absurd h (Finset.mem_filter.mp hi).2
    · rfl
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE hkn j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun j _ ↦ by
      split_ifs with h
      · rfl
      · exfalso
        simp [j.isLt] at h)

namespace PaperLib.Convex

open _root_.Convex

section SupNormBallDomination

/-- **Sup-norm ball hyperplane domination duality**: given `g : ℬ → ℝ`, `φ : ℬ → Fin m → ℝ`,
`c : Fin m → ℝ`, and `r ≥ 0` with `ℬ` nonempty, there exists `γ` in the closed `ℓ^∞`-ball of
radius `r` around `c` with `g b ≤ γ ⬝ᵥ φ b` for all `b` if and only if every `(m + 1)`-point
convex combination satisfies `∑ i, w i * g (b i) ≤ c ⬝ᵥ y + r * ∑ j, |y j|` where
`y = ∑ i, w i • φ (b i)`. -/
theorem exists_supNormBall_dotProduct_ge_iff
    {ℬ : Type*} {m : ℕ} [Nonempty ℬ]
    (g : ℬ → ℝ) (φ : ℬ → Fin m → ℝ) (c : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∃ γ : Fin m → ℝ, (∀ j, |γ j - c j| ≤ r) ∧ ∀ b : ℬ, g b ≤ γ ⬝ᵥ φ b) ↔
      ∀ (b : Fin (m + 1) → ℬ) (w : Fin (m + 1) → ℝ),
        (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        ∑ i, w i * g (b i) ≤
          c ⬝ᵥ (∑ i, w i • φ (b i)) + r * ∑ j, |∑ i, w i * φ (b i) j| := by
  constructor
  · rintro ⟨γ, hγ_ball, hγ_dom⟩ b w hw_nonneg _
    let y : Fin m → ℝ := ∑ i, w i • φ (b i)
    have hy_apply (j : Fin m) : y j = ∑ i, w i * φ (b i) j := by
      simp [y, Finset.sum_apply]
    have h1 : ∑ i, w i * g (b i) ≤ ∑ i, w i * (γ ⬝ᵥ φ (b i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hγ_dom (b i)) (hw_nonneg i)
    have h2 : ∑ i, w i * (γ ⬝ᵥ φ (b i)) = γ ⬝ᵥ y := by
      simp only [y, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    have h3 : γ ⬝ᵥ y = c ⬝ᵥ y + ∑ j, (γ j - c j) * y j := by
      simp only [dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h4 : ∑ j, (γ j - c j) * y j ≤ r * ∑ j, |y j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc (γ j - c j) * y j
          ≤ |(γ j - c j) * y j| := le_abs_self _
        _ = |γ j - c j| * |y j| := abs_mul _ _
        _ ≤ r * |y j| := mul_le_mul_of_nonneg_right (hγ_ball j) (abs_nonneg _)
    have h5 : r * ∑ j, |y j| = r * ∑ j, |∑ i, w i * φ (b i) j| := by
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_apply]
    linarith
  · intro hconv
    by_contra hno
    let A : Set ((Fin m → ℝ) × ℝ) := {p | ∃ b : ℬ, p.1 = φ b ∧ p.2 ≤ g b}
    have hA_down : ∀ x r₁ r₂, (x, r₁) ∈ A → r₂ ≤ r₁ → (x, r₂) ∈ A := by
      rintro x r₁ r₂ ⟨b, hb, hle⟩ hr2
      exact ⟨b, hb, hr2.trans hle⟩
    let U : Set ((Fin m → ℝ) × ℝ) := {p | c ⬝ᵥ p.1 + r * ∑ j, |p.1 j| < p.2}
    have hU_open : IsOpen U := by
      have hcont : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ c ⬝ᵥ p.1 + r * ∑ j, |p.1 j|) := by
        simp only [dotProduct]
        fun_prop
      exact isOpen_lt hcont continuous_snd
    have hU_conv : Convex ℝ U := by
      intro p hp q hq a b ha hb hab
      change c ⬝ᵥ (a • p.1 + b • q.1) + r * ∑ j, |(a • p.1 + b • q.1) j| <
        a * p.2 + b * q.2
      change c ⬝ᵥ p.1 + r * ∑ j, |p.1 j| < p.2 at hp
      change c ⬝ᵥ q.1 + r * ∑ j, |q.1 j| < q.2 at hq
      have hdot : c ⬝ᵥ (a • p.1 + b • q.1) = a * (c ⬝ᵥ p.1) + b * (c ⬝ᵥ q.1) := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hsum_le : ∑ j, |(a • p.1 + b • q.1) j| ≤
          a * (∑ j, |p.1 j|) + b * (∑ j, |q.1 j|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc |(a • p.1 + b • q.1) j|
            = |a * p.1 j + b * q.1 j| := by simp
          _ ≤ |a * p.1 j| + |b * q.1 j| := abs_add_le _ _
          _ = a * |p.1 j| + b * |q.1 j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hlhs : c ⬝ᵥ (a • p.1 + b • q.1) + r * ∑ j, |(a • p.1 + b • q.1) j| ≤
          a * (c ⬝ᵥ p.1 + r * ∑ j, |p.1 j|) + b * (c ⬝ᵥ q.1 + r * ∑ j, |q.1 j|) := by
        have hrmul := mul_le_mul_of_nonneg_left hsum_le hr
        linarith
      have hstrict : a * (c ⬝ᵥ p.1 + r * ∑ j, |p.1 j|) +
          b * (c ⬝ᵥ q.1 + r * ∑ j, |q.1 j|) < a * p.2 + b * q.2 := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hq
        · have h1 := mul_lt_mul_of_pos_left hp ha_pos
          have h2 := mul_le_mul_of_nonneg_left hq.le hb
          linarith
      exact hlhs.trans_lt hstrict
    have hdisj : Disjoint U (convexHull ℝ A) := by
      rw [Set.disjoint_left]
      intro p hpU hpA
      obtain ⟨k, w₀, q₀, _hk_pos, hk_le, hq₀_mem, hw₀_pos, hw₀_sum, hw₀_comb⟩ :=
        Convex.mem_convexHull_fin_of_downwardClosed hA_down hpA
      have hk_le' : k ≤ m + 1 := by
        simpa [Module.finrank_fin_fun] using hk_le
      choose b₀ hb₀_eq hb₀_le using hq₀_mem
      let b_def : ℬ := Classical.arbitrary ℬ
      let b : Fin (m + 1) → ℬ := fun i ↦ if h : i.val < k then b₀ ⟨i.val, h⟩ else b_def
      let w : Fin (m + 1) → ℝ := fun i ↦ if h : i.val < k then w₀ ⟨i.val, h⟩ else 0
      have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
        dsimp only [w]
        split_ifs with h
        · exact (hw₀_pos ⟨i.val, h⟩).le
        · exact le_rfl
      have hw_sum : ∑ i, w i = 1 := by
        calc ∑ i : Fin (m + 1), w i
            = ∑ j : Fin k, w₀ j := sum_dite_lt_eq hk_le' w₀
          _ = 1 := hw₀_sum
      have hy_eq : ∑ i, w i • φ (b i) = p.1 := by
        have h1 : (∑ i : Fin (m + 1), w i • φ (b i)) =
            ∑ i : Fin (m + 1),
              if h : i.val < k then w₀ ⟨i.val, h⟩ • (q₀ ⟨i.val, h⟩).1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w, b]
          split_ifs with h
          · rw [hb₀_eq ⟨i.val, h⟩]
          · rw [zero_smul]
        rw [h1, sum_dite_lt_eq hk_le' (fun j ↦ w₀ j • (q₀ j).1)]
        simpa [Prod.fst_sum] using congrArg Prod.fst hw₀_comb
      have hz_le : p.2 ≤ ∑ i, w i * g (b i) := by
        have hp2 : p.2 = ∑ j : Fin k, w₀ j * (q₀ j).2 := by
          simpa [Prod.snd_sum, smul_eq_mul] using (congrArg Prod.snd hw₀_comb).symm
        have h2 : ∑ j : Fin k, w₀ j * (q₀ j).2 ≤ ∑ j : Fin k, w₀ j * g (b₀ j) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hb₀_le j) (hw₀_pos j).le
        have h3 : (∑ i : Fin (m + 1), w i * g (b i)) = ∑ j : Fin k, w₀ j * g (b₀ j) := by
          have h3' : (∑ i : Fin (m + 1), w i * g (b i)) =
              ∑ i : Fin (m + 1),
                if h : i.val < k then w₀ ⟨i.val, h⟩ * g (b₀ ⟨i.val, h⟩) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [w, b]
            split_ifs with h
            · rfl
            · rw [zero_mul]
          rw [h3', sum_dite_lt_eq hk_le' (fun j ↦ w₀ j * g (b₀ j))]
        linarith
      have hbound := hconv b w hw_nonneg hw_sum
      have hy_coord (j : Fin m) : ∑ i, w i * φ (b i) j = p.1 j := by
        simpa [Finset.sum_apply] using congrFun hy_eq j
      rw [hy_eq] at hbound
      simp only [hy_coord] at hbound
      change c ⬝ᵥ p.1 + r * ∑ j, |p.1 j| < p.2 at hpU
      linarith
    obtain ⟨L, t, hLU, hLA⟩ :=
      geometric_hahn_banach_open hU_conv hU_open (convex_convexHull ℝ A) hdisj
    let v : Fin m → ℝ := fun j ↦ L (Pi.single j 1, 0)
    let β : ℝ := L (0, 1)
    have hL_eq (y : Fin m → ℝ) (z : ℝ) : L (y, z) = v ⬝ᵥ y + β * z := by
      have hdecomp : (y, z) = (∑ j : Fin m, y j • (Pi.single j (1 : ℝ), (0 : ℝ))) +
          z • ((0 : Fin m → ℝ), (1 : ℝ)) := by
        refine Prod.ext (funext fun j ↦ ?_) ?_
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      calc L (y, z)
          = L ((∑ j : Fin m, y j • (Pi.single j (1 : ℝ), (0 : ℝ))) +
              z • ((0 : Fin m → ℝ), (1 : ℝ))) := congrArg L hdecomp
        _ = (∑ j : Fin m, y j * L (Pi.single j (1 : ℝ), (0 : ℝ))) + z * L (0, 1) := by
            rw [map_add, map_sum, map_smul, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul]
        _ = v ⬝ᵥ y + β * z := by
            simp only [dotProduct, v, β]
            rw [mul_comm z]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hβ_le : β ≤ 0 := by
      by_contra hβ_pos
      replace hβ_pos : 0 < β := not_le.mp hβ_pos
      let z : ℝ := (max t 0 + 1) / β
      have hz_pos : 0 < z := div_pos (by positivity) hβ_pos
      have hz_mem : ((0 : Fin m → ℝ), z) ∈ U := by
        change c ⬝ᵥ (0 : Fin m → ℝ) + r * ∑ j : Fin m, |(0 : Fin m → ℝ) j| < z
        simpa using hz_pos
      have hlt : L ((0 : Fin m → ℝ), z) < t := hLU _ hz_mem
      rw [hL_eq 0 z, dotProduct_zero, zero_add] at hlt
      have heq : β * z = max t 0 + 1 := mul_div_cancel₀ _ hβ_pos.ne'
      linarith [le_max_left t 0]
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have hv_zero : v = 0 := by
        by_contra hv_ne
        have hv_pos : 0 < v ⬝ᵥ v := by
          have hex : ∃ j : Fin m, v j ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hv_ne (funext hall)
          rcases hex with ⟨j₀, hj₀⟩
          have hsq : 0 < v j₀ * v j₀ := mul_self_pos.mpr hj₀
          have hle : v j₀ * v j₀ ≤ ∑ j : Fin m, v j * v j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ j₀)
          exact hsq.trans_le hle
        let R : ℝ := (max t 0 + 1) / (v ⬝ᵥ v)
        let y : Fin m → ℝ := R • v
        let z : ℝ := c ⬝ᵥ y + r * ∑ j, |y j| + 1
        have hyz_mem : (y, z) ∈ U := by
          change c ⬝ᵥ y + r * ∑ j, |y j| < z
          dsimp only [z]
          linarith
        have hlt : L (y, z) < t := hLU _ hyz_mem
        rw [hL_eq y z, hβ0, zero_mul, add_zero] at hlt
        have hdot_y : v ⬝ᵥ y = max t 0 + 1 := by
          dsimp only [y, R]
          rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hv_pos.ne']
        linarith [le_max_left t 0]
      have h01_mem : ((0 : Fin m → ℝ), (1 : ℝ)) ∈ U := by
        change c ⬝ᵥ (0 : Fin m → ℝ) + r * ∑ j : Fin m, |(0 : Fin m → ℝ) j| < 1
        simp
      have hlt0 : 0 < t := by
        have h1 := hLU _ h01_mem
        rw [hL_eq 0 1, hv_zero, hβ0, zero_dotProduct, zero_mul, add_zero] at h1
        exact h1
      let b₀ : ℬ := Classical.arbitrary ℬ
      have hA_mem : (φ b₀, g b₀) ∈ convexHull ℝ A :=
        subset_convexHull ℝ A ⟨b₀, rfl, le_rfl⟩
      have hge0 : t ≤ 0 := by
        have h1 := hLA _ hA_mem
        rw [hL_eq (φ b₀) (g b₀), hv_zero, hβ0, zero_dotProduct, zero_mul, add_zero] at h1
        exact h1
      linarith
    have hβ_neg : β < 0 := lt_of_le_of_ne hβ_le hβ_ne
    let α : ℝ := -β
    have hα_pos : 0 < α := neg_pos.mpr hβ_neg
    have hL_eq' (y : Fin m → ℝ) (z : ℝ) : L (y, z) = v ⬝ᵥ y - α * z := by
      rw [hL_eq]
      dsimp only [α]
      ring
    have ht_nonneg : 0 ≤ t := by
      by_contra ht_neg
      replace ht_neg : t < 0 := not_le.mp ht_neg
      let ε : ℝ := (-t) / (2 * α)
      have hε_pos : 0 < ε := div_pos (neg_pos.mpr ht_neg) (by positivity)
      have hε_mem : ((0 : Fin m → ℝ), ε) ∈ U := by
        change c ⬝ᵥ (0 : Fin m → ℝ) + r * ∑ j : Fin m, |(0 : Fin m → ℝ) j| < ε
        simpa using hε_pos
      have hlt := hLU _ hε_mem
      rw [hL_eq' 0 ε, dotProduct_zero, zero_sub] at hlt
      have heq : α * ε = (-t) / 2 := by
        dsimp only [ε]
        field_simp [hα_pos.ne']
      linarith
    let γ : Fin m → ℝ := (1 / α) • v
    have hγ_dom : ∀ b : ℬ, g b ≤ γ ⬝ᵥ φ b := by
      intro b
      have hA_mem : (φ b, g b) ∈ convexHull ℝ A := subset_convexHull ℝ A ⟨b, rfl, le_rfl⟩
      have hge := hLA _ hA_mem
      rw [hL_eq' (φ b) (g b)] at hge
      have hmul : α * g b ≤ v ⬝ᵥ φ b := by linarith
      have hdiv : g b ≤ (1 / α) * (v ⬝ᵥ φ b) := by
        rwa [one_div, inv_mul_eq_div, le_div_iff₀' hα_pos]
      simpa [γ, smul_dotProduct, smul_eq_mul] using hdiv
    have hγ_ball : ∀ j : Fin m, |γ j - c j| ≤ r := by
      intro j
      have hs_bound : ∀ s : ℝ, |s| = 1 → s * (v j - α * c j) ≤ α * r := by
        intro s hs_abs
        by_contra hgt
        replace hgt : α * r < s * (v j - α * c j) := not_le.mp hgt
        let d : ℝ := s * (v j - α * c j) - α * r
        have hd_pos : 0 < d := sub_pos.mpr hgt
        let R : ℝ := (max (t + α) 0 + 1) / d
        have hR_pos : 0 < R := div_pos (by positivity) hd_pos
        let y : Fin m → ℝ := (R * s) • Pi.single j 1
        let z : ℝ := c ⬝ᵥ y + r * ∑ k, |y k| + 1
        have hyz_mem : (y, z) ∈ U := by
          change c ⬝ᵥ y + r * ∑ k, |y k| < z
          dsimp only [z]
          linarith
        have hlt := hLU _ hyz_mem
        rw [hL_eq' y z] at hlt
        have hvy : v ⬝ᵥ y = R * s * v j := by
          simp only [y, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        have hcy : c ⬝ᵥ y = R * s * c j := by
          simp only [y, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        have hnorm : ∑ k, |y k| = R := by
          have hcoord (k : Fin m) : |y k| = if k = j then R else 0 := by
            by_cases hkj : k = j
            · subst hkj
              simp [y, abs_mul, abs_of_pos hR_pos, hs_abs]
            · simp [y, hkj]
          simp [hcoord]
        have hval : v ⬝ᵥ y - α * z = R * d - α := by
          dsimp only [z, d]
          rw [hvy, hcy, hnorm]
          ring
        have hRd : R * d = max (t + α) 0 + 1 := div_mul_cancel₀ _ hd_pos.ne'
        linarith [le_max_left (t + α) 0]
      have hpos1 := hs_bound 1 (by simp)
      have hneg1 := hs_bound (-1) (by simp)
      have habs : |v j - α * c j| ≤ α * r := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdiff : γ j - c j = (v j - α * c j) / α := by
        dsimp only [γ]
        simp only [Pi.smul_apply, smul_eq_mul, one_div]
        field_simp [hα_pos.ne']
      rw [hdiff, abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      simpa [mul_comm] using habs
    exact hno ⟨γ, hγ_ball, hγ_dom⟩

end SupNormBallDomination

end PaperLib.Convex

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section BorelHyperplaneSelection

private lemma upperSemianalytic_finset_sum {X ι : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (s : Finset ι) (u : ι → X → ℝ)
    (hu : ∀ i ∈ s, UpperSemianalytic (u i)) :
    UpperSemianalytic (fun x ↦ ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using upperSemianalytic_const (0 : ℝ)
  | @insert i s hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i s, u j x) = (u i + fun x ↦ ∑ j ∈ s, u j x) := by
      ext x
      exact Finset.sum_insert hi
    rw [hsum]
    exact (hu i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

private lemma exists_measurable_nat_mem_of_iUnion_eq_univ {X : Type*} [MeasurableSpace X]
    {C : ℕ → Set X} (hC_meas : ∀ n, MeasurableSet (C n)) (hC_cover : (⋃ n, C n) = Set.univ) :
    ∃ ψ : X → ℕ, Measurable ψ ∧ ∀ x, x ∈ C (ψ x) := by
  classical
  have hex : ∀ x : X, ∃ n : ℕ, x ∈ C n := fun x ↦
    Set.mem_iUnion.mp (hC_cover ▸ Set.mem_univ x)
  let ψ : X → ℕ := fun x ↦ Nat.find (hex x)
  refine ⟨ψ, measurable_to_countable' fun n ↦ ?_, fun x ↦ Nat.find_spec (hex x)⟩
  have hpre : ψ ⁻¹' {n} = C n ∩ ⋂ k : ℕ, ⋂ _ : k < n, (C k)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    constructor
    · intro hψ
      subst hψ
      exact ⟨Nat.find_spec (hex x), fun k hk ↦ Nat.find_min (hex x) hk⟩
    · rintro ⟨hn, hlt⟩
      exact (Nat.find_eq_iff (hex x)).mpr ⟨hn, fun k hk ↦ hlt k hk⟩
  rw [hpre]
  exact (hC_meas n).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hC_meas k).compl)

private lemma isBorelCoanalytic_supNormBall_domination
    {𝒜 ℬ : Type*} {m : ℕ} [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]
    {f : 𝒜 × ℬ → ℝ} (hf : UpperSemianalytic f)
    {φ : ℬ → Fin m → ℝ} (hφ : Measurable φ)
    (c : Fin m → ℚ) {r : ℝ} (hr : 0 ≤ r) :
    IsBorelCoanalytic
      {a : 𝒜 | ∃ γ : Fin m → ℝ, (∀ j, |γ j - (c j : ℝ)| ≤ r) ∧ ∀ b : ℬ, f (a, b) ≤ γ ⬝ᵥ φ b} := by
  let Δ : Set (Fin (m + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin (m + 1) → ℝ | ∀ i, 0 ≤ w i} := by
      have heq : {w : Fin (m + 1) → ℝ | ∀ i, 0 ≤ w i} =
          ⋂ i : Fin (m + 1), {w : Fin (m + 1) → ℝ | 0 ≤ w i} := by
        ext w
        simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), w i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have : StandardBorelSpace Δ := hΔ_closed.measurableSet.standardBorel
  let Z := (Fin (m + 1) → ℬ) × Δ
  let cR : Fin m → ℝ := fun j ↦ (c j : ℝ)
  let G : 𝒜 × Z → ℝ := fun p ↦
    (∑ i : Fin (m + 1), p.2.2.val i * f (p.1, p.2.1 i)) -
      (cR ⬝ᵥ (∑ i : Fin (m + 1), p.2.2.val i • φ (p.2.1 i)) +
        r * ∑ j : Fin m, |∑ i : Fin (m + 1), p.2.2.val i * φ (p.2.1 i) j|)
  have hw_meas (i : Fin (m + 1)) : Measurable (fun p : 𝒜 × Z ↦ p.2.2.val i) :=
    (measurable_pi_apply i).comp
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
  have hb_meas (i : Fin (m + 1)) : Measurable (fun p : 𝒜 × Z ↦ (p.1, p.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hterm_usa (i : Fin (m + 1)) :
      UpperSemianalytic (fun p : 𝒜 × Z ↦ p.2.2.val i * f (p.1, p.2.1 i)) :=
    (hf.comp_measurable (hb_meas i)).mul_nonneg_of_measurable (hw_meas i) fun p ↦
      p.2.2.property.1 i
  have hsum_usa :
      UpperSemianalytic (fun p : 𝒜 × Z ↦ ∑ i : Fin (m + 1), p.2.2.val i * f (p.1, p.2.1 i)) :=
    upperSemianalytic_finset_sum Finset.univ _ fun i _ ↦ hterm_usa i
  have hφ_meas (i : Fin (m + 1)) (j : Fin m) :
      Measurable (fun p : 𝒜 × Z ↦ φ (p.2.1 i) j) :=
    (measurable_pi_apply j).comp
      (hφ.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  have hH_meas :
      Measurable (fun p : 𝒜 × Z ↦
        cR ⬝ᵥ (∑ i : Fin (m + 1), p.2.2.val i • φ (p.2.1 i)) +
          r * ∑ j : Fin m, |∑ i : Fin (m + 1), p.2.2.val i * φ (p.2.1 i) j|) := by
    have hdot_meas :
        Measurable (fun p : 𝒜 × Z ↦ cR ⬝ᵥ (∑ i : Fin (m + 1), p.2.2.val i • φ (p.2.1 i))) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hw_meas i).mul (hφ_meas i j))
    have hnorm_meas :
        Measurable (fun p : 𝒜 × Z ↦
          r * ∑ j : Fin m, |∑ i : Fin (m + 1), p.2.2.val i * φ (p.2.1 i) j|) :=
      measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦ (hw_meas i).mul (hφ_meas i j)))
    exact hdot_meas.add hnorm_meas
  have hG_usa : UpperSemianalytic G := hsum_usa.sub (Measurable.lowerSemianalytic hH_meas)
  have hcompl_eq :
      {a : 𝒜 | ∃ γ : Fin m → ℝ, (∀ j, |γ j - cR j| ≤ r) ∧ ∀ b : ℬ, f (a, b) ≤ γ ⬝ᵥ φ b}ᶜ =
        Prod.fst '' {p : 𝒜 × Z | (0 : ℝ) < G p} := by
    ext a
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
      PaperLib.Convex.exists_supNormBall_dotProduct_ge_iff (fun b ↦ f (a, b)) φ cR hr,
      not_forall, not_le, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨b, w, hw_nonneg, hw_sum, hlt⟩
      refine ⟨a, ⟨b, ⟨w, hw_nonneg, hw_sum⟩⟩, ?_, rfl⟩
      exact sub_pos.mpr hlt
    · rintro ⟨a', ⟨b, ⟨w, hw_nonneg, hw_sum⟩⟩, hpos, rfl⟩
      exact ⟨b, w, hw_nonneg, hw_sum, sub_pos.mp hpos⟩
  rw [isBorelCoanalytic_iff, hcompl_eq]
  exact (hG_usa 0).fst_image

/-- **Borel hyperplane selection theorem** (Clerico 2026, Corollary 3): on standard Borel spaces
`𝒜` and `ℬ`, if `f : 𝒜 × ℬ → ℝ` is upper semi-analytic, `φ : ℬ → Fin m → ℝ` is measurable, and
for every `a : 𝒜` there exists a hyperplane `γ a : Fin m → ℝ` dominating `f (a, ·)` via
`γ a ⬝ᵥ φ`, then there exists a Borel measurable selector `Γ : 𝒜 → Fin m → ℝ` satisfying
`f (a, b) ≤ Γ a ⬝ᵥ φ b` everywhere. -/
theorem exists_measurable_dotProduct_hyperplane_selection
    {𝒜 ℬ : Type*} {m : ℕ}
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ]
    {f : 𝒜 × ℬ → ℝ} (hf : UpperSemianalytic f)
    {φ : ℬ → Fin m → ℝ} (hφ : Measurable φ)
    (hγ : ∃ γ : 𝒜 → Fin m → ℝ, ∀ (a : 𝒜) (b : ℬ), f (a, b) ≤ γ a ⬝ᵥ φ b) :
    ∃ Γ : 𝒜 → Fin m → ℝ, Measurable Γ ∧ ∀ (a : 𝒜) (b : ℬ), f (a, b) ≤ Γ a ⬝ᵥ φ b := by
  rcases isEmpty_or_nonempty ℬ with hℬ | hℬ
  · exact ⟨0, measurable_zero, fun _ b ↦ hℬ.elim b⟩
  obtain ⟨γ_pt, hγ_pt⟩ := hγ
  let A (c : Fin m → ℚ) (r : ℝ) : Set 𝒜 :=
    {a : 𝒜 | ∃ γ : Fin m → ℝ, (∀ j, |γ j - (c j : ℝ)| ≤ r) ∧ ∀ b : ℬ, f (a, b) ≤ γ ⬝ᵥ φ b}
  have hA_co : ∀ (c : Fin m → ℚ) {r : ℝ}, 0 ≤ r → IsBorelCoanalytic (A c r) :=
    fun c {_} hr ↦ isBorelCoanalytic_supNormBall_domination hf hφ c hr
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin m → ℚ)
  have hbase_ex : ∃ n₀ : 𝒜 → ℕ, Measurable n₀ ∧ ∀ a : 𝒜, a ∈ A (e (n₀ a)) 1 := by
    have hcover : (⋃ c : Fin m → ℚ, A c 1) = Set.univ := by
      refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
      have hrat (j : Fin m) : ∃ q : ℚ, γ_pt a j - 1 < (q : ℝ) ∧ (q : ℝ) < γ_pt a j + 1 :=
        exists_rat_btwn (by linarith)
      choose c hc₁ hc₂ using hrat
      refine ⟨c, γ_pt a, fun j ↦ abs_le.mpr ⟨by linarith [hc₂ j], by linarith [hc₁ j]⟩,
        hγ_pt a⟩
    obtain ⟨B, hB_meas, hBA, hB_cover⟩ :=
      IsBorelCoanalytic.exists_measurableSet_iUnion_eq_univ
        (fun c ↦ hA_co c zero_le_one) hcover
    have hB_cover' : (⋃ n : ℕ, B (e n)) = Set.univ := by
      rw [he.iUnion_comp B, hB_cover]
    obtain ⟨ψ, hψ_meas, hψ_mem⟩ :=
      exists_measurable_nat_mem_of_iUnion_eq_univ (fun n ↦ hB_meas (e n)) hB_cover'
    exact ⟨ψ, hψ_meas, fun a ↦ hBA (e (ψ a)) (hψ_mem a)⟩
  have hstep : ∀ (k : ℕ) (n : 𝒜 → ℕ), Measurable n →
      (∀ a : 𝒜, a ∈ A (e (n a)) ((2⁻¹ : ℝ) ^ k)) →
      ∃ n' : 𝒜 → ℕ, Measurable n' ∧
        (∀ a : 𝒜, a ∈ A (e (n' a)) ((2⁻¹ : ℝ) ^ (k + 1))) ∧
        (∀ (a : 𝒜) (j : Fin m), |(e (n' a) j : ℝ) - (e (n a) j : ℝ)| ≤ (2⁻¹ : ℝ) ^ k) := by
    intro k n hn_meas hn_mem
    let rk : ℝ := (2⁻¹ : ℝ) ^ k
    let rk1 : ℝ := (2⁻¹ : ℝ) ^ (k + 1)
    have hrk_pos : 0 < rk := by positivity
    have hrk1_pos : 0 < rk1 := by positivity
    let U (c : Fin m → ℚ) : Set 𝒜 :=
      A c rk1 ∩ {a : 𝒜 | ∀ j : Fin m, |(c j : ℝ) - (e (n a) j : ℝ)| ≤ rk}
    have hU_co : ∀ c : Fin m → ℚ, IsBorelCoanalytic (U c) := fun c ↦ by
      refine (hA_co c hrk1_pos.le).inter ?_
      have hpre : {a : 𝒜 | ∀ j : Fin m, |(c j : ℝ) - (e (n a) j : ℝ)| ≤ rk} =
          n ⁻¹' {idx : ℕ | ∀ j : Fin m, |(c j : ℝ) - (e idx j : ℝ)| ≤ rk} := rfl
      rw [hpre]
      exact MeasurableSet.isBorelCoanalytic (_root_.MeasurableSet.of_discrete.preimage hn_meas)
    have hU_cover : (⋃ c : Fin m → ℚ, U c) = Set.univ := by
      refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
      obtain ⟨γ, hγ_ball, hγ_dom⟩ := hn_mem a
      have hrat (j : Fin m) :
          ∃ q : ℚ,
            max ((e (n a) j : ℝ) - rk) (γ j - rk1) < (q : ℝ) ∧
            (q : ℝ) < min ((e (n a) j : ℝ) + rk) (γ j + rk1) := by
        have hball : -rk ≤ γ j - (e (n a) j : ℝ) ∧ γ j - (e (n a) j : ℝ) ≤ rk :=
          abs_le.mp (hγ_ball j)
        refine exists_rat_btwn (lt_min (max_lt ?_ ?_) (max_lt ?_ ?_))
        · linarith
        · linarith
        · linarith
        · linarith
      choose c hc_gt hc_lt using hrat
      refine ⟨c, ⟨γ, fun j ↦ ?_, hγ_dom⟩, fun j ↦ ?_⟩
      · have h1 := (max_lt_iff.mp (hc_gt j)).2
        have h2 := (lt_min_iff.mp (hc_lt j)).2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h1 := (max_lt_iff.mp (hc_gt j)).1
        have h2 := (lt_min_iff.mp (hc_lt j)).1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨B, hB_meas, hBU, hB_cover⟩ :=
      IsBorelCoanalytic.exists_measurableSet_iUnion_eq_univ hU_co hU_cover
    have hB_cover' : (⋃ idx : ℕ, B (e idx)) = Set.univ := by
      rw [he.iUnion_comp B, hB_cover]
    obtain ⟨ψ, hψ_meas, hψ_mem⟩ :=
      exists_measurable_nat_mem_of_iUnion_eq_univ (fun idx ↦ hB_meas (e idx)) hB_cover'
    refine ⟨ψ, hψ_meas, fun a ↦ (hBU (e (ψ a)) (hψ_mem a)).1, fun a j ↦ ?_⟩
    exact (hBU (e (ψ a)) (hψ_mem a)).2 j
  let P (k : ℕ) := {n : 𝒜 → ℕ // Measurable n ∧ ∀ a : 𝒜, a ∈ A (e (n a)) ((2⁻¹ : ℝ) ^ k)}
  let stepFn (k : ℕ) (s : P k) : P (k + 1) :=
    ⟨Classical.choose (hstep k s.val s.property.1 s.property.2),
      (Classical.choose_spec (hstep k s.val s.property.1 s.property.2)).1,
      (Classical.choose_spec (hstep k s.val s.property.1 s.property.2)).2.1⟩
  let s₀ : P 0 :=
    ⟨hbase_ex.choose, hbase_ex.choose_spec.1, by simpa using hbase_ex.choose_spec.2⟩
  let seq : (k : ℕ) → P k := Nat.rec s₀ stepFn
  let x (k : ℕ) (a : 𝒜) (j : Fin m) : ℝ := (e ((seq k).val a) j : ℝ)
  have hdiff (k : ℕ) (a : 𝒜) (j : Fin m) : |x (k + 1) a j - x k a j| ≤ (2⁻¹ : ℝ) ^ k :=
    (Classical.choose_spec (hstep k (seq k).val (seq k).property.1 (seq k).property.2)).2.2 a j
  have htail (a : 𝒜) (j : Fin m) (k d : ℕ) :
      |x (k + d) a j - x k a j| ≤ 2 * (2⁻¹ : ℝ) ^ k * (1 - (2⁻¹ : ℝ) ^ d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : |x (k + (d + 1)) a j - x k a j| ≤
          |x (k + d + 1) a j - x (k + d) a j| + |x (k + d) a j - x k a j| := by
        simpa [Nat.add_assoc] using abs_sub_le (x (k + (d + 1)) a j) (x (k + d) a j) (x k a j)
      have hstep_d := hdiff (k + d) a j
      have hcalc : (2⁻¹ : ℝ) ^ (k + d) + 2 * (2⁻¹ : ℝ) ^ k * (1 - (2⁻¹ : ℝ) ^ d) =
          2 * (2⁻¹ : ℝ) ^ k * (1 - (2⁻¹ : ℝ) ^ (d + 1)) := by
        rw [pow_add, pow_succ]
        ring
      linarith
  have htail_le (a : 𝒜) (j : Fin m) (k d : ℕ) :
      |x (k + d) a j - x k a j| ≤ 2 * (2⁻¹ : ℝ) ^ k := by
    refine (htail a j k d).trans ?_
    have h1 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by positivity
    have h2 : 1 - (2⁻¹ : ℝ) ^ d ≤ 1 := by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ d by positivity]
    nlinarith
  let Γ (a : 𝒜) (j : Fin m) : ℝ := limUnder atTop (fun k ↦ x k a j)
  have h_tendsto (a : 𝒜) (j : Fin m) : Tendsto (fun k ↦ x k a j) atTop (𝓝 (Γ a j)) := by
    have hcauchy : CauchySeq (fun k ↦ x k a j) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4))
        (by norm_num : (2⁻¹ : ℝ) < 1)
      refine ⟨N, fun p hp q hq ↦ ?_⟩
      obtain ⟨dp, rfl⟩ := Nat.exists_eq_add_of_le hp
      obtain ⟨dq, rfl⟩ := Nat.exists_eq_add_of_le hq
      have h1 := htail_le a j N dp
      have h2 := htail_le a j N dq
      rw [Real.dist_eq]
      have h3 : |x (N + dp) a j - x (N + dq) a j| ≤
          |x (N + dp) a j - x N a j| + |x (N + dq) a j - x N a j| := by
        simpa [abs_sub_comm (x N a j)] using
          abs_sub_le (x (N + dp) a j) (x N a j) (x (N + dq) a j)
      linarith
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : Γ a j = l := hl.limUnder_eq
    rwa [hlim]
  have hΓ_meas : Measurable Γ := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    refine measurable_of_tendsto_metrizable (f := fun k a ↦ x k a j) (fun k ↦
      (measurable_from_top (f := fun idx : ℕ ↦ (e idx j : ℝ))).comp (seq k).property.1) ?_
    exact tendsto_pi_nhds.mpr fun a ↦ h_tendsto a j
  have hΓ_dom : ∀ (a : 𝒜) (b : ℬ), f (a, b) ≤ Γ a ⬝ᵥ φ b := by
    intro a b
    have h_seq_dom : ∀ k : ℕ, ∃ γ : Fin m → ℝ,
        (∀ j : Fin m, |γ j - x k a j| ≤ (2⁻¹ : ℝ) ^ k) ∧ f (a, b) ≤ γ ⬝ᵥ φ b := fun k ↦ by
      obtain ⟨γ, hγ_ball, hγ_dom⟩ := (seq k).property.2 a
      exact ⟨γ, hγ_ball, hγ_dom b⟩
    choose γ_seq hγ_ball hγ_dom using h_seq_dom
    have hΓ_approx (k : ℕ) (j : Fin m) : |Γ a j - x k a j| ≤ 2 * (2⁻¹ : ℝ) ^ k := by
      have ht0 : Tendsto (fun d ↦ x (k + d) a j - x k a j) atTop (𝓝 (Γ a j - x k a j)) := by
        simpa [add_comm] using
          ((h_tendsto a j).comp (tendsto_add_atTop_nat k)).sub_const (x k a j)
      have ht : Tendsto (fun d ↦ |x (k + d) a j - x k a j|) atTop (𝓝 |Γ a j - x k a j|) :=
        continuous_abs.continuousAt.tendsto.comp ht0
      exact le_of_tendsto ht (Eventually.of_forall fun d ↦ htail_le a j k d)
    have hγ_tendsto (j : Fin m) : Tendsto (fun k ↦ γ_seq k j) atTop (𝓝 (Γ a j)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hbound (k : ℕ) : ‖γ_seq k j - Γ a j‖ ≤ 3 * (2⁻¹ : ℝ) ^ k := by
        rw [Real.norm_eq_abs]
        have h1 := hγ_ball k j
        have h2 := hΓ_approx k j
        have h3 : |γ_seq k j - Γ a j| ≤ |γ_seq k j - x k a j| + |x k a j - Γ a j| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (x k a j) (Γ a j)] at h3
        linarith
      have hzero : Tendsto (fun k : ℕ ↦ (3 : ℝ) * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
            (by norm_num : (2⁻¹ : ℝ) < 1))
      exact squeeze_zero (fun k ↦ norm_nonneg _) hbound hzero
    have hdot_cont : Continuous (fun γ : Fin m → ℝ ↦ γ ⬝ᵥ φ b) := by
      simp only [dotProduct]
      fun_prop
    have hdot_tendsto :
        Tendsto (fun k ↦ γ_seq k ⬝ᵥ φ b) atTop (𝓝 (Γ a ⬝ᵥ φ b)) :=
      hdot_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hγ_tendsto)
    exact ge_of_tendsto hdot_tendsto (Eventually.of_forall hγ_dom)
  exact ⟨Γ, hΓ_meas, hΓ_dom⟩

/-- **Inner-product Borel hyperplane selection**: specialization of
`PaperLib.MeasureTheory.exists_measurable_dotProduct_hyperplane_selection` to a
finite-dimensional real inner-product space `E` equipped with its Borel σ-algebra. -/
theorem exists_measurable_inner_hyperplane_selection
    {𝒜 ℬ E : Type*}
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : 𝒜 × ℬ → ℝ} (hf : UpperSemianalytic f)
    {φ : ℬ → E} (hφ : Measurable φ)
    (hγ : ∃ γ : 𝒜 → E, ∀ (a : 𝒜) (b : ℬ), f (a, b) ≤ ⟪γ a, φ b⟫) :
    ∃ Γ : 𝒜 → E, Measurable Γ ∧ ∀ (a : 𝒜) (b : ℬ), f (a, b) ≤ ⟪Γ a, φ b⟫ := by
  let m : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let toCoord : E → Fin m → ℝ := fun x ↦ e (b.repr x)
  let fromCoord : (Fin m → ℝ) → E := fun v ↦ b.repr.symm (e.symm v)
  have hto_meas : Measurable toCoord := (e.continuous.comp b.repr.continuous).measurable
  have hfrom_meas : Measurable fromCoord :=
    (b.repr.symm.continuous.comp e.symm.continuous).measurable
  have hdot (u v : E) : toCoord u ⬝ᵥ toCoord v = ⟪u, v⟫ := by
    have h1 : toCoord u ⬝ᵥ toCoord v = ⟪b.repr u, b.repr v⟫ := by
      dsimp only [toCoord]
      rw [PiLp.inner_apply]
      simp only [dotProduct, e, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, b.repr.inner_map_map]
  obtain ⟨γ, hγ_dom⟩ := hγ
  obtain ⟨Γ', hΓ'_meas, hΓ'_dom⟩ :=
    exists_measurable_dotProduct_hyperplane_selection hf (hto_meas.comp hφ)
      ⟨fun a ↦ toCoord (γ a), fun a x ↦ by simpa [hdot] using hγ_dom a x⟩
  refine ⟨fun a ↦ fromCoord (Γ' a), hfrom_meas.comp hΓ'_meas, fun a x ↦ ?_⟩
  have hto_from (v : Fin m → ℝ) : toCoord (fromCoord v) = v := by
    simp [toCoord, fromCoord]
  have hinner : ⟪fromCoord (Γ' a), φ x⟫ = Γ' a ⬝ᵥ toCoord (φ x) := by
    rw [← hdot, hto_from]
  rw [hinner]
  exact hΓ'_dom a x

end BorelHyperplaneSelection

end PaperLib.MeasureTheory

namespace PaperLib.Convex

open _root_.Convex

section Witnesses

/-- Sharpness of `Fin (m + 1)` in `PaperLib.Convex.exists_supNormBall_dotProduct_ge_iff`: when
`m = 1`, `c = 0`, `r = 1`, `φ 0 = ![1]`, `φ 1 = ![-1]`, and `g ≡ 1`, every 1-point convex
combination satisfies the domination inequality, yet no `γ : Fin 1 → ℝ` dominates `g`. -/
theorem exists_supNormBall_dotProduct_ge_fin_one_sharp :
    let φ : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
    let g : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := 0
    (∀ (b : Fin 1 → Fin 2) (w : Fin 1 → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      ∑ i, w i * g (b i) ≤ c ⬝ᵥ (∑ i, w i • φ (b i)) + 1 * ∑ j, |∑ i, w i * φ (b i) j|) ∧
      ¬ ∃ γ : Fin 1 → ℝ, (∀ j, |γ j - c j| ≤ 1) ∧ ∀ b : Fin 2, g b ≤ γ ⬝ᵥ φ b := by
  intro φ g c
  constructor
  · intro b w _ hw_sum
    have hw0 : w 0 = 1 := by simpa using hw_sum
    have habs : |φ (b 0) 0| = 1 := by
      generalize b 0 = x
      fin_cases x <;> simp [φ]
    simp [g, c, hw0, habs]
  · rintro ⟨γ, -, hdom⟩
    have h0 := hdom 0
    have h1 := hdom 1
    simp only [g, φ, dotProduct, Fin.sum_univ_one] at h0 h1
    norm_num at h0 h1
    linarith

end Witnesses

end PaperLib.Convex

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section Witnesses

/-- Positive non-constant witness on `ℝ × ℝ`: for `f (a, b) = 2 * a * b - b ^ 2` and
`φ b = ![b, 1]`, Borel hyperplane selection yields a measurable `Γ : ℝ → Fin 2 → ℝ` with
`f (a, b) ≤ Γ a ⬝ᵥ φ b`, whereas no constant hyperplane `γ₀` dominates `f` uniformly. -/
private theorem exists_measurable_dotProduct_hyperplane_selection_quadratic_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 * p.2 - p.2 ^ 2
    let φ : ℝ → Fin 2 → ℝ := fun b ↦ ![b, 1]
    (∃ Γ : ℝ → Fin 2 → ℝ, Measurable Γ ∧ ∀ a b, f (a, b) ≤ Γ a ⬝ᵥ φ b) ∧
      ¬ ∃ γ₀ : Fin 2 → ℝ, ∀ a b, f (a, b) ≤ γ₀ ⬝ᵥ φ b := by
  intro f φ
  constructor
  · have hf_meas : Measurable f := (by fun_prop : Continuous f).measurable
    have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun j ↦ by
      fin_cases j
      · simp only [φ, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        exact measurable_id
      · simp [φ]
    refine exists_measurable_dotProduct_hyperplane_selection
      (Measurable.upperSemianalytic hf_meas) hφ_meas ⟨fun a ↦ ![2 * a, 0], fun a b ↦ ?_⟩
    simp only [f, φ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg b]
  · rintro ⟨γ₀, hdom⟩
    have h := hdom ((γ₀ 0 + γ₀ 1 + 2) / 2) 1
    simp only [f, φ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith

/-- Sharpness witness for
`PaperLib.MeasureTheory.exists_measurable_dotProduct_hyperplane_selection`: if upper
semi-analyticity of `f` is dropped, there exist `f : ℝ × ℝ → ℝ` and measurable
`φ : ℝ → Fin 1 → ℝ` admitting a pointwise dominating `γ` everywhere yet no Borel measurable
dominating selector `Γ` (and consequently `f` is not upper semi-analytic). -/
theorem exists_not_measurable_hyperplane_selection_without_upperSemianalytic :
    ∃ (f : ℝ × ℝ → ℝ) (φ : ℝ → Fin 1 → ℝ),
      Measurable φ ∧
      (∃ γ : ℝ → Fin 1 → ℝ, ∀ (a b : ℝ), f (a, b) ≤ γ a ⬝ᵥ φ b) ∧
      ¬ UpperSemianalytic f ∧
      ¬ ∃ Γ : ℝ → Fin 1 → ℝ, Measurable Γ ∧ ∀ (a b : ℝ), f (a, b) ≤ Γ a ⬝ᵥ φ b := by
  classical
  obtain ⟨S, hS_not_analytic⟩ := exists_not_isBorelAnalytic_real
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ S then p.2 else -p.2
  let φ : ℝ → Fin 1 → ℝ := fun b _ ↦ b
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hγ_pt : ∃ γ : ℝ → Fin 1 → ℝ, ∀ (a b : ℝ), f (a, b) ≤ γ a ⬝ᵥ φ b :=
    ⟨fun a _ ↦ if a ∈ S then 1 else -1, fun a b ↦ by
      by_cases ha : a ∈ S <;> simp [f, φ, ha, dotProduct]⟩
  have hno_meas : ¬ ∃ Γ : ℝ → Fin 1 → ℝ, Measurable Γ ∧ ∀ (a b : ℝ), f (a, b) ≤ Γ a ⬝ᵥ φ b := by
    rintro ⟨Γ, hΓ_meas, hΓ_dom⟩
    have hS_eq : S = (fun a ↦ Γ a 0) ⁻¹' Set.Ioi 0 := by
      ext a
      simp only [Set.mem_preimage, Set.mem_Ioi]
      constructor
      · intro ha
        have h1 := hΓ_dom a 1
        simp only [f, ha, ↓reduceIte, φ, dotProduct, Fin.sum_univ_one, mul_one] at h1
        linarith
      · intro hpos
        by_contra ha
        have h1 := hΓ_dom a 1
        have hm1 := hΓ_dom a (-1)
        simp only [f, ha, ↓reduceIte, φ, dotProduct, Fin.sum_univ_one, mul_one, mul_neg,
          neg_neg] at h1 hm1
        linarith
    have hS_meas : MeasurableSet S := by
      rw [hS_eq]
      exact measurableSet_Ioi.preimage ((measurable_pi_apply 0).comp hΓ_meas)
    exact hS_not_analytic (MeasurableSet.isBorelAnalytic hS_meas)
  have hnot_usa : ¬ UpperSemianalytic f := fun hf_usa ↦
    hno_meas (exists_measurable_dotProduct_hyperplane_selection hf_usa hφ_meas hγ_pt)
  exact ⟨f, φ, hφ_meas, hγ_pt, hnot_usa, hno_meas⟩

end Witnesses

end PaperLib.MeasureTheory
