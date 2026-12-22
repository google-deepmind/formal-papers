/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kolmogorov–Arnold–Lorentz–Kahane Superposition Theorem

Provides the universal real-domain and compact-box formulations of the Kolmogorov–Arnold–Lorentz–
Kahane superposition theorem (factored through the canonical Baire-category proof in
`PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition`), together with a sharp
quantitative non-representability lower bound showing that a single outer term cannot uniformly
approximate the bilinear function `(x₀ - 1 / 2) * (x₁ - 1 / 2)` for `d ≥ 2`:

1. **Universal Unit-Cube Superposition (`exists_kolmogorov_superposition_unitCube_monotone`,
   `exists_kolmogorov_superposition_unitCube`)**:
   For every `d : ℕ`, there exist `2 * d + 1` families of continuous monotone inner functions
   `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function
   `f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ)` admits a single outer function `φ : C(ℝ, ℝ)` with
   `f x = ∑ i, φ (∑ q, ψ i q (x q : ℝ))` on `[0, 1]^d`.
2. **Compact-Box Extensions**:
   * `exists_kolmogorov_superposition_piIcc_common_outer`: universal inner maps `ψ` and shared
     outer map `φ` on any compact product box `(q : Fin d) → Set.Icc (a q) (b q)`.
   * `exists_kolmogorov_superposition_piIcc`: standard `(φ_i, ψ_{i,q})` form on any compact box.
   * `exists_kolmogorov_superposition_pi_Icc_fun`: unbundled `ContinuousOn` form on
     `Set.univ.pi (fun q ↦ Set.Icc (a q) (b q))`.
3. **Single-Outer-Sum Lower Bound (`sup_abs_sum_single_outer_sub_bilinear_ge`)**:
   For `2 ≤ d` and any `φ : C(ℝ, ℝ)`, `ψ : Fin d → C(ℝ, ℝ)`, there exists `x` in `[0, 1]^d`
   such that `1 / 8 ≤ |φ (∑ q, ψ q (x q : ℝ)) -`
   `((x ⟨0, _⟩ : ℝ) - 1 / 2) * ((x ⟨1, _⟩ : ℝ) - 1 / 2)|`.

## Main declarations

* `KolmogorovSuperposition.exists_kolmogorov_superposition_unitCube_monotone`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_unitCube`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc_common_outer`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_piIcc`
* `KolmogorovSuperposition.exists_kolmogorov_superposition_pi_Icc_fun`
* `KolmogorovSuperposition.sup_abs_sum_single_outer_sub_bilinear_ge`

## References

* Sidharth S. Menon, Ameya D. Jagtap, *FEKAN: Feature-Enriched Kolmogorov-Arnold Networks*,
  arXiv:2602.16530 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace KolmogorovSuperposition

/-! ### 1. Universal Kolmogorov Superposition on `[0, 1]^d` -/

/-- **Monotone universal Kolmogorov–Arnold–Lorentz–Kahane superposition theorem on `[0, 1]^d`**:
for every dimension `d : ℕ`, there exist `2 * d + 1` families of continuous monotone inner
functions `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function
`f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ)` is represented exactly on `[0, 1]^d` as
`f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ))` for a single continuous outer
function `φ : C(ℝ, ℝ)`. -/
theorem exists_kolmogorov_superposition_unitCube_monotone (d : ℕ) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      (∀ i q, Monotone (ψ i q)) ∧
      ∀ f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ φ : C(ℝ, ℝ), ∀ x : Fin d → Set.Icc (0 : ℝ) 1,
          f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ)) :=
  ContinuousMap.exists_kolmogorovSuperposition_piIcc_common_outer
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)

/-- **Universal Kolmogorov–Arnold–Lorentz–Kahane superposition theorem on `[0, 1]^d`**:
for every dimension `d : ℕ`, there exist `2 * d + 1` families of continuous inner functions
`ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function
`f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ)` is represented exactly on `[0, 1]^d` as
`f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ))` for a single continuous outer
function `φ : C(ℝ, ℝ)`. -/
theorem exists_kolmogorov_superposition_unitCube (d : ℕ) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      ∀ f : C(Fin d → Set.Icc (0 : ℝ) 1, ℝ),
        ∃ φ : C(ℝ, ℝ), ∀ x : Fin d → Set.Icc (0 : ℝ) 1,
          f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  obtain ⟨ψ, _, hψ⟩ := exists_kolmogorov_superposition_unitCube_monotone d
  exact ⟨ψ, hψ⟩

/-! ### 2. General Compact-Box Extensions -/

/-- **Kolmogorov superposition on an arbitrary compact box with shared outer function**:
given `a b : Fin d → ℝ` with `a q ≤ b q` for all `q`, there exist universal inner functions
`ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)` such that every continuous function on
`∏ q, Set.Icc (a q) (b q)` admits a single continuous outer function `φ : C(ℝ, ℝ)` with
`f x = ∑ i, φ (∑ q, ψ i q (x q : ℝ))`. -/
theorem exists_kolmogorov_superposition_piIcc_common_outer {d : ℕ}
    (a b : Fin d → ℝ) (hab : ∀ q, a q ≤ b q) :
    ∃ ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ),
      ∀ f : C((q : Fin d) → Set.Icc (a q) (b q), ℝ),
        ∃ φ : C(ℝ, ℝ), ∀ x : (q : Fin d) → Set.Icc (a q) (b q),
          f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  obtain ⟨ψ, _, hψ⟩ := ContinuousMap.exists_kolmogorovSuperposition_piIcc_common_outer a b hab
  exact ⟨ψ, hψ⟩

/-- **Kolmogorov superposition on an arbitrary compact box**: every continuous function `f` on
`(q : Fin d) → Set.Icc (a q) (b q)` admits continuous functions `φ i` and `ψ i q` with
`f x = ∑ i, φ i (∑ q, ψ i q (x q : ℝ))`. -/
theorem exists_kolmogorov_superposition_piIcc {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ q, a q ≤ b q) (f : C((q : Fin d) → Set.Icc (a q) (b q), ℝ)) :
    ∃ (φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)),
      ∀ x : (q : Fin d) → Set.Icc (a q) (b q),
        f x = ∑ i : Fin (2 * d + 1), φ i (∑ q : Fin d, ψ i q (x q : ℝ)) := by
  obtain ⟨ψ, hψ⟩ := exists_kolmogorov_superposition_piIcc_common_outer a b hab
  obtain ⟨φ, hφ⟩ := hψ f
  exact ⟨fun _ ↦ φ, ψ, hφ⟩

/-- **Unbundled `ContinuousOn` Kolmogorov superposition on a compact box**: every function `f`
continuous on `Set.univ.pi (fun q ↦ Set.Icc (a q) (b q))` admits a single continuous outer
function `φ : C(ℝ, ℝ)` and continuous inner functions `ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)`
such that `f x = ∑ i, φ (∑ q, ψ i q (x q))` on the box. -/
theorem exists_kolmogorov_superposition_pi_Icc_fun {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ q, a q ≤ b q) {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.univ.pi fun q ↦ Set.Icc (a q) (b q))) :
    ∃ (φ : C(ℝ, ℝ)) (ψ : Fin (2 * d + 1) → Fin d → C(ℝ, ℝ)),
      ∀ x ∈ Set.univ.pi (fun q ↦ Set.Icc (a q) (b q)),
        f x = ∑ i : Fin (2 * d + 1), φ (∑ q : Fin d, ψ i q (x q)) := by
  let embed : ((q : Fin d) → Set.Icc (a q) (b q)) → (Fin d → ℝ) := fun x q ↦ (x q : ℝ)
  have hembed_cont : Continuous embed :=
    continuous_pi fun q ↦ continuous_subtypeVal.comp (continuous_apply q)
  have hembed_mem : ∀ x, embed x ∈ Set.univ.pi (fun q ↦ Set.Icc (a q) (b q)) :=
    fun x q _ ↦ (x q).property
  let fC : C((q : Fin d) → Set.Icc (a q) (b q), ℝ) :=
    ⟨f ∘ embed, hf.comp_continuous hembed_cont hembed_mem⟩
  obtain ⟨ψ, hψ⟩ := exists_kolmogorov_superposition_piIcc_common_outer a b hab
  obtain ⟨φ, hφ⟩ := hψ fC
  refine ⟨φ, ψ, fun x hx ↦ ?_⟩
  let x' : (q : Fin d) → Set.Icc (a q) (b q) := fun q ↦ ⟨x q, hx q (Set.mem_univ q)⟩
  have hfx : fC x' = f x := rfl
  simpa [x', hfx] using hφ x'

/-! ### 3. Sharpness / Non-Representability Lower Bound for a Single Outer Term -/

/-- **Single-outer-term non-representability lower bound**: for any `d ≥ 2`, any single outer
function `φ : C(ℝ, ℝ)`, and any inner functions `ψ : Fin d → C(ℝ, ℝ)`, there exists a point
`x` in `[0, 1]^d` where
`|φ (∑ q, ψ q (x q : ℝ)) - ((x ⟨0, _⟩ : ℝ) - 1 / 2) * ((x ⟨1, _⟩ : ℝ) - 1 / 2)|`
is at least `1 / 8`. -/
theorem sup_abs_sum_single_outer_sub_bilinear_ge {d : ℕ} (hd : 2 ≤ d)
    (φ : C(ℝ, ℝ)) (ψ : Fin d → C(ℝ, ℝ)) :
    ∃ x : Fin d → Set.Icc (0 : ℝ) 1,
      (1 / 8 : ℝ) ≤ |φ (∑ q : Fin d, ψ q (x q : ℝ)) -
        ((x ⟨0, by omega⟩ : ℝ) - 1 / 2) * ((x ⟨1, by omega⟩ : ℝ) - 1 / 2)| := by
  by_contra hneg
  push Not at hneg
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let z1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let mkPt (u v : Set.Icc (0 : ℝ) 1) : Fin d → Set.Icc (0 : ℝ) 1 :=
    fun q ↦ if q = i0 then u else if q = i1 then v else z0
  have hmk0 (u v : Set.Icc (0 : ℝ) 1) : mkPt u v i0 = u := by simp [mkPt]
  have hmk1 (u v : Set.Icc (0 : ℝ) 1) : mkPt u v i1 = v := by simp [mkPt, hi01.symm]
  let rest : ℝ := ∑ q ∈ (Finset.univ.erase i0).erase i1, ψ q 0
  let S (u v : ℝ) : ℝ := ψ i0 u + ψ i1 v + rest
  have hS_eq : ∀ u v : Set.Icc (0 : ℝ) 1,
      ∑ q : Fin d, ψ q (mkPt u v q : ℝ) = S (u : ℝ) (v : ℝ) := by
    intro u v
    have h1 : ∑ q : Fin d, ψ q (mkPt u v q : ℝ) =
        ψ i0 (u : ℝ) + ∑ q ∈ Finset.univ.erase i0, ψ q (mkPt u v q : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun q ↦ ψ q (mkPt u v q : ℝ)) (Finset.mem_univ i0),
        hmk0]
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    have h2 : ∑ q ∈ Finset.univ.erase i0, ψ q (mkPt u v q : ℝ) =
        ψ i1 (v : ℝ) + ∑ q ∈ (Finset.univ.erase i0).erase i1, ψ q (mkPt u v q : ℝ) := by
      rw [← Finset.add_sum_erase (Finset.univ.erase i0)
        (fun q ↦ ψ q (mkPt u v q : ℝ)) hi1_mem, hmk1]
    have h3 : ∑ q ∈ (Finset.univ.erase i0).erase i1, ψ q (mkPt u v q : ℝ) = rest := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : q ≠ i1 := (Finset.mem_erase.mp hq).1
      have hq0 : q ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [mkPt, hq0, hq1, z0]
    rw [h1, h2, h3]
    dsimp [S]
    ring
  have h00 := hneg (mkPt z0 z0)
  have h11 := hneg (mkPt z1 z1)
  have h10 := hneg (mkPt z1 z0)
  have h01 := hneg (mkPt z0 z1)
  rw [hS_eq, hmk0, hmk1] at h00 h11 h10 h01
  change |φ (S 0 0) - (0 - 1 / 2) * (0 - 1 / 2)| < 1 / 8 at h00
  change |φ (S 1 1) - (1 - 1 / 2) * (1 - 1 / 2)| < 1 / 8 at h11
  change |φ (S 1 0) - (1 - 1 / 2) * (0 - 1 / 2)| < 1 / 8 at h10
  change |φ (S 0 1) - (0 - 1 / 2) * (1 - 1 / 2)| < 1 / 8 at h01
  rw [abs_lt] at h00 h11 h10 h01
  let a : ℝ := S 0 0
  let b : ℝ := S 1 1
  let c : ℝ := S 1 0
  let e : ℝ := S 0 1
  have hsum : a + b = c + e := by dsimp [a, b, c, e, S]; ring
  have hdiag_cont : ContinuousOn (fun t : ℝ ↦ S t t) (Set.uIcc 0 1) :=
    ((ψ i0).continuous.add (ψ i1).continuous |>.add continuous_const).continuousOn
  have hanti_cont : ContinuousOn (fun t : ℝ ↦ S (1 - t) t) (Set.uIcc 0 1) :=
    ((((ψ i0).continuous.comp (continuous_const.sub continuous_id)).add
      (ψ i1).continuous).add continuous_const).continuousOn
  have hdiag_ivt : ∀ y ∈ Set.uIcc a b, ∃ t ∈ Set.Icc (0 : ℝ) 1, S t t = y := by
    intro y hy
    have himg : Set.uIcc (S 0 0) (S 1 1) ⊆ (fun t : ℝ ↦ S t t) '' Set.uIcc 0 1 :=
      intermediate_value_uIcc hdiag_cont
    obtain ⟨t, ht, hSt⟩ := himg hy
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨t, ht, hSt⟩
  have hanti_ivt : ∀ y ∈ Set.uIcc c e, ∃ t ∈ Set.Icc (0 : ℝ) 1, S (1 - t) t = y := by
    intro y hy
    have himg : Set.uIcc (S (1 - 0) 0) (S (1 - 1) 1) ⊆
        (fun t : ℝ ↦ S (1 - t) t) '' Set.uIcc 0 1 :=
      intermediate_value_uIcc hanti_cont
    have hy' : y ∈ Set.uIcc (S (1 - 0) 0) (S (1 - 1) 1) := by
      simpa [c, e] using hy
    obtain ⟨t, ht, hSt⟩ := himg hy'
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨t, ht, hSt⟩
  have hcases : c ∈ Set.uIcc a b ∨ e ∈ Set.uIcc a b ∨ a ∈ Set.uIcc c e := by
    by_contra hnone
    simp only [not_or, Set.mem_uIcc, not_and_or, not_le] at hnone
    have hout : ∀ {u v w : ℝ}, (u < v ∨ w < u) ∧ (u < w ∨ v < u) →
        (u < v ∧ u < w) ∨ (v < u ∧ w < u) := by
      rintro u v w ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · linarith
      · linarith
      · exact Or.inr ⟨h2, h1⟩
    rcases hnone with ⟨hc_out, he_out, ha_out⟩
    rcases hout hc_out with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
      rcases hout he_out with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;>
      rcases hout ha_out with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      linarith
  rcases hcases with hc | he | ha
  · obtain ⟨t, ht, hSt⟩ := hdiag_ivt c hc
    have hpt := hneg (mkPt ⟨t, ht⟩ ⟨t, ht⟩)
    rw [hS_eq, hmk0, hmk1] at hpt
    change |φ (S t t) - (t - 1 / 2) * (t - 1 / 2)| < 1 / 8 at hpt
    rw [hSt, abs_lt] at hpt
    have hsq : 0 ≤ (t - 1 / 2) * (t - 1 / 2) := mul_self_nonneg (t - 1 / 2)
    linarith
  · obtain ⟨t, ht, hSt⟩ := hdiag_ivt e he
    have hpt := hneg (mkPt ⟨t, ht⟩ ⟨t, ht⟩)
    rw [hS_eq, hmk0, hmk1] at hpt
    change |φ (S t t) - (t - 1 / 2) * (t - 1 / 2)| < 1 / 8 at hpt
    rw [hSt, abs_lt] at hpt
    have hsq : 0 ≤ (t - 1 / 2) * (t - 1 / 2) := mul_self_nonneg (t - 1 / 2)
    linarith
  · obtain ⟨t, ht, hSt⟩ := hanti_ivt a ha
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have hpt := hneg (mkPt ⟨1 - t, h1t⟩ ⟨t, ht⟩)
    rw [hS_eq, hmk0, hmk1] at hpt
    change |φ (S (1 - t) t) - (1 - t - 1 / 2) * (t - 1 / 2)| < 1 / 8 at hpt
    rw [hSt, abs_lt] at hpt
    have hsq : (1 - t - 1 / 2) * (t - 1 / 2) ≤ 0 := by
      have hid : (1 - t - 1 / 2) * (t - 1 / 2) = -((t - 1 / 2) * (t - 1 / 2)) := by ring
      rw [hid]
      exact neg_nonpos.mpr (mul_self_nonneg (t - 1 / 2))
    linarith

end KolmogorovSuperposition
