/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.SpanningTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hepp-Sector Cluster Integrability Engine

This module proves the abstract finite-measure tree-peeling integrability theorem
`MeasureTheory.lintegral_cluster_kernel_lt_top` on `Fin n → X` for any `σ`-finite measure space
`(X, μ)` supporting radial annulus bounds for a root distance `rootDist : X → ℝ` and a symmetric
pair distance `pairDist : X → X → ℝ`. It also provides the diagonal null-set helper
`MeasureTheory.measure_pi_coord_eq_null`.

## Main declarations

* `MeasureTheory.lintegral_cluster_kernel_lt_top`: finiteness of the Lebesgue integral of
  `∏ i, rootDist (x i) ^ (d * (α i - 1)) * ∏_{i < j} pairDist (x i) (x j) ^ (2 * d * θ)`
  over `(Fin n → X, Measure.pi fun _ ↦ μ)` under negative coupling `θ < 0` with `-1 / n < θ`
  and `0 < α i + (n - 1) * θ`.
* `MeasureTheory.measure_pi_coord_eq_null`: for a non-atomic `σ`-finite measure `μ`, the coordinate
  diagonal `{x : Fin n → X | x i = x j}` (`i ≠ j`) has `Measure.pi`-measure zero.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set SimpleGraph
open scoped BigOperators ENNReal

namespace MeasureTheory

private def clusterEdgeWeight {X : Type*} {m : ℕ} (rootDist : X → ℝ) (pairDist : X → X → ℝ)
    (hsymm : ∀ a b, pairDist a b = pairDist b a) (x : Fin m → X) :
    Sym2 (Option (Fin m)) → ℝ :=
  Sym2.lift ⟨fun u v ↦ match u, v with
      | none, none => 0
      | none, some i => rootDist (x i)
      | some i, none => rootDist (x i)
      | some i, some j => if i = j then 0 else pairDist (x i) (x j),
    fun u v ↦ by cases u <;> cases v <;> simp [eq_comm, hsymm]⟩

private lemma clusterEdgeWeight_mk {X : Type*} {m : ℕ} (rootDist : X → ℝ)
    (pairDist : X → X → ℝ) (hsymm : ∀ a b, pairDist a b = pairDist b a) (x : Fin m → X)
    (u v : Option (Fin m)) :
    clusterEdgeWeight rootDist pairDist hsymm x s(u, v) = match u, v with
      | none, none => 0
      | none, some i => rootDist (x i)
      | some i, none => rootDist (x i)
      | some i, some j => if i = j then 0 else pairDist (x i) (x j) := rfl

private lemma clusterEdgeWeight_none_some {X : Type*} {m : ℕ} (rootDist : X → ℝ)
    (pairDist : X → X → ℝ) (hsymm : ∀ a b, pairDist a b = pairDist b a) (x : Fin m → X)
    (i : Fin m) :
    clusterEdgeWeight rootDist pairDist hsymm x s(none, some i) = rootDist (x i) := rfl

private lemma clusterEdgeWeight_some_some {X : Type*} {m : ℕ} (rootDist : X → ℝ)
    (pairDist : X → X → ℝ) (hsymm : ∀ a b, pairDist a b = pairDist b a) (x : Fin m → X)
    {i j : Fin m} (hij : i ≠ j) :
    clusterEdgeWeight rootDist pairDist hsymm x s(some i, some j) = pairDist (x i) (x j) := by
  simp [clusterEdgeWeight_mk, hij]

private lemma measurable_clusterEdgeWeight {X : Type*} [MeasurableSpace X] {m : ℕ}
    (rootDist : X → ℝ) (pairDist : X → X → ℝ) (hsymm : ∀ a b, pairDist a b = pairDist b a)
    (hrm : Measurable rootDist) (hpm : Measurable (Function.uncurry pairDist))
    (s : Sym2 (Option (Fin m))) :
    Measurable (fun x : Fin m → X ↦ clusterEdgeWeight rootDist pairDist hsymm x s) := by
  induction s using Sym2.ind with | _ u v =>
  simp_rw [clusterEdgeWeight_mk]
  cases u with
  | none =>
      cases v with
      | none => exact measurable_const
      | some i => exact hrm.comp (measurable_pi_apply i)
  | some i =>
      cases v with
      | none => exact hrm.comp (measurable_pi_apply i)
      | some j =>
          by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ↓reduceIte]
            have hpair : Measurable (fun x : Fin m → X ↦ (x i, x j)) :=
              (measurable_pi_apply i).prodMk (measurable_pi_apply j)
            have hcomp : Measurable
                (Function.uncurry pairDist ∘ fun x : Fin m → X ↦ (x i, x j)) := hpm.comp hpair
            simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp

private def clusterDomSet {X : Type*} {m : ℕ} (supp : Set X) (rootDist : X → ℝ)
    (pairDist : X → X → ℝ) (hsymm : ∀ a b, pairDist a b = pairDist b a)
    (e : Fin m → Sym2 (Option (Fin m))) : Set (Fin m → X) :=
  {x | (∀ i : Fin m, x i ∈ supp) ∧
    (∀ k : Fin m, 0 < clusterEdgeWeight rootDist pairDist hsymm x (e k) ∧
      clusterEdgeWeight rootDist pairDist hsymm x (e k) ≤ 1) ∧
    Antitone (fun k ↦ clusterEdgeWeight rootDist pairDist hsymm x (e k))}

private lemma measurableSet_clusterDomSet {X : Type*} [MeasurableSpace X] {m : ℕ}
    {supp : Set X} (hsupp : MeasurableSet supp)
    (rootDist : X → ℝ) (pairDist : X → X → ℝ) (hsymm : ∀ a b, pairDist a b = pairDist b a)
    (hrm : Measurable rootDist) (hpm : Measurable (Function.uncurry pairDist))
    (e : Fin m → Sym2 (Option (Fin m))) :
    MeasurableSet (clusterDomSet supp rootDist pairDist hsymm e) := by
  have hmeas : ∀ k, Measurable (fun x : Fin m → X ↦
      clusterEdgeWeight rootDist pairDist hsymm x (e k)) :=
    fun k ↦ measurable_clusterEdgeWeight rootDist pairDist hsymm hrm hpm (e k)
  have heq : clusterDomSet supp rootDist pairDist hsymm e =
      (⋂ i : Fin m, (fun x : Fin m → X ↦ x i) ⁻¹' supp) ∩
      (⋂ k : Fin m, ({x | 0 < clusterEdgeWeight rootDist pairDist hsymm x (e k)} ∩
        {x | clusterEdgeWeight rootDist pairDist hsymm x (e k) ≤ 1})) ∩
      ⋂ k₁ : Fin m, ⋂ k₂ : Fin m, ⋂ (_ : k₁ ≤ k₂),
        {x | clusterEdgeWeight rootDist pairDist hsymm x (e k₂) ≤
          clusterEdgeWeight rootDist pairDist hsymm x (e k₁)} := by
    ext x
    simp only [clusterDomSet, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, Antitone]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, fun k₁ k₂ hle ↦ h2 hle⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨h0, h1, fun k₁ k₂ hle ↦ h2 k₁ k₂ hle⟩⟩
  rw [heq]
  exact ((MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hsupp).inter
    (MeasurableSet.iInter fun k ↦ (measurableSet_lt measurable_const (hmeas k)).inter
      (measurableSet_le (hmeas k) measurable_const))).inter
    (MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (hmeas k₂) (hmeas k₁))

private lemma lintegral_annulus_step {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (distFn : X → ℝ) {d C ε lo hi a0 : ℝ} (hε : 0 < ε)
    (hlo : 0 < lo) (hlo_hi : lo ≤ hi) (hhi : hi ≤ 1)
    (h_pos : ∀ {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + d →
      (∫⁻ y : X, ({y : X | 0 < distFn y ∧ distFn y ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (distFn y ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / (γ + d)) * ENNReal.ofReal (b ^ (γ + d)))
    (h_neg : ∀ {a γ : ℝ}, 0 < a → a ≤ 1 → γ + d < 0 →
      (∫⁻ y : X, ({y : X | a ≤ distFn y}).indicator
        (fun y ↦ ENNReal.ofReal (distFn y ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / -(γ + d)) * ENNReal.ofReal (a ^ (γ + d))) :
    (0 < a0 → (∫⁻ y : X, ({y : X | 0 < distFn y ∧ distFn y ≤ hi}).indicator
        (fun y ↦ ENNReal.ofReal (distFn y ^ (a0 - d))) y ∂μ) ≤
      ENNReal.ofReal (C / a0) * ENNReal.ofReal (hi ^ a0)) ∧
    (a0 < 0 → (∫⁻ y : X, ({y : X | lo ≤ distFn y}).indicator
        (fun y ↦ ENNReal.ofReal (distFn y ^ (a0 - d))) y ∂μ) ≤
      ENNReal.ofReal (C / -a0) * ENNReal.ofReal (lo ^ a0)) ∧
    (a0 = 0 → (∫⁻ y : X, ({y : X | 0 < distFn y ∧ lo ≤ distFn y ∧ distFn y ≤ hi}).indicator
        (fun y ↦ ENNReal.ofReal (distFn y ^ (a0 - d))) y ∂μ) ≤
      ENNReal.ofReal (C / ε) * ENNReal.ofReal (hi ^ ε) * ENNReal.ofReal (lo ^ (-ε))) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · simpa only [sub_add_cancel] using h_pos (γ := a0 - d) (hlo.le.trans hlo_hi) hhi (by linarith)
  · simpa only [sub_add_cancel] using h_neg (γ := a0 - d) hlo (hlo_hi.trans hhi) (by linarith)
  · subst ha
    have hpt : ∀ y : X,
        ({y : X | 0 < distFn y ∧ lo ≤ distFn y ∧ distFn y ≤ hi}).indicator
          (fun y ↦ ENNReal.ofReal (distFn y ^ (0 - d))) y ≤
          ENNReal.ofReal (lo ^ (-ε)) *
            ({y : X | 0 < distFn y ∧ distFn y ≤ hi}).indicator
              (fun y ↦ ENNReal.ofReal (distFn y ^ (-d + ε))) y := fun y ↦ by
      by_cases hy : 0 < distFn y ∧ lo ≤ distFn y ∧ distFn y ≤ hi
      · have hy1 : y ∈ {y : X | 0 < distFn y ∧ lo ≤ distFn y ∧ distFn y ≤ hi} := hy
        have hy2 : y ∈ {y : X | 0 < distFn y ∧ distFn y ≤ hi} := ⟨hy.1, hy.2.2⟩
        rw [indicator_of_mem hy1, indicator_of_mem hy2,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hlo.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc distFn y ^ (0 - d) = distFn y ^ (-d + ε) * distFn y ^ (-ε) := by
              rw [← Real.rpow_add hy.1]; congr 1; ring
          _ ≤ distFn y ^ (-d + ε) * lo ^ (-ε) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hlo hy.2.1 (neg_nonpos.mpr hε.le))
                (Real.rpow_nonneg hy.1.le _)
          _ = lo ^ (-ε) * distFn y ^ (-d + ε) := mul_comm _ _
      · have hy1 : y ∉ {y : X | 0 < distFn y ∧ lo ≤ distFn y ∧ distFn y ≤ hi} := hy
        rw [indicator_of_notMem hy1]; exact zero_le
    calc (∫⁻ y : X, ({y : X | 0 < distFn y ∧ lo ≤ distFn y ∧ distFn y ≤ hi}).indicator
            (fun y ↦ ENNReal.ofReal (distFn y ^ (0 - d))) y ∂μ)
        ≤ ∫⁻ y : X, ENNReal.ofReal (lo ^ (-ε)) *
            ({y : X | 0 < distFn y ∧ distFn y ≤ hi}).indicator
              (fun y ↦ ENNReal.ofReal (distFn y ^ (-d + ε))) y ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (lo ^ (-ε)) *
            (∫⁻ y : X, ({y : X | 0 < distFn y ∧ distFn y ≤ hi}).indicator
              (fun y ↦ ENNReal.ofReal (distFn y ^ (-d + ε))) y ∂μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (lo ^ (-ε)) *
            (ENNReal.ofReal (C / ((-d + ε) + d)) * ENNReal.ofReal (hi ^ ((-d + ε) + d))) :=
          mul_le_mul_of_nonneg_left (h_pos (γ := -d + ε) (hlo.le.trans hlo_hi) hhi (by linarith))
            (by simp)
      _ = ENNReal.ofReal (C / ε) * ENNReal.ofReal (hi ^ ε) * ENNReal.ofReal (lo ^ (-ε)) := by
          simp only [neg_add_cancel_comm]; ring

private lemma prod_merge_one_opt {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (b : Fin m → ℝ) (d c : ℝ) (idx : Option (Fin m)) :
    ENNReal.ofReal ((idx.elim 1 w) ^ c) * ∏ j : Fin m, ENNReal.ofReal (w j ^ (b j - d)) =
      ∏ j : Fin m, ENNReal.ofReal (w j ^ (b j + (if idx = some j then c else 0) - d)) := by
  cases idx with
  | none =>
      simp only [Option.elim_none, Real.one_rpow, ENNReal.ofReal_one, one_mul, reduceCtorEq,
        ↓reduceIte, add_zero]
  | some i =>
      simp only [Option.elim_some]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hw i).le _), ← Real.rpow_add (hw i)]
      congr 1
      · congr 2; simp only [↓reduceIte]; ring
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : some i ≠ some j := fun h ↦ (Finset.mem_erase.mp hj).1 (Option.some.inj h).symm
        simp only [hji, ↓reduceIte, add_zero]

private lemma lintegral_clusterDomSet_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {supp : Set X} (hsupp : MeasurableSet supp)
    (rootDist : X → ℝ) (pairDist : X → X → ℝ)
    (hsymm : ∀ a b, pairDist a b = pairDist b a)
    (hrm : Measurable rootDist) (hpm : Measurable (Function.uncurry pairDist))
    {d C ε : ℝ} (hε : 0 < ε)
    (hr_pos : ∀ {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + d →
      (∫⁻ y : X, ({y : X | 0 < rootDist y ∧ rootDist y ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / (γ + d)) * ENNReal.ofReal (b ^ (γ + d)))
    (hr_neg : ∀ {a γ : ℝ}, 0 < a → a ≤ 1 → γ + d < 0 →
      (∫⁻ y : X, ({y : X | a ≤ rootDist y}).indicator
        (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / -(γ + d)) * ENNReal.ofReal (a ^ (γ + d)))
    (hp_pos : ∀ (z : X) {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + d →
      (∫⁻ y : X, ({y : X | 0 < pairDist y z ∧ pairDist y z ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (pairDist y z ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / (γ + d)) * ENNReal.ofReal (b ^ (γ + d)))
    (hp_neg : ∀ (z : X) {a γ : ℝ}, 0 < a → a ≤ 1 → γ + d < 0 →
      (∫⁻ y : X, ({y : X | a ≤ pairDist y z}).indicator
        (fun y ↦ ENNReal.ofReal (pairDist y z ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / -(γ + d)) * ENNReal.ofReal (a ^ (γ + d))) :
    ∀ (m : ℕ) (T : SimpleGraph (Option (Fin m))) (e : Fin m → Sym2 (Option (Fin m)))
      (a : Fin m → ℝ),
      T.IsTree → Function.Injective e → (∀ k : Fin m, e k ∈ T.edgeSet) →
      (∀ k : Fin m, (m : ℝ) * ε < ∑ j ∈ Finset.Ici k, a j) →
      (∫⁻ x : Fin m → X,
        (clusterDomSet supp rootDist pairDist hsymm e).indicator
          (fun x ↦ ∏ k : Fin m, ENNReal.ofReal
            (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
          x ∂(Measure.pi fun _ ↦ μ)) < ⊤ := by
  intro m
  induction m with
  | zero =>
      intro T e a _ _ _ _
      calc (∫⁻ x : Fin 0 → X,
            (clusterDomSet supp rootDist pairDist hsymm e).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
            ∂(Measure.pi fun _ ↦ μ))
          ≤ ∫⁻ _ : Fin 0 → X, (1 : ℝ≥0∞) ∂(Measure.pi fun _ ↦ μ) :=
            lintegral_mono fun _ ↦ indicator_le_self _ _ _
        _ < ⊤ := by simp
  | succ m ih =>
      intro T e a hT he_inj he_mem ha
      classical
      have hcard : T.edgeFinset.card = m + 1 := by
        have h := hT.card_edgeFinset
        simp only [Fintype.card_option, Fintype.card_fin] at h; omega
      have he_img := edgeFinset_eq_image hcard he_inj he_mem
      obtain ⟨p, u, hadj_pu, hu_uniq⟩ := exists_leaf_some T hT
      have he0_mem : s(some p, u) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadj_pu
      rw [← he_img] at he0_mem
      obtain ⟨k₀, _, hk₀_eq⟩ := Finset.mem_image.mp he0_mem
      have hp_not_mem : ∀ j : Fin m, some p ∉ e (k₀.succAbove j) := fun j hp_in ↦ by
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hp_in
        have hadj_pw : T.Adj (some p) w := by
          have := he_mem (k₀.succAbove j); rw [hw] at this; exact this
        exact Fin.succAbove_ne k₀ j (he_inj (by rw [hw, hu_uniq w hadj_pw, hk₀_eq]))
      have hbij : Function.Bijective (fun v : Option (Fin m) ↦
          (⟨Option.map p.succAbove v, by cases v <;> simp [Fin.succAbove_ne]⟩ :
            {w : Option (Fin (m + 1)) // w ≠ some p})) := by
        refine ⟨fun _ _ h ↦ Option.map_injective Fin.succAbove_right_injective
          (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ ?_⟩
        cases w with
        | none => exact ⟨none, rfl⟩
        | some i =>
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hw (congrArg some h))
            exact ⟨some j, rfl⟩
      let φ := Equiv.ofBijective _ hbij
      let invMap : Option (Fin (m + 1)) → Option (Fin m) := fun w ↦
        if hw : w = some p then none else φ.symm ⟨w, hw⟩
      have hinv_map : ∀ {w : Option (Fin (m + 1))}, w ≠ some p →
          Option.map p.succAbove (invMap w) = w := fun hw ↦ by
        dsimp only [invMap]; split_ifs with h
        · exact absurd h hw
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨_, h⟩)
      let T' : SimpleGraph (Option (Fin m)) := T.comap (Option.map p.succAbove)
      have hT' : T'.IsTree := isTree_comap_succAbove hT ⟨u, hadj_pu, hu_uniq⟩
      let e' : Fin m → Sym2 (Option (Fin m)) := fun j ↦ (e (k₀.succAbove j)).map invMap
      have he'_map : ∀ j : Fin m, (e' j).map (Option.map p.succAbove) = e (k₀.succAbove j) := by
        intro j; have hnot := hp_not_mem j
        generalize hs_eq : e (k₀.succAbove j) = s at hnot ⊢
        induction s using Sym2.ind with | _ w₁ w₂ =>
        have hw1 : w₁ ≠ some p := fun h ↦ hnot (h ▸ Sym2.mem_mk_left w₁ w₂)
        have hw2 : w₂ ≠ some p := fun h ↦ hnot (h ▸ Sym2.mem_mk_right w₁ w₂)
        simp only [e', hs_eq, Sym2.map_mk]
        rw [hinv_map hw1, hinv_map hw2]
      have he'_inj : Function.Injective e' := fun j₁ j₂ h ↦
        Fin.succAbove_right_injective <| he_inj <| by
          rw [← he'_map j₁, ← he'_map j₂]; exact congrArg (Sym2.map (Option.map p.succAbove)) h
      have he'_mem : ∀ j : Fin m, e' j ∈ T'.edgeSet := fun j ↦ by
        have hm := he_mem (k₀.succAbove j); rw [← he'_map j] at hm
        revert hm; refine Sym2.ind (fun _ _ ↦ id) (e' j)
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) p
      have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) p
      have hweight_e' : ∀ (y : X) (x' : Fin m → X) (j : Fin m),
          clusterEdgeWeight rootDist pairDist hsymm (E.symm (y, x')) (e (k₀.succAbove j)) =
            clusterEdgeWeight rootDist pairDist hsymm x' (e' j) := fun y x' j ↦ by
        rw [← he'_map j]; generalize e' j = s; induction s using Sym2.ind with | _ v₁ v₂ =>
        cases v₁ with
        | none => cases v₂ <;> simp [E, clusterEdgeWeight_mk]
        | some i₁ =>
            cases v₂ with
            | none => simp [E, clusterEdgeWeight_mk]
            | some i₂ =>
                simp only [Sym2.map_mk, Option.map_some, clusterEdgeWeight_mk,
                  Fin.succAbove_right_injective.eq_iff, E,
                  MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                  Fin.insertNth_apply_succAbove]
      have hF_meas : Measurable (fun x : Fin (m + 1) → X ↦
          (clusterDomSet supp rootDist pairDist hsymm e).indicator
            (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
              (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d))) x) :=
        Measurable.indicator (Finset.measurable_prod Finset.univ fun k _ ↦
          ENNReal.measurable_ofReal.comp
            ((measurable_clusterEdgeWeight rootDist pairDist hsymm hrm hpm (e k)).pow_const _))
          (measurableSet_clusterDomSet hsupp rootDist pairDist hsymm hrm hpm e)
      have hF' : Measurable (fun z : X × (Fin m → X) ↦
          (clusterDomSet supp rootDist pairDist hsymm e).indicator
            (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
              (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
            (E.symm z)) := hF_meas.comp E.symm.measurable
      have hcomp := (hE.symm).lintegral_comp_emb E.symm.measurableEmbedding (f := fun x ↦
        (clusterDomSet supp rootDist pairDist hsymm e).indicator
          (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
            (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d))) x)
      rw [← hcomp, lintegral_prod_symm' _ hF']
      have hdom_sub : ∀ (y : X) (x' : Fin m → X),
          E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e →
            x' ∈ clusterDomSet supp rootDist pairDist hsymm e' := fun y x' ⟨hs, hb, ha'⟩ ↦
        ⟨fun i ↦ by simpa [E] using hs (p.succAbove i),
          fun j ↦ by rw [← hweight_e' y x' j]; exact hb (k₀.succAbove j),
          fun j₁ j₂ hle ↦ by
            dsimp only
            rw [← hweight_e' y x' j₁, ← hweight_e' y x' j₂]
            exact ha' ((Fin.strictMono_succAbove k₀).monotone hle)⟩
      have hprod_split : ∀ (y : X) (x' : Fin m → X),
          (∏ k : Fin (m + 1), ENNReal.ofReal
              (clusterEdgeWeight rootDist pairDist hsymm (E.symm (y, x')) (e k) ^ (a k - d))) =
            ENNReal.ofReal (clusterEdgeWeight rootDist pairDist hsymm (E.symm (y, x'))
                (e k₀) ^ (a k₀ - d)) *
              ∏ j : Fin m, ENNReal.ofReal
                (clusterEdgeWeight rootDist pairDist hsymm x' (e' j) ^
                  (a (k₀.succAbove j) - d)) := fun y x' ↦ by
        rw [Fin.prod_univ_succAbove _ k₀]; congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by rw [hweight_e' y x' j]
      obtain ⟨distFn, hdist_eq, h_pos, h_neg⟩ : ∃ distFn : (Fin m → X) → X → ℝ,
          (∀ y x', clusterEdgeWeight rootDist pairDist hsymm (E.symm (y, x')) (e k₀) =
            distFn x' y) ∧
          (∀ x' {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + d →
            (∫⁻ y : X, ({y : X | 0 < distFn x' y ∧ distFn x' y ≤ b}).indicator
              (fun y ↦ ENNReal.ofReal (distFn x' y ^ γ)) y ∂μ) ≤
              ENNReal.ofReal (C / (γ + d)) * ENNReal.ofReal (b ^ (γ + d))) ∧
          (∀ x' {a γ : ℝ}, 0 < a → a ≤ 1 → γ + d < 0 →
            (∫⁻ y : X, ({y : X | a ≤ distFn x' y}).indicator
              (fun y ↦ ENNReal.ofReal (distFn x' y ^ γ)) y ∂μ) ≤
              ENNReal.ofReal (C / -(γ + d)) * ENNReal.ofReal (a ^ (γ + d))) := by
        have hu_ne : u ≠ some p := hadj_pu.ne'
        cases u with
        | none =>
            refine ⟨fun _ y ↦ rootDist y, fun y x' ↦ ?_, fun _ ↦ hr_pos, fun _ ↦ hr_neg⟩
            rw [hk₀_eq, Sym2.eq_swap, clusterEdgeWeight_none_some]; simp [E]
        | some q =>
            obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq (fun h ↦ hu_ne (congrArg some h))
            refine ⟨fun x' y ↦ pairDist y (x' q'), fun y x' ↦ ?_,
              fun x' ↦ hp_pos (x' q'), fun x' ↦ hp_neg (x' q')⟩
            rw [hk₀_eq, ← hq', clusterEdgeWeight_some_some _ _ _ _ (Fin.succAbove_ne p q').symm]
            simp [E]
      have hpeel_bound : ∀ (K' : ℝ≥0∞), K' < ⊤ →
          ∀ (i_hi i_lo : Option (Fin m)) (c_hi c_lo : ℝ),
          let a' : Fin m → ℝ := fun j ↦
            a (k₀.succAbove j) + (if i_hi = some j then c_hi else 0) +
              (if i_lo = some j then c_lo else 0)
          (∀ k : Fin m, (m : ℝ) * ε < ∑ j ∈ Finset.Ici k, a' j) →
          (∀ x' ∈ clusterDomSet supp rootDist pairDist hsymm e',
            (∫⁻ y : X,
              ({y : X | E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e}).indicator
                (fun y ↦ ENNReal.ofReal (distFn x' y ^ (a k₀ - d))) y ∂μ) ≤
              K' * ENNReal.ofReal
                  ((i_hi.elim 1 (fun j ↦ clusterEdgeWeight rootDist pairDist hsymm x' (e' j))) ^
                    c_hi) *
                ENNReal.ofReal
                  ((i_lo.elim 1 (fun j ↦ clusterEdgeWeight rootDist pairDist hsymm x' (e' j))) ^
                    c_lo)) →
          (∫⁻ x' : Fin m → X, ∫⁻ y : X,
            (clusterDomSet supp rootDist pairDist hsymm e).indicator
              (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
                (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
              (E.symm (y, x')) ∂μ ∂(Measure.pi fun _ ↦ μ)) < ⊤ := by
        intro K' hK' i_hi i_lo c_hi c_lo a' ha' hstep_mem
        have houter : ∀ x' : Fin m → X,
            (∫⁻ y : X,
              (clusterDomSet supp rootDist pairDist hsymm e).indicator
                (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
                  (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
                (E.symm (y, x')) ∂μ) ≤
              K' * (clusterDomSet supp rootDist pairDist hsymm e').indicator
                (fun x' ↦ ∏ j : Fin m, ENNReal.ofReal
                  (clusterEdgeWeight rootDist pairDist hsymm x' (e' j) ^ (a' j - d))) x' := by
          intro x'
          by_cases hx' : x' ∈ clusterDomSet supp rootDist pairDist hsymm e'
          · rw [indicator_of_mem hx']
            let w' : Fin m → ℝ := fun j ↦ clusterEdgeWeight rootDist pairDist hsymm x' (e' j)
            have hw'_pos : ∀ j, 0 < w' j := fun j ↦ (hx'.2.1 j).1
            have hcongr : (∫⁻ y : X,
                  (clusterDomSet supp rootDist pairDist hsymm e).indicator
                    (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
                      (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
                    (E.symm (y, x')) ∂μ) =
                (∫⁻ y : X,
                  ({y : X | E.symm (y, x') ∈
                      clusterDomSet supp rootDist pairDist hsymm e}).indicator
                    (fun y ↦ ENNReal.ofReal (distFn x' y ^ (a k₀ - d))) y ∂μ) *
                  ∏ j : Fin m, ENNReal.ofReal (w' j ^ (a (k₀.succAbove j) - d)) := by
              rw [← lintegral_mul_const' _ _
                (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne]
              refine lintegral_congr fun y ↦ ?_
              by_cases hy : E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e
              · have hy' : y ∈ {y : X | E.symm (y, x') ∈
                    clusterDomSet supp rootDist pairDist hsymm e} := hy
                rw [indicator_of_mem hy, indicator_of_mem hy', hprod_split y x', hdist_eq y x']
              · have hy' : y ∉ {y : X | E.symm (y, x') ∈
                    clusterDomSet supp rootDist pairDist hsymm e} := hy
                rw [indicator_of_notMem hy, indicator_of_notMem hy', zero_mul]
            rw [hcongr]
            calc _ ≤ (K' * ENNReal.ofReal ((i_hi.elim 1 w') ^ c_hi) *
                    ENNReal.ofReal ((i_lo.elim 1 w') ^ c_lo)) *
                    ∏ j : Fin m, ENNReal.ofReal (w' j ^ (a (k₀.succAbove j) - d)) :=
                  mul_le_mul_of_nonneg_right (hstep_mem x' hx') (by positivity)
              _ = K' * (ENNReal.ofReal ((i_hi.elim 1 w') ^ c_hi) *
                    (ENNReal.ofReal ((i_lo.elim 1 w') ^ c_lo) *
                      ∏ j : Fin m, ENNReal.ofReal (w' j ^ (a (k₀.succAbove j) - d)))) := by ring
              _ = K' * ∏ j : Fin m, ENNReal.ofReal (w' j ^ (a' j - d)) := by
                  rw [prod_merge_one_opt w' hw'_pos (fun j ↦ a (k₀.succAbove j)) d c_lo i_lo,
                    prod_merge_one_opt w' hw'_pos _ d c_hi i_hi]
                  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
                  dsimp only [a']; congr 2; ring
          · rw [indicator_of_notMem hx', mul_zero]
            have h0 : ∀ y : X, (clusterDomSet supp rootDist pairDist hsymm e).indicator
                (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
                  (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
                (E.symm (y, x')) = 0 := fun y ↦ by
              rw [indicator_of_notMem (mt (hdom_sub y x') hx')]
            simp [h0]
        calc (∫⁻ x' : Fin m → X, ∫⁻ y : X,
                (clusterDomSet supp rootDist pairDist hsymm e).indicator
                  (fun x ↦ ∏ k : Fin (m + 1), ENNReal.ofReal
                    (clusterEdgeWeight rootDist pairDist hsymm x (e k) ^ (a k - d)))
                  (E.symm (y, x')) ∂μ ∂(Measure.pi fun _ ↦ μ))
            ≤ ∫⁻ x' : Fin m → X, K' *
                (clusterDomSet supp rootDist pairDist hsymm e').indicator
                  (fun x' ↦ ∏ j : Fin m, ENNReal.ofReal
                    (clusterEdgeWeight rootDist pairDist hsymm x' (e' j) ^ (a' j - d))) x'
                ∂(Measure.pi fun _ ↦ μ) := lintegral_mono houter
          _ = K' * ∫⁻ x' : Fin m → X,
                (clusterDomSet supp rootDist pairDist hsymm e').indicator
                  (fun x' ↦ ∏ j : Fin m, ENNReal.ofReal
                    (clusterEdgeWeight rootDist pairDist hsymm x' (e' j) ^ (a' j - d))) x'
                ∂(Measure.pi fun _ ↦ μ) := lintegral_const_mul' _ _ hK'.ne
          _ < ⊤ := ENNReal.mul_lt_top hK' (ih T' e' a' hT' he'_inj he'_mem ha')
      rcases lt_trichotomy (a k₀) 0 with ha_neg | ha_zero | ha_pos
      · have hk_last : k₀ ≠ Fin.last m := by
          intro hlast; have h1 := ha k₀
          have hIci : Finset.Ici k₀ = {k₀} := by
            ext r
            simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
            have := Nat.lt_succ_iff.mp r.isLt; have : k₀.val = m := by rw [hlast]; simp
            omega
          rw [hIci, Finset.sum_singleton] at h1
          have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ε := by positivity
          linarith
        have hkm : k₀.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k₀.isLt)
          (fun h ↦ hk_last (Fin.ext h))
        let i : Fin m := ⟨k₀.val, hkm⟩
        have hik_eq : k₀ = i.castSucc := Fin.ext rfl
        have hik_lt : k₀ < k₀.succAbove i := by
          rw [hik_eq, Fin.succAbove_of_le_castSucc _ _ le_rfl]; exact i.castSucc_lt_succ
        refine hpeel_bound (ENNReal.ofReal (C / -a k₀)) ENNReal.ofReal_lt_top none (some i) 0 (a k₀)
          (by simpa only [reduceCtorEq, ↓reduceIte, add_zero, Option.some.injEq, eq_comm] using
            Fin.sum_Ici_peel_add k₀ hε ha (Or.inr hik_eq))
          fun x' hx' ↦ ?_
        let lo := clusterEdgeWeight rootDist pairDist hsymm x' (e' i)
        have hstep := (lintegral_annulus_step μ (distFn x') hε (hx'.2.1 i).1 le_rfl
          (hx'.2.1 i).2 (h_pos x') (h_neg x')).2.1 ha_neg
        simp only [Option.elim_none, Option.elim_some, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
        refine le_trans (lintegral_mono fun y ↦ ?_) hstep
        by_cases hy : E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e
        · have hy1 : y ∈ {y : X | E.symm (y, x') ∈
              clusterDomSet supp rootDist pairDist hsymm e} := hy
          have hlo_le : y ∈ {y : X | lo ≤ distFn x' y} := by
            change lo ≤ distFn x' y
            dsimp only [lo]; rw [← hdist_eq y x', ← hweight_e' y x' i]; exact hy.2.2 hik_lt.le
          rw [indicator_of_mem hy1, indicator_of_mem hlo_le]
        · have hy1 : y ∉ {y : X | E.symm (y, x') ∈
              clusterDomSet supp rootDist pairDist hsymm e} := hy
          rw [indicator_of_notMem hy1]; exact zero_le
      · obtain ⟨i, hik_eq, ha'⟩ := Fin.sum_Ici_peel_zero k₀ hε ha ha_zero
        have hik_lt : k₀ < k₀.succAbove i := by
          rw [hik_eq, Fin.succAbove_of_le_castSucc _ _ le_rfl]; exact i.castSucc_lt_succ
        let i_hi : Option (Fin m) := if hk : k₀ = 0 then none else some ⟨k₀.val - 1, by omega⟩
        have ha'' : ∀ k : Fin m, (m : ℝ) * ε < ∑ j ∈ Finset.Ici k,
            (a (k₀.succAbove j) + (if i_hi = some j then ε else 0) +
              (if some i = some j then -ε else 0)) := fun k ↦ by
          convert ha' k using 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : (if i_hi = some j then ε else 0) =
              if hk : k₀ ≠ 0 then if j = ⟨k₀.val - 1, by omega⟩ then ε else 0 else 0 := by
            by_cases hk0 : k₀ = 0
            · simp only [i_hi, hk0, ne_eq, not_true_eq_false, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
            · simp only [i_hi, hk0, ne_eq, not_false_eq_true, ↓reduceDIte, Option.some.injEq]
              by_cases hjl : j = ⟨k₀.val - 1, by omega⟩
              · simp only [hjl, ↓reduceIte]
              · have hs : ¬ (⟨k₀.val - 1, by omega⟩ : Fin m) = j := fun h ↦ hjl h.symm
                simp only [hjl, hs, ↓reduceIte]
          have h2 : (if some i = some j then -ε else 0) = -(if j = i then ε else 0) := by
            by_cases hji : j = i
            · simp only [hji, ↓reduceIte]
            · have hs : ¬ some i = some j := fun h ↦ hji (Option.some.inj h).symm
              simp only [hji, hs, ↓reduceIte, neg_zero]
          rw [h1, h2]; ring
        refine hpeel_bound (ENNReal.ofReal (C / ε)) ENNReal.ofReal_lt_top i_hi (some i) ε (-ε)
          ha'' fun x' hx' ↦ ?_
        let lo := clusterEdgeWeight rootDist pairDist hsymm x' (e' i)
        let hi := i_hi.elim 1 (fun j ↦ clusterEdgeWeight rootDist pairDist hsymm x' (e' j))
        have hlo_hi : lo ≤ hi := by
          by_cases hk0 : k₀ = 0
          · simp only [hi, i_hi, hk0, ↓reduceDIte, Option.elim_none]
            exact (hx'.2.1 i).2
          · simp only [hi, i_hi, hk0, ↓reduceDIte, Option.elim_some]
            have hle : (⟨k₀.val - 1, by omega⟩ : Fin m) ≤ i := by
              rw [Fin.le_iff_val_le_val]
              have hik_val : i.val = k₀.val := (congrArg Fin.val hik_eq).symm
              change k₀.val - 1 ≤ i.val; omega
            exact hx'.2.2 hle
        have hhi_le1 : hi ≤ 1 := by
          by_cases hk0 : k₀ = 0
          · simp [hi, i_hi, hk0]
          · simp only [hi, i_hi, hk0, ↓reduceDIte, Option.elim_some]; exact (hx'.2.1 _).2
        have hstep := (lintegral_annulus_step μ (distFn x') hε (hx'.2.1 i).1 hlo_hi hhi_le1
          (h_pos x') (h_neg x')).2.2 ha_zero
        refine le_trans (lintegral_mono fun y ↦ ?_) hstep
        by_cases hy : E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e
        · have hy1 : y ∈ {y : X | E.symm (y, x') ∈
              clusterDomSet supp rootDist pairDist hsymm e} := hy
          have h0_lt : 0 < distFn x' y := by rw [← hdist_eq y x']; exact (hy.2.1 k₀).1
          have hlo_le : lo ≤ distFn x' y := by
            dsimp only [lo]; rw [← hdist_eq y x', ← hweight_e' y x' i]; exact hy.2.2 hik_lt.le
          have h_le_hi : distFn x' y ≤ hi := by
            rw [← hdist_eq y x']
            by_cases hk0 : k₀ = 0
            · simp only [hi, i_hi, hk0, ↓reduceDIte, Option.elim_none]
              rw [← hk0]; exact (hy.2.1 k₀).2
            · simp only [hi, i_hi, hk0, ↓reduceDIte, Option.elim_some]
              rw [← hweight_e' y x' ⟨k₀.val - 1, by omega⟩]
              have hlt : (⟨k₀.val - 1, by omega⟩ : Fin m).castSucc < k₀ := by
                change k₀.val - 1 < k₀.val; exact Nat.sub_lt (Fin.pos_of_ne_zero hk0) one_pos
              have hlt' : k₀.succAbove ⟨k₀.val - 1, by omega⟩ < k₀ := by
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact hlt
              exact hy.2.2 hlt'.le
          have hy2 : y ∈ {y : X | 0 < distFn x' y ∧ lo ≤ distFn x' y ∧ distFn x' y ≤ hi} :=
            ⟨h0_lt, hlo_le, h_le_hi⟩
          rw [indicator_of_mem hy1, indicator_of_mem hy2]
        · have hy1 : y ∉ {y : X | E.symm (y, x') ∈
              clusterDomSet supp rootDist pairDist hsymm e} := hy
          rw [indicator_of_notMem hy1]; exact zero_le
      · by_cases hk0 : k₀ = 0
        · refine hpeel_bound (ENNReal.ofReal (C / a k₀)) ENNReal.ofReal_lt_top none none 0 0
            (fun k ↦ by
              have hm_lt : (m : ℝ) * ε < ((m + 1 : ℕ) : ℝ) * ε := by
                rw [Nat.cast_add, Nat.cast_one]; nlinarith
              simp only [reduceCtorEq, ↓reduceIte, add_zero]
              have h0n : ¬ k.castSucc < k₀ := not_lt.mpr (by rw [hk0]; exact Fin.zero_le _)
              rw [Fin.sum_Ici_peel_succAbove]
              simp only [h0n, ↓reduceIte]
              exact hm_lt.trans (ha k.succ))
            fun x' _ ↦ ?_
          have hstep := (lintegral_annulus_step μ (distFn x') hε one_pos le_rfl le_rfl
            (h_pos x') (h_neg x')).1 ha_pos
          simp only [Option.elim_none, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hstep ⊢
          rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at hstep
          refine le_trans (lintegral_mono fun y ↦ ?_) hstep
          by_cases hy : E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e
          · have hy1 : y ∈ {y : X | E.symm (y, x') ∈
                clusterDomSet supp rootDist pairDist hsymm e} := hy
            have hy2 : y ∈ {y : X | 0 < distFn x' y ∧ distFn x' y ≤ 1} := by
              change 0 < distFn x' y ∧ distFn x' y ≤ 1; rw [← hdist_eq y x']; exact hy.2.1 k₀
            rw [indicator_of_mem hy1, indicator_of_mem hy2]
          · have hy1 : y ∉ {y : X | E.symm (y, x') ∈
                clusterDomSet supp rootDist pairDist hsymm e} := hy
            rw [indicator_of_notMem hy1]; exact zero_le
        · have hk0_pos : 0 < k₀.val := Fin.pos_of_ne_zero hk0
          let i : Fin m := ⟨k₀.val - 1, by omega⟩
          have hik_lt : i.castSucc < k₀ := by change k₀.val - 1 < k₀.val; omega
          have hik_succ : k₀ = i.succ := Fin.ext (by change k₀.val = (k₀.val - 1) + 1; omega)
          have hki_lt : k₀.succAbove i < k₀ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hik_lt]; exact hik_lt
          have ha' : ∀ k : Fin m, (m : ℝ) * ε < ∑ j ∈ Finset.Ici k,
              (a (k₀.succAbove j) + (if some i = some j then a k₀ else 0) +
                (if none = some j then 0 else 0)) := fun k ↦ by
            convert Fin.sum_Ici_peel_add k₀ hε ha (Or.inl hik_succ) k using 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hji : j = i
            · have he : some i = some j := congrArg some hji.symm
              simp only [hji, he, reduceCtorEq, ↓reduceIte, add_zero]
            · have hsne : ¬ some i = some j := fun h ↦ hji (Option.some.inj h).symm
              simp only [hji, hsne, reduceCtorEq, ↓reduceIte, add_zero]
          refine hpeel_bound (ENNReal.ofReal (C / a k₀)) ENNReal.ofReal_lt_top (some i) none
            (a k₀) 0 ha' fun x' hx' ↦ ?_
          let hi := clusterEdgeWeight rootDist pairDist hsymm x' (e' i)
          have hstep := (lintegral_annulus_step μ (distFn x') hε (hx'.2.1 i).1 le_rfl
            (hx'.2.1 i).2 (h_pos x') (h_neg x')).1 ha_pos
          simp only [Option.elim_some, Option.elim_none, Real.rpow_zero, ENNReal.ofReal_one,
            mul_one]
          refine le_trans (lintegral_mono fun y ↦ ?_) hstep
          by_cases hy : E.symm (y, x') ∈ clusterDomSet supp rootDist pairDist hsymm e
          · have hy1 : y ∈ {y : X | E.symm (y, x') ∈
                clusterDomSet supp rootDist pairDist hsymm e} := hy
            have hy2 : y ∈ {y : X | 0 < distFn x' y ∧ distFn x' y ≤ hi} := by
              refine ⟨by rw [← hdist_eq y x']; exact (hy.2.1 k₀).1, ?_⟩
              dsimp only [hi]; rw [← hdist_eq y x', ← hweight_e' y x' i]; exact hy.2.2 hki_lt.le
            rw [indicator_of_mem hy1, indicator_of_mem hy2]
          · have hy1 : y ∉ {y : X | E.symm (y, x') ∈
                clusterDomSet supp rootDist pairDist hsymm e} := hy
            rw [indicator_of_notMem hy1]; exact zero_le

/-- Abstract Hepp-sector cluster integrability theorem on `Fin n → X` for negative pair coupling
`θ < 0` with `-1 / n < θ` and `0 < α i + (n - 1) * θ`. -/
theorem lintegral_cluster_kernel_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {supp : Set X} (hsupp : MeasurableSet supp)
    (hsupp_null : μ suppᶜ = 0)
    (rootDist : X → ℝ) (pairDist : X → X → ℝ)
    (hsymm : ∀ a b, pairDist a b = pairDist b a)
    (hrm : Measurable rootDist) (hpm : Measurable (Function.uncurry pairDist))
    (hr1 : ∀ x ∈ supp, rootDist x ≤ 1) (hp1 : ∀ x ∈ supp, ∀ y ∈ supp, pairDist x y ≤ 1)
    {d C : ℝ} (hd : 0 < d)
    (hr_pos : ∀ {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + d →
      (∫⁻ y : X, ({y : X | 0 < rootDist y ∧ rootDist y ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / (γ + d)) * ENNReal.ofReal (b ^ (γ + d)))
    (hr_neg : ∀ {a γ : ℝ}, 0 < a → a ≤ 1 → γ + d < 0 →
      (∫⁻ y : X, ({y : X | a ≤ rootDist y}).indicator
        (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / -(γ + d)) * ENNReal.ofReal (a ^ (γ + d)))
    (hp_pos : ∀ (z : X) {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + d →
      (∫⁻ y : X, ({y : X | 0 < pairDist y z ∧ pairDist y z ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (pairDist y z ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / (γ + d)) * ENNReal.ofReal (b ^ (γ + d)))
    (hp_neg : ∀ (z : X) {a γ : ℝ}, 0 < a → a ≤ 1 → γ + d < 0 →
      (∫⁻ y : X, ({y : X | a ≤ pairDist y z}).indicator
        (fun y ↦ ENNReal.ofReal (pairDist y z ^ γ)) y ∂μ) ≤
        ENNReal.ofReal (C / -(γ + d)) * ENNReal.ofReal (a ^ (γ + d)))
    {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) (θ : ℝ)
    (hα_le : ∀ i : Fin n, α i ≤ 1) (hθ_neg : θ < 0) (hθ_gt : -(1 : ℝ) / n < θ)
    (hαθ : ∀ i : Fin n, 0 < α i + (n - 1 : ℝ) * θ) :
    (∫⁻ x : Fin n → X,
      ({x : Fin n → X | (∀ i, 0 < rootDist (x i)) ∧
          (∀ i j, i ≠ j → 0 < pairDist (x i) (x j))}).indicator
        (fun x ↦ (∏ i : Fin n, ENNReal.ofReal (rootDist (x i) ^ (d * (α i - 1)))) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ENNReal.ofReal (pairDist (x i) (x j) ^ (2 * d * θ)))
        x ∂(Measure.pi fun _ ↦ μ)) < ⊤ := by
  classical
  have h1θ : 0 < d * (1 + (n : ℝ) * θ) := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : 0 < 1 + (n : ℝ) * θ := by
      calc 0 = 1 + (n : ℝ) * (-(1 : ℝ) / n) := by field_simp [hn'.ne']; ring
        _ < 1 + (n : ℝ) * θ := by gcongr
    exact mul_pos hd hsum
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let δ := min (d * (1 + (n : ℝ) * θ))
    (Finset.univ.inf' hne_univ fun i : Fin n ↦ d * (α i + (n - 1 : ℝ) * θ))
  have hδ : 0 < δ := lt_min h1θ ((Finset.lt_inf'_iff _).mpr fun i _ ↦ mul_pos hd (hαθ i))
  let ε := δ / (2 * n)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hε_bound : (n : ℝ) * ε < δ := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ) * (δ / (2 * n)) = δ / 2 := by field_simp [hn'.ne']
      _ < δ := half_lt_self hδ
  have hfin : Finite (SimpleGraph (Option (Fin n))) :=
    Finite.of_injective (fun G : SimpleGraph (Option (Fin n)) ↦ G.Adj)
      (fun _ _ h ↦ SimpleGraph.ext h)
  have hfin_sub : Finite {T : SimpleGraph (Option (Fin n)) | T.IsTree} :=
    @Subtype.finite (SimpleGraph (Option (Fin n))) hfin (fun T ↦ T.IsTree)
  let trees : Finset (SimpleGraph (Option (Fin n))) :=
    (@Set.toFinite (SimpleGraph (Option (Fin n))) {T | T.IsTree} hfin_sub).toFinset
  let sectorPairs := (trees ×ˢ (Finset.univ : Finset (Fin n → Sym2 (Option (Fin n))))).filter
    fun te ↦ Function.Injective te.2 ∧ (∀ k : Fin n, te.2 k ∈ te.1.edgeSet)
  let goodSet : Set (Fin n → X) :=
    {x | (∀ i, x i ∈ supp) ∧ (∀ i, 0 < rootDist (x i)) ∧
      (∀ i j, i ≠ j → 0 < pairDist (x i) (x j))}
  let F : (Fin n → X) → ℝ≥0∞ := fun x ↦
    (∏ i : Fin n, ENNReal.ofReal (rootDist (x i) ^ (d * (α i - 1)))) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ENNReal.ofReal (pairDist (x i) (x j) ^ (2 * d * θ))
  have hL_eq : (∫⁻ x : Fin n → X,
        ({x : Fin n → X | (∀ i, 0 < rootDist (x i)) ∧
            (∀ i j, i ≠ j → 0 < pairDist (x i) (x j))}).indicator F x
        ∂(Measure.pi fun _ ↦ μ)) =
      ∫⁻ x : Fin n → X, goodSet.indicator F x ∂(Measure.pi fun _ ↦ μ) := by
    have hsupp_ae : (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → X | ¬ ∀ i, x i ∈ supp} = 0 := by
      rw [show {x : Fin n → X | ¬ ∀ i, x i ∈ supp} = ⋃ i : Fin n, (fun x ↦ x i) ⁻¹' suppᶜ by
        ext x; simp]
      exact measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null (fun _ ↦ μ) hsupp_null
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hsupp_ae] with x hx
    by_cases hg : (∀ i, 0 < rootDist (x i)) ∧ (∀ i j, i ≠ j → 0 < pairDist (x i) (x j))
    · rw [indicator_of_mem hg, indicator_of_mem (show x ∈ goodSet from ⟨hx, hg.1, hg.2⟩)]
    · have hnot : x ∉ goodSet := fun ⟨_, h1, h2⟩ ↦ hg ⟨h1, h2⟩
      rw [indicator_of_notMem hg, indicator_of_notMem hnot]
  rw [hL_eq]
  let cutFn (e : Fin n → Sym2 (Option (Fin n))) (u v : Option (Fin n)) : Fin n :=
    kruskalCutFn hn e u v
  let γFn (e : Fin n → Sym2 (Option (Fin n))) (m : Fin n) : ℝ :=
    (∑ i : Fin n, if cutFn e none (some i) = m then d * (α i - 1) else 0) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        if cutFn e (some i) (some j) = m then 2 * d * θ else 0
  have hvalid_sector : ∀ (T : SimpleGraph (Option (Fin n))) (e : Fin n → Sym2 (Option (Fin n))),
      T.IsTree → Function.Injective e → (∀ k, e k ∈ T.edgeSet) →
      ∀ k₀ : Fin n, δ ≤ ∑ m ∈ Finset.Ici k₀, (γFn e m + d) := by
    intro T e hT he_inj he_mem k₀
    let G := SimpleGraph.fromEdgeSet (e '' {k | k₀ ≤ k})
    have hG_le : G ≤ T := fun u v huv ↦ by
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      obtain ⟨⟨k, _, hk_eq⟩, _⟩ := huv; have hm := he_mem k; rw [hk_eq] at hm; exact hm
    have hG_acyc : G.IsAcyclic := hT.isAcyclic.anti hG_le
    have hG_edges : G.edgeSet = e '' {k | k₀ ≤ k} := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
      rintro s ⟨k, _, rfl⟩; exact T.not_isDiag_of_mem_edgeSet (he_mem k)
    have hG_ncard : G.edgeSet.ncard = (Finset.Ici k₀).card := by
      have heq : {k : Fin n | k₀ ≤ k} = (Finset.Ici k₀ : Set (Fin n)) := Set.ext fun _ ↦ by
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ici]
      rw [hG_edges, Set.ncard_image_of_injective _ he_inj, heq, Set.ncard_coe_finset]
    have hcut_iff : ∀ u v : Option (Fin n), k₀ ≤ cutFn e u v ↔ G.Reachable u v := fun u v ↦
      kruskalCutFn_ge_iff hn T hT e he_inj he_mem k₀ u v
    let V_C (C : G.ConnectedComponent) : Finset (Fin n) :=
      Finset.univ.filter (fun i ↦ some i ∈ C.supp)
    let C₀ := G.connectedComponentMk none
    have hle_ncard : ∀ C : G.ConnectedComponent, 1 ≤ C.supp.ncard := fun C ↦
      (Set.ncard_pos (Set.toFinite C.supp)).mpr C.nonempty_supp
    have hsum_d : ∑ _m ∈ Finset.Ici k₀, d =
        ∑ C : G.ConnectedComponent, ((C.supp.ncard - 1 : ℕ) : ℝ) * d := by
      have hcard_sum : (Finset.Ici k₀).card = ∑ C : G.ConnectedComponent, (C.supp.ncard - 1) := by
        rw [← hG_ncard]
        have h1 := hG_acyc.ncard_edgeSet_add_card_connectedComponent
        have h2 := G.sum_connectedComponent_ncard_supp
        have h3 : Nat.card G.ConnectedComponent = ∑ _ : G.ConnectedComponent, 1 := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := G.ConnectedComponent),
            Finset.card_eq_sum_ones]
        have hsum_add : (∑ C : G.ConnectedComponent, (C.supp.ncard - 1)) +
            ∑ _ : G.ConnectedComponent, 1 = ∑ C : G.ConnectedComponent, C.supp.ncard := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (hle_ncard C)
        omega
      rw [Finset.sum_const, nsmul_eq_mul, hcard_sum, Nat.cast_sum, Finset.sum_mul]
    have hroot_sum : (∑ m ∈ Finset.Ici k₀, ∑ i : Fin n,
          if cutFn e none (some i) = m then d * (α i - 1) else 0) =
        ∑ i ∈ V_C C₀, d * (α i - 1) := by
      rw [Finset.sum_comm]
      trans ∑ i : Fin n, if k₀ ≤ cutFn e none (some i) then d * (α i - 1) else 0
      · exact Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.sum_ite_eq, Finset.mem_Ici]
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp [V_C, C₀, hcut_iff,
          SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
          SimpleGraph.reachable_comm]) fun _ _ ↦ rfl
    have hpair_sum : (∑ m ∈ Finset.Ici k₀, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          if cutFn e (some i) (some j) = m then 2 * d * θ else 0) =
        ∑ C : G.ConnectedComponent,
          d * θ * ((V_C C).card * (((V_C C).card - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.Ici k₀)]
      trans ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          if k₀ ≤ cutFn e (some i) (some j) then 2 * d * θ else 0
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [Finset.sum_ite_eq, Finset.mem_Ici]
      · have hpair_bij : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
            if G.Reachable (some i) (some j) then 2 * d * θ else 0) =
            ∑ C : G.ConnectedComponent,
              (((V_C C ×ˢ V_C C).filter fun p ↦ p.1 < p.2).card : ℝ) * (2 * d * θ) := by
          have hpair_prod : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
                if G.Reachable (some i) (some j) then 2 * d * θ else 0) =
              ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
                if G.Reachable (some p.1) (some p.2) then 2 * d * θ else 0 := by
            rw [Finset.sum_filter, Finset.sum_product' Finset.univ Finset.univ
              (fun i j ↦ if i < j then
                (if G.Reachable (some i) (some j) then 2 * d * θ else 0) else 0)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show Finset.Ioi i = Finset.univ.filter (fun j ↦ i < j) from by ext; simp,
              Finset.sum_filter]
          let S₁ : Finset (Fin n × Fin n) :=
            ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
              fun p ↦ G.Reachable (some p.1) (some p.2)
          rw [hpair_prod, ← Finset.sum_filter]
          change ∑ _ ∈ S₁, (2 * d * θ) = _
          simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.sum_mul]; congr 1; norm_cast
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨i, j⟩
            simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.mem_biUnion, V_C, SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact ⟨fun ⟨hij, hr⟩ ↦ ⟨G.connectedComponentMk (some i),
              ⟨rfl, (SimpleGraph.ConnectedComponent.sound hr).symm⟩, hij⟩,
              fun ⟨_, ⟨hiC, hjC⟩, hij⟩ ↦ ⟨hij, SimpleGraph.ConnectedComponent.exact
                (hiC.trans hjC.symm)⟩⟩
          · intro C₁ _ C₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            rintro ⟨i, j⟩ h1 h2
            simp only [Finset.mem_filter, Finset.mem_product, V_C, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff] at h1 h2
            exact hne (h1.1.1.symm.trans h2.1.1)
        have heq_reach : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
              if k₀ ≤ cutFn e (some i) (some j) then 2 * d * θ else 0) =
            ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
              if G.Reachable (some i) (some j) then 2 * d * θ else 0 := by
          simp only [hcut_iff]
        rw [heq_reach, hpair_bij]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [Finset.card_product_filter_lt, Nat.choose_two_right]
        have h2 : (2 : ℝ) * (((V_C C).card * ((V_C C).card - 1) / 2 : ℕ) : ℝ) =
            ((V_C C).card : ℝ) * (((V_C C).card - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
        calc (((V_C C).card * ((V_C C).card - 1) / 2 : ℕ) : ℝ) * (2 * d * θ)
            = d * θ * (2 * (((V_C C).card * ((V_C C).card - 1) / 2 : ℕ) : ℝ)) := by ring
          _ = d * θ * ((V_C C).card * (((V_C C).card - 1 : ℕ) : ℝ)) := by rw [h2]
    have hncard_C₀ : C₀.supp.ncard = (V_C C₀).card + 1 := by
      have himg : C₀.supp = insert none (some '' (V_C C₀ : Set (Fin n))) := by
        ext v; cases v with
        | none => simp [C₀, SimpleGraph.ConnectedComponent.mem_supp_iff]
        | some i => simp [V_C, C₀, SimpleGraph.ConnectedComponent.mem_supp_iff]
      rw [himg, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ (@Option.some_injective (Fin n)), Set.ncard_coe_finset]
    have hncard_other : ∀ C : G.ConnectedComponent, C ≠ C₀ → C.supp.ncard = (V_C C).card := by
      intro C hne
      have hnone : none ∉ C.supp := fun hmem ↦
        hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hmem
          (show none ∈ C₀.supp by simp [C₀, SimpleGraph.ConnectedComponent.mem_supp_iff]))
      have himg : C.supp = some '' (V_C C : Set (Fin n)) := by
        ext v; cases v with
        | none => simp [hnone]
        | some i => simp [V_C, SimpleGraph.ConnectedComponent.mem_supp_iff]
      rw [himg, Set.ncard_image_of_injective _ (@Option.some_injective (Fin n)),
        Set.ncard_coe_finset]
    rw [Finset.sum_add_distrib, hsum_d, Finset.sum_add_distrib, hroot_sum, hpair_sum]
    have hterm_ge (C : G.ConnectedComponent) :
        (if 2 ≤ C.supp.ncard then δ else 0) ≤
          (((C.supp.ncard - 1 : ℕ) : ℝ) * d +
            (if C = C₀ then ∑ i ∈ V_C C₀, d * (α i - 1) else 0) +
            d * θ * ((V_C C).card * (((V_C C).card - 1 : ℕ) : ℝ))) := by
      by_cases hCC : C = C₀
      · subst hCC; rw [hncard_C₀, Nat.add_sub_cancel]
        have hself : (if C₀ = C₀ then ∑ i ∈ V_C C₀, d * (α i - 1) else 0) =
            ∑ i ∈ V_C C₀, d * (α i - 1) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [hself]
        have hvc_le : (V_C C₀).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        rcases Nat.eq_zero_or_pos (V_C C₀).card with h0 | hpos
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, Finset.card_empty]; norm_num
        · have hsub : (((V_C C₀).card - 1 : ℕ) : ℝ) ≤ (n - 1 : ℝ) := by
            rw [Nat.cast_sub hpos, Nat.cast_one]; exact sub_le_sub_right (Nat.cast_le.mpr hvc_le) 1
          have hid : ((V_C C₀).card : ℝ) * d + ∑ i ∈ V_C C₀, d * (α i - 1) +
              d * θ * ((V_C C₀).card * (((V_C C₀).card - 1 : ℕ) : ℝ)) =
              ∑ i ∈ V_C C₀, d * (α i + (((V_C C₀).card - 1 : ℕ) : ℝ) * θ) := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul]
            ring
          rw [hid]
          split_ifs with h2
          · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
            calc δ ≤ d * (α i₀ + (n - 1 : ℝ) * θ) :=
                  le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i₀))
              _ ≤ d * (α i₀ + (((V_C C₀).card - 1 : ℕ) : ℝ) * θ) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add_right (mul_le_mul_of_nonpos_right hsub hθ_neg.le) _) hd.le
              _ ≤ ∑ i ∈ V_C C₀, d * (α i + (((V_C C₀).card - 1 : ℕ) : ℝ) * θ) :=
                  Finset.single_le_sum (f := fun i : Fin n ↦
                      d * (α i + (((V_C C₀).card - 1 : ℕ) : ℝ) * θ))
                    (fun i _ ↦ mul_nonneg hd.le
                      (by linarith [hαθ i, mul_le_mul_of_nonpos_right hsub hθ_neg.le])) hi₀
          · exact Finset.sum_nonneg fun i _ ↦
              mul_nonneg hd.le (by linarith [hαθ i, mul_le_mul_of_nonpos_right hsub hθ_neg.le])
      · rw [hncard_other C hCC]; simp only [hCC, ↓reduceIte]
        have hvc_le : (V_C C).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hc_le : ((V_C C).card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hvc_le
        have h1θ' : 0 < 1 + (n : ℝ) * θ := pos_of_mul_pos_right h1θ hd.le
        rcases le_or_gt (V_C C).card 1 with h1 | hgt
        · interval_cases hcard_c : (V_C C).card <;> simp
        · have h2 : 2 ≤ (V_C C).card := hgt
          have hc_ge1 : (1 : ℝ) ≤ (((V_C C).card - 1 : ℕ) : ℝ) := by
            have : 1 ≤ (V_C C).card - 1 := by omega
            exact_mod_cast this
          have hid : (((V_C C).card - 1 : ℕ) : ℝ) * d + 0 +
              d * θ * ((V_C C).card * (((V_C C).card - 1 : ℕ) : ℝ)) =
              (((V_C C).card - 1 : ℕ) : ℝ) * (d * (1 + ((V_C C).card : ℝ) * θ)) := by ring
          simp only [h2, ↓reduceIte]; rw [hid]
          calc δ ≤ d * (1 + (n : ℝ) * θ) := min_le_left _ _
            _ ≤ d * (1 + ((V_C C).card : ℝ) * θ) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add_right (mul_le_mul_of_nonpos_right hc_le hθ_neg.le) _) hd.le
            _ ≤ (((V_C C).card - 1 : ℕ) : ℝ) * (d * (1 + ((V_C C).card : ℝ) * θ)) :=
                le_mul_of_one_le_left (mul_nonneg hd.le
                  (by linarith [h1θ', mul_le_mul_of_nonpos_right hc_le hθ_neg.le])) hc_ge1
    have hex_big : ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard := by
      by_contra hnone; push Not at hnone
      have hsum0 : ∑ C : G.ConnectedComponent, (C.supp.ncard - 1) = 0 :=
        Finset.sum_eq_zero fun C _ ↦ Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp (hnone C))
      have h1 := hG_acyc.ncard_edgeSet_add_card_connectedComponent
      have h2 := G.sum_connectedComponent_ncard_supp
      have h3 : Nat.card G.ConnectedComponent = ∑ _ : G.ConnectedComponent, 1 := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := G.ConnectedComponent),
          Finset.card_eq_sum_ones]
      have hsum_add : (∑ C : G.ConnectedComponent, (C.supp.ncard - 1)) +
          ∑ _ : G.ConnectedComponent, 1 = ∑ C : G.ConnectedComponent, C.supp.ncard := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (hle_ncard C)
      have hG_pos : 0 < G.edgeSet.ncard := by
        rw [hG_ncard]; exact Finset.card_pos.mpr ⟨k₀, Finset.mem_Ici.mpr le_rfl⟩
      omega
    obtain ⟨Cbig, hCbig⟩ := hex_big
    have hsum_combine : ∑ C : G.ConnectedComponent,
        (((C.supp.ncard - 1 : ℕ) : ℝ) * d +
          (if C = C₀ then ∑ i ∈ V_C C₀, d * (α i - 1) else 0) +
          d * θ * ((V_C C).card * (((V_C C).card - 1 : ℕ) : ℝ))) =
        (∑ i ∈ V_C C₀, d * (α i - 1)) +
          (∑ C : G.ConnectedComponent, d * θ * ((V_C C).card * (((V_C C).card - 1 : ℕ) : ℝ))) +
          ∑ C : G.ConnectedComponent, ((C.supp.ncard - 1 : ℕ) : ℝ) * d := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [← hsum_combine]
    calc δ = if 2 ≤ Cbig.supp.ncard then δ else 0 := by simp only [hCbig, ↓reduceIte]
      _ ≤ ∑ C : G.ConnectedComponent, if 2 ≤ C.supp.ncard then δ else 0 :=
          Finset.single_le_sum (f := fun C : G.ConnectedComponent ↦
              if 2 ≤ C.supp.ncard then δ else 0)
            (fun C _ ↦ by
              by_cases h : 2 ≤ C.supp.ncard <;> simp only [h, ↓reduceIte, hδ.le, le_rfl])
            (Finset.mem_univ Cbig)
      _ ≤ _ := Finset.sum_le_sum fun C _ ↦ hterm_ge C
  have hcover : ∀ x : Fin n → X, goodSet.indicator F x ≤
      ∑ te ∈ sectorPairs,
        (clusterDomSet supp rootDist pairDist hsymm te.2).indicator
          (fun x ↦ ∏ m : Fin n, ENNReal.ofReal
            (clusterEdgeWeight rootDist pairDist hsymm x (te.2 m) ^ (γFn te.2 m))) x := by
    intro x; by_cases hx : x ∈ goodSet
    · rw [indicator_of_mem hx]
      obtain ⟨hx_supp, hx_rpos, hx_ppos⟩ := hx
      let w := clusterEdgeWeight rootDist pairDist hsymm x
      obtain ⟨T, e, hT, he_inj, he_mem, he_anti, hcut⟩ := exists_mst_and_sorted_edges hn w
      have hte_mem : (T, e) ∈ sectorPairs := by
        rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
        exact ⟨⟨hT, Finset.mem_univ _⟩, he_inj, he_mem⟩
      have hx_dom : x ∈ clusterDomSet supp rootDist pairDist hsymm e := by
        refine ⟨hx_supp, fun k ↦ ?_, he_anti⟩
        have hm := he_mem k; generalize hs : e k = s at hm
        induction s using Sym2.ind with | _ u v =>
        have huv : u ≠ v := (T.mem_edgeSet.mp hm).ne
        cases u with
        | none => cases v with
          | none => exact absurd rfl huv
          | some i => exact ⟨hx_rpos i, hr1 _ (hx_supp i)⟩
        | some i => cases v with
          | none => exact ⟨hx_rpos i, hr1 _ (hx_supp i)⟩
          | some j =>
              have hij : i ≠ j := fun h ↦ huv (congrArg some h)
              rw [clusterEdgeWeight_some_some _ _ _ _ hij]
              exact ⟨hx_ppos i j hij, hp1 _ (hx_supp i) _ (hx_supp j)⟩
      have hcut_edge : ∀ (u v : Option (Fin n)), u ≠ v →
          w (e (cutFn e u v)) ≤ w s(u, v) :=
        kruskal_cut_le_weight hn w T hT e he_inj he_mem hcut
      have hF_le : F x ≤ ∏ m : Fin n, ENNReal.ofReal (w (e m) ^ (γFn e m)) := by
        dsimp only [F]
        have hroot_le : (∏ i : Fin n, ENNReal.ofReal (rootDist (x i) ^ (d * (α i - 1)))) ≤
            ∏ i : Fin n, ENNReal.ofReal (w (e (cutFn e none (some i))) ^ (d * (α i - 1))) :=
          Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal <|
            Real.rpow_le_rpow_of_nonpos (hx_dom.2.1 _).1
              (by simpa only [w, clusterEdgeWeight_none_some] using
                hcut_edge none (some i) (by simp))
              (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr (hα_le i)))
        have hpair_le : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ENNReal.ofReal (pairDist (x i) (x j) ^ (2 * d * θ))) ≤
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ENNReal.ofReal (w (e (cutFn e (some i) (some j))) ^ (2 * d * θ)) :=
          Finset.prod_le_prod fun i _ ↦ Finset.prod_le_prod fun j hj ↦
            ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow_of_nonpos (hx_dom.2.1 _).1
              (by have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
                  simpa only [w, clusterEdgeWeight_some_some _ _ _ _ hij] using
                    hcut_edge (some i) (some j) (fun h ↦ hij (Option.some.inj h)))
              (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hd.le) hθ_neg.le)
        refine (mul_le_mul' hroot_le hpair_le).trans_eq ?_
        have h1 : (∏ i : Fin n, ENNReal.ofReal (w (e (cutFn e none (some i))) ^
              (d * (α i - 1)))) =
            ∏ m : Fin n, ENNReal.ofReal (w (e m) ^
              (∑ i : Fin n, if cutFn e none (some i) = m then d * (α i - 1) else 0)) := by
          rw [← Finset.prod_fiberwise Finset.univ (fun i : Fin n ↦ cutFn e none (some i))
            (fun i ↦ ENNReal.ofReal (w (e (cutFn e none (some i))) ^ (d * (α i - 1))))]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hx_dom.2.1 _).1.le _),
            Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2])]
          dsimp only [w]
          rw [← Real.rpow_sum_of_pos (hx_dom.2.1 m).1, Finset.sum_filter]
        have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ENNReal.ofReal (w (e (cutFn e (some i) (some j))) ^ (2 * d * θ))) =
            ∏ m : Fin n, ENNReal.ofReal (w (e m) ^
              (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
                if cutFn e (some i) (some j) = m then 2 * d * θ else 0)) := by
          rw [← Finset.prod_sigma (Finset.univ : Finset (Fin n)) (fun i ↦ Finset.Ioi i)
            (fun p ↦ ENNReal.ofReal (w (e (cutFn e (some p.1) (some p.2))) ^ (2 * d * θ)))]
          rw [← Finset.prod_fiberwise (Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i)
            (fun p ↦ cutFn e (some p.1) (some p.2))
            (fun p ↦ ENNReal.ofReal (w (e (cutFn e (some p.1) (some p.2))) ^ (2 * d * θ)))]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ ↦ Real.rpow_nonneg (hx_dom.2.1 _).1.le _),
            Finset.prod_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
            Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (hx_dom.2.1 m).1.le]
          congr 2
          rw [Finset.sum_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
              (fun i j ↦ if cutFn e (some i) (some j) = m then 2 * d * θ else 0),
            Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one,
            Finset.sum_filter]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hx_dom.2.1 m).1.le _),
          ← Real.rpow_add (hx_dom.2.1 m).1]
      calc F x ≤ ∏ m : Fin n, ENNReal.ofReal (w (e m) ^ (γFn e m)) := hF_le
        _ = (clusterDomSet supp rootDist pairDist hsymm e).indicator
              (fun x ↦ ∏ m : Fin n, ENNReal.ofReal
                (clusterEdgeWeight rootDist pairDist hsymm x (e m) ^ (γFn e m))) x := by
            exact (indicator_of_mem (f := fun x ↦ ∏ m : Fin n, ENNReal.ofReal
              (clusterEdgeWeight rootDist pairDist hsymm x (e m) ^ (γFn e m))) hx_dom).symm
        _ ≤ ∑ te ∈ sectorPairs,
              (clusterDomSet supp rootDist pairDist hsymm te.2).indicator
                (fun x ↦ ∏ m : Fin n, ENNReal.ofReal
                  (clusterEdgeWeight rootDist pairDist hsymm x (te.2 m) ^ (γFn te.2 m))) x :=
            Finset.single_le_sum (f := fun te ↦
              (clusterDomSet supp rootDist pairDist hsymm te.2).indicator
                (fun x ↦ ∏ m : Fin n, ENNReal.ofReal
                  (clusterEdgeWeight rootDist pairDist hsymm x (te.2 m) ^ (γFn te.2 m))) x)
              (fun _ _ ↦ zero_le) hte_mem
    · rw [indicator_of_notMem hx]; exact zero_le
  calc (∫⁻ x : Fin n → X, goodSet.indicator F x ∂(Measure.pi fun _ ↦ μ))
      ≤ ∫⁻ x : Fin n → X, ∑ te ∈ sectorPairs,
          (clusterDomSet supp rootDist pairDist hsymm te.2).indicator
            (fun x ↦ ∏ m : Fin n, ENNReal.ofReal
              (clusterEdgeWeight rootDist pairDist hsymm x (te.2 m) ^ (γFn te.2 m))) x
          ∂(Measure.pi fun _ ↦ μ) := lintegral_mono hcover
    _ = ∑ te ∈ sectorPairs, ∫⁻ x : Fin n → X,
          (clusterDomSet supp rootDist pairDist hsymm te.2).indicator
            (fun x ↦ ∏ m : Fin n, ENNReal.ofReal
              (clusterEdgeWeight rootDist pairDist hsymm x (te.2 m) ^ (γFn te.2 m))) x
          ∂(Measure.pi fun _ ↦ μ) := by
        refine lintegral_finsetSum sectorPairs fun te _ ↦ ?_
        refine Measurable.indicator (Finset.measurable_prod Finset.univ fun m _ ↦
          ENNReal.measurable_ofReal.comp
            ((measurable_clusterEdgeWeight rootDist pairDist hsymm hrm hpm (te.2 m)).pow_const _))
          (measurableSet_clusterDomSet hsupp rootDist pairDist hsymm hrm hpm te.2)
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.mpr fun te hte ↦ ?_
        rw [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at hte
        have hlt := lintegral_clusterDomSet_lt_top μ hsupp rootDist pairDist hsymm hrm hpm
          hε hr_pos hr_neg hp_pos hp_neg n te.1 te.2 (fun m ↦ γFn te.2 m + d)
          hte.1.1 hte.2.1 hte.2.2
          (fun k₀ ↦ hε_bound.trans_le (hvalid_sector te.1 te.2 hte.1.1 hte.2.1 hte.2.2 k₀))
        simpa only [add_sub_cancel_right] using hlt

/-- For any non-atomic `σ`-finite measure `μ` on a measurable space with measurable diagonal,
every off-diagonal coordinate hyperplane `{x : Fin n → X | x i = x j}` (`i ≠ j`) has
`Measure.pi`-measure zero. -/
theorem measure_pi_coord_eq_null {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [SigmaFinite μ] (hdiag : MeasurableSet {p : X × X | p.1 = p.2})
    (hsingle : ∀ x : X, μ {x} = 0) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → X | x i = x j} = 0 := by
  rcases n with _ | m
  · exact Fin.elim0 i
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) i
    have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) i
    have hs_meas : MeasurableSet {x : Fin (m + 1) → X | x i = x (i.succAbove j')} := by
      change MeasurableSet ((fun x : Fin (m + 1) → X ↦ (x i, x (i.succAbove j'))) ⁻¹'
        {p : X × X | p.1 = p.2})
      exact ((measurable_pi_apply i).prodMk (measurable_pi_apply (i.succAbove j'))) hdiag
    have hind := (hE.symm).lintegral_comp_emb E.symm.measurableEmbedding
      (f := ({x : Fin (m + 1) → X | x i = x (i.succAbove j')}).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs_meas, lintegral_one, Measure.restrict_apply_univ] at hind
    rw [← hind]
    have hcomp_meas : Measurable (fun p : X × (Fin m → X) ↦
        ({x : Fin (m + 1) → X | x i = x (i.succAbove j')}).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (E.symm p)) :=
      (measurable_const.indicator hs_meas).comp E.symm.measurable
    rw [lintegral_prod_symm' _ hcomp_meas]
    have hinner : ∀ x' : Fin m → X,
        (∫⁻ y : X, ({x : Fin (m + 1) → X | x i = x (i.succAbove j')}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (E.symm (y, x')) ∂μ) = 0 := fun x' ↦ by
      have heq : (fun y : X ↦ ({x : Fin (m + 1) → X | x i = x (i.succAbove j')}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (E.symm (y, x'))) =
          ({x' j'} : Set X).indicator (fun _ ↦ 1) := by
        ext y
        by_cases hy : y = x' j'
        · have hm1 : E.symm (y, x') ∈ {x : Fin (m + 1) → X | x i = x (i.succAbove j')} := by
            simp [E, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hm2 : y ∈ ({x' j'} : Set X) := hy
          rw [indicator_of_mem hm1, indicator_of_mem hm2]
        · have hm1 : E.symm (y, x') ∉ {x : Fin (m + 1) → X | x i = x (i.succAbove j')} := by
            simp [E, hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hm2 : y ∉ ({x' j'} : Set X) := hy
          rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
      rw [heq, lintegral_indicator (measurableSet_singleton _), lintegral_one,
        Measure.restrict_apply_univ, hsingle]
    simp [hinner]

end MeasureTheory
