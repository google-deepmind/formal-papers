/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Invariance

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Hilbertian Gagliardo--Slobodeckij Spaces `H^s(Ω)`: Lipschitz Embeddings and Sharpness

This module establishes the embedding of Lipschitz functions on bounded subsets of `E` into
`W^{s,p}(Ω)` and `GagliardoH s Ω` for `s < 1`, specializes the Fubini kernel formulas to one real
dimension (`n = 1`), and proves both positive non-vacuity of `[id]_{H^s(a, b)}^2` for `s < 1` and
sharp divergence of nonconstant affine functions at the borderline `s ≥ 1`.

## Main declarations

* `MeasureTheory.memWsp_of_lipschitzOnWith`, `MeasureTheory.memWsp_two_of_lipschitzOnWith`,
  `MeasureTheory.memWsp_of_lipschitzWith`: Lipschitz functions on bounded sets belong to
  `W^{s,p}(Ω)` for `0 < p` and `s < 1`.
* `MeasureTheory.GagliardoH.ofLipschitzOn`, `MeasureTheory.GagliardoH.ofLipschitzWith`,
  `MeasureTheory.gagliardoSeminormSq_ofLipschitzOn`,
  `MeasureTheory.gagliardoSeminormSq_ofLipschitzWith`:
  canonical `GagliardoH s Ω` elements induced by Lipschitz maps when `s < 1` and their seminorm
  formulas.
* `MeasureTheory.gagliardoSeminormSq_real_eq_integral`,
  `MeasureTheory.gagliardoBilin_real_eq_integral`: one-dimensional integral formulas with kernel
  `|x - y| ^ (1 + 2 * s)`.
* `MeasureTheory.gagliardoSeminormSq_id_Ioo_pos_of_lt`,
  `MeasureTheory.gagliardoSeminormSq_id_Ioo_pos`,
  `MeasureTheory.gagliardoEnergy_affine_Ioo_eq_top`,
  `MeasureTheory.gagliardoEnergy_id_Ioo_eq_top`,
  `MeasureTheory.not_memWsp_affine_Ioo_of_one_le`, `MeasureTheory.not_memWsp_id_Ioo_of_one_le`:
  strictly positive interval witness for `s < 1` and borderline divergence at `s ≥ 1`.

## References

* Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, Khidir Shaib Mohamed, *A fractional
  variational problem on a continuous-discrete time scale: coercivity and weak solvability*,
  arXiv:2603.14178 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section LipschitzEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `K`-Lipschitz function on a bounded measurable set `Ω ⊆ E` belongs to `W^{s,p}(Ω)` for
every `0 < p` and `s < 1`. -/
theorem memWsp_of_lipschitzOnWith {p s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ}
    (hp : 0 < p) (hs : s < 1) (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hu : LipschitzOnWith K u Ω) : MemWsp p s Ω u := by
  rw [memWsp_iff]
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [gagliardoEnergy_def]
  have hfin_Ω : IsFiniteMeasure ((volume : Measure E).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  set R : ℝ := Metric.diam Ω
  have hR : 0 ≤ R := Metric.diam_nonneg
  have hu_lp : MemLp u (ENNReal.ofReal p) (volume.restrict Ω) := by
    refine MemLp.of_bound (hu.continuousOn.aestronglyMeasurable hΩ) (‖u x₀‖ + K * R) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    have hdist : dist (u x) (u x₀) ≤ K * dist x x₀ := hu.dist_le_mul x hx x₀ hx₀
    have hdiam : dist x x₀ ≤ R := Metric.dist_le_diam_of_mem hb hx hx₀
    calc ‖u x‖ ≤ ‖u x₀‖ + dist (u x) (u x₀) := norm_le_insert' (u x) (u x₀)
      _ ≤ ‖u x₀‖ + K * dist x x₀ := by linarith
      _ ≤ ‖u x₀‖ + K * R := by gcongr
  refine ⟨hu_lp, ?_⟩
  set α : ℝ := (Module.finrank ℝ E : ℝ) + p * s
  have hexp : -(Module.finrank ℝ E : ℝ) < p - α := by dsimp only [α]; nlinarith
  set M : ℝ≥0∞ := ENNReal.ofReal ((Module.finrank ℝ E : ℝ) *
    (volume : Measure E).real (ball (0 : E) 1) *
    (R ^ ((Module.finrank ℝ E : ℝ) + (p - α)) / ((Module.finrank ℝ E : ℝ) + (p - α))))
  have hinner_le : ∀ x ∈ Ω,
      ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ≤ (K : ℝ≥0∞) ^ p * M := by
    intro x hx
    have hpt : ∀ y ∈ Ω,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α ≤ (K : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - α) := by
      intro y hy
      rcases eq_or_ne x y with rfl | hxy
      · simp [ENNReal.zero_rpow_of_pos hp]
      · have hne0 : ‖x - y‖ₑ ≠ 0 := by simp [sub_ne_zero.mpr hxy]
        have hlip_xy : ‖u x - u y‖ₑ ≤ (K : ℝ≥0∞) * ‖x - y‖ₑ := by
          simpa only [eDist_eq_eNorm_sub] using hu hx hy
        calc ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α
            ≤ ((K : ℝ≥0∞) * ‖x - y‖ₑ) ^ p / ‖x - y‖ₑ ^ α :=
              ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hlip_xy hp.le) _
          _ = (K : ℝ≥0∞) ^ p * (‖x - y‖ₑ ^ p * (‖x - y‖ₑ ^ α)⁻¹) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, div_eq_mul_inv, mul_assoc]
          _ = (K : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - α) := by
              rw [← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hne0 eNorm_lt_top.ne, ← sub_eq_add_neg]
    have hsub_ball : Ω ⊆ closedBall x R :=
      fun y hy ↦ mem_closedBall.mpr (Metric.dist_le_diam_of_mem hb hy hx)
    calc ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume
        ≤ ∫⁻ y in Ω, (K : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - α) ∂volume :=
          setLIntegral_mono' hΩ fun y hy ↦ hpt y hy
      _ ≤ ∫⁻ y in closedBall x R, (K : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - α) ∂volume :=
          lintegral_mono_set hsub_ball
      _ = (K : ℝ≥0∞) ^ p * ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (p - α) ∂volume :=
          lintegral_const_mul _ (by fun_prop)
      _ = (K : ℝ≥0∞) ^ p * M := by
          rw [setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume) hexp hR x]
  have htot_le : gagliardoEnergy p s Ω u ≤ ((K : ℝ≥0∞) ^ p * M) * (volume : Measure E) Ω := by
    rw [gagliardoEnergy_def]
    exact (setLIntegral_mono' hΩ hinner_le).trans_eq (setLIntegral_const Ω _)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top)
        ENNReal.ofReal_ne_top)
      hb.measure_lt_top.ne)
    htot_le

/-- Quadratic specialization: every `K`-Lipschitz function on a bounded measurable set `Ω ⊆ E`
belongs to `W^{s,2}(Ω)` for `s < 1`. -/
theorem memWsp_two_of_lipschitzOnWith {s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ} (hs : s < 1)
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) (hu : LipschitzOnWith K u Ω) :
    MemWsp 2 s Ω u :=
  memWsp_of_lipschitzOnWith two_pos hs hΩ hb hu

/-- Every globally `K`-Lipschitz map `u : E → ℝ` belongs to `W^{s,p}(Ω)` on any bounded subset
`Ω ⊆ E` (without measurability assumptions on `Ω`) for `0 < p` and `s < 1`. -/
theorem memWsp_of_lipschitzWith {p s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ} (hp : 0 < p)
    (hs : s < 1) (hb : Bornology.IsBounded Ω) (hu : LipschitzWith K u) : MemWsp p s Ω u := by
  obtain ⟨R, hΩR⟩ := hb.subset_closedBall (0 : E)
  exact (memWsp_of_lipschitzOnWith hp hs isClosed_closedBall.measurableSet isBounded_closedBall
    hu.lipschitzOnWith).mono hΩR

/-- Construct an element of `GagliardoH s Ω` from a `K`-Lipschitz function on a bounded measurable
domain `Ω` when `s < 1`. -/
def GagliardoH.ofLipschitzOn {s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ} (hs : s < 1)
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) (hu : LipschitzOnWith K u Ω) :
    GagliardoH s Ω :=
  GagliardoH.ofMemWsp (memWsp_two_of_lipschitzOnWith hs hΩ hb hu)

/-- Almost-everywhere evaluation of `(GagliardoH.ofLipschitzOn hs hΩ hb hu).toLp`. -/
theorem GagliardoH.coeFn_ofLipschitzOn {s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ} (hs : s < 1)
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) (hu : LipschitzOnWith K u Ω) :
    ((GagliardoH.ofLipschitzOn hs hΩ hb hu).toLp : E → ℝ) =ᵐ[volume.restrict Ω] u :=
  GagliardoH.coeFn_ofMemWsp (memWsp_two_of_lipschitzOnWith hs hΩ hb hu)

/-- The squared Gagliardo seminorm of `GagliardoH.ofLipschitzOn hs hΩ hb hu` equals the real value
of its quadratic Gagliardo energy. -/
@[simp, grind =] theorem gagliardoSeminormSq_ofLipschitzOn {s : ℝ} {Ω : Set E} {K : ℝ≥0}
    {u : E → ℝ} (hs : s < 1) (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hu : LipschitzOnWith K u Ω) :
    gagliardoSeminormSq s Ω (GagliardoH.ofLipschitzOn hs hΩ hb hu) =
      (gagliardoEnergy 2 s Ω u).toReal :=
  gagliardoSeminormSq_ofMemWsp (memWsp_two_of_lipschitzOnWith hs hΩ hb hu)

/-- Construct an element of `GagliardoH s Ω` from a globally `K`-Lipschitz function on any bounded
subset `Ω ⊆ E` when `s < 1`. -/
def GagliardoH.ofLipschitzWith {s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ} (hs : s < 1)
    (hb : Bornology.IsBounded Ω) (hu : LipschitzWith K u) : GagliardoH s Ω :=
  GagliardoH.ofMemWsp (memWsp_of_lipschitzWith two_pos hs hb hu)

/-- Almost-everywhere evaluation of `(GagliardoH.ofLipschitzWith hs hb hu).toLp`. -/
theorem GagliardoH.coeFn_ofLipschitzWith {s : ℝ} {Ω : Set E} {K : ℝ≥0} {u : E → ℝ} (hs : s < 1)
    (hb : Bornology.IsBounded Ω) (hu : LipschitzWith K u) :
    ((GagliardoH.ofLipschitzWith hs hb hu).toLp : E → ℝ) =ᵐ[volume.restrict Ω] u :=
  GagliardoH.coeFn_ofMemWsp (memWsp_of_lipschitzWith two_pos hs hb hu)

/-- The squared Gagliardo seminorm of `GagliardoH.ofLipschitzWith hs hb hu` equals the real value
of its quadratic Gagliardo energy. -/
@[simp, grind =] theorem gagliardoSeminormSq_ofLipschitzWith {s : ℝ} {Ω : Set E} {K : ℝ≥0}
    {u : E → ℝ} (hs : s < 1) (hb : Bornology.IsBounded Ω) (hu : LipschitzWith K u) :
    gagliardoSeminormSq s Ω (GagliardoH.ofLipschitzWith hs hb hu) =
      (gagliardoEnergy 2 s Ω u).toReal :=
  gagliardoSeminormSq_ofMemWsp (memWsp_of_lipschitzWith two_pos hs hb hu)

end LipschitzEmbeddings

section OneDimensionalAndWitnesses

/-- One-dimensional specialization of `MeasureTheory.gagliardoSeminormSq` (`n = finrank ℝ ℝ = 1`):
`gagliardoSeminormSq s Ω u = ∫ x in Ω, ∫ y in Ω, (u.toLp x - u.toLp y) ^ 2 / |x - y| ^ (1 + 2 * s)`.
-/
theorem gagliardoSeminormSq_real_eq_integral (s : ℝ) (Ω : Set ℝ) (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω u =
      ∫ x in Ω, ∫ y in Ω,
        (u.toLp x - u.toLp y) ^ 2 / |x - y| ^ (1 + 2 * s) ∂volume ∂volume := by
  simpa only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] using
    gagliardoSeminormSq_eq_integral s Ω u

/-- One-dimensional specialization of `MeasureTheory.gagliardoBilin` (`n = finrank ℝ ℝ = 1`):
`gagliardoBilin s Ω u v = ∫ x in Ω, ∫ y in Ω, (u.toLp x - u.toLp y) * (v.toLp x - v.toLp y) /
  |x - y| ^ (1 + 2 * s)`. -/
theorem gagliardoBilin_real_eq_integral (s : ℝ) (Ω : Set ℝ) (u v : GagliardoH s Ω) :
    gagliardoBilin s Ω u v =
      ∫ x in Ω, ∫ y in Ω,
        (u.toLp x - u.toLp y) * (v.toLp x - v.toLp y) / |x - y| ^ (1 + 2 * s) ∂volume ∂volume := by
  simpa only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] using
    gagliardoBilin_eq_integral s Ω u v

/-- Positive non-constant witness on any nonempty bounded open interval `(a, b) ⊆ ℝ`: for `s < 1`,
`id` belongs to `GagliardoH s (Set.Ioo a b)` and has strictly positive `gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_id_Ioo_pos_of_lt {a b s : ℝ} (hab : a < b) (hs : s < 1) :
    0 < gagliardoSeminormSq s (Set.Ioo a b)
      (GagliardoH.ofLipschitzWith hs (isBounded_Ioo a b) LipschitzWith.id) := by
  rw [gagliardoSeminormSq_ofLipschitzWith]
  have hfin : gagliardoEnergy 2 s (Set.Ioo a b) (id : ℝ → ℝ) ≠ ⊤ :=
    (memWsp_of_lipschitzWith two_pos hs (isBounded_Ioo a b) LipschitzWith.id).gagliardoEnergy_ne_top
  refine ENNReal.toReal_pos ?_ hfin
  let δ : ℝ := (b - a) / 4
  have hδ_def : δ = (b - a) / 4 := rfl
  have hδ : 0 < δ := by linarith
  let I₁ : Set ℝ := Set.Ioo a (a + δ)
  let I₂ : Set ℝ := Set.Ioo (b - δ) b
  have hI₁_sub : I₁ ⊆ Set.Ioo a b := fun x hx ↦ ⟨hx.1, by linarith [hx.2, hδ_def]⟩
  have hI₂_sub : I₂ ⊆ Set.Ioo a b := fun y hy ↦ ⟨by linarith [hy.1, hδ_def], hy.2⟩
  let M : ℝ := max ((2 * δ) ^ (1 + 2 * s)) ((b - a) ^ (1 + 2 * s))
  have hM_pos : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((2 * δ) ^ (2 : ℝ) / M)
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) hM_pos)
  have hpt : ∀ x ∈ I₁, ∀ y ∈ I₂,
      c₀ ≤ ‖x - y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) := by
    intro x hx y hy
    have hxy_pos_sub : 0 < y - x := by linarith [hx.2, hy.1, hδ_def]
    have hxy_lo : 2 * δ ≤ |x - y| := by
      rw [abs_sub_comm, abs_of_pos hxy_pos_sub]; linarith [hx.2, hy.1, hδ_def]
    have hxy_hi : |x - y| ≤ b - a := by
      rw [abs_sub_comm, abs_of_pos hxy_pos_sub]; linarith [hx.1, hy.2]
    have hxy_pos : 0 < |x - y| := (by positivity : 0 < 2 * δ).trans_le hxy_lo
    have hden_le : |x - y| ^ (1 + 2 * s) ≤ M := by
      rcases le_or_gt 0 (1 + 2 * s) with hexp | hexp
      · exact (Real.rpow_le_rpow hxy_pos.le hxy_hi hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_lo hexp.le).trans (le_max_left _ _)
    have hnum_ge : (2 * δ) ^ (2 : ℝ) ≤ |x - y| ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxy_lo zero_le_two
    have hreal : (2 * δ) ^ (2 : ℝ) / M ≤ |x - y| ^ (2 : ℝ) / |x - y| ^ (1 + 2 * s) :=
      div_le_div₀ (Real.rpow_nonneg hxy_pos.le _) hnum_ge (Real.rpow_pos_of_pos hxy_pos _) hden_le
    rw [Module.finrank_self, Nat.cast_one, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_pos hxy_pos, ENNReal.ofReal_rpow_of_pos hxy_pos,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hxy_pos _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hvol₁ : 0 < (volume : Measure ℝ) I₁ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hvol₂ : 0 < (volume : Measure ℝ) I₂ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hpos_prod : 0 < (c₀ * (volume : Measure ℝ) I₂) * (volume : Measure ℝ) I₁ :=
    ENNReal.mul_pos (ENNReal.mul_pos hc₀_pos.ne' hvol₂.ne').ne' hvol₁.ne'
  refine (lt_of_lt_of_le hpos_prod ?_).ne'
  rw [gagliardoEnergy_def]
  calc (c₀ * (volume : Measure ℝ) I₂) * (volume : Measure ℝ) I₁
      = ∫⁻ _ in I₁, c₀ * (volume : Measure ℝ) I₂ ∂volume := (setLIntegral_const I₁ _).symm
    _ ≤ ∫⁻ x in I₁, ∫⁻ y in I₂,
          ‖x - y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) ∂volume ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
        rw [← setLIntegral_const I₂ c₀]
        exact setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt x hx y hy
    _ ≤ ∫⁻ x in Set.Ioo a b, ∫⁻ y in Set.Ioo a b,
          ‖x - y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) ∂volume ∂volume :=
        (lintegral_mono_set hI₁_sub).trans (lintegral_mono fun _ ↦ lintegral_mono_set hI₂_sub)

/-- Unit-interval positive witness: for `s < 1`, `id` belongs to `GagliardoH s (Set.Ioo 0 1)` with
strictly positive `gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_id_Ioo_pos {s : ℝ} (hs : s < 1) :
    0 < gagliardoSeminormSq s (Set.Ioo (0 : ℝ) 1)
      (GagliardoH.ofLipschitzWith hs (isBounded_Ioo 0 1) LipschitzWith.id) :=
  gagliardoSeminormSq_id_Ioo_pos_of_lt zero_lt_one hs

/-- Borderline and supercritical divergence witness: for any `a < b`, `1 ≤ s`, and `m ≠ 0`, the
nonconstant affine function `x ↦ m * x + c` has infinite quadratic Gagliardo energy on `(a, b)`. -/
theorem gagliardoEnergy_affine_Ioo_eq_top {a b s m c : ℝ} (hab : a < b) (hs : 1 ≤ s)
    (hm : m ≠ 0) :
    gagliardoEnergy 2 s (Set.Ioo a b) (fun x ↦ m * x + c) = ⊤ := by
  have haff : gagliardoEnergy 2 s (Set.Ioo a b) (fun x ↦ m * x + c) =
      ‖m‖ₑ ^ (2 : ℝ) * gagliardoEnergy 2 s (Set.Ioo a b) (id : ℝ → ℝ) := by
    have hsub : gagliardoEnergy 2 s (Set.Ioo a b) (fun x ↦ m * x + c) =
        gagliardoEnergy 2 s (Set.Ioo a b) (m • (id : ℝ → ℝ)) := by
      rw [gagliardoEnergy_def, gagliardoEnergy_def]
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, id_eq]
      have hring : m * x + c - (m * y + c) = m * x - m * y := by ring
      rw [hring]
    rw [hsub, gagliardoEnergy_smul zero_le_two]
  suffices hid : gagliardoEnergy 2 s (Set.Ioo a b) (id : ℝ → ℝ) = ⊤ by
    have hm0 : ‖m‖ₑ ^ (2 : ℝ) ≠ 0 := by simp [hm]
    rw [haff, hid, ENNReal.mul_top hm0]
  let x₀ : ℝ := (a + b) / 2
  have hx₀_def : x₀ = (a + b) / 2 := rfl
  let r : ℝ := min ((b - a) / 4) (1 / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_le : r ≤ (b - a) / 4 := min_le_left _ _
  let J : Set ℝ := Set.Ioo (x₀ - r) (x₀ + r)
  have hJ_sub : J ⊆ Set.Ioo a b :=
    fun x hx ↦ ⟨by linarith [hx.1, hx₀_def, hr_le], by linarith [hx.2, hx₀_def, hr_le]⟩
  have hdiv_ball : ∀ x : ℝ, ∫⁻ y in ball x r, ‖x - y‖ₑ ^ (-1 : ℝ) ∂volume = ⊤ := by
    intro x
    by_contra hne_top
    have hint_ball : IntegrableOn (fun y : ℝ ↦ ‖x - y‖ ^ (-1 : ℝ)) (ball x r) volume := by
      refine ⟨(by fun_prop : Measurable fun y : ℝ ↦ ‖x - y‖ ^ (-1 : ℝ)).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hne_top)
      filter_upwards [ae_restrict_of_ae
        (compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) x))] with y hy
      have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (h ▸ rfl))
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hxy.le _), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_pos hxy]
    have hpres := measurePreserving_add_right (volume : Measure ℝ) x
    have hemb := (MeasurableEquiv.addRight x : ℝ ≃ᵐ ℝ).measurableEmbedding
    have hpre : (fun z : ℝ ↦ z + x) ⁻¹' ball x r = ball (0 : ℝ) r := by ext z; simp [mem_ball]
    have hint0 : IntegrableOn (fun z : ℝ ↦ ‖z‖ ^ (-1 : ℝ)) (ball (0 : ℝ) r) volume := by
      have hcomp := (hpres.integrableOn_comp_preimage hemb).mpr hint_ball
      rw [hpre] at hcomp
      exact hcomp.congr (ae_of_all _ fun z ↦ by simp)
    have hiff := (integrableOn_norm_rpow_ball_iff (E := ℝ) (mu := volume) (s := -1) hr_pos).mp hint0
    rw [Module.finrank_self, Nat.cast_one] at hiff
    linarith
  have hinner_top : ∀ x ∈ J,
      ∫⁻ y in Set.Ioo a b,
        ‖x - y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) ∂volume = ⊤ := by
    intro x hx
    have hball_sub : ball x r ⊆ Set.Ioo a b := fun y hy ↦ by
      rw [Real.ball_eq_Ioo] at hy
      exact ⟨by linarith [hx.1, hy.1, hx₀_def, hr_le], by linarith [hx.2, hy.2, hx₀_def, hr_le]⟩
    refine top_unique ?_
    rw [← hdiv_ball x]
    refine (setLIntegral_mono_ae' measurableSet_ball ?_).trans (lintegral_mono_set hball_sub)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) x)]
      with y hy hy_ball
    have hxy_ne0 : ‖x - y‖ₑ ≠ 0 :=
      eNorm_ne_zero.mpr (sub_ne_zero.mpr fun hxy ↦ hy (Set.mem_singleton_iff.mpr hxy.symm))
    have hxy_lt1 : ‖x - y‖ < 1 := by
      rw [mem_ball, dist_comm, dist_eq_norm] at hy_ball
      exact hy_ball.trans hr_lt_one
    have hxy_enn_le1 : ‖x - y‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hxy_lt1.le
    rw [Module.finrank_self, Nat.cast_one, div_eq_mul_inv, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_add _ _ hxy_ne0 eNorm_lt_top.ne]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hxy_enn_le1 (by linarith)
  have hvolJ : (volume : Measure ℝ) J ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [gagliardoEnergy_def]
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
      = ⊤ * (volume : Measure ℝ) J := (ENNReal.top_mul hvolJ).symm
    _ = ∫⁻ _ in J, ⊤ ∂volume := (setLIntegral_const J ⊤).symm
    _ = ∫⁻ x in J, ∫⁻ y in Set.Ioo a b,
          ‖x - y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) ∂volume ∂volume :=
        (setLIntegral_congr_fun measurableSet_Ioo hinner_top).symm
    _ ≤ ∫⁻ x in Set.Ioo a b, ∫⁻ y in Set.Ioo a b,
          ‖x - y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) ∂volume ∂volume :=
        lintegral_mono_set hJ_sub

/-- Endpoint divergence on `(0, 1)`: for `1 ≤ s` (in particular `s = 1`), `id` has infinite
quadratic Gagliardo energy `gagliardoEnergy 2 s (Set.Ioo 0 1) id = ⊤`. -/
theorem gagliardoEnergy_id_Ioo_eq_top {s : ℝ} (hs : 1 ≤ s) :
    gagliardoEnergy 2 s (Set.Ioo (0 : ℝ) 1) (id : ℝ → ℝ) = ⊤ := by
  have heq : (fun x : ℝ ↦ (1 : ℝ) * x + 0) = id := by funext x; simp
  simpa only [heq] using gagliardoEnergy_affine_Ioo_eq_top (a := 0) (b := 1) (m := 1) (c := 0)
    zero_lt_one hs one_ne_zero

/-- Sharpness of `s < 1` for Lipschitz embeddings on any open interval `(a, b)`: for `1 ≤ s` and
`m ≠ 0`, the affine function `x ↦ m * x + c` does not belong to `W^{s,2}(Set.Ioo a b)`. -/
theorem not_memWsp_affine_Ioo_of_one_le {a b s m c : ℝ} (hab : a < b) (hs : 1 ≤ s)
    (hm : m ≠ 0) :
    ¬ MemWsp 2 s (Set.Ioo a b) (fun x ↦ m * x + c) := fun h ↦
  h.gagliardoEnergy_ne_top (gagliardoEnergy_affine_Ioo_eq_top hab hs hm)

/-- Sharpness of `s < 1` for Lipschitz embeddings: for `1 ≤ s`, the coordinate function `id` does
not belong to `W^{s,2}(Set.Ioo 0 1)`. -/
theorem not_memWsp_id_Ioo_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    ¬ MemWsp 2 s (Set.Ioo (0 : ℝ) 1) (id : ℝ → ℝ) := fun h ↦
  h.gagliardoEnergy_ne_top (gagliardoEnergy_id_Ioo_eq_top hs)

end OneDimensionalAndWitnesses

end MeasureTheory
