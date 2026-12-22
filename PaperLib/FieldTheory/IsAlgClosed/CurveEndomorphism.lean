/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Path
public import TauCeti.Topology.FilledHull

import PaperLib.FieldTheory.IsAlgClosed.Complex
import PaperLib.Topology.JordanCurve.DifferenceInterior

/-!
# Curve-Bounded Endomorphisms of the Complex Field

This module strengthens Darboux–Ostrowski rigidity (`Complex.continuous_ringHom_tfae` in
`PaperLib.FieldTheory.IsAlgClosed.Complex`) using the Simon–Taylor difference-interior theorem
and four-side strip loop separation (`PaperLib.Topology.JordanCurve.DifferenceInterior`): any
ring endomorphism `σ : ℂ →+* ℂ` that is bounded on a non-constant continuous path trace, on a
non-constant continuous curve `r '' Set.Icc a b`, or on a compact connected set `K ⊆ ℂ` with
nonempty bounded complementary region `(TauCeti.filledHull K \ K).Nonempty` is automatically
continuous and therefore equal to `RingHom.id ℂ` or `starRingEnd ℂ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Complex.continuous_of_ringHom_isBounded_image_range_path`,
  `Complex.eq_id_or_conj_of_ringHom_isBounded_image_range_path`: continuity and `id`/`conj`
  rigidity for ring endomorphisms bounded on the range of any non-constant path in `ℂ`.
* `Complex.continuous_of_ringHom_isBounded_image_Icc`,
  `Complex.eq_id_or_conj_of_ringHom_isBounded_image_Icc`,
  `Complex.continuous_of_ringHom_exists_norm_le_Icc`,
  `Complex.eq_id_or_conj_of_ringHom_exists_norm_le_Icc`: continuity and `id`/`conj` rigidity for
  ring endomorphisms bounded on the image of a nontrivial continuous curve on `Set.Icc a b`.
* `Complex.continuous_of_ringHom_isBounded_image_of_nonempty_filledHull_sdiff`,
  `Complex.eq_id_or_conj_of_ringHom_isBounded_image_of_nonempty_filledHull_sdiff`: continuity and
  `id`/`conj` rigidity for ring endomorphisms bounded on any planar continuum with nonempty bounded
  complementary region.
* `Complex.isBounded_conj_image_semicircle`, `Complex.eq_id_or_conj_of_isBounded_semicircle`:
  positive semicircle witnesses on `t ↦ Complex.exp ((t : ℂ) * Complex.I)` (`0 ≤ t ≤ π`).
* `Complex.exists_ringHom_isBounded_image_refl_not_continuous`,
  `Complex.exists_addMonoidHom_isBounded_unitInterval_unitSphere_not_mul`: sharpness witnesses
  showing neither nontriviality of the curve range nor multiplicativity can be omitted.

## References

* [A. Ostrowski, *Über einige Lösungen der Funktionalgleichung ψ(x) · ψ(x) = ψ(xy)*][ostrowski1916]
  (1916), Acta Mathematica **41** (1), 271–284, `doi:10.1007/bf02422947`, `MR1555153`.
* [P. B. Yale, *Automorphisms of the Complex Numbers*][yale_1966] (1966), Mathematics Magazine
  **39** (3), 135–141, `doi:10.1080/0025570x.1966.11975699`.
* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).

## Tags

complex field, ring endomorphism, Darboux-Ostrowski rigidity, curve boundedness, filled hull
-/

public section

namespace Complex

open Bornology Metric Set
open scoped Pointwise

private lemma isBounded_image_affine_iUnion {k : ℕ} {a b : Fin k → ℂ} {K S : Set ℂ}
    {σ : ℂ →+* ℂ} (hS : S ⊆ ⋃ i, (fun z ↦ a i * z + b i) '' K)
    (hbdd : IsBounded (σ '' K)) :
    IsBounded (σ '' S) := by
  have hU : IsBounded (⋃ i : Fin k, (fun w ↦ σ (a i) * w + σ (b i)) '' (σ '' K)) := by
    refine isBounded_iUnion.mpr fun i ↦ ?_
    obtain ⟨M, _, hM⟩ := hbdd.exists_pos_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨‖σ (a i)‖ * M + ‖σ (b i)‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    calc ‖σ (a i) * w + σ (b i)‖
        ≤ ‖σ (a i) * w‖ + ‖σ (b i)‖ := norm_add_le _ _
      _ = ‖σ (a i)‖ * ‖w‖ + ‖σ (b i)‖ := by rw [norm_mul]
      _ ≤ ‖σ (a i)‖ * M + ‖σ (b i)‖ := by gcongr; exact hM w hw
  refine hU.subset ?_
  rintro _ ⟨w, hwS, rfl⟩
  obtain ⟨i, z, hzK, rfl⟩ := mem_iUnion.mp (hS hwS)
  exact mem_iUnion.mpr ⟨i, σ z, ⟨z, hzK, rfl⟩, by simp [map_add, map_mul]⟩

private lemma isBounded_image_sub_self_ringHom {S : Set ℂ} {σ : ℂ →+* ℂ}
    (hbdd : IsBounded (σ '' S)) :
    IsBounded (σ '' (S - S)) := by
  refine (hbdd.sub hbdd).subset ?_
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  exact ⟨σ x, ⟨x, hx, rfl⟩, σ y, ⟨y, hy, rfl⟩, (map_sub σ x y).symm⟩

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on the trace `Set.range γ` of a non-constant
continuous path `γ : Path p q` is continuous. -/
theorem continuous_of_ringHom_isBounded_image_range_path {p q : ℂ} {γ : Path p q}
    {σ : ℂ →+* ℂ} (hγ : (Set.range γ).Nontrivial) (hbdd : IsBounded (σ '' Set.range γ)) :
    Continuous σ := by
  obtain ⟨S, z₀, r, hr, k, a, b, hball, hS⟩ :=
    TauCeti.exists_ball_subset_sub_of_nontrivial_range_path γ hγ
  have hS_bdd : IsBounded (σ '' S) := isBounded_image_affine_iUnion hS hbdd
  have hdiff_bdd : IsBounded (σ '' (S - S)) := isBounded_image_sub_self_ringHom hS_bdd
  have hball_bdd : IsBounded (σ '' Metric.ball z₀ r) := hdiff_bdd.subset (image_mono hball)
  exact (continuous_ringHom_iff_exists_isBounded_image_ball σ).mpr ⟨z₀, r, hr, hball_bdd⟩

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on the trace `Set.range γ` of a non-constant
continuous path `γ : Path p q` is either `RingHom.id ℂ` or `starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_ringHom_isBounded_image_range_path {p q : ℂ} {γ : Path p q}
    {σ : ℂ →+* ℂ} (hγ : (Set.range γ).Nontrivial) (hbdd : IsBounded (σ '' Set.range γ)) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ :=
  (continuous_ringHom_iff_eq_id_or_conj σ).mp
    (continuous_of_ringHom_isBounded_image_range_path hγ hbdd)

private lemma path_of_continuousOn_Icc_nontrivial {a b : ℝ} {r : ℝ → ℂ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_nt : (r '' Set.Icc a b).Nontrivial) :
    ∃ γ : Path (r a) (r b), Set.range γ = r '' Set.Icc a b := by
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, hne⟩ := hr_nt
  have hab_le : a ≤ b := ht₁.1.trans ht₁.2
  have hab : a < b := lt_of_le_of_ne hab_le fun heq ↦ by
    subst heq
    have h1 : t₁ = a := le_antisymm ht₁.2 ht₁.1
    have h2 : t₂ = a := le_antisymm ht₂.2 ht₂.1
    exact hne (by rw [h1, h2])
  let φ : unitInterval → ℝ := fun s ↦ a + (s : ℝ) * (b - a)
  have hφ_mem : ∀ s : unitInterval, φ s ∈ Set.Icc a b := fun s ↦
    ⟨by nlinarith [s.property.1, hab_le], by nlinarith [s.property.2, hab_le]⟩
  let γ : Path (r a) (r b) :=
    { toFun := r ∘ φ
      continuous_toFun := hr_cont.comp_continuous (by dsimp only [φ]; fun_prop) hφ_mem
      source' := by simp [φ]
      target' := by simp [φ] }
  refine ⟨γ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨φ s, hφ_mem s, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hs_mem : (t - a) / (b - a) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le,
        div_le_one_of_le₀ (sub_le_sub_right ht.2 a) hpos.le⟩
    refine ⟨⟨(t - a) / (b - a), hs_mem⟩, ?_⟩
    change r (a + (t - a) / (b - a) * (b - a)) = r t
    rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on the image `r '' Set.Icc a b` of a non-constant
continuous curve `r : ℝ → ℂ` on `[a, b]` is continuous. -/
theorem continuous_of_ringHom_isBounded_image_Icc {a b : ℝ} {r : ℝ → ℂ} {σ : ℂ →+* ℂ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_nt : (r '' Set.Icc a b).Nontrivial)
    (hbdd : IsBounded (σ '' (r '' Set.Icc a b))) : Continuous σ := by
  obtain ⟨γ, hγ_range⟩ := path_of_continuousOn_Icc_nontrivial hr_cont hr_nt
  rw [← hγ_range] at hr_nt hbdd
  exact continuous_of_ringHom_isBounded_image_range_path hr_nt hbdd

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on the image `r '' Set.Icc a b` of a non-constant
continuous curve `r : ℝ → ℂ` on `[a, b]` is either `RingHom.id ℂ` or `starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_ringHom_isBounded_image_Icc {a b : ℝ} {r : ℝ → ℂ} {σ : ℂ →+* ℂ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_nt : (r '' Set.Icc a b).Nontrivial)
    (hbdd : IsBounded (σ '' (r '' Set.Icc a b))) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ :=
  (continuous_ringHom_iff_eq_id_or_conj σ).mp
    (continuous_of_ringHom_isBounded_image_Icc hr_cont hr_nt hbdd)

/-- Norm-bound variant of `Complex.continuous_of_ringHom_isBounded_image_Icc`: if
`∃ M : ℝ, ∀ t ∈ Set.Icc a b, ‖σ (r t)‖ ≤ M` along a non-constant continuous curve `r` on `[a, b]`,
then `σ` is continuous. -/
theorem continuous_of_ringHom_exists_norm_le_Icc {a b : ℝ} {r : ℝ → ℂ} {σ : ℂ →+* ℂ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_nt : (r '' Set.Icc a b).Nontrivial)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc a b, ‖σ (r t)‖ ≤ M) : Continuous σ := by
  obtain ⟨M, hM⟩ := hM
  refine continuous_of_ringHom_isBounded_image_Icc hr_cont hr_nt
    (isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩)
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact hM t ht

/-- Norm-bound variant of `Complex.eq_id_or_conj_of_ringHom_isBounded_image_Icc`: if
`∃ M : ℝ, ∀ t ∈ Set.Icc a b, ‖σ (r t)‖ ≤ M` along a non-constant continuous curve `r` on `[a, b]`,
then `σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_ringHom_exists_norm_le_Icc {a b : ℝ} {r : ℝ → ℂ} {σ : ℂ →+* ℂ}
    (hr_cont : ContinuousOn r (Set.Icc a b)) (hr_nt : (r '' Set.Icc a b).Nontrivial)
    (hM : ∃ M : ℝ, ∀ t ∈ Set.Icc a b, ‖σ (r t)‖ ≤ M) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ :=
  (continuous_ringHom_iff_eq_id_or_conj σ).mp
    (continuous_of_ringHom_exists_norm_le_Icc hr_cont hr_nt hM)

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on a compact connected subset `K ⊆ ℂ` with
nonempty bounded complementary region `(TauCeti.filledHull K \ K).Nonempty` is continuous. -/
theorem continuous_of_ringHom_isBounded_image_of_nonempty_filledHull_sdiff {K : Set ℂ}
    {σ : ℂ →+* ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    (hinside : (TauCeti.filledHull K \ K).Nonempty) (hbdd : IsBounded (σ '' K)) :
    Continuous σ := by
  obtain ⟨z₀, hz₀⟩ :=
    TauCeti.nonempty_interior_sub_of_nonempty_filledHull_sdiff hKc hKconn hinside
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  have hdiff_bdd : IsBounded (σ '' (K - K)) := isBounded_image_sub_self_ringHom hbdd
  have hball_bdd : IsBounded (σ '' Metric.ball z₀ r) :=
    hdiff_bdd.subset (image_mono (hball.trans interior_subset))
  exact (continuous_ringHom_iff_exists_isBounded_image_ball σ).mpr ⟨z₀, r, hr, hball_bdd⟩

/-- Any ring endomorphism `σ : ℂ →+* ℂ` bounded on a compact connected subset `K ⊆ ℂ` with
nonempty bounded complementary region `(TauCeti.filledHull K \ K).Nonempty` is either
`RingHom.id ℂ` or `starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_ringHom_isBounded_image_of_nonempty_filledHull_sdiff {K : Set ℂ}
    {σ : ℂ →+* ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    (hinside : (TauCeti.filledHull K \ K).Nonempty) (hbdd : IsBounded (σ '' K)) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ :=
  (continuous_ringHom_iff_eq_id_or_conj σ).mp
    (continuous_of_ringHom_isBounded_image_of_nonempty_filledHull_sdiff hKc hKconn hinside hbdd)

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: `starRingEnd ℂ` maps the unit semicircle
`t ↦ Complex.exp ((t : ℂ) * Complex.I)` (`t ∈ Set.Icc 0 Real.pi`) into a bounded set of norm
at most `1`. -/
theorem isBounded_conj_image_semicircle :
    IsBounded
      ((starRingEnd ℂ : ℂ →+* ℂ) ''
        ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) '' Set.Icc 0 Real.pi)) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
  rw [starRingEnd_apply, norm_star, Complex.norm_exp_ofReal_mul_I]

/-- Positive rigidity witness on the semicircle: any ring endomorphism `σ : ℂ →+* ℂ` bounded on the
unit semicircle `t ↦ Complex.exp ((t : ℂ) * Complex.I)` (`0 ≤ t ≤ Real.pi`) is `RingHom.id ℂ` or
`starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_isBounded_semicircle {σ : ℂ →+* ℂ}
    (hbdd : IsBounded
      (σ '' ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) '' Set.Icc 0 Real.pi))) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ := by
  let r : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hr_cont : ContinuousOn r (Set.Icc 0 Real.pi) := by
    have : Continuous r := by dsimp only [r]; fun_prop
    exact this.continuousOn
  have hr_nt : (r '' Set.Icc 0 Real.pi).Nontrivial := by
    refine ⟨1, ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp [r]⟩,
      -1, ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, by simp [r, Complex.exp_pi_mul_I]⟩,
      by norm_num⟩
  exact eq_id_or_conj_of_ringHom_isBounded_image_Icc hr_cont hr_nt hbdd

/-- Sharpness witness 1 (`Nontrivial` cannot be omitted): using
`Complex.exists_ringEquiv_not_continuous`, there exists a discontinuous ring endomorphism
`σ : ℂ →+* ℂ` bounded on the constant path `Path.refl (1 : ℂ)` that is neither `RingHom.id ℂ` nor
`starRingEnd ℂ`. -/
theorem exists_ringHom_isBounded_image_refl_not_continuous :
    ∃ σ : ℂ →+* ℂ, IsBounded (σ '' Set.range (Path.refl (1 : ℂ))) ∧
      ¬ Continuous σ ∧ σ ≠ RingHom.id ℂ ∧ σ ≠ starRingEnd ℂ := by
  obtain ⟨τ, hτ_nc⟩ := exists_ringEquiv_not_continuous
  let σ : ℂ →+* ℂ := τ
  have hσ_nc : ¬ Continuous σ := hτ_nc
  refine ⟨σ, ?_, hσ_nc, ?_, ?_⟩
  · have himg : σ '' Set.range (Path.refl (1 : ℂ)) = {1} := by
      ext z
      exact ⟨fun ⟨_, ⟨_, rfl⟩, h⟩ ↦ h ▸ map_one σ, fun hz ↦ ⟨1, ⟨0, rfl⟩, hz ▸ map_one σ⟩⟩
    rw [himg]
    exact isBounded_singleton
  · intro hid
    exact hσ_nc (hid ▸ continuous_id)
  · intro hconj
    exact hσ_nc (hconj ▸ continuous_conj)

/-- Sharpness witness 2 (multiplicativity cannot be omitted): the continuous real-part projection
`z ↦ (z.re : ℂ)` is a continuous additive group homomorphism bounded on both the real unit interval
`[0, 1]` and the unit circle `Metric.sphere 0 1`, yet it fails multiplicativity at `I * I` and
agrees with neither the identity nor complex conjugation. -/
theorem exists_addMonoidHom_isBounded_unitInterval_unitSphere_not_mul :
    ∃ φ : ℂ →+ ℂ, φ 1 = 1 ∧ Continuous φ ∧
      IsBounded (φ '' ((↑) '' Set.Icc (0 : ℝ) 1)) ∧
      IsBounded (φ '' Metric.sphere (0 : ℂ) 1) ∧
      φ (Complex.I * Complex.I) ≠ φ Complex.I * φ Complex.I ∧
      ¬ (∀ z : ℂ, φ z = z) ∧ ¬ (∀ z : ℂ, φ z = starRingEnd ℂ z) := by
  let φ : ℂ →+ ℂ :=
    { toFun := fun z ↦ (z.re : ℂ)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  refine ⟨φ, by simp [φ], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous fun z : ℂ ↦ (z.re : ℂ)
    fun_prop
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp [φ, abs_of_nonneg ht.1, ht.2]
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simpa [φ, Complex.norm_real, Real.norm_eq_abs] using (Complex.abs_re_le_norm z).trans hnorm.le
  · simp [φ, Complex.I_mul_I]
  · intro hall
    have hI := congrArg Complex.im (hall Complex.I)
    simp [φ] at hI
  · intro hall
    have hI := congrArg Complex.im (hall Complex.I)
    simp [φ] at hI

end Witnesses

end Complex
