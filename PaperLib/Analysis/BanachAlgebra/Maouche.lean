/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
public import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Maouche's Theorem on Multiplicative Spectral Functions

This module formalizes Maouche's theorem (A. Maouche, *Formes multiplicatives à valeurs dans le
spectre*, Colloq. Math. 71 (1996), 43–45) on complex-valued functions on a unital complex Banach
algebra `A` that take values in the spectrum and are multiplicative on a subgroup `G ≤ Aˣ`
containing the exponential image `Set.range NormedSpace.exp`:

1. **Spectral and multiplicative-spectral predicates** (`NormedAlgebra.IsSpectralOn`,
   `NormedAlgebra.IsMultiplicativeSpectralOn`, `NormedAlgebra.IsMultiplicativeSpectral`):
   definitional and characterization lemmas, normalization `φ 1 = 1`,
   nonvanishing `φ u ≠ 0` on `G`, and the spectral Lipschitz bound
   `‖φ u - 1‖ ≤ ‖(u : A) - 1‖ * ‖(1 : A)‖` for `u ∈ G`.
2. **Subgroup form of Maouche's theorem** (`NormedAlgebra.maouche_exists_algHom_on_subgroup`,
   `NormedAlgebra.IsMultiplicativeSpectralOn.apply_exp_eq`): if `G : Subgroup Aˣ` satisfies
   `Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ))` and `φ : A → ℂ` satisfies
   `IsMultiplicativeSpectralOn G φ`, then there exists a unique unital character `ψ : A →ₐ[ℂ] ℂ`
   agreeing with `φ` on `connectedComponent (1 : Aˣ)` (and satisfying `φ (exp a) = exp (ψ a)` for
   all `a : A`).
3. **Global form of Maouche's theorem** (`NormedAlgebra.maouche_theorem`,
   `NormedAlgebra.IsMultiplicativeSpectral.apply_exp_eq`): every globally multiplicative spectral
   function `φ : A → ℂ` (`∀ a, φ a ∈ spectrum ℂ a` and `∀ a b, φ (a * b) = φ a * φ b`) agrees on
   `connectedComponent (1 : Aˣ)` with a unique unital character `ψ : A →ₐ[ℂ] ℂ`.

## Main declarations

* `NormedAlgebra.IsSpectralOn`, `NormedAlgebra.isSpectralOn_def`,
  `NormedAlgebra.isSpectralOn_iff`.
* `NormedAlgebra.IsMultiplicativeSpectralOn`, `NormedAlgebra.isMultiplicativeSpectralOn_def`,
  `NormedAlgebra.isMultiplicativeSpectralOn_iff`,
  `NormedAlgebra.IsMultiplicativeSpectralOn.isSpectralOn_coe`,
  `NormedAlgebra.IsMultiplicativeSpectralOn.apply_one`,
  `NormedAlgebra.IsMultiplicativeSpectralOn.apply_ne_zero`,
  `NormedAlgebra.IsMultiplicativeSpectralOn.apply_inv`,
  `NormedAlgebra.IsMultiplicativeSpectralOn.norm_apply_sub_one_le`.
* `NormedAlgebra.IsMultiplicativeSpectral`, `NormedAlgebra.isMultiplicativeSpectral_def`,
  `NormedAlgebra.isMultiplicativeSpectral_iff`,
  `NormedAlgebra.IsMultiplicativeSpectral.isSpectralOn_univ`,
  `NormedAlgebra.IsMultiplicativeSpectral.isMultiplicativeSpectralOn_top`.
* `NormedAlgebra.maouche_exists_algHom_on_subgroup`,
  `NormedAlgebra.IsMultiplicativeSpectralOn.apply_exp_eq`.
* `NormedAlgebra.maouche_theorem`,
  `NormedAlgebra.IsMultiplicativeSpectral.apply_exp_eq`.

## References

* Nahid Bayati, Fereshteh Sady, *Multiplicative spectral functions on some Banach function
  algebras*, arXiv:2605.04575 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Filter Metric Set Topology

namespace NormedAlgebra

/-! ### 1. Spectral and Multiplicative-Spectral Predicates -/

section Predicates

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A scalar function `φ : A → ℂ` is *spectral* on a subset `s : Set A` if `φ a ∈ spectrum ℂ a`
for every `a ∈ s`. -/
def IsSpectralOn (s : Set A) (φ : A → ℂ) : Prop :=
  ∀ a ∈ s, φ a ∈ spectrum ℂ a

/-- Definitional unfolding of `NormedAlgebra.IsSpectralOn`. -/
theorem isSpectralOn_def (s : Set A) (φ : A → ℂ) :
    IsSpectralOn s φ = ∀ a ∈ s, φ a ∈ spectrum ℂ a := rfl

theorem isSpectralOn_iff (s : Set A) (φ : A → ℂ) :
    IsSpectralOn s φ ↔ ∀ a ∈ s, φ a ∈ spectrum ℂ a := Iff.rfl

/-- A scalar function `φ : A → ℂ` is *multiplicative and spectral* on a subgroup
`G : Subgroup Aˣ` if `φ u ∈ spectrum ℂ (u : A)` for all `u ∈ G` and
`φ ((u * v : Aˣ) : A) = φ u * φ v` for all `u, v ∈ G`. -/
def IsMultiplicativeSpectralOn (G : Subgroup Aˣ) (φ : A → ℂ) : Prop :=
  (∀ u ∈ G, φ u ∈ spectrum ℂ (u : A)) ∧
    (∀ u ∈ G, ∀ v ∈ G, φ ((u * v : Aˣ) : A) = φ u * φ v)

/-- Definitional unfolding of `NormedAlgebra.IsMultiplicativeSpectralOn`. -/
theorem isMultiplicativeSpectralOn_def (G : Subgroup Aˣ) (φ : A → ℂ) :
    IsMultiplicativeSpectralOn G φ =
      ((∀ u ∈ G, φ u ∈ spectrum ℂ (u : A)) ∧
        (∀ u ∈ G, ∀ v ∈ G, φ ((u * v : Aˣ) : A) = φ u * φ v)) := rfl

theorem isMultiplicativeSpectralOn_iff (G : Subgroup Aˣ) (φ : A → ℂ) :
    IsMultiplicativeSpectralOn G φ ↔
      (∀ u ∈ G, φ u ∈ spectrum ℂ (u : A)) ∧
        (∀ u ∈ G, ∀ v ∈ G, φ ((u * v : Aˣ) : A) = φ u * φ v) := Iff.rfl

/-- A scalar function `φ : A → ℂ` is *multiplicative and spectral* on `A` if
`φ a ∈ spectrum ℂ a` for all `a : A` and `φ (a * b) = φ a * φ b` for all `a, b : A`. -/
def IsMultiplicativeSpectral (φ : A → ℂ) : Prop :=
  (∀ a : A, φ a ∈ spectrum ℂ a) ∧ (∀ a b : A, φ (a * b) = φ a * φ b)

/-- Definitional unfolding of `NormedAlgebra.IsMultiplicativeSpectral`. -/
theorem isMultiplicativeSpectral_def (φ : A → ℂ) :
    IsMultiplicativeSpectral φ =
      ((∀ a : A, φ a ∈ spectrum ℂ a) ∧ (∀ a b : A, φ (a * b) = φ a * φ b)) := rfl

theorem isMultiplicativeSpectral_iff (φ : A → ℂ) :
    IsMultiplicativeSpectral φ ↔
      (∀ a : A, φ a ∈ spectrum ℂ a) ∧ (∀ a b : A, φ (a * b) = φ a * φ b) := Iff.rfl

/-- If `φ` is multiplicative and spectral on `G : Subgroup Aˣ`, then `φ` is spectral on the
image of `G` in `A`. -/
theorem IsMultiplicativeSpectralOn.isSpectralOn_coe {G : Subgroup Aˣ} {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectralOn G φ) : IsSpectralOn ((↑) '' (G : Set Aˣ)) φ := by
  rintro _ ⟨u, hu, rfl⟩
  exact hφ.1 u hu

/-- If `φ` is multiplicative and spectral on `G : Subgroup Aˣ`, then `φ 1 = 1`. -/
theorem IsMultiplicativeSpectralOn.apply_one {G : Subgroup Aˣ} {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectralOn G φ) : φ 1 = 1 := by
  have h1 : φ 1 ∈ spectrum ℂ (1 : A) := by
    simpa only [Units.val_one] using hφ.1 1 (one_mem G)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at h1
  by_contra hne
  have hu : IsUnit (φ 1 - 1) := IsUnit.mk0 _ (sub_ne_zero.mpr hne)
  have hunit : IsUnit (φ 1 • (1 : A) - 1) := by
    simpa [map_sub, map_one, Algebra.algebraMap_eq_smul_one] using hu.map (algebraMap ℂ A)
  exact h1 hunit

/-- If `φ` is multiplicative and spectral on `G : Subgroup Aˣ`, then `φ u ≠ 0` for all `u ∈ G`. -/
theorem IsMultiplicativeSpectralOn.apply_ne_zero {G : Subgroup Aˣ} {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectralOn G φ) {u : Aˣ} (hu : u ∈ G) : φ u ≠ 0 := by
  have hmul : φ u * φ (u⁻¹ : Aˣ) = 1 := by
    rw [← hφ.2 u hu (u⁻¹ : Aˣ) (inv_mem hu), mul_inv_cancel, Units.val_one, hφ.apply_one]
  exact left_ne_zero_of_mul_eq_one hmul

/-- If `φ` is multiplicative and spectral on `G : Subgroup Aˣ`, then `φ (u⁻¹ : Aˣ) = (φ u)⁻¹`
for all `u ∈ G`. -/
theorem IsMultiplicativeSpectralOn.apply_inv {G : Subgroup Aˣ} {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectralOn G φ) {u : Aˣ} (hu : u ∈ G) :
    φ (u⁻¹ : Aˣ) = (φ u)⁻¹ := by
  have hmul : φ u * φ (u⁻¹ : Aˣ) = 1 := by
    rw [← hφ.2 u hu (u⁻¹ : Aˣ) (inv_mem hu), mul_inv_cancel, Units.val_one, hφ.apply_one]
  exact eq_inv_of_mul_eq_one_right hmul

/-- A globally multiplicative spectral function is spectral on `Set.univ`. -/
theorem IsMultiplicativeSpectral.isSpectralOn_univ {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectral φ) : IsSpectralOn Set.univ φ := fun a _ ↦ hφ.1 a

/-- A globally multiplicative spectral function restricts to a multiplicative spectral function on
the full unit subgroup `⊤ : Subgroup Aˣ`. -/
theorem IsMultiplicativeSpectral.isMultiplicativeSpectralOn_top {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectral φ) : IsMultiplicativeSpectralOn (⊤ : Subgroup Aˣ) φ :=
  ⟨fun u _ ↦ hφ.1 u, fun u _ v _ ↦ hφ.2 u v⟩

end Predicates

section SpectralBound

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Spectral Lipschitz bound near `1`: if `φ` is multiplicative and spectral on `G : Subgroup Aˣ`,
then `‖φ u - 1‖ ≤ ‖(u : A) - 1‖ * ‖(1 : A)‖` for every `u ∈ G`. -/
theorem IsMultiplicativeSpectralOn.norm_apply_sub_one_le {G : Subgroup Aˣ} {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectralOn G φ) {u : Aˣ} (hu : u ∈ G) :
    ‖φ u - 1‖ ≤ ‖(u : A) - 1‖ * ‖(1 : A)‖ := by
  have hmem : φ u - 1 ∈ spectrum ℂ ((u : A) - 1) := by
    have hsp := hφ.1 u hu
    rw [spectrum.mem_iff] at hsp ⊢
    convert hsp using 1
    rw [map_sub, map_one]
    abel_nf
  by_cases hA : Nontrivial A
  · exact (spectrum.norm_le_norm_of_mem hmem).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_one A))
  · rw [not_nontrivial_iff_subsingleton] at hA
    exact absurd hmem (by
      rw [spectrum.mem_iff, not_not, isUnit_iff_exists_inv]
      exact ⟨0, Subsingleton.elim _ _⟩)

end SpectralBound

/-! ### 2. One-Parameter Exponential Generator and Linearization -/

section Helpers

private lemma hasDerivAt_cexp_ofReal_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) * c))
      (c * NormedSpace.exp ((t : ℂ) * c)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * c) (1 * c) t :=
    ((hasDerivAt_id' t).ofReal_comp).mul_const c
  have h2 := h1.cexp
  simp only [Complex.exp_eq_exp_ℂ, one_mul] at h2
  convert h2 using 1
  ring

private lemma exists_exp_mul_of_continuous_add_mul {f : ℝ → ℂ}
    (hcont : Continuous f) (h0 : f 0 = 1) (hadd : ∀ s t : ℝ, f (s + t) = f s * f t) :
    ∃ c : ℂ, ∀ t : ℝ, f t = NormedSpace.exp ((t : ℂ) * c) := by
  let g : ℝ → ℂ := fun h ↦ ∫ s in (0 : ℝ)..h, f s
  have hg_deriv (h : ℝ) : HasDerivAt g (f h) h :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 h)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hg0 : g 0 = 0 := intervalIntegral.integral_same
  have htend : Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ * g h) (𝓝[≠] 0) (𝓝 1) := by
    have hsl := (hg_deriv 0).tendsto_slope_zero
    simp only [hg0, sub_zero, zero_add, h0] at hsl
    refine hsl.congr fun h ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_inv]
  obtain ⟨h₀, hh₀⟩ := (htend.eventually_ne one_ne_zero).exists
  have hgh₀ : g h₀ ≠ 0 := right_ne_zero_of_mul hh₀
  let c : ℂ := (g h₀)⁻¹ * (f h₀ - 1)
  refine ⟨c, ?_⟩
  have hshift (t : ℝ) : g (t + h₀) - g t = f t * g h₀ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + h₀))
    have hsub : g (t + h₀) - g t = ∫ s in t..(t + h₀), f s := sub_eq_of_eq_add' hadj.symm
    rw [hsub]
    have hcomp : ∫ s in t..(t + h₀), f s = ∫ u in (0 : ℝ)..h₀, f (u + t) := by
      have h0' :=
        (intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := h₀) t).symm
      simpa only [zero_add, add_comm h₀ t] using h0'
    rw [hcomp]
    have hmul_fn : (fun u : ℝ ↦ f (u + t)) = fun u : ℝ ↦ f t * f u := by
      ext u
      rw [add_comm, hadd]
    rw [hmul_fn, intervalIntegral.integral_const_mul]
  have hf_eq (t : ℝ) : f t = (g h₀)⁻¹ * (g (t + h₀) - g t) := by
    rw [hshift, mul_comm (f t) (g h₀), inv_mul_cancel_left₀ hgh₀]
  have hf_deriv (t : ℝ) : HasDerivAt f (c * f t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ g (s + h₀)) (f (t + h₀)) t := by
      simpa only [Function.comp_def, one_smul] using
        (hg_deriv (t + h₀)).scomp t ((hasDerivAt_id' t).add_const h₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ (g h₀)⁻¹ * (g (s + h₀) - g s))
        ((g h₀)⁻¹ * (f (t + h₀) - f t)) t := (h1.sub (hg_deriv t)).const_mul (g h₀)⁻¹
    have h3 : (g h₀)⁻¹ * (f (t + h₀) - f t) = c * f t := by
      rw [add_comm, hadd]
      dsimp only [c]
      ring
    rw [h3] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall hf_eq)
  let q : ℝ → ℂ := fun t ↦ f t * Complex.exp (-((t : ℂ) * c))
  have hq_deriv (t : ℝ) : HasDerivAt q 0 t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * c)) (-c) t := by
      have h0' : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * c) c t := by
        simpa using ((hasDerivAt_id' t).ofReal_comp).mul_const c
      exact h0'.neg
    convert (hf_deriv t).mul hlin.cexp using 1
    ring
  intro t
  have hqt : f t * Complex.exp (-((t : ℂ) * c)) = 1 := by
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
      (fun s ↦ (hq_deriv s).deriv) t 0
    simpa [q, h0] using hconst
  calc
    f t = f t * Complex.exp (-((t : ℂ) * c)) * Complex.exp ((t : ℂ) * c) := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = 1 * Complex.exp ((t : ℂ) * c) := by rw [hqt]
    _ = NormedSpace.exp ((t : ℂ) * c) := by rw [one_mul, Complex.exp_eq_exp_ℂ]

private lemma exists_unique_exp_mul_of_continuous_add_mul {f : ℝ → ℂ}
    (hcont : Continuous f) (h0 : f 0 = 1) (hadd : ∀ s t : ℝ, f (s + t) = f s * f t) :
    ∃! c : ℂ, ∀ t : ℝ, f t = NormedSpace.exp ((t : ℂ) * c) := by
  refine existsUnique_of_exists_of_unique
    (exists_exp_mul_of_continuous_add_mul hcont h0 hadd) fun c₁ c₂ hc₁ hc₂ ↦ ?_
  have hd₁ : HasDerivAt f (c₁ * NormedSpace.exp ((0 : ℂ) * c₁)) 0 :=
    (hasDerivAt_cexp_ofReal_mul c₁ 0).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ show f t = (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) * c₁)) t
        from hc₁ t)
  have hd₂ : HasDerivAt f (c₂ * NormedSpace.exp ((0 : ℂ) * c₂)) 0 :=
    (hasDerivAt_cexp_ofReal_mul c₂ 0).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ show f t = (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) * c₂)) t
        from hc₂ t)
  simpa using hd₁.unique hd₂

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The unit lifting `exp a` in `Aˣ`. -/
private noncomputable def expUnit (a : A) : Aˣ where
  val := NormedSpace.exp a
  inv := NormedSpace.exp (-a)
  val_inv := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl a)),
      add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl a)),
      neg_add_cancel, NormedSpace.exp_zero]

private lemma expUnit_mem_connectedComponent_one (a : A) :
    expUnit a ∈ connectedComponent (1 : Aˣ) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let γ : ℝ → Aˣ := fun t ↦ expUnit (t • a)
  have hγ_cont : Continuous γ := by
    rw [Units.continuous_iff]
    exact ⟨NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const),
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg⟩
  have hconn : IsConnected (Set.range γ) := isConnected_range hγ_cont
  have h1 : (1 : Aˣ) ∈ Set.range γ := ⟨0, Units.ext (by simp [γ, expUnit])⟩
  have ha : expUnit a ∈ Set.range γ := ⟨1, Units.ext (by simp [γ, expUnit])⟩
  exact hconn.isPreconnected.subset_connectedComponent h1 ha

private lemma expUnit_mem_of_range_exp_subset {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ))) (x : A) :
    expUnit x ∈ G := by
  obtain ⟨u, huG, hu_eq⟩ := hG ⟨x, rfl⟩
  have heq : expUnit x = u := Units.ext (by simpa [expUnit] using hu_eq.symm)
  rwa [heq]

/-- For `t : ℝ` near `0`, `‖exp (-t • a) * (1 + t • a) - 1‖ = O(t ^ 2)`. -/
private lemma isBigO_exp_neg_smul_mul_one_add_sub_one (a : A) :
    (fun t : ℝ ↦ NormedSpace.exp ((-t) • a) * (1 + t • a) - 1) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  have hquad :
      ((fun x : A ↦ NormedSpace.exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2)) ∘
        fun t : ℝ ↦ (-t) • a) =O[𝓝 (0 : ℝ)]
      ((fun x : A ↦ ‖x‖ ^ 3) ∘ fun t : ℝ ↦ (-t) • a) := by
    have htend0 : Tendsto (fun t : ℝ ↦ (-t) • a) (𝓝 (0 : ℝ)) (𝓝 (0 : A)) := by
      have hcont : Continuous (fun t : ℝ ↦ (-t) • a) :=
        continuous_id.neg.smul continuous_const
      simpa using hcont.tendsto (0 : ℝ)
    exact (NormedSpace.isBigO_exp_sub_quadratic ℝ (A := A)).comp_tendsto htend0
  have hcube : (fun t : ℝ ↦ ‖(-t) • a‖ ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    have hnorm : (fun t : ℝ ↦ ‖(-t) • a‖ ^ 3) = fun t : ℝ ↦ (‖a‖ ^ 3 * |t|) * t ^ 2 := by
      ext t
      rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, pow_succ' _ 2, sq_abs]
      ring
    rw [hnorm]
    have hlim : Tendsto (fun t : ℝ ↦ ‖a‖ ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖a‖ ^ 3 * |t|) :=
        continuous_const.mul continuous_abs
      simpa using hcont.tendsto (0 : ℝ)
    simpa using (hlim.isBigO_one ℝ).mul (isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0))
  have hexp_lin : (fun t : ℝ ↦ NormedSpace.exp ((-t) • a) - (1 + (-t) • a)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
    have hsplit : (fun t : ℝ ↦ NormedSpace.exp ((-t) • a) - (1 + (-t) • a)) =
        fun t : ℝ ↦ (NormedSpace.exp ((-t) • a) - (1 + (-t) • a + (2⁻¹ : ℝ) • ((-t) • a) ^ 2)) +
          (2⁻¹ : ℝ) • ((-t) • a) ^ 2 := by
      ext t
      abel
    rw [hsplit]
    refine (hquad.trans hcube).add ?_
    have hsq : (fun t : ℝ ↦ (2⁻¹ : ℝ) • ((-t) • a) ^ 2) =
        fun t : ℝ ↦ t ^ 2 • ((2⁻¹ : ℝ) • (a * a)) := by
      ext t
      rw [smul_pow, neg_sq, sq, smul_smul, smul_smul, ← sq (a := a)]
      ring_nf
    rw [hsq, isBigO_iff]
    refine ⟨‖(2⁻¹ : ℝ) • (a * a)‖, Eventually.of_forall fun t ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hprod_bdd : (fun t : ℝ ↦ 1 + t • a) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 + t • a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hcont.tendsto 0).isBigO_one ℝ
  have hrem_quad : (fun t : ℝ ↦ -(t ^ 2 • (a * a))) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    rw [isBigO_iff]
    refine ⟨‖a * a‖, Eventually.of_forall fun t ↦ ?_⟩
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
  have hid : (fun t : ℝ ↦ NormedSpace.exp ((-t) • a) * (1 + t • a) - 1) =
      fun t : ℝ ↦ (NormedSpace.exp ((-t) • a) - (1 + (-t) • a)) * (1 + t • a) +
        (-(t ^ 2 • (a * a))) := by
    ext t
    have halg : (1 + (-t) • a) * (1 + t • a) - 1 = -(t ^ 2 • (a * a)) := by
      rw [neg_smul, one_add_mul, mul_one_add, neg_mul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq]
      abel
    calc
      NormedSpace.exp ((-t) • a) * (1 + t • a) - 1
          = (NormedSpace.exp ((-t) • a) - (1 + (-t) • a)) * (1 + t • a) +
              ((1 + (-t) • a) * (1 + t • a) - 1) := by rw [sub_mul]; abel
      _ = (NormedSpace.exp ((-t) • a) - (1 + (-t) • a)) * (1 + t • a) +
            (-(t ^ 2 • (a * a))) := by rw [halg]
  have hmul_o : (fun t : ℝ ↦ (NormedSpace.exp ((-t) • a) - (1 + (-t) • a)) * (1 + t • a))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    simpa only [mul_one] using hexp_lin.mul hprod_bdd
  rw [hid]
  exact hmul_o.add hrem_quad

/-- For `t : ℝ` sufficiently close to `0`, `1 + t • a` is the coercion of a unit in `G`. -/
private lemma eventually_one_add_smul_mem_coe_subgroup {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ))) (a : A) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∃ u : Aˣ, u ∈ G ∧ (u : A) = 1 + t • a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖t • a‖ < 1 := by
    have htend : Tendsto (fun t : ℝ ↦ ‖t • a‖) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖t • a‖) :=
        (continuous_id.smul continuous_const).norm
      simpa using hcont.tendsto (0 : ℝ)
    exact htend.eventually (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      NormedSpace.exp ((-t) • a) * (1 + t • a) ∈ ball (1 : A) 1 := by
    have htend : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((-t) • a) * (1 + t • a) - 1‖)
        (𝓝 0) (𝓝 0) := by
      have hp2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      simpa using ((isBigO_exp_neg_smul_mul_one_add_sub_one a).trans_tendsto hp2).norm
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with t ht
    simpa [mem_ball, dist_eq_norm] using ht
  filter_upwards [h1, h2] with t ht1 ht2
  let w : Aˣ := Units.oneSub (-(t • a)) (by simpa [norm_neg] using ht1)
  have hw_val : (w : A) = 1 + t • a := by simp [w, sub_neg_eq_add]
  have hexp_mem : NormedSpace.exp ((-t) • a) * (w : A) ∈
      Set.range (NormedSpace.exp : A → A) := by
    refine ⟨NormedSpace.log (NormedSpace.exp ((-t) • a) * (w : A)), ?_⟩
    rw [hw_val]
    exact NormedSpace.exp_log_of_mem_ball ht2
  obtain ⟨v, hvG, hv_eq⟩ := hG hexp_mem
  have hv_prod : expUnit ((-t) • a) * w = v := Units.ext (by
    rw [Units.val_mul, expUnit]
    exact hv_eq.symm)
  have hu_exp : expUnit ((-t) • a) ∈ G := expUnit_mem_of_range_exp_subset hG ((-t) • a)
  refine ⟨w, ?_, hw_val⟩
  have hw_eq : w = (expUnit ((-t) • a))⁻¹ * v := by
    rw [← hv_prod, inv_mul_cancel_left]
  rw [hw_eq]
  exact mul_mem (inv_mem hu_exp) hvG

/-- Existence and uniqueness of the one-parameter exponential generator `ψ₀ a : ℂ` such that
`φ (exp (t • a)) = exp (t * ψ₀ a)` for all `t : ℝ`. -/
private lemma exists_unique_exp_generator {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    ∃! c : ℂ, ∀ t : ℝ, φ (NormedSpace.exp (t • a)) = NormedSpace.exp ((t : ℂ) * c) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine exists_unique_exp_mul_of_continuous_add_mul ?_ ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro s
    have hdiff (t : ℝ) : φ (NormedSpace.exp (t • a)) - φ (NormedSpace.exp (s • a)) =
        φ (NormedSpace.exp (s • a)) * (φ (NormedSpace.exp ((t - s) • a)) - 1) := by
      have hus := expUnit_mem_of_range_exp_subset hG (s • a)
      have hut := expUnit_mem_of_range_exp_subset hG ((t - s) • a)
      have hprod : ((expUnit (s • a) * expUnit ((t - s) • a) : Aˣ) : A) =
          NormedSpace.exp (t • a) := by
        rw [Units.val_mul, expUnit, expUnit, ← NormedSpace.exp_add_smul, add_sub_cancel]
      rw [← hprod, hφ.2 _ hus _ hut, expUnit, expUnit]
      ring
    have hlim0 : Tendsto (fun t : ℝ ↦ φ (NormedSpace.exp ((t - s) • a)) - 1)
        (𝓝 s) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle (t : ℝ) : ‖φ (NormedSpace.exp ((t - s) • a)) - 1‖ ≤
          ‖NormedSpace.exp ((t - s) • a) - 1‖ * ‖(1 : A)‖ := by
        simpa [expUnit] using hφ.norm_apply_sub_one_le
          (expUnit_mem_of_range_exp_subset hG ((t - s) • a))
      have hrhs : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((t - s) • a) - 1‖ * ‖(1 : A)‖)
          (𝓝 s) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ ‖NormedSpace.exp ((t - s) • a) - 1‖ * ‖(1 : A)‖) :=
          ((NormedSpace.exp_continuous.comp
            ((continuous_id.sub continuous_const).smul continuous_const)).sub
            continuous_const).norm.mul continuous_const
        simpa using hcont.tendsto s
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hrhs
    have hlim : Tendsto (fun t : ℝ ↦ φ (NormedSpace.exp (t • a)) - φ (NormedSpace.exp (s • a)))
        (𝓝 s) (𝓝 0) := by
      simp_rw [hdiff]
      simpa using tendsto_const_nhds.mul hlim0
    exact tendsto_sub_nhds_zero_iff.mp hlim
  · simp [hφ.apply_one]
  · intro s t
    have hus := expUnit_mem_of_range_exp_subset hG (s • a)
    have hut := expUnit_mem_of_range_exp_subset hG (t • a)
    have hprod : ((expUnit (s • a) * expUnit (t • a) : Aˣ) : A) =
        NormedSpace.exp ((s + t) • a) := by
      rw [Units.val_mul, expUnit, expUnit, ← NormedSpace.exp_add_smul]
    rw [← hprod, hφ.2 _ hus _ hut, expUnit, expUnit]

private noncomputable def expGen {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) : ℂ :=
  (exists_unique_exp_generator hG hφ a).choose

private lemma apply_exp_smul_eq {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) (t : ℝ) :
    φ (NormedSpace.exp (t • a)) = NormedSpace.exp ((t : ℂ) * expGen hG hφ a) :=
  (exists_unique_exp_generator hG hφ a).choose_spec.1 t

private lemma expGen_eq_of_forall {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) {a : A} {c : ℂ}
    (hc : ∀ t : ℝ, φ (NormedSpace.exp (t • a)) = NormedSpace.exp ((t : ℂ) * c)) :
    expGen hG hφ a = c :=
  ((exists_unique_exp_generator hG hφ a).choose_spec.2 c hc).symm

/-- Quadratic approximation `φ (1 + t • a) - exp (t * expGen a) = O(t ^ 2)` as `t → 0`. -/
private lemma isBigO_apply_one_add_smul_sub_exp {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    (fun t : ℝ ↦ φ (1 + t • a) - NormedSpace.exp ((t : ℂ) * expGen hG hφ a)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hquad := isBigO_exp_neg_smul_mul_one_add_sub_one a
  obtain ⟨C, hC_ev⟩ := hquad.bound
  have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖t • a‖ < 1 := by
    have htend : Tendsto (fun t : ℝ ↦ ‖t • a‖) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖t • a‖) :=
        (continuous_id.smul continuous_const).norm
      simpa using hcont.tendsto (0 : ℝ)
    exact htend.eventually (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      NormedSpace.exp ((-t) • a) * (1 + t • a) ∈ ball (1 : A) 1 := by
    have htend : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((-t) • a) * (1 + t • a) - 1‖)
        (𝓝 0) (𝓝 0) := by
      have hp2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      simpa using (hquad.trans_tendsto hp2).norm
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with t ht
    simpa [mem_ball, dist_eq_norm] using ht
  have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ‖NormedSpace.exp ((t : ℂ) * expGen hG hφ a)‖ < 2 := by
    have htend : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((t : ℂ) * expGen hG hφ a)‖)
        (𝓝 0) (𝓝 1) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖NormedSpace.exp ((t : ℂ) * expGen hG hφ a)‖) :=
        (NormedSpace.exp_continuous.comp
          (Complex.continuous_ofReal.mul continuous_const)).norm
      simpa using hcont.tendsto (0 : ℝ)
    exact htend.eventually (gt_mem_nhds one_lt_two)
  rw [isBigO_iff]
  refine ⟨2 * C * ‖(1 : A)‖, ?_⟩
  filter_upwards [hC_ev, h1, h2, h3] with t hCt ht1 ht2 htexp
  let w : Aˣ := Units.oneSub (-(t • a)) (by simpa [norm_neg] using ht1)
  have hw_val : (w : A) = 1 + t • a := by simp [w, sub_neg_eq_add]
  have hexp_mem : NormedSpace.exp ((-t) • a) * (w : A) ∈
      Set.range (NormedSpace.exp : A → A) := by
    refine ⟨NormedSpace.log (NormedSpace.exp ((-t) • a) * (w : A)), ?_⟩
    rw [hw_val]
    exact NormedSpace.exp_log_of_mem_ball ht2
  obtain ⟨v, hvG, hv_eq⟩ := hG hexp_mem
  have hv_prod : expUnit ((-t) • a) * w = v := Units.ext (by
    rw [Units.val_mul, expUnit]
    exact hv_eq.symm)
  have hu_exp : expUnit ((-t) • a) ∈ G := expUnit_mem_of_range_exp_subset hG ((-t) • a)
  have hwG : w ∈ G := by
    have hw_eq : w = (expUnit ((-t) • a))⁻¹ * v := by
      rw [← hv_prod, inv_mul_cancel_left]
    rw [hw_eq]
    exact mul_mem (inv_mem hu_exp) hvG
  have hmul_φ : φ (v : A) =
      NormedSpace.exp (-((t : ℂ) * expGen hG hφ a)) * φ (1 + t • a) := by
    rw [← hv_prod, hφ.2 _ hu_exp _ hwG, expUnit, hw_val,
      apply_exp_smul_eq hG hφ a (-t)]
    push_cast
    rw [neg_mul]
  have hdiff_id : φ (1 + t • a) - NormedSpace.exp ((t : ℂ) * expGen hG hφ a) =
      NormedSpace.exp ((t : ℂ) * expGen hG hφ a) * (φ (v : A) - 1) := by
    rw [hmul_φ, mul_sub_one, ← mul_assoc, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul]
  have hv_bound : ‖φ (v : A) - 1‖ ≤ C * ‖t ^ 2‖ * ‖(1 : A)‖ := by
    calc
      ‖φ (v : A) - 1‖ ≤ ‖(v : A) - 1‖ * ‖(1 : A)‖ := hφ.norm_apply_sub_one_le hvG
      _ = ‖NormedSpace.exp ((-t) • a) * (1 + t • a) - 1‖ * ‖(1 : A)‖ := by
        rw [hv_eq, hw_val]
      _ ≤ (C * ‖t ^ 2‖) * ‖(1 : A)‖ :=
        mul_le_mul_of_nonneg_right hCt (norm_nonneg _)
  calc
    ‖φ (1 + t • a) - NormedSpace.exp ((t : ℂ) * expGen hG hφ a)‖
        = ‖NormedSpace.exp ((t : ℂ) * expGen hG hφ a)‖ * ‖φ (v : A) - 1‖ := by
      rw [hdiff_id, norm_mul]
    _ ≤ 2 * (C * ‖t ^ 2‖ * ‖(1 : A)‖) :=
      mul_le_mul htexp.le hv_bound (norm_nonneg _) zero_le_two
    _ = 2 * C * ‖(1 : A)‖ * ‖t ^ 2‖ := by ring

/-- First-order Taylor expansion `φ (1 + t • a) = 1 + t * expGen a + O(t ^ 2)` as `t → 0`. -/
private lemma isBigO_apply_one_add_smul_sub_linear {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    (fun t : ℝ ↦ φ (1 + t • a) - (1 + (t : ℂ) * expGen hG hφ a)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  have h1 := isBigO_apply_one_add_smul_sub_exp hG hφ a
  have h2 : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) * expGen hG hφ a) -
      (1 + (t : ℂ) * expGen hG hφ a)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    have htend_mul : Tendsto (fun t : ℝ ↦ (t : ℂ) * expGen hG hφ a) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) * expGen hG hφ a) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using hcont.tendsto (0 : ℝ)
    have hquad := (NormedSpace.isBigO_exp_sub_quadratic ℂ (A := ℂ)).comp_tendsto htend_mul
    have hcube : (fun t : ℝ ↦ ‖(t : ℂ) * expGen hG hφ a‖ ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
      have hnorm : (fun t : ℝ ↦ ‖(t : ℂ) * expGen hG hφ a‖ ^ 3) =
          fun t : ℝ ↦ (‖expGen hG hφ a‖ ^ 3 * |t|) * t ^ 2 := by
        ext t
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, pow_succ' _ 2, sq_abs]
        ring
      rw [hnorm]
      have hlim : Tendsto (fun t : ℝ ↦ ‖expGen hG hφ a‖ ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ ‖expGen hG hφ a‖ ^ 3 * |t|) :=
          continuous_const.mul continuous_abs
        simpa using hcont.tendsto (0 : ℝ)
      simpa using (hlim.isBigO_one ℝ).mul (isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0))
    have hsplit : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) * expGen hG hφ a) -
        (1 + (t : ℂ) * expGen hG hφ a)) =
        fun t : ℝ ↦ (NormedSpace.exp ((t : ℂ) * expGen hG hφ a) -
          (1 + (t : ℂ) * expGen hG hφ a + (2⁻¹ : ℂ) • ((t : ℂ) * expGen hG hφ a) ^ 2)) +
          (2⁻¹ : ℂ) • ((t : ℂ) * expGen hG hφ a) ^ 2 := by
      ext t
      abel
    rw [hsplit]
    refine (hquad.trans hcube).add ?_
    have hsq : (fun t : ℝ ↦ (2⁻¹ : ℂ) • ((t : ℂ) * expGen hG hφ a) ^ 2) =
        fun t : ℝ ↦ t ^ 2 • ((2⁻¹ : ℂ) * expGen hG hφ a ^ 2) := by
      ext t
      rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_pow]
      ring
    rw [hsq, isBigO_iff]
    refine ⟨‖(2⁻¹ : ℂ) * expGen hG hφ a ^ 2‖, Eventually.of_forall fun t ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hsum : (fun t : ℝ ↦ φ (1 + t • a) - (1 + (t : ℂ) * expGen hG hφ a)) =
      fun t : ℝ ↦ (φ (1 + t • a) - NormedSpace.exp ((t : ℂ) * expGen hG hφ a)) +
        (NormedSpace.exp ((t : ℂ) * expGen hG hφ a) - (1 + (t : ℂ) * expGen hG hφ a)) := by
    ext t
    abel
  rw [hsum]
  exact h1.add h2

/-- Derivative formula
`Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • a) - 1)) (𝓝[≠] 0) (𝓝 (expGen a))`. -/
private lemma tendsto_slope_apply_one_add_smul {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • a) - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (expGen hG hφ a)) := by
  have hlin : (fun t : ℝ ↦ φ (1 + t • a) - (1 + (t : ℂ) * expGen hG hφ a)) =O[𝓝[≠] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 :=
    (isBigO_apply_one_add_smul_sub_linear hG hφ a).mono nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := hlin.bound
  have hlim0 : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ C * |t|) := continuous_const.mul continuous_abs
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hdiff_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • a) - 1) - expGen hG hφ a)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
    filter_upwards [hC, self_mem_nhdsWithin] with t hCt ht0
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have heq : (t : ℂ)⁻¹ * (φ (1 + t • a) - 1) - expGen hG hφ a =
        (t : ℂ)⁻¹ * (φ (1 + t • a) - (1 + (t : ℂ) * expGen hG hφ a)) := by
      field_simp [ht_ne]
      ring
    rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc
      |t|⁻¹ * ‖φ (1 + t • a) - (1 + (t : ℂ) * expGen hG hφ a)‖
          ≤ |t|⁻¹ * (C * ‖t ^ 2‖) :=
        mul_le_mul_of_nonneg_left hCt (inv_nonneg.mpr (abs_nonneg t))
      _ = C * |t| := by
        rw [Real.norm_eq_abs, abs_pow, sq, ← mul_assoc, ← mul_assoc,
          mul_comm |t|⁻¹ C, mul_assoc C, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), mul_one]
  exact tendsto_sub_nhds_zero_iff.mp hdiff_lim

private lemma expGen_real_smul {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (r : ℝ) (a : A) :
    expGen hG hφ (r • a) = (r : ℂ) * expGen hG hφ a := by
  refine expGen_eq_of_forall hG hφ fun t ↦ ?_
  rw [smul_smul, apply_exp_smul_eq hG hφ a (t * r), Complex.ofReal_mul, mul_assoc]

private lemma expGen_one {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) :
    expGen hG hφ 1 = 1 := by
  refine expGen_eq_of_forall hG hφ fun t ↦ ?_
  rw [NormedSpace.exp_real_smul_one, mul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  have hsp : φ (Real.exp t • (1 : A)) ∈ spectrum ℂ (Real.exp t • (1 : A)) := by
    simpa [expUnit] using hφ.1 (expUnit (t • (1 : A))) (expUnit_mem_of_range_exp_subset hG _)
  rw [spectrum.mem_iff] at hsp
  by_contra hne
  have hu : IsUnit (φ (Real.exp t • (1 : A)) - (Real.exp t : ℂ)) :=
    IsUnit.mk0 _ (sub_ne_zero.mpr hne)
  have hmap : algebraMap ℂ A (φ (Real.exp t • (1 : A)) - (Real.exp t : ℂ)) =
      algebraMap ℂ A (φ (Real.exp t • (1 : A))) - Real.exp t • (1 : A) := by
    simp only [map_sub, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  exact hsp (hmap ▸ hu.map (algebraMap ℂ A))

private lemma expGen_complex_I_smul_one {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) :
    expGen hG hφ (Complex.I • (1 : A)) = Complex.I := by
  refine expGen_eq_of_forall hG hφ fun t ↦ ?_
  have hexp_id : NormedSpace.exp (t • (Complex.I • (1 : A))) =
      NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A) := by
    rw [← Complex.coe_smul, smul_smul, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one]
  rw [hexp_id]
  have hsp : φ (NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A)) ∈
      spectrum ℂ (NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A)) := by
    have hmem := hφ.1 (expUnit (t • (Complex.I • (1 : A))))
      (expUnit_mem_of_range_exp_subset hG _)
    simpa [expUnit, hexp_id] using hmem
  rw [spectrum.mem_iff] at hsp
  by_contra hne
  have hu : IsUnit (φ (NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A)) -
      NormedSpace.exp ((t : ℂ) * Complex.I)) := IsUnit.mk0 _ (sub_ne_zero.mpr hne)
  have hmap : algebraMap ℂ A (φ (NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A)) -
      NormedSpace.exp ((t : ℂ) * Complex.I)) =
      algebraMap ℂ A (φ (NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A))) -
        NormedSpace.exp ((t : ℂ) * Complex.I) • (1 : A) := by
    simp only [map_sub, Algebra.algebraMap_eq_smul_one]
  exact hsp (hmap ▸ hu.map (algebraMap ℂ A))

omit [CompleteSpace A] in
private lemma one_le_norm_one_of_isMultiplicativeSpectralOn {G : Subgroup Aˣ} {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectralOn G φ) : 1 ≤ ‖(1 : A)‖ := by
  have h1ne : (1 : A) ≠ 0 := by
    intro h10
    have h1 := hφ.1 1 (one_mem G)
    rw [Units.val_one, h10, spectrum.mem_iff, sub_zero] at h1
    have h0_unit : IsUnit (algebraMap ℂ A (φ 0)) := by
      rw [Algebra.algebraMap_eq_smul_one, h10, smul_zero]
      exact ⟨⟨0, 0, by simp [h10], by simp [h10]⟩, rfl⟩
    exact h1 h0_unit
  calc
    (1 : ℝ) = ‖(1 : A)‖ * ‖(1 : A)‖⁻¹ :=
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1ne)).symm
    _ ≤ ‖(1 : A) * (1 : A)‖ * ‖(1 : A)‖⁻¹ := by rw [mul_one]
    _ ≤ (‖(1 : A)‖ * ‖(1 : A)‖) * ‖(1 : A)‖⁻¹ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖(1 : A)‖ := by
      rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1ne), mul_one]

/-- Additivity `expGen (a + b) = expGen a + expGen b` for all `a, b : A`. -/
private lemma expGen_add {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a b : A) :
    expGen hG hφ (a + b) = expGen hG hφ a + expGen hG hφ b := by
  have h1_ge1 : 1 ≤ ‖(1 : A)‖ := one_le_norm_one_of_isMultiplicativeSpectralOn hφ
  have ha_ev := eventually_one_add_smul_mem_coe_subgroup hG a
  have hb_ev := eventually_one_add_smul_mem_coe_subgroup hG b
  have hab_ev := eventually_one_add_smul_mem_coe_subgroup hG (a + b)
  have hnorm_ab : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖t • (a + b)‖ < 2⁻¹ := by
    have htend : Tendsto (fun t : ℝ ↦ ‖t • (a + b)‖) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖t • (a + b)‖) :=
        (continuous_id.smul continuous_const).norm
      simpa using hcont.tendsto (0 : ℝ)
    exact htend.eventually (gt_mem_nhds (by norm_num))
  have hdiff_o : (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • (a + b)) - φ (1 + t • a) * φ (1 + t • b)))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
    rw [isBigO_iff]
    refine ⟨4 * ‖a * b‖ * ‖(1 : A)‖ ^ 3, ?_⟩
    filter_upwards [ha_ev, hb_ev, hab_ev, hnorm_ab] with t
      ⟨ua, huaG, hua⟩ ⟨ub, hubG, hub⟩ ⟨uab, huabG, huab⟩ hnt
    have hab_prod : ((ua * ub : Aˣ) : A) = (1 + t • a) * (1 + t • b) := by
      rw [Units.val_mul, hua, hub]
    have hφ_prod : φ ((1 + t • a) * (1 + t • b)) = φ (1 + t • a) * φ (1 + t • b) := by
      rw [← hab_prod, hφ.2 ua huaG ub hubG, hua, hub]
    have huab_inv_mul_mem : uab⁻¹ * (ua * ub) ∈ G :=
      mul_mem (inv_mem huabG) (mul_mem huaG hubG)
    have hnorm_uab_inv : ‖((uab⁻¹ : Aˣ) : A)‖ ≤ 2 * ‖(1 : A)‖ := by
      have hid1 : ((uab⁻¹ : Aˣ) : A) * (1 + t • (a + b)) = 1 := by
        rw [← huab, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hid2 : ((uab⁻¹ : Aˣ) : A) = 1 - ((uab⁻¹ : Aˣ) : A) * (t • (a + b)) := by
        rw [mul_add, mul_one] at hid1
        exact eq_sub_of_add_eq hid1
      have hle1 : ‖((uab⁻¹ : Aˣ) : A)‖ ≤
          ‖(1 : A)‖ + ‖((uab⁻¹ : Aˣ) : A)‖ * ‖t • (a + b)‖ := by
        calc
          ‖((uab⁻¹ : Aˣ) : A)‖ = ‖1 - ((uab⁻¹ : Aˣ) : A) * (t • (a + b))‖ := by
            conv_lhs => rw [hid2]
          _ ≤ ‖(1 : A)‖ + ‖((uab⁻¹ : Aˣ) : A) * (t • (a + b))‖ := norm_sub_le _ _
          _ ≤ ‖(1 : A)‖ + ‖((uab⁻¹ : Aˣ) : A)‖ * ‖t • (a + b)‖ := by
            gcongr
            exact norm_mul_le _ _
      have hle2 : ‖((uab⁻¹ : Aˣ) : A)‖ * ‖t • (a + b)‖ ≤ ‖((uab⁻¹ : Aˣ) : A)‖ * 2⁻¹ :=
        mul_le_mul_of_nonneg_left hnt.le (norm_nonneg _)
      linarith
    have hφ_uab_le : ‖φ (uab : A)‖ ≤ 2 * ‖(1 : A)‖ := by
      have hb1 := hφ.norm_apply_sub_one_le huabG
      have htri : ‖φ (uab : A)‖ ≤ ‖φ (uab : A) - 1‖ + 1 := by
        simpa using norm_add_le (φ (uab : A) - 1) (1 : ℂ)
      have hsub_le : ‖(uab : A) - 1‖ * ‖(1 : A)‖ ≤ 2⁻¹ * ‖(1 : A)‖ := by
        rw [huab, add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right hnt.le (norm_nonneg _)
      linarith
    have hdiff_alg : φ (1 + t • (a + b)) - φ (1 + t • a) * φ (1 + t • b) =
        φ (uab : A) * (1 - φ ((uab⁻¹ * (ua * ub) : Aˣ) : A)) := by
      have hid_u : uab * (uab⁻¹ * (ua * ub)) = ua * ub := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      have hmul_φ : φ ((ua * ub : Aˣ) : A) =
          φ (uab : A) * φ ((uab⁻¹ * (ua * ub) : Aˣ) : A) := by
        conv_lhs => rw [← hid_u]
        exact hφ.2 uab huabG (uab⁻¹ * (ua * ub)) huab_inv_mul_mem
      rw [← hφ_prod, ← hab_prod, hmul_φ, ← huab]
      ring
    have hunit_diff : (((uab⁻¹ * (ua * ub) : Aˣ) : A) - 1) =
        ((uab⁻¹ : Aˣ) : A) * (t ^ 2 • (a * b)) := by
      rw [Units.val_mul, hab_prod]
      have halg : (1 + t • a) * (1 + t • b) = (uab : A) + t ^ 2 • (a * b) := by
        rw [huab, one_add_mul, mul_one_add, smul_add, smul_mul_smul_comm, ← sq]
        abel
      rw [halg, mul_add, ← Units.val_mul, inv_mul_cancel, Units.val_one, add_sub_cancel_left]
    have hφ_err : ‖1 - φ ((uab⁻¹ * (ua * ub) : Aˣ) : A)‖ ≤
        2 * ‖(1 : A)‖ ^ 2 * ‖a * b‖ * t ^ 2 := by
      rw [norm_sub_rev]
      calc
        ‖φ ((uab⁻¹ * (ua * ub) : Aˣ) : A) - 1‖
            ≤ ‖((uab⁻¹ * (ua * ub) : Aˣ) : A) - 1‖ * ‖(1 : A)‖ :=
          hφ.norm_apply_sub_one_le huab_inv_mul_mem
        _ = ‖((uab⁻¹ : Aˣ) : A) * (t ^ 2 • (a * b))‖ * ‖(1 : A)‖ := by rw [hunit_diff]
        _ ≤ (‖((uab⁻¹ : Aˣ) : A)‖ * ‖t ^ 2 • (a * b)‖) * ‖(1 : A)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (2 * ‖(1 : A)‖ * (t ^ 2 * ‖a * b‖)) * ‖(1 : A)‖ := by
          have hsm : ‖t ^ 2 • (a * b)‖ = t ^ 2 * ‖a * b‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
          rw [hsm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_uab_inv (mul_nonneg (sq_nonneg t) (norm_nonneg _)))
            (norm_nonneg _)
        _ = 2 * ‖(1 : A)‖ ^ 2 * ‖a * b‖ * t ^ 2 := by ring
    by_cases ht0 : t = 0
    · subst ht0
      simp [hφ.apply_one]
    · have hnorm_t : ‖(t : ℂ)⁻¹‖ = |t|⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      rw [hdiff_alg, norm_mul, norm_mul, hnorm_t, Real.norm_eq_abs]
      calc
        |t|⁻¹ * (‖φ (uab : A)‖ * ‖1 - φ ((uab⁻¹ * (ua * ub) : Aˣ) : A)‖)
            ≤ |t|⁻¹ * ((2 * ‖(1 : A)‖) * (2 * ‖(1 : A)‖ ^ 2 * ‖a * b‖ * t ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg t))
          exact mul_le_mul hφ_uab_le hφ_err (norm_nonneg _) (by positivity)
        _ = 4 * ‖a * b‖ * ‖(1 : A)‖ ^ 3 * |t| := by
          have habs_t : |t| = t ∨ |t| = -t := abs_cases t |>.imp (fun h ↦ h.1) (fun h ↦ h.1)
          rcases habs_t with hpos | hneg
          · rw [hpos, mul_comm t⁻¹]
            field_simp [ht0]
            ring
          · rw [hneg]
            have hne : -t ≠ 0 := neg_ne_zero.mpr ht0
            field_simp [hne]
            ring
  have hdiff_lim : Tendsto
      (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • (a + b)) - φ (1 + t • a) * φ (1 + t • b)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (hdiff_o.mono nhdsWithin_le_nhds).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hb_lim : Tendsto (fun t : ℝ ↦ φ (1 + t • b)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hlinb : (fun t : ℝ ↦ φ (1 + t • b) - (1 + (t : ℂ) * expGen hG hφ b)) =O[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ t ^ 2 :=
      (isBigO_apply_one_add_smul_sub_linear hG hφ b).mono nhdsWithin_le_nhds
    have h0b : Tendsto (fun t : ℝ ↦ φ (1 + t • b) - (1 + (t : ℂ) * expGen hG hφ b))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hp2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_pow 2
        simpa using (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      exact hlinb.trans_tendsto hp2
    have h1b : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ) * expGen hG hφ b)
        (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun t : ℝ ↦ 1 + (t : ℂ) * expGen hG hφ b) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0b.add h1b
  have hprod_slope : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • a) * φ (1 + t • b) - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (expGen hG hφ a + expGen hG hφ b)) := by
    have hid_slope : (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • a) * φ (1 + t • b) - 1)) =
        fun t : ℝ ↦ ((t : ℂ)⁻¹ * (φ (1 + t • a) - 1)) * φ (1 + t • b) +
          (t : ℂ)⁻¹ * (φ (1 + t • b) - 1) := by
      ext t
      ring
    rw [hid_slope]
    simpa using ((tendsto_slope_apply_one_add_smul hG hφ a).mul hb_lim).add
      (tendsto_slope_apply_one_add_smul hG hφ b)
  have hsum_slope : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • (a + b)) - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (expGen hG hφ a + expGen hG hφ b)) := by
    have hid2 : (fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • (a + b)) - 1)) =
        fun t : ℝ ↦ (t : ℂ)⁻¹ * (φ (1 + t • (a + b)) - φ (1 + t • a) * φ (1 + t • b)) +
          (t : ℂ)⁻¹ * (φ (1 + t • a) * φ (1 + t • b) - 1) := by
      ext t
      ring
    rw [hid2]
    simpa using hdiff_lim.add hprod_slope
  exact tendsto_nhds_unique (tendsto_slope_apply_one_add_smul hG hφ (a + b)) hsum_slope

/-- For every `a : A`, the exponential generator `expGen a` belongs to `spectrum ℂ a`. -/
private lemma expGen_mem_spectrum {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    expGen hG hφ a ∈ spectrum ℂ a := by
  have ha_ev := eventually_one_add_smul_mem_coe_subgroup hG a
  have ht_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (1 : ℝ))))
  have hseq_lim : Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℂ)) * (φ (1 + ((n + 1 : ℝ))⁻¹ • a) - 1))
      atTop (𝓝 (expGen hG hφ a)) := by
    have hcomp := (tendsto_slope_apply_one_add_smul hG hφ a).comp ht_tend
    refine hcomp.congr fun n ↦ ?_
    simp [Function.comp_apply]
  have hseq_mem : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℂ)) * (φ (1 + ((n + 1 : ℝ))⁻¹ • a) - 1) ∈ spectrum ℂ a := by
    filter_upwards [ht_tend.eventually (ha_ev.filter_mono nhdsWithin_le_nhds)] with n ⟨u, huG, hu⟩
    have hsp : φ (1 + ((n + 1 : ℝ))⁻¹ • a) ∈ spectrum ℂ (1 + ((n + 1 : ℝ))⁻¹ • a) := by
      simpa [hu] using hφ.1 u huG
    rw [spectrum.mem_iff] at hsp ⊢
    intro hunit
    apply hsp
    have hc_ne : ((n + 1 : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n))
    have hscaled : IsUnit (((n + 1 : ℂ))⁻¹ •
        (algebraMap ℂ A (((n + 1 : ℂ)) * (φ (1 + ((n + 1 : ℝ))⁻¹ • a) - 1)) - a)) := by
      rw [Algebra.smul_def]
      exact ((IsUnit.mk0 _ hc_ne).map (algebraMap ℂ A)).mul hunit
    convert hscaled using 1
    rw [smul_sub, map_mul, map_sub, map_one, ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero n) : (n : ℂ) + 1 ≠ 0), one_smul]
    have hcast : ((n : ℂ) + 1)⁻¹ • a = ((n : ℝ) + 1)⁻¹ • a := by
      rw [← Complex.coe_smul]
      push_cast
      rfl
    rw [hcast]
    abel_nf
  exact (spectrum.isClosed ℂ a).mem_of_tendsto hseq_lim hseq_mem

/-- Complex homogeneity `expGen (Complex.I • a) = Complex.I * expGen a` for all `a : A`. -/
private lemma expGen_complex_I_smul {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    expGen hG hφ (Complex.I • a) = Complex.I * expGen hG hφ a := by
  let f : A → ℂ := expGen hG hφ
  have hf_add (x y : A) : f (x + y) = f x + f y := expGen_add hG hφ x y
  have hf_rsmul (r : ℝ) (x : A) : f (r • x) = (r : ℂ) * f x := expGen_real_smul hG hφ r x
  have hf_one : f 1 = 1 := expGen_one hG hφ
  have hf_I1 : f (Complex.I • (1 : A)) = Complex.I := expGen_complex_I_smul_one hG hφ
  have hf_spec (x : A) : f x ∈ spectrum ℂ x := expGen_mem_spectrum hG hφ x
  have hf_I_I (x : A) : f (Complex.I • (Complex.I • x)) = -f x := by
    have hneg : Complex.I • (Complex.I • x) = (-1 : ℝ) • x := by
      rw [smul_smul, Complex.I_mul_I]
      norm_num
    rw [hneg, hf_rsmul]
    norm_num
  have hdecomp_z (z : ℂ) (x : A) : z • x = z.re • x + z.im • (Complex.I • x) := by
    conv_lhs => rw [← Complex.re_add_im z, add_smul]
    rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  have hdecomp_Iz (z : ℂ) (x : A) :
      Complex.I • (z • x) = (-z.im) • x + z.re • (Complex.I • x) := by
    rw [hdecomp_z z x, smul_add, smul_comm Complex.I z.re x,
      smul_comm Complex.I z.im (Complex.I • x), neg_smul]
    have hII : Complex.I • (Complex.I • x) = -x := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hII, smul_neg, add_comm]
  have hf_zsmul_1 (z : ℂ) (x : A) :
      f (z • x) - Complex.I * f (Complex.I • (z • x)) =
        z * (f x - Complex.I * f (Complex.I • x)) := by
    rw [hdecomp_Iz z x, hdecomp_z z x, hf_add, hf_add, hf_rsmul, hf_rsmul, hf_rsmul, hf_rsmul]
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hf_zsmul_2 (z : ℂ) (x : A) :
      star (f (z • x)) - Complex.I * star (f (Complex.I • (z • x))) =
        z * (star (f x) - Complex.I * star (f (Complex.I • x))) := by
    rw [hdecomp_Iz z x, hdecomp_z z x, hf_add, hf_add, hf_rsmul, hf_rsmul, hf_rsmul, hf_rsmul]
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  let χ₁ : A →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (2 : ℂ)⁻¹ * (f x - Complex.I * f (Complex.I • x))
      map_add' := fun x y ↦ by rw [smul_add, hf_add, hf_add]; ring
      map_smul' := fun z x ↦ by simp only [RingHom.id_apply, smul_eq_mul, hf_zsmul_1]; ring }
  let χ₂ : A →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (2 : ℂ)⁻¹ * (star (f x) - Complex.I * star (f (Complex.I • x)))
      map_add' := fun x y ↦ by rw [smul_add, hf_add, hf_add, star_add, star_add]; ring
      map_smul' := fun z x ↦ by simp only [RingHom.id_apply, smul_eq_mul, hf_zsmul_2]; ring }
  have hχ₁_one : χ₁ 1 = 1 := by
    simp only [χ₁, LinearMap.coe_mk, AddHom.coe_mk, hf_one, hf_I1, Complex.I_mul_I]
    norm_num
  have hχ₂_one : χ₂ 1 = 0 := by
    simp only [χ₂, LinearMap.coe_mk, AddHom.coe_mk, hf_one, hf_I1, Complex.star_def, map_one,
      Complex.conj_I, mul_neg, Complex.I_mul_I]
    norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hf_decomp (x : A) : f x = χ₁ x + star (χ₂ x) := by
    simp only [χ₁, χ₂, LinearMap.coe_mk, AddHom.coe_mk, star_mul, star_sub, star_star]
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofNat, Complex.conj_I]
    ring
  have hgkz_circle (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x y : A) :
      (χ₁ + ζ • χ₂) (x * y) = (χ₁ + ζ • χ₂) x * (χ₁ + ζ • χ₂) y := by
    refine LinearMap.gleason_kahane_zelazko ?_ ?_ x y
    · simp [hχ₁_one, hχ₂_one]
    · intro u hu hzero
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
      have heq : χ₁ u = -(ζ * χ₂ u) := eq_neg_of_add_eq_zero_left hzero
      have hnorm_eq : ‖χ₁ u‖ = ‖χ₂ u‖ := by
        rw [heq, norm_neg, norm_mul, hζ, one_mul]
      obtain ⟨c, hc_ne, hc_eq⟩ : ∃ c : ℂ, c ≠ 0 ∧ c * χ₁ u + star c * star (χ₂ u) = 0 := by
        by_cases h10 : χ₁ u = 0
        · have h20 : χ₂ u = 0 := norm_eq_zero.mp (by rw [← hnorm_eq, h10, norm_zero])
          exact ⟨1, one_ne_zero, by simp [h10, h20]⟩
        · let w : ℂ := -star (χ₂ u) / χ₁ u
          have hw_norm : ‖w‖ = 1 := by
            simp only [w, norm_div, norm_neg, Complex.star_def, Complex.norm_conj]
            rw [hnorm_eq]
            exact div_self (fun h20 ↦ h10 (norm_eq_zero.mp (hnorm_eq.trans h20)))
          have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
          let c : ℂ := Complex.exp (Complex.log w / 2)
          have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
          have hc_norm : ‖c‖ = 1 := by
            simp only [c, Complex.norm_exp, Complex.div_ofNat_re, Complex.log_re, hw_norm,
              Real.log_one, zero_div, Real.exp_zero]
          have hc_star : star c = c⁻¹ := by
            rw [Complex.star_def]
            refine eq_inv_of_mul_eq_one_left ?_
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
            norm_num
          have hc_sq : c ^ 2 = w := by
            simp only [c, ← Complex.exp_natCast_mul]
            push_cast
            rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hw_ne]
          refine ⟨c, hc_ne, ?_⟩
          rw [hc_star, inv_mul_eq_div, add_eq_zero_iff_eq_neg]
          apply mul_left_cancel₀ hc_ne
          rw [← mul_assoc, ← sq, hc_sq, mul_neg, mul_div_cancel₀ _ hc_ne]
          simp only [w]
          rw [div_mul_cancel₀ _ h10]
      have h0_cu : f (c • u) = 0 := by
        simp only [hf_decomp, map_smul, smul_eq_mul, star_mul]
        rw [mul_comm (star (χ₂ u)) (star c)]
        exact hc_eq
      have hspec_cu := hf_spec (c • u)
      rw [h0_cu, spectrum.mem_iff, map_zero, zero_sub] at hspec_cu
      have hcu : IsUnit (c • u) := by
        rw [Algebra.smul_def]
        exact ((IsUnit.mk0 c hc_ne).map (algebraMap ℂ A)).mul hu
      exact hspec_cu hcu.neg
  have hm1 := hgkz_circle 1 (by simp) a a
  have hmn1 := hgkz_circle (-1) (by simp) a a
  have hmI := hgkz_circle Complex.I (by simp) a a
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, one_mul, neg_one_mul]
    at hm1 hmn1 hmI
  have hχ₂_zero : χ₂ a = 0 := by
    have h2 : χ₂ (a * a) = 2 * χ₁ a * χ₂ a := by
      linear_combination (2 : ℂ)⁻¹ * hm1 - (2 : ℂ)⁻¹ * hmn1
    have h3 : χ₁ (a * a) = χ₁ a ^ 2 + χ₂ a ^ 2 := by
      linear_combination (2 : ℂ)⁻¹ * hm1 + (2 : ℂ)⁻¹ * hmn1
    have h4 : χ₁ (a * a) + Complex.I * χ₂ (a * a) =
        χ₁ a ^ 2 + 2 * Complex.I * χ₁ a * χ₂ a - χ₂ a ^ 2 := by
      calc
        χ₁ (a * a) + Complex.I * χ₂ (a * a)
            = χ₁ a ^ 2 + 2 * Complex.I * χ₁ a * χ₂ a + Complex.I ^ 2 * χ₂ a ^ 2 := by
          linear_combination hmI
        _ = χ₁ a ^ 2 + 2 * Complex.I * χ₁ a * χ₂ a - χ₂ a ^ 2 := by
          rw [hI2]
          ring
    have h5 : (-2 : ℂ) * χ₂ a ^ 2 = 0 := by
      linear_combination h3 + Complex.I * h2 - h4
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h5).resolve_left (by norm_num))
  have hfa : f a = χ₁ a := by simp [hf_decomp, hχ₂_zero]
  have hfIa : f (Complex.I • a) = Complex.I * f a := by
    have h1 : f a = (2 : ℂ)⁻¹ * (f a - Complex.I * f (Complex.I • a)) := hfa
    have h2 : Complex.I * f (Complex.I • a) = -f a := by
      linear_combination 2 * h1
    calc
      f (Complex.I • a) = -(Complex.I * (Complex.I * f (Complex.I • a))) := by
        rw [← mul_assoc, ← sq, hI2]
        ring
      _ = -(Complex.I * (-f a)) := by rw [h2]
      _ = Complex.I * f a := by ring
  rw [show expGen hG hφ (Complex.I • a) = f (Complex.I • a) from rfl,
    show expGen hG hφ a = f a from rfl, hfIa]

private lemma expGen_smul {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (z : ℂ) (a : A) :
    expGen hG hφ (z • a) = z * expGen hG hφ a := by
  have hz : z • a = z.re • a + z.im • (Complex.I • a) := by
    conv_lhs => rw [← Complex.re_add_im z, add_smul]
    rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [hz, expGen_add, expGen_real_smul, expGen_real_smul, expGen_complex_I_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

private noncomputable def maoucheAlgHom {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) : A →ₐ[ℂ] ℂ :=
  let ψ₀ : A →ₗ[ℂ] ℂ :=
    { toFun := expGen hG hφ
      map_add' := expGen_add hG hφ
      map_smul' := fun z a ↦ by simpa using expGen_smul hG hφ z a }
  have h1 : ψ₀ 1 = 1 := expGen_one hG hφ
  have hunit : ∀ u : A, IsUnit u → ψ₀ u ≠ 0 := by
    intro u hu h0
    have hsp : ψ₀ u ∈ spectrum ℂ u := expGen_mem_spectrum hG hφ u
    rw [h0, spectrum.mem_iff, map_zero, zero_sub] at hsp
    exact hsp hu.neg
  AlgHom.ofLinearMap ψ₀ h1 (LinearMap.gleason_kahane_zelazko h1 hunit)

end BanachAlgebra

end Helpers

/-! ### 3. Maouche's Theorems -/

section MainTheorems

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Maouche's theorem (subgroup form)**: let `A` be a unital complex Banach algebra, let
`G : Subgroup Aˣ` satisfy `Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ))`, and let
`φ : A → ℂ` be multiplicative and spectral on `G`. Then there exists a unique unital algebra
character `ψ : A →ₐ[ℂ] ℂ` such that `ψ u = φ u` for every `u ∈ connectedComponent (1 : Aˣ)`. -/
theorem maouche_exists_algHom_on_subgroup {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) :
    ∃! ψ : A →ₐ[ℂ] ℂ, ∀ u ∈ connectedComponent (1 : Aˣ), ψ u = φ u := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let ψ : A →ₐ[ℂ] ℂ := maoucheAlgHom hG hφ
  have hψ_exp (a : A) : ψ (NormedSpace.exp a) = φ (NormedSpace.exp a) := by
    rw [NormedSpace.map_exp ψ (map_continuous ψ) a]
    have h1 := apply_exp_smul_eq hG hφ a 1
    simpa [ψ, maoucheAlgHom] using h1.symm
  refine ⟨ψ, ?_, ?_⟩
  · let H0 : Subgroup Aˣ :=
      { carrier := {u : Aˣ | u ∈ G ∧ ψ u = φ u}
        one_mem' := ⟨one_mem G, by rw [Units.val_one, map_one, hφ.apply_one]⟩
        mul_mem' := by
          rintro u v ⟨huG, hu⟩ ⟨hvG, hv⟩
          exact ⟨mul_mem huG hvG, by
            rw [Units.val_mul, map_mul, hu, hv, ← hφ.2 u huG v hvG, Units.val_mul]⟩
        inv_mem' := by
          rintro u ⟨huG, hu⟩
          refine ⟨inv_mem huG, ?_⟩
          have hmul : ψ (u⁻¹ : Aˣ) * ψ u = 1 := by
            rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
          rw [eq_inv_of_mul_eq_one_left hmul, hu, ← hφ.apply_inv huG] }
    have hH0_open : IsOpen (H0 : Set Aˣ) := by
      refine Subgroup.isOpen_of_mem_nhds H0 (g := 1) ?_
      have hball_open : IsOpen {u : Aˣ | (u : A) ∈ ball (1 : A) 1} :=
        isOpen_ball.preimage Units.continuous_val
      have hball_mem : (1 : Aˣ) ∈ {u : Aˣ | (u : A) ∈ ball (1 : A) 1} := by
        simp
      refine Filter.mem_of_superset (hball_open.mem_nhds hball_mem) fun u hu ↦ ?_
      have hexp : NormedSpace.exp (NormedSpace.log (u : A)) = (u : A) :=
        NormedSpace.exp_log_of_mem_ball hu
      obtain ⟨v, hvG, hv_eq⟩ := hG ⟨NormedSpace.log (u : A), hexp⟩
      have huv : u = v := Units.ext hv_eq.symm
      exact ⟨huv ▸ hvG, by rw [← hexp, hψ_exp]⟩
    let H : OpenSubgroup Aˣ := ⟨H0, hH0_open⟩
    have hsub : connectedComponent (1 : Aˣ) ⊆ (H : Set Aˣ) :=
      H.isClopen.connectedComponent_subset
        ⟨one_mem G, by rw [Units.val_one, map_one, hφ.apply_one]⟩
    intro u hu
    exact (hsub hu).2
  · intro ψ' hψ'
    ext a
    have heq_t (t : ℝ) :
        NormedSpace.exp ((t : ℂ) * ψ' a) = NormedSpace.exp ((t : ℂ) * ψ a) := by
      have hu_conn : expUnit (t • a) ∈ connectedComponent (1 : Aˣ) :=
        expUnit_mem_connectedComponent_one (t • a)
      have h1 := hψ' (expUnit (t • a)) hu_conn
      have h2 : ψ (expUnit (t • a)) = φ (expUnit (t • a)) := by
        simpa [expUnit] using hψ_exp (t • a)
      have hval : ψ' (NormedSpace.exp (t • a)) = ψ (NormedSpace.exp (t • a)) :=
        h1.trans h2.symm
      rw [NormedSpace.map_exp ψ' (map_continuous ψ') (t • a),
        NormedSpace.map_exp ψ (map_continuous ψ) (t • a),
        ← Complex.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hval
      exact hval
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) * ψ a))
        (ψ' a * NormedSpace.exp ((0 : ℂ) * ψ' a)) 0 :=
      (hasDerivAt_cexp_ofReal_mul (ψ' a) 0).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (heq_t t).symm)
    have hd2 := hasDerivAt_cexp_ofReal_mul (ψ a) 0
    simpa using hd1.unique hd2

/-- On exponential elements `NormedSpace.exp a`, a multiplicative spectral function on a subgroup
containing `Set.range exp` satisfies `φ (NormedSpace.exp a) = NormedSpace.exp (ψ a)` for the
unique Maouche character `ψ`. -/
theorem IsMultiplicativeSpectralOn.apply_exp_eq {G : Subgroup Aˣ}
    (hG : Set.range (NormedSpace.exp : A → A) ⊆ ((↑) '' (G : Set Aˣ)))
    {φ : A → ℂ} (hφ : IsMultiplicativeSpectralOn G φ) (a : A) :
    φ (NormedSpace.exp a) =
      NormedSpace.exp ((maouche_exists_algHom_on_subgroup hG hφ).choose a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  set ψ := (maouche_exists_algHom_on_subgroup hG hφ).choose
  have hψ := (maouche_exists_algHom_on_subgroup hG hφ).choose_spec.1
  have hu : expUnit a ∈ connectedComponent (1 : Aˣ) := expUnit_mem_connectedComponent_one a
  have hval : ψ (NormedSpace.exp a) = φ (NormedSpace.exp a) := hψ (expUnit a) hu
  rw [← hval, NormedSpace.map_exp ψ (map_continuous ψ) a]

/-- **Maouche's theorem**: every globally multiplicative spectral function `φ : A → ℂ` on a unital
complex Banach algebra `A` agrees on `connectedComponent (1 : Aˣ)` with a unique unital algebra
character `ψ : A →ₐ[ℂ] ℂ`. -/
theorem maouche_theorem {φ : A → ℂ} (hφ : IsMultiplicativeSpectral φ) :
    ∃! ψ : A →ₐ[ℂ] ℂ, ∀ u ∈ connectedComponent (1 : Aˣ), ψ u = φ u := by
  refine maouche_exists_algHom_on_subgroup (G := ⊤) ?_ hφ.isMultiplicativeSpectralOn_top
  rintro _ ⟨a, rfl⟩
  exact ⟨expUnit a, trivial, rfl⟩

/-- On exponential elements `NormedSpace.exp a`, every globally multiplicative spectral function
`φ : A → ℂ` satisfies `φ (NormedSpace.exp a) = NormedSpace.exp (ψ a)` for the unique Maouche
character `ψ`. -/
theorem IsMultiplicativeSpectral.apply_exp_eq {φ : A → ℂ}
    (hφ : IsMultiplicativeSpectral φ) (a : A) :
    φ (NormedSpace.exp a) = NormedSpace.exp ((maouche_theorem hφ).choose a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  set ψ := (maouche_theorem hφ).choose
  have hψ := (maouche_theorem hφ).choose_spec.1
  have hu : expUnit a ∈ connectedComponent (1 : Aˣ) := expUnit_mem_connectedComponent_one a
  have hval : ψ (NormedSpace.exp a) = φ (NormedSpace.exp a) := hψ (expUnit a) hu
  rw [← hval, NormedSpace.map_exp ψ (map_continuous ψ) a]

end MainTheorems

end NormedAlgebra

