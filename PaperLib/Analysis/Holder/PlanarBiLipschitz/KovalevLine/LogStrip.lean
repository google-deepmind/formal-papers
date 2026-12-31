/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Logarithmic sections and strip geometry

A continuous logarithm section has disjoint nonzero vertical translates; boundary limits
permit finite truncation.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Complex Filter Topology

namespace PaperLib.EuclideanSpace.KovalevLine

lemma vertical_periodic_mul_eq_zero
    {G : Set ℂ} (hG : InjOn Complex.exp G) {v : ℝ → ℝ} {x a t : ℝ}
    (hSupp : ∀ y, v y ≠ 0 → (x : ℂ) + (y : ℂ) * I ∈ G)
    {i j : ℕ} (hij : i ≠ j) :
    v (t + a + (i : ℝ) * (2 * Real.pi)) *
      v (t + a + (j : ℝ) * (2 * Real.pi)) = 0 := by
  by_contra! hne
  have hi := hSupp _ (left_ne_zero_of_mul hne)
  have hj := hSupp _ (right_ne_zero_of_mul hne)
  have hexp :
      Complex.exp ((x : ℂ) + ((t + a + (i : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) =
      Complex.exp ((x : ℂ) + ((t + a + (j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨(i : ℤ) - (j : ℤ), ?_⟩
    push_cast
    ring
  have heq := congrArg Complex.im (hG hi hj hexp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add] at heq
  have hprod : (i : ℝ) * (2 * Real.pi) = (j : ℝ) * (2 * Real.pi) := by linarith
  have hcast : (i : ℝ) = (j : ℝ) :=
    mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hprod
  exact hij (by exact_mod_cast hcast)

lemma exp_injOn_log_section_image {Ω : Set ℂ} {g : ℂ → ℂ}
    (hg : ∀ z ∈ Ω, Complex.exp (g z) = z) : InjOn Complex.exp (g '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [hg x hx, hg y hy] at h
  rw [h]

private lemma log_section_injOn {Ω : Set ℂ} {g : ℂ → ℂ}
    (hg : ∀ z ∈ Ω, Complex.exp (g z) = z) : InjOn g Ω := by
  intro x hx y hy h
  simpa only [hg x hx, hg y hy] using congrArg Complex.exp h

lemma log_section_image_open {Ω : Set ℂ} {g : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hgc : ContinuousOn g Ω)
    (hg : ∀ z ∈ Ω, Complex.exp (g z) = z) : IsOpen (g '' Ω) :=
  hΩ.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hgc (log_section_injOn hg) rfl

/-- A finite limit of the log section which exponentiates to an interior point
already belongs to the section. This removes any need to extend the logarithm
itself continuously to the full Jordan boundary. -/
private lemma log_section_mem_of_mem_closure_of_exp_mem
    {Ω : Set ℂ} {g : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hgc : ContinuousOn g Ω)
    (hg : ∀ z ∈ Ω, Complex.exp (g z) = z)
    {w : ℂ} (hw : w ∈ closure (g '' Ω)) (hew : Complex.exp w ∈ Ω) :
    w ∈ g '' Ω := by
  obtain ⟨wₙ, hwₙ, hlim⟩ := mem_closure_iff_seq_limit.mp hw
  have hComp (u : ℂ) (hu : u ∈ g '' Ω) : g (Complex.exp u) = u := by
    obtain ⟨z, hz, rfl⟩ := hu
    rw [hg z hz]
  have hExpLim : Tendsto (fun n ↦ Complex.exp (wₙ n)) atTop (𝓝 (Complex.exp w)) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hlim
  have hgAt := hgc.continuousAt (hΩ.mem_nhds hew)
  have hglim : Tendsto (fun n ↦ g (Complex.exp (wₙ n))) atTop
      (𝓝 (g (Complex.exp w))) := hgAt.tendsto.comp hExpLim
  have hequal : (fun n ↦ g (Complex.exp (wₙ n))) = wₙ :=
    funext fun n ↦ hComp _ (hwₙ n)
  rw [hequal] at hglim
  exact ⟨Complex.exp w, hew, tendsto_nhds_unique hglim hlim⟩

lemma log_section_frontier_exp_notMem
    {Ω : Set ℂ} {g : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hgc : ContinuousOn g Ω)
    (hg : ∀ z ∈ Ω, Complex.exp (g z) = z)
    {w : ℂ} (hw : w ∈ frontier (g '' Ω)) : Complex.exp w ∉ Ω := by
  intro h
  have hmem := log_section_mem_of_mem_closure_of_exp_mem hΩ hgc hg hw.1 h
  apply hw.2
  rw [(log_section_image_open hΩ hgc hg).interior_eq]
  exact hmem

end PaperLib.EuclideanSpace.KovalevLine
