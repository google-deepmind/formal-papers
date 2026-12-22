/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnnulusDistortion.Basic
public import TauCeti.Analysis.Complex.ContinuousLog.Basic

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Inner Hole Continua, Essential Subannuli, and Grötzsch Superadditivity

This module develops the topological and conformal-modulus structure of conformal annuli in `ℂ`:
Laurent-homotopy factorization of zero-free continuous maps on concentric annuli, compactness and
connectedness of the bounded inner complement `TauCeti.filledHull A \ A`, transport of inner-hole
continua across biholomorphisms of conformal disks, essential subannuli
(`Complex.IsEssentialSubannulus`), and Grötzsch's superadditivity and monotonicity theorems for
`Complex.ringModulus`.

## Main declarations

* `Complex.exists_int_zpow_mul_hasContinuousLogOn_openAnnulusAt`,
  `Complex.hasContinuousLogOn_openAnnulusAt_iff_sphere`,
  `Complex.IsConformalAnnulus.mem_filledHull_iff_not_hasContinuousLogOn`: Laurent-homotopy
  factorization and logarithmic characterization of `TauCeti.filledHull`.
* `Complex.IsConformalAnnulus.isCompact_filledHull_sdiff`,
  `Complex.IsConformalAnnulus.isConnected_filledHull_sdiff`,
  `Complex.IsConformalDisk.image_filledHull_sdiff`: inner-hole continuum topology and transport
  across conformal disks.
* `Complex.IsEssentialSubannulus`, `Complex.isEssentialSubannulus_iff_filledHull_sdiff_subset`,
  `Complex.isEssentialSubannulus_iff_inter_nonempty`,
  `Complex.isEssentialSubannulus_iff_forall_biholomorphic`: essential subannuli and their intrinsic
  planar and universal-chart characterizations.
* `Complex.sum_ringModulus_le`, `Complex.ringModulus_add_le`,
  `Complex.IsEssentialSubannulus.ringModulus_le`, `Complex.ringModulus_openAnnulusAt_add`,
  `Complex.ringModulus_ge_of_openAnnulusAt_subset`: Grötzsch's superadditivity and monotonicity of
  `Complex.ringModulus` and concentric collar modulus lower bounds.

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### 1. Laurent-Homotopy Factorization and Inner Hole Continuum -/

private lemma filledHull_filledHull {K : Set ℂ} (hK : IsBounded K) :
    TauCeti.filledHull (TauCeti.filledHull K) = TauCeti.filledHull K := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  refine TauCeti.filledHull_eq_self (TauCeti.isConnected_compl_filledHull hrank hK).isPreconnected
    fun hb ↦ NormedSpace.unbounded_univ ℝ ℂ ?_
  rw [← union_compl_self (TauCeti.filledHull K)]
  exact (TauCeti.isBounded_filledHull.mpr hK).union hb

private lemma hasContinuousLogOn_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Y → ℂ} {f : X → Y} {S : Set X} {T : Set Y}
    (hg : TauCeti.HasContinuousLogOn g T) (hf : ContinuousOn f S) (hm : MapsTo f S T) :
    TauCeti.HasContinuousLogOn (g ∘ f) S := by
  obtain ⟨L, hLc, hLeq⟩ := TauCeti.hasContinuousLogOn_iff.mp hg
  exact TauCeti.hasContinuousLogOn_iff.mpr ⟨L ∘ f, hLc.comp hf hm, fun x hx ↦ hLeq (f x) (hm hx)⟩

private lemma hasContinuousLogOn_comp_biholomorphic {f : ℂ → ℂ} {U V : Set ℂ} {g : ℂ → ℂ}
    (hf : IsBiholomorphicOn f U V) :
    TauCeti.HasContinuousLogOn (g ∘ f) U ↔ TauCeti.HasContinuousLogOn g V := by
  obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hf
  obtain ⟨hgd, hgbij, -⟩ := isBiholomorphicOn_iff.mp hf.symm
  exact ⟨fun h ↦ (hasContinuousLogOn_pullback h hgd.continuousOn hgbij.mapsTo).congr
      fun w hw ↦ congrArg g (hbij.surjOn.rightInvOn_invFunOn hw),
    fun h ↦ hasContinuousLogOn_pullback h hfd.continuousOn hbij.mapsTo⟩

private lemma hasContinuousLogOn_zpow {X : Type*} [TopologicalSpace X] {g : X → ℂ} {S : Set X}
    (hg : TauCeti.HasContinuousLogOn g S) (k : ℤ) :
    TauCeti.HasContinuousLogOn (fun x ↦ g x ^ k) S := by
  obtain ⟨L, hLc, hLeq⟩ := TauCeti.hasContinuousLogOn_iff.mp hg
  exact TauCeti.hasContinuousLogOn_iff.mpr
    ⟨fun x ↦ k * L x, continuousOn_const.mul hLc, fun x hx ↦ by rw [exp_intCast_mul, hLeq x hx]⟩

/-- **Laurent-Homotopy Factorization on Concentric Annuli**: for `0 < r₁ < r₂` and any continuous
zero-free map `f` on `openAnnulusAt 0 r₁ r₂`, there exists `k : ℤ` such that `z ↦ f z * z ^ (-k)`
admits a continuous logarithm on `openAnnulusAt 0 r₁ r₂`. -/
theorem exists_int_zpow_mul_hasContinuousLogOn_openAnnulusAt {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (openAnnulusAt 0 r₁ r₂))
    (hf_ne : ∀ z ∈ openAnnulusAt 0 r₁ r₂, f z ≠ 0) :
    ∃ k : ℤ, TauCeti.HasContinuousLogOn
      (fun z ↦ f z * z ^ (-k)) (openAnnulusAt 0 r₁ r₂) := by
  classical
  let S : Set ℂ := {w : ℂ | Real.log r₁ < w.re ∧ w.re < Real.log r₂}
  have hSo : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S := (convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap
  let w₀ : ℂ := ((Real.log ((r₁ + r₂) / 2) : ℝ) : ℂ)
  have hw₀ : w₀ ∈ S :=
    ⟨by simpa [w₀] using Real.log_lt_log hr₁ (by linarith),
      by simpa [w₀] using Real.log_lt_log (by linarith) (by linarith)⟩
  have hS_sc : IsSimplyConnected S := by
    have : ContractibleSpace S := hS_conv.contractibleSpace ⟨w₀, hw₀⟩
    exact inferInstanceAs (SimplyConnectedSpace S)
  have hS_maps : MapsTo exp S (openAnnulusAt 0 r₁ r₂) := fun w hw ↦ by
    rw [mem_openAnnulusAt, sub_zero, norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp hr₁).mp hw.1,
      (Real.lt_log_iff_exp_lt (hr₁.trans hr)).mp hw.2⟩
  obtain ⟨H, hHc, hHeq⟩ := exists_continuousOn_eqOn_exp_comp hS_sc hSo
    (hf_cont.comp continuous_exp.continuousOn hS_maps)
    (by rintro ⟨w, hwS, hw0⟩; exact hf_ne (exp w) (hS_maps hwS) hw0)
  let c : ℂ := 2 * π * I
  have hS_shift : ∀ w ∈ S, ∀ n : ℤ, w + n * c ∈ S := fun w hw n ↦ by
    have hre : (w + (n : ℂ) * c).re = w.re := by simp [c]
    exact ⟨hre ▸ hw.1, hre ▸ hw.2⟩
  have hexp_diff : ∀ w ∈ S, exp (H (w + c) - H w) = 1 := fun w hw ↦ by
    have h1 : exp (H (w + c)) = f (exp (w + c)) := by simpa using hHeq (hS_shift w hw 1)
    have h2 : exp (H w) = f (exp w) := hHeq hw
    rw [exp_sub, h1, h2, exp_add, show exp c = 1 from exp_two_pi_mul_I, mul_one,
      div_self (hf_ne _ (hS_maps hw))]
  obtain ⟨k, hk0⟩ := exp_eq_one_iff.mp (hexp_diff w₀ hw₀)
  have hdiff_const : ∀ w ∈ S, H (w + c) - H w = k * c := fun w hw ↦ by
    have hcont_d : ContinuousOn (fun z ↦ H (z + c) - H z) S :=
      (hHc.comp (continuous_id.add continuous_const).continuousOn
        (fun z hz ↦ by simpa using hS_shift z hz 1)).sub hHc
    exact (TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
      (hS_conv.isPreconnected.image _ hcont_d)
      (by rintro _ ⟨z, hz, rfl⟩; exact hexp_diff z hz) ⟨w, hw, rfl⟩ ⟨w₀, hw₀, rfl⟩).trans hk0
  let G : ℂ → ℂ := fun w ↦ H w - k * w
  have hGc : ContinuousOn G S := hHc.sub (continuousOn_const.mul continuousOn_id)
  have hG_step : ∀ w ∈ S, G (w + c) = G w := fun w hw ↦ by
    dsimp [G]; linear_combination hdiff_const w hw
  have hG_per : ∀ (n : ℤ), ∀ w ∈ S, G (w + n * c) = G w := fun n ↦ by
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ m ih =>
      intro w hw
      have hws : w + ((m : ℤ) : ℂ) * c ∈ S := hS_shift w hw m
      have hadd : w + ((m + 1 : ℤ) : ℂ) * c = (w + ((m : ℤ) : ℂ) * c) + c := by push_cast; ring
      rw [hadd, hG_step _ hws, ih w hw]
    | pred m ih =>
      intro w hw
      have hws : w + ((-m - 1 : ℤ) : ℂ) * c ∈ S := hS_shift w hw (-m - 1)
      have hadd : (w + ((-m - 1 : ℤ) : ℂ) * c) + c = w + ((-m : ℤ) : ℂ) * c := by push_cast; ring
      rw [← hG_step _ hws, hadd, ih w hw]
  have hG_exp : ∀ w ∈ S, exp (G w) = f (exp w) * (exp w) ^ (-k) := fun w hw ↦ by
    have h2 : exp (H w) = f (exp w) := hHeq hw
    dsimp [G]; rw [exp_sub, h2, div_eq_mul_inv, ← exp_neg,
      show -(k * w) = (-k : ℤ) * w by push_cast; ring, exp_intCast_mul]
  let U₁ : Set ℂ := openAnnulusAt 0 r₁ r₂ ∩ slitPlane
  let U₂ : Set ℂ := openAnnulusAt 0 r₁ r₂ ∩ {z | -z ∈ slitPlane}
  have hU₁o : IsOpen U₁ := (isOpen_openAnnulusAt 0 r₁ r₂).inter isOpen_slitPlane
  have hU₂o : IsOpen U₂ :=
    (isOpen_openAnnulusAt 0 r₁ r₂).inter (isOpen_slitPlane.preimage continuous_neg)
  have hcov : openAnnulusAt 0 r₁ r₂ = U₁ ∪ U₂ := by
    ext z; refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases h1 : z ∈ slitPlane
    · exact Or.inl ⟨hz, h1⟩
    · refine Or.inr ⟨hz, mem_slitPlane_iff.mpr ?_⟩
      rw [mem_slitPlane_iff] at h1; push Not at h1
      have hzne : z ≠ 0 := by intro h0; subst h0; simp [mem_openAnnulusAt] at hz; linarith
      exact Or.inl (by simp [lt_of_le_of_ne h1.1 fun hre0 ↦ hzne (Complex.ext hre0 h1.2)])
  have hlog₁ : ∀ z ∈ U₁, log z ∈ S := fun z ⟨hz, _⟩ ↦ by
    rw [mem_openAnnulusAt, sub_zero] at hz
    exact ⟨log_re z ▸ Real.log_lt_log hr₁ hz.1, log_re z ▸ Real.log_lt_log (hr₁.trans hz.1) hz.2⟩
  have hlog₂ : ∀ z ∈ U₂, log (-z) + π * I ∈ S := fun z ⟨hz, _⟩ ↦ by
    rw [mem_openAnnulusAt, sub_zero] at hz
    have hre : (log (-z) + π * I).re = Real.log ‖z‖ := by simp [log_re]
    exact ⟨hre ▸ Real.log_lt_log hr₁ hz.1, hre ▸ Real.log_lt_log (hr₁.trans hz.1) hz.2⟩
  let u : ℂ → ℂ := fun z ↦ if z ∈ slitPlane then G (log z) else G (log (-z) + π * I)
  have hu_eq₂ : ∀ z ∈ U₁ ∩ U₂, G (log z) = G (log (-z) + π * I) := fun z ⟨hz₁, hz₂⟩ ↦ by
    have he₁ : exp (log z) = z := exp_log (slitPlane_ne_zero hz₁.2)
    have he₂ : exp (log (-z) + π * I) = z := by
      rw [exp_add, exp_log (slitPlane_ne_zero hz₂.2), exp_pi_mul_I]; ring
    have he_div : exp ((log (-z) + π * I) - log z) = 1 := by
      rw [exp_sub, he₂, he₁, div_self (slitPlane_ne_zero hz₁.2)]
    obtain ⟨m, hm⟩ := exp_eq_one_iff.mp he_div
    rw [show log (-z) + π * I = log z + m * c by dsimp [c]; linear_combination hm,
      hG_per m (log z) (hlog₁ z hz₁)]
  refine ⟨k, TauCeti.hasContinuousLogOn_iff.mpr ⟨u, ?_, fun z hz ↦ ?_⟩⟩
  · rw [continuousOn_open_iff (isOpen_openAnnulusAt 0 r₁ r₂)]; intro V hV
    have h1 : U₁ ∩ u ⁻¹' V = U₁ ∩ (fun z ↦ G (log z)) ⁻¹' V := by
      ext z; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hz, hv⟩ ↦ ⟨hz, by simpa [u, hz.2] using hv⟩,
        fun ⟨hz, hv⟩ ↦ ⟨hz, by simpa [u, hz.2] using hv⟩⟩
    have h2 : U₂ ∩ u ⁻¹' V = U₂ ∩ (fun z ↦ G (log (-z) + π * I)) ⁻¹' V := by
      ext z; simp only [mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨hz, hv⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hv⟩ ↦ ⟨hz, ?_⟩⟩ <;> by_cases hs : z ∈ slitPlane
      · simpa [u, hs, hu_eq₂ z ⟨⟨hz.1, hs⟩, hz⟩] using hv
      · simpa [u, hs] using hv
      · simpa [u, hs, ← hu_eq₂ z ⟨⟨hz.1, hs⟩, hz⟩] using hv
      · simpa [u, hs] using hv
    have hc₁ : ContinuousOn (fun z ↦ G (log z)) U₁ :=
      hGc.comp (continuousOn_id.clog fun _ hz ↦ hz.2) hlog₁
    have hc₂ : ContinuousOn (fun z ↦ G (log (-z) + π * I)) U₂ :=
      hGc.comp ((continuousOn_id.neg.clog fun _ (hz : _ ∈ U₂) ↦ hz.2).add continuousOn_const) hlog₂
    have hunion : openAnnulusAt 0 r₁ r₂ ∩ u ⁻¹' V = (U₁ ∩ u ⁻¹' V) ∪ (U₂ ∩ u ⁻¹' V) := by
      rw [← union_inter_distrib_right, ← hcov]
    exact hunion ▸ (h1 ▸ (continuousOn_open_iff hU₁o).mp hc₁ V hV).union
      (h2 ▸ (continuousOn_open_iff hU₂o).mp hc₂ V hV)
  · rcases (hcov ▸ hz : z ∈ U₁ ∪ U₂) with hz₁ | hz₂
    · simp only [u, hz₁.2, ↓reduceIte]
      rw [hG_exp _ (hlog₁ z hz₁), exp_log (slitPlane_ne_zero hz₁.2)]
    · by_cases hs : z ∈ slitPlane
      · simp only [u, hs, ↓reduceIte]
        rw [hG_exp _ (hlog₁ z ⟨hz, hs⟩), exp_log (slitPlane_ne_zero hs)]
      · simp only [u, hs, ↓reduceIte]
        have he₂ : exp (log (-z) + π * I) = z := by
          rw [exp_add, exp_log (slitPlane_ne_zero hz₂.2), exp_pi_mul_I]; ring
        rw [hG_exp _ (hlog₂ z hz₂), he₂]

private lemma hasContinuousLogOn_iff_int_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {f : ℂ → ℂ} {k : ℤ} (hf_ne : ∀ z ∈ openAnnulusAt 0 r₁ r₂, f z ≠ 0)
    (hk : TauCeti.HasContinuousLogOn (fun z ↦ f z * z ^ (-k)) (openAnnulusAt 0 r₁ r₂)) :
    TauCeti.HasContinuousLogOn f (openAnnulusAt 0 r₁ r₂) ↔ k = 0 := by
  refine ⟨fun hf ↦ ?_, fun hk0 ↦ by subst hk0; exact hk.congr fun z _ ↦ by simp⟩
  by_contra hkne
  let ρ := (r₁ + r₂) / 2
  have hρ : ρ ∈ Ioo r₁ r₂ := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  have hdiv := (hf.div hk).mono (sphere_subset_openAnnulusAt hρ)
  have heq : EqOn (fun z ↦ f z / (f z * z ^ (-k))) (fun z ↦ (z - 0) ^ k) (sphere 0 ρ) := by
    intro z hz; dsimp
    rw [sub_zero, div_mul_eq_div_div, div_self (hf_ne z (sphere_subset_openAnnulusAt hρ hz)),
      one_div, ← zpow_neg, neg_neg]
  exact TauCeti.not_hasContinuousLogOn_zpow_sub_sphere (hr₁.trans hρ.1).le 0 hkne (hdiv.congr heq)

/-- For `0 < r₁ < ρ < r₂`, a continuous zero-free map `f` on `openAnnulusAt 0 r₁ r₂` admits a
continuous logarithm on `openAnnulusAt 0 r₁ r₂` iff it admits one on `sphere 0 ρ`. -/
theorem hasContinuousLogOn_openAnnulusAt_iff_sphere {r₁ r₂ ρ : ℝ}
    (hr₁ : 0 < r₁) (hρ : ρ ∈ Ioo r₁ r₂) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (openAnnulusAt 0 r₁ r₂))
    (hf_ne : ∀ z ∈ openAnnulusAt 0 r₁ r₂, f z ≠ 0) :
    TauCeti.HasContinuousLogOn f (openAnnulusAt 0 r₁ r₂) ↔
      TauCeti.HasContinuousLogOn f (sphere 0 ρ) := by
  refine ⟨fun h ↦ h.mono (sphere_subset_openAnnulusAt hρ), fun hsph ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_int_zpow_mul_hasContinuousLogOn_openAnnulusAt
    hr₁ (hρ.1.trans hρ.2) hf_cont hf_ne
  refine (hasContinuousLogOn_iff_int_eq_zero hr₁ (hρ.1.trans hρ.2) hf_ne hk).mpr ?_
  by_contra hkne
  have hdiv := hsph.div (hk.mono (sphere_subset_openAnnulusAt hρ))
  have heq : EqOn (fun z ↦ f z / (f z * z ^ (-k))) (fun z ↦ (z - 0) ^ k) (sphere 0 ρ) := by
    intro z hz; dsimp
    rw [sub_zero, div_mul_eq_div_div, div_self (hf_ne z (sphere_subset_openAnnulusAt hρ hz)),
      one_div, ← zpow_neg, neg_neg]
  exact TauCeti.not_hasContinuousLogOn_zpow_sub_sphere (hr₁.trans hρ.1).le 0 hkne (hdiv.congr heq)

private lemma not_hasContinuousLogOn_sub_of_mem_filledHull_of_isOpen {U : Set ℂ} {p : ℂ}
    (hUo : IsOpen U) (hpU : p ∉ U) (hp : p ∈ TauCeti.filledHull U) :
    ¬ TauCeti.HasContinuousLogOn (fun z ↦ z - p) U := fun hlog ↦ by
  obtain ⟨V, -, hpV, hVc, hVU⟩ :=
    hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn
        (TauCeti.mem_filledHull_iff.mp hp))
  have hKU : frontier V ⊆ U := fun z hz ↦ by by_contra hzU; exact disjoint_left.mp hVU hz hzU
  exact (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull isClosed_frontier
    (hVc.isBounded.subset frontier_subset_closure)).mp (hlog.mono hKU)
    (TauCeti.subset_filledHull_of_frontier_subset (hVc.isBounded.subset subset_closure)
      subset_rfl (hpV (mem_connectedComponentIn hpU)))

/-- If `g` maps `openAnnulusAt 0 r₁ r₂` (`0 < r₁ < r₂`) biholomorphically onto `A`, then for
`p ∉ A` and `ρ ∈ Ioo r₁ r₂`, `p ∈ TauCeti.filledHull A ↔ p ∈ TauCeti.filledHull (g '' sphere 0 ρ)`.
-/
theorem mem_filledHull_conformalAnnulus_iff_sphere {A : Set ℂ} {r₁ r₂ ρ : ℝ} {g : ℂ → ℂ} {p : ℂ}
    (hr₁ : 0 < r₁) (hρ : ρ ∈ Ioo r₁ r₂) (hg : IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) A)
    (hpA : p ∉ A) :
    p ∈ TauCeti.filledHull A ↔ p ∈ TauCeti.filledHull (g '' sphere 0 ρ) := by
  obtain ⟨hgd, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  have hAo : IsOpen A := hg.isOpen_iff.mp (isOpen_openAnnulusAt 0 r₁ r₂)
  have hsub : g '' sphere 0 ρ ⊆ A :=
    (image_mono (sphere_subset_openAnnulusAt hρ)).trans hbij.image_eq.subset
  refine ⟨fun hp ↦ ?_, fun hp ↦ TauCeti.filledHull_mono hsub hp⟩
  by_contra hpJ
  have hJ_comp : IsCompact (g '' sphere 0 ρ) :=
    (isCompact_sphere 0 ρ).image_of_continuousOn
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hρ))
  have hlog_sph : TauCeti.HasContinuousLogOn (fun z ↦ g z - p) (sphere 0 ρ) :=
    hasContinuousLogOn_pullback (g := fun w ↦ w - p)
      ((TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull
        hJ_comp.isClosed hJ_comp.isBounded).mpr hpJ)
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hρ)) (mapsTo_image g _)
  have hlog_ann : TauCeti.HasContinuousLogOn (fun z ↦ g z - p) (openAnnulusAt 0 r₁ r₂) :=
    (hasContinuousLogOn_openAnnulusAt_iff_sphere hr₁ hρ
      (hgd.continuousOn.sub continuousOn_const)
      (fun z hz h0 ↦ hpA ((sub_eq_zero.mp h0 : g z = p) ▸ hbij.mapsTo hz))).mpr hlog_sph
  exact not_hasContinuousLogOn_sub_of_mem_filledHull_of_isOpen hAo hpA hp
    ((hasContinuousLogOn_comp_biholomorphic (g := fun w ↦ w - p) hg).mp hlog_ann)

/-- For any conformal annulus `A` and `p ∉ A`, `p ∈ TauCeti.filledHull A` iff `w ↦ w - p` admits
no continuous logarithm on `A`. -/
theorem IsConformalAnnulus.mem_filledHull_iff_not_hasContinuousLogOn {A : Set ℂ} {p : ℂ}
    (hA : IsConformalAnnulus A) (hpA : p ∉ A) :
    p ∈ TauCeti.filledHull A ↔ ¬ TauCeti.HasContinuousLogOn (fun w ↦ w - p) A := by
  refine ⟨not_hasContinuousLogOn_sub_of_mem_filledHull_of_isOpen hA.isOpen hpA, fun hnot ↦ ?_⟩
  by_contra hp; obtain ⟨r₁, r₂, g, hr₁, hr, hg⟩ := hA.exists_isBiholomorphicOn
  let ρ := (r₁ + r₂) / 2
  have hρ : ρ ∈ Ioo r₁ r₂ := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  have hpJ := mt (mem_filledHull_conformalAnnulus_iff_sphere hr₁ hρ hg hpA).mpr hp
  obtain ⟨hgd, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  have hJ_comp : IsCompact (g '' sphere 0 ρ) :=
    (isCompact_sphere 0 ρ).image_of_continuousOn
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hρ))
  have hlog_sph : TauCeti.HasContinuousLogOn (fun z ↦ g z - p) (sphere 0 ρ) :=
    hasContinuousLogOn_pullback (g := fun w ↦ w - p)
      ((TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull
        hJ_comp.isClosed hJ_comp.isBounded).mpr hpJ)
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hρ)) (mapsTo_image g _)
  have hlog_ann : TauCeti.HasContinuousLogOn (fun z ↦ g z - p) (openAnnulusAt 0 r₁ r₂) :=
    (hasContinuousLogOn_openAnnulusAt_iff_sphere hr₁ hρ
      (hgd.continuousOn.sub continuousOn_const)
      (fun z hz h0 ↦ hpA ((sub_eq_zero.mp h0 : g z = p) ▸ hbij.mapsTo hz))).mpr hlog_sph
  exact hnot ((hasContinuousLogOn_comp_biholomorphic (g := fun w ↦ w - p) hg).mp hlog_ann)

private lemma annulus_jordan_dichotomy {A : Set ℂ} {r₁ r₂ τ : ℝ} {g : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hτ : τ ∈ Ioo r₁ r₂) (hg : IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) A) :
    (g '' openAnnulusAt 0 r₁ τ ⊆
        TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
      g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ) ∨
    (g '' openAnnulusAt 0 r₁ τ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ ∧
      g '' openAnnulusAt 0 τ r₂ ⊆
        TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ)) := by
  have hAo : IsOpen A := hg.isOpen_iff.mp (isOpen_openAnnulusAt 0 r₁ r₂)
  obtain ⟨hgd, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  have hτ_pos : 0 < τ := hr₁.trans hτ.1
  let J := g '' sphere 0 τ
  have hJ : TauCeti.IsJordanCurve J :=
    (TauCeti.isJordanCurve_sphere 0 hτ_pos).image
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hτ))
      (hbij.injOn.mono (sphere_subset_openAnnulusAt hτ))
  let U₁ := g '' openAnnulusAt 0 r₁ τ
  let U₂ := g '' openAnnulusAt 0 τ r₂
  have hU₁_conn : IsConnected U₁ := (isConnected_openAnnulusAt hr₁.le hτ.1).image g
    (hgd.continuousOn.mono fun _ hz ↦ mem_openAnnulusAt.mpr
      ⟨(mem_openAnnulusAt.mp hz).1, (mem_openAnnulusAt.mp hz).2.trans hτ.2⟩)
  have hU₂_conn : IsConnected U₂ := (isConnected_openAnnulusAt hτ_pos.le hτ.2).image g
    (hgd.continuousOn.mono fun _ hz ↦ mem_openAnnulusAt.mpr
      ⟨hτ.1.trans (mem_openAnnulusAt.mp hz).1, (mem_openAnnulusAt.mp hz).2⟩)
  have hU₁_disj : U₁ ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have hzeq := hbij.injOn (mem_openAnnulusAt.mpr
        ⟨(mem_openAnnulusAt.mp hz).1, (mem_openAnnulusAt.mp hz).2.trans hτ.2⟩)
      (sphere_subset_openAnnulusAt hτ hw) hzw.symm
    have hwn : ‖w - 0‖ = τ := by simpa [dist_eq_norm] using mem_sphere.mp hw
    exact (mem_openAnnulusAt.mp hz).2.ne (hzeq ▸ hwn)
  have hU₂_disj : U₂ ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have hzeq := hbij.injOn (mem_openAnnulusAt.mpr
        ⟨hτ.1.trans (mem_openAnnulusAt.mp hz).1, (mem_openAnnulusAt.mp hz).2⟩)
      (sphere_subset_openAnnulusAt hτ hw) hzw.symm
    have hwn : ‖w - 0‖ = τ := by simpa [dist_eq_norm] using mem_sphere.mp hw
    exact (mem_openAnnulusAt.mp hz).1.ne' (hzeq ▸ hwn)
  obtain ⟨x₁, hx₁⟩ := hU₁_conn.nonempty; obtain ⟨x₂, hx₂⟩ := hU₂_conn.nonempty
  have hc₁ : U₁ ⊆ connectedComponentIn Jᶜ x₁ :=
    hU₁_conn.isPreconnected.subset_connectedComponentIn hx₁ hU₁_disj
  have hc₂ : U₂ ⊆ connectedComponentIn Jᶜ x₂ :=
    hU₂_conn.isPreconnected.subset_connectedComponentIn hx₂ hU₂_disj
  have hcover : A = U₁ ∪ J ∪ U₂ := by
    rw [← hbij.image_eq]; ext w
    simp only [mem_image, mem_union, mem_openAnnulusAt, mem_sphere_zero_iff_norm, sub_zero,
      U₁, U₂, J]
    refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy ‖z‖ τ with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨z, ⟨hz.1, hlt⟩, hw⟩)
      · exact Or.inl (Or.inr ⟨z, heq, hw⟩)
      · exact Or.inr ⟨z, ⟨hgt, hz.2⟩, hw⟩
    · rintro ((⟨z, hz, hw⟩ | ⟨z, hz, hw⟩) | ⟨z, hz, hw⟩)
      · exact ⟨z, ⟨hz.1, hz.2.trans hτ.2⟩, hw⟩
      · exact ⟨z, ⟨hz ▸ hτ.1, hz ▸ hτ.2⟩, hw⟩
      · exact ⟨z, ⟨hτ.1.trans hz.1, hz.2⟩, hw⟩
  have hJ_ne : J.Nonempty := ⟨g (τ : ℂ), (τ : ℂ), by simp [abs_of_pos hτ_pos], rfl⟩
  rcases hJ.connectedComponentIn_eq_filledHull_sdiff_or_compl (hU₁_disj hx₁) with h1_in | h1_out <;>
  rcases hJ.connectedComponentIn_eq_filledHull_sdiff_or_compl (hU₂_disj hx₂) with h2_in | h2_out
  · exfalso
    have hA_sub : A ⊆ TauCeti.filledHull J := hcover ▸ union_subset
      (union_subset ((hc₁.trans_eq h1_in).trans sdiff_subset) TauCeti.subset_filledHull)
      ((hc₂.trans_eq h2_in).trans sdiff_subset)
    obtain ⟨q, hqJ⟩ := hJ_ne
    exact disjoint_left.mp (hJ.disjoint_of_isOpen_of_subset_filledHull hAo hA_sub)
      (hcover ▸ Or.inl (Or.inr hqJ)) hqJ
  · exact Or.inl ⟨hc₁.trans_eq h1_in, hc₂.trans_eq h2_out⟩
  · exact Or.inr ⟨hc₁.trans_eq h1_out, hc₂.trans_eq h2_in⟩
  · exfalso
    obtain ⟨q, hqJ⟩ := hJ_ne
    obtain ⟨u, huA, hu_in⟩ := _root_.mem_closure_iff.mp
      ((hJ.frontier_filledHull_sdiff ▸ hqJ).1) A hAo (hcover ▸ Or.inl (Or.inr hqJ))
    rcases (hcover ▸ huA : u ∈ U₁ ∪ J ∪ U₂) with (hu₁ | huJ) | hu₂
    · exact (hc₁.trans_eq h1_out) hu₁ hu_in.1
    · exact hu_in.2 huJ
    · exact (hc₂.trans_eq h2_out) hu₂ hu_in.1

private lemma exists_oriented_annulus_param {A : Set ℂ} (hA : IsConformalAnnulus A) :
    ∃ (r₁ r₂ ρ : ℝ) (g : ℂ → ℂ), 0 < r₁ ∧ ρ ∈ Ioo r₁ r₂ ∧
      IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) A ∧
      (∀ τ ∈ Ioo r₁ ρ,
        g '' openAnnulusAt 0 r₁ τ ⊆
          TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
        g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ) := by
  obtain ⟨r₁, r₂, g₀, hr₁, hr, hg₀⟩ := hA.exists_isBiholomorphicOn
  let ρ := Real.sqrt (r₁ * r₂)
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  have hprod_pos : 0 < r₁ * r₂ := mul_pos hr₁ hr₂_pos
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hprod_pos
  have hρ_sq : ρ * ρ = r₁ * r₂ := Real.mul_self_sqrt hprod_pos.le
  have hρ : ρ ∈ Ioo r₁ r₂ := ⟨by nlinarith [hρ_sq], by nlinarith [hρ_sq]⟩
  have hgood_of_mid : ∀ (g : ℂ → ℂ), IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) A →
      g '' openAnnulusAt 0 r₁ ρ ⊆
        TauCeti.filledHull (g '' sphere 0 ρ) \ (g '' sphere 0 ρ) →
      g '' openAnnulusAt 0 ρ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 ρ))ᶜ →
      ∀ τ ∈ Ioo r₁ ρ,
        g '' openAnnulusAt 0 r₁ τ ⊆
          TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
        g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ := by
    intro g hg h_in h_out τ hτ
    rcases annulus_jordan_dichotomy hr₁ ⟨hτ.1, hτ.2.trans hρ.2⟩ hg with hgood | hbad
    · exact hgood
    · exfalso
      have hsph_sub : g '' sphere 0 τ ⊆ TauCeti.filledHull (g '' sphere 0 ρ) := by
        refine (image_mono fun z hz ↦ ?_).trans (h_in.trans sdiff_subset)
        rw [mem_sphere_zero_iff_norm] at hz
        exact mem_openAnnulusAt.mpr ⟨by simpa [hz] using hτ.1, by simpa [hz] using hτ.2⟩
      obtain ⟨hgd, -⟩ := isBiholomorphicOn_iff.mp hg
      have hJρ_bdd : IsBounded (g '' sphere 0 ρ) :=
        ((isCompact_sphere 0 ρ).image_of_continuousOn
          (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hρ))).isBounded
      have hfh_sub := (TauCeti.filledHull_mono hsph_sub).trans_eq (filledHull_filledHull hJρ_bdd)
      let m := (ρ + r₂) / 2
      have hm_pos : 0 < m := by dsimp [m]; linarith
      have hz_norm : ‖(m : ℂ)‖ = m := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
      have hz_ρ : g (m : ℂ) ∈ g '' openAnnulusAt 0 ρ r₂ :=
        ⟨(m : ℂ), mem_openAnnulusAt.mpr ⟨by rw [sub_zero, hz_norm]; dsimp [m]; linarith [hρ.2],
          by rw [sub_zero, hz_norm]; dsimp [m]; linarith [hρ.2]⟩, rfl⟩
      have hz_τ : g (m : ℂ) ∈ g '' openAnnulusAt 0 τ r₂ :=
        ⟨(m : ℂ), mem_openAnnulusAt.mpr
          ⟨by rw [sub_zero, hz_norm]; dsimp [m]; linarith [hτ.2, hρ.2],
            by rw [sub_zero, hz_norm]; dsimp [m]; linarith [hρ.2]⟩, rfl⟩
      exact h_out hz_ρ (hfh_sub (hbad.2 hz_τ).1)
  rcases annulus_jordan_dichotomy hr₁ hρ hg₀ with ⟨h_in, h_out⟩ | ⟨h_out, h_in⟩
  · exact ⟨r₁, r₂, ρ, g₀, hr₁, hρ, hg₀, hgood_of_mid g₀ hg₀ h_in h_out⟩
  · let p : ℝ := r₁ * r₂
    let invAnn : ℂ → ℂ := fun z ↦ (p : ℂ) / z
    have hnorm_inv : ∀ z : ℂ, ‖invAnn z‖ = r₁ * r₂ / ‖z‖ := fun z ↦ by
      rw [show invAnn z = (p : ℂ) / z from rfl, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hprod_pos]
    have hinv_maps : MapsTo invAnn (openAnnulusAt 0 r₁ r₂) (openAnnulusAt 0 r₁ r₂) := fun z hz ↦ by
      rw [mem_openAnnulusAt, sub_zero] at hz ⊢
      have hzn : 0 < ‖z‖ := hr₁.trans hz.1
      rw [hnorm_inv]
      exact ⟨(lt_div_iff₀ hzn).mpr (by nlinarith [hz.2]),
        (div_lt_iff₀ hzn).mpr (by nlinarith [hz.1])⟩
    have hinv_diff : DifferentiableOn ℂ invAnn (openAnnulusAt 0 r₁ r₂) :=
      (differentiableOn_const _).div differentiableOn_id fun z hz ↦ by
        have hz1 := (mem_openAnnulusAt.mp hz).1; rw [sub_zero] at hz1
        exact norm_pos_iff.mp (hr₁.trans hz1)
    have hinv_inv : LeftInvOn invAnn invAnn (openAnnulusAt 0 r₁ r₂) := fun z _ ↦ by
      dsimp [invAnn]; exact div_div_cancel₀ (Complex.ofReal_ne_zero.mpr hprod_pos.ne')
    have hg₁ : IsBiholomorphicOn (g₀ ∘ invAnn) (openAnnulusAt 0 r₁ r₂) A :=
      hg₀.comp (IsBiholomorphicOn.of_inv hinv_diff hinv_diff hinv_maps hinv_maps hinv_inv hinv_inv)
    have hsph_eq : invAnn '' sphere 0 ρ = sphere 0 ρ := by
      ext w; simp only [mem_image, mem_sphere_zero_iff_norm]
      refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ⟨invAnn w, ?_, ?_⟩⟩
      · rw [← hw, hnorm_inv, hz, ← hρ_sq, mul_div_cancel_left₀ ρ hρ_pos.ne']
      · rw [hnorm_inv, hw, ← hρ_sq, mul_div_cancel_left₀ ρ hρ_pos.ne']
      · exact hinv_inv (sphere_subset_openAnnulusAt hρ (mem_sphere_zero_iff_norm.mpr hw))
    have hswap₁ : invAnn '' openAnnulusAt 0 r₁ ρ ⊆ openAnnulusAt 0 ρ r₂ := by
      rintro _ ⟨z, hz, rfl⟩; rw [mem_openAnnulusAt, sub_zero] at hz ⊢
      have hzn : 0 < ‖z‖ := hr₁.trans hz.1; rw [hnorm_inv]
      exact ⟨(lt_div_iff₀ hzn).mpr (by nlinarith [hz.2, hρ_sq]),
        (div_lt_iff₀ hzn).mpr (by nlinarith [hz.1])⟩
    have hswap₂ : invAnn '' openAnnulusAt 0 ρ r₂ ⊆ openAnnulusAt 0 r₁ ρ := by
      rintro _ ⟨z, hz, rfl⟩; rw [mem_openAnnulusAt, sub_zero] at hz ⊢
      have hzn : 0 < ‖z‖ := hρ_pos.trans hz.1; rw [hnorm_inv]
      exact ⟨(lt_div_iff₀ hzn).mpr (by nlinarith [hz.2]),
        (div_lt_iff₀ hzn).mpr (by nlinarith [hz.1, hρ_sq])⟩
    have hg₁_sph : (g₀ ∘ invAnn) '' sphere 0 ρ = g₀ '' sphere 0 ρ := by rw [image_comp, hsph_eq]
    refine ⟨r₁, r₂, ρ, g₀ ∘ invAnn, hr₁, hρ, hg₁, hgood_of_mid (g₀ ∘ invAnn) hg₁ ?_ ?_⟩
    · rw [image_comp, hg₁_sph]; exact (image_mono hswap₁).trans h_in
    · rw [image_comp, hg₁_sph]; exact (image_mono hswap₂).trans h_out

private lemma exists_antitone_jordan_filledHull_eq_sdiff {A : Set ℂ} (hA : IsConformalAnnulus A) :
    ∃ (C : ℕ → Set ℂ), (∀ n, C n ⊆ A ∧ TauCeti.IsJordanCurve (C n)) ∧
      Antitone (fun n ↦ TauCeti.filledHull (C n)) ∧
      TauCeti.filledHull A \ A = ⋂ n : ℕ, TauCeti.filledHull (C n) := by
  obtain ⟨r₁, r₂, ρ, g, hr₁, hρ, hg, horient⟩ := exists_oriented_annulus_param hA
  obtain ⟨hgd, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  let τ : ℕ → ℝ := fun n ↦ r₁ + (ρ - r₁) / (n + 2 : ℝ)
  have hρr₁ : 0 < ρ - r₁ := sub_pos.mpr hρ.1
  have hτ_mem : ∀ n, τ n ∈ Ioo r₁ ρ := fun n ↦
    ⟨by dsimp [τ]; linarith [div_pos hρr₁ (by positivity : (0 : ℝ) < n + 2)],
      by dsimp [τ]; linarith [div_lt_self hρr₁ (by linarith : (1 : ℝ) < n + 2)]⟩
  let C : ℕ → Set ℂ := fun n ↦ g '' sphere 0 (τ n)
  have hC_sub : ∀ n, C n ⊆ A := fun n ↦
    (image_mono (sphere_subset_openAnnulusAt ⟨(hτ_mem n).1, (hτ_mem n).2.trans hρ.2⟩)).trans
      hbij.image_eq.subset
  have hC_jord : ∀ n, TauCeti.IsJordanCurve (C n) := fun n ↦ by
    have hmem : τ n ∈ Ioo r₁ r₂ := ⟨(hτ_mem n).1, (hτ_mem n).2.trans hρ.2⟩
    exact (TauCeti.isJordanCurve_sphere 0 (hr₁.trans (hτ_mem n).1)).image
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hmem))
      (hbij.injOn.mono (sphere_subset_openAnnulusAt hmem))
  have hant : Antitone (fun n ↦ TauCeti.filledHull (C n)) := fun m n hmn ↦ by
    rcases hmn.eq_or_lt with rfl | hlt
    · exact Subset.rfl
    · have hmn_r : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
      have hτ_lt : τ n < τ m := by
        dsimp [τ]
        exact add_lt_add_right (div_lt_div_of_pos_left hρr₁ (by positivity) hmn_r) r₁
      have hsph_in : C n ⊆ g '' openAnnulusAt 0 r₁ (τ m) := image_mono fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        exact mem_openAnnulusAt.mpr ⟨by simpa [hz] using (hτ_mem n).1, by simpa [hz] using hτ_lt⟩
      exact (TauCeti.filledHull_mono
        ((hsph_in.trans (horient (τ m) (hτ_mem m)).1).trans sdiff_subset)).trans_eq
        (filledHull_filledHull (hC_jord m).isCompact.isBounded)
  refine ⟨C, fun n ↦ ⟨hC_sub n, hC_jord n⟩, hant, Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · exact mem_iInter.mpr fun n ↦ (mem_filledHull_conformalAnnulus_iff_sphere hr₁
      ⟨(hτ_mem n).1, (hτ_mem n).2.trans hρ.2⟩ hg hz.2).mp hz.1
  · refine ⟨TauCeti.filledHull_mono (hC_sub 0) (mem_iInter.mp hz 0), fun hzA ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hzA; rw [mem_openAnnulusAt, sub_zero] at hw
    obtain ⟨n, hn⟩ := exists_nat_gt ((ρ - r₁) / (‖w‖ - r₁))
    have hτ_lt_w : τ n < ‖w‖ := by
      have hw_sub : 0 < ‖w‖ - r₁ := sub_pos.mpr hw.1
      have hdiv : (ρ - r₁) / (n + 2 : ℝ) < ‖w‖ - r₁ := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ hw_sub).mp (hn.trans (by linarith : (n : ℝ) < n + 2))]
      dsimp [τ]; linarith
    exact (horient (τ n) (hτ_mem n)).2
      ⟨w, mem_openAnnulusAt.mpr ⟨by simpa using hτ_lt_w, by simpa using hw.2⟩, rfl⟩
      (mem_iInter.mp hz n)

/-- The bounded inner complement `TauCeti.filledHull A \ A` of any conformal annulus is compact. -/
theorem IsConformalAnnulus.isCompact_filledHull_sdiff {A : Set ℂ} (hA : IsConformalAnnulus A) :
    IsCompact (TauCeti.filledHull A \ A) := by
  obtain ⟨C, hC, _, heq⟩ := exists_antitone_jordan_filledHull_eq_sdiff hA; rw [heq]
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_iInter fun n ↦ (hC n).2.isClosed.isClosed_filledHull)
    ((TauCeti.isBounded_filledHull.mpr (hC 0).2.isCompact.isBounded).subset (iInter_subset _ 0))

/-- The bounded inner complement `TauCeti.filledHull A \ A` of any conformal annulus is connected.
-/
theorem IsConformalAnnulus.isConnected_filledHull_sdiff {A : Set ℂ} (hA : IsConformalAnnulus A) :
    IsConnected (TauCeti.filledHull A \ A) := by
  obtain ⟨C, hC, hant, heq⟩ := exists_antitone_jordan_filledHull_eq_sdiff hA; rw [heq]
  refine TauCeti.isConnected_iInter_of_directed
    (fun m n ↦ ⟨max m n, hant (le_max_left m n), hant (le_max_right m n)⟩)
    (fun n ↦ let ⟨x, hx⟩ := (hC n).2.nonempty_filledHull_sdiff; ⟨x, hx.1⟩)
    (fun n ↦ Metric.isCompact_of_isClosed_isBounded (hC n).2.isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr (hC n).2.isCompact.isBounded))
    fun n ↦ (hC n).2.closure_filledHull_sdiff ▸
      (hC n).2.isConnected_filledHull_sdiff.isPreconnected.closure

/-- The bounded inner complement `TauCeti.filledHull A \ A` of any conformal annulus is nonempty. -/
theorem IsConformalAnnulus.nonempty_filledHull_sdiff {A : Set ℂ} (hA : IsConformalAnnulus A) :
    (TauCeti.filledHull A \ A).Nonempty := hA.isConnected_filledHull_sdiff.nonempty

/-- The inner continuum `K = TauCeti.filledHull A \ A` satisfies `TauCeti.filledHull K = K`. -/
theorem IsConformalAnnulus.filledHull_filledHull_sdiff {A : Set ℂ} (hA : IsConformalAnnulus A) :
    TauCeti.filledHull (TauCeti.filledHull A \ A) = TauCeti.filledHull A \ A := by
  obtain ⟨C, hC, _, heq⟩ := exists_antitone_jordan_filledHull_eq_sdiff hA
  refine Subset.antisymm (fun z hz ↦ ?_) TauCeti.subset_filledHull
  rw [heq] at hz ⊢
  exact mem_iInter.mpr fun n ↦ ((TauCeti.filledHull_mono (iInter_subset _ n)).trans_eq
    (filledHull_filledHull (hC n).2.isCompact.isBounded)) hz

private lemma exists_oriented_annulus_param_all {A : Set ℂ} (hA : IsConformalAnnulus A) :
    ∃ (r₁ r₂ : ℝ) (g : ℂ → ℂ), 0 < r₁ ∧ r₁ < r₂ ∧
      IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) A ∧
      (∀ τ ∈ Ioo r₁ r₂,
        g '' openAnnulusAt 0 r₁ τ ⊆
          TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
        g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ) := by
  obtain ⟨p, hp⟩ := hA.nonempty_filledHull_sdiff
  obtain ⟨r₁, r₂, ρ, g, hr₁, hρ, hg, horient⟩ := exists_oriented_annulus_param hA
  obtain ⟨hgd, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  refine ⟨r₁, r₂, g, hr₁, hρ.1.trans hρ.2, hg, fun τ hτ ↦ ?_⟩
  rcases annulus_jordan_dichotomy hr₁ hτ hg with hgood | hbad
  · exact hgood
  · exfalso
    let σ := (r₁ + min ρ τ) / 2
    have hmin_gt : r₁ < min ρ τ := lt_min hρ.1 hτ.1
    have hσ_ρ : σ ∈ Ioo r₁ ρ := ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith [min_le_left ρ τ]⟩
    have hστ : σ < τ := by dsimp [σ]; linarith [min_le_right ρ τ]
    have hσ_mem : σ ∈ Ioo r₁ r₂ := ⟨hσ_ρ.1, hστ.trans hτ.2⟩
    have hJτ : TauCeti.IsJordanCurve (g '' sphere 0 τ) :=
      (TauCeti.isJordanCurve_sphere 0 (hr₁.trans hτ.1)).image
        (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hτ))
        (hbij.injOn.mono (sphere_subset_openAnnulusAt hτ))
    have hdisj : Disjoint (TauCeti.filledHull (g '' sphere 0 τ)) (g '' sphere 0 σ) := by
      refine disjoint_left.mpr fun z hzτ ⟨w, hwσ, hwz⟩ ↦ hbad.1 ?_ hzτ
      rw [mem_sphere_zero_iff_norm] at hwσ
      exact ⟨w, mem_openAnnulusAt.mpr ⟨by simpa [hwσ] using hσ_ρ.1, by simpa [hwσ] using hστ⟩, hwz⟩
    have hpτ : p ∈ TauCeti.filledHull (g '' sphere 0 τ) :=
      (mem_filledHull_conformalAnnulus_iff_sphere hr₁ hτ hg hp.2).mp hp.1
    have hpσ : p ∈ TauCeti.filledHull (g '' sphere 0 σ) :=
      (mem_filledHull_conformalAnnulus_iff_sphere hr₁ hσ_mem hg hp.2).mp hp.1
    have hfh_conn : IsPreconnected (TauCeti.filledHull (g '' sphere 0 τ)) :=
      hJτ.closure_filledHull_sdiff ▸ hJτ.isConnected_filledHull_sdiff.isPreconnected.closure
    have hfh_sub : TauCeti.filledHull (g '' sphere 0 τ) ⊆ TauCeti.filledHull (g '' sphere 0 σ) :=
      hfh_conn.subset_filledHull hdisj ⟨p, hpτ, hpσ⟩
    let m := (τ + r₂) / 2
    have hm_pos : 0 < m := by dsimp [m]; linarith [hr₁, hτ.1, hτ.2]
    have hmn : ‖(m : ℂ)‖ = m := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
    have hgm_τ : g (m : ℂ) ∈ g '' openAnnulusAt 0 τ r₂ :=
      ⟨(m : ℂ), mem_openAnnulusAt.mpr ⟨by rw [sub_zero, hmn]; dsimp [m]; linarith [hτ.2],
        by rw [sub_zero, hmn]; dsimp [m]; linarith [hτ.2]⟩, rfl⟩
    have hgm_σ : g (m : ℂ) ∈ g '' openAnnulusAt 0 σ r₂ :=
      ⟨(m : ℂ), mem_openAnnulusAt.mpr ⟨by rw [sub_zero, hmn]; dsimp [m]; linarith [hστ, hτ.2],
        by rw [sub_zero, hmn]; dsimp [m]; linarith [hτ.2]⟩, rfl⟩
    exact (horient σ hσ_ρ).2 hgm_σ (hfh_sub (hbad.2 hgm_τ).1)

/-- Any subset `A` of a conformal disk `D` has `TauCeti.filledHull A ⊆ D`. -/
theorem IsConformalDisk.filledHull_subset_of_subset {D A : Set ℂ}
    (hD : IsConformalDisk D) (hAD : A ⊆ D) : TauCeti.filledHull A ⊆ D :=
  (TauCeti.filledHull_mono hAD).trans_eq hD.filledHull_eq

private lemma image_filledHull_sdiff_subset_of_conformalDisk {U₁ U₂ B : Set ℂ} {ψ : ℂ → ℂ}
    (hU₁ : IsConformalDisk U₁) (hψ : IsBiholomorphicOn ψ U₁ U₂)
    (hB : IsConformalAnnulus B) (hBU₁ : B ⊆ U₁) :
    ψ '' (TauCeti.filledHull B \ B) ⊆ TauCeti.filledHull (ψ '' B) \ (ψ '' B) := by
  obtain ⟨ψd, ψbij, -⟩ := isBiholomorphicOn_iff.mp hψ
  obtain ⟨r₁, r₂, g, hr₁, hr, hg⟩ := hB.exists_isBiholomorphicOn
  let ρ := (r₁ + r₂) / 2
  have hρ : ρ ∈ Ioo r₁ r₂ := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  obtain ⟨gd, gbij, -⟩ := isBiholomorphicOn_iff.mp hg
  let J := g '' sphere 0 ρ
  have hJB : J ⊆ B := (image_mono (sphere_subset_openAnnulusAt hρ)).trans gbij.image_eq.subset
  have hJ : TauCeti.IsJordanCurve J :=
    (TauCeti.isJordanCurve_sphere 0 (hr₁.trans hρ.1)).image
      (gd.continuousOn.mono (sphere_subset_openAnnulusAt hρ))
      (gbij.injOn.mono (sphere_subset_openAnnulusAt hρ))
  let V := TauCeti.filledHull J \ J
  have hclV_sub : closure V ⊆ U₁ :=
    hJ.closure_filledHull_sdiff.trans_subset (hU₁.filledHull_subset_of_subset (hJB.trans hBU₁))
  have hclV_comp : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (hJ.closure_filledHull_sdiff.symm ▸ TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded)
  have hψV_open : IsOpen (ψ '' V) := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    hJ.isClosed.isOpen_filledHull_sdiff (ψd.mono (subset_closure.trans hclV_sub))
    (ψbij.injOn.mono (subset_closure.trans hclV_sub))
  have hcl_img : closure (ψ '' V) = ψ '' closure V := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure)
      (hclV_comp.image_of_continuousOn (ψd.continuousOn.mono hclV_sub)).isClosed) ?_
    rintro _ ⟨z, hz_cl, rfl⟩
    have hz := _root_.mem_closure_iff.mp hz_cl
    rw [_root_.mem_closure_iff]
    intro W hWo hψz
    obtain ⟨U', hU'o, hzU', hU'sub⟩ := mem_nhdsWithin.mp
      ((ψd.continuousOn.mono hclV_sub) z hz_cl (hWo.mem_nhds hψz))
    obtain ⟨v, hv_in, hvV⟩ := hz (U' ∩ U₁) (hU'o.inter hU₁.isOpen) ⟨hzU', hclV_sub hz_cl⟩
    exact ⟨ψ v, hU'sub ⟨hv_in.1, subset_closure hvV⟩, v, hvV, rfl⟩
  have hψV_bdd : IsBounded (ψ '' V) :=
    (hclV_comp.image_of_continuousOn (ψd.continuousOn.mono hclV_sub)).isBounded.subset
      (image_mono subset_closure)
  have hfr_ψV : frontier (ψ '' V) ⊆ ψ '' J := by
    rw [hψV_open.frontier_eq, hcl_img]
    rintro _ ⟨⟨z, hz_cl, rfl⟩, hnot⟩
    exact ⟨z, by by_contra hzJ; exact hnot ⟨z, ⟨hJ.closure_filledHull_sdiff ▸ hz_cl, hzJ⟩, rfl⟩,
      rfl⟩
  have hψV_fh : ψ '' V ⊆ TauCeti.filledHull (ψ '' B) :=
    (TauCeti.subset_filledHull_of_frontier_subset hψV_bdd hfr_ψV).trans
      (TauCeti.filledHull_mono (image_mono hJB))
  rintro _ ⟨z, hz, rfl⟩
  have hzV : z ∈ V := ⟨(mem_filledHull_conformalAnnulus_iff_sphere hr₁ hρ hg hz.2).mp hz.1,
    fun hzJ ↦ hz.2 (hJB hzJ)⟩
  refine ⟨hψV_fh ⟨z, hzV, rfl⟩, fun ⟨w, hwB, hwz⟩ ↦
    hz.2 (ψbij.injOn (hBU₁ hwB) (hU₁.filledHull_subset_of_subset hBU₁ hz.1) hwz ▸ hwB)⟩

/-- **Enclosure Transport Across Conformal Disks**: if `φ` is biholomorphic between conformal disks
`D` and `D'`, then for every conformal annulus `A ⊆ D`,
`φ '' (TauCeti.filledHull A \ A) = TauCeti.filledHull (φ '' A) \ (φ '' A)`. -/
theorem IsConformalDisk.image_filledHull_sdiff {D D' A : Set ℂ} {φ : ℂ → ℂ}
    (hD : IsConformalDisk D) (hφ : IsBiholomorphicOn φ D D')
    (hA : IsConformalAnnulus A) (hAD : A ⊆ D) :
    φ '' (TauCeti.filledHull A \ A) = TauCeti.filledHull (φ '' A) \ (φ '' A) := by
  refine Subset.antisymm (image_filledHull_sdiff_subset_of_conformalDisk hD hφ hA hAD) ?_
  have hD' : IsConformalDisk D' := hφ.isConformalDisk_iff.mp hD
  obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hφ
  have hφA : IsConformalAnnulus (φ '' A) :=
    ((isBiholomorphicOn_iff_of_isOpen hA.isOpen).mpr
      ⟨hfd.mono hAD, (hbij.injOn.mono hAD).bijOn_image⟩).isConformalAnnulus_iff.mp hA
  let ψ := Function.invFunOn φ D
  have hψA_eq : ψ '' (φ '' A) = A := by
    ext z; simp only [mem_image]
    refine ⟨fun ⟨_, ⟨w, hw, rfl⟩, heq⟩ ↦ ?_,
      fun hz ↦ ⟨φ z, ⟨z, hz, rfl⟩, hbij.injOn.leftInvOn_invFunOn (hAD hz)⟩⟩
    have hlw : ψ (φ w) = w := hbij.injOn.leftInvOn_invFunOn (hAD hw)
    exact (hlw.symm.trans heq) ▸ hw
  have hsub_back := image_filledHull_sdiff_subset_of_conformalDisk hD' hφ.symm hφA
    ((image_mono hAD).trans hbij.image_eq.subset)
  rw [hψA_eq] at hsub_back
  intro w hw
  have hwD' : w ∈ D' :=
    hD'.filledHull_subset_of_subset ((image_mono hAD).trans hbij.image_eq.subset) hw.1
  exact ⟨ψ w, hsub_back ⟨w, hw, rfl⟩, hbij.surjOn.rightInvOn_invFunOn hwD'⟩

/-! ### 2. Essential Subannuli -/

/-- `IsEssentialSubannulus A B` states that `A, B` are conformal annuli with `A ⊆ B` and under some
biholomorphism `φ : B → openAnnulusAt 0 s₁ s₂` (`0 < s₁ < s₂`), `0 ∈ TauCeti.filledHull (φ '' A)`.
-/
def IsEssentialSubannulus (A B : Set ℂ) : Prop :=
  IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
    ∃ (s₁ s₂ : ℝ) (φ : ℂ → ℂ), 0 < s₁ ∧ s₁ < s₂ ∧
      IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂) ∧ 0 ∈ TauCeti.filledHull (φ '' A)

/-- Definitional unfolding of `Complex.IsEssentialSubannulus`. -/
theorem isEssentialSubannulus_def (A B : Set ℂ) :
    IsEssentialSubannulus A B =
      (IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
        ∃ (s₁ s₂ : ℝ) (φ : ℂ → ℂ), 0 < s₁ ∧ s₁ < s₂ ∧
          IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂) ∧
          0 ∈ TauCeti.filledHull (φ '' A)) := by rfl

/-- Equivalence characterization of `Complex.IsEssentialSubannulus`. -/
@[simp, grind =] theorem isEssentialSubannulus_iff {A B : Set ℂ} :
    IsEssentialSubannulus A B ↔
      IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
        ∃ (s₁ s₂ : ℝ) (φ : ℂ → ℂ), 0 < s₁ ∧ s₁ < s₂ ∧
          IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂) ∧
          0 ∈ TauCeti.filledHull (φ '' A) := by rfl

private lemma chart_zero_mem_filledHull_iff_mem_filledHull {A B : Set ℂ} {s₁ s₂ : ℝ} {φ : ℂ → ℂ}
    {p : ℂ} (hA : IsConformalAnnulus A) (hB : IsConformalAnnulus B) (hAB : A ⊆ B)
    (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hφ : IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂))
    (hp : p ∈ TauCeti.filledHull B \ B) :
    0 ∈ TauCeti.filledHull (φ '' A) ↔ p ∈ TauCeti.filledHull A := by
  obtain ⟨hφd, hφbij, -⟩ := isBiholomorphicOn_iff.mp hφ
  let ψ := Function.invFunOn φ B
  obtain ⟨hψd, hψbij, -⟩ := isBiholomorphicOn_iff.mp hφ.symm
  have hφ_sub : IsBiholomorphicOn φ A (φ '' A) :=
    (isBiholomorphicOn_iff_of_isOpen hA.isOpen).mpr
      ⟨hφd.mono hAB, (hφbij.injOn.mono hAB).bijOn_image⟩
  have hφA : IsConformalAnnulus (φ '' A) := hφ_sub.isConformalAnnulus_iff.mp hA
  have h0_not : (0 : ℂ) ∉ φ '' A := by
    rintro ⟨z, hz, h0⟩
    have hmem := hφbij.mapsTo (hAB hz)
    rw [h0, mem_openAnnulusAt, sub_zero, norm_zero] at hmem; linarith [hmem.1]
  have hp_not_A : p ∉ A := fun hpA ↦ hp.2 (hAB hpA)
  rw [hφA.mem_filledHull_iff_not_hasContinuousLogOn h0_not,
    hA.mem_filledHull_iff_not_hasContinuousLogOn hp_not_A]
  simp only [sub_zero]
  have hψ_ne : ∀ ζ ∈ openAnnulusAt 0 s₁ s₂, ψ ζ - p ≠ 0 :=
    fun ζ hζ h0 ↦ hp.2 (sub_eq_zero.mp h0 ▸ hψbij.mapsTo hζ)
  obtain ⟨k, hk_log⟩ := exists_int_zpow_mul_hasContinuousLogOn_openAnnulusAt hs₁ hs
    (hψd.continuousOn.sub continuousOn_const) hψ_ne
  have hk_ne : k ≠ 0 := fun hk0 ↦
    (hB.mem_filledHull_iff_not_hasContinuousLogOn hp.2).mp hp.1
      ((hasContinuousLogOn_comp_biholomorphic (g := fun z ↦ z - p) hφ.symm).mp
        ((hasContinuousLogOn_iff_int_eq_zero hs₁ hs hψ_ne hk_log).mpr hk0))
  obtain ⟨r₁, r₂, h, hr₁, hr, hh⟩ := hφA.exists_isBiholomorphicOn
  obtain ⟨hhd, hhbij, -⟩ := isBiholomorphicOn_iff.mp hh
  have hh_ne : ∀ w ∈ openAnnulusAt 0 r₁ r₂, h w ≠ 0 :=
    fun w hw h0 ↦ h0_not (h0 ▸ hhbij.mapsTo hw)
  obtain ⟨m, hm_log⟩ := exists_int_zpow_mul_hasContinuousLogOn_openAnnulusAt hr₁ hr
    hhd.continuousOn hh_ne
  have hφA_sub : φ '' A ⊆ openAnnulusAt 0 s₁ s₂ :=
    (image_mono hAB).trans hφbij.image_eq.subset
  have h_id_iff : TauCeti.HasContinuousLogOn (fun w ↦ w) (φ '' A) ↔ m = 0 :=
    (hasContinuousLogOn_comp_biholomorphic (g := fun w ↦ w) hh).symm.trans
      (hasContinuousLogOn_iff_int_eq_zero hr₁ hr hh_ne hm_log)
  have hcomp_log : TauCeti.HasContinuousLogOn
      (fun w ↦ (ψ (h w) - p) * w ^ (-(k * m))) (openAnnulusAt 0 r₁ r₂) := by
    have h1 := hasContinuousLogOn_pullback hk_log hhd.continuousOn
      (hhbij.mapsTo.mono_right hφA_sub)
    have h2 := hasContinuousLogOn_zpow hm_log k
    refine (h1.mul h2).congr fun w hw ↦ ?_
    dsimp; have hhw0 : h w ≠ 0 := hh_ne w hw
    rw [mul_zpow, ← zpow_mul, show -m * k = -(k * m) by ring]
    calc (ψ (h w) - p) * h w ^ (-k) * (h w ^ k * w ^ (-(k * m)))
        = (ψ (h w) - p) * (h w ^ (-k) * h w ^ k) * w ^ (-(k * m)) := by ring
      _ = (ψ (h w) - p) * w ^ (-(k * m)) := by
          rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hhw0), mul_one]
  have h_sub_iff : TauCeti.HasContinuousLogOn (fun z ↦ z - p) A ↔ m = 0 := by
    have hA_to_r : TauCeti.HasContinuousLogOn (fun z ↦ z - p) A ↔
        TauCeti.HasContinuousLogOn (fun w ↦ ψ (h w) - p) (openAnnulusAt 0 r₁ r₂) := by
      rw [← hasContinuousLogOn_comp_biholomorphic (g := fun z ↦ z - p) hφ_sub.symm,
        ← hasContinuousLogOn_comp_biholomorphic hh]
      obtain ⟨_, hφ_sub_bij, -⟩ := isBiholomorphicOn_iff.mp hφ_sub
      refine ⟨fun hl ↦ hl.congr fun w hw ↦ ?_, fun hl ↦ hl.congr fun w hw ↦ ?_⟩ <;>
      · dsimp [Function.comp_apply, ψ]
        obtain ⟨z, hzA, hφz⟩ := hhbij.mapsTo hw
        rw [← hφz, hφ_sub_bij.injOn.leftInvOn_invFunOn hzA,
          hφbij.injOn.leftInvOn_invFunOn (hAB hzA)]
    exact hA_to_r.trans ((hasContinuousLogOn_iff_int_eq_zero hr₁ hr
      (fun w hw ↦ hψ_ne (h w) (hφA_sub (hhbij.mapsTo hw))) hcomp_log).trans
      (mul_eq_zero_iff_left hk_ne))
  rw [h_id_iff, h_sub_iff]

/-- **Intrinsic Planar Characterization of Essential Subannuli** (`filledHull` inclusion). -/
theorem isEssentialSubannulus_iff_filledHull_sdiff_subset {A B : Set ℂ} :
    IsEssentialSubannulus A B ↔
      IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
        TauCeti.filledHull B \ B ⊆ TauCeti.filledHull A := by
  refine ⟨fun ⟨hA, hB, hAB, s₁, s₂, φ, hs₁, hs, hφ, h0⟩ ↦
    ⟨hA, hB, hAB, fun p hp ↦
      (chart_zero_mem_filledHull_iff_mem_filledHull hA hB hAB hs₁ hs hφ hp).mp h0⟩,
    fun ⟨hA, hB, hAB, hsub⟩ ↦ ⟨hA, hB, hAB, ?_⟩⟩
  obtain ⟨p, hp⟩ := hB.nonempty_filledHull_sdiff
  obtain ⟨s₁, s₂, g, hs₁, hs, hg⟩ := hB.exists_isBiholomorphicOn
  exact ⟨s₁, s₂, Function.invFunOn g (openAnnulusAt 0 s₁ s₂), hs₁, hs, hg.symm,
    (chart_zero_mem_filledHull_iff_mem_filledHull hA hB hAB hs₁ hs hg.symm hp).mpr (hsub hp)⟩

/-- **Nonempty-Intersection Criterion for Essential Subannuli**. -/
theorem isEssentialSubannulus_iff_inter_nonempty {A B : Set ℂ} :
    IsEssentialSubannulus A B ↔
      IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
        ((TauCeti.filledHull B \ B) ∩ TauCeti.filledHull A).Nonempty := by
  rw [isEssentialSubannulus_iff_filledHull_sdiff_subset]
  exact ⟨fun ⟨hA, hB, hAB, hsub⟩ ↦
      let ⟨p, hp⟩ := hB.nonempty_filledHull_sdiff; ⟨hA, hB, hAB, p, hp, hsub hp⟩,
    fun ⟨hA, hB, hAB, hne⟩ ↦ ⟨hA, hB, hAB,
      hB.isConnected_filledHull_sdiff.isPreconnected.subset_filledHull
        (disjoint_left.mpr fun _ hz hzA ↦ hz.2 (hAB hzA)) hne⟩⟩

/-- **Universal Chart Independence of Essentiality**. -/
theorem IsEssentialSubannulus.zero_mem_filledHull_image {A B : Set ℂ} {s₁ s₂ : ℝ} {φ : ℂ → ℂ}
    (h : IsEssentialSubannulus A B) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hφ : IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂)) :
    0 ∈ TauCeti.filledHull (φ '' A) := by
  obtain ⟨hA, hB, hAB, hsub⟩ := isEssentialSubannulus_iff_filledHull_sdiff_subset.mp h
  obtain ⟨p, hp⟩ := hB.nonempty_filledHull_sdiff
  exact (chart_zero_mem_filledHull_iff_mem_filledHull hA hB hAB hs₁ hs hφ hp).mpr (hsub hp)

/-- Universal-chart characterization of `Complex.IsEssentialSubannulus`. -/
theorem isEssentialSubannulus_iff_forall_biholomorphic {A B : Set ℂ} :
    IsEssentialSubannulus A B ↔
      IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
        ∀ (s₁ s₂ : ℝ) (φ : ℂ → ℂ), 0 < s₁ → s₁ < s₂ →
          IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂) →
          0 ∈ TauCeti.filledHull (φ '' A) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ _ _ hs₁ hs hφ ↦
    h.zero_mem_filledHull_image hs₁ hs hφ⟩, fun ⟨hA, hB, hAB, hforall⟩ ↦ ?_⟩
  obtain ⟨s₁, s₂, g, hs₁, hs, hg⟩ := hB.exists_isBiholomorphicOn
  exact ⟨hA, hB, hAB, s₁, s₂, Function.invFunOn g (openAnnulusAt 0 s₁ s₂), hs₁, hs, hg.symm,
    hforall s₁ s₂ _ hs₁ hs hg.symm⟩

/-- Every conformal annulus is an essential subannulus of itself. -/
theorem IsConformalAnnulus.isEssentialSubannulus_refl {A : Set ℂ} (hA : IsConformalAnnulus A) :
    IsEssentialSubannulus A A :=
  isEssentialSubannulus_iff_filledHull_sdiff_subset.mpr ⟨hA, hA, Subset.rfl, sdiff_subset⟩

/-- Transitivity of `Complex.IsEssentialSubannulus`. -/
theorem IsEssentialSubannulus.trans {A B C : Set ℂ}
    (hAB : IsEssentialSubannulus A B) (hBC : IsEssentialSubannulus B C) :
    IsEssentialSubannulus A C := by
  obtain ⟨hA, _, hsub₁, hfh₁⟩ := isEssentialSubannulus_iff_filledHull_sdiff_subset.mp hAB
  obtain ⟨_, hC, hsub₂, hfh₂⟩ := isEssentialSubannulus_iff_filledHull_sdiff_subset.mp hBC
  exact isEssentialSubannulus_iff_filledHull_sdiff_subset.mpr ⟨hA, hC, hsub₁.trans hsub₂,
    fun z hz ↦ hfh₁ ⟨hfh₂ hz, fun h ↦ hz.2 (hsub₂ h)⟩⟩

/-- Biholomorphisms preserve essential subannuli. -/
theorem IsBiholomorphicOn.isEssentialSubannulus_image {f : ℂ → ℂ} {A B B' : Set ℂ}
    (hf : IsBiholomorphicOn f B B') (h : IsEssentialSubannulus A B) :
    IsEssentialSubannulus (f '' A) B' := by
  obtain ⟨hA, hB, hAB, s₁, s₂, φ, hs₁, hs, hφ, h0⟩ := h
  obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp hf
  have hfA : IsBiholomorphicOn f A (f '' A) :=
    (isBiholomorphicOn_iff_of_isOpen hA.isOpen).mpr
      ⟨hfd.mono hAB, (hbij.injOn.mono hAB).bijOn_image⟩
  have himg_eq : (φ ∘ Function.invFunOn f B) '' (f '' A) = φ '' A := by
    ext w; simp only [mem_image, Function.comp_apply]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hw⟩ ↦
        ⟨z, hz, by rwa [hbij.injOn.leftInvOn_invFunOn (hAB hz)] at hw⟩,
      fun ⟨z, hz, hw⟩ ↦ ⟨f z, ⟨z, hz, rfl⟩, by rwa [hbij.injOn.leftInvOn_invFunOn (hAB hz)]⟩⟩
  exact ⟨hfA.isConformalAnnulus_iff.mp hA, hf.isConformalAnnulus_iff.mp hB,
    (image_mono hAB).trans hbij.image_eq.subset, s₁, s₂, φ ∘ Function.invFunOn f B,
    hs₁, hs, hφ.comp hf.symm, himg_eq ▸ h0⟩

/-- Concentric subannuli `openAnnulusAt c a b ⊆ openAnnulusAt c r₁ r₂` (`0 < r₁ ≤ a < b ≤ r₂`) are
essential subannuli. -/
theorem isEssentialSubannulus_openAnnulusAt (c : ℂ) {r₁ r₂ a b : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ ≤ a) (hab : a < b) (hbr : b ≤ r₂) :
    IsEssentialSubannulus (openAnnulusAt c a b) (openAnnulusAt c r₁ r₂) := by
  have ha : 0 < a := hr₁.trans_le hra
  have hr : r₁ < r₂ := (hra.trans_lt hab).trans_le hbr
  refine ⟨isConformalAnnulus_openAnnulusAt c ha hab, isConformalAnnulus_openAnnulusAt c hr₁ hr,
    fun z hz ↦ mem_openAnnulusAt.mpr ⟨hra.trans_lt (mem_openAnnulusAt.mp hz).1,
      (mem_openAnnulusAt.mp hz).2.trans_le hbr⟩,
    r₁, r₂, fun z ↦ z - c, hr₁, hr, ?_, ?_⟩
  · exact IsBiholomorphicOn.of_inv (g := fun w ↦ c + w)
      (differentiableOn_id.sub (differentiableOn_const c)) (differentiableOn_id.const_add c)
      (fun z hz ↦ by simpa [mem_openAnnulusAt] using hz)
      (fun w hw ↦ by simpa [mem_openAnnulusAt] using hw)
      (fun _ _ ↦ by dsimp; ring) (fun _ _ ↦ by dsimp; ring)
  · have himg : (fun z ↦ z - c) '' openAnnulusAt c a b = openAnnulusAt 0 a b := by
      ext w; simp only [mem_image, mem_openAnnulusAt, sub_zero]
      exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ hz, fun hw ↦ ⟨c + w, by simpa using hw, by ring⟩⟩
    exact himg ▸ center_mem_filledHull_openAnnulusAt 0 ha hab

/-- Positive witness for `Complex.IsEssentialSubannulus`. -/
theorem exists_isEssentialSubannulus : ∃ A B : Set ℂ, A ≠ B ∧ IsEssentialSubannulus A B := by
  refine ⟨openAnnulusAt 0 1 2, openAnnulusAt 0 1 4, fun heq ↦ ?_,
    isEssentialSubannulus_openAnnulusAt 0 zero_lt_one le_rfl one_lt_two (by norm_num)⟩
  have h3 : (3 : ℂ) ∈ openAnnulusAt 0 1 2 := heq ▸ by simp [mem_openAnnulusAt]; norm_num
  simp [mem_openAnnulusAt] at h3; linarith

/-- Off-center subannulus `openAnnulusAt (5 / 2) (1 / 4) (1 / 2) ⊆ openAnnulusAt 0 1 4` is not
essential. -/
theorem not_isEssentialSubannulus_offCenter :
    IsConformalAnnulus (openAnnulusAt (5 / 2 : ℂ) (1 / 4) (1 / 2)) ∧
      IsConformalAnnulus (openAnnulusAt 0 1 4) ∧
      openAnnulusAt (5 / 2 : ℂ) (1 / 4) (1 / 2) ⊆ openAnnulusAt 0 1 4 ∧
      ¬ IsEssentialSubannulus (openAnnulusAt (5 / 2 : ℂ) (1 / 4) (1 / 2))
          (openAnnulusAt 0 1 4) := by
  refine ⟨isConformalAnnulus_openAnnulusAt _ (by norm_num) (by norm_num),
    isConformalAnnulus_openAnnulusAt 0 zero_lt_one (by norm_num), fun z hz ↦ ?_, fun hess ↦ ?_⟩
  · rw [mem_openAnnulusAt] at hz; rw [mem_openAnnulusAt, sub_zero]
    have hnc : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by norm_num
    have h1 := norm_sub_norm_le (5 / 2 : ℂ) (5 / 2 - z)
    rw [hnc, sub_sub_self, norm_sub_rev] at h1
    have h2 : ‖z‖ ≤ ‖z - 5 / 2‖ + 5 / 2 := by simpa [hnc] using norm_add_le (z - 5 / 2) (5 / 2 : ℂ)
    exact ⟨by linarith [hz.2], by linarith [hz.2]⟩
  · have h0 := hess.zero_mem_filledHull_image zero_lt_one (by norm_num)
      (isBiholomorphicOn_id (openAnnulusAt 0 1 4))
    rw [image_id] at h0
    have hball : openAnnulusAt (5 / 2 : ℂ) (1 / 4) (1 / 2) ⊆ closedBall (5 / 2 : ℂ) (1 / 2) :=
      fun z hz ↦ mem_closedBall.mpr (dist_eq_norm z _ ▸ (mem_openAnnulusAt.mp hz).2.le)
    have hfh_sub : TauCeti.filledHull (openAnnulusAt (5 / 2 : ℂ) (1 / 4) (1 / 2)) ⊆
        closedBall (5 / 2 : ℂ) (1 / 2) := by
      rw [← TauCeti.filledHull_sphere (5 / 2 : ℂ) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (TauCeti.filledHull_mono hball).trans_eq
        (TauCeti.filledHull_sphere (5 / 2 : ℂ) (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
          filledHull_filledHull isBounded_sphere)
    have h0_cb := mem_closedBall.mp (hfh_sub h0)
    rw [dist_zero_left] at h0_cb; norm_num at h0_cb

/-- Negative witness for `Complex.IsEssentialSubannulus` among genuine conformal subannuli. -/
theorem exists_not_isEssentialSubannulus :
    ∃ A B : Set ℂ, IsConformalAnnulus A ∧ IsConformalAnnulus B ∧ A ⊆ B ∧
      ¬ IsEssentialSubannulus A B := ⟨_, _, not_isEssentialSubannulus_offCenter⟩

/-! ### 3. Grötzsch Superadditivity and Monotonicity of `ringModulus` -/

private lemma image_openAnnulusAt_eq_inter_filledHull {B_sub : Set ℂ} {r₁ r₂ a b : ℝ} {g : ℂ → ℂ}
    (hr₁ : 0 < r₁) (ha : r₁ < a) (hab : a < b) (hb : b < r₂)
    (hg : IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) B_sub)
    (horient : ∀ τ ∈ Ioo r₁ r₂,
      g '' openAnnulusAt 0 r₁ τ ⊆ TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
      g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ) :
    (TauCeti.filledHull (g '' sphere 0 b) \ (g '' sphere 0 b)) ∩
        (TauCeti.filledHull (g '' sphere 0 a))ᶜ =
      g '' openAnnulusAt 0 a b := by
  have ha_mem : a ∈ Ioo r₁ r₂ := ⟨ha, hab.trans hb⟩
  have hb_mem : b ∈ Ioo r₁ r₂ := ⟨ha.trans hab, hb⟩
  obtain ⟨_, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  refine Subset.antisymm (fun z ⟨hzb, hza⟩ ↦ ?_) (fun z ⟨w, hw, hwz⟩ ↦ ?_)
  · have hzB : z ∈ B_sub := by
      by_contra hz_not
      have hz_fh : z ∈ TauCeti.filledHull B_sub :=
        (mem_filledHull_conformalAnnulus_iff_sphere hr₁ hb_mem hg hz_not).mpr hzb.1
      exact hza ((mem_filledHull_conformalAnnulus_iff_sphere hr₁ ha_mem hg hz_not).mp hz_fh)
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hzB
    rw [mem_openAnnulusAt, sub_zero] at hw
    refine ⟨w, mem_openAnnulusAt.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [sub_zero]; by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · exact hza (TauCeti.subset_filledHull ⟨w, by simp [heq], rfl⟩)
      · exact hza (((horient a ha_mem).1 ⟨w, mem_openAnnulusAt.mpr ⟨by simpa using hw.1,
          by simpa using hlt⟩, rfl⟩).1)
    · rw [sub_zero]; by_contra hge; push Not at hge
      rcases hge.eq_or_lt with rfl | hgt
      · exact hzb.2 ⟨w, by simp, rfl⟩
      · exact (horient b hb_mem).2 ⟨w, mem_openAnnulusAt.mpr ⟨by simpa using hgt,
          by simpa using hw.2⟩, rfl⟩ hzb.1
  · rw [mem_openAnnulusAt, sub_zero] at hw
    subst hwz
    exact ⟨(horient b hb_mem).1 ⟨w, mem_openAnnulusAt.mpr ⟨by simpa using ha.trans hw.1,
        by simpa using hw.2⟩, rfl⟩,
      (horient a ha_mem).2 ⟨w, mem_openAnnulusAt.mpr ⟨by simpa using hw.1,
        by simpa using hw.2.trans hb⟩, rfl⟩⟩

private lemma image_repr_sphere_zero (r : ℝ) :
    orthonormalBasisOneI.repr '' sphere (0 : ℂ) r = sphere 0 r := by
  let ι := orthonormalBasisOneI.repr
  ext x; simp only [mem_image, mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨z, hz, hx⟩ ↦ hx ▸ (ι.norm_map z).trans hz,
    fun hx ↦ ⟨ι.symm x, (ι.symm.norm_map x).trans hx, ι.apply_symm_apply x⟩⟩

private lemma curveFamilyMinorized_and_modulus_subannulus {B_sub : Set ℂ}
    {s₁ s₂ r₁ r₂ a b ε : ℝ} {g : ℂ → ℂ}
    (hs₁ : 0 < s₁) (hε : ε ∈ Ioo 0 ((s₂ - s₁) / 2))
    (hr₁ : 0 < r₁) (ha : r₁ < a) (hab : a < b) (hb : b < r₂)
    (hg : IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) B_sub)
    (hB_sub : B_sub ⊆ openAnnulusAt 0 s₁ s₂)
    (h0_fh : (0 : ℂ) ∈ TauCeti.filledHull B_sub)
    (horient : ∀ τ ∈ Ioo r₁ r₂,
      g '' openAnnulusAt 0 r₁ τ ⊆ TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
      g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ)
    (hK_sub : g '' closedAnnulusAt 0 a b ⊆ openAnnulusAt 0 (s₁ + ε) (s₂ - ε)) :
    let ι := orthonormalBasisOneI.repr
    let Γ_sub := connectingCurves (ι '' (g '' sphere 0 a)) (ι '' (g '' sphere 0 b))
      (ι '' (g '' openAnnulusAt 0 a b))
    IsCurveFamilySupportedIn (ι '' B_sub) Γ_sub ∧
      CurveFamilyMinorized
        (connectingCurves (sphere 0 (s₁ + ε)) (sphere 0 (s₂ - ε))
          (sphericalRing (s₁ + ε) (s₂ - ε) 0)) Γ_sub ∧
      PaperLib.MeasureTheory.conformalModulusExt 2 Γ_sub =
        ENNReal.ofReal (MeasureTheory.unitSphereArea 2 / Real.log (b / a)) := by
  intro ι Γ_sub
  have ha_mem : a ∈ Ioo r₁ r₂ := ⟨ha, hab.trans hb⟩
  have hb_mem : b ∈ Ioo r₁ r₂ := ⟨ha.trans hab, hb⟩
  have ha_pos : 0 < a := hr₁.trans ha
  have hs1e : 0 < s₁ + ε := add_pos hs₁ hε.1
  have hs2e : s₁ + ε < s₂ - ε := by linarith [hε.2]
  obtain ⟨hgd, hbij, -⟩ := isBiholomorphicOn_iff.mp hg
  let Ja := g '' sphere 0 a
  let Jb := g '' sphere 0 b
  have hJa_jord : TauCeti.IsJordanCurve Ja :=
    (TauCeti.isJordanCurve_sphere 0 ha_pos).image
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt ha_mem))
      (hbij.injOn.mono (sphere_subset_openAnnulusAt ha_mem))
  have hJb_jord : TauCeti.IsJordanCurve Jb :=
    (TauCeti.isJordanCurve_sphere 0 (ha_pos.trans hab)).image
      (hgd.continuousOn.mono (sphere_subset_openAnnulusAt hb_mem))
      (hbij.injOn.mono (sphere_subset_openAnnulusAt hb_mem))
  have hJa_sub_cl : Ja ⊆ g '' closedAnnulusAt 0 a b :=
    image_mono fun z hz ↦ mem_closedAnnulusAt.mpr
      ⟨by simp [mem_sphere_zero_iff_norm.mp hz],
       by simpa [mem_sphere_zero_iff_norm.mp hz] using hab.le⟩
  have hJb_sub_cl : Jb ⊆ g '' closedAnnulusAt 0 a b :=
    image_mono fun z hz ↦ mem_closedAnnulusAt.mpr
      ⟨by simpa [mem_sphere_zero_iff_norm.mp hz] using hab.le,
       by simp [mem_sphere_zero_iff_norm.mp hz]⟩
  have hJa_ann : Ja ⊆ openAnnulusAt 0 (s₁ + ε) (s₂ - ε) := hJa_sub_cl.trans hK_sub
  have hJb_ann : Jb ⊆ openAnnulusAt 0 (s₁ + ε) (s₂ - ε) := hJb_sub_cl.trans hK_sub
  have h0_not_B : (0 : ℂ) ∉ B_sub := fun h0 ↦ by
    have hmem := hB_sub h0; rw [mem_openAnnulusAt, sub_zero, norm_zero] at hmem; linarith [hmem.1]
  have h0_Ja : (0 : ℂ) ∈ TauCeti.filledHull Ja :=
    (mem_filledHull_conformalAnnulus_iff_sphere hr₁ ha_mem hg h0_not_B).mp h0_fh
  have hcb_Ja : closedBall 0 (s₁ + ε) ⊆ TauCeti.filledHull Ja :=
    (convex_closedBall (0 : ℂ) (s₁ + ε)).isPreconnected.subset_filledHull
      (disjoint_left.mpr fun z hz hzJa ↦ by
        have hgt := (mem_openAnnulusAt.mp (hJa_ann hzJa)).1
        rw [sub_zero] at hgt; exact hgt.not_ge (mem_closedBall_zero_iff.mp hz))
      ⟨0, mem_closedBall_self hs1e.le, h0_Ja⟩
  have hfhJa_ball : TauCeti.filledHull Ja ⊆ ball 0 (s₂ - ε) :=
    (isConformalDisk_ball 0 (hs1e.trans hs2e)).filledHull_subset_of_subset
      (fun z hz ↦ mem_ball_zero_iff.mpr (by simpa using (mem_openAnnulusAt.mp (hJa_ann hz)).2))
  have hfhJb_ball : TauCeti.filledHull Jb ⊆ ball 0 (s₂ - ε) :=
    (isConformalDisk_ball 0 (hs1e.trans hs2e)).filledHull_subset_of_subset
      (fun z hz ↦ mem_ball_zero_iff.mpr (by simpa using (mem_openAnnulusAt.mp (hJb_ann hz)).2))
  refine ⟨?_, ?_, ?_⟩
  · exact isCurveFamilySupportedIn_connectingCurves
      (image_mono ((image_mono (sphere_subset_openAnnulusAt ha_mem)).trans hbij.image_eq.subset))
      (image_mono ((image_mono (sphere_subset_openAnnulusAt hb_mem)).trans hbij.image_eq.subset))
      (image_mono ((image_mono fun z hz ↦ mem_openAnnulusAt.mpr
        ⟨ha.trans (mem_openAnnulusAt.mp hz).1, (mem_openAnnulusAt.mp hz).2.trans hb⟩).trans
        hbij.image_eq.subset))
  · let zE : EuclideanSpace ℝ (Fin 2) := 0
    let A₁ := ι '' (TauCeti.filledHull Ja)ᶜ
    let A₂ := ι '' (TauCeti.filledHull Jb \ Jb)
    have hA₁o : IsOpen A₁ :=
      ι.toHomeomorph.isOpenMap _ hJa_jord.isClosed.isClosed_filledHull.isOpen_compl
    have hA₂o : IsOpen A₂ :=
      ι.toHomeomorph.isOpenMap _ hJb_jord.isClosed.isOpen_filledHull_sdiff
    have hfr₁ : frontier A₁ = ι '' Ja := by
      change frontier (ι.toHomeomorph '' (TauCeti.filledHull Ja)ᶜ) = ι.toHomeomorph '' Ja
      rw [← ι.toHomeomorph.image_frontier, frontier_compl, hJa_jord.frontier_filledHull]
    have hfr₂ : frontier A₂ = ι '' Jb := by
      change frontier (ι.toHomeomorph '' (TauCeti.filledHull Jb \ Jb)) = ι.toHomeomorph '' Jb
      rw [← ι.toHomeomorph.image_frontier, hJb_jord.frontier_filledHull_sdiff]
    have hm₀ : CurveFamilyMinorized
        (connectingCurves (sphere zE (s₁ + ε)) (sphere zE (s₂ - ε))
          (sphericalRing (s₁ + ε) (s₂ - ε) zE))
        (connectingCurves (sphere zE (s₁ + ε)) (sphere zE (s₂ - ε)) univ) :=
      curveFamilyMinorized_connectingCurves_mono Subset.rfl Subset.rfl (subset_univ _)
    have hm₁ := curveFamilyMinorized_connectingCurves_entrance
      (E := sphere zE (s₁ + ε)) (F := sphere zE (s₂ - ε)) (D := univ) hA₁o
      (disjoint_left.mpr fun x hx ⟨z, hz, hxz⟩ ↦ by
        rw [show zE = 0 from rfl, ← image_repr_sphere_zero] at hx; obtain ⟨w, hw, hwx⟩ := hx
        exact hz (ι.injective (hwx.trans hxz.symm) ▸ hcb_Ja (sphere_subset_closedBall hw)))
      (fun x hx ↦ by
        rw [show zE = 0 from rfl, ← image_repr_sphere_zero] at hx; obtain ⟨w, hw, rfl⟩ := hx
        exact ⟨w, fun hfh ↦ (mem_ball.mp (hfhJa_ball hfh)).ne (mem_sphere.mp hw), rfl⟩)
    rw [hfr₁, inter_univ] at hm₁
    have hJa_Jb : Ja ⊆ TauCeti.filledHull Jb \ Jb :=
      (image_mono fun z hz ↦ mem_openAnnulusAt.mpr
        ⟨by simpa [mem_sphere_zero_iff_norm.mp hz] using ha,
         by simpa [mem_sphere_zero_iff_norm.mp hz] using hab⟩).trans (horient b hb_mem).1
    have hm₂ := curveFamilyMinorized_connectingCurves_exit
      (E := ι '' Ja) (F := sphere zE (s₂ - ε)) (D := A₁) hA₂o (image_mono hJa_Jb)
      (disjoint_left.mpr fun x hx ⟨z, hz, hxz⟩ ↦ by
        rw [show zE = 0 from rfl, ← image_repr_sphere_zero] at hx; obtain ⟨w, hw, hwx⟩ := hx
        have hwz := ι.injective (hwx.trans hxz.symm)
        exact (mem_ball.mp (hfhJb_ball (hwz.symm ▸ hz.1))).ne (mem_sphere.mp hw))
    have hinter : A₂ ∩ A₁ = ι '' (g '' openAnnulusAt 0 a b) := by
      rw [← image_inter ι.injective,
        image_openAnnulusAt_eq_inter_filledHull hr₁ ha hab hb hg horient]
    rw [hfr₂, hinter] at hm₂
    exact hm₀.trans (hm₁.trans hm₂)
  · let zE : EuclideanSpace ℝ (Fin 2) := 0
    have hqc := hg.isQuasiconformalMapOn_one (isOpen_openAnnulusAt 0 r₁ r₂)
    rw [image_orthonormalBasisOneI_openAnnulusAt, map_zero] at hqc
    rcases MeasureTheory.isQuasiconformalMapOn_iff.mp hqc with ⟨_, _, _, hbij_e, hcf_e, hcg_e, hmod⟩
    let ge := ι ∘ g ∘ ι.symm
    let Γ₀ := connectingCurves (sphere zE a) (sphere zE b) (sphericalRing a b zE)
    have hSa : sphere zE a ⊆ sphericalRing r₁ r₂ zE := fun x hx ↦
      mem_sphericalRing_iff.mpr (by rw [mem_sphere.mp hx]; exact ha_mem)
    have hSb : sphere zE b ⊆ sphericalRing r₁ r₂ zE := fun x hx ↦
      mem_sphericalRing_iff.mpr (by rw [mem_sphere.mp hx]; exact hb_mem)
    have hSab : sphericalRing a b zE ⊆ sphericalRing r₁ r₂ zE :=
      fun x hx ↦ mem_sphericalRing_iff.mpr
        ⟨ha.trans (mem_sphericalRing_iff.mp hx).1, (mem_sphericalRing_iff.mp hx).2.trans hb⟩
    have hsupp₀ : IsCurveFamilySupportedIn (sphericalRing r₁ r₂ zE) Γ₀ :=
      isCurveFamilySupportedIn_connectingCurves hSa hSb hSab
    have hpush_eq := MeasureTheory.conformalModulusExt_pushforward_connectingCurves
      hbij_e hcf_e hcg_e hSa hSb hSab
    have hge_img : ∀ S : Set ℂ, ge '' (ι '' S) = ι '' (g '' S) := fun S ↦ by
      ext y; simp only [ge, mem_image, Function.comp_apply]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨g z, ⟨z, hz, rfl⟩, by simpa using hy⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨ι z, ⟨z, hz, rfl⟩, by simpa using hy⟩⟩
    have hsr_eq : sphericalRing a b zE = ι '' openAnnulusAt 0 a b := by
      simpa [zE] using (image_orthonormalBasisOneI_openAnnulusAt 0 a b).symm
    have hΓ_eq : connectingCurves (ge '' sphere zE a) (ge '' sphere zE b)
        (ge '' sphericalRing a b zE) = Γ_sub := by
      rw [show zE = 0 from rfl, ← image_repr_sphere_zero a, ← image_repr_sphere_zero b]
      change connectingCurves (ge '' (ι '' sphere 0 a)) (ge '' (ι '' sphere 0 b))
        (ge '' sphericalRing a b zE) = Γ_sub
      rw [hsr_eq, hge_img, hge_img, hge_img]
    have hbd := hmod Γ₀ hsupp₀
    simp only [ENNReal.ofReal_one, one_mul] at hbd
    rw [← hΓ_eq, ← hpush_eq]
    exact ((le_antisymm hbd.2 hbd.1).trans
      (MeasureTheory.conformalModulusExt_sphericalRing (n := 2) (by omega) zE ha_pos hab)).trans
      (by simp)

/-- **Grötzsch's Superadditivity of Ring Modulus**: if `(A i)_{i ∈ I}` is a finite family of
pairwise disjoint essential subannuli of `B`, then `∑ i ∈ I, ringModulus (A i) ≤ ringModulus B`. -/
theorem sum_ringModulus_le {ι : Type*} (I : Finset ι) {A : ι → Set ℂ} {B : Set ℂ}
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hess : ∀ i ∈ I, IsEssentialSubannulus (A i) B) :
    ∑ i ∈ I, ringModulus (A i) ≤ ringModulus B := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp [ringModulus_nonneg B]
  have hB : IsConformalAnnulus B := (hess i₀ hi₀).2.1
  obtain ⟨s₁, s₂, gB, hs₁, hs, hgB⟩ := hB.exists_isBiholomorphicOn
  let φ := Function.invFunOn gB (openAnnulusAt 0 s₁ s₂)
  have hφ : IsBiholomorphicOn φ B (openAnnulusAt 0 s₁ s₂) := hgB.symm
  obtain ⟨_, hφbij, -⟩ := isBiholomorphicOn_iff.mp hφ
  have hB_mod : ringModulus B = (2 * π)⁻¹ * Real.log (s₂ / s₁) :=
    ringModulus_eq_of_isConformalAnnulusWith (isConformalAnnulusWith_iff.mpr ⟨hs₁, hs, gB, hgB⟩)
  have hex_i : ∀ j : I, ∃ (r₁ r₂ : ℝ) (g : ℂ → ℂ), 0 < r₁ ∧ r₁ < r₂ ∧
      IsBiholomorphicOn g (openAnnulusAt 0 r₁ r₂) (φ '' A j.val) ∧
      (∀ τ ∈ Ioo r₁ r₂,
        g '' openAnnulusAt 0 r₁ τ ⊆ TauCeti.filledHull (g '' sphere 0 τ) \ (g '' sphere 0 τ) ∧
        g '' openAnnulusAt 0 τ r₂ ⊆ (TauCeti.filledHull (g '' sphere 0 τ))ᶜ) := fun j ↦
    exists_oriented_annulus_param_all (hφ.isEssentialSubannulus_image (hess j.val j.property)).1
  choose ri₁ ri₂ gi hri₁ hri hgi horient using hex_i
  have hAi_mod : ∀ j : I, ringModulus (A j.val) = (2 * π)⁻¹ * Real.log (ri₂ j / ri₁ j) := fun j ↦ by
    have hφA : IsBiholomorphicOn φ (A j.val) (φ '' A j.val) :=
      (isBiholomorphicOn_iff_of_isOpen (hess j.val j.property).1.isOpen).mpr
        ⟨(isBiholomorphicOn_iff.mp hφ).1.mono (hess j.val j.property).2.2.1,
          (hφbij.injOn.mono (hess j.val j.property).2.2.1).bijOn_image⟩
    exact hφA.ringModulus_eq.trans (ringModulus_eq_of_isConformalAnnulusWith
      (isConformalAnnulusWith_iff.mpr ⟨hri₁ j, hri j, gi j, hgi j⟩))
  let ai : I → ℕ → ℝ := fun j k ↦ ri₁ j + (ri₂ j - ri₁ j) / (3 * ((k : ℝ) + 1))
  let bi : I → ℕ → ℝ := fun j k ↦ ri₂ j - (ri₂ j - ri₁ j) / (3 * ((k : ℝ) + 1))
  have hab_props : ∀ (j : I) (k : ℕ),
      ri₁ j < ai j k ∧ ai j k < bi j k ∧ bi j k < ri₂ j := fun j k ↦ by
    have hd : 0 < ri₂ j - ri₁ j := sub_pos.mpr (hri j)
    have hden : (3 : ℝ) ≤ 3 * ((k : ℝ) + 1) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hpos : 0 < (ri₂ j - ri₁ j) / (3 * ((k : ℝ) + 1)) := div_pos hd (by linarith)
    have hlt3 : (ri₂ j - ri₁ j) / (3 * ((k : ℝ) + 1)) ≤ (ri₂ j - ri₁ j) / 3 :=
      div_le_div_of_nonneg_left hd.le (by norm_num) hden
    exact ⟨by dsimp [ai]; linarith, by dsimp [ai, bi]; linarith, by dsimp [bi]; linarith⟩
  have hstep : ∀ k : ℕ,
      (∑ j : I, (2 * π)⁻¹ * Real.log (bi j k / ai j k)) ≤ (2 * π)⁻¹ * Real.log (s₂ / s₁) := by
    intro k
    let Kj : I → Set ℂ := fun j ↦ gi j '' closedAnnulusAt 0 (ai j k) (bi j k)
    have hKj_comp : ∀ j : I, IsCompact (Kj j) := fun j ↦ by
      obtain ⟨ha1, hab, hb2⟩ := hab_props j k
      exact (isCompact_closedAnnulusAt 0 (ai j k) (bi j k)).image_of_continuousOn
        ((isBiholomorphicOn_iff.mp (hgi j)).1.continuousOn.mono fun z hz ↦
          mem_openAnnulusAt.mpr ⟨ha1.trans_le (mem_closedAnnulusAt.mp hz).1,
            (mem_closedAnnulusAt.mp hz).2.trans_lt hb2⟩)
    have hKj_sub : ∀ j : I, Kj j ⊆ openAnnulusAt 0 s₁ s₂ := fun j ↦ by
      obtain ⟨ha1, _, hb2⟩ := hab_props j k
      exact ((image_mono fun z hz ↦ mem_openAnnulusAt.mpr
          ⟨ha1.trans_le (mem_closedAnnulusAt.mp hz).1,
           (mem_closedAnnulusAt.mp hz).2.trans_lt hb2⟩).trans
        (isBiholomorphicOn_iff.mp (hgi j)).2.1.image_eq.subset).trans
        ((image_mono (hess j.val j.property).2.2.1).trans hφbij.image_eq.subset)
    let Kall : Set ℂ := ⋃ j : I, Kj j
    have hKall_comp : IsCompact Kall := isCompact_iUnion hKj_comp
    have hKall_sub : Kall ⊆ openAnnulusAt 0 s₁ s₂ := iUnion_subset hKj_sub
    have hKall_ne : Kall.Nonempty := by
      let j₀ : I := ⟨i₀, hi₀⟩
      obtain ⟨ha1, hab, _⟩ := hab_props j₀ k
      have ha_pos : 0 < ai j₀ k := (hri₁ j₀).trans ha1
      refine ⟨gi j₀ (ai j₀ k : ℂ), mem_iUnion.mpr ⟨j₀, (ai j₀ k : ℂ), ?_, rfl⟩⟩
      rw [mem_closedAnnulusAt, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
      exact ⟨le_rfl, hab.le⟩
    obtain ⟨z_min, hz_min, hmin⟩ := hKall_comp.exists_isMinOn hKall_ne continuous_norm.continuousOn
    obtain ⟨z_max, hz_max, hmax⟩ := hKall_comp.exists_isMaxOn hKall_ne continuous_norm.continuousOn
    have hm_gt : s₁ < ‖z_min‖ := by
      simpa using (mem_openAnnulusAt.mp (hKall_sub hz_min)).1
    have hM_lt : ‖z_max‖ < s₂ := by
      simpa using (mem_openAnnulusAt.mp (hKall_sub hz_max)).2
    let ε := min (min (‖z_min‖ - s₁) (s₂ - ‖z_max‖)) ((s₂ - s₁) / 2) / 2
    have hmin_pos : 0 < min (min (‖z_min‖ - s₁) (s₂ - ‖z_max‖)) ((s₂ - s₁) / 2) :=
      lt_min (lt_min (sub_pos.mpr hm_gt) (sub_pos.mpr hM_lt)) (half_pos (sub_pos.mpr hs))
    have hε : ε ∈ Ioo 0 ((s₂ - s₁) / 2) := ⟨half_pos hmin_pos,
      (half_lt_self hmin_pos).trans_le (min_le_right _ _)⟩
    have hKj_ε : ∀ j : I, Kj j ⊆ openAnnulusAt 0 (s₁ + ε) (s₂ - ε) := fun j z hz ↦ by
      have hzK : z ∈ Kall := mem_iUnion.mpr ⟨j, hz⟩
      have h1 : ‖z_min‖ ≤ ‖z‖ := isMinOn_iff.mp hmin z hzK
      have h2 : ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hmax z hzK
      have hmin0 := min_le_left (min (‖z_min‖ - s₁) (s₂ - ‖z_max‖)) ((s₂ - s₁) / 2)
      have he1 : 2 * ε ≤ ‖z_min‖ - s₁ := by
        have := hmin0.trans (min_le_left (‖z_min‖ - s₁) (s₂ - ‖z_max‖))
        dsimp [ε]; linarith
      have he2 : 2 * ε ≤ s₂ - ‖z_max‖ := by
        have := hmin0.trans (min_le_right (‖z_min‖ - s₁) (s₂ - ‖z_max‖))
        dsimp [ε]; linarith
      exact mem_openAnnulusAt.mpr ⟨by rw [sub_zero]; linarith [hε.1],
        by rw [sub_zero]; linarith [hε.1]⟩
    let e := orthonormalBasisOneI.repr
    let zE : EuclideanSpace ℝ (Fin 2) := 0
    let Uj : I → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ e '' (φ '' A j.val)
    let Γj : I → Set (ℝ → EuclideanSpace ℝ (Fin 2)) := fun j ↦
      connectingCurves (e '' (gi j '' sphere 0 (ai j k))) (e '' (gi j '' sphere 0 (bi j k)))
        (e '' (gi j '' openAnnulusAt 0 (ai j k) (bi j k)))
    let Γε := connectingCurves (sphere zE (s₁ + ε)) (sphere zE (s₂ - ε))
      (sphericalRing (s₁ + ε) (s₂ - ε) zE)
    have hsub_props : ∀ j : I, IsCurveFamilySupportedIn (Uj j) (Γj j) ∧
        CurveFamilyMinorized Γε (Γj j) ∧
        PaperLib.MeasureTheory.conformalModulusExt 2 (Γj j) =
          ENNReal.ofReal (MeasureTheory.unitSphereArea 2 / Real.log (bi j k / ai j k)) := fun j ↦ by
      obtain ⟨ha1, hab, hb2⟩ := hab_props j k
      have hess_j := hφ.isEssentialSubannulus_image (hess j.val j.property)
      exact curveFamilyMinorized_and_modulus_subannulus hs₁ hε (hri₁ j) ha1 hab hb2 (hgi j)
        hess_j.2.2.1 (hess j.val j.property |>.zero_mem_filledHull_image hs₁ hs hφ) (horient j)
            (hKj_ε j)
    have hdisj_U : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint Uj := by
      intro j₁ _ j₂ _ hne
      refine disjoint_left.mpr ?_
      rintro x ⟨w₁, ⟨z₁, hz₁, hw₁⟩, hx₁⟩ ⟨w₂, ⟨z₂, hz₂, hw₂⟩, hx₂⟩
      have hφeq : φ z₁ = φ z₂ := hw₁.trans ((e.injective (hx₁.trans hx₂.symm)).trans hw₂.symm)
      have hzeq : z₁ = z₂ := hφbij.injOn ((hess j₁.val j₁.property).2.2.1 hz₁)
        ((hess j₂.val j₂.property).2.2.1 hz₂) hφeq
      exact disjoint_left.mp (hdisj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)) hz₁
          (hzeq ▸ hz₂)
    have hmeas_U : ∀ j ∈ (Finset.univ : Finset I), MeasurableSet (Uj j) := fun j _ ↦
      (e.toHomeomorph.isOpenMap _ (hφ.isEssentialSubannulus_image (hess j.val j.property)).1.isOpen
        |>.measurableSet)
    have hω_pos : 0 < MeasureTheory.unitSphereArea 2 := MeasureTheory.unitSphereArea_pos Nat.two_pos
    have hΓj_mod : ∀ j : I, PaperLib.MeasureTheory.conformalModulus 2 (Γj j) =
        MeasureTheory.unitSphereArea 2 / Real.log (bi j k / ai j k) ∧
        0 < PaperLib.MeasureTheory.conformalModulus 2 (Γj j) ∧
        PaperLib.MeasureTheory.conformalModulusExt 2 (Γj j) ≠ ⊤ := fun j ↦ by
      obtain ⟨ha1, hab, _⟩ := hab_props j k
      have hlog : 0 < Real.log (bi j k / ai j k) :=
        Real.log_pos ((one_lt_div ((hri₁ j).trans ha1)).mpr hab)
      have hval : PaperLib.MeasureTheory.conformalModulus 2 (Γj j) =
          MeasureTheory.unitSphereArea 2 / Real.log (bi j k / ai j k) := by
        rw [PaperLib.MeasureTheory.conformalModulus_eq_toReal, (hsub_props j).2.2,
          ENNReal.toReal_ofReal (div_nonneg hω_pos.le hlog.le)]
      exact ⟨hval, hval ▸ div_pos hω_pos hlog, (hsub_props j).2.2 ▸ ENNReal.ofReal_ne_top⟩
    have hs1e : 0 < s₁ + ε := add_pos hs₁ hε.1
    have hs2e : s₁ + ε < s₂ - ε := by linarith [hε.2]
    have hlog_ε : 0 < Real.log ((s₂ - ε) / (s₁ + ε)) := Real.log_pos ((one_lt_div hs1e).mpr hs2e)
    have hΓε_mod : PaperLib.MeasureTheory.conformalModulus 2 Γε =
        MeasureTheory.unitSphereArea 2 / Real.log ((s₂ - ε) / (s₁ + ε)) :=
      (MeasureTheory.conformalModulus_sphericalRing (n := 2) (by omega) zE hs1e hs2e).trans
        (by simp)
    have hpar := MeasureTheory.sum_inv_conformalModulus_le_inv Finset.univ hdisj_U hmeas_U
      (fun j _ ↦ (hsub_props j).1) (fun j _ ↦ (hsub_props j).2.1)
      (fun j _ ↦ (hΓj_mod j).2.1) (fun j _ ↦ (hΓj_mod j).2.2)
      (hΓε_mod ▸ div_pos hω_pos hlog_ε)
    have hlhs : (∑ j : I, (PaperLib.MeasureTheory.conformalModulus 2 (Γj j))⁻¹) =
        (MeasureTheory.unitSphereArea 2)⁻¹ * ∑ j : I, Real.log (bi j k / ai j k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hΓj_mod j).1, inv_div, div_eq_inv_mul]
    rw [hlhs, hΓε_mod, inv_div, div_eq_inv_mul] at hpar
    have hsum_log : (∑ j : I, Real.log (bi j k / ai j k)) ≤ Real.log (s₂ / s₁) :=
      (le_of_mul_le_mul_left hpar (inv_pos.mpr hω_pos)).trans
        (Real.log_le_log (div_pos (hs1e.trans hs2e) hs1e)
          ((div_le_div_iff₀ hs1e hs₁).mpr (by nlinarith [hs, hs₁, hε.1])))
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum_log (inv_nonneg.mpr (by positivity))
  have htj : ∀ j : I, Tendsto (fun k : ℕ ↦ (2 * π)⁻¹ * Real.log (bi j k / ai j k))
      atTop (𝓝 ((2 * π)⁻¹ * Real.log (ri₂ j / ri₁ j))) := fun j ↦ by
    refine Tendsto.const_mul _ ?_
    have h0 : Tendsto (fun k : ℕ ↦ (ri₂ j - ri₁ j) / (3 * ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    have ha_t : Tendsto (ai j) atTop (𝓝 (ri₁ j)) := by simpa [ai] using tendsto_const_nhds.add h0
    have hb_t : Tendsto (bi j) atTop (𝓝 (ri₂ j)) := by simpa [bi] using tendsto_const_nhds.sub h0
    exact (Real.continuousAt_log (div_pos ((hri₁ j).trans (hri j)) (hri₁ j)).ne').tendsto.comp
      (hb_t.div ha_t (hri₁ j).ne')
  have hsum_tend : ∀ (S : Finset I),
      Tendsto (fun k : ℕ ↦ ∑ j ∈ S, (2 * π)⁻¹ * Real.log (bi j k / ai j k))
        atTop (𝓝 (∑ j ∈ S, (2 * π)⁻¹ * Real.log (ri₂ j / ri₁ j))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simpa [Finset.sum_insert hj] using (htj j).add ih
  have hlim := le_of_tendsto' (hsum_tend Finset.univ) hstep
  have hsum_eq : ∑ i ∈ I, ringModulus (A i) = ∑ j : I, (2 * π)⁻¹ * Real.log (ri₂ j / ri₁ j) := by
    rw [← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun j _ ↦ hAi_mod j
  exact (hsum_eq.trans_le hlim).trans_eq hB_mod.symm

/-- Binary Grötzsch superadditivity for two disjoint essential subannuli `A₁, A₂` of `B`. -/
theorem ringModulus_add_le {A₁ A₂ B : Set ℂ} (hdisj : Disjoint A₁ A₂)
    (h₁ : IsEssentialSubannulus A₁ B) (h₂ : IsEssentialSubannulus A₂ B) :
    ringModulus A₁ + ringModulus A₂ ≤ ringModulus B := by
  let F : Fin 2 → Set ℂ := ![A₁, A₂]
  have hpd : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint F := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j
    · contradiction
    · exact hdisj
    · exact hdisj.symm
    · contradiction
  have hess : ∀ i ∈ (Finset.univ : Finset (Fin 2)), IsEssentialSubannulus (F i) B := by
    intro i _; fin_cases i <;> assumption
  simpa [Fin.sum_univ_two, F] using sum_ringModulus_le Finset.univ hpd hess

/-- **Monotonicity of Ring Modulus on Essential Subannuli**: if `IsEssentialSubannulus A B`, then
`ringModulus A ≤ ringModulus B`. -/
theorem IsEssentialSubannulus.ringModulus_le {A B : Set ℂ} (h : IsEssentialSubannulus A B) :
    ringModulus A ≤ ringModulus B := by
  simpa using sum_ringModulus_le ({()} : Finset Unit) (A := fun _ ↦ A) (by simp) (fun _ _ ↦ h)

/-- Concentric radial splitting attains equality in Grötzsch's superadditivity inequality:
for `0 < r₁ < r₂ < r₃`, `openAnnulusAt c r₁ r₂` and `openAnnulusAt c r₂ r₃` are disjoint and
`ringModulus (openAnnulusAt c r₁ r₂) + ringModulus (openAnnulusAt c r₂ r₃) =
ringModulus (openAnnulusAt c r₁ r₃)`. -/
theorem ringModulus_openAnnulusAt_add (c : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) :
    Disjoint (openAnnulusAt c r₁ r₂) (openAnnulusAt c r₂ r₃) ∧
      ringModulus (openAnnulusAt c r₁ r₂) + ringModulus (openAnnulusAt c r₂ r₃) =
        ringModulus (openAnnulusAt c r₁ r₃) := by
  refine ⟨disjoint_left.mpr fun z hz₁ hz₂ ↦
    (mem_openAnnulusAt.mp hz₁).2.not_ge (mem_openAnnulusAt.mp hz₂).1.le, ?_⟩
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans hr₂₃
  rw [ringModulus_openAnnulusAt c hr₁ hr₁₂, ringModulus_openAnnulusAt c hr₂ hr₂₃,
    ringModulus_openAnnulusAt c hr₁ (hr₁₂.trans hr₂₃), ← mul_add,
    ← Real.log_mul (div_pos hr₂ hr₁).ne' (div_pos hr₃ hr₂).ne']
  congr 2; field_simp [hr₁.ne', hr₂.ne']

/-- **Concentric Collar Modulus Lower Bound**: if `B` is a conformal annulus, `0 < r₁ < r₂`,
`openAnnulusAt c r₁ r₂ ⊆ B`, and `c ∈ TauCeti.filledHull B \ B`, then `openAnnulusAt c r₁ r₂` is an
essential subannulus of `B` and `(2 * Real.pi)⁻¹ * Real.log (r₂ / r₁) ≤ ringModulus B`. -/
theorem ringModulus_ge_of_openAnnulusAt_subset {B : Set ℂ} {c : ℂ} {r₁ r₂ : ℝ}
    (hB : IsConformalAnnulus B) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hsub : openAnnulusAt c r₁ r₂ ⊆ B) (hc : c ∈ TauCeti.filledHull B \ B) :
    IsEssentialSubannulus (openAnnulusAt c r₁ r₂) B ∧
      (2 * π)⁻¹ * Real.log (r₂ / r₁) ≤ ringModulus B := by
  have hess : IsEssentialSubannulus (openAnnulusAt c r₁ r₂) B :=
    isEssentialSubannulus_iff_inter_nonempty.mpr
      ⟨isConformalAnnulus_openAnnulusAt c hr₁ hr, hB, hsub,
        c, hc, center_mem_filledHull_openAnnulusAt c hr₁ hr⟩
  exact ⟨hess, (ringModulus_openAnnulusAt c hr₁ hr).symm.trans_le hess.ringModulus_le⟩

end Complex
