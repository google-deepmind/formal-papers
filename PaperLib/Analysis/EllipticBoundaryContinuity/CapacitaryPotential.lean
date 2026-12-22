/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Capacitary Equilibrium Potentials for Symmetric Uniformly Elliptic Operators

This module develops the variational $a$-capacitary equilibrium potential for a compact condenser
$K \subseteq B$ inside a finite-measure open set $B \subseteq \mathbb{R}^\iota$ and a symmetric
measurable uniformly $(\lambda, \Lambda)$-elliptic coefficient matrix field $a$.

## Main declarations

* `TauCeti.PDE.w1pInf`, `TauCeti.PDE.w1pTrunc`: Sobolev pointwise infimum and upper truncation.
* `TauCeti.PDE.capSmoothSet`, `TauCeti.PDE.capAdmissibleSet`: smooth and $W_0^{1,2}$-closed
  capacitary obstacle classes.
* `TauCeti.PDE.mem_capAdmissibleSet_of_ae_ge_one_nhd`: mollification membership criterion.
* `TauCeti.PDE.existsUnique_capPotential`, `TauCeti.PDE.capPotential`: existence, uniqueness, and
  canonical choice of the $a$-capacitary equilibrium potential, with variational inequality,
  two-sided capacity comparison, $[0, 1]$ bounds, supersolution/harmonicity, comparison, and
  subadditivity.

## References

* W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with
  discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 43--77.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Sobolev Pointwise Infimum and Upper Truncation -/

section LatticeHelpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Pointwise infimum `u ∧ v = u - (u - v)⁺` in `W^{1,2}(Omega, mu)`. -/
def w1pInf (u v : W1p mu Omega 2) : W1p mu Omega 2 :=
  u - W1p.posPart (by norm_num) (u - v)

/-- Unfolding equation for `TauCeti.PDE.w1pInf`. -/
theorem w1pInf_def (u v : W1p mu Omega 2) :
    w1pInf u v = u - W1p.posPart (by norm_num) (u - v) := by
  rw [w1pInf]

/-- Upper truncation `min(u, t) = u - (u - t)⁺` at a nonnegative level `t ≥ 0` in `W^{1,2}`. -/
def w1pTrunc {t : ℝ} (ht : 0 ≤ t) (u : W1p mu Omega 2) : W1p mu Omega 2 :=
  u - W1p.posPartAbove (by norm_num) ht u

/-- Unfolding equation for `TauCeti.PDE.w1pTrunc`. -/
theorem w1pTrunc_def {t : ℝ} (ht : 0 ≤ t) (u : W1p mu Omega 2) :
    w1pTrunc ht u = u - W1p.posPartAbove (by norm_num) ht u := by
  rw [w1pTrunc]

/-- The pointwise infimum `w1pInf` is continuous on `W^{1,2} × W^{1,2}`. -/
theorem continuous_w1pInf :
    Continuous (fun p : W1p mu Omega 2 × W1p mu Omega 2 ↦ w1pInf p.1 p.2) :=
  continuous_fst.sub
    ((W1p.continuous_posPart (by norm_num)).comp (continuous_fst.sub continuous_snd))

/-- Upper truncation `w1pTrunc ht` is continuous on `W^{1,2}`. -/
theorem continuous_w1pTrunc {t : ℝ} (ht : 0 ≤ t) :
    Continuous (w1pTrunc (mu := mu) (Omega := Omega) ht) :=
  continuous_id.sub (W1p.continuous_posPartAbove (by norm_num) ht)

/-- Almost-everywhere value formula `W1p.value (w1pInf u v) = min (W1p.value u) (W1p.value v)`. -/
theorem value_w1pInf_ae (u v : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (w1pInf u v) x = min (W1p.value u x) (W1p.value v x) := by
  have hsub := W1p.value_sub_ae u (W1p.posPart (by norm_num) (u - v))
  have hpos : W1p.value (W1p.posPart (by norm_num) (u - v)) =ᵐ[mu.restrict Omega]
      fun x ↦ max (W1p.value (u - v) x) 0 := by
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart (W1p.value (u - v))
  filter_upwards [hsub, hpos, W1p.value_sub_ae u v] with x h1 h2 h3
  rw [w1pInf_def, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  rcases le_total (W1p.value u x) (W1p.value v x) with hle | hle
  · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]
  · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle), sub_sub_cancel]

/-- Almost-everywhere value formula `W1p.value (w1pTrunc ht u) = min (W1p.value u) t`. -/
theorem value_w1pTrunc_ae {t : ℝ} (ht : 0 ≤ t) (u : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (w1pTrunc ht u) x = min (W1p.value u x) t := by
  filter_upwards [W1p.value_sub_ae u (W1p.posPartAbove (by norm_num) ht u),
    W1p.value_posPartAbove_ae (by norm_num) ht u] with x h1 h2
  rw [w1pTrunc_def, h1, Pi.sub_apply, h2]
  rcases le_total (W1p.value u x) t with hle | hle
  · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]
  · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle), sub_sub_cancel]

/-- Almost-everywhere gradient formula for `w1pTrunc ht u`: equals `∇u` where `u < t` and `0`
otherwise. -/
theorem gradient_w1pTrunc_ae {t : ℝ} (ht : 0 ≤ t) (u : W1p mu Omega 2) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient (w1pTrunc ht u) x =
        if W1p.value u x < t then W1p.gradient u x else 0 := by
  have hsub : W1p.gradient (w1pTrunc ht u) =ᵐ[mu.restrict Omega]
      fun x ↦ W1p.gradient u x - W1p.gradient (W1p.posPartAbove (by norm_num) ht u) x := by
    have hgrad : W1p.gradient (w1pTrunc ht u) =
        W1p.gradient u - W1p.gradient (W1p.posPartAbove (by norm_num) ht u) := by
      rw [w1pTrunc_def, map_sub]
    rw [hgrad]
    exact Lp.coeFn_sub (W1p.gradient u) (W1p.gradient (W1p.posPartAbove (by norm_num) ht u))
  filter_upwards [hsub, W1p.gradient_posPartAbove_ae (by norm_num) ht u,
    W1p.gradient_ae_eq_zero_on_level_set (by norm_num) u t] with x h1 h2 hlev
  rw [h1, h2]
  rcases lt_trichotomy (W1p.value u x) t with hlt | heq | hgt
  · have hnot : ¬ t < W1p.value u x := not_lt_of_gt hlt
    rw [ite_eq_left hlt, indicator_of_notMem (s := {y | t < W1p.value u y}) hnot, sub_zero]
  · have hnot : ¬ t < W1p.value u x := by rw [heq]; exact lt_irrefl t
    rw [ite_eq_right (not_lt.mpr heq.ge), indicator_of_notMem (s := {y | t < W1p.value u y}) hnot,
      sub_zero, hlev heq]
  · rw [ite_eq_right (not_lt.mpr hgt.le), indicator_of_mem (s := {y | t < W1p.value u y}) hgt,
      sub_self]

/-- Upper truncation `w1pTrunc ht` preserves `w1p0Submodule`. -/
theorem w1pTrunc_mem_w1p0Submodule {t : ℝ} (ht : 0 ≤ t) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    w1pTrunc ht u ∈ w1p0Submodule mu Omega 2 :=
  (w1p0Submodule mu Omega 2).sub_mem hu (W1p.posPartAbove_mem_w1p0Submodule (by norm_num) ht hu)

/-- Pointwise infimum `w1pInf u v` preserves `w1p0Submodule`. -/
theorem w1pInf_mem_w1p0Submodule {u v : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) (hv : v ∈ w1p0Submodule mu Omega 2) :
    w1pInf u v ∈ w1p0Submodule mu Omega 2 :=
  (w1p0Submodule mu Omega 2).sub_mem hu
    (W1p.posPart_mem_w1p0Submodule (by norm_num) ((w1p0Submodule mu Omega 2).sub_mem hu hv))

/-- If `u ≤ t` a.e. on `Omega` (`0 ≤ t`), then `w1pTrunc ht u = u`. -/
theorem w1pTrunc_eq_self_of_ae_le {t : ℝ} (ht : 0 ≤ t) {u : W1p mu Omega 2}
    (hu : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ t) :
    w1pTrunc ht u = u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pTrunc_ae ht u, hu] with x hx hle
  rw [hx, min_eq_left hle]

/-- Boundary-excess `W^{1,2}_0` membership: if `0 ≤ η ≤ M` a.e. on `Omega` with
`M ∈ w1p0Submodule`, then `η ∈ w1p0Submodule`. -/
theorem mem_w1p0Submodule_of_nonneg_of_le_mem {η M : W1p mu Omega 2}
    (hη_nn : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value η x)
    (hηM : ∀ᵐ x ∂mu.restrict Omega, W1p.value η x ≤ W1p.value M x)
    (hM : M ∈ w1p0Submodule mu Omega 2) :
    η ∈ w1p0Submodule mu Omega 2 :=
  W1p.mem_w1p0Submodule_of_nonneg_of_le (by norm_num) hM hη_nn hηM

/-- If `u - g ∈ W_0^{1,2}` and `(g - w)⁺ ∈ W_0^{1,2}`, then `(u - w)⁺ ∈ W_0^{1,2}`. -/
theorem posPart_sub_mem_w1p0Submodule {u g w : W1p mu Omega 2}
    (hu : u - g ∈ w1p0Submodule mu Omega 2)
    (hgw : W1p.posPart (by norm_num) (g - w) ∈ w1p0Submodule mu Omega 2) :
    W1p.posPart (by norm_num) (u - w) ∈ w1p0Submodule mu Omega 2 := by
  refine W1p.mem_w1p0Submodule_of_nonneg_of_le (by norm_num)
    ((w1p0Submodule mu Omega 2).add_mem (W1p.posPart_mem_w1p0Submodule (by norm_num) hu) hgw)
    ?_ ?_
  · filter_upwards [W1p.value_posPart (by norm_num) (u - w) ▸ Lp.coeFn_posPart (W1p.value (u - w))]
      with x hx
    rw [hx]; exact le_max_right _ _
  · filter_upwards [
      W1p.value_posPart (by norm_num) (u - w) ▸ Lp.coeFn_posPart (W1p.value (u - w)),
      W1p.value_add_ae (W1p.posPart (by norm_num) (u - g)) (W1p.posPart (by norm_num) (g - w)),
      W1p.value_posPart (by norm_num) (u - g) ▸ Lp.coeFn_posPart (W1p.value (u - g)),
      W1p.value_posPart (by norm_num) (g - w) ▸ Lp.coeFn_posPart (W1p.value (g - w)),
      W1p.value_sub_ae u w, W1p.value_sub_ae u g, W1p.value_sub_ae g w]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, h7, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    have ha : W1p.value u x - W1p.value g x ≤ max (W1p.value u x - W1p.value g x) 0 :=
      le_max_left _ _
    have hb : W1p.value g x - W1p.value w x ≤ max (W1p.value g x - W1p.value w x) 0 :=
      le_max_left _ _
    exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))

end LatticeHelpers

/-! ### 2. Capacitary Admissible Class `capSmoothSet` and `capAdmissibleSet` -/

section CapAdmissible

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Smooth capacitary test class: elements of `W_0^{1,2}(B, mu)` represented by `φ ∈ 𝓓(B, ℝ)`
satisfying `φ ≥ 1` on some open neighborhood `V` of `K`. -/
def capSmoothSet (mu : Measure E) [mu.IsAddHaarMeasure] (K : Set E) (B : Opens E) :
    Set (W1p0 mu B 2) :=
  {v : W1p0 mu B 2 | ∃ φ : 𝓓(B, ℝ), (v : W1p mu B 2) = W1p.ofTestFunctionₗ mu B 2 φ ∧
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, 1 ≤ φ x}

/-- Unfolding equation for `TauCeti.PDE.capSmoothSet`. -/
theorem capSmoothSet_def (mu : Measure E) [mu.IsAddHaarMeasure] (K : Set E) (B : Opens E) :
    capSmoothSet mu K B =
      {v : W1p0 mu B 2 | ∃ φ : 𝓓(B, ℝ), (v : W1p mu B 2) = W1p.ofTestFunctionₗ mu B 2 φ ∧
        ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, 1 ≤ φ x} := by
  rw [capSmoothSet]

/-- Closed capacitary obstacle class in `W_0^{1,2}(B, mu)`: the norm closure of
`capSmoothSet mu K B`. -/
def capAdmissibleSet (mu : Measure E) [mu.IsAddHaarMeasure] (K : Set E) (B : Opens E) :
    Set (W1p0 mu B 2) :=
  closure (capSmoothSet mu K B)

/-- Unfolding equation for `TauCeti.PDE.capAdmissibleSet`. -/
theorem capAdmissibleSet_def (mu : Measure E) [mu.IsAddHaarMeasure] (K : Set E) (B : Opens E) :
    capAdmissibleSet mu K B = closure (capSmoothSet mu K B) := by
  rw [capAdmissibleSet]

variable {mu : Measure E} [mu.IsAddHaarMeasure]

/-- `capAdmissibleSet mu K B` is closed in `W_0^{1,2}(B, mu)`. -/
theorem isClosed_capAdmissibleSet (K : Set E) (B : Opens E) :
    IsClosed (capAdmissibleSet mu K B) := isClosed_closure

/-- `capSmoothSet mu K B` is convex. -/
theorem convex_capSmoothSet (K : Set E) (B : Opens E) :
    Convex ℝ (capSmoothSet mu K B) := by
  rintro u ⟨φ₁, hu, V₁, hV₁, hKV₁, hφ₁⟩ v ⟨φ₂, hv, V₂, hV₂, hKV₂, hφ₂⟩ a b ha hb hab
  refine ⟨a • φ₁ + b • φ₂, ?_, V₁ ∩ V₂, hV₁.inter hV₂, subset_inter hKV₁ hKV₂, fun x hx ↦ ?_⟩
  · change a • (u : W1p mu B 2) + b • (v : W1p mu B 2) = _
    rw [hu, hv, map_add, map_smul, map_smul]
  · change 1 ≤ a * φ₁ x + b * φ₂ x
    have h1 := mul_le_mul_of_nonneg_left (hφ₁ x hx.1) ha
    have h2 := mul_le_mul_of_nonneg_left (hφ₂ x hx.2) hb
    linarith

/-- `capAdmissibleSet mu K B` is convex. -/
theorem convex_capAdmissibleSet (K : Set E) (B : Opens E) :
    Convex ℝ (capAdmissibleSet mu K B) :=
  (convex_capSmoothSet (mu := mu) K B).closure

/-- `capSmoothSet mu K B` is nonempty whenever `K ⊆ B` is compact. -/
theorem nonempty_capSmoothSet {K : Set E} {B : Opens E} (hK : IsCompact K) (hKB : K ⊆ (B : Set E)) :
    (capSmoothSet mu K B).Nonempty := by
  obtain ⟨ψ, hψ, -, h1, hcpt, hts⟩ := hK.exists_contDiff_cutoff B.isOpen hKB
  let φ : 𝓓(B, ℝ) := ⟨ψ, hψ, hcpt, hts⟩
  refine ⟨⟨W1p.ofTestFunctionₗ mu B 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, φ, rfl,
    interior (ψ ⁻¹' {1}), isOpen_interior, h1, fun x hx ↦ ?_⟩
  have hmem : ψ x = 1 := interior_subset hx
  change 1 ≤ ψ x
  linarith

/-- `capAdmissibleSet mu K B` is nonempty whenever `K ⊆ B` is compact. -/
theorem nonempty_capAdmissibleSet {K : Set E} {B : Opens E} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set E)) : (capAdmissibleSet mu K B).Nonempty :=
  (nonempty_capSmoothSet (mu := mu) hK hKB).mono subset_closure

/-- Monotonicity of `capAdmissibleSet` in `K` (antitone: shrinking `K` enlarges the class). -/
theorem capAdmissibleSet_anti_left {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂) (B : Opens E) :
    capAdmissibleSet mu K₂ B ⊆ capAdmissibleSet mu K₁ B :=
  closure_mono fun _ ⟨φ, hφ, V, hV, hKV, h1⟩ ↦ ⟨φ, hφ, V, hV, hK.trans hKV, h1⟩

/-- **Mollification membership criterion**: if `u ∈ W_0^{1,2}(B, mu)` vanishes a.e. outside a
compact set `F ⊆ B` and satisfies `1 ≤ u` a.e. on `V ∩ B` for some open neighborhood `V` of a
compact set `K ⊆ B`, then `u ∈ capAdmissibleSet mu K B`. -/
theorem mem_capAdmissibleSet_of_ae_ge_one_nhd
    {K F V : Set E} {B : Opens E} (hK : IsCompact K) (hKB : K ⊆ (B : Set E))
    (hF : IsCompact F) (hFB : F ⊆ (B : Set E)) (hV : IsOpen V) (hKV : K ⊆ V)
    {u : W1p0 mu B 2}
    (hu_supp : ∀ᵐ x ∂mu.restrict B, x ∉ F → W1p.value (u : W1p mu B 2) x = 0)
    (hu_ge : ∀ᵐ x ∂mu.restrict (V ∩ (B : Set E)), 1 ≤ W1p.value (u : W1p mu B 2) x) :
    u ∈ capAdmissibleSet mu K B := by
  have hVB : IsOpen (V ∩ (B : Set E)) := hV.inter B.isOpen
  have hKVB : K ⊆ V ∩ (B : Set E) := subset_inter hKV hKB
  obtain ⟨δ₁, hδ₁, hFδ₁⟩ := hF.exists_thickening_subset_open B.isOpen hFB
  obtain ⟨δ₂, hδ₂, hKδ₂⟩ := hK.exists_thickening_subset_open hVB hKVB
  set δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  let U : W1p mu ⊤ 2 := (W1p0.extendByZeroL (le_top : B ≤ ⊤) u : W1p mu ⊤ 2)
  have hmu_top : mu.restrict ((⊤ : Opens E) : Set E) = mu := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hU_val : ∀ᵐ x ∂mu, W1p.value U x =
      (B : Set E).indicator (W1p.value (u : W1p mu B 2)) x := by
    have h1 := W1p0.value_extendByZeroL (le_top : B ≤ ⊤) u
    have h2 := (coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.measurableSet.nullMeasurableSet
      (show (B : Set E) ⊆ ((⊤ : Opens E) : Set E) from subset_univ _)
      (W1p.value (u : W1p mu B 2))).filter_mono (ae_mono hmu_top.ge)
    dsimp only [U]; rwa [h1]
  have hU_val0 : ∀ᵐ x ∂mu, x ∉ F → W1p.value U x = 0 := by
    filter_upwards [hU_val, (ae_restrict_iff' B.isOpen.measurableSet).mp hu_supp]
      with x hx hv hxF
    rw [hx]; by_cases hxB : x ∈ (B : Set E)
    · rw [indicator_of_mem hxB]; exact hv hxB hxF
    · exact indicator_of_notMem hxB _
  let r : ℕ → ℝ := fun m ↦ δ₀ / (4 * ((m : ℝ) + 1))
  have hr_pos (m : ℕ) : 0 < r m := by positivity
  let bump : ℕ → ContDiffBump (0 : E) := fun m ↦ ⟨r m / 2, r m, half_pos (hr_pos m),
    half_lt_self (hr_pos m)⟩
  have hbump_tendsto : Tendsto (fun m ↦ (bump m).rOut) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := h0.const_mul (δ₀ / 4)
    simp only [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    change δ₀ / 4 * (1 / ((m : ℝ) + 1)) = δ₀ / (4 * ((m : ℝ) + 1))
    field_simp
  have htend_U : Tendsto (fun m ↦ W1p.normedBumpL (mu := mu) (by norm_num) (bump m) U)
      atTop (𝓝 U) :=
    W1p.tendsto_normedBumpL (by norm_num) hbump_tendsto U
  have hU_ge_VB : ∀ᵐ y ∂mu, y ∈ V ∩ (B : Set E) → 1 ≤ W1p.value U y := by
    have h1 := (ae_restrict_iff' hVB.measurableSet).mp hu_ge
    filter_upwards [hU_val, h1] with y hy_val hy_ge hyVB
    rw [hy_val, indicator_of_mem hyVB.2]
    exact hy_ge hyVB
  have hmem_smooth (m : ℕ) :
      ∃ v : W1p0 mu B 2, v ∈ capSmoothSet mu K B ∧
        (v : W1p mu B 2) = W1p.restrictL (le_top : B ≤ ⊤)
          (W1p.normedBumpL (mu := mu) (by norm_num) (bump m) U) := by
    have hrm_lt : r m < δ₀ / 2 := by
      dsimp only [r]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact div_lt_div_of_pos_left hδ₀ two_pos (by linarith)
    let f_val : E → ℝ := F.indicator (W1p.value U)
    have hf_mem : MemLp f_val 2 mu :=
      ((Lp.memLp (W1p.value U)).mono_measure hmu_top.ge).indicator
        hF.measurableSet.nullMeasurableSet
    have hf_ae : f_val =ᵐ[mu] W1p.value U := by
      filter_upwards [hU_val0] with x hx
      dsimp only [f_val]
      by_cases hxF : x ∈ F
      · exact indicator_of_mem hxF _
      · rw [indicator_of_notMem hxF, hx hxF]
    let ψ_fun : E → ℝ := (bump m).normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] f_val
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_fun :=
      (bump m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (bump m).contDiff_normed (hf_mem.locallyIntegrable one_le_two)
    have hf_cpt : HasCompactSupport f_val :=
      HasCompactSupport.intro hF fun x hx ↦ indicator_of_notMem hx _
    have hψ_cpt : HasCompactSupport ψ_fun :=
      (bump m).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_cpt
    have hψ_tsupp : tsupport ψ_fun ⊆ (B : Set E) := by
      have hsub : Function.support ψ_fun ⊆ thickening (r m) F := by
        intro x hx
        rw [Function.mem_support] at hx
        by_contra hnot
        apply hx
        rw [show ψ_fun x = ∫ t, (bump m).normed mu t * f_val (x - t) ∂mu from rfl]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        by_cases hxt : x - t ∈ F
        · have hdist : r m ≤ dist x (x - t) := by
            by_contra hlt
            push Not at hlt
            exact hnot (mem_thickening_iff.mpr ⟨x - t, hxt, hlt⟩)
          have hnorm : t ∉ Function.support ((bump m).normed mu) := by
            rw [(bump m).support_normed_eq, mem_ball_zero_iff]
            have : ‖t‖ = dist x (x - t) := by rw [dist_eq_norm, sub_sub_cancel]
            linarith
          rw [Function.notMem_support.mp hnorm, zero_mul, Pi.zero_apply]
        · rw [show f_val (x - t) = 0 from indicator_of_notMem hxt _, mul_zero, Pi.zero_apply]
      have hcl : closure (thickening (r m) F) ⊆ thickening δ₁ F := by
        refine (closure_thickening_subset_cthickening (r m) F).trans
          ((cthickening_subset_thickening' (by linarith [min_le_left δ₁ δ₂])
            (by linarith [min_le_left δ₁ δ₂]) F))
      exact ((closure_mono hsub).trans hcl).trans hFδ₁
    let φ : 𝓓(B, ℝ) := ⟨ψ_fun, hψ_smooth, hψ_cpt, hψ_tsupp⟩
    have hφ_eq : W1p.ofTestFunctionₗ mu B 2 φ =
        W1p.restrictL (le_top : B ≤ ⊤) (W1p.normedBumpL (mu := mu) (by norm_num) (bump m) U) := by
      refine W1p.ext_value (Lp.ext ?_)
      have hconv_ae : (W1p.value (W1p.normedBumpL (mu := mu) (by norm_num) (bump m) U) : E → ℝ)
          =ᵐ[mu] ψ_fun := by
        rw [W1p.value_normedBumpL]
        have hmem_top : MemLp f_val 2 (mu.restrict ((⊤ : Opens E) : Set E)) := by
          rwa [hmu_top]
        have htoLp : hmem_top.toLp f_val = W1p.value U := by
          refine Lp.ext (hmem_top.coeFn_toLp.trans (hf_ae.filter_mono (ae_mono hmu_top.le)))
        rw [← htoLp]
        have h3 := normedBumpLp_ae_eq_convolution (mu := mu.restrict ((⊤ : Opens E) : Set E))
          (by norm_num) (bump m) hmem_top
        simpa only [ψ_fun, hmu_top] using h3
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ,
        W1p.value_restrictL_ae (le_top : B ≤ ⊤)
          (W1p.normedBumpL (mu := mu) (by norm_num) (bump m) U),
        ae_restrict_of_ae (s := (B : Set E)) hconv_ae] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    refine ⟨⟨W1p.ofTestFunctionₗ mu B 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, ?_, hφ_eq⟩
    refine ⟨φ, rfl, thickening (δ₀ / 2) K, isOpen_thickening,
      self_subset_thickening (half_pos hδ₀) K, fun x hx ↦ ?_⟩
    change 1 ≤ ψ_fun x
    have hball_sub : ball x (r m) ⊆ V ∩ (B : Set E) := by
      intro y hy
      obtain ⟨z, hzK, hxz⟩ := mem_thickening_iff.mp hx
      have hyz : dist y z < δ₂ := by
        have := dist_triangle y x z
        have h1 : dist y x < r m := mem_ball.mp hy
        have h2 : δ₀ ≤ δ₂ := min_le_right δ₁ δ₂
        linarith
      exact hKδ₂ (mem_thickening_iff.mpr ⟨z, hzK, hyz⟩)
    have hInt_one : ∫ y, (bump m).normed mu (x - y) ∂mu = 1 := by
      simpa using (bump m).integral_normed (μ := mu) |> fun h ↦ by
        have hsub_int : ∫ y, (bump m).normed mu (x - y) ∂mu = ∫ y, (bump m).normed mu y ∂mu := by
          rw [integral_sub_left_eq_self ((bump m).normed mu) mu x]
        rw [hsub_int, h]
    have hbn_cont : Continuous ((bump m).normed mu) :=
      ((bump m).contDiff_normed (n := (0 : ℕ∞))).continuous
    have hInt_normed : Integrable (fun y ↦ (bump m).normed mu (x - y)) mu :=
      (hbn_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        ((bump m).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x))
    have hInt_prod : Integrable (fun y ↦ (bump m).normed mu (x - y) * f_val y) mu := by
      have hbdd : ∀ y, ‖(bump m).normed mu (x - y)‖ ≤
          sSup (range (fun z ↦ ‖(bump m).normed mu z‖)) := fun y ↦
        le_csSup (hbn_cont.norm.bddAbove_range_of_hasCompactSupport
          (bump m).hasCompactSupport_normed.norm) ⟨x - y, rfl⟩
      have hf_int : Integrable f_val mu := by
        rw [integrable_indicator_iff hF.isClosed.measurableSet]
        have _ : IsFiniteMeasure (mu.restrict F) := isFiniteMeasure_restrict.2 hF.measure_lt_top.ne
        exact ((Lp.memLp (W1p.value U)).mono_measure
          (by rw [hmu_top]; exact Measure.restrict_le_self)).integrable one_le_two
      exact hf_int.bdd_mul
        (hbn_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall hbdd)
    rw [← hInt_one]
    have hconv_eq : ψ_fun x = ∫ y, (bump m).normed mu (x - y) * f_val y ∂mu := by
      dsimp only [ψ_fun]
      rw [convolution_eq_swap]; simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hconv_eq]
    refine integral_mono_ae hInt_normed hInt_prod ?_
    filter_upwards [hf_ae, hU_ge_VB] with y hyf hyU
    by_cases hyb : y ∈ ball x (r m)
    · have hge1 : 1 ≤ f_val y := by rw [hyf]; exact hyU (hball_sub hyb)
      have hnn : 0 ≤ (bump m).normed mu (x - y) := (bump m).nonneg_normed _
      nlinarith
    · have h0 : (bump m).normed mu (x - y) = 0 := by
        apply Function.notMem_support.mp
        rw [(bump m).support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
        exact hyb
      simp [h0]
  choose v hv_mem hv_eq using hmem_smooth
  -- `v m → u` in `W1p0 mu B 2`, so `u ∈ closure (capSmoothSet mu K B)`.
  have htend_v : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_subtype_rng]
    have hres_U : W1p.restrictL (le_top : B ≤ ⊤) U = (u : W1p mu B 2) :=
      W1p0.restrictL_extendByZeroL (le_top : B ≤ ⊤) u
    rw [← hres_U]
    have h1 := ((W1p.restrictL (mu := mu) (p := 2) (le_top : B ≤ ⊤)).continuous.tendsto U).comp
      htend_U
    exact h1.congr fun m ↦ (hv_eq m).symm
  exact mem_closure_of_tendsto htend_v (Eventually.of_forall hv_mem)

/-- Positive part preserves `capAdmissibleSet`. -/
theorem posPart_mem_capAdmissibleSet {K : Set E} {B : Opens E} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set E)) {u : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B) :
    (⟨W1p.posPart (by norm_num) (u : W1p mu B 2),
      W1p.posPart_mem_w1p0Submodule (by norm_num) u.property⟩ : W1p0 mu B 2) ∈
        capAdmissibleSet mu K B := by
  let F : W1p0 mu B 2 → W1p0 mu B 2 := fun v ↦
    ⟨W1p.posPart (by norm_num) (v : W1p mu B 2), W1p.posPart_mem_w1p0Submodule
        (by norm_num) v.property⟩
  have hF_cont : Continuous F :=
    ((W1p.continuous_posPart (by norm_num)).comp continuous_subtypeVal).subtype_mk _
  have hclosed : IsClosed (F ⁻¹' capAdmissibleSet mu K B) :=
    (isClosed_capAdmissibleSet K B).preimage hF_cont
  refine (closure_minimal ?_ hclosed) hu
  rintro v ⟨φ, hv, V, hV, hKV, hφ1⟩
  refine mem_capAdmissibleSet_of_ae_ge_one_nhd hK hKB φ.hasCompactSupport φ.tsupport_subset
    hV hKV ?_ ?_
  · filter_upwards [W1p.value_posPart (by norm_num) (v : W1p mu B 2) ▸
        Lp.coeFn_posPart (W1p.value (v : W1p mu B 2)),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ] with x h1 h2 hx
    change W1p.value (W1p.posPart (by norm_num) (v : W1p mu B 2)) x = 0
    rw [h1, hv, h2, image_eq_zero_of_notMem_tsupport hx, max_self]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_posPart (by norm_num) (v : W1p mu B 2) ▸
          Lp.coeFn_posPart (W1p.value (v : W1p mu B 2))),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ),
      ae_restrict_mem (hV.inter B.isOpen).measurableSet] with x h1 h2 hx
    change 1 ≤ W1p.value (W1p.posPart (by norm_num) (v : W1p mu B 2)) x
    rw [h1, hv, h2]
    exact (hφ1 x hx.1).trans (le_max_left _ _)

/-- Upper truncation at `1` (`min(u, 1)`) preserves `capAdmissibleSet`. -/
theorem w1pTrunc_one_mem_capAdmissibleSet {K : Set E} {B : Opens E} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set E)) {u : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B) :
    (⟨w1pTrunc zero_le_one (u : W1p mu B 2), w1pTrunc_mem_w1p0Submodule zero_le_one u.property⟩ :
      W1p0 mu B 2) ∈ capAdmissibleSet mu K B := by
  let F : W1p0 mu B 2 → W1p0 mu B 2 := fun v ↦
    ⟨w1pTrunc zero_le_one (v : W1p mu B 2), w1pTrunc_mem_w1p0Submodule zero_le_one v.property⟩
  have hF_cont : Continuous F :=
    ((continuous_w1pTrunc zero_le_one).comp continuous_subtypeVal).subtype_mk _
  have hclosed : IsClosed (F ⁻¹' capAdmissibleSet mu K B) :=
    (isClosed_capAdmissibleSet K B).preimage hF_cont
  refine (closure_minimal ?_ hclosed) hu
  rintro v ⟨φ, hv, V, hV, hKV, hφ1⟩
  refine mem_capAdmissibleSet_of_ae_ge_one_nhd hK hKB φ.hasCompactSupport φ.tsupport_subset
    hV hKV ?_ ?_
  · filter_upwards [value_w1pTrunc_ae zero_le_one (v : W1p mu B 2),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ] with x h1 h2 hx
    change W1p.value (w1pTrunc zero_le_one (v : W1p mu B 2)) x = 0
    rw [h1, hv, h2, image_eq_zero_of_notMem_tsupport hx, min_eq_left zero_le_one]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (value_w1pTrunc_ae zero_le_one (v : W1p mu B 2)),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ),
      ae_restrict_mem (hV.inter B.isOpen).measurableSet] with x h1 h2 hx
    change 1 ≤ W1p.value (w1pTrunc zero_le_one (v : W1p mu B 2)) x
    rw [h1, hv, h2, min_eq_right (hφ1 x hx.1)]

/-- Pointwise infimum `w1pInf u v` preserves `capAdmissibleSet`. -/
theorem w1pInf_mem_capAdmissibleSet {K : Set E} {B : Opens E} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set E)) {u v : W1p0 mu B 2}
    (hu : u ∈ capAdmissibleSet mu K B) (hv : v ∈ capAdmissibleSet mu K B) :
    (⟨w1pInf (u : W1p mu B 2) (v : W1p mu B 2), w1pInf_mem_w1p0Submodule u.property v.property⟩ :
      W1p0 mu B 2) ∈ capAdmissibleSet mu K B := by
  let F : W1p0 mu B 2 × W1p0 mu B 2 → W1p0 mu B 2 := fun p ↦
    ⟨w1pInf (p.1 : W1p mu B 2)
        (p.2 : W1p mu B 2), w1pInf_mem_w1p0Submodule p.1.property p.2.property⟩
  have hF_cont : Continuous F :=
    (continuous_w1pInf.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _
  have hclosed : IsClosed (F ⁻¹' capAdmissibleSet mu K B) :=
    (isClosed_capAdmissibleSet K B).preimage hF_cont
  have hprod : (u, v) ∈ closure (capSmoothSet mu K B ×ˢ capSmoothSet mu K B) := by
    rw [closure_prod_eq]; exact ⟨hu, hv⟩
  refine (closure_minimal ?_ hclosed) hprod
  rintro ⟨u₀, v₀⟩ ⟨⟨φ₁, hu₀, V₁, hV₁, hKV₁, hφ₁⟩, ⟨φ₂, hv₀, V₂, hV₂, hKV₂, hφ₂⟩⟩
  refine mem_capAdmissibleSet_of_ae_ge_one_nhd hK hKB
    (φ₁.hasCompactSupport.union φ₂.hasCompactSupport)
    (union_subset φ₁.tsupport_subset φ₂.tsupport_subset)
    (hV₁.inter hV₂) (subset_inter hKV₁ hKV₂) ?_ ?_
  · filter_upwards [value_w1pInf_ae (u₀ : W1p mu B 2) (v₀ : W1p mu B 2),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₁,
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₂] with x h1 h2 h3 hx
    change W1p.value (w1pInf (u₀ : W1p mu B 2) (v₀ : W1p mu B 2)) x = 0
    rw [h1, hu₀, hv₀, h2, h3, image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h), min_self]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (value_w1pInf_ae (u₀ : W1p mu B 2) (v₀ : W1p mu B 2)),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₁),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₂),
      ae_restrict_mem ((hV₁.inter hV₂).inter B.isOpen).measurableSet] with x h1 h2 h3 hx
    change 1 ≤ W1p.value (w1pInf (u₀ : W1p mu B 2) (v₀ : W1p mu B 2)) x
    rw [h1, hu₀, hv₀, h2, h3]
    exact le_min (hφ₁ x hx.1.1) (hφ₂ x hx.1.2)

/-- Adding an a.e.-nonnegative `W_0^{1,2}(B, mu)` function preserves `capAdmissibleSet`. -/
theorem add_nonneg_mem_capAdmissibleSet {K : Set E} {B : Opens E} (hK : IsCompact K)
    (hKB : K ⊆ (B : Set E)) {u η : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B)
    (hη : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (η : W1p mu B 2) x) :
    u + η ∈ capAdmissibleSet mu K B := by
  let P : W1p0 mu B 2 → W1p0 mu B 2 := fun v ↦
    ⟨W1p.posPart (by norm_num) (v : W1p mu B 2), W1p.posPart_mem_w1p0Submodule
        (by norm_num) v.property⟩
  have hP_cont : Continuous P :=
    ((W1p.continuous_posPart (by norm_num)).comp continuous_subtypeVal).subtype_mk _
  have hηP : P η = η := Subtype.ext (W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hη)
  rw [← hηP]
  -- Fix `u ∈ capAdmissibleSet`, first show `u + P ψ ∈ capAdmissibleSet` for test functions `ψ`.
  have hstep : ∀ ψ : 𝓓(B, ℝ),
      u + P ⟨W1p.ofTestFunctionₗ mu B 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ ∈
        capAdmissibleSet mu K B := by
    intro ψ
    let ψ₀ : W1p0 mu B 2 := ⟨W1p.ofTestFunctionₗ mu B 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    have hcl : IsClosed {w : W1p0 mu B 2 | w + P ψ₀ ∈ capAdmissibleSet mu K B} :=
      (isClosed_capAdmissibleSet K B).preimage (continuous_id.add continuous_const)
    refine (closure_minimal ?_ hcl) hu
    rintro v ⟨φ, hv, V, hV, hKV, hφ1⟩
    refine mem_capAdmissibleSet_of_ae_ge_one_nhd hK hKB
      (φ.hasCompactSupport.union ψ.hasCompactSupport)
      (union_subset φ.tsupport_subset ψ.tsupport_subset) hV hKV ?_ ?_
    · filter_upwards [W1p.value_add_ae (v : W1p mu B 2) (P ψ₀ : W1p mu B 2),
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ,
        W1p.value_posPart (by norm_num) (ψ₀ : W1p mu B 2) ▸
          Lp.coeFn_posPart (W1p.value (ψ₀ : W1p mu B 2)),
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) ψ]
        with x hadd hφv hψp hψv hx
      change W1p.value ((v : W1p mu B 2) + (P ψ₀ : W1p mu B 2)) x = 0
      rw [hadd, Pi.add_apply, hv, hφv]
      change φ x + W1p.value (W1p.posPart (by norm_num) (ψ₀ : W1p mu B 2)) x = 0
      rw [hψp]
      change φ x + max (W1p.value (W1p.ofTestFunctionₗ mu B 2 ψ) x) 0 = 0
      rw [hψv, image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h), max_self, add_zero]
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (W1p.value_add_ae (v : W1p mu B 2) (P ψ₀ : W1p mu B 2)),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (W1p.value_posPart (by norm_num) (ψ₀ : W1p mu B 2) ▸
            Lp.coeFn_posPart (W1p.value (ψ₀ : W1p mu B 2))),
        ae_restrict_mem (hV.inter B.isOpen).measurableSet] with x hadd hφv hψp hx
      change 1 ≤ W1p.value ((v : W1p mu B 2) + (P ψ₀ : W1p mu B 2)) x
      rw [hadd, Pi.add_apply, hv, hφv]
      change 1 ≤ φ x + W1p.value (W1p.posPart (by norm_num) (ψ₀ : W1p mu B 2)) x
      rw [hψp]
      linarith [hφ1 x hx.1, le_max_right (W1p.value (ψ₀ : W1p mu B 2) x) 0]
  have hcl_η : IsClosed {w : W1p mu B 2 | ∃ hw : w ∈ w1p0Submodule mu B 2,
      u + P ⟨w, hw⟩ ∈ capAdmissibleSet mu K B} := by
    have hcl_sub : IsClosed {z : W1p0 mu B 2 | u + P z ∈ capAdmissibleSet mu K B} :=
      (isClosed_capAdmissibleSet K B).preimage (continuous_const.add hP_cont)
    have h1 : {w : W1p mu B 2 | ∃ hw : w ∈ w1p0Submodule mu B 2,
        u + P ⟨w, hw⟩ ∈ capAdmissibleSet mu K B} =
        Subtype.val '' {z : W1p0 mu B 2 | u + P z ∈ capAdmissibleSet mu K B} := by
      ext w; simp
    rw [h1]
    exact (w1p0Submodule mu B 2).isClosed.isClosedMap_subtypeVal _ hcl_sub
  have hmem := w1p0Submodule_subset_of_isClosed hcl_η
    (fun ψ ↦ ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ, hstep ψ⟩) η.property
  exact hmem.2

/-- Adding any zero-extended function from `W_0^{1,2}(B \ K, mu)` preserves `capAdmissibleSet`. -/
theorem add_extendByZero_mem_capAdmissibleSet {K : Set E} {B : Opens E} (hK : IsCompact K)
    {u : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B)
    (η : W1p0 mu ⟨(B : Set E) \ K, B.isOpen.sdiff hK.isClosed⟩ 2) :
    u + W1p0.extendByZeroL (sdiff_subset :
      (⟨(B : Set E) \ K, B.isOpen.sdiff hK.isClosed⟩ : Opens E) ≤ B) η ∈
        capAdmissibleSet mu K B := by
  let U : Opens E := ⟨(B : Set E) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hU : U ≤ B := sdiff_subset
  have hstep : ∀ ψ : 𝓓(U, ℝ),
      u + W1p0.extendByZeroL hU
        ⟨W1p.ofTestFunctionₗ mu U 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ ∈
          capAdmissibleSet mu K B := by
    intro ψ
    let ψB : 𝓓(B, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
    have hψ_ext : (W1p0.extendByZeroL hU
        ⟨W1p.ofTestFunctionₗ mu U 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ :
          W1p mu B 2) = W1p.ofTestFunctionₗ mu B 2 ψB := by
      refine W1p.ext_value (Lp.ext ?_)
      have h1 := W1p0.value_extendByZeroL hU
        ⟨W1p.ofTestFunctionₗ mu U 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
      have h2 := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hU
        (W1p.value (W1p.ofTestFunctionₗ mu U 2 ψ))
      filter_upwards [h1 ▸ h2,
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) ψB,
        (ae_restrict_iff' U.isOpen.measurableSet).mp
          (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := U) (p := 2) ψ) |>
          ae_restrict_of_ae (s := (B : Set E))] with x hx1 hxB hxU
      rw [hx1, hxB]; by_cases hx : x ∈ (U : Set E)
      · rw [indicator_of_mem hx, hxU hx]; rfl
      · rw [indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport fun ht ↦ hx (ψ.tsupport_subset ht)).symm
    have hcl : IsClosed {w : W1p0 mu B 2 |
        w + W1p0.extendByZeroL hU
          ⟨W1p.ofTestFunctionₗ mu U 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ ∈
            capAdmissibleSet mu K B} :=
      (isClosed_capAdmissibleSet K B).preimage (continuous_id.add continuous_const)
    refine (closure_minimal ?_ hcl) hu
    rintro v ⟨φ, hv, V, hV, hKV, hφ1⟩
    refine subset_closure ⟨φ + ψB, ?_, V \ tsupport (ψ : E → ℝ),
      hV.sdiff (isClosed_tsupport _), fun x hxK ↦ ⟨hKV hxK, fun ht ↦ (ψ.tsupport_subset ht).2 hxK⟩,
      fun x hx ↦ ?_⟩
    · change (v : W1p mu B 2) + _ = _
      rw [hv, hψ_ext, map_add]
    · change 1 ≤ φ x + (ψ : E → ℝ) x
      rw [image_eq_zero_of_notMem_tsupport hx.2, add_zero]
      exact hφ1 x hx.1
  have hcl_η : IsClosed {w : W1p mu U 2 | ∃ hw : w ∈ w1p0Submodule mu U 2,
      u + W1p0.extendByZeroL hU ⟨w, hw⟩ ∈ capAdmissibleSet mu K B} := by
    have hcl_sub : IsClosed {z : W1p0 mu U 2 |
        u + W1p0.extendByZeroL hU z ∈ capAdmissibleSet mu K B} :=
      (isClosed_capAdmissibleSet K B).preimage
        (continuous_const.add (W1p0.extendByZeroL hU).continuous)
    have h1 : {w : W1p mu U 2 | ∃ hw : w ∈ w1p0Submodule mu U 2,
        u + W1p0.extendByZeroL hU ⟨w, hw⟩ ∈ capAdmissibleSet mu K B} =
        Subtype.val '' {z : W1p0 mu U 2 |
          u + W1p0.extendByZeroL hU z ∈ capAdmissibleSet mu K B} := by
      ext w; simp
    rw [h1]
    exact (w1p0Submodule mu U 2).isClosed.isClosedMap_subtypeVal _ hcl_sub
  exact (w1p0Submodule_subset_of_isClosed hcl_η
    (fun ψ ↦ ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ, hstep ψ⟩) η.property).2

/-- Sum of two nonnegative admissible functions for `K₁` and `K₂` is admissible for `K₁ ∪ K₂`. -/
theorem add_mem_capAdmissibleSet_union {K₁ K₂ : Set E} {B : Opens E}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁B : K₁ ⊆ (B : Set E)) (hK₂B : K₂ ⊆ (B : Set E))
    {u₁ u₂ : W1p0 mu B 2} (hu₁ : u₁ ∈ capAdmissibleSet mu K₁ B)
    (hu₂ : u₂ ∈ capAdmissibleSet mu K₂ B)
    (h1nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (u₁ : W1p mu B 2) x)
    (h2nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (u₂ : W1p mu B 2) x) :
    u₁ + u₂ ∈ capAdmissibleSet mu (K₁ ∪ K₂) B := by
  let P : W1p0 mu B 2 → W1p0 mu B 2 := fun v ↦
    ⟨W1p.posPart (by norm_num) (v : W1p mu B 2), W1p.posPart_mem_w1p0Submodule
        (by norm_num) v.property⟩
  have hP_cont : Continuous P :=
    ((W1p.continuous_posPart (by norm_num)).comp continuous_subtypeVal).subtype_mk _
  have h1P : P u₁ = u₁ := Subtype.ext (W1p.posPart_eq_self_of_ae_nonneg (by norm_num) h1nn)
  have h2P : P u₂ = u₂ := Subtype.ext (W1p.posPart_eq_self_of_ae_nonneg (by norm_num) h2nn)
  rw [← h1P, ← h2P]
  let F : W1p0 mu B 2 × W1p0 mu B 2 → W1p0 mu B 2 := fun p ↦ P p.1 + P p.2
  have hF_cont : Continuous F := (hP_cont.comp continuous_fst).add (hP_cont.comp continuous_snd)
  have hcl : IsClosed (F ⁻¹' capAdmissibleSet mu (K₁ ∪ K₂) B) :=
    (isClosed_capAdmissibleSet (K₁ ∪ K₂) B).preimage hF_cont
  have hprod : (u₁, u₂) ∈ closure (capSmoothSet mu K₁ B ×ˢ capSmoothSet mu K₂ B) := by
    rw [closure_prod_eq]; exact ⟨hu₁, hu₂⟩
  refine (closure_minimal ?_ hcl) hprod
  rintro ⟨v₁, v₂⟩ ⟨⟨φ₁, hv₁, V₁, hV₁, hKV₁, hφ₁⟩, ⟨φ₂, hv₂, V₂, hV₂, hKV₂, hφ₂⟩⟩
  refine mem_capAdmissibleSet_of_ae_ge_one_nhd (hK₁.union hK₂) (union_subset hK₁B hK₂B)
    (φ₁.hasCompactSupport.union φ₂.hasCompactSupport)
    (union_subset φ₁.tsupport_subset φ₂.tsupport_subset)
    (hV₁.union hV₂) (union_subset_union hKV₁ hKV₂) ?_ ?_
  · filter_upwards [W1p.value_add_ae (P v₁ : W1p mu B 2) (P v₂ : W1p mu B 2),
      W1p.value_posPart (by norm_num) (v₁ : W1p mu B 2) ▸
        Lp.coeFn_posPart (W1p.value (v₁ : W1p mu B 2)),
      W1p.value_posPart (by norm_num) (v₂ : W1p mu B 2) ▸
        Lp.coeFn_posPart (W1p.value (v₂ : W1p mu B 2)),
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₁,
      W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₂]
      with x hadd hp1 hp2 h1 h2 hx
    change W1p.value ((P v₁ : W1p mu B 2) + (P v₂ : W1p mu B 2)) x = 0
    rw [hadd, Pi.add_apply]
    change W1p.value (W1p.posPart (by norm_num) (v₁ : W1p mu B 2)) x +
      W1p.value (W1p.posPart (by norm_num) (v₂ : W1p mu B 2)) x = 0
    rw [hp1, hp2, hv₁, hv₂, h1, h2,
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h), max_self, add_zero]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_add_ae (P v₁ : W1p mu B 2) (P v₂ : W1p mu B 2)),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_posPart (by norm_num) (v₁ : W1p mu B 2) ▸
          Lp.coeFn_posPart (W1p.value (v₁ : W1p mu B 2))),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_posPart (by norm_num) (v₂ : W1p mu B 2) ▸
          Lp.coeFn_posPart (W1p.value (v₂ : W1p mu B 2))),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₁),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ₂),
      ae_restrict_mem ((hV₁.union hV₂).inter B.isOpen).measurableSet]
      with x hadd hp1 hp2 h1 h2 hx
    change 1 ≤ W1p.value ((P v₁ : W1p mu B 2) + (P v₂ : W1p mu B 2)) x
    rw [hadd, Pi.add_apply]
    change 1 ≤ W1p.value (W1p.posPart (by norm_num) (v₁ : W1p mu B 2)) x +
      W1p.value (W1p.posPart (by norm_num) (v₂ : W1p mu B 2)) x
    rw [hp1, hp2, hv₁, hv₂, h1, h2]
    rcases hx.1 with hx1 | hx2
    · linarith [hφ₁ x hx1, le_max_left (φ₁ x) 0, le_max_right (φ₂ x) 0]
    · linarith [hφ₂ x hx2, le_max_left (φ₂ x) 0, le_max_right (φ₁ x) 0]

/-- Every element of `capAdmissibleSet mu K B` satisfies `1 ≤ W1p.value u` a.e. on `K`. -/
theorem ae_ge_one_of_mem_capAdmissibleSet {K : Set E} {B : Opens E} (hKB : K ⊆ (B : Set E))
    {u : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B) :
    ∀ᵐ x ∂mu.restrict K, 1 ≤ W1p.value (u : W1p mu B 2) x := by
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hu
  have hval_tend : Tendsto (fun n ↦ W1p.value (seq n : W1p mu B 2)) atTop
      (𝓝 (W1p.value (u : W1p mu B 2))) := by
    have h := (W1p0.valueL (mu := mu) (Omega := B) (p := 2)).continuous.tendsto u |>.comp hseq_tend
    simpa only [Function.comp_def, W1p0.valueL_apply] using h
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  have hge_each (n : ℕ) : ∀ᵐ x ∂mu.restrict K, 1 ≤ W1p.value (seq (ns n) : W1p mu B 2) x := by
    obtain ⟨φ, hφ, V, hV, hKV, hφ1⟩ := hseq_mem (ns n)
    have hφ_ae := ae_restrict_of_ae_restrict_of_subset hKB
      (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ)
    have hV_ae : ∀ᵐ x ∂mu.restrict K, x ∈ V :=
      ae_restrict_of_ae_restrict_of_subset hKV (ae_restrict_mem hV.measurableSet)
    rw [hφ]
    filter_upwards [hφ_ae, hV_ae] with x hx hxV
    rw [hx]; exact hφ1 x hxV
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKB hae, ae_all_iff.mpr hge_each]
    with x hlim hge
  exact ge_of_tendsto' hlim hge

/-- Dirichlet energy identity for test functions in `W^{1,2}(B, mu)`. -/
private lemma norm_gradient_ofTestFunctionₗ_sq (B : Opens E) (φ : 𝓓(B, ℝ)) :
    ENNReal.ofReal (‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)‖ ^ 2) =
      ∫⁻ x in (B : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
  have h1 : ‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)‖ ^ 2 =
      ∫ x in (B : Set E), ‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ) x‖ ^ 2 ∂mu :=
    (Lp.integral_norm_sq_eq_norm_sq _).symm
  rw [h1]
  have hcongr : (fun x ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ) x‖ ^ 2) =ᵐ[mu.restrict B]
      fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, _root_.gradient, LinearIsometryEquiv.norm_map]
  rw [integral_congr_ae hcongr]
  have hint : Integrable (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) (mu.restrict B) := by
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) :=
      ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2
    have hcpt : HasCompactSupport (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2) :=
      (φ.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    exact (hcont.integrable_of_hasCompactSupport hcpt).restrict
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Every element of `capAdmissibleSet mu K B` has squared gradient norm at least
`dirichletCapacity mu K B`. -/
theorem dirichletCapacity_le_of_mem_capAdmissibleSet {K : Set E} {B : Opens E}
    {u : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B) :
    dirichletCapacity mu K B ≤ ENNReal.ofReal (‖W1p.gradient (u : W1p mu B 2)‖ ^ 2) := by
  have hcont_grad : Continuous (fun v : W1p0 mu B 2 ↦ W1p.gradient (v : W1p mu B 2)) :=
    (W1p.gradient (mu := mu) (Omega := B) (p := 2)).continuous.comp continuous_subtypeVal
  have hcl : IsClosed {v : W1p0 mu B 2 |
      dirichletCapacity mu K B ≤ ENNReal.ofReal (‖W1p.gradient (v : W1p mu B 2)‖ ^ 2)} :=
    isClosed_le continuous_const (ENNReal.continuous_ofReal.comp (hcont_grad.norm.pow 2))
  refine (closure_minimal ?_ hcl) hu
  rintro v ⟨φ, hv, V, _, hKV, hφ1⟩
  change dirichletCapacity mu K B ≤ ENNReal.ofReal (‖W1p.gradient (v : W1p mu B 2)‖ ^ 2)
  rw [hv, norm_gradient_ofTestFunctionₗ_sq]
  exact dirichletCapacity_le_of_testFunction φ fun x hx ↦ hφ1 x (hKV hx)

/-- `dirichletCapacity mu K B` is finite whenever `K ⊆ B` is compact. -/
theorem dirichletCapacity_lt_top_of_isCompact {K : Set E} {B : Opens E}
    (hK : IsCompact K) (hKB : K ⊆ (B : Set E)) :
    dirichletCapacity mu K B < ⊤ := by
  obtain ⟨v, hv⟩ := nonempty_capAdmissibleSet (mu := mu) hK hKB
  exact (dirichletCapacity_le_of_mem_capAdmissibleSet hv).trans_lt ENNReal.ofReal_lt_top

/-- Any strict upper bound on `dirichletCapacity mu K B` is achieved in `capSmoothSet mu K B`. -/
theorem exists_mem_capSmoothSet_norm_gradient_sq_lt {K : Set E} {B : Opens E}
    (hK : IsCompact K) (hKB : K ⊆ (B : Set E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ capSmoothSet mu K B,
      ‖W1p.gradient (v : W1p mu B 2)‖ ^ 2 < (dirichletCapacity mu K B).toReal + ε := by
  have hfin : dirichletCapacity mu K B ≠ ⊤ :=
    (dirichletCapacity_lt_top_of_isCompact (mu := mu) hK hKB).ne
  set C : ℝ := (dirichletCapacity mu K B).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hlim : Tendsto (fun t : ℝ ↦ (1 + t) ^ 2 * (C + t)) (𝓝 (0 : ℝ)) (𝓝 C) := by
    have hc : Continuous (fun t : ℝ ↦ (1 + t) ^ 2 * (C + t)) :=
      ((continuous_const.add continuous_id).pow 2).mul (continuous_const.add continuous_id)
    simpa using hc.tendsto 0
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε / 2) (half_pos hε)
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_bound : (1 + t) ^ 2 * (C + t) < C + ε := by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ
    have := hδ_lt hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hlt_top : dirichletCapacity mu K B < ENNReal.ofReal (C + t) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  rw [dirichletCapacity_def] at hlt_top
  obtain ⟨c, ⟨φ, hφK, rfl⟩, hc_lt⟩ := sInf_lt_iff.mp hlt_top
  let ψ : 𝓓(B, ℝ) := (1 + t) • φ
  let v : W1p0 mu B 2 := ⟨W1p.ofTestFunctionₗ mu B 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  refine ⟨v, ⟨ψ, rfl, {x | 1 < ψ x}, isOpen_lt continuous_const ψ.contDiff.continuous,
    fun x hx ↦ ?_, fun _ hx ↦ le_of_lt hx⟩, ?_⟩
  · change 1 < (1 + t) * φ x
    have h1 := hφK x hx
    nlinarith
  · have hnorm_φ : ‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)‖ ^ 2 < C + t := by
      have hof : ENNReal.ofReal (‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)‖ ^ 2) <
          ENNReal.ofReal (C + t) := by
        rwa [norm_gradient_ofTestFunctionₗ_sq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hof
    have hnorm_ψ : ‖W1p.gradient (v : W1p mu B 2)‖ ^ 2 =
        (1 + t) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)‖ ^ 2 := by
      change ‖W1p.gradient (W1p.ofTestFunctionₗ mu B 2 ((1 + t) • φ))‖ ^ 2 = _
      rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [hnorm_ψ]
    exact (mul_lt_mul_of_pos_left hnorm_φ (by positivity)).trans ht_bound

end CapAdmissible

/-! ### 3. `a`-Capacitary Equilibrium Potential -/

section CapPotential

/-- `L^∞` coefficient bound for `energyIntegrand a 0 0` from uniform ellipticity. -/
theorem memLp_energyIntegrand_of_elliptic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B)) :
    MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
      ⊤ (mu.restrict B) :=
  hell.memLp_energyIntegrand_zero_zero ha

/-- Negation in the right slot of `energyFormH1`. -/
theorem energyFormH1_neg_right {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {B : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : EuclideanSpace ℝ ι → ℝ) (u v : W1p mu B 2) :
    energyFormH1 a b c u (-v) = -energyFormH1 a b c u v := by
  have h := energyFormH1_smul_right a b c (-1 : ℝ) u v
  simpa only [neg_one_smul, neg_one_mul] using h

/-- Subtraction in the right slot of `energyFormH1`. -/
theorem energyFormH1_sub_right_capacitary_potential {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ∞ (mu.restrict B))
    (u v₁ v₂ : W1p mu B 2) :
    energyFormH1 a b c u (v₁ - v₂) = energyFormH1 a b c u v₁ - energyFormH1 a b c u v₂ :=
  energyFormH1_sub_right hcoeff u v₁ v₂

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- Continuity of the diagonal quadratic form `v ↦ energyFormH1 a 0 0 v v` on `W_0^{1,2}(B, mu)`. -/
private lemma continuous_energyFormH1_diag {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B)) :
    Continuous (fun v : W1p0 mu B 2 ↦
      energyFormH1 a 0 0 (v : W1p mu B 2) (v : W1p mu B 2)) := by
  have hcoeff := hell.memLp_energyIntegrand_zero_zero ha
  have heq : (fun v : W1p0 mu B 2 ↦ energyFormH1 a 0 0 (v : W1p mu B 2) (v : W1p mu B 2)) =
      fun v : W1p0 mu B 2 ↦ energyFormH1L hcoeff (v : W1p mu B 2) (v : W1p mu B 2) := by
    ext v; exact (energyFormH1L_apply hcoeff _ _).symm
  rw [heq]
  exact ((energyFormH1L hcoeff).continuous₂).comp
    (continuous_subtypeVal.prodMk continuous_subtypeVal)

/-- Upper bound `energyFormH1 a 0 0 u u ≤ Lam * ‖∇u‖^2`. -/
theorem energyFormH1_self_le_mul_norm_gradient_sq {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B)) (u : W1p mu B 2) :
    energyFormH1 a 0 0 u u ≤ Lam * ‖W1p.gradient u‖ ^ 2 := by
  have hcoeff := hell.memLp_energyIntegrand_zero_zero ha
  rw [energyFormH1_zero_zero_eq_setIntegral, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_mono_ae
    ((integrable_energyIntegrand_jetField hcoeff u u).congr (Eventually.of_forall fun _ ↦ by simp))
    ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul Lam) ?_
  filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hx
  have hup := hell.upper_bound hx (W1p.gradient u x) (W1p.gradient u x)
  calc matrixBilinearForm (a x) (W1p.gradient u x) (W1p.gradient u x)
      ≤ |matrixBilinearForm (a x) (W1p.gradient u x) (W1p.gradient u x)| := le_abs_self _
    _ ≤ Lam * ‖W1p.gradient u x‖ * ‖W1p.gradient u x‖ := by
        simpa [matrixBilinearForm_apply] using hup
    _ = Lam * ‖W1p.gradient u x‖ ^ 2 := by ring

/-- Parallelogram identity for the symmetric energy form `energyFormH1 a 0 0`. -/
private lemma energyFormH1_parallelogram {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    (x y : W1p mu B 2) :
    energyFormH1 a 0 0 (x - y) (x - y) +
        4 * energyFormH1 a 0 0 ((2 : ℝ)⁻¹ • (x + y)) ((2 : ℝ)⁻¹ • (x + y)) =
      2 * energyFormH1 a 0 0 x x + 2 * energyFormH1 a 0 0 y y := by
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
      ⊤ (mu.restrict B) :=
    hell.memLp_energyIntegrand_zero_zero ha
  have hsym_ae : ∀ᵐ z ∂mu.restrict (B : Set (EuclideanSpace ℝ ι)), (a z).IsSymm :=
    (ae_restrict_mem B.isOpen.measurableSet).mono hsym
  have hsym_xy : energyFormH1 a 0 0 y x = energyFormH1 a 0 0 x y :=
    energyFormH1_comm_of_isSymm_ae hsym_ae y x
  have h1 : energyFormH1 a 0 0 (x - y) (x - y) =
      energyFormH1 a 0 0 x x - 2 * energyFormH1 a 0 0 x y + energyFormH1 a 0 0 y y := by
    rw [energyFormH1_sub_left hcoeff, energyFormH1_sub_right hcoeff,
      energyFormH1_sub_right hcoeff, hsym_xy]
    ring
  have h2 : 4 * energyFormH1 a 0 0 ((2 : ℝ)⁻¹ • (x + y)) ((2 : ℝ)⁻¹ • (x + y)) =
      energyFormH1 a 0 0 x x + 2 * energyFormH1 a 0 0 x y + energyFormH1 a 0 0 y y := by
    rw [energyFormH1_smul_left, energyFormH1_smul_right, energyFormH1_add_left hcoeff,
      energyFormH1_add_right hcoeff, energyFormH1_add_right hcoeff, hsym_xy]
    ring
  linarith

variable [Nonempty ι]

/-- **Existence and uniqueness of the `a`-capacitary equilibrium potential**: on a finite-measure
open set `B` and compact `K ⊆ B`, for any symmetric uniformly elliptic measurable matrix field `a`,
there is a unique minimizer `w ∈ capAdmissibleSet mu K B` of `v ↦ energyFormH1 a 0 0 v v`. -/
theorem existsUnique_capPotential
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    ∃! w : W1p0 mu B 2, w ∈ capAdmissibleSet mu K B ∧
      ∀ z ∈ capAdmissibleSet mu K B,
        energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2) ≤
          energyFormH1 a 0 0 (z : W1p mu B 2) (z : W1p mu B 2) := by
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hB hell.pos
  let A : Set (W1p0 mu B 2) := capAdmissibleSet mu K B
  let J : W1p0 mu B 2 → ℝ := fun v ↦ energyFormH1 a 0 0 (v : W1p mu B 2) (v : W1p mu B 2)
  have hcoerc' (v : W1p0 mu B 2) : c₀ * ‖(v : W1p mu B 2)‖ ^ 2 ≤ J v :=
    hcoerc (gamma := 0) hell ha aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v
  have hA_ne : A.Nonempty := nonempty_capAdmissibleSet hK hKB
  have hA_conv : Convex ℝ A := convex_capAdmissibleSet K B
  have hA_closed : IsClosed A := isClosed_capAdmissibleSet K B
  have hJ_nn (v : W1p0 mu B 2) : 0 ≤ J v := (mul_nonneg hc₀.le (sq_nonneg _)).trans (hcoerc' v)
  have hJA_ne : (J '' A).Nonempty := hA_ne.image J
  have hJA_bdd : BddBelow (J '' A) := ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hJ_nn v⟩
  set I : ℝ := sInf (J '' A)
  have hI_le (v : W1p0 mu B 2) (hv : v ∈ A) : I ≤ J v := csInf_le hJA_bdd ⟨v, hv, rfl⟩
  have hseq_ex (n : ℕ) : ∃ v ∈ A, J v < I + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hJA_ne (lt_add_of_pos_right I Nat.one_div_pos_of_nat)
    exact ⟨v, hv, hy⟩
  choose v hv_mem hv_lt using hseq_ex
  have hpar (x y : W1p0 mu B 2) :
      J (x - y) + 4 * J ((2 : ℝ)⁻¹ • (x + y)) = 2 * J x + 2 * J y :=
    energyFormH1_parallelogram hell ha hsym (x : W1p mu B 2) (y : W1p mu B 2)
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (c₀ * ε ^ 2))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid : (2 : ℝ)⁻¹ • (v m + v n) ∈ A := by
      simpa [smul_add] using hA_conv (hv_mem m) (hv_mem n)
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
    have hI_mid : I ≤ J ((2 : ℝ)⁻¹ • (v m + v n)) := hI_le _ hmid
    have hpar_mn := hpar (v m) (v n)
    have hm_mul : 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) := by ring
    have hn_mul : 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
    have hdiff_le : J (v m - v n) < 2 / ((m : ℝ) + 1) + 2 / ((n : ℝ) + 1) := by
      linarith [hv_lt m, hv_lt n]
    have hm1 : (N : ℝ) < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
    have hn1 : (N : ℝ) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hN_pos : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hm_inv : 2 / ((m : ℝ) + 1) < 2 / (N : ℝ) :=
      div_lt_div_of_pos_left two_pos hN_pos hm1
    have hn_inv : 2 / ((n : ℝ) + 1) < 2 / (N : ℝ) :=
      div_lt_div_of_pos_left two_pos hN_pos hn1
    have h4N : 4 / (N : ℝ) < c₀ * ε ^ 2 := by
      rw [div_lt_iff₀ hN_pos]
      have h := (div_lt_iff₀ (by positivity : 0 < c₀ * ε ^ 2)).mp hN
      linarith
    have h22 : 2 / (N : ℝ) + 2 / (N : ℝ) = 4 / (N : ℝ) := by ring
    have hnorm_sq : c₀ * ‖((v m - v n : W1p0 mu B 2) : W1p mu B 2)‖ ^ 2 < c₀ * ε ^ 2 :=
      (hcoerc' (v m - v n)).trans_lt (by linarith)
    have hsq : ‖((v m - v n : W1p0 mu B 2) : W1p mu B 2)‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hnorm_sq hc₀.le
    have hlt : ‖v m - v n‖ < ε := by
      have hcoe : ‖v m - v n‖ = ‖((v m - v n : W1p0 mu B 2) : W1p mu B 2)‖ := rfl
      rw [hcoe]
      nlinarith [norm_nonneg ((v m - v n : W1p0 mu B 2) : W1p mu B 2)]
    simpa [dist_eq_norm] using hlt
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hw_mem : w ∈ A := hA_closed.mem_of_tendsto hw_lim (Eventually.of_forall hv_mem)
  have hJ_cont : Continuous J := continuous_energyFormH1_diag hell ha
  have hw_val : J w = I := by
    have hJ_lim : Tendsto (fun n ↦ J (v n)) atTop (𝓝 (J w)) := (hJ_cont.tendsto w).comp hw_lim
    refine le_antisymm ?_ (hI_le w hw_mem)
    have hupper : Tendsto (fun n : ℕ ↦ I + 1 / ((n : ℝ) + 1)) atTop (𝓝 I) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := I)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto hJ_lim hupper (Eventually.of_forall fun n ↦ (hv_lt n).le)
  refine ⟨w, ⟨hw_mem, fun z hz ↦ hw_val.le.trans (hI_le z hz)⟩, fun z ⟨hz_mem, hz_min⟩ ↦ ?_⟩
  have hmid : (2 : ℝ)⁻¹ • (z + w) ∈ A := by
    simpa [smul_add] using hA_conv hz_mem hw_mem
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
  have hJz : J z = J w := le_antisymm (hz_min w hw_mem) (hw_val.le.trans (hI_le z hz_mem))
  have hJdiff : J (z - w) ≤ 0 := by
    have h1 := hpar z w
    have h2 : J w ≤ J ((2 : ℝ)⁻¹ • (z + w)) := hw_val.le.trans (hI_le _ hmid)
    linarith
  have hnorm0 : ‖((z - w : W1p0 mu B 2) : W1p mu B 2)‖ = 0 := by
    have hsq : ‖((z - w : W1p0 mu B 2) : W1p mu B 2)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right ((hcoerc' (z - w)).trans hJdiff) hc₀
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hnorm0))

/-- Canonical choice of the `a`-capacitary equilibrium potential of compact `K ⊆ B` in `B`. -/
def capPotential
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) : W1p0 mu B 2 :=
  (existsUnique_capPotential hB hK hKB hell ha hsym).choose

/-- Membership of `capPotential` in `capAdmissibleSet mu K B`. -/
@[simp] theorem capPotential_mem
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    capPotential hB hK hKB hell ha hsym ∈ capAdmissibleSet mu K B :=
  (existsUnique_capPotential hB hK hKB hell ha hsym).choose_spec.1.1

/-- Energy minimization property of `capPotential`. -/
theorem capPotential_energy_le_of_mem
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {z : W1p0 mu B 2} (hz : z ∈ capAdmissibleSet mu K B) :
    energyFormH1 a 0 0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)
        (capPotential hB hK hKB hell ha hsym : W1p mu B 2) ≤
      energyFormH1 a 0 0 (z : W1p mu B 2) (z : W1p mu B 2) :=
  (existsUnique_capPotential hB hK hKB hell ha hsym).choose_spec.1.2 z hz

/-- **Variational inequality** for `capPotential`: for all `z ∈ capAdmissibleSet mu K B`,
`a(w, w) ≤ a(w, z)`, equivalently `0 ≤ a(w, z - w)`. -/
theorem capPotential_variational_ineq
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {z : W1p0 mu B 2} (hz : z ∈ capAdmissibleSet mu K B) :
    0 ≤ energyFormH1 a 0 0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)
      ((z - capPotential hB hK hKB hell ha hsym : W1p0 mu B 2) : W1p mu B 2) := by
  set w := capPotential hB hK hKB hell ha hsym
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
      ⊤ (mu.restrict B) :=
    hell.memLp_energyIntegrand_zero_zero ha
  have hw_mem : w ∈ capAdmissibleSet mu K B := capPotential_mem hB hK hKB hell ha hsym
  have hsym_ae : ∀ᵐ x ∂mu.restrict (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm :=
    (ae_restrict_mem B.isOpen.measurableSet).mono hsym
  set d : W1p mu B 2 := (z : W1p mu B 2) - (w : W1p mu B 2)
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ 2 * energyFormH1 a 0 0 (w : W1p mu B 2) d + t * energyFormH1 a 0 0 d d := by
    intro t ht0 ht1
    have hcomb : (1 - t) • w + t • z ∈ capAdmissibleSet mu K B :=
      convex_capAdmissibleSet K B hw_mem hz (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hmin := capPotential_energy_le_of_mem hB hK hKB hell ha hsym hcomb
    have hrew : (((1 - t) • w + t • z : W1p0 mu B 2) : W1p mu B 2) =
        (w : W1p mu B 2) + t • d := by
      change (1 - t) • (w : W1p mu B 2) + t • (z : W1p mu B 2) = _
      dsimp only [d]; module
    rw [hrew, energyFormH1_add_left hcoeff, energyFormH1_add_right hcoeff,
      energyFormH1_add_right hcoeff, energyFormH1_smul_left, energyFormH1_smul_right,
      energyFormH1_smul_left, energyFormH1_smul_right,
      energyFormH1_comm_of_isSymm_ae hsym_ae d (w : W1p mu B 2)] at hmin
    have hmul : 0 ≤ t * (2 * energyFormH1 a 0 0 (w : W1p mu B 2) d +
        t * energyFormH1 a 0 0 d d) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul ht0
  have hlim : Tendsto (fun n : ℕ ↦ 2 * energyFormH1 a 0 0 (w : W1p mu B 2) d +
      (1 / ((n : ℝ) + 1)) * energyFormH1 a 0 0 d d) atTop
      (𝓝 (2 * energyFormH1 a 0 0 (w : W1p mu B 2) d)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (energyFormH1 a 0 0 d d))
  have hge : 0 ≤ 2 * energyFormH1 a 0 0 (w : W1p mu B 2) d :=
    ge_of_tendsto' hlim fun n ↦ hstep (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
  change 0 ≤ energyFormH1 a 0 0 (w : W1p mu B 2) d
  linarith

/-- Two-sided energy comparison between `capPotential` and `dirichletCapacity`. -/
theorem capPotential_energy_comparable_dirichletCapacity
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    lam * (dirichletCapacity mu K B).toReal ≤
        energyFormH1 a 0 0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)
          (capPotential hB hK hKB hell ha hsym : W1p mu B 2) ∧
      energyFormH1 a 0 0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)
          (capPotential hB hK hKB hell ha hsym : W1p mu B 2) ≤
        Lam * (dirichletCapacity mu K B).toReal := by
  set w := capPotential hB hK hKB hell ha hsym
  constructor
  · have hcap_le : (dirichletCapacity mu K B).toReal ≤ ‖W1p.gradient (w : W1p mu B 2)‖ ^ 2 := by
      have h := dirichletCapacity_le_of_mem_capAdmissibleSet
        (capPotential_mem hB hK hKB hell ha hsym)
      simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    exact (mul_le_mul_of_nonneg_left hcap_le hell.pos.le).trans
      (hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
        ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
        (w : W1p mu B 2))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hLam_pos : 0 < Lam := hell.pos.trans_le hell.le
    obtain ⟨v, hv_smooth, hv_lt⟩ :=
      exists_mem_capSmoothSet_norm_gradient_sq_lt (mu := mu) hK hKB (div_pos hε hLam_pos)
    have h1 := capPotential_energy_le_of_mem hB hK hKB hell ha hsym (subset_closure hv_smooth)
    have h2 := energyFormH1_self_le_mul_norm_gradient_sq hell ha (v : W1p mu B 2)
    have h3 : Lam * ‖W1p.gradient (v : W1p mu B 2)‖ ^ 2 <
        Lam * ((dirichletCapacity mu K B).toReal + ε / Lam) :=
      mul_lt_mul_of_pos_left hv_lt hLam_pos
    have h4 : Lam * ((dirichletCapacity mu K B).toReal + ε / Lam) =
        Lam * (dirichletCapacity mu K B).toReal + ε := by field_simp [hLam_pos.ne']
    linarith

/-- Nonnegativity `0 ≤ capPotential` a.e. on `B`. -/
theorem capPotential_nonneg_ae
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (capPotential hB hK hKB hell ha hsym : W1p mu B 2) x := by
  set w := capPotential hB hK hKB hell ha hsym
  let wp : W1p0 mu B 2 := ⟨W1p.posPart (by norm_num) (w : W1p mu B 2),
    W1p.posPart_mem_w1p0Submodule (by norm_num) w.property⟩
  have hwp_mem : wp ∈ capAdmissibleSet mu K B :=
    posPart_mem_capAdmissibleSet hK hKB (capPotential_mem hB hK hKB hell ha hsym)
  have hvar := capPotential_variational_ineq hB hK hKB hell ha hsym hwp_mem
  let wn : W1p0 mu B 2 := ⟨W1p.posPart (by norm_num) (-(w : W1p mu B 2)),
    W1p.posPart_mem_w1p0Submodule (by norm_num) ((w1p0Submodule mu B 2).neg_mem w.property)⟩
  have hdiff : ((wp - w : W1p0 mu B 2) : W1p mu B 2) = (wn : W1p mu B 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_sub_ae (wp : W1p mu B 2) (w : W1p mu B 2),
      W1p.value_posPart (by norm_num) (w : W1p mu B 2) ▸
        Lp.coeFn_posPart (W1p.value (w : W1p mu B 2)),
      W1p.value_posPart (by norm_num) (-(w : W1p mu B 2)) ▸
        Lp.coeFn_posPart (W1p.value (-(w : W1p mu B 2))),
      W1p.value_neg_ae (w : W1p mu B 2)] with x h1 h2 h3 h4
    change W1p.value ((wp : W1p mu B 2) - (w : W1p mu B 2)) x =
      W1p.value (W1p.posPart (by norm_num) (-(w : W1p mu B 2))) x
    rw [h1, Pi.sub_apply]
    change W1p.value (W1p.posPart (by norm_num) (w : W1p mu B 2)) x -
      W1p.value (w : W1p mu B 2) x =
      W1p.value (W1p.posPart (by norm_num) (-(w : W1p mu B 2))) x
    rw [h2, h3, h4, Pi.neg_apply]
    rcases le_total 0 (W1p.value (w : W1p mu B 2) x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_self]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub]
  rw [hdiff] at hvar
  have hneg : energyFormH1 a 0 0 (wn : W1p mu B 2) (wn : W1p mu B 2) ≤ 0 := by
    have h1 := energyFormH1_posPart_right (a := a) (b := 0) (c := 0) (-(w : W1p mu B 2))
    rw [energyFormH1_neg_left] at h1
    change energyFormH1 a 0 0 (W1p.posPart (by norm_num) (-(w : W1p mu B 2)))
      (W1p.posPart (by norm_num) (-(w : W1p mu B 2))) ≤ 0
    linarith
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hB hell.pos
  have hwn0 := value_eq_zero_of_energyFormH1_self_nonpos hc₀
    (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v) hneg
  filter_upwards [hwn0,
    W1p.value_posPart (by norm_num) (-(w : W1p mu B 2)) ▸
      Lp.coeFn_posPart (W1p.value (-(w : W1p mu B 2))),
    W1p.value_neg_ae (w : W1p mu B 2)] with x hz hp hn
  change W1p.value (W1p.posPart (by norm_num) (-(w : W1p mu B 2))) x = 0 at hz
  rw [hp, hn, Pi.neg_apply] at hz
  linarith [le_max_left (-W1p.value (w : W1p mu B 2) x) 0]

/-- Upper bound `capPotential ≤ 1` a.e. on `B`. -/
theorem capPotential_le_one_ae
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    ∀ᵐ x ∂mu.restrict B, W1p.value (capPotential hB hK hKB hell ha hsym : W1p mu B 2) x ≤ 1 := by
  set w := capPotential hB hK hKB hell ha hsym
  let wt : W1p0 mu B 2 := ⟨w1pTrunc zero_le_one (w : W1p mu B 2),
    w1pTrunc_mem_w1p0Submodule zero_le_one w.property⟩
  have hwt_mem : wt ∈ capAdmissibleSet mu K B :=
    w1pTrunc_one_mem_capAdmissibleSet hK hKB (capPotential_mem hB hK hKB hell ha hsym)
  have hvar := capPotential_variational_ineq hB hK hKB hell ha hsym hwt_mem
  let ex : W1p0 mu B 2 := ⟨W1p.posPartAbove (by norm_num) zero_le_one (w : W1p mu B 2),
    W1p.posPartAbove_mem_w1p0Submodule (by norm_num) zero_le_one w.property⟩
  have hdiff : ((wt - w : W1p0 mu B 2) : W1p mu B 2) = -(ex : W1p mu B 2) := by
    change w1pTrunc zero_le_one (w : W1p mu B 2) - (w : W1p mu B 2) =
      -W1p.posPartAbove (by norm_num) zero_le_one (w : W1p mu B 2)
    rw [w1pTrunc_def]; abel
  rw [hdiff, energyFormH1_neg_right] at hvar
  have hcoeff := hell.memLp_energyIntegrand_zero_zero ha
  have hvar' : energyFormH1 a 0 0 (w : W1p mu B 2)
      (W1p.posPartAbove (by norm_num) zero_le_one (w : W1p mu B 2)) ≤ 0 := by
    change 0 ≤ -energyFormH1 a 0 0 (w : W1p mu B 2)
      (W1p.posPartAbove (by norm_num) zero_le_one (w : W1p mu B 2)) at hvar
    linarith
  have hex_le : energyFormH1 a 0 0 (ex : W1p mu B 2) (ex : W1p mu B 2) ≤ 0 :=
    (energyFormH1_posPartAbove_self_le hcoeff (Eventually.of_forall fun _ ↦ le_rfl)
      zero_le_one (w : W1p mu B 2)).trans hvar'
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hB hell.pos
  have hex0 := value_eq_zero_of_energyFormH1_self_nonpos hc₀
    (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v) hex_le
  filter_upwards [hex0, W1p.value_posPartAbove_ae (by norm_num) zero_le_one (w : W1p mu B 2)]
    with x hz hp
  change W1p.value (W1p.posPartAbove (by norm_num) zero_le_one (w : W1p mu B 2)) x = 0 at hz
  rw [hp] at hz
  linarith [le_max_left (W1p.value (w : W1p mu B 2) x - 1) 0]

/-- `capPotential ≥ 1` a.e. on `K`. -/
theorem capPotential_ge_one_ae_on_compact
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    ∀ᵐ x ∂mu.restrict K, 1 ≤ W1p.value (capPotential hB hK hKB hell ha hsym : W1p mu B 2) x :=
  ae_ge_one_of_mem_capAdmissibleSet hKB (capPotential_mem hB hK hKB hell ha hsym)

/-- `capPotential` is a weak `a`-supersolution on `B`. -/
theorem capPotential_isSupersolution
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    ∀ v : W1p0 mu B 2,
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (v : W1p mu B 2) x) →
        0 ≤ energyFormH1 a 0 0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)
          (v : W1p mu B 2) := by
  intro v hv
  set w := capPotential hB hK hKB hell ha hsym
  have hmem := add_nonneg_mem_capAdmissibleSet hK hKB (capPotential_mem hB hK hKB hell ha hsym) hv
  simpa only [add_sub_cancel_left] using
    capPotential_variational_ineq hB hK hKB hell ha hsym hmem

/-- `capPotential` is weak `a`-harmonic on `B \ K`. -/
theorem capPotential_isHarmonic_sdiff
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    (v : W1p0 mu ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩ 2) :
    energyFormH1 a 0 0
      (W1p.restrictL (sdiff_subset :
        (⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩ : Opens _) ≤ B)
        (capPotential hB hK hKB hell ha hsym : W1p mu B 2))
      (v : W1p mu ⟨(B : Set (EuclideanSpace ℝ ι)) \ K, B.isOpen.sdiff hK.isClosed⟩ 2) = 0 := by
  let U : Opens (EuclideanSpace ℝ ι) := ⟨(B : Set _) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hU : U ≤ B := sdiff_subset
  set w := capPotential hB hK hKB hell ha hsym
  have hge (z : W1p0 mu U 2) :
      0 ≤ energyFormH1 a 0 0 (w : W1p mu B 2) (W1p0.extendByZeroL hU z : W1p mu B 2) := by
    have hmem := add_extendByZero_mem_capAdmissibleSet hK
      (capPotential_mem hB hK hKB hell ha hsym) z
    simpa only [add_sub_cancel_left] using
      capPotential_variational_ineq hB hK hKB hell ha hsym hmem
  have h0 : energyFormH1 a 0 0 (w : W1p mu B 2) (W1p0.extendByZeroL hU v : W1p mu B 2) = 0 := by
    have h1 := hge v
    have h2 := hge (-v)
    rw [map_neg, Submodule.coe_neg, energyFormH1_neg_right] at h2
    linarith
  exact (energyFormH1_restrictL a 0 0 hU (w : W1p mu B 2) v).trans h0

/-- **Least-supersolution comparison**: if `z ∈ W^{1,2}(B, mu)` is a weak `a`-supersolution on `B`
such that `min(capPotential, z) ∈ capAdmissibleSet mu K B`, then `capPotential ≤ z` a.e. on `B`. -/
theorem capPotential_le_of_inf_mem_capAdmissibleSet
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {z : W1p mu B 2}
    (hz_super : ∀ v : W1p0 mu B 2,
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (v : W1p mu B 2) x) →
        0 ≤ energyFormH1 a 0 0 z (v : W1p mu B 2))
    (hinf_mem : ∃ hm : w1pInf (capPotential hB hK hKB hell ha hsym : W1p mu B 2) z ∈
        w1p0Submodule mu B 2,
      (⟨w1pInf (capPotential hB hK hKB hell ha hsym : W1p mu B 2) z, hm⟩ : W1p0 mu B 2) ∈
        capAdmissibleSet mu K B) :
    ∀ᵐ x ∂mu.restrict B,
      W1p.value (capPotential hB hK hKB hell ha hsym : W1p mu B 2) x ≤ W1p.value z x := by
  set w := capPotential hB hK hKB hell ha hsym
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
      ⊤ (mu.restrict B) :=
    hell.memLp_energyIntegrand_zero_zero ha
  obtain ⟨hm_w1p0, hm_cap⟩ := hinf_mem
  let m : W1p0 mu B 2 := ⟨w1pInf (w : W1p mu B 2) z, hm_w1p0⟩
  let η : W1p0 mu B 2 := w - m
  have hη_eq : (η : W1p mu B 2) = W1p.posPart (by norm_num) ((w : W1p mu B 2) - z) := by
    change (w : W1p mu B 2) - w1pInf (w : W1p mu B 2) z = _; rw [w1pInf_def]; abel
  have hη_nn : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (η : W1p mu B 2) x := by
    rw [hη_eq]; filter_upwards [W1p.value_posPart (by norm_num) ((w : W1p mu B 2) - z) ▸
      Lp.coeFn_posPart (W1p.value ((w : W1p mu B 2) - z))] with x hx
    rw [hx]; exact le_max_right _ _
  have hvar := capPotential_variational_ineq hB hK hKB hell ha hsym hm_cap
  have hmw : ((m - w : W1p0 mu B 2) : W1p mu B 2) = -(η : W1p mu B 2) := by
    change (m : W1p mu B 2) - (w : W1p mu B 2) = -((w : W1p mu B 2) - (m : W1p mu B 2)); abel
  rw [hmw, energyFormH1_neg_right] at hvar
  have hsup := hz_super η hη_nn
  have hsub : energyFormH1 a 0 0 ((w : W1p mu B 2) - z) (η : W1p mu B 2) ≤ 0 := by
    rw [energyFormH1_sub_left hcoeff]; linarith
  have hself : energyFormH1 a 0 0 (η : W1p mu B 2) (η : W1p mu B 2) ≤ 0 := by
    rw [hη_eq] at hsub ⊢; rwa [energyFormH1_posPart_right] at hsub
  obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hB hell.pos
  have hη0 := value_eq_zero_of_energyFormH1_self_nonpos hc₀
    (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v) hself
  rw [hη_eq] at hη0
  filter_upwards [hη0,
    W1p.value_posPart (by norm_num) ((w : W1p mu B 2) - z) ▸
      Lp.coeFn_posPart (W1p.value ((w : W1p mu B 2) - z)),
    W1p.value_sub_ae (w : W1p mu B 2) z] with x hz hp hsubv
  rw [hp, hsubv, Pi.sub_apply] at hz
  linarith [le_max_left (W1p.value (w : W1p mu B 2) x - W1p.value z x) 0]

/-- **Subadditivity of `a`-capacitary potentials**: if `K ⊆ K₁ ∪ K₂ ⊆ B` are compact, then
`capPotential K ≤ capPotential K₁ + capPotential K₂` a.e. on `B`. -/
theorem capPotential_le_add_of_subset_union
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K K₁ K₂ : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hKB : K ⊆ (B : Set _)) (hK₁B : K₁ ⊆ (B : Set _)) (hK₂B : K₂ ⊆ (B : Set _))
    (hsub : K ⊆ K₁ ∪ K₂)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) :
    ∀ᵐ x ∂mu.restrict B,
      W1p.value (capPotential hB hK hKB hell ha hsym : W1p mu B 2) x ≤
        W1p.value (capPotential hB hK₁ hK₁B hell ha hsym : W1p mu B 2) x +
          W1p.value (capPotential hB hK₂ hK₂B hell ha hsym : W1p mu B 2) x := by
  set w := capPotential hB hK hKB hell ha hsym
  set w₁ := capPotential hB hK₁ hK₁B hell ha hsym
  set w₂ := capPotential hB hK₂ hK₂B hell ha hsym
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
      ⊤ (mu.restrict B) :=
    hell.memLp_energyIntegrand_zero_zero ha
  have hsum_cap : w₁ + w₂ ∈ capAdmissibleSet mu K B :=
    capAdmissibleSet_anti_left hsub B
      (add_mem_capAdmissibleSet_union hK₁ hK₂ hK₁B hK₂B
        (capPotential_mem hB hK₁ hK₁B hell ha hsym)
        (capPotential_mem hB hK₂ hK₂B hell ha hsym)
        (capPotential_nonneg_ae hB hK₁ hK₁B hell ha hsym)
        (capPotential_nonneg_ae hB hK₂ hK₂B hell ha hsym))
  have hsum_sup : ∀ v : W1p0 mu B 2,
      (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (v : W1p mu B 2) x) →
        0 ≤ energyFormH1 a 0 0 ((w₁ + w₂ : W1p0 mu B 2) : W1p mu B 2) (v : W1p mu B 2) := by
    intro v hv
    change 0 ≤ energyFormH1 a 0 0 ((w₁ : W1p mu B 2) + (w₂ : W1p mu B 2)) (v : W1p mu B 2)
    rw [energyFormH1_add_left hcoeff]
    exact add_nonneg
      (capPotential_isSupersolution hB hK₁ hK₁B hell ha hsym v hv)
      (capPotential_isSupersolution hB hK₂ hK₂B hell ha hsym v hv)
  have hle := capPotential_le_of_inf_mem_capAdmissibleSet hB hK hKB hell ha hsym hsum_sup
    ⟨w1pInf_mem_w1p0Submodule w.property (w₁ + w₂).property,
      w1pInf_mem_capAdmissibleSet hK hKB (capPotential_mem hB hK hKB hell ha hsym) hsum_cap⟩
  filter_upwards [hle, W1p.value_add_ae (w₁ : W1p mu B 2) (w₂ : W1p mu B 2)] with x hx hadd
  exact hx.trans_eq hadd

end CapPotential

end TauCeti.PDE

end
