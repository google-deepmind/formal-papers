/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import TauCeti.Analysis.Complex.PartialDeriv
public import PaperLib.Analysis.Convex.SchurConcave
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Mul

/-!
# Schur Convexity, Separable Karamata Sums, and the Marshall–Olkin Schur–Ostrowski Theorem

Building on `PaperLib.Analysis.Convex.SchurConcave` (`TauCeti.IsSymmetricSet`,
`TauCeti.IsPermInvariantOn`, `TauCeti.IsSchurConvexOn`, `TauCeti.IsSchurConcaveOn`), this module
develops the Marshall–Olkin Schur–Ostrowski differential criterion (`fderiv` and coordinate-update
`deriv` forms) under `namespace TauCeti` and provides thin `PaperLib.SchurConvex.*` compatibility
aliases and wrappers for downstream modules:

1. **Canonical Marshall–Olkin Schur–Ostrowski differential criteria (`TauCeti.*`)**:
   `TauCeti.deriv_comp_update`,
   `TauCeti.isSchurConvexOn_iff_fderiv`, `TauCeti.isSchurConcaveOn_iff_fderiv`,
   `TauCeti.isSchurConvexOn_iff_deriv_update`, `TauCeti.isSchurConcaveOn_iff_deriv_update`,
   `TauCeti.isSchurConvexOn_fin2_iff_deriv_update`, and
   `TauCeti.isSchurConcaveOn_fin2_iff_deriv_update` for continuous functions on convex symmetric
   domains `Ω` with nonempty interior that are Fréchet differentiable on `interior Ω`.
2. **Compatibility aliases (`PaperLib.SchurConvex.*`)**: `PaperLib.SchurConvex.IsPermInvariantSet`,
   `PaperLib.SchurConvex.IsPermInvariantOn`, `PaperLib.SchurConvex.SchurConvexOn`,
   `PaperLib.SchurConvex.SchurConcaveOn`, delegated closure/convexity/Karamata/Schur–Ostrowski
   wrappers, and strict/boundary sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

* `TauCeti.deriv_comp_update`,
  `TauCeti.isSchurConvexOn_iff_fderiv`, `TauCeti.isSchurConcaveOn_iff_fderiv`,
  `TauCeti.isSchurConvexOn_iff_deriv_update`, `TauCeti.isSchurConcaveOn_iff_deriv_update`,
  `TauCeti.isSchurConvexOn_fin2_iff_deriv_update`,
  `TauCeti.isSchurConcaveOn_fin2_iff_deriv_update`
* `PaperLib.SchurConvex.IsPermInvariantSet`, `PaperLib.SchurConvex.IsPermInvariantOn`,
  `PaperLib.SchurConvex.SchurConvexOn`, `PaperLib.SchurConvex.SchurConcaveOn` (compatibility aliases
  for `TauCeti.IsSymmetricSet`, `TauCeti.IsPermInvariantOn`, `TauCeti.IsSchurConvexOn`, and
  `TauCeti.IsSchurConcaveOn`)
* `PaperLib.SchurConvex.exists_schurConvexOn_not_schurConcaveOn_fin2`,
  `PaperLib.SchurConvex.exists_schurConvexOn_deriv_sub_eq_zero_fin2`

## References

* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2010, doi:10.1007/978-0-387-68276-1.
* A. W. Marshall, D. W. Walkup, and R. J.-B. Wets, *Order-preserving functions: Applications to
  majorization and order statistics*, Pacific J. Math. **23** (1967), 569–584,
  doi:10.2140/pjm.1967.23.569.
* T. Ando, *Majorization, doubly stochastic matrices, and comparison of eigenvalues*, Linear
  Algebra Appl. **118** (1989), 163–248, doi:10.1016/0024-3795(89)90580-6.
* Zhen-Hang Yang, *Recurrence relations of coefficients involving hypergeometric function with
  an application*, arXiv:2204.04709 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Topology

/-! ### 1. The Marshall–Olkin Schur–Ostrowski differential criterion (`TauCeti.*`) -/

namespace TauCeti

section SchurOstrowski

variable {n : ℕ}

/-- Evaluation of the `i`-th partial derivative `deriv (fun t ↦ φ (Function.update x i t)) (x i)`
via `fderiv` when `φ` is Fréchet differentiable at `x`. -/
theorem deriv_comp_update {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    deriv (fun t ↦ φ (Function.update x i t)) (x i) = fderiv ℝ φ x (Pi.single i 1) := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hφ.hasFDerivAt
  exact (hφ'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

/-- Derivative of `s ↦ φ (robinHood u i j s)` along a Robin Hood path when `φ` is Fréchet
differentiable at `robinHood u i j t`. -/
theorem hasDerivAt_comp_robinHood {φ : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {i j : Fin n}
    {t : ℝ} (hφ : DifferentiableAt ℝ φ (robinHood u i j t)) :
    HasDerivAt (fun s ↦ φ (robinHood u i j s))
      (fderiv ℝ φ (robinHood u i j t) (Pi.single (M := fun _ ↦ ℝ) j 1) -
        fderiv ℝ φ (robinHood u i j t) (Pi.single (M := fun _ ↦ ℝ) i 1)) t := by
  set v : Fin n → ℝ := Pi.single (M := fun _ ↦ ℝ) j 1 - Pi.single (M := fun _ ↦ ℝ) i 1
  have hline : HasDerivAt (fun s : ℝ ↦ robinHood u i j s) v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u + s • v) v t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add u
    simpa only [v, ← robinHood_eq_add_smul] using h1
  simpa only [Function.comp_def, v, map_sub] using hφ.hasFDerivAt.comp_hasDerivAt t hline

private lemma nonpos_of_hasDerivAt_zero_of_eventually_le {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : d ≤ 0 := by
  have hslope : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t ≤ 0 := by
    filter_upwards [hle, self_mem_nhdsWithin] with t hft (ht : 0 < t)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft) (by linarith)
  exact le_of_tendsto hslope hev

private lemma schurOstrowski_robinHood_step_le {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) {φ : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ φ (interior Ω)) (hφperm : IsPermInvariantOn Ω φ)
    (hcond : ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
      0 ≤ (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)))
    {u : Fin n → ℝ} (hu : u ∈ interior Ω) {i j : Fin n} (hij : i ≠ j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ u i - u j) :
    φ (robinHood u i j δ) ≤ φ u := by
  set δ' : ℝ := min δ (u i - u j - δ)
  have hδ'0 : 0 ≤ δ' := le_min hδ0 (sub_nonneg.mpr hδ1)
  have hδ'half : 2 * δ' ≤ u i - u j := by
    linarith [min_le_left δ (u i - u j - δ), min_le_right δ (u i - u j - δ)]
  have hδ'le : δ' ≤ u i - u j := by linarith
  have hmem_rh : ∀ t, 0 ≤ t → t ≤ u i - u j → robinHood u i j t ∈ interior Ω := fun t ht0 ht1 ↦
    hconv.interior.robinHood_mem hu (hsym.interior.swap hu i j) ht0 ht1
  have hφ_eq : φ (robinHood u i j δ) = φ (robinHood u i j δ') := by
    rcases min_cases δ (u i - u j - δ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [show δ' = δ from hmin]
    · rw [show δ' = u i - u j - δ from hmin, robinHood_swap_symm u hij δ]
      exact isPermInvariantOn_def.mp hφperm
        (interior_subset (hmem_rh (u i - u j - δ) (sub_nonneg.mpr hδ1) (by linarith)))
        (Equiv.swap i j)
  rw [hφ_eq]
  rcases hδ'0.eq_or_lt with h0 | hpos
  · rw [← h0, robinHood_zero]
  · set γ : ℝ → Fin n → ℝ := fun t ↦ robinHood u i j t
    have hγ_cont : Continuous γ := by
      simp only [γ, robinHood_eq_add_smul]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hcomp_cont : ContinuousOn (φ ∘ γ) (Set.Icc 0 δ') :=
      hdiff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hmem_rh t ht.1 (ht.2.trans hδ'le)
    have hcomp_deriv : ∀ t ∈ interior (Set.Icc 0 δ'),
        HasDerivAt (φ ∘ γ)
          (fderiv ℝ φ (γ t) (Pi.single j 1) - fderiv ℝ φ (γ t) (Pi.single i 1)) t := by
      rw [interior_Icc]
      intro t ht
      have hmem : γ t ∈ interior Ω := hmem_rh t ht.1.le (ht.2.le.trans hδ'le)
      exact hasDerivAt_comp_robinHood
        ((hdiff _ hmem).differentiableAt (isOpen_interior.mem_nhds hmem))
    have hcomp_diff : DifferentiableOn ℝ (φ ∘ γ) (interior (Set.Icc 0 δ')) :=
      fun t ht ↦ (hcomp_deriv t ht).differentiableAt.differentiableWithinAt
    have hcomp_nonpos : ∀ t ∈ interior (Set.Icc 0 δ'), deriv (φ ∘ γ) t ≤ 0 := by
      intro t ht
      rw [(hcomp_deriv t ht).deriv]
      rw [interior_Icc] at ht
      have ht_lt : t < δ' := ht.2
      have hmem : γ t ∈ interior Ω := hmem_rh t ht.1.le (ht_lt.le.trans hδ'le)
      have hgap_pos : 0 < γ t i - γ t j := by
        simp only [γ, robinHood_apply_left u hij, robinHood_apply_right u hij]
        linarith
      have hc := hcond (γ t) hmem i j hij
      have hge : 0 ≤ fderiv ℝ φ (γ t) (Pi.single i 1) - fderiv ℝ φ (γ t) (Pi.single j 1) :=
        nonneg_of_mul_nonneg_right hc hgap_pos
      linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 δ') hcomp_cont hcomp_diff hcomp_nonpos
    have hle := hanti (Set.left_mem_Icc.mpr hpos.le) (Set.right_mem_Icc.mpr hpos.le) hpos.le
    have hrh0 : γ 0 = u := robinHood_zero u i j
    simpa only [Function.comp_apply, hrh0] using hle

/-- **Marshall–Olkin Schur–Ostrowski theorem (`fderiv` form):** on a convex, symmetric
domain `Ω ⊆ Fin n → ℝ` with nonempty interior, a function `φ` that is continuous on `Ω` and Fréchet
differentiable on `interior Ω` is Schur-convex on `Ω` iff `φ` is permutation-invariant on `Ω` and
`(x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≥ 0` on `interior Ω`.
-/
theorem isSchurConvexOn_iff_fderiv {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    IsSchurConvexOn Ω φ ↔
      IsPermInvariantOn Ω φ ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) := by
  constructor
  · intro hφ
    refine ⟨hφ.isPermInvariantOn hsym, fun x hx i j hij ↦ ?_⟩
    have hdiff_x : DifferentiableAt ℝ φ x :=
      (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
    have hbranch : ∀ a b : Fin n, a ≠ b → x b < x a →
        0 ≤ (x a - x b) * (fderiv ℝ φ x (Pi.single a 1) - fderiv ℝ φ x (Pi.single b 1)) := by
      intro a b _ hlt
      set γ : ℝ → Fin n → ℝ := fun t ↦ robinHood x a b t
      have hγ_cont : Continuous γ := by
        simp only [γ, robinHood_eq_add_smul]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hrh0 : robinHood x a b 0 = x := robinHood_zero x a b
      have hdiff0 : DifferentiableAt ℝ φ (robinHood x a b 0) := hrh0.symm ▸ hdiff_x
      have hderiv0 : HasDerivAt (φ ∘ γ)
          (fderiv ℝ φ x (Pi.single b 1) - fderiv ℝ φ x (Pi.single a 1)) 0 := by
        have hd := hasDerivAt_comp_robinHood hdiff0
        rwa [hrh0] at hd
      have hnhds_int : {t : ℝ | γ t ∈ interior Ω} ∈ 𝓝 (0 : ℝ) :=
        hγ_cont.continuousAt.preimage_mem_nhds
          (by simpa [γ, hrh0] using isOpen_interior.mem_nhds hx)
      have hnhds_lt : Set.Iio (x a - x b) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (sub_pos.mpr hlt)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ ∘ γ) t ≤ (φ ∘ γ) 0 := by
        filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hnhds_int hnhds_lt),
          self_mem_nhdsWithin] with t ⟨ht_int, ht_lt⟩ (ht_pos : 0 < t)
        simp only [Function.comp_apply, γ, hrh0]
        exact isSchurConvexOn_def.mp hφ (interior_subset ht_int) (interior_subset hx)
          (majorizedBy_robinHood x a b ht_pos.le (le_of_lt ht_lt))
      have hle0 := nonpos_of_hasDerivAt_zero_of_eventually_le hderiv0 hev
      exact mul_nonneg (sub_nonneg.mpr hlt.le) (by linarith)
    rcases lt_trichotomy (x j) (x i) with hlt | heq | hgt
    · exact hbranch i j hij hlt
    · simp [heq]
    · linarith [hbranch j i hij.symm hgt]
  · rintro ⟨hφperm, hcond⟩
    have hint_schur : IsSchurConvexOn (interior Ω) φ := by
      refine isSchurConvexOn_def.mpr fun {x} hx {y} hy hxy ↦ ?_
      set K : Set (Fin n → ℝ) := {w | w ∈ interior Ω ∧ φ w ≤ φ y}
      have hyK : decSort y ∈ K :=
        ⟨hsym.interior.decSort_mem hy, (hφperm.apply_decSort_eq (interior_subset hy)).le⟩
      have hKstep : ∀ u ∈ K, ∀ (i j : Fin n) (δ : ℝ),
          0 ≤ δ → δ ≤ u i - u j → robinHood u i j δ ∈ K := by
        intro u hu i j δ hδ0 hδ1
        refine ⟨hconv.interior.robinHood_mem hu.1 (hsym.interior.swap hu.1 i j) hδ0 hδ1, ?_⟩
        rcases eq_or_ne i j with rfl | hij
        · simpa using hu.2
        · exact (schurOstrowski_robinHood_step_le hconv hsym hdiff hφperm hcond
            hu.1 hij hδ0 hδ1).trans hu.2
      have hxK : decSort x ∈ K :=
        mem_of_prefixSum_le_of_sum_eq hKstep hyK (decSort_antitone x)
          (weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy)
          (by rw [sum_decSort, sum_decSort, hxy.sum_eq])
      exact (hφperm.apply_decSort_eq (interior_subset hx)).symm.trans_le hxK.2
    refine isSchurConvexOn_def.mpr fun {x} hx {y} hy hxy ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [Subsingleton.elim x y]
    · obtain ⟨z₀, hz₀⟩ := hne
      set μ : ℝ := (∑ r, z₀ r) / (n : ℝ)
      set zBar : Fin n → ℝ := fun _ ↦ μ
      have hzBar_int : zBar ∈ interior Ω :=
        (majorizedBy_const_average hnpos).mem_of_convex_of_isSymmetricSet
          hconv.interior hsym.interior hz₀
      set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
      have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
      have hε_lt1 : ∀ k, ε k < 1 := fun k ↦
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hε_tendsto : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simp only [ε, one_div]
        exact tendsto_inv_atTop_zero.comp h1
      set xSeq : ℕ → Fin n → ℝ := fun k ↦ (1 - ε k) • x + ε k • zBar
      set ySeq : ℕ → Fin n → ℝ := fun k ↦ (1 - ε k) • y + ε k • zBar
      have hx_int : ∀ k, xSeq k ∈ interior Ω := fun k ↦
        hconv.combo_self_interior_mem_interior hx hzBar_int
          (sub_nonneg.mpr (hε_lt1 k).le) (hε_pos k) (sub_add_cancel 1 _)
      have hy_int : ∀ k, ySeq k ∈ interior Ω := fun k ↦
        hconv.combo_self_interior_mem_interior hy hzBar_int
          (sub_nonneg.mpr (hε_lt1 k).le) (hε_pos k) (sub_add_cancel 1 _)
      have hmaj_seq : ∀ k, MajorizedBy (xSeq k) (ySeq k) := fun k ↦
        (hxy.smul (1 - ε k)).add_const (ε k * μ)
      have hφ_le_seq : ∀ k, φ (xSeq k) ≤ φ (ySeq k) := fun k ↦
        isSchurConvexOn_def.mp hint_schur (hx_int k) (hy_int k) (hmaj_seq k)
      have htendsto_pt (w : Fin n → ℝ) :
          Tendsto (fun k ↦ (1 - ε k) • w + ε k • zBar) atTop (𝓝 w) := by
        have h1 : Tendsto (fun k ↦ (1 - ε k) • w) atTop (𝓝 ((1 - (0 : ℝ)) • w)) :=
          (tendsto_const_nhds.sub hε_tendsto).smul tendsto_const_nhds
        have h2 : Tendsto (fun k ↦ ε k • zBar) atTop (𝓝 ((0 : ℝ) • zBar)) :=
          hε_tendsto.smul tendsto_const_nhds
        simpa using h1.add h2
      have hφx : Tendsto (fun k ↦ φ (xSeq k)) atTop (𝓝 (φ x)) :=
        (hcont x hx).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨htendsto_pt x,
            Eventually.of_forall fun k ↦ interior_subset (hx_int k)⟩)
      have hφy : Tendsto (fun k ↦ φ (ySeq k)) atTop (𝓝 (φ y)) :=
        (hcont y hy).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨htendsto_pt y,
            Eventually.of_forall fun k ↦ interior_subset (hy_int k)⟩)
      exact le_of_tendsto_of_tendsto hφx hφy (Eventually.of_forall hφ_le_seq)

/-- **Marshall–Olkin Schur–Ostrowski theorem (`fderiv` form for Schur concavity):** dual criterion
with `(x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≤ 0`. -/
theorem isSchurConcaveOn_iff_fderiv {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    IsSchurConcaveOn Ω φ ↔
      IsPermInvariantOn Ω φ ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≤ 0 := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn,
    isSchurConvexOn_iff_fderiv hconv hsym hne hcont.neg hdiff.neg]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    (forall₂_congr fun x _ ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  rw [fderiv_neg, neg_apply, neg_apply]
  constructor <;> intro h <;> linarith

/-- **Marshall–Olkin Schur–Ostrowski theorem:** on a convex, symmetric domain
`Ω ⊆ Fin n → ℝ` with nonempty interior, a function `φ` that is continuous on `Ω` and Fréchet
differentiable on `interior Ω` is Schur-convex on `Ω` iff `φ` is permutation-invariant on `Ω` and
`(x i - x j) * (∂_i φ x - ∂_j φ x) ≥ 0` on `interior Ω`. -/
theorem isSchurConvexOn_iff_deriv_update {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    IsSchurConvexOn Ω φ ↔
      IsPermInvariantOn Ω φ ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) *
            (deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              deriv (fun t ↦ φ (Function.update x j t)) (x j)) := by
  rw [isSchurConvexOn_iff_fderiv hconv hsym hne hcont hdiff]
  refine and_congr Iff.rfl
    (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  have hdx : DifferentiableAt ℝ φ x := (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
  rw [deriv_comp_update hdx i, deriv_comp_update hdx j]

/-- **Marshall–Olkin Schur–Ostrowski theorem for Schur concavity:** on a convex,
symmetric domain `Ω ⊆ Fin n → ℝ` with nonempty interior, a function `φ` that is
continuous on `Ω` and Fréchet differentiable on `interior Ω` is Schur-concave on `Ω` iff `φ` is
permutation-invariant on `Ω` and `(x i - x j) * (∂_i φ x - ∂_j φ x) ≤ 0` on `interior Ω`. -/
theorem isSchurConcaveOn_iff_deriv_update {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    IsSchurConcaveOn Ω φ ↔
      IsPermInvariantOn Ω φ ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          (x i - x j) *
            (deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              deriv (fun t ↦ φ (Function.update x j t)) (x j)) ≤ 0 := by
  rw [isSchurConcaveOn_iff_fderiv hconv hsym hne hcont hdiff]
  refine and_congr Iff.rfl
    (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  have hdx : DifferentiableAt ℝ φ x := (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
  rw [deriv_comp_update hdx i, deriv_comp_update hdx j]

private lemma update_fin2_zero (x : Fin 2 → ℝ) (t : ℝ) : Function.update x 0 t = ![t, x 1] := by
  ext k; fin_cases k <;> rfl

private lemma update_fin2_one (x : Fin 2 → ℝ) (t : ℝ) : Function.update x 1 t = ![x 0, t] := by
  ext k; fin_cases k <;> rfl

/-- **Planar Schur–Ostrowski criterion (`Fin 2`):** on a convex, symmetric domain
`Ω ⊆ Fin 2 → ℝ` with nonempty interior, Schur convexity reduces to permutation invariance on `Ω`
and `0 ≤ (x 1 - x 0) * (∂_1 φ x - ∂_0 φ x)` at off-diagonal interior points `x 0 ≠ x 1`. -/
theorem isSchurConvexOn_fin2_iff_deriv_update {Ω : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    IsSchurConvexOn Ω φ ↔
      IsPermInvariantOn Ω φ ∧
        ∀ x ∈ interior Ω, x 0 ≠ x 1 →
          0 ≤ (x 1 - x 0) *
            (deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0)) := by
  rw [isSchurConvexOn_iff_deriv_update hconv hsym hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  constructor
  · intro h _
    simpa only [update_fin2_zero, update_fin2_one] using h 1 0 (by decide)
  · intro h i j hij
    rcases eq_or_ne (x 0) (x 1) with heq | hne_coord
    · fin_cases i <;> fin_cases j <;> simp_all
    · have h10 := h hne_coord
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.mk_one, update_fin2_zero, update_fin2_one]
        linarith
      · simpa only [Fin.mk_one, Fin.zero_eta, update_fin2_zero, update_fin2_one] using h10
      · exact absurd rfl hij

/-- **Planar Schur–Ostrowski criterion for Schur concavity (`Fin 2`):** on a convex,
symmetric domain `Ω ⊆ Fin 2 → ℝ` with nonempty interior, Schur concavity reduces to
permutation invariance on `Ω` and `(x 1 - x 0) * (∂_1 φ x - ∂_0 φ x) ≤ 0` at off-diagonal interior
points `x 0 ≠ x 1`. -/
theorem isSchurConcaveOn_fin2_iff_deriv_update {Ω : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Ω)
    (hsym : IsSymmetricSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    IsSchurConcaveOn Ω φ ↔
      IsPermInvariantOn Ω φ ∧
        ∀ x ∈ interior Ω, x 0 ≠ x 1 →
          (x 1 - x 0) *
            (deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0)) ≤ 0 := by
  rw [isSchurConcaveOn_iff_deriv_update hconv hsym hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  constructor
  · intro h _
    simpa only [update_fin2_zero, update_fin2_one] using h 1 0 (by decide)
  · intro h i j hij
    rcases eq_or_ne (x 0) (x 1) with heq | hne_coord
    · fin_cases i <;> fin_cases j <;> simp_all
    · have h10 := h hne_coord
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.mk_one, update_fin2_zero, update_fin2_one]
        linarith
      · simpa only [Fin.mk_one, Fin.zero_eta, update_fin2_zero, update_fin2_one] using h10
      · exact absurd rfl hij

end SchurOstrowski

end TauCeti

/-! ### 2. Compatibility aliases and wrappers (`PaperLib.SchurConvex.*`) -/

namespace PaperLib.SchurConvex

open TauCeti

section PermInvariance

variable {n : ℕ} {Ω Ω₁ Ω₂ : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}

/-- Compatibility alias for `TauCeti.IsSymmetricSet`. -/
abbrev IsPermInvariantSet (Ω : Set (Fin n → ℝ)) : Prop :=
  TauCeti.IsSymmetricSet Ω

theorem isPermInvariantSet_def :
    IsPermInvariantSet Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω :=
  TauCeti.isSymmetricSet_def

@[grind =]
theorem isPermInvariantSet_iff :
    IsPermInvariantSet Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω :=
  TauCeti.isSymmetricSet_iff

theorem IsPermInvariantSet.comp_perm_mem (hΩ : IsPermInvariantSet Ω) {x : Fin n → ℝ} (hx : x ∈ Ω)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ Ω :=
  TauCeti.isSymmetricSet_def.mp hΩ hx σ

theorem IsPermInvariantSet.comp_perm_mem_iff (hΩ : IsPermInvariantSet Ω) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ Ω ↔ x ∈ Ω :=
  TauCeti.IsSymmetricSet.comp_perm_mem_iff hΩ x σ

theorem IsPermInvariantSet.decSort_mem (hΩ : IsPermInvariantSet Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    decSort x ∈ Ω :=
  TauCeti.IsSymmetricSet.decSort_mem hΩ hx

theorem IsPermInvariantSet.incSort_mem (hΩ : IsPermInvariantSet Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    incSort x ∈ Ω :=
  TauCeti.IsSymmetricSet.incSort_mem hΩ hx

theorem IsPermInvariantSet.univ : IsPermInvariantSet (Set.univ : Set (Fin n → ℝ)) :=
  TauCeti.isSymmetricSet_univ

theorem IsPermInvariantSet.interior (hΩ : IsPermInvariantSet Ω) :
    IsPermInvariantSet (_root_.interior Ω) :=
  TauCeti.IsSymmetricSet.interior hΩ

/-- Compatibility alias for `TauCeti.IsPermInvariantOn` (with swapped arguments). -/
abbrev IsPermInvariantOn (φ : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  TauCeti.IsPermInvariantOn Ω φ

theorem isPermInvariantOn_def :
    IsPermInvariantOn φ Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x :=
  TauCeti.isPermInvariantOn_def

@[grind =]
theorem isPermInvariantOn_iff :
    IsPermInvariantOn φ Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x :=
  TauCeti.isPermInvariantOn_iff

theorem IsPermInvariantOn.comp_perm_eq (hφ : IsPermInvariantOn φ Ω) {x : Fin n → ℝ} (hx : x ∈ Ω)
    (σ : Equiv.Perm (Fin n)) : φ (x ∘ σ) = φ x :=
  TauCeti.isPermInvariantOn_def.mp hφ hx σ

theorem IsPermInvariantOn.mono (hφ : IsPermInvariantOn φ Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsPermInvariantOn φ Ω₁ :=
  TauCeti.IsPermInvariantOn.mono hφ hsub

theorem IsPermInvariantOn.decSort_eq (hφ : IsPermInvariantOn φ Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    φ (decSort x) = φ x :=
  TauCeti.IsPermInvariantOn.apply_decSort_eq hφ hx

theorem IsPermInvariantOn.incSort_eq (hφ : IsPermInvariantOn φ Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    φ (incSort x) = φ x :=
  TauCeti.IsPermInvariantOn.apply_incSort_eq hφ hx

theorem IsPermInvariantOn.neg (hφ : IsPermInvariantOn φ Ω) : IsPermInvariantOn (-φ) Ω :=
  TauCeti.IsPermInvariantOn.neg hφ

theorem isPermInvariantSet_fin2_iff {Ω : Set (Fin 2 → ℝ)} :
    IsPermInvariantSet Ω ↔ ∀ x ∈ Ω, ![x 1, x 0] ∈ Ω :=
  TauCeti.isSymmetricSet_fin2_iff

theorem isPermInvariantOn_fin2_iff {φ : (Fin 2 → ℝ) → ℝ} {Ω : Set (Fin 2 → ℝ)} :
    IsPermInvariantOn φ Ω ↔ ∀ x ∈ Ω, φ ![x 1, x 0] = φ x :=
  TauCeti.isPermInvariantOn_fin2_iff

theorem MajorizedBy.mem_of_convex_of_isPermInvariantSet {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hconv : Convex ℝ Ω) (hperm : IsPermInvariantSet Ω) (hy : y ∈ Ω) :
    x ∈ Ω :=
  TauCeti.MajorizedBy.mem_of_convex_of_isSymmetricSet hxy hconv hperm hy

end PermInvariance

section MajorizationGeometry

variable {n : ℕ}

theorem isPermInvariantSet_setOf_majorizedBy_right (y : Fin n → ℝ) :
    IsPermInvariantSet {x : Fin n → ℝ | MajorizedBy x y} :=
  TauCeti.isSymmetricSet_setOf_majorizedBy y

theorem convex_setOf_majorizedBy_right (y : Fin n → ℝ) :
    Convex ℝ {x : Fin n → ℝ | MajorizedBy x y} :=
  TauCeti.convex_setOf_majorizedBy y

theorem majorizedBy_robinHood (x : Fin n → ℝ) (i j : Fin n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ x i - x j) : MajorizedBy (robinHood x i j δ) x :=
  TauCeti.majorizedBy_robinHood x i j hδ hδ'

theorem MajorizedBy.add_const {x y : Fin n → ℝ} (hxy : MajorizedBy x y) (c : ℝ) :
    MajorizedBy (fun i ↦ x i + c) (fun i ↦ y i + c) :=
  TauCeti.MajorizedBy.add_const hxy c

theorem majorizedBy_const_average {z : Fin n → ℝ} (hn : 0 < n) :
    MajorizedBy (fun _ : Fin n ↦ (∑ r, z r) / (n : ℝ)) z :=
  TauCeti.majorizedBy_const_average hn

end MajorizationGeometry

section SchurBasic

variable {n : ℕ} {Ω Ω₁ Ω₂ : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}

/-- Compatibility alias for `TauCeti.IsSchurConvexOn`. -/
abbrev SchurConvexOn (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConvexOn Ω φ

theorem schurConvexOn_def :
    SchurConvexOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ x ≤ φ y :=
  TauCeti.isSchurConvexOn_def

@[grind =]
theorem schurConvexOn_iff :
    SchurConvexOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ x ≤ φ y :=
  TauCeti.isSchurConvexOn_iff

theorem SchurConvexOn.le (hφ : SchurConvexOn Ω φ) {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : MajorizedBy x y) : φ x ≤ φ y :=
  TauCeti.isSchurConvexOn_def.mp hφ hx hy hxy

/-- Compatibility alias for `TauCeti.IsSchurConcaveOn`. -/
abbrev SchurConcaveOn (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConcaveOn Ω φ

theorem schurConcaveOn_def :
    SchurConcaveOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ y ≤ φ x :=
  TauCeti.isSchurConcaveOn_def

@[grind =]
theorem schurConcaveOn_iff :
    SchurConcaveOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ y ≤ φ x :=
  TauCeti.isSchurConcaveOn_iff

theorem SchurConcaveOn.le (hφ : SchurConcaveOn Ω φ) {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : MajorizedBy x y) : φ y ≤ φ x :=
  TauCeti.isSchurConcaveOn_def.mp hφ hx hy hxy

theorem schurConcaveOn_iff_neg_schurConvexOn :
    SchurConcaveOn Ω φ ↔ SchurConvexOn Ω (-φ) :=
  TauCeti.isSchurConcaveOn_iff_neg_isSchurConvexOn

theorem schurConvexOn_iff_neg_schurConcaveOn :
    SchurConvexOn Ω φ ↔ SchurConcaveOn Ω (-φ) :=
  TauCeti.isSchurConvexOn_iff_neg_isSchurConcaveOn

theorem SchurConvexOn.neg (hφ : SchurConvexOn Ω φ) : SchurConcaveOn Ω (-φ) :=
  TauCeti.IsSchurConvexOn.neg hφ

theorem SchurConcaveOn.neg (hφ : SchurConcaveOn Ω φ) : SchurConvexOn Ω (-φ) :=
  TauCeti.IsSchurConcaveOn.neg hφ

theorem SchurConvexOn.mono (hφ : SchurConvexOn Ω₂ φ) (hsub : Ω₁ ⊆ Ω₂) : SchurConvexOn Ω₁ φ :=
  TauCeti.IsSchurConvexOn.mono hφ hsub

theorem SchurConcaveOn.mono (hφ : SchurConcaveOn Ω₂ φ) (hsub : Ω₁ ⊆ Ω₂) : SchurConcaveOn Ω₁ φ :=
  TauCeti.IsSchurConcaveOn.mono hφ hsub

theorem SchurConvexOn.isPermInvariantOn (hφ : SchurConvexOn Ω φ) (hΩ : IsPermInvariantSet Ω) :
    IsPermInvariantOn φ Ω :=
  TauCeti.IsSchurConvexOn.isPermInvariantOn hφ hΩ

theorem SchurConcaveOn.isPermInvariantOn (hφ : SchurConcaveOn Ω φ) (hΩ : IsPermInvariantSet Ω) :
    IsPermInvariantOn φ Ω :=
  TauCeti.IsSchurConcaveOn.isPermInvariantOn hφ hΩ

theorem schurConvexOn_const (c : ℝ) : SchurConvexOn Ω (fun _ ↦ c) :=
  TauCeti.isSchurConvexOn_const Ω c

theorem schurConcaveOn_const (c : ℝ) : SchurConcaveOn Ω (fun _ ↦ c) :=
  TauCeti.isSchurConcaveOn_const Ω c

theorem SchurConvexOn.add (hφ : SchurConvexOn Ω φ) (hψ : SchurConvexOn Ω ψ) :
    SchurConvexOn Ω (φ + ψ) :=
  TauCeti.IsSchurConvexOn.add hφ hψ

theorem SchurConcaveOn.add (hφ : SchurConcaveOn Ω φ) (hψ : SchurConcaveOn Ω ψ) :
    SchurConcaveOn Ω (φ + ψ) :=
  TauCeti.IsSchurConcaveOn.add hφ hψ

theorem SchurConvexOn.smul (hφ : SchurConvexOn Ω φ) {c : ℝ} (hc : 0 ≤ c) :
    SchurConvexOn Ω (c • φ) :=
  TauCeti.IsSchurConvexOn.smul hφ hc

theorem SchurConcaveOn.smul (hφ : SchurConcaveOn Ω φ) {c : ℝ} (hc : 0 ≤ c) :
    SchurConcaveOn Ω (c • φ) :=
  TauCeti.IsSchurConcaveOn.smul hφ hc

theorem SchurConvexOn.comp_monotone (hφ : SchurConvexOn Ω φ) {g : ℝ → ℝ} (hg : Monotone g) :
    SchurConvexOn Ω (g ∘ φ) :=
  TauCeti.IsSchurConvexOn.comp_monotone hφ hg

theorem SchurConcaveOn.comp_monotone (hφ : SchurConcaveOn Ω φ) {g : ℝ → ℝ} (hg : Monotone g) :
    SchurConcaveOn Ω (g ∘ φ) :=
  TauCeti.IsSchurConcaveOn.comp_monotone hφ hg

theorem SchurConvexOn.comp_antitone (hφ : SchurConvexOn Ω φ) {g : ℝ → ℝ} (hg : Antitone g) :
    SchurConcaveOn Ω (g ∘ φ) :=
  TauCeti.IsSchurConvexOn.comp_antitone hφ hg

theorem SchurConcaveOn.comp_antitone (hφ : SchurConcaveOn Ω φ) {g : ℝ → ℝ} (hg : Antitone g) :
    SchurConvexOn Ω (g ∘ φ) :=
  TauCeti.IsSchurConcaveOn.comp_antitone hφ hg

theorem schurConvexOn_sum_comp_of_convexOn {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g)
    (hΩ : ∀ x ∈ Ω, ∀ i, x i ∈ I) :
    SchurConvexOn Ω (fun x ↦ ∑ i, g (x i)) :=
  hg.isSchurConvexOn_sum.mono hΩ

theorem schurConcaveOn_sum_comp_of_concaveOn {I : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ I g)
    (hΩ : ∀ x ∈ Ω, ∀ i, x i ∈ I) :
    SchurConcaveOn Ω (fun x ↦ ∑ i, g (x i)) :=
  hg.isSchurConcaveOn_sum.mono hΩ

theorem schurConvexOn_of_convexOn_of_isPermInvariantOn (hconv : ConvexOn ℝ Ω φ)
    (hΩperm : IsPermInvariantSet Ω) (hφperm : IsPermInvariantOn φ Ω) :
    SchurConvexOn Ω φ :=
  hconv.isSchurConvexOn_of_isPermInvariantOn hΩperm hφperm

theorem schurConcaveOn_of_concaveOn_of_isPermInvariantOn (hconc : ConcaveOn ℝ Ω φ)
    (hΩperm : IsPermInvariantSet Ω) (hφperm : IsPermInvariantOn φ Ω) :
    SchurConcaveOn Ω φ :=
  hconc.isSchurConcaveOn_of_isPermInvariantOn hΩperm hφperm

end SchurBasic

section SchurOstrowskiCompat

variable {n : ℕ}

theorem hasDerivAt_comp_update {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    HasDerivAt (fun t ↦ φ (Function.update x i t)) (fderiv ℝ φ x (Pi.single i 1)) (x i) := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hφ.hasFDerivAt
  exact hφ'.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

theorem deriv_comp_update {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    deriv (fun t ↦ φ (Function.update x i t)) (x i) = fderiv ℝ φ x (Pi.single i 1) :=
  TauCeti.deriv_comp_update hφ i

theorem schurConvexOn_iff_fderiv {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConvexOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) :=
  TauCeti.isSchurConvexOn_iff_fderiv hconv hperm hne hcont hdiff

theorem schurConcaveOn_iff_fderiv {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConcaveOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≤ 0 :=
  TauCeti.isSchurConcaveOn_iff_fderiv hconv hperm hne hcont hdiff

theorem schurConvexOn_iff_deriv_update {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConvexOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) *
            (deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              deriv (fun t ↦ φ (Function.update x j t)) (x j)) :=
  TauCeti.isSchurConvexOn_iff_deriv_update hconv hperm hne hcont hdiff

theorem schurConcaveOn_iff_deriv_update {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConcaveOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          (x i - x j) *
            (deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              deriv (fun t ↦ φ (Function.update x j t)) (x j)) ≤ 0 :=
  TauCeti.isSchurConcaveOn_iff_deriv_update hconv hperm hne hcont hdiff

theorem schurConvexOn_fin2_iff_deriv_update {Ω : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConvexOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, x 0 ≠ x 1 →
          0 ≤ (x 1 - x 0) *
            (deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0)) :=
  TauCeti.isSchurConvexOn_fin2_iff_deriv_update hconv hperm hne hcont hdiff

theorem schurConcaveOn_fin2_iff_deriv_update {Ω : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConcaveOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, x 0 ≠ x 1 →
          (x 1 - x 0) *
            (deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0)) ≤ 0 :=
  TauCeti.isSchurConcaveOn_fin2_iff_deriv_update hconv hperm hne hcont hdiff

end SchurOstrowskiCompat

/-! ### 3. Concrete witnesses and boundary sharpness of the differential inequality -/

section Witnesses

/-- The quadratic sum `x ↦ x 0 ^ 2 + x 1 ^ 2` is Schur-convex on `Set.univ : Set (Fin 2 → ℝ)`. -/
theorem schurConvexOn_sq_sum_fin2 :
    SchurConvexOn Set.univ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) := by
  have heven : Even (2 : ℕ) := ⟨1, rfl⟩
  have h := schurConvexOn_sum_comp_of_convexOn (Ω := (Set.univ : Set (Fin 2 → ℝ)))
    (heven.convexOn_pow (𝕜 := ℝ)) (fun _ _ _ ↦ Set.mem_univ _)
  simpa only [Fin.sum_univ_two] using h

/-- The quadratic sum `x ↦ x 0 ^ 2 + x 1 ^ 2` is not Schur-concave on `Set.univ : Set (Fin 2 → ℝ)`.
-/
theorem not_schurConcaveOn_sq_sum_fin2 :
    ¬ SchurConcaveOn Set.univ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) := by
  intro hconc
  have hmaj : MajorizedBy ![1, 1] ![0, 2] := by rw [majorizedBy_fin2_iff]; norm_num
  have hle := hconc.le (Set.mem_univ ![1, 1]) (Set.mem_univ ![0, 2]) hmaj
  norm_num at hle

/-- Non-vacuity and separation witness: there exists a smooth function on `Fin 2 → ℝ` that is
Schur-convex on `Set.univ` and not Schur-concave on `Set.univ`. -/
theorem exists_schurConvexOn_not_schurConcaveOn_fin2 :
    ∃ φ : (Fin 2 → ℝ) → ℝ, SchurConvexOn Set.univ φ ∧ ¬ SchurConcaveOn Set.univ φ :=
  ⟨fun x ↦ x 0 ^ 2 + x 1 ^ 2, schurConvexOn_sq_sum_fin2, not_schurConcaveOn_sq_sum_fin2⟩

/-- The coordinate sum `x ↦ x 0 + x 1` is Schur-convex on any domain `Ω ⊆ Fin 2 → ℝ`. -/
theorem schurConvexOn_add_fin2 (Ω : Set (Fin 2 → ℝ)) :
    SchurConvexOn Ω (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
  refine schurConvexOn_def.mpr fun _ hx _ hy hxy ↦ ?_
  have hsum := hxy.sum_eq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  exact hsum.le

/-- The coordinate sum `x ↦ x 0 + x 1` is Schur-concave on any domain `Ω ⊆ Fin 2 → ℝ`. -/
theorem schurConcaveOn_add_fin2 (Ω : Set (Fin 2 → ℝ)) :
    SchurConcaveOn Ω (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
  refine schurConcaveOn_def.mpr fun _ hx _ hy hxy ↦ ?_
  have hsum := hxy.sum_eq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  exact hsum.ge

/-- **Strict-inequality sharpness of Schur–Ostrowski:** the coordinate sum `x ↦ x 0 + x 1` on the
open positive quadrant `{x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}` is both Schur-convex and Schur-concave
while its partial-derivative difference vanishes identically at every point (including off-diagonal
points `x 0 ≠ x 1`), demonstrating that `0 ≤ (x i - x j) * (∂_i φ - ∂_j φ)` cannot be strengthened
to strict positivity. -/
theorem exists_schurConvexOn_deriv_sub_eq_zero_fin2 :
    ∃ (Ω : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ),
      Convex ℝ Ω ∧ IsPermInvariantSet Ω ∧ IsOpen Ω ∧ Ω.Nonempty ∧
        ContinuousOn φ Ω ∧ DifferentiableOn ℝ φ Ω ∧
        SchurConvexOn Ω φ ∧ SchurConcaveOn Ω φ ∧
        (∃ x ∈ Ω, x 0 ≠ x 1) ∧
        ∀ x ∈ Ω,
          deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0) = 0 := by
  set Ω : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
  set φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  have hconv : Convex ℝ Ω := fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Ioi (0 : ℝ) hx.1 hy.1 ha hb hab, convex_Ioi (0 : ℝ) hx.2 hy.2 ha hb hab⟩
  have hperm : IsPermInvariantSet Ω := isPermInvariantSet_fin2_iff.mpr fun _ hx ↦ ⟨hx.2, hx.1⟩
  have hopen : IsOpen Ω :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Ioi.preimage (continuous_apply 1))
  have hdiff : Differentiable ℝ φ := (differentiable_apply 0).add (differentiable_apply 1)
  refine ⟨Ω, φ, hconv, hperm, hopen, ⟨![1, 2], by simp [Ω]⟩, hdiff.continuous.continuousOn,
    hdiff.differentiableOn, schurConvexOn_add_fin2 Ω, schurConcaveOn_add_fin2 Ω,
    ⟨![1, 2], by simp [Ω], by norm_num⟩, fun x _ ↦ ?_⟩
  have hd1 : HasDerivAt (fun t : ℝ ↦ φ ![x 0, t]) 1 (x 1) := by
    simpa [φ] using (hasDerivAt_id (x 1)).const_add (x 0)
  have hd0 : HasDerivAt (fun t : ℝ ↦ φ ![t, x 1]) 1 (x 0) := by
    simpa [φ] using (hasDerivAt_id (x 0)).add_const (x 1)
  rw [hd1.deriv, hd0.deriv, sub_self]

end Witnesses

end PaperLib.SchurConvex
