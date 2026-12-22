module

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smoothness Across Diagonals, Cauchy--Rolle, Node Differentiation, and Leibniz Rules

This module establishes $C^k$ smoothness of `Lagrange.simplexAverage` and
`Lagrange.hermiteGenocchi` across all diagonals, density of injective node tuples and uniqueness of
continuous extensions, the Cauchy--Rolle mean-value theorem, directional node differentiation,
classical and smooth Leibniz product rules, and explicit polynomial and exponential witnesses.

## Main declarations

* `Lagrange.contDiffOn_simplexAverage`, `Lagrange.contDiff_simplexAverage`,
  `Lagrange.contDiffOn_hermiteGenocchi`, `Lagrange.contDiff_hermiteGenocchi`: $C^k$ smoothness of
  simplex averages and Hermite--Genocchi operators across coalescent nodes.
* `Lagrange.exists_injective_mem_and_dist_lt`, `Lagrange.eqOn_of_continuousOn_of_eq_on_injective`:
  density of pairwise distinct tuples in `U^n` and uniqueness of continuous extensions.
* `Lagrange.exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi`,
  `Lagrange.exists_mem_Icc_inf_sup_hermiteGenocchi`: Cauchy--Rolle mean-value theorem on convex
  hulls and node intervals.
* `Lagrange.hasLineDerivAt_hermiteGenocchi`,
  `Lagrange.hasLineDerivAt_hermiteGenocchi_of_contDiff`: partial differentiation with respect to a
  node coordinate.
* `Lagrange.dividedDiff_mul`, `Lagrange.hermiteGenocchi_mul_of_contDiffOn`,
  `Lagrange.hermiteGenocchi_mul`: classical divided-difference and smooth Hermite--Genocchi Leibniz
  product rules.
* `Lagrange.hermiteGenocchi_one_id`, `Lagrange.hermiteGenocchi_two_sq`,
  `Lagrange.hermiteGenocchi_one_sq`, `Lagrange.hermiteGenocchi_two_cube`,
  `Lagrange.hermiteGenocchi_one_exp`, `Lagrange.contDiff_hermiteGenocchi_one_exp`: explicit
  monomial and exponential evaluations across distinct and coalescent nodes.
-/

@[expose] public section

open Finset Filter MeasureTheory Set
open scoped Topology

namespace Lagrange

private lemma convexHull_range_subset {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {U : Set E}
    (hU : Convex ℝ U) {x : ι → E} (hx : ∀ i, x i ∈ U) : convexHull ℝ (Set.range x) ⊆ U :=
  hU.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx)

private lemma continuousOn_iteratedDeriv_convexHull {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    {f : ℝ → F} (hf : ContDiffOn ℝ m f U) {x : Fin (m + 1) → ℝ}
    (hsub : convexHull ℝ (Set.range x) ⊆ U) :
    ContinuousOn (iteratedDeriv m f) (convexHull ℝ (Set.range x)) :=
  ((ContDiffOn.continuousOn_iteratedDerivWithin (𝕜 := ℝ) hf le_rfl hU_open.uniqueDiffOn).congr
    fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm).mono hsub

private lemma hasDerivWithinAt_iteratedDeriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U) {f : ℝ → F}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) {t : ℝ} (htU : t ∈ U) :
    HasDerivWithinAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) U t := by
  have hcd : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f t := hf.contDiffAt (hU_open.mem_nhds htU)
  have hle : ((1 : ℕ) : WithTop ℕ∞) + (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast; omega
  have hdiff : DifferentiableAt ℝ (iteratedDeriv m f) t :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) F).symm.differentiableAt.comp t
      ((hcd.iteratedFDeriv_right hle).differentiableAt one_ne_zero)
  rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt.hasDerivWithinAt

section SmoothnessAndMeanValue

/-- **Smoothness of `Lagrange.simplexAverage` on open convex domains:** if `U ⊆ E` is open and
convex and `g ∈ C^k(U, F)` (`k : ℕ∞`), then `simplexAverage g` is $C^k$ on `U^{m+1}`. -/
theorem contDiffOn_simplexAverage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {k : ℕ∞} {U : Set E} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {g : E → F} (hg : ContDiffOn ℝ k g U) :
    ContDiffOn ℝ k (simplexAverage g) {x : Fin (m + 1) → E | ∀ i, x i ∈ U} := by
  have hmeas : MeasurableSet (TauCeti.fullSimplex m) :=
    (TauCeti.isClosed_fullSimplex m).measurableSet
  have hcomp : CompactSpace (TauCeti.fullSimplex m) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_fullSimplex m)
  let μ : Measure (TauCeti.fullSimplex m) := Measure.comap Subtype.val volume
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun t ht ↦ hmeas.subtype_image ht) _
      MeasurableSet.univ, Subtype.coe_image_univ]
    exact (TauCeti.isCompact_fullSimplex m).measure_lt_top⟩
  let W : Set ((Fin (m + 1) → E) × EuclideanSpace ℝ (Fin m)) :=
    (fun p ↦ simplexBarycenter p.1 p.2) ⁻¹' U
  have hW_open : IsOpen W := hU_open.preimage (contDiff_simplexBarycenter (n := 0)).continuous
  have hFW : ContDiffOn ℝ k (fun p : (Fin (m + 1) → E) × EuclideanSpace ℝ (Fin m) ↦
      g (simplexBarycenter p.1 p.2)) W :=
    hg.comp contDiff_simplexBarycenter.contDiffOn (fun _ hp ↦ hp)
  have hUW : ∀ x ∈ {x : Fin (m + 1) → E | ∀ i, x i ∈ U}, ∀ y : TauCeti.fullSimplex m,
      (x, y.val) ∈ W := fun x hx y ↦
    convexHull_range_subset hU_conv hx (simplexBarycenter_mem_convexHull x y.property)
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) (integrable_const 1)
    continuous_subtypeVal hW_open hFW hUW).congr fun x _ ↦ ?_
  rw [simplexAverage_apply]; simp only [one_smul]
  exact (integral_subtype_comap hmeas (fun u ↦ g (simplexBarycenter x u))).symm

/-- Global $C^k$ smoothness of `Lagrange.simplexAverage`. -/
theorem contDiff_simplexAverage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {k : ℕ∞} {g : E → F} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (simplexAverage (m := m) g) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_simplexAverage isOpen_univ convex_univ hg.contDiffOn).mono fun _ _ _ ↦ trivial

private lemma contDiffOn_iteratedDeriv_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set ℝ} (hU : IsOpen U) {m : ℕ} {k : ℕ∞} {f : ℝ → F}
    (hf : ContDiffOn ℝ ((m + k : ℕ∞)) f U) :
    ContDiffOn ℝ k (iteratedDeriv m f) U := by
  have hfF : ContDiffOn ℝ k (iteratedFDeriv ℝ m f) U := fun x hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (m := k) (i := m) (by push_cast; rw [add_comm])).contDiffWithinAt
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) F).symm.contDiff.comp_contDiffOn
    hfF).congr fun _ _ ↦ rfl

/-- **Smoothness of `Lagrange.hermiteGenocchi` across all diagonals:** if `f ∈ C^{m + k}(U, F)`
(`k : ℕ∞`) on a convex open set `U ⊆ ℝ`, then `hermiteGenocchi m f` belongs to $C^k(U^{m+1}, F)$. -/
theorem contDiffOn_hermiteGenocchi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {k : ℕ∞} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → F} (hf : ContDiffOn ℝ ((m + k : ℕ∞)) f U) :
    ContDiffOn ℝ k (hermiteGenocchi m f) {x : Fin (m + 1) → ℝ | ∀ i, x i ∈ U} :=
  (contDiffOn_simplexAverage hU_open hU_conv
    (contDiffOn_iteratedDeriv_of_isOpen hU_open hf)).congr fun x _ ↦ hermiteGenocchi_apply m f x

/-- Global $C^k$ smoothness of `Lagrange.hermiteGenocchi` when `ContDiff ℝ (m + k : ℕ∞) f`. -/
theorem contDiff_hermiteGenocchi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {k : ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ ((m + k : ℕ∞)) f) :
    ContDiff ℝ k (hermiteGenocchi m f) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_hermiteGenocchi isOpen_univ convex_univ hf.contDiffOn).mono fun _ _ _ ↦ trivial

/-- **Density of pairwise distinct node tuples in $U^n$:** for open `U ⊆ ℝ`, `x` in `U`, and
`ε > 0`, there exists an injective tuple `y : Fin n → ℝ` in `U` with `dist y x < ε`. -/
theorem exists_injective_mem_and_dist_lt {n : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin n → ℝ, (∀ i, y i ∈ U) ∧ Function.Injective y ∧ dist y x < ε := by
  induction n with
  | zero => exact ⟨x, hx, Function.injective_of_subsingleton x, by simp [hε]⟩
  | succ n ih =>
    obtain ⟨y₀, hy₀U, hy₀_inj, hy₀_dist⟩ := ih (fun i ↦ hx i.castSucc)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hU (x (Fin.last n)) (hx (Fin.last n))
    let δ : ℝ := min ε δ₁
    have hδ : 0 < δ := lt_min hε hδ₁
    obtain ⟨z, hz_mem, hz_not_mem⟩ :=
      (Set.Ioo_infinite (a := x (Fin.last n) - δ) (b := x (Fin.last n) + δ)
        (by linarith)).exists_notMem_finset (Finset.univ.image y₀)
    let y : Fin (n + 1) → ℝ := Fin.snoc y₀ z
    have hz_dist : dist z (x (Fin.last n)) < δ := by
      rw [Real.dist_eq, abs_lt]; rcases hz_mem with ⟨h1, h2⟩; constructor <;> linarith
    refine ⟨y, fun i ↦ ?_, fun i j hij ↦ ?_, dist_pi_lt_iff hε |>.mpr fun i ↦ ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa [y] using hball (lt_of_lt_of_le hz_dist (min_le_right _ _))
      | cast j => simpa [y] using hy₀U j
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast k =>
          simp only [y, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hz_not_mem (hij ▸ Finset.mem_image_of_mem y₀ (Finset.mem_univ k))).elim
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          simp only [y, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (hz_not_mem (hij.symm ▸ Finset.mem_image_of_mem y₀ (Finset.mem_univ i'))).elim
        | cast j' =>
          simp only [y, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hy₀_inj hij)
    · cases i using Fin.lastCases with
      | last => simpa [y] using lt_of_lt_of_le hz_dist (min_le_left _ _)
      | cast j => simpa [y] using (dist_le_pi_dist y₀ (fun k ↦ x k.castSucc) j).trans_lt hy₀_dist

private lemma isOpen_forall_mem {n : ℕ} {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {z : Fin n → ℝ | ∀ i, z i ∈ U} := by
  rw [show {z : Fin n → ℝ | ∀ i, z i ∈ U} = Set.pi Set.univ (fun _ ↦ U) by ext z; simp]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ hU

/-- **Uniqueness of continuous extensions from pairwise distinct tuples:** continuous maps into a
T2 space agreeing on injective tuples in `U^n` (`U ⊆ ℝ` open) agree on all of `U^n`. -/
theorem eqOn_of_continuousOn_of_eq_on_injective {α : Type*} [TopologicalSpace α] [T2Space α]
    {n : ℕ} {U : Set ℝ} (hU : IsOpen U) {Φ Ψ : (Fin n → ℝ) → α}
    (hΦ : ContinuousOn Φ {x : Fin n → ℝ | ∀ i, x i ∈ U})
    (hΨ : ContinuousOn Ψ {x : Fin n → ℝ | ∀ i, x i ∈ U})
    (heq : ∀ y : Fin n → ℝ, (∀ i, y i ∈ U) → Function.Injective y → Φ y = Ψ y) :
    Set.EqOn Φ Ψ {x : Fin n → ℝ | ∀ i, x i ∈ U} := by
  intro x hx
  have hU_pi : IsOpen {z : Fin n → ℝ | ∀ i, z i ∈ U} := isOpen_forall_mem hU
  let seq : (k : ℕ) → {z : Fin n → ℝ // (∀ i, z i ∈ U) ∧ Function.Injective z ∧
      dist z x < ((k : ℝ) + 1)⁻¹} :=
    fun k ↦ Classical.indefiniteDescription _
      (exists_injective_mem_and_dist_lt hU hx (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
  have htend : Tendsto (fun k ↦ (seq k).val) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun k hk ↦ (seq k).property.2.2.trans_le ?_⟩
    rw [inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) hε]
    linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk]
  exact tendsto_nhds_unique ((hΦ.continuousAt (hU_pi.mem_nhds hx)).tendsto.comp htend)
    (((hΨ.continuousAt (hU_pi.mem_nhds hx)).tendsto.comp htend).congr
      fun k ↦ (heq (seq k).val (seq k).property.1 (seq k).property.2.1).symm)

/-- **Cauchy--Rolle mean-value theorem for `Lagrange.hermiteGenocchi`:** for `f ∈ C^m(U, ℝ)` on a
convex open set `U ⊆ ℝ` and `x` in `U`, there exists `ξ ∈ convexHull ℝ (Set.range x)` with
`hermiteGenocchi m f x = iteratedDeriv m f ξ / m!`. -/
theorem exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ U) :
    ∃ ξ ∈ convexHull ℝ (Set.range x),
      hermiteGenocchi m f x = iteratedDeriv m f ξ / (m.factorial : ℝ) := by
  let K : Set ℝ := convexHull ℝ (Set.range x)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range x)
  have hK_comp : IsCompact K := (Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)
  have hK_ne : K.Nonempty := ⟨x 0, subset_convexHull ℝ (Set.range x) (Set.mem_range_self 0)⟩
  have hK_sub : K ⊆ U := convexHull_range_subset hU_conv hx
  let g : ℝ → ℝ := iteratedDeriv m f
  have hg_cont : ContinuousOn g K := continuousOn_iteratedDeriv_convexHull hU_open hf hK_sub
  obtain ⟨t_min, ht_minK, hmin⟩ := hK_comp.exists_isMinOn hK_ne hg_cont
  obtain ⟨t_max, ht_maxK, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
  have hint_g : IntegrableOn (fun u ↦ g (simplexBarycenter x u)) (TauCeti.fullSimplex m) :=
    integrableOn_comp_simplexBarycenter hg_cont
  have hmeas : MeasurableSet (TauCeti.fullSimplex m) :=
    (TauCeti.isClosed_fullSimplex m).measurableSet
  have hconst (c : ℝ) : c / (m.factorial : ℝ) = ∫ _ in TauCeti.fullSimplex m, c := by
    rw [div_eq_inv_mul, ← smul_eq_mul, ← simplexAverage_const c x, simplexAverage_apply]
  have hlow : g t_min / (m.factorial : ℝ) ≤ hermiteGenocchi m f x := by
    rw [hconst, hermiteGenocchi_apply, simplexAverage_apply]
    exact setIntegral_mono_on
      (integrableOn_const (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne)
      hint_g hmeas fun u hu ↦ hmin (simplexBarycenter_mem_convexHull x hu)
  have hhigh : hermiteGenocchi m f x ≤ g t_max / (m.factorial : ℝ) := by
    rw [hconst, hermiteGenocchi_apply, simplexAverage_apply]
    exact setIntegral_mono_on hint_g
      (integrableOn_const (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne)
      hmeas fun u hu ↦ hmax (simplexBarycenter_mem_convexHull x hu)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hmem_Icc : (m.factorial : ℝ) * hermiteGenocchi m f x ∈ Set.Icc (g t_min) (g t_max) :=
    ⟨by rw [div_le_iff₀ hfac_pos] at hlow; linarith,
      by rw [le_div_iff₀ hfac_pos] at hhigh; linarith⟩
  rcases (hK_conv.isPreconnected.image g hg_cont).Icc_subset
      (Set.mem_image_of_mem g ht_minK) (Set.mem_image_of_mem g ht_maxK) hmem_Icc with
    ⟨ξ, hξK, hξ_eq⟩
  exact ⟨ξ, hξK, by rw [eq_div_iff hfac_pos.ne', mul_comm]; exact hξ_eq.symm⟩

/-- Interval formulation of `Lagrange.exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi` on
`[min_i x_i, max_i x_i]`. -/
theorem exists_mem_Icc_inf_sup_hermiteGenocchi {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ U) :
    ∃ ξ ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x),
      hermiteGenocchi m f x = iteratedDeriv m f ξ / (m.factorial : ℝ) := by
  obtain ⟨ξ, hξ, h_eq⟩ :=
    exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi hU_open hU_conv hf hx
  exact ⟨ξ, convexHull_range_subset (convex_Icc _ _)
    (fun i ↦ ⟨Finset.inf'_le x (Finset.mem_univ i), Finset.le_sup' x (Finset.mem_univ i)⟩) hξ,
    h_eq⟩

end SmoothnessAndMeanValue

section NodeDifferentiationAndLeibniz

/-- **Node partial differentiation of `Lagrange.hermiteGenocchi`:** for `f ∈ C^{m+1}(U, F)` on a
convex open set `U ⊆ ℝ`, the directional derivative at `x ∈ U^{m+1}` along `Pi.single r 1` equals
`hermiteGenocchi (m + 1) f (Fin.snoc x (x r))`. -/
theorem hasLineDerivAt_hermiteGenocchi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → F} (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) {x : Fin (m + 1) → ℝ}
    (hx : ∀ i, x i ∈ U) (r : Fin (m + 1)) :
    HasLineDerivAt ℝ (hermiteGenocchi m f) (hermiteGenocchi (m + 1) f (Fin.snoc x (x r)))
      x (Pi.single r 1) := by
  change HasDerivAt (fun t : ℝ ↦ hermiteGenocchi m f (x + t • Pi.single r 1))
    (hermiteGenocchi (m + 1) f (Fin.snoc x (x r))) 0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open (x r) (hx r)
  have hcont_hg : ContinuousOn (hermiteGenocchi (m + 1) f)
      {z : Fin (m + 2) → ℝ | ∀ i, z i ∈ U} := by
    have hf' : ContDiffOn ℝ (((m + 1 : ℕ) + (0 : ℕ∞) : ℕ∞)) f U := by simpa using hf
    exact (contDiffOn_hermiteGenocchi (k := 0) hU_open hU_conv hf').continuousOn
  have hpath_cont : Continuous fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x (x r + t) :=
    continuous_pi fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
      (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact continuous_const) i
  have hU_pi : IsOpen {z : Fin (m + 2) → ℝ | ∀ i, z i ∈ U} := isOpen_forall_mem hU_open
  have hmem0 : Fin.snoc (α := fun _ ↦ ℝ) x (x r + 0) ∈ {z : Fin (m + 2) → ℝ | ∀ i, z i ∈ U} :=
    fun i ↦ Fin.lastCases (by simp [hx r]) (fun j ↦ by simp [hx j]) i
  have htend_rhs : Tendsto
      (fun t : ℝ ↦ hermiteGenocchi (m + 1) f (Fin.snoc (α := fun _ ↦ ℝ) x (x r + t)))
      (𝓝[≠] 0) (𝓝 (hermiteGenocchi (m + 1) f (Fin.snoc x (x r)))) := by
    have hcont_at : ContinuousAt
        (fun t : ℝ ↦ hermiteGenocchi (m + 1) f (Fin.snoc (α := fun _ ↦ ℝ) x (x r + t))) 0 :=
      ContinuousAt.comp (g := hermiteGenocchi (m + 1) f)
        (f := fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x (x r + t))
        (hcont_hg.continuousAt (hU_pi.mem_nhds hmem0)) hpath_cont.continuousAt
    have ht0 := hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [add_zero] at ht0
  refine htend_rhs.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
    with t ht_ball ht_ne
  have hxr_t : x r + t ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 r
  let z : Fin (m + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (x ∘ σ) (x r + t)
  have hzU : ∀ i : Fin (m + 2), z i ∈ U := fun i ↦
    Fin.lastCases (by simp [z, hxr_t]) (fun j ↦ by simp [z, hx (σ j)]) i
  have hsub : convexHull ℝ (Set.range z) ⊆ U := convexHull_range_subset hU_conv hzU
  have hrec := sub_smul_simplexAverage_deriv (h := iteratedDeriv m f)
    (h' := iteratedDeriv (m + 1) f) hU_conv hzU
    (fun _ hs ↦ hasDerivWithinAt_iteratedDeriv_of_contDiffOn hU_open hf (hsub hs))
    (continuousOn_iteratedDeriv_convexHull hU_open hf hsub)
  have hz_last : z (Fin.last (m + 1)) = x r + t := Fin.snoc_last _ _
  have hz_zero : z 0 = x r := by
    change Fin.snoc (α := fun _ ↦ ℝ) (x ∘ σ) (x r + t) (Fin.castSucc 0) = x r
    rw [Fin.snoc_castSucc]; simp [σ]
  have hz_sub : z (Fin.last (m + 1)) - z 0 = t := by rw [hz_last, hz_zero, add_sub_cancel_left]
  have hz_top : Fin.cons (z (Fin.last (m + 1))) (fun i : Fin m ↦ z i.succ.castSucc) =
      (x + t • Pi.single r 1) ∘ σ := by
    ext k; cases k using Fin.cases with
    | zero => simp [hz_last, σ]
    | succ i =>
      rw [Fin.cons_succ]
      simp only [z, Fin.snoc_castSucc, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      by_cases hir : σ i.succ = r
      · exact (Fin.succ_ne_zero i (by simpa [σ] using congrArg σ hir)).elim
      · simp [hir]
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 r.castSucc
  have hz_perm : z = Fin.snoc (α := fun _ ↦ ℝ) x (x r + t) ∘ τ := by
    ext i; cases i using Fin.lastCases with
    | last =>
      have hτl : τ (Fin.last (m + 1)) = Fin.last (m + 1) :=
        Equiv.swap_apply_of_ne_of_ne Fin.last_pos.ne' (Fin.castSucc_lt_last r).ne'
      simp [z, hτl]
    | cast j =>
      by_cases hj0 : j = 0
      · subst hj0
        have hτ0 : τ (Fin.castSucc (0 : Fin (m + 1))) = r.castSucc := Equiv.swap_apply_left _ _
        dsimp only [z, Function.comp_apply]
        rw [Fin.snoc_castSucc, hτ0, Fin.snoc_castSucc]; simp [σ]
      · by_cases hjr : j = r
        · subst hjr
          have hτr : τ j.castSucc = Fin.castSucc 0 := Equiv.swap_apply_right _ _
          dsimp only [z, Function.comp_apply]
          rw [Fin.snoc_castSucc, hτr, Fin.snoc_castSucc]; simp [σ]
        · have hj0_c : j.castSucc ≠ (0 : Fin (m + 2)) := fun h ↦
            hj0 (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h))
          have hτj : τ j.castSucc = j.castSucc :=
            Equiv.swap_apply_of_ne_of_ne hj0_c (Fin.castSucc_inj.not.mpr hjr)
          dsimp only [z, Function.comp_apply]
          rw [Fin.snoc_castSucc, hτj, Fin.snoc_castSucc, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hj0 hjr]
  rw [hz_sub, Fin.init_snoc, hz_top, hz_perm, simplexAverage_comp_perm, simplexAverage_comp_perm,
    simplexAverage_comp_perm] at hrec
  rw [hermiteGenocchi_apply, hermiteGenocchi_apply, hermiteGenocchi_apply]
  simp only [zero_smul, add_zero, zero_add]
  rw [← hrec, inv_smul_smul₀ ht_ne]

/-- Global $C^{m+1}(\mathbb{R}, F)$ specialization of `Lagrange.hasLineDerivAt_hermiteGenocchi`. -/
theorem hasLineDerivAt_hermiteGenocchi_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {f : ℝ → F} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (x : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    HasLineDerivAt ℝ (hermiteGenocchi m f) (hermiteGenocchi (m + 1) f (Fin.snoc x (x r)))
      x (Pi.single r 1) :=
  hasLineDerivAt_hermiteGenocchi isOpen_univ convex_univ hf.contDiffOn (fun _ ↦ Set.mem_univ _) r

/-- **Classical divided-difference Leibniz rule** over an arbitrary field `K` for pairwise
distinct nodes `x : Fin (m + 1) → K`. -/
theorem dividedDiff_mul {K : Type*} [Field K] {m : ℕ} {x : Fin (m + 1) → K}
    (hx : Function.Injective x) (f g : K → K) :
    dividedDiff x (f * g) =
      ∑ j : Fin (m + 1),
        dividedDiff (fun i : Fin (j.val + 1) ↦ x ⟨i.val, by omega⟩) f *
          dividedDiff (fun i : Fin (m - j.val + 1) ↦ x ⟨j.val + i.val, by omega⟩) g := by
  induction m with
  | zero => simp [dividedDiff_apply, Pi.mul_apply]
  | succ m ih =>
    have hne : x (Fin.last (m + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')
    refine mul_left_cancel₀ hne ?_
    have hx_tail : Function.Injective (Fin.tail x) := hx.comp (Fin.succ_injective _)
    have hx_init : Function.Injective (Fin.init x) := hx.comp (Fin.castSucc_injective _)
    rw [sub_mul_dividedDiff_tail_init hx (f * g), ih hx_tail, ih hx_init]
    let pref (j : Fin (m + 2)) : Fin (j.val + 1) → K := fun i ↦ x ⟨i.val, by omega⟩
    let suff (j : Fin (m + 2)) : Fin (m + 1 - j.val + 1) → K := fun i ↦ x ⟨j.val + i.val, by omega⟩
    have hrec_f : ∀ k : Fin (m + 1),
        dividedDiff (fun i : Fin (k.val + 1) ↦ Fin.tail x ⟨i.val, by omega⟩) f =
          dividedDiff (pref k.castSucc) f +
            (x k.succ - x 0) * dividedDiff (pref k.succ) f := fun k ↦ by
      let y : Fin (k.val + 2) → K := pref k.succ
      have hy : Function.Injective y := fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) (hx hab))
      have hrec := sub_mul_dividedDiff_tail_init hy f
      have htail : Fin.tail y = fun i : Fin (k.val + 1) ↦ Fin.tail x ⟨i.val, by omega⟩ := by
        ext i; simp [y, pref, Fin.tail, Fin.succ]
      have hlast : y (Fin.last (k.val + 1)) = x k.succ := by dsimp only [y, pref]; congr 1
      rw [htail, show Fin.init y = pref k.castSucc from rfl, hlast, show y 0 = x 0 from rfl] at hrec
      linear_combination -hrec
    have hsuff_succ : ∀ k : Fin (m + 1),
        dividedDiff (fun i : Fin (m - k.val + 1) ↦ Fin.tail x ⟨k.val + i.val, by omega⟩) g =
          dividedDiff (suff k.succ) g := fun k ↦ by
      have hk_val : k.succ.val = k.val + 1 := Fin.val_succ k
      let e : Fin (m - k.val + 1) ≃ Fin (m + 1 - k.succ.val + 1) := finCongr (by omega)
      rw [← dividedDiff_comp_equiv (suff k.succ) e g]
      congr 1; ext i; dsimp only [suff, e, Fin.tail, Function.comp_apply]
      congr 1; ext; dsimp; omega
    have hrec_g : ∀ j : Fin (m + 1),
        dividedDiff (suff j.succ) g -
          dividedDiff (fun i : Fin (m - j.val + 1) ↦ Fin.init x ⟨j.val + i.val, by omega⟩) g =
          (x (Fin.last (m + 1)) - x j.castSucc) * dividedDiff (suff j.castSucc) g := fun j ↦ by
      have hj_val : j.succ.val = j.val + 1 := Fin.val_succ j
      have hjc_val : j.castSucc.val = j.val := Fin.val_castSucc j
      let y : Fin (m - j.val + 2) → K := fun i ↦ x ⟨j.val + i.val, by omega⟩
      have hy : Function.Injective y := fun a b hab ↦ by
        have h := congrArg (Fin.val : Fin (m + 2) → ℕ) (hx hab); dsimp at h; ext; omega
      have hrec := sub_mul_dividedDiff_tail_init hy g
      have htail : dividedDiff (Fin.tail y) g = dividedDiff (suff j.succ) g := by
        let e : Fin (m - j.val + 1) ≃ Fin (m + 1 - j.succ.val + 1) := finCongr (by omega)
        rw [← dividedDiff_comp_equiv (suff j.succ) e g]
        congr 1; ext i; dsimp only [y, suff, e, Fin.tail, Function.comp_apply]
        congr 1; ext; dsimp; omega
      have hy_eq : dividedDiff y g = dividedDiff (suff j.castSucc) g := by
        let ec : Fin (m - j.val + 2) ≃ Fin (m + 1 - j.castSucc.val + 1) := finCongr (by omega)
        rw [← dividedDiff_comp_equiv (suff j.castSucc) ec g]; congr 1
      have hlast : y (Fin.last (m - j.val + 1)) = x (Fin.last (m + 1)) := by
        dsimp only [y]; congr 1; ext; dsimp; omega
      rw [htail, show Fin.init y =
        fun i ↦ Fin.init x ⟨j.val + i.val, by omega⟩ from rfl, hy_eq, hlast,
        show y 0 = x j.castSucc by dsimp only [y]; congr 1] at hrec
      exact hrec.symm
    have hpref_init : ∀ j : Fin (m + 1),
        (fun i : Fin (j.val + 1) ↦ Fin.init x ⟨i.val, by omega⟩) = pref j.castSucc := fun _ ↦ rfl
    simp_rw [hrec_f, hsuff_succ, hpref_init, add_mul]
    rw [Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hrec_g]
    change _ = (x (Fin.last (m + 1)) - x 0) *
      ∑ r : Fin (m + 2), dividedDiff (pref r) f * dividedDiff (suff r) g
    rw [Fin.sum_univ_succ (n := m), Fin.sum_univ_castSucc (n := m),
      Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_succ (n := m)]
    have hsum_sc : (∑ i : Fin m, (x i.castSucc.succ - x 0) * dividedDiff (pref i.castSucc.succ) f *
        dividedDiff (suff i.castSucc.succ) g) =
      ∑ r : Fin m, (x r.succ.castSucc - x 0) * dividedDiff (pref r.succ.castSucc) f *
        dividedDiff (suff r.succ.castSucc) g :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Fin.succ_castSucc]
    rw [Fin.castSucc_zero, Fin.succ_last, hsum_sc]
    have hsum_eq :
        (∑ r : Fin m, dividedDiff (pref r.succ.castSucc) f *
          ((x (Fin.last (m + 1)) - x r.succ.castSucc) *
            dividedDiff (suff r.succ.castSucc) g)) +
        (∑ r : Fin m, (x r.succ.castSucc - x 0) * dividedDiff (pref r.succ.castSucc) f *
          dividedDiff (suff r.succ.castSucc) g) =
        (x (Fin.last (m + 1)) - x 0) *
          ∑ r : Fin m, dividedDiff (pref r.succ.castSucc) f *
            dividedDiff (suff r.succ.castSucc) g := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination hsum_eq

/-- **Smooth Hermite--Genocchi Leibniz rule on convex open sets:** valid for `f, g ∈ C^m(U, ℝ)` and
**all** node tuples `x : Fin (m + 1) → ℝ` in `U` (including coalescent nodes). -/
theorem hermiteGenocchi_mul_of_contDiffOn {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ m f U) (hg : ContDiffOn ℝ m g U)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ U) :
    hermiteGenocchi m (f * g) x =
      ∑ j : Fin (m + 1),
        hermiteGenocchi j.val f (fun i : Fin (j.val + 1) ↦ x ⟨i.val, by omega⟩) *
          hermiteGenocchi (m - j.val) g (fun i : Fin (m - j.val + 1) ↦ x ⟨j.val +
            i.val, by omega⟩) := by
  let S : Set (Fin (m + 1) → ℝ) := {z : Fin (m + 1) → ℝ | ∀ i, z i ∈ U}
  have hfg : ContDiffOn ℝ m (f * g) U := hf.mul hg
  have hcont_lhs : ContinuousOn (hermiteGenocchi m (f * g)) S :=
    (contDiffOn_hermiteGenocchi (k := 0) hU_open hU_conv (by simpa using hfg)).continuousOn
  have hcont_rhs : ContinuousOn
      (fun z : Fin (m + 1) → ℝ ↦
        ∑ j : Fin (m + 1),
          hermiteGenocchi j.val f (fun i : Fin (j.val + 1) ↦ z ⟨i.val, by omega⟩) *
            hermiteGenocchi (m - j.val) g
              (fun i : Fin (m - j.val + 1) ↦ z ⟨j.val + i.val, by omega⟩)) S := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.mul ?_ ?_
    · have hfj : ContDiffOn ℝ ((j.val + (0 : ℕ∞) : ℕ∞)) f U :=
        hf.of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      exact (contDiffOn_hermiteGenocchi (k := 0) hU_open hU_conv hfj).continuousOn.comp
        (continuous_pi fun _ ↦ continuous_apply _).continuousOn fun z hz i ↦ hz ⟨i.val, by omega⟩
    · have hgj : ContDiffOn ℝ (((m - j.val : ℕ) + (0 : ℕ∞) : ℕ∞)) g U :=
        hg.of_le (by exact_mod_cast Nat.sub_le m j.val)
      exact (contDiffOn_hermiteGenocchi (k := 0) hU_open hU_conv hgj).continuousOn.comp
        (continuous_pi fun _ ↦ continuous_apply _).continuousOn
        fun z hz i ↦ hz ⟨j.val + i.val, by omega⟩
  refine eqOn_of_continuousOn_of_eq_on_injective hU_open hcont_lhs hcont_rhs ?_ hx
  intro y hyU hy_inj
  rw [← dividedDiff_eq_hermiteGenocchi hU_open hU_conv hfg hyU hy_inj, dividedDiff_mul hy_inj f g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfj : ContDiffOn ℝ (j.val : ℕ) f U := hf.of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
  have hgj : ContDiffOn ℝ (m - j.val : ℕ) g U := hg.of_le (by exact_mod_cast Nat.sub_le m j.val)
  have hinj_pref : Function.Injective (fun i : Fin (j.val + 1) ↦ y ⟨i.val, by omega⟩) :=
    fun a b hab ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hy_inj hab))
  have hinj_suff : Function.Injective (fun i : Fin (m - j.val + 1) ↦ y ⟨j.val + i.val, by omega⟩) :=
    fun a b hab ↦ by
      have h := congrArg (Fin.val : Fin (m + 1) → ℕ) (hy_inj hab); dsimp at h; ext; omega
  rw [dividedDiff_eq_hermiteGenocchi hU_open hU_conv hfj (fun i ↦ hyU ⟨i.val, by omega⟩) hinj_pref,
    dividedDiff_eq_hermiteGenocchi hU_open hU_conv hgj (fun i ↦ hyU ⟨j.val + i.val, by omega⟩)
      hinj_suff]

/-- Global $C^m(\mathbb{R}, \mathbb{R})$ smooth Hermite--Genocchi Leibniz rule. -/
theorem hermiteGenocchi_mul {m : ℕ} {f g : ℝ → ℝ} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (x : Fin (m + 1) → ℝ) :
    hermiteGenocchi m (f * g) x =
      ∑ j : Fin (m + 1),
        hermiteGenocchi j.val f (fun i : Fin (j.val + 1) ↦ x ⟨i.val, by omega⟩) *
          hermiteGenocchi (m - j.val) g (fun i : Fin (m - j.val + 1) ↦ x ⟨j.val +
            i.val, by omega⟩) :=
  hermiteGenocchi_mul_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn hg.contDiffOn
    (fun _ ↦ Set.mem_univ _)

end NodeDifferentiationAndLeibniz

section ExplicitWitnesses

/-- First-order Hermite--Genocchi evaluation on the identity function: `ℐ_1(id'; x_0, x_1) = 1`. -/
@[simp]
theorem hermiteGenocchi_one_id (x : Fin 2 → ℝ) :
    hermiteGenocchi 1 (fun t : ℝ ↦ t) x = 1 := by
  rw [hermiteGenocchi_apply, show iteratedDeriv 1 (fun t : ℝ ↦ t) = fun _ ↦ (1 : ℝ) by ext; simp,
    simplexAverage_const]; norm_num

/-- Second-order Hermite--Genocchi evaluation on `t ↦ t ^ 2`: `ℐ_2((t^2)''; x) = 1`. -/
@[simp]
theorem hermiteGenocchi_two_sq (x : Fin 3 → ℝ) :
    hermiteGenocchi 2 (fun t : ℝ ↦ t ^ 2) x = 1 := by
  have hd : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) = fun _ ↦ (2 : ℝ) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s by ext; simp]; simp
  rw [hermiteGenocchi_apply, hd, simplexAverage_const]; norm_num

/-- First-order Hermite--Genocchi evaluation on `t ↦ t ^ 2`: `ℐ_1((t^2)'; x) = x 0 + x 1`. -/
theorem hermiteGenocchi_one_sq (x : Fin 2 → ℝ) :
    hermiteGenocchi 1 (fun t : ℝ ↦ t ^ 2) x = x 0 + x 1 := by
  rw [show (fun t : ℝ ↦ t ^ 2) = (fun t : ℝ ↦ t) * (fun t : ℝ ↦ t) by ext; simp [sq],
    hermiteGenocchi_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t) contDiff_id contDiff_id x,
    Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [show (fun i : Fin 2 ↦ x ⟨0 + i.val, by omega⟩) = x by ext i; simp,
    hermiteGenocchi_zero, hermiteGenocchi_one_id, hermiteGenocchi_zero]
  change x 0 * 1 + 1 * x 1 = x 0 + x 1; ring

/-- Second-order Hermite--Genocchi evaluation on `t ↦ t ^ 3`: `x 0 + x 1 + x 2`. -/
theorem hermiteGenocchi_two_cube (x : Fin 3 → ℝ) :
    hermiteGenocchi 2 (fun t : ℝ ↦ t ^ 3) x = x 0 + x 1 + x 2 := by
  have hd2_id : hermiteGenocchi 2 (fun t : ℝ ↦ t) x = 0 := by
    rw [hermiteGenocchi_apply, show iteratedDeriv 2 (fun t : ℝ ↦ t) = fun _ ↦ (0 : ℝ) by
      ext; rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun s : ℝ ↦ s) = fun _ : ℝ ↦ (1 : ℝ) by ext; simp]; simp,
      simplexAverage_const]; norm_num
  have hcube : (fun t : ℝ ↦ t ^ 3) = (fun t : ℝ ↦ t) * (fun t : ℝ ↦ t ^ 2) := by
    ext; simp [pow_succ']
  rw [hcube,
    hermiteGenocchi_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t ^ 2)
      contDiff_id (contDiff_id.pow 2) x, Fin.sum_univ_three]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show (fun i : Fin 3 ↦ x ⟨i.val, by omega⟩) = x from rfl, hermiteGenocchi_zero,
    hermiteGenocchi_two_sq, hermiteGenocchi_one_id, hermiteGenocchi_one_sq, hd2_id,
    hermiteGenocchi_zero]
  change x 0 * 1 + 1 * (x 1 + x 2) + 0 * x 2 ^ 2 = x 0 + x 1 + x 2; ring

/-- Smooth exponential difference quotient via `Lagrange.hermiteGenocchi`. -/
theorem hermiteGenocchi_one_exp (x : Fin 2 → ℝ) :
    hermiteGenocchi 1 Real.exp x =
      if x 1 = x 0 then Real.exp (x 0) else (Real.exp (x 1) - Real.exp (x 0)) / (x 1 - x 0) := by
  split_ifs with hdiag
  · rw [show x = fun _ : Fin 2 ↦ x 0 by ext i; fin_cases i; exacts [rfl, hdiag],
      hermiteGenocchi_const_nodes, iteratedDeriv_one, Real.deriv_exp]; norm_num
  · have hinj : Function.Injective x := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hdiag hij.symm).elim
      · exact (hdiag hij).elim
      · rfl
    rw [← dividedDiff_eq_hermiteGenocchi_of_contDiff Real.contDiff_exp hinj,
      dividedDiff_apply, Fin.sum_univ_two,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton]
    have hsub : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hdiag
    have hsub0 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hdiag)
    field_simp [hsub, hsub0]; ring

/-- Smoothness ($C^\infty$) of the exponential Hermite--Genocchi difference quotient on `ℝ^2`. -/
theorem contDiff_hermiteGenocchi_one_exp :
    ContDiff ℝ (⊤ : ℕ∞) (hermiteGenocchi 1 Real.exp) :=
  contDiff_hermiteGenocchi (m := 1) (k := ⊤) Real.contDiff_exp

end ExplicitWitnesses

end Lagrange
