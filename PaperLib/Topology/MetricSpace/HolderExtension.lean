module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Snowflaking

import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# McShane–Whitney Extension of Hölder Maps

This module develops the McShane–Whitney extension theory for `α`-Hölder maps (`0 < α ≤ 1`) on
pseudometric spaces with sharp Hölder constants, coordinatewise range preservation, and closed-ball
topological support control across real, finite-dimensional supremum (`ι → ℝ`) and Euclidean
(`EuclideanSpace ℝ ι`), and infinite-dimensional supremum (`ℓ^∞(ι, ℝ)` and `ι →ᵇ ℝ`) targets.

## Main declarations

* `Metric.Snowflaking.holderOnWith_iff_lipschitzOnWith`,
  `Metric.Snowflaking.holderWith_iff_lipschitzWith`: equivalence between `(H, α)`-Hölder maps on
  `X` and `H`-Lipschitz maps on `Metric.Snowflaking X α hα₀ hα₁` for `0 < α ≤ 1`.
* `HolderOnWith.pi_iff`, `HolderWith.pi_iff`, `HolderOnWith.lp_infty_iff`,
  `HolderWith.lp_infty_iff`, `HolderOnWith.bcf_iff`, `HolderWith.bcf_iff`: coordinatewise criteria
  for Hölder maps into `∀ i, E i`, `lp E ∞`, and `ι →ᵇ E`.
* `HolderWith.toEuclidean`, `HolderOnWith.ofEuclidean`: Hölder constant bridges between `ι → ℝ`
  (`ℓ_∞^m`) and `EuclideanSpace ℝ ι` (`ℓ_2^m`) with factor `√|ι|`.
* `HolderOnWith.exists_zero_outside_closedBall`: zero extension of a bounded `(H, α)`-Hölder map
  onto `S ∪ (Metric.closedBall x₀ (r + (M / H) ^ (1 / α)))ᶜ` preserving constant `H`.
* `HolderOnWith.exists_extension_real_mem_Icc`, `HolderOnWith.exists_extension_real_bounds`,
  `HolderOnWith.exists_extension_real`, `HolderOnWith.exists_extension_real_tsupport_subset`:
  scalar McShane–Whitney `α`-Hölder extension with interval/bound preservation and ball support
  control.
* `HolderOnWith.exists_extension_pi_mem_Icc`, `HolderOnWith.exists_extension_pi`,
  `HolderOnWith.exists_extension_pi_tsupport_subset`: finite-dimensional `ℓ_∞^m` (`ι → ℝ`)
  `α`-Hölder extensions with coordinatewise range and closed-ball support control.
* `HolderOnWith.exists_extension_euclidean`,
  `HolderOnWith.exists_extension_euclidean_tsupport_subset`: finite-dimensional Euclidean
  `√|ι| * H` `α`-Hölder extensions with coordinatewise range and closed-ball support control.
* `HolderOnWith.exists_extension_ellInf`,
  `HolderOnWith.exists_extension_ellInf_tsupport_subset`,
  `HolderOnWith.exists_extension_bcf`, `HolderOnWith.exists_extension_bcf_tsupport_subset`:
  infinite-dimensional `ℓ^∞(ι, ℝ)` and discrete `ι →ᵇ ℝ` `α`-Hölder extensions with coordinatewise
  `sInf`/`sSup` bounds and closed-ball support control.
* `Metric.cuspHolderWitness`, `Metric.cuspHolderWitness_apply`,
  `Metric.holderWith_cuspHolderWitness`, `Metric.cuspHolderWitness_zero`,
  `Metric.cuspHolderWitness_mem_Icc`, `Metric.tsupport_cuspHolderWitness`,
  `Metric.not_exists_holderWith_extension_of_one_lt`: explicit `1/2`-Hölder witness attaining the
  exact support radius `r' = r + (M / H) ^ (1 / α)` and counterexample for `α > 1`.

## References

* Ian Melbourne, Nicolò Paviato, Dalia Terhesiu, *Nonexistence of spectral gaps in Hölder spaces
  for continuous time dynamical systems*, arXiv:2104.04608 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal lp

/-! ### Snowflaking Equivalence, Coordinatewise Criteria, and Supremum/Euclidean Bridges -/

namespace Metric.Snowflaking

/-- On an extended pseudometric space `X` with `0 < α ≤ 1`, a map `f : X → Y` is `(H, α)`-Hölder on
`S` if and only if `f ∘ ofSnowflaking` is `H`-Lipschitz on `ofSnowflaking ⁻¹' S`. -/
theorem holderOnWith_iff_lipschitzOnWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {H α : ℝ≥0} (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    {f : X → Y} {S : Set X} :
    HolderOnWith H α f S ↔
      LipschitzOnWith H
        (f ∘ Snowflaking.ofSnowflaking (X := X) (α := α) (hα₀ := hα₀) (hα₁ := hα₁))
        (Snowflaking.ofSnowflaking ⁻¹' S) := by
  constructor
  · intro hf x hx y hy
    exact hf x.ofSnowflaking hx y.ofSnowflaking hy
  · intro hf x hx y hy
    exact @hf (Snowflaking.toSnowflaking x) hx (Snowflaking.toSnowflaking y) hy

/-- On an extended pseudometric space `X` with `0 < α ≤ 1`, a map `F : X → Y` is globally
`(H, α)`-Hölder if and only if `F ∘ ofSnowflaking` is `H`-Lipschitz. -/
theorem holderWith_iff_lipschitzWith {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {H α : ℝ≥0} (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1) {F : X → Y} :
    HolderWith H α F ↔
      LipschitzWith H
        (F ∘ Snowflaking.ofSnowflaking (X := X) (α := α) (hα₀ := hα₀) (hα₁ := hα₁)) := by
  rw [← holderOnWith_univ, ← lipschitzOnWith_univ,
    holderOnWith_iff_lipschitzOnWith hα₀ hα₁, preimage_univ]

end Metric.Snowflaking

/-- A map into a finite supremum product `∀ i, E i` is `(H, α)`-Hölder on `S` if and only if every
coordinate map is `(H, α)`-Hölder on `S`. -/
theorem HolderOnWith.pi_iff {X ι : Type*} {E : ι → Type*} [PseudoMetricSpace X] [Fintype ι]
    [∀ i, PseudoMetricSpace (E i)] {H α : ℝ≥0} {f : X → ∀ i, E i} {S : Set X} :
    HolderOnWith H α f S ↔ ∀ i, HolderOnWith H α (fun x ↦ f x i) S := by
  simp_rw [holderOnWith_iff_dist_le]
  refine ⟨fun hf i x hx y hy ↦ (dist_le_pi_dist (f x) (f y) i).trans (hf x hx y hy),
    fun hf x hx y hy ↦ (dist_pi_le_iff (by positivity)).2 fun i ↦ hf i x hx y hy⟩

/-- A map into a finite supremum product `∀ i, E i` is globally `(H, α)`-Hölder if and only if
every coordinate map is globally `(H, α)`-Hölder. -/
theorem HolderWith.pi_iff {X ι : Type*} {E : ι → Type*} [PseudoMetricSpace X] [Fintype ι]
    [∀ i, PseudoMetricSpace (E i)] {H α : ℝ≥0} {F : X → ∀ i, E i} :
    HolderWith H α F ↔ ∀ i, HolderWith H α (fun x ↦ F x i) := by
  simp_rw [← holderOnWith_univ]
  exact HolderOnWith.pi_iff

/-- A map into `lp E ∞` is `(H, α)`-Hölder on `S` if and only if every coordinate map is
`(H, α)`-Hölder on `S`. -/
theorem HolderOnWith.lp_infty_iff {X ι : Type*} {E : ι → Type*} [PseudoMetricSpace X]
    [∀ i, NormedAddCommGroup (E i)] {H α : ℝ≥0} {f : X → lp E ∞} {S : Set X} :
    HolderOnWith H α f S ↔ ∀ i, HolderOnWith H α (fun x ↦ f x i) S := by
  simp_rw [holderOnWith_iff_dist_le]
  constructor
  · intro hf i x hx y hy
    refine (?_ : dist (f x i) (f y i) ≤ dist (f x) (f y)).trans (hf x hx y hy)
    simpa only [dist_eq_norm, FunLike.coe_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (f x - f y) i
  · intro hf x hx y hy
    rw [dist_eq_norm]
    exact lp.norm_le_of_forall_le (by positivity) fun i ↦
      by simpa only [FunLike.coe_sub, Pi.sub_apply, ← dist_eq_norm] using hf i x hx y hy

/-- A map into `lp E ∞` is globally `(H, α)`-Hölder if and only if every coordinate map is globally
`(H, α)`-Hölder. -/
theorem HolderWith.lp_infty_iff {X ι : Type*} {E : ι → Type*} [PseudoMetricSpace X]
    [∀ i, NormedAddCommGroup (E i)] {H α : ℝ≥0} {F : X → lp E ∞} :
    HolderWith H α F ↔ ∀ i, HolderWith H α (fun x ↦ F x i) := by
  simp_rw [← holderOnWith_univ]
  exact HolderOnWith.lp_infty_iff

/-- A map into `ι →ᵇ E` is `(H, α)`-Hölder on `S` if and only if every point-evaluation map is
`(H, α)`-Hölder on `S`. -/
theorem HolderOnWith.bcf_iff {X ι E : Type*} [PseudoMetricSpace X] [TopologicalSpace ι]
    [PseudoMetricSpace E] {H α : ℝ≥0} {f : X → ι →ᵇ E} {S : Set X} :
    HolderOnWith H α f S ↔ ∀ i, HolderOnWith H α (fun x ↦ f x i) S := by
  simp_rw [holderOnWith_iff_dist_le]
  refine ⟨fun hf i x hx y hy ↦
    (BoundedContinuousFunction.dist_coe_le_dist i).trans (hf x hx y hy),
    fun hf x hx y hy ↦ (BoundedContinuousFunction.dist_le (by positivity)).2 fun i ↦
      hf i x hx y hy⟩

/-- A map into `ι →ᵇ E` is globally `(H, α)`-Hölder if and only if every point-evaluation map is
globally `(H, α)`-Hölder. -/
theorem HolderWith.bcf_iff {X ι E : Type*} [PseudoMetricSpace X] [TopologicalSpace ι]
    [PseudoMetricSpace E] {H α : ℝ≥0} {F : X → ι →ᵇ E} :
    HolderWith H α F ↔ ∀ i, HolderWith H α (fun x ↦ F x i) := by
  simp_rw [← holderOnWith_univ]
  exact HolderOnWith.bcf_iff

/-- Viewing an `(H, α)`-Hölder map `F : X → ι → ℝ` (supremum norm) in `EuclideanSpace ℝ ι`
multiplies the Hölder constant by `√|ι|`. -/
theorem HolderWith.toEuclidean {X ι : Type*} [PseudoEMetricSpace X] [Fintype ι] {H α : ℝ≥0}
    {F : X → ι → ℝ} (hF : HolderWith H α F) :
    HolderWith (NNReal.sqrt (Fintype.card ι) * H) α (fun x ↦ WithLp.toLp 2 (F x)) := by
  have hcomp := (PiLp.lipschitzWith_toLp 2 (fun _ : ι ↦ ℝ)).holderWith.comp hF
  have hexp : (Fintype.card ι : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal = NNReal.sqrt (Fintype.card ι) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, NNReal.sqrt_eq_rpow]
  simpa only [hexp, NNReal.coe_one, NNReal.rpow_one, one_mul, Function.comp_def] using hcomp

/-- Viewing an `(H, α)`-Hölder map `f : X → EuclideanSpace ℝ ι` on `S` in the supremum product
`ι → ℝ` preserves the Hölder constant `H`. -/
theorem HolderOnWith.ofEuclidean {X ι : Type*} [PseudoEMetricSpace X] [Fintype ι] {H α : ℝ≥0}
    {S : Set X} {f : X → EuclideanSpace ℝ ι} (hf : HolderOnWith H α f S) :
    HolderOnWith H α (fun x ↦ WithLp.ofLp (f x)) S := by
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul, Function.comp_def] using
    (PiLp.lipschitzWith_ofLp 2 (fun _ : ι ↦ ℝ)).holderWith.comp_holderOnWith hf

/-! ### Zero Extension Outside an Enlarged Closed Ball -/

/-- Extending a map `f : X → E` that is `(H, α)`-Hölder on `S`, bounded by `M ≥ 0` on `S`, and zero
on `S \ Metric.closedBall x₀ r` by `0` outside `S` produces an `(H, α)`-Hölder map on
`S ∪ (Metric.closedBall x₀ (r + (M / H) ^ (1 / α)))ᶜ`. -/
theorem HolderOnWith.exists_zero_outside_closedBall {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {H α : ℝ≥0} {S : Set X} {f : X → E} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hH : 0 < H) {x₀ : X} {r M : ℝ}
    (hsupp : ∀ y ∈ S, y ∉ Metric.closedBall x₀ r → f y = 0)
    (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, ‖f y‖ ≤ M) :
    ∃ f' : X → E,
      HolderOnWith H α f'
        (S ∪ (Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))))ᶜ) ∧
      EqOn f' f S ∧
      (∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), f' x = 0) ∧
      (∀ x, ‖f' x‖ ≤ M) := by
  classical
  have hH' : (0 : ℝ) < H := hH
  have hα' : (0 : ℝ) < α := hα₀
  have hMH : 0 ≤ M / (H : ℝ) := div_nonneg hM₀ hH'.le
  set r' : ℝ := r + (M / (H : ℝ)) ^ (1 / (α : ℝ))
  have hrr' : r ≤ r' := le_add_of_nonneg_right (by positivity)
  let f' : X → E := fun x ↦ if x ∈ S then f x else 0
  have hcross : ∀ u ∈ S, ∀ v, v ∉ S → v ∈ S ∪ (Metric.closedBall x₀ r')ᶜ →
      dist (f' u) (f' v) ≤ (H : ℝ) * dist u v ^ (α : ℝ) := by
    intro u hu v hvS hv
    have hvB : v ∉ Metric.closedBall x₀ r' := hv.resolve_left hvS
    simp only [f', ite_eq_left hu, ite_eq_right hvS, dist_zero_right]
    by_cases huB : u ∈ Metric.closedBall x₀ r
    · have hdist : (M / (H : ℝ)) ^ (1 / (α : ℝ)) ≤ dist u v := by
        have htri : dist v x₀ ≤ dist u v + dist u x₀ := by
          simpa [dist_comm] using dist_triangle v u x₀
        have hu_le : dist u x₀ ≤ r := Metric.mem_closedBall.mp huB
        have hv_gt : r' < dist v x₀ := not_le.mp (mt Metric.mem_closedBall.mpr hvB)
        linarith
      have hrpow : ((M / (H : ℝ)) ^ (1 / (α : ℝ))) ^ (α : ℝ) ≤ dist u v ^ (α : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdist hα'.le
      rw [← Real.rpow_mul hMH, one_div_mul_cancel hα'.ne', Real.rpow_one,
        div_le_iff₀ hH', mul_comm] at hrpow
      exact (hM u hu).trans hrpow
    · rw [hsupp u hu huB, norm_zero]
      positivity
  refine ⟨f', HolderOnWith.of_dist_le fun x hx y hy ↦ ?_, fun x hx ↦ ite_eq_left hx,
    fun x hxB ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp only [f', ite_eq_left hxS, ite_eq_left hyS]
      exact hf.dist_le hxS hyS
    · exact hcross x hxS y hyS hy
    · simpa only [dist_comm] using hcross y hyS x hxS hx
    · simp only [f', ite_eq_right hxS, ite_eq_right hyS, dist_self]
      positivity
  · by_cases hxS : x ∈ S
    · have hxr : x ∉ Metric.closedBall x₀ r := fun h ↦
        hxB (Metric.closedBall_subset_closedBall hrr' h)
      simp only [f', ite_eq_left hxS, hsupp x hxS hxr]
    · simp only [f', ite_eq_right hxS]
  · by_cases hxS : x ∈ S
    · simpa only [f', ite_eq_left hxS] using hM x hxS
    · simpa only [f', ite_eq_right hxS, norm_zero] using hM₀

/-! ### Scalar McShane–Whitney `α`-Hölder Extension -/

private lemma holderWith_const_max {X : Type*} [PseudoMetricSpace X] {H α : ℝ≥0} {g : X → ℝ}
    (hg : HolderWith H α g) (L : ℝ) : HolderWith H α (fun x ↦ max L (g x)) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have hle : |max L (g x) - max L (g y)| ≤ |g x - g y| := by
    have h0 := abs_nonneg (g x - g y)
    rcases le_total L (g x) with hx | hx <;> rcases le_total L (g y) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      exact ⟨by linarith [neg_abs_le (g x - g y)], by linarith [le_abs_self (g x - g y)]⟩
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      exact ⟨by linarith [neg_abs_le (g x - g y)], by linarith [le_abs_self (g x - g y)]⟩
    · simp [max_eq_left hx, max_eq_left hy]
  simpa only [Real.dist_eq] using hle.trans (by simpa only [Real.dist_eq] using hg.dist_le x y)

private lemma holderWith_const_min {X : Type*} [PseudoMetricSpace X] {H α : ℝ≥0} {g : X → ℝ}
    (hg : HolderWith H α g) (U : ℝ) : HolderWith H α (fun x ↦ min U (g x)) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have hle : |min U (g x) - min U (g y)| ≤ |g x - g y| := by
    have h0 := abs_nonneg (g x - g y)
    rcases le_total U (g x) with hx | hx <;> rcases le_total U (g y) with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      exact ⟨by linarith [neg_abs_le (g x - g y)], by linarith [le_abs_self (g x - g y)]⟩
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      exact ⟨by linarith [neg_abs_le (g x - g y)], by linarith [le_abs_self (g x - g y)]⟩
    · simp [min_eq_right hx, min_eq_right hy]
  simpa only [Real.dist_eq] using hle.trans (by simpa only [Real.dist_eq] using hg.dist_le x y)

/-- Range-preserving scalar McShane–Whitney `α`-Hölder extension into a nonempty closed interval
`Set.Icc a b` (`a ≤ b`), valid even when `S = ∅`. -/
theorem HolderOnWith.exists_extension_real_mem_Icc {X : Type*} [PseudoMetricSpace X]
    {H α : ℝ≥0} {S : Set X} {f : X → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {a b : ℝ} (hab : a ≤ b) (hmem : ∀ x ∈ S, f x ∈ Icc a b) :
    ∃ F : X → ℝ, HolderWith H α F ∧ EqOn F f S ∧ ∀ x, F x ∈ Icc a b := by
  have hα₀' : 0 < (α : ℝ) := hα₀
  have hα₁' : (α : ℝ) ≤ 1 := hα₁
  have hlip := (Metric.Snowflaking.holderOnWith_iff_lipschitzOnWith hα₀' hα₁').mp hf
  obtain ⟨G, hG, hGeq, hGmem⟩ := hlip.extend_real_mem_Icc hab fun z hz ↦ hmem z.ofSnowflaking hz
  refine ⟨G ∘ Metric.Snowflaking.toSnowflaking, ?_, ?_, fun x ↦ hGmem _⟩
  · exact (Metric.Snowflaking.holderWith_iff_lipschitzWith hα₀' hα₁').mpr hG
  · intro x hx
    exact (hGeq (x := Metric.Snowflaking.toSnowflaking x) hx).symm

/-- Universal scalar McShane–Whitney `α`-Hölder extension preserving all one-sided lower and upper
bounds of `f` on `S` simultaneously without requiring `f '' S` to be bounded. -/
theorem HolderOnWith.exists_extension_real_bounds {X : Type*} [PseudoMetricSpace X]
    {H α : ℝ≥0} {S : Set X} {f : X → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ F : X → ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (S.Nonempty → ∀ a : ℝ, (∀ y ∈ S, a ≤ f y) → ∀ x, a ≤ F x) ∧
      (S.Nonempty → ∀ b : ℝ, (∀ y ∈ S, f y ≤ b) → ∀ x, F x ≤ b) := by
  have hα₀' : 0 < (α : ℝ) := hα₀
  have hα₁' : (α : ℝ) ≤ 1 := hα₁
  have hlip := (Metric.Snowflaking.holderOnWith_iff_lipschitzOnWith hα₀' hα₁').mp hf
  obtain ⟨G, hG, hGeq⟩ := hlip.extend_real
  let g : X → ℝ := G ∘ Metric.Snowflaking.toSnowflaking
  have hg : HolderWith H α g :=
    (Metric.Snowflaking.holderWith_iff_lipschitzWith hα₀' hα₁').mpr hG
  have hgeq : EqOn g f S := fun x hx ↦ (hGeq (x := Metric.Snowflaking.toSnowflaking x) hx).symm
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨g, hg, hgeq, fun h ↦ (Set.not_nonempty_empty h).elim,
      fun h ↦ (Set.not_nonempty_empty h).elim⟩
  by_cases hbel : BddBelow (f '' S) <;> by_cases habv : BddAbove (f '' S)
  · set L := sInf (f '' S)
    set U := sSup (f '' S)
    have hLU : L ≤ U :=
      (csInf_le hbel (mem_image_of_mem f hS.some_mem)).trans
        (le_csSup habv (mem_image_of_mem f hS.some_mem))
    refine ⟨fun x ↦ max L (min U (g x)),
      holderWith_const_max (holderWith_const_min hg U) L, fun x hx ↦ ?_,
      fun _ a ha x ↦ ?_, fun _ b hb x ↦ ?_⟩
    · dsimp only
      rw [hgeq hx, min_eq_right (le_csSup habv (mem_image_of_mem f hx)),
        max_eq_right (csInf_le hbel (mem_image_of_mem f hx))]
    · exact (le_csInf (hS.image f) (forall_mem_image.2 ha)).trans (le_max_left _ _)
    · have hbU : U ≤ b := csSup_le (hS.image f) (forall_mem_image.2 hb)
      exact max_le (hLU.trans hbU) ((min_le_left _ _).trans hbU)
  · set L := sInf (f '' S)
    refine ⟨fun x ↦ max L (g x), holderWith_const_max hg L,
      fun x hx ↦ by dsimp only; rw [hgeq hx, max_eq_right (csInf_le hbel (mem_image_of_mem f hx))],
      fun _ a ha x ↦ (le_csInf (hS.image f) (forall_mem_image.2 ha)).trans (le_max_left _ _),
      fun _ b hb ↦ (habv ⟨b, forall_mem_image.2 hb⟩).elim⟩
  · set U := sSup (f '' S)
    refine ⟨fun x ↦ min U (g x), holderWith_const_min hg U,
      fun x hx ↦ by dsimp only; rw [hgeq hx, min_eq_right (le_csSup habv (mem_image_of_mem f hx))],
      fun _ a ha ↦ (hbel ⟨a, forall_mem_image.2 ha⟩).elim,
      fun _ b hb x ↦ (min_le_left _ _).trans (csSup_le (hS.image f) (forall_mem_image.2 hb))⟩
  · refine ⟨g, hg, hgeq,
      fun _ a ha ↦ (hbel ⟨a, forall_mem_image.2 ha⟩).elim,
      fun _ b hb ↦ (habv ⟨b, forall_mem_image.2 hb⟩).elim⟩

/-- **Scalar McShane–Whitney `α`-Hölder extension theorem** (`0 < α ≤ 1`): every `(H, α)`-Hölder
function `f : X → ℝ` on `S` extends to a global `(H, α)`-Hölder function `F : X → ℝ` preserving
closed-interval membership `Icc a b` and `sInf (f '' S) ≤ F x ≤ sSup (f '' S)` when `S.Nonempty`. -/
theorem HolderOnWith.exists_extension_real {X : Type*} [PseudoMetricSpace X]
    {H α : ℝ≥0} {S : Set X} {f : X → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ F : X → ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (S.Nonempty → ∀ a b : ℝ, (∀ x ∈ S, f x ∈ Icc a b) → ∀ x, F x ∈ Icc a b) ∧
      (S.Nonempty → BddBelow (f '' S) → BddAbove (f '' S) →
        ∀ x, sInf (f '' S) ≤ F x ∧ F x ≤ sSup (f '' S)) := by
  obtain ⟨F, hF, hFeq, hFlo, hFhi⟩ := hf.exists_extension_real_bounds hα₀ hα₁
  refine ⟨F, hF, hFeq, fun hS a b hab x ↦
    ⟨hFlo hS a (fun y hy ↦ (hab y hy).1) x, hFhi hS b (fun y hy ↦ (hab y hy).2) x⟩,
    fun hS hbel habv x ↦
      ⟨hFlo hS (sInf (f '' S)) (fun y hy ↦ csInf_le hbel (mem_image_of_mem f hy)) x,
       hFhi hS (sSup (f '' S)) (fun y hy ↦ le_csSup habv (mem_image_of_mem f hy)) x⟩⟩

/-- **Scalar McShane–Whitney `α`-Hölder extension with closed-ball support control**: if `0 < H`,
`S ⊆ Metric.closedBall x₀ r`, `0 ≤ M`, and `∀ y ∈ S, |f y| ≤ M`, then `f` admits an `(H, α)`-Hölder
extension `F : X → ℝ` bounded by `M` and supported in
`Metric.closedBall x₀ (r + (M / H) ^ (1 / α))`. -/
theorem HolderOnWith.exists_extension_real_tsupport_subset {X : Type*} [PseudoMetricSpace X]
    {H α : ℝ≥0} {S : Set X} {f : X → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : 0 < H) {x₀ : X} {r M : ℝ}
    (hS : S ⊆ Metric.closedBall x₀ r) (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, |f y| ≤ M) :
    ∃ F : X → ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ x, |F x| ≤ M) ∧
      (∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0) ∧
      tsupport F ⊆ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))) := by
  obtain ⟨f', hf', hf'eq, hf'zero, hf'M⟩ := hf.exists_zero_outside_closedBall hα₀ hH
    (fun y hy hyB ↦ (hyB (hS hy)).elim) hM₀
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hM y hy)
  obtain ⟨F, hF, hFeq, hFmem⟩ := hf'.exists_extension_real_mem_Icc hα₀ hα₁
    (neg_le_self hM₀) fun x _ ↦ abs_le.mp (by simpa only [Real.norm_eq_abs] using hf'M x)
  have hFzero : ∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0 :=
    fun x hx ↦ (hFeq (Or.inr hx)).trans (hf'zero x hx)
  refine ⟨F, hF, fun x hx ↦ (hFeq (Or.inl hx)).trans (hf'eq hx),
    fun x ↦ abs_le.mpr (hFmem x), hFzero,
    Metric.isClosed_closedBall.closure_subset_iff.2 (support_subset_iff'.2 hFzero)⟩

/-! ### Finite-Dimensional `ℓ_∞^m` (`ι → ℝ`) and Euclidean (`EuclideanSpace ℝ ι`) Extensions -/

/-- Coordinate-box-preserving McShane–Whitney `α`-Hölder extension into `ι → ℝ` (`[Fintype ι]`),
valid even when `S = ∅`. -/
theorem HolderOnWith.exists_extension_pi_mem_Icc {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {H α : ℝ≥0} {S : Set X} {f : X → ι → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hmem : ∀ x ∈ S, ∀ i, f x i ∈ Icc (a i) (b i)) :
    ∃ F : X → ι → ℝ,
      HolderWith H α F ∧ EqOn F f S ∧ ∀ x i, F x i ∈ Icc (a i) (b i) := by
  have hcoord := HolderOnWith.pi_iff.mp hf
  choose g hg hgeq hgmem using fun i ↦
    (hcoord i).exists_extension_real_mem_Icc hα₀ hα₁ (hab i) (fun x hx ↦ hmem x hx i)
  exact ⟨fun x i ↦ g i x, HolderWith.pi_iff.mpr hg,
    fun x hx ↦ funext fun i ↦ hgeq i hx, fun x i ↦ hgmem i x⟩

/-- **Finite-dimensional `ℓ_∞^m` McShane–Whitney `α`-Hölder extension** (`ι → ℝ` with
`[Fintype ι]`, in particular `Fin m → ℝ`) preserving coordinatewise `sInf`/`sSup` bounds. -/
theorem HolderOnWith.exists_extension_pi {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {H α : ℝ≥0} {S : Set X} {f : X → ι → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ F : X → ι → ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ i, S.Nonempty → BddBelow ((fun x ↦ f x i) '' S) →
        ∀ x, sInf ((fun x ↦ f x i) '' S) ≤ F x i) ∧
      (∀ i, S.Nonempty → BddAbove ((fun x ↦ f x i) '' S) →
        ∀ x, F x i ≤ sSup ((fun x ↦ f x i) '' S)) := by
  have hcoord := HolderOnWith.pi_iff.mp hf
  choose g hg hgeq hglo hghi using fun i ↦ (hcoord i).exists_extension_real_bounds hα₀ hα₁
  refine ⟨fun x i ↦ g i x, HolderWith.pi_iff.mpr hg, fun x hx ↦ funext fun i ↦ hgeq i hx,
    fun i hS hbel x ↦ hglo i hS _ (fun y hy ↦ csInf_le hbel (mem_image_of_mem _ hy)) x,
    fun i hS habv x ↦ hghi i hS _ (fun y hy ↦ le_csSup habv (mem_image_of_mem _ hy)) x⟩

/-- **Finite-dimensional `ℓ_∞^m` `α`-Hölder extension with closed-ball support control**. -/
theorem HolderOnWith.exists_extension_pi_tsupport_subset {X ι : Type*} [PseudoMetricSpace X]
    [Fintype ι] {H α : ℝ≥0} {S : Set X} {f : X → ι → ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : 0 < H) {x₀ : X} {r M : ℝ}
    (hS : S ⊆ Metric.closedBall x₀ r) (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, ‖f y‖ ≤ M) :
    ∃ F : X → ι → ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ x, ‖F x‖ ≤ M) ∧
      (∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0) ∧
      tsupport F ⊆ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))) := by
  have hcoord := HolderOnWith.pi_iff.mp hf
  choose g hg hgeq hgM hgzero _ using fun i ↦
    (hcoord i).exists_extension_real_tsupport_subset hα₀ hα₁ hH hS hM₀ fun y hy ↦
      by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f y) i).trans (hM y hy)
  let F : X → ι → ℝ := fun x i ↦ g i x
  have hFzero : ∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0 :=
    fun x hx ↦ funext fun i ↦ hgzero i x hx
  refine ⟨F, HolderWith.pi_iff.mpr hg, fun x hx ↦ funext fun i ↦ hgeq i hx,
    fun x ↦ (pi_norm_le_iff_of_nonneg hM₀).2 fun i ↦ by simpa only [Real.norm_eq_abs] using hgM i x,
    hFzero, Metric.isClosed_closedBall.closure_subset_iff.2 (support_subset_iff'.2 hFzero)⟩

/-- **Finite-dimensional Euclidean `α`-Hölder extension** (`EuclideanSpace ℝ ι` with `[Fintype ι]`,
in particular `EuclideanSpace ℝ (Fin m)`): extends an `(H, α)`-Hölder map with constant
`√|ι| * H` while preserving coordinatewise `sInf`/`sSup` bounds. -/
theorem HolderOnWith.exists_extension_euclidean {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {H α : ℝ≥0} {S : Set X} {f : X → EuclideanSpace ℝ ι} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ F : X → EuclideanSpace ℝ ι,
      HolderWith (NNReal.sqrt (Fintype.card ι) * H) α F ∧
      EqOn F f S ∧
      (∀ i, S.Nonempty → BddBelow ((fun x ↦ f x i) '' S) →
        ∀ x, sInf ((fun x ↦ f x i) '' S) ≤ F x i) ∧
      (∀ i, S.Nonempty → BddAbove ((fun x ↦ f x i) '' S) →
        ∀ x, F x i ≤ sSup ((fun x ↦ f x i) '' S)) := by
  obtain ⟨G, hG, hGeq, hGlo, hGhi⟩ := hf.ofEuclidean.exists_extension_pi hα₀ hα₁
  exact ⟨fun x ↦ WithLp.toLp 2 (G x), hG.toEuclidean,
    fun x hx ↦ PiLp.ext fun i ↦ congrFun (hGeq hx) i, hGlo, hGhi⟩

/-- **Finite-dimensional Euclidean `α`-Hölder extension with closed-ball support control** and
radius `r + (M / H) ^ (1 / α)`. -/
theorem HolderOnWith.exists_extension_euclidean_tsupport_subset {X ι : Type*}
    [PseudoMetricSpace X] [Fintype ι] {H α : ℝ≥0} {S : Set X} {f : X → EuclideanSpace ℝ ι}
    (hf : HolderOnWith H α f S) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : 0 < H) {x₀ : X} {r M : ℝ}
    (hS : S ⊆ Metric.closedBall x₀ r) (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, ‖f y‖ ≤ M) :
    ∃ F : X → EuclideanSpace ℝ ι,
      HolderWith (NNReal.sqrt (Fintype.card ι) * H) α F ∧
      EqOn F f S ∧
      (∀ x i, |F x i| ≤ M) ∧
      (∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0) ∧
      tsupport F ⊆ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))) := by
  obtain ⟨G, hG, hGeq, hGM, hGzero, _⟩ :=
    hf.ofEuclidean.exists_extension_pi_tsupport_subset hα₀ hα₁ hH hS hM₀ fun y hy ↦
      (pi_norm_le_iff_of_nonneg hM₀).2 fun i ↦ (PiLp.norm_apply_le (f y) i).trans (hM y hy)
  let F : X → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 (G x)
  have hFzero : ∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0 :=
    fun x hx ↦ PiLp.ext fun i ↦ congrFun (hGzero x hx) i
  refine ⟨F, hG.toEuclidean, fun x hx ↦ PiLp.ext fun i ↦ congrFun (hGeq hx) i,
    fun x i ↦ by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (G x) i).trans (hGM x),
    hFzero, Metric.isClosed_closedBall.closure_subset_iff.2 (support_subset_iff'.2 hFzero)⟩

/-! ### Infinite-Dimensional `ℓ^∞(ι, ℝ)` and Discrete `ι →ᵇ ℝ` Extensions -/

/-- **Infinite-dimensional `ℓ_∞` McShane–Whitney `α`-Hölder extension** (`ℓ^∞(ι, ℝ)` for arbitrary
`ι`, in particular `ι = ℕ`) preserving coordinatewise `sInf`/`sSup` bounds without requiring `S` or
`f '' S` to be bounded. -/
theorem HolderOnWith.exists_extension_ellInf {X ι : Type*} [PseudoMetricSpace X]
    {H α : ℝ≥0} {S : Set X} {f : X → ℓ^∞(ι, ℝ)} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ F : X → ℓ^∞(ι, ℝ),
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ i, S.Nonempty → BddBelow ((fun x ↦ f x i) '' S) →
        ∀ x, sInf ((fun x ↦ f x i) '' S) ≤ F x i) ∧
      (∀ i, S.Nonempty → BddAbove ((fun x ↦ f x i) '' S) →
        ∀ x, F x i ≤ sSup ((fun x ↦ f x i) '' S)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, HolderWith.zero, eqOn_empty _ _,
      fun _ h ↦ (Set.not_nonempty_empty h).elim, fun _ h ↦ (Set.not_nonempty_empty h).elim⟩
  have hcoord := HolderOnWith.lp_infty_iff.mp hf
  choose g hg hgeq hglo hghi using fun i ↦ (hcoord i).exists_extension_real_bounds hα₀ hα₁
  have hmem : ∀ x : X, Memℓp (fun i ↦ g i x) ∞ := fun x ↦ by
    refine memℓp_infty ⟨(H : ℝ) * dist x y₀ ^ (α : ℝ) + ‖f y₀‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    calc
      |g i x| = |(g i x - g i y₀) + f y₀ i| := by rw [hgeq i hy₀, sub_add_cancel]
      _ ≤ |g i x - g i y₀| + |f y₀ i| := abs_add_le _ _
      _ ≤ (H : ℝ) * dist x y₀ ^ (α : ℝ) + ‖f y₀‖ := add_le_add
          (by simpa only [Real.dist_eq] using (hg i).dist_le x y₀)
          (by
            simpa only [Real.norm_eq_abs] using
              lp.norm_apply_le_norm ENNReal.top_ne_zero (f y₀) i)
  let F : X → ℓ^∞(ι, ℝ) := fun x ↦ ⟨fun i ↦ g i x, hmem x⟩
  refine ⟨F, HolderWith.lp_infty_iff.mpr hg, fun x hx ↦ lp.ext (funext fun i ↦ hgeq i hx),
    fun i hS hbel x ↦ hglo i hS _ (fun y hy ↦ csInf_le hbel (mem_image_of_mem _ hy)) x,
    fun i hS habv x ↦ hghi i hS _ (fun y hy ↦ le_csSup habv (mem_image_of_mem _ hy)) x⟩

/-- **Infinite-dimensional `ℓ_∞` McShane–Whitney `α`-Hölder extension with closed-ball support
control** (`ℓ^∞(ι, ℝ)` for arbitrary `ι`, in particular `ι = ℕ`). -/
theorem HolderOnWith.exists_extension_ellInf_tsupport_subset {X ι : Type*} [PseudoMetricSpace X]
    {H α : ℝ≥0} {S : Set X} {f : X → ℓ^∞(ι, ℝ)} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : 0 < H) {x₀ : X} {r M : ℝ}
    (hS : S ⊆ Metric.closedBall x₀ r) (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, ‖f y‖ ≤ M) :
    ∃ F : X → ℓ^∞(ι, ℝ),
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ x, ‖F x‖ ≤ M) ∧
      (∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0) ∧
      tsupport F ⊆ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))) := by
  have hcoord := HolderOnWith.lp_infty_iff.mp hf
  choose g hg hgeq hgM hgzero _ using fun i ↦
    (hcoord i).exists_extension_real_tsupport_subset hα₀ hα₁ hH hS hM₀ fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (f y) i).trans (hM y hy)
  let F : X → ℓ^∞(ι, ℝ) := fun x ↦
    ⟨fun i ↦ g i x, memℓp_infty ⟨M, by rintro _ ⟨i, rfl⟩; exact hgM i x⟩⟩
  have hFzero : ∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0 :=
    fun x hx ↦ lp.ext (funext fun i ↦ hgzero i x hx)
  refine ⟨F, HolderWith.lp_infty_iff.mpr hg, fun x hx ↦ lp.ext (funext fun i ↦ hgeq i hx),
    fun x ↦ lp.norm_le_of_forall_le hM₀ fun i ↦ by rw [Real.norm_eq_abs]; exact hgM i x,
    hFzero, Metric.isClosed_closedBall.closure_subset_iff.2 (support_subset_iff'.2 hFzero)⟩

/-- **Discrete `ι →ᵇ ℝ` McShane–Whitney `α`-Hölder extension** (in particular `ℕ →ᵇ ℝ`) preserving
coordinatewise `sInf`/`sSup` bounds. -/
theorem HolderOnWith.exists_extension_bcf {X ι : Type*} [PseudoMetricSpace X] [TopologicalSpace ι]
    [DiscreteTopology ι] {H α : ℝ≥0} {S : Set X} {f : X → ι →ᵇ ℝ} (hf : HolderOnWith H α f S)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ F : X → ι →ᵇ ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ i, S.Nonempty → BddBelow ((fun x ↦ f x i) '' S) →
        ∀ x, sInf ((fun x ↦ f x i) '' S) ≤ F x i) ∧
      (∀ i, S.Nonempty → BddAbove ((fun x ↦ f x i) '' S) →
        ∀ x, F x i ≤ sSup ((fun x ↦ f x i) '' S)) := by
  let e := lpBCFₗᵢ (α := ι) ℝ ℝ
  obtain ⟨G, hG, hGeq, hGlo, hGhi⟩ :=
    (e.symm.isometry.comp_holderOnWith hf).exists_extension_ellInf hα₀ hα₁
  refine ⟨e ∘ G, e.isometry.comp_holderWith hG,
    fun x hx ↦ by simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      using congrArg e (hGeq hx),
    fun i hS hbel x ↦ by
      simpa only [e, Function.comp_apply, coe_lpBCFₗᵢ, coe_lpBCFₗᵢ_symm] using
        hGlo i hS (by simpa only [e, Function.comp_apply, coe_lpBCFₗᵢ_symm] using hbel) x,
    fun i hS habv x ↦ by
      simpa only [e, Function.comp_apply, coe_lpBCFₗᵢ, coe_lpBCFₗᵢ_symm] using
        hGhi i hS (by simpa only [e, Function.comp_apply, coe_lpBCFₗᵢ_symm] using habv) x⟩

/-- **Discrete `ι →ᵇ ℝ` McShane–Whitney `α`-Hölder extension with closed-ball support control**
(in particular `ℕ →ᵇ ℝ`). -/
theorem HolderOnWith.exists_extension_bcf_tsupport_subset {X ι : Type*} [PseudoMetricSpace X]
    [TopologicalSpace ι] [DiscreteTopology ι] {H α : ℝ≥0} {S : Set X} {f : X → ι →ᵇ ℝ}
    (hf : HolderOnWith H α f S) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hH : 0 < H) {x₀ : X} {r M : ℝ}
    (hS : S ⊆ Metric.closedBall x₀ r) (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, ‖f y‖ ≤ M) :
    ∃ F : X → ι →ᵇ ℝ,
      HolderWith H α F ∧
      EqOn F f S ∧
      (∀ x, ‖F x‖ ≤ M) ∧
      (∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0) ∧
      tsupport F ⊆ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))) := by
  let e := lpBCFₗᵢ (α := ι) ℝ ℝ
  obtain ⟨G, hG, hGeq, hGM, hGzero, _⟩ :=
    (e.symm.isometry.comp_holderOnWith hf).exists_extension_ellInf_tsupport_subset hα₀ hα₁ hH hS
      hM₀ fun y hy ↦ by simpa only [Function.comp_apply, e.symm.norm_map] using hM y hy
  let F : X → ι →ᵇ ℝ := e ∘ G
  have hFzero : ∀ x ∉ Metric.closedBall x₀ (r + (M / (H : ℝ)) ^ (1 / (α : ℝ))), F x = 0 :=
    fun x hx ↦ by simp only [F, Function.comp_apply, hGzero x hx, map_zero]
  refine ⟨F, e.isometry.comp_holderWith hG,
    fun x hx ↦ by simpa only [F, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      using congrArg e (hGeq hx),
    fun x ↦ by simpa only [F, Function.comp_apply, e.norm_map] using hGM x,
    hFzero, Metric.isClosed_closedBall.closure_subset_iff.2 (support_subset_iff'.2 hFzero)⟩

/-! ### Explicit `1/2`-Hölder Witness and Sharpness of `α ≤ 1` -/

namespace Metric

/-- Explicit `(1, 1/2)`-Hölder cusp extension `x ↦ max 0 (1 - √|x|)` of `{0} ↦ 1` on `ℝ`. -/
noncomputable def cuspHolderWitness (x : ℝ) : ℝ := max 0 (1 - √|x|)

/-- Evaluation formula for `Metric.cuspHolderWitness`. -/
@[simp]
theorem cuspHolderWitness_apply (x : ℝ) : cuspHolderWitness x = max 0 (1 - √|x|) := rfl

/-- Value of `Metric.cuspHolderWitness` at `0`. -/
theorem cuspHolderWitness_zero : cuspHolderWitness 0 = 1 := by
  simp [cuspHolderWitness]

/-- `Metric.cuspHolderWitness` maps `ℝ` into `Set.Icc 0 1`. -/
theorem cuspHolderWitness_mem_Icc (x : ℝ) : cuspHolderWitness x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (Real.sqrt_nonneg |x|))⟩

/-- `Metric.cuspHolderWitness` is `(1, 1/2)`-Hölder on `ℝ`. -/
theorem holderWith_cuspHolderWitness : HolderWith 1 (1 / 2) cuspHolderWitness := by
  have hcusp : HolderWith 1 (1 / 2) (fun x : ℝ ↦ √|x|) := by
    convert TauCeti.holderWith_norm_rpow (E := ℝ) (α := 1 / 2) (by norm_num) using 1
    ext x
    rw [Real.norm_eq_abs, Real.sqrt_eq_rpow]
    norm_cast
  have hsub : HolderWith 1 (1 / 2) (fun x : ℝ ↦ 1 - √|x|) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    have hxy := hcusp.dist_le x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using hxy
  exact holderWith_const_max hsub 0

/-- The topological support of `Metric.cuspHolderWitness` equals `Metric.closedBall (0 : ℝ) 1`,
showing sharpness of the support radius `r' = r + (M / H) ^ (1 / α)` at `r = 0, M = 1, H = 1,
α = 1 / 2`. -/
theorem tsupport_cuspHolderWitness :
    tsupport cuspHolderWitness = Metric.closedBall (0 : ℝ) 1 := by
  have hsupp : support cuspHolderWitness = Metric.ball (0 : ℝ) 1 := by
    ext x
    simp only [mem_support, cuspHolderWitness_apply, Metric.mem_ball, Real.dist_eq, sub_zero]
    constructor
    · intro hne
      have hpos : 0 < 1 - √|x| := by
        by_contra hle
        exact hne (max_eq_left (not_lt.mp hle))
      have hlt : √|x| < 1 := by linarith
      simpa using (Real.sqrt_lt' zero_lt_one).mp hlt
    · intro hx
      have hlt : √|x| < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx)
      have hpos : 0 < 1 - √|x| := by linarith
      exact (lt_max_of_lt_right hpos).ne'
  rw [tsupport, hsupp, closure_ball (0 : ℝ) one_ne_zero]

/-- **Sharpness of `α ≤ 1`**: for every `α > 1`, `id : ℝ → ℝ` is `(1, α)`-Hölder on `{0, 1}` yet
admits no global `(C, α)`-Hölder extension to `ℝ` for any `C : ℝ≥0`. -/
theorem not_exists_holderWith_extension_of_one_lt {α : ℝ≥0} (hα : 1 < α) :
    HolderOnWith 1 α (id : ℝ → ℝ) ({0, 1} : Set ℝ) ∧
      ¬ ∃ (C : ℝ≥0) (F : ℝ → ℝ), HolderWith C α F ∧ EqOn F id ({0, 1} : Set ℝ) := by
  have hα' : (1 : ℝ) < α := hα
  refine ⟨HolderOnWith.of_dist_le fun x hx y hy ↦ ?_, ?_⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [Real.zero_rpow (zero_lt_one.trans hα').ne']
  · rintro ⟨C, F, hF, hEq⟩
    have hF0 : F 0 = 0 := hEq (by simp)
    have hF1 : F 1 = 1 := hEq (by simp)
    have hstep : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (1 - (α : ℝ)) := by
      intro n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have htel : F 1 - F 0 =
          ∑ k ∈ Finset.range n, (F (((k + 1 : ℕ) : ℝ) / n) - F ((k : ℝ) / n)) := by
        simpa [div_self hn'.ne'] using
          (Finset.sum_range_sub (fun k : ℕ ↦ F ((k : ℝ) / n)) n).symm
      calc
        (1 : ℝ) = |F 1 - F 0| := by norm_num [hF0, hF1]
        _ ≤ ∑ k ∈ Finset.range n, |F (((k + 1 : ℕ) : ℝ) / n) - F ((k : ℝ) / n)| := by
          rw [htel]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range n, (C : ℝ) * ((n : ℝ)⁻¹) ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hdist : dist (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) = (n : ℝ)⁻¹ := by
            rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
              one_div, abs_of_pos (inv_pos.mpr hn')]
          simpa only [Real.dist_eq, hdist] using
            hF.dist_le (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n)
        _ = (n : ℝ) * ((C : ℝ) * ((n : ℝ)⁻¹) ^ (α : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (C : ℝ) * (n : ℝ) ^ (1 - (α : ℝ)) := by
          rw [Real.inv_rpow hn'.le, ← mul_assoc, mul_comm (n : ℝ) (C : ℝ), mul_assoc,
            Real.rpow_sub hn', Real.rpow_one, div_eq_mul_inv]
    have htend : Tendsto (fun n : ℕ ↦ (C : ℝ) * (n : ℝ) ^ (1 - (α : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < (α : ℝ) - 1)).comp
          tendsto_natCast_atTop_atTop |>.congr fun n ↦ by rw [Function.comp_apply, neg_sub])
    have hev : ∀ᶠ n : ℕ in atTop, (C : ℝ) * (n : ℝ) ^ (1 - (α : ℝ)) < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨n, hn1, hnlt⟩ := (eventually_ge_atTop 1 |>.and hev).exists
    linarith [hstep n hn1]

end Metric
