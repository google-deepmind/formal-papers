module

public import PaperLib.Analysis.FixedPoint.UniformConvex
public import PaperLib.Geometry.Metric.PUniformlyConvex.AsymptoticCenter

import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Kohlberg–Neyman Asymptotic Escape Rate and Lim's $\Delta$-Convergence Compactness

This module develops two fundamental tools of nonlinear fixed-point theory and Banach-space
geometry:

1. **Minimal displacement and the Kohlberg–Neyman escape-rate theorem (`Metric.minimalDisplacement`,
   `Metric.kohlbergNeyman_tendsto`)**: for a nonexpansive self-map `T : X → X` of a nonempty
   convex subset `X` of a real Banach space `E`, the normalized orbit norms `‖T^[n] y‖ / n` converge
   to the minimal displacement `inf_{x ∈ X} ‖x - T x‖` for every `y ∈ X`. When `X` is bounded, the
   minimal displacement vanishes (`Metric.minimalDisplacement_eq_zero_of_isBounded`); whenever the
   minimal displacement vanishes for a nonexpansive map `T : E → E`, `‖T^[n] w - w‖ / n → 0` for
   all `w ∈ X` (`Metric.tendsto_norm_iterate_sub_div_zero_of_minimalDisplacement_eq_zero`).
2. **Solimini–Tintarev $\Delta$-convergence and Lim's 1977 compactness theorem
   (`NormedSpace.DeltaConvergesToLimsup`,
   `NormedSpace.deltaConvergesToLimsup_iff_metricDeltaConvergesTo`,
   `NormedSpace.exists_subseq_deltaConvergesToLimsup_of_isBounded`,
   `NormedSpace.exists_subseq_metricDeltaConvergesTo_of_isBounded`)**: equivalence between the
   limsup variational characterization of $\Delta$-convergence and Edelstein–Lim asymptotic-center
   $\Delta$-convergence on bounded sequences in uniformly convex real normed spaces, together with
   Lim's diagonal subsequence extraction theorem in uniformly convex real Banach spaces.

## Main declarations

- `Metric.minimalDisplacement`, `Metric.minimalDisplacement_def`,
  `Metric.minimalDisplacement_nonneg`, `Metric.minimalDisplacement_le`,
  `Metric.minimalDisplacement_empty`, `Metric.minimalDisplacement_singleton`
- `Metric.kohlbergNeyman_tendsto`, `Metric.minimalDisplacement_eq_zero_of_isBounded`,
  `Metric.tendsto_norm_iterate_sub_div_zero_of_minimalDisplacement_eq_zero`
- `NormedSpace.DeltaConvergesToLimsup`, `NormedSpace.deltaConvergesToLimsup_def`,
  `NormedSpace.deltaConvergesToLimsup_iff`, `NormedSpace.DeltaConvergesToLimsup.subseq`
- `NormedSpace.deltaConvergesToLimsup_iff_metricDeltaConvergesTo`,
  `NormedSpace.exists_subseq_deltaConvergesToLimsup_of_isBounded`,
  `NormedSpace.exists_subseq_metricDeltaConvergesTo_of_isBounded`
- Positive and sharpness witnesses on `ℝ` (`Metric.minimalDisplacement_add_one_Ici`,
  `Metric.kohlbergNeyman_tendsto_add_one_Ici`,
  `NormedSpace.exists_subseq_deltaConvergesToLimsup_neg_one_pow`).

## References

* Armando W. Gutiérrez, Olavi Nevanlinna, *Subinvariant metric functionals for nonexpansive
  mappings*, arXiv:2407.04234 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped Topology NNReal

namespace Metric

section MinimalDisplacement

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The minimal displacement of a map `T : E → E` on a subset `X : Set E`:
`inf_{x ∈ X} ‖x - T x‖` (defaulting to `0` when `X = ∅`). -/
noncomputable def minimalDisplacement (T : E → E) (X : Set E) : ℝ :=
  sInf ((fun x ↦ ‖x - T x‖) '' X)

/-- Definitional equality for `Metric.minimalDisplacement`. -/
theorem minimalDisplacement_def (T : E → E) (X : Set E) :
    minimalDisplacement T X = sInf ((fun x ↦ ‖x - T x‖) '' X) :=
  rfl

/-- The minimal displacement of any map on any set is nonnegative. -/
theorem minimalDisplacement_nonneg (T : E → E) (X : Set E) :
    0 ≤ minimalDisplacement T X := by
  rw [minimalDisplacement_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

/-- For every `x ∈ X`, `Metric.minimalDisplacement T X ≤ ‖x - T x‖`. -/
theorem minimalDisplacement_le (T : E → E) {X : Set E} {x : E} (hx : x ∈ X) :
    minimalDisplacement T X ≤ ‖x - T x‖ := by
  rw [minimalDisplacement_def]
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hx)
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

/-- Minimal displacement on the empty set defaults to `0`. -/
@[simp, grind =]
theorem minimalDisplacement_empty (T : E → E) :
    minimalDisplacement T (∅ : Set E) = 0 := by
  simp [minimalDisplacement_def]

/-- Minimal displacement on a singleton `{x}` equals `‖x - T x‖`. -/
@[simp, grind =]
theorem minimalDisplacement_singleton (T : E → E) (x : E) :
    minimalDisplacement T ({x} : Set E) = ‖x - T x‖ := by
  simp [minimalDisplacement_def]

private lemma norm_iterate_sub_iterate_le_on {X : Set E} {T : E → E} (hMaps : MapsTo T X X)
    (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) (n : ℕ) :
    ‖T^[n] x - T^[n] y‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hT _ (hMaps.iterate k hx) _ (hMaps.iterate k hy)).trans ih

private lemma norm_iterate_sub_self_le_on {X : Set E} {T : E → E} (hMaps : MapsTo T X X)
    (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖)
    {x : E} (hx : x ∈ X) (n : ℕ) :
    ‖T^[n] x - x‖ ≤ (n : ℝ) * ‖x - T x‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hstep : ‖T (T^[k] x) - T^[k] x‖ ≤ ‖x - T x‖ := by
        rw [← Function.iterate_succ_apply' T k x, Function.iterate_succ_apply T k x,
          norm_sub_rev x (T x)]
        exact norm_iterate_sub_iterate_le_on hMaps hT (hMaps hx) hx k
      calc ‖T (T^[k] x) - x‖ = ‖(T (T^[k] x) - T^[k] x) + (T^[k] x - x)‖ := by abel_nf
        _ ≤ ‖T (T^[k] x) - T^[k] x‖ + ‖T^[k] x - x‖ := norm_add_le _ _
        _ ≤ ‖x - T x‖ + (k : ℝ) * ‖x - T x‖ := add_le_add hstep ih
        _ = ((k + 1 : ℕ) : ℝ) * ‖x - T x‖ := by push_cast; ring

/-- Whenever a nonexpansive map `T : E → E` satisfies `T(X) ⊆ X` and `minimalDisplacement T X = 0`,
every orbit `T^[n] w` (`w ∈ X`) satisfies `‖T^[n] w - w‖ / n → 0`. -/
theorem tendsto_norm_iterate_sub_div_zero_of_minimalDisplacement_eq_zero
    {T : E → E} (hT : LipschitzWith 1 T) {X : Set E} (hMaps : MapsTo T X X)
    (hmin : minimalDisplacement T X = 0) {w : E} (hw : w ∈ X) :
    Tendsto (fun n : ℕ ↦ ‖T^[n] w - w‖ / (n : ℝ)) atTop (𝓝 0) := by
  have hT_on : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖ := fun x _ y _ ↦
    by simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x y
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : minimalDisplacement T X < ε / 2 := by rw [hmin]; exact half_pos hε
  obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ :=
    (csInf_lt_iff ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
      (⟨‖w - T w‖, w, hw, rfl⟩ : ((fun z ↦ ‖z - T z‖) '' X).Nonempty)).mp hlt
  have htail : Tendsto (fun n : ℕ ↦ (2 * ‖w - x‖) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right N 1).trans hn))
  have hbound : ‖T^[n] w - w‖ ≤ 2 * ‖w - x‖ + (n : ℝ) * ‖x - T x‖ := by
    calc ‖T^[n] w - w‖
        = ‖(T^[n] w - T^[n] x) + (T^[n] x - x) + (x - w)‖ := by abel_nf
      _ ≤ ‖(T^[n] w - T^[n] x) + (T^[n] x - x)‖ + ‖x - w‖ := norm_add_le _ _
      _ ≤ (‖T^[n] w - T^[n] x‖ + ‖T^[n] x - x‖) + ‖x - w‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖w - x‖ + (n : ℝ) * ‖x - T x‖) + ‖w - x‖ := by
          rw [norm_sub_rev x w]
          exact add_le_add (add_le_add (norm_iterate_sub_iterate_le_on hMaps hT_on hw hx n)
            (norm_iterate_sub_self_le_on hMaps hT_on hx n)) le_rfl
      _ = 2 * ‖w - x‖ + (n : ℝ) * ‖x - T x‖ := by ring
  have hdiv : ‖T^[n] w - w‖ / (n : ℝ) ≤ (2 * ‖w - x‖) / (n : ℝ) + ‖x - T x‖ := by
    rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne', mul_comm (‖x - T x‖) (n : ℝ)]
    exact hbound
  have hN_bound : (2 * ‖w - x‖) / (n : ℝ) < ε / 2 := by
    have h1 := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end MinimalDisplacement

section KohlbergNeyman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
private lemma exists_nonexpansive_extension_closure
    {X : Set E} {T : E → E} (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖)
    (hMaps : MapsTo T X X) :
    ∃ Tbar : closure X → closure X,
      LipschitzWith 1 Tbar ∧
      (∀ x (hx : x ∈ X), (Tbar ⟨x, subset_closure hx⟩ : E) = T x) ∧
      (∀ z : closure X, minimalDisplacement T X ≤ ‖(z : E) - (Tbar z : E)‖) := by
  let : CompleteSpace (closure X) := isClosed_closure.isComplete.completeSpace_coe
  let D : Set (closure X) := Subtype.val ⁻¹' X
  have hD : Dense D := by
    rw [dense_iff_closure_eq]
    ext ⟨z, hz⟩
    simp only [mem_univ, iff_true, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hxX, hzx⟩ := Metric.mem_closure_iff.1 hz ε hε
    exact ⟨⟨x, subset_closure hxX⟩, hxX, hzx⟩
  let f : D → closure X := fun x ↦ ⟨T x.val, subset_closure (hMaps x.property)⟩
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using
      hT x₁.val x₁.property x₂.val x₂.property
  have hf_uc : UniformContinuous f := hf_lip.uniformContinuous
  let Tbar : closure X → closure X := hD.extend f
  have hTbar_cont : Continuous Tbar := (hD.uniformContinuous_extend hf_uc).continuous
  have hTbar_eq : ∀ x (hx : x ∈ X),
      (Tbar ⟨x, subset_closure hx⟩ : E) = T x := fun x hx ↦
    congrArg Subtype.val (hD.extend_of_ind hf_uc ⟨⟨x, subset_closure hx⟩, hx⟩)
  have hseq_dense : ∀ u : closure X, ∃ s : ℕ → D,
      Tendsto (fun n ↦ (s n : closure X)) atTop (𝓝 u) := fun u ↦ by
    have hex : ∀ n : ℕ, ∃ d : D, dist (d : closure X) u < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨d, hd, hdu⟩ := Metric.mem_closure_iff.1 (hD u) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨d, hd⟩, by simpa only [dist_comm] using hdu⟩
    choose s hs using hex
    refine ⟨s, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hs n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
      hN.le
  have hTbar_lip : LipschitzWith 1 Tbar := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    obtain ⟨su, hsu⟩ := hseq_dense u
    obtain ⟨sv, hsv⟩ := hseq_dense v
    have hTu : Tendsto (fun n ↦ Tbar (su n : closure X)) atTop (𝓝 (Tbar u)) :=
      (hTbar_cont.tendsto u).comp hsu
    have hTv : Tendsto (fun n ↦ Tbar (sv n : closure X)) atTop (𝓝 (Tbar v)) :=
      (hTbar_cont.tendsto v).comp hsv
    have hle : ∀ n : ℕ,
        dist (Tbar (su n : closure X)) (Tbar (sv n : closure X)) ≤
          dist (su n : closure X) (sv n : closure X) := fun n ↦ by
      have hu_eq : Tbar (su n : closure X) = f (su n) := hD.extend_of_ind hf_uc (su n)
      have hv_eq : Tbar (sv n : closure X) = f (sv n) := hD.extend_of_ind hf_uc (sv n)
      rw [hu_eq, hv_eq]
      change dist (f (su n)) (f (sv n)) ≤ dist (su n) (sv n)
      simpa only [NNReal.coe_one, one_mul] using hf_lip.dist_le_mul (su n) (sv n)
    exact le_of_tendsto_of_tendsto (hTu.dist hTv) (hsu.dist hsv) (Eventually.of_forall hle)
  have hmin_le_Tbar : ∀ z : closure X, minimalDisplacement T X ≤ ‖(z : E) - (Tbar z : E)‖ :=
    fun z ↦ by
      obtain ⟨sz, hsz⟩ := hseq_dense z
      have hTz : Tendsto (fun n ↦ Tbar (sz n : closure X)) atTop (𝓝 (Tbar z)) :=
        (hTbar_cont.tendsto z).comp hsz
      have hnorm_lim :
          Tendsto (fun n ↦ ‖((sz n : closure X) : E) - (Tbar (sz n : closure X) : E)‖)
            atTop (𝓝 ‖(z : E) - (Tbar z : E)‖) :=
        ((continuous_subtypeVal.tendsto z).comp hsz |>.sub
          ((continuous_subtypeVal.tendsto (Tbar z)).comp hTz)).norm
      have hle : ∀ n : ℕ,
          minimalDisplacement T X ≤ ‖((sz n : closure X) : E) - (Tbar (sz n : closure X) : E)‖ :=
        fun n ↦ by
          rw [hTbar_eq (sz n).val (sz n).property]
          exact minimalDisplacement_le T (sz n).property
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hnorm_lim (Eventually.of_forall hle)
  exact ⟨Tbar, hTbar_lip, hTbar_eq, hmin_le_Tbar⟩

/-- **Kohlberg–Neyman Asymptotic Escape Rate Theorem (1981)**: if `X` is a nonempty convex subset
of a real Banach space `E` and `T : E → E` maps `X` into `X` nonexpansively on `X`, then for
every `y ∈ X`, `‖T^[n] y‖ / n → minimalDisplacement T X` as `n → ∞`. -/
theorem kohlbergNeyman_tendsto
    {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    {T : E → E} (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖) (hMaps : MapsTo T X X)
    {y : E} (hy : y ∈ X) :
    Tendsto (fun n : ℕ ↦ ‖T^[n] y‖ / (n : ℝ)) atTop (𝓝 (minimalDisplacement T X)) := by
  let : CompleteSpace (closure X) := isClosed_closure.isComplete.completeSpace_coe
  let : Nonempty (closure X) := ⟨⟨y, subset_closure hy⟩⟩
  obtain ⟨Tbar, hTbar_lip, hTbar_eq, hmin_le_Tbar⟩ :=
    exists_nonexpansive_extension_closure hT hMaps
  have hlower : ∀ m : ℕ, 0 < m →
      minimalDisplacement T X ≤ ‖T^[m] y‖ / (m : ℝ) + ‖y‖ / (m : ℝ) := by
    intro m hm_pos
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
    have hstep_t : ∀ t : ℝ, 0 < t →
        (t / (t + m)) * minimalDisplacement T X ≤
          ‖T^[m] y - y‖ / (m : ℝ) + ((m : ℝ) / (1 + t)) * ‖y - T y‖ := by
      intro t ht
      let r : ℝ := t / (1 + t)
      have hr_pos : 0 < r := div_pos ht (by positivity)
      have hr_lt : r < 1 := (div_lt_one (by positivity)).2 (lt_one_add t)
      let S_t : closure X → closure X := fun x ↦
        ⟨(1 / (1 + t)) • y + r • (Tbar x : E),
          hX_conv.closure (subset_closure hy) (Tbar x).property (by positivity) hr_pos.le
            (by dsimp [r]; field_simp)⟩
      let q : ℝ≥0 := ⟨r, hr_pos.le⟩
      have hContract : ContractingWith q S_t := by
        refine ⟨hr_lt, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsub : (S_t x₁ : E) - (S_t x₂ : E) = r • ((Tbar x₁ : E) - (Tbar x₂ : E)) := by
          dsimp [S_t]; rw [smul_sub]; abel
        rw [hsub, norm_smul_of_nonneg hr_pos.le]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
            hTbar_lip.dist_le_mul x₁ x₂)
          hr_pos.le
      let x_t : closure X := hContract.fixedPoint S_t
      have hxt_eq : (1 / (1 + t)) • y + r • (Tbar x_t : E) = (x_t : E) :=
        congrArg Subtype.val (hContract.fixedPoint_isFixedPt)
      have hxt_diff : (x_t : E) - y = t • ((Tbar x_t : E) - (x_t : E)) := by
        have h1 : (1 + t) • (x_t : E) = y + t • (Tbar x_t : E) := by
          calc (1 + t) • (x_t : E)
              = (1 + t) • ((1 / (1 + t)) • y + r • (Tbar x_t : E)) := by rw [← hxt_eq]
            _ = ((1 + t) * (1 / (1 + t))) • y + ((1 + t) * r) • (Tbar x_t : E) := by
                rw [smul_add, smul_smul, smul_smul]
            _ = y + t • (Tbar x_t : E) := by
                dsimp [r]
                rw [mul_one_div_cancel (by positivity), one_smul, mul_div_cancel₀ _ (by positivity)]
        rw [add_smul, one_smul] at h1
        calc (x_t : E) - y = (y + t • (Tbar x_t : E)) - t • (x_t : E) - y := by rw [← h1]; abel
          _ = t • ((Tbar x_t : E) - (x_t : E)) := by rw [smul_sub]; abel
      have hmin_xt : t * minimalDisplacement T X ≤ ‖(x_t : E) - y‖ := by
        rw [hxt_diff, norm_smul_of_nonneg ht.le, norm_sub_rev (Tbar x_t : E) (x_t : E)]
        exact mul_le_mul_of_nonneg_left (hmin_le_Tbar x_t) ht.le
      have hiter_xt : ∀ k : ℕ,
          ‖(x_t : E) - T^[k] y‖ ≤
            r ^ k * ‖(x_t : E) - y‖ + ((k : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
            have hsplit : (x_t : E) - T^[j + 1] y =
                (1 / (1 + t)) • (y - T^[j + 1] y) + r • ((Tbar x_t : E) - T^[j + 1] y) := by
              have h1 : (1 / (1 + t) + r) • T^[j + 1] y = T^[j + 1] y := by
                dsimp [r]
                rw [show (1 / (1 + t) + t / (1 + t)) = 1 by field_simp, one_smul]
              calc (x_t : E) - T^[j + 1] y
                  = ((1 / (1 + t)) • y + r • (Tbar x_t : E)) -
                      ((1 / (1 + t) + r) • T^[j + 1] y) := by rw [← hxt_eq, h1]
                _ = (1 / (1 + t)) • (y - T^[j + 1] y) +
                      r • ((Tbar x_t : E) - T^[j + 1] y) := by
                    rw [add_smul, smul_sub, smul_sub]; abel
            have hTbar_iter : ‖(Tbar x_t : E) - T^[j + 1] y‖ ≤ ‖(x_t : E) - T^[j] y‖ := by
              have hTy : (Tbar ⟨T^[j] y, subset_closure (hMaps.iterate j hy)⟩ : E) =
                  T^[j + 1] y := by
                rw [hTbar_eq _ (hMaps.iterate j hy), Function.iterate_succ_apply']
              rw [← hTy]
              simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
                hTbar_lip.dist_le_mul x_t ⟨T^[j] y, subset_closure (hMaps.iterate j hy)⟩
            have hy_iter : ‖y - T^[j + 1] y‖ ≤ ((j + 1 : ℕ) : ℝ) * ‖y - T y‖ := by
              rw [norm_sub_rev]
              exact norm_iterate_sub_self_le_on hMaps hT hy (j + 1)
            have hr_sq : r * (((j : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖) ≤
                ((j : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ :=
              mul_le_of_le_one_left (by positivity) hr_lt.le
            have hpoly : ((j + 1 : ℕ) : ℝ) + (j : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) j]
            calc ‖(x_t : E) - T^[j + 1] y‖
                ≤ ‖(1 / (1 + t)) • (y - T^[j + 1] y)‖ +
                    ‖r • ((Tbar x_t : E) - T^[j + 1] y)‖ := by
                    rw [hsplit]; exact norm_add_le _ _
              _ = (1 / (1 + t)) * ‖y - T^[j + 1] y‖ +
                    r * ‖(Tbar x_t : E) - T^[j + 1] y‖ := by
                    rw [norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg hr_pos.le]
              _ ≤ (1 / (1 + t)) * (((j + 1 : ℕ) : ℝ) * ‖y - T y‖) +
                    r * (r ^ j * ‖(x_t : E) - y‖ + ((j : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖) :=
                    add_le_add (mul_le_mul_of_nonneg_left hy_iter (by positivity))
                      (mul_le_mul_of_nonneg_left (hTbar_iter.trans ih) hr_pos.le)
              _ = r ^ (j + 1) * ‖(x_t : E) - y‖ +
                    ((1 / (1 + t)) * (((j + 1 : ℕ) : ℝ) * ‖y - T y‖) +
                      r * (((j : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖)) := by
                    rw [pow_succ']; ring
              _ ≤ r ^ (j + 1) * ‖(x_t : E) - y‖ +
                    ((1 / (1 + t)) * (((j + 1 : ℕ) : ℝ) * ‖y - T y‖) +
                      ((j : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖) := by linarith
              _ = r ^ (j + 1) * ‖(x_t : E) - y‖ +
                    ((((j + 1 : ℕ) : ℝ) + (j : ℝ) ^ 2) / (1 + t)) * ‖y - T y‖ := by ring
              _ ≤ r ^ (j + 1) * ‖(x_t : E) - y‖ +
                    (((j + 1 : ℕ) : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ := by
                    gcongr
      have htri_m : ‖(x_t : E) - y‖ - ‖T^[m] y - y‖ ≤ ‖(x_t : E) - T^[m] y‖ := by
        have h := norm_add_le ((x_t : E) - T^[m] y) (T^[m] y - y)
        rw [sub_add_sub_cancel] at h
        linarith
      have hbern : (m : ℝ) / (t + m) ≤ 1 - r ^ m := by
        have h1 : 1 + (m : ℝ) * (1 / t) ≤ (1 + 1 / t) ^ m :=
          one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / t by positivity]) m
        have h2 : (t + m) / t ≤ (1 / r) ^ m := by
          have hr_inv : 1 / r = 1 + 1 / t := by dsimp [r]; field_simp; ring
          have htm : (t + m) / t = 1 + (m : ℝ) * (1 / t) := by field_simp
          rw [hr_inv, htm]
          exact h1
        have hr_pow : r ^ m ≤ t / (t + m) := by
          have hpos1 : 0 < (t + m) / t := by positivity
          have hinv := inv_anti₀ hpos1 h2
          rwa [inv_div, one_div, inv_pow, inv_inv] at hinv
        calc (m : ℝ) / (t + m) = 1 - t / (t + m) := by field_simp; ring
          _ ≤ 1 - r ^ m := sub_le_sub_left hr_pow 1
      have hm_bound :
          (m : ℝ) / (t + m) * ‖(x_t : E) - y‖ ≤
            ‖T^[m] y - y‖ + ((m : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ := by
        calc (m : ℝ) / (t + m) * ‖(x_t : E) - y‖
            ≤ (1 - r ^ m) * ‖(x_t : E) - y‖ :=
              mul_le_mul_of_nonneg_right hbern (norm_nonneg _)
          _ = ‖(x_t : E) - y‖ - r ^ m * ‖(x_t : E) - y‖ := by ring
          _ ≤ ‖T^[m] y - y‖ + ((m : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ := by
              linarith [hiter_xt m]
      have hcombine :
          (m : ℝ) * ((t / (t + m)) * minimalDisplacement T X) ≤
            ‖T^[m] y - y‖ + ((m : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ := by
        calc (m : ℝ) * ((t / (t + m)) * minimalDisplacement T X)
            = (m : ℝ) / (t + m) * (t * minimalDisplacement T X) := by ring
          _ ≤ (m : ℝ) / (t + m) * ‖(x_t : E) - y‖ :=
              mul_le_mul_of_nonneg_left hmin_xt (by positivity)
          _ ≤ ‖T^[m] y - y‖ + ((m : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖ := hm_bound
      have hdiv_eq :
          ‖T^[m] y - y‖ / (m : ℝ) + ((m : ℝ) / (1 + t)) * ‖y - T y‖ =
            (‖T^[m] y - y‖ + ((m : ℝ) ^ 2 / (1 + t)) * ‖y - T y‖) / (m : ℝ) := by
        field_simp
      rw [hdiv_eq, le_div_iff₀ hm_real]
      linarith
    have hlim_lhs :
        Tendsto (fun t : ℝ ↦ (t / (t + m)) * minimalDisplacement T X)
          atTop (𝓝 (minimalDisplacement T X)) := by
      have hratio : Tendsto (fun t : ℝ ↦ t / (t + m)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun t : ℝ ↦ 1 + (m : ℝ) / t) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        have hrec := hinv.inv₀ (by norm_num)
        simp only [add_zero, inv_one] at hrec
        refine hrec.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp
      simpa only [one_mul] using hratio.mul_const (minimalDisplacement T X)
    have hlim_rhs :
        Tendsto (fun t : ℝ ↦ ‖T^[m] y - y‖ / (m : ℝ) + ((m : ℝ) / (1 + t)) * ‖y - T y‖)
          atTop (𝓝 (‖T^[m] y - y‖ / (m : ℝ))) := by
      have h1 : Tendsto (fun t : ℝ ↦ (m : ℝ) / (1 + t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (h1.mul_const ‖y - T y‖)
    have hle_diff : minimalDisplacement T X ≤ ‖T^[m] y - y‖ / (m : ℝ) :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ((eventually_gt_atTop (0 : ℝ)).mono hstep_t)
    calc minimalDisplacement T X ≤ ‖T^[m] y - y‖ / (m : ℝ) := hle_diff
      _ ≤ (‖T^[m] y‖ + ‖y‖) / (m : ℝ) :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) hm_real.le
      _ = ‖T^[m] y‖ / (m : ℝ) + ‖y‖ / (m : ℝ) := add_div _ _ _
  -- Combine with the elementary triangle-inequality upper bound.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ :=
    (csInf_lt_iff ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
      (hX_ne.image fun z ↦ ‖z - T z‖)).mp
      (by linarith : minimalDisplacement T X < minimalDisplacement T X + ε / 2)
  have htail₁ : Tendsto (fun n : ℕ ↦ (‖y - x‖ + ‖x‖) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htail₂ : Tendsto (fun n : ℕ ↦ ‖y‖ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail₁ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail₂ ε hε
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hup_norm : ‖T^[n] y‖ ≤ ‖y - x‖ + (n : ℝ) * ‖x - T x‖ + ‖x‖ := by
    calc ‖T^[n] y‖ = ‖(T^[n] y - T^[n] x) + (T^[n] x - x) + x‖ := by abel_nf
      _ ≤ ‖(T^[n] y - T^[n] x) + (T^[n] x - x)‖ + ‖x‖ := norm_add_le _ _
      _ ≤ (‖T^[n] y - T^[n] x‖ + ‖T^[n] x - x‖) + ‖x‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖y - x‖ + (n : ℝ) * ‖x - T x‖ + ‖x‖ := by
          linarith [norm_iterate_sub_iterate_le_on hMaps hT hy hx n,
            norm_iterate_sub_self_le_on hMaps hT hx n]
  have hup_div : ‖T^[n] y‖ / (n : ℝ) ≤ ‖x - T x‖ + (‖y - x‖ + ‖x‖) / (n : ℝ) := by
    rw [div_le_iff₀ hn_real, add_mul, div_mul_cancel₀ _ hn_real.ne', mul_comm (‖x - T x‖) (n : ℝ)]
    linarith
  have h1 : (‖y - x‖ + ‖x‖) / (n : ℝ) < ε / 2 := by
    have h := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have h2 : ‖y‖ / (n : ℝ) < ε := by
    have h := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hlow := hlower n hn_pos
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- If `X` is a nonempty bounded convex subset of a real Banach space `E` and `T : E → E` maps
`X` into `X` nonexpansively on `X`, then `minimalDisplacement T X = 0`. -/
theorem minimalDisplacement_eq_zero_of_isBounded
    {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_bdd : IsBounded X)
    {T : E → E} (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖) (hMaps : MapsTo T X X) :
    minimalDisplacement T X = 0 := by
  obtain ⟨y, hy⟩ := hX_ne
  have hlim := kohlbergNeyman_tendsto ⟨y, hy⟩ hX_conv hT hMaps hy
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hX_bdd
  have hzero : Tendsto (fun n : ℕ ↦ ‖T^[n] y‖ / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := max R 0)).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · exact Eventually.of_forall fun n ↦ by positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hyn : ‖T^[n] y‖ ≤ max R 0 :=
        (hR (T^[n] y) (hMaps.iterate n hy)).trans (le_max_left R 0)
      exact div_le_div_of_nonneg_right hyn hn_pos.le
  exact tendsto_nhds_unique hlim hzero

end KohlbergNeyman

end Metric

namespace NormedSpace

section DeltaLimsup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Solimini–Tintarev limsup characterization of $\Delta$-convergence in a seminormed group:
`(a n)` $\Delta$-converges to `xbar` in the limsup sense if
`limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop ≤ 0` for every `x : E`. -/
def DeltaConvergesToLimsup (a : ℕ → E) (xbar : E) : Prop :=
  ∀ x : E, limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop ≤ 0

/-- Definitional equality for `NormedSpace.DeltaConvergesToLimsup`. -/
theorem deltaConvergesToLimsup_def (a : ℕ → E) (xbar : E) :
    DeltaConvergesToLimsup a xbar =
      (∀ x : E, limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop ≤ 0) :=
  rfl

/-- Logical characterization of `NormedSpace.DeltaConvergesToLimsup`. -/
@[simp, grind =]
theorem deltaConvergesToLimsup_iff {a : ℕ → E} {xbar : E} :
    DeltaConvergesToLimsup a xbar ↔
      ∀ x : E, limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop ≤ 0 :=
  Iff.rfl

private lemma isBoundedUnder_norm_sub {a : ℕ → E} (hbdd : IsBounded (range a)) (x : E) :
    atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ‖a n - x‖) := by
  simpa only [dist_eq_norm, norm_sub_rev] using Metric.isBoundedUnder_dist_of_isBounded hbdd x

private lemma isCoboundedUnder_norm_sub (a : ℕ → E) (x : E) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ ‖a n - x‖) := by
  refine ⟨0, fun b hb ↦ ?_⟩
  rw [eventually_map] at hb
  obtain ⟨n, hn⟩ := hb.exists
  exact (norm_nonneg (a n - x)).trans hn

private lemma isBoundedUnder_norm_sub_diff (a : ℕ → E) (xbar x : E) :
    atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) := by
  refine ⟨‖xbar - x‖, eventually_map.2 (Eventually.of_forall fun n ↦ ?_)⟩
  calc ‖a n - xbar‖ - ‖a n - x‖
      ≤ ‖(a n - xbar) - (a n - x)‖ := norm_sub_norm_le _ _
    _ = ‖x - xbar‖ := by rw [sub_sub_sub_cancel_left]
    _ = ‖xbar - x‖ := norm_sub_rev _ _

private lemma isCoboundedUnder_norm_sub_diff (a : ℕ → E) (xbar x : E) :
    atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) := by
  refine ⟨-‖xbar - x‖, fun b hb ↦ ?_⟩
  rw [eventually_map] at hb
  obtain ⟨n, hn⟩ := hb.exists
  have hle : -‖xbar - x‖ ≤ ‖a n - xbar‖ - ‖a n - x‖ := by
    have h1 : ‖a n - x‖ - ‖a n - xbar‖ ≤ ‖xbar - x‖ := by
      calc ‖a n - x‖ - ‖a n - xbar‖
          ≤ ‖(a n - x) - (a n - xbar)‖ := norm_sub_norm_le _ _
        _ = ‖xbar - x‖ := by rw [sub_sub_sub_cancel_left]
    linarith
  exact hle.trans hn

/-- Every strictly increasing subsequence of a `DeltaConvergesToLimsup`-convergent sequence
`DeltaConvergesToLimsup`-converges to the same limit. -/
theorem DeltaConvergesToLimsup.subseq {a : ℕ → E} {xbar : E} (h : DeltaConvergesToLimsup a xbar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    DeltaConvergesToLimsup (a ∘ φ) xbar := by
  intro x
  have hle : limsup (fun n ↦ ‖a (φ n) - xbar‖ - ‖a (φ n) - x‖) atTop ≤
      limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine csInf_le_csInf ?_ ?_ fun b hb ↦ hφ.tendsto_atTop.eventually hb
    · obtain ⟨c, hc⟩ := isCoboundedUnder_norm_sub_diff (a ∘ φ) xbar x
      exact ⟨c, hc⟩
    · obtain ⟨B, hB⟩ := isBoundedUnder_norm_sub_diff a xbar x
      exact ⟨B, hB⟩
  exact hle.trans (h x)

private lemma limsup_norm_sub_sq_eq {b : ℕ → E} (hbdd : IsBounded (range b)) (y : E) :
    limsup (fun n ↦ ‖b n - y‖ ^ 2) atTop = (limsup (fun n ↦ ‖b n - y‖) atTop) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (max t 0) ^ 2
  have hg_mono : Monotone g := fun u v huv ↦
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max huv le_rfl) 2
  have hg_cont : Continuous g := (continuous_id.max continuous_const).pow 2
  have hmap := hg_mono.map_limsup_of_continuousAt (fun n ↦ ‖b n - y‖)
    hg_cont.continuousAt (isBoundedUnder_norm_sub hbdd y) (isCoboundedUnder_norm_sub b y)
  have hnonneg : 0 ≤ limsup (fun n ↦ ‖b n - y‖) atTop := by
    simpa only [dist_eq_norm, norm_sub_rev] using Metric.limsup_dist_nonneg b y
  have hcomp : g ∘ (fun n ↦ ‖b n - y‖) = fun n ↦ ‖b n - y‖ ^ 2 := by
    ext n
    simp only [Function.comp_apply, g, max_eq_left (norm_nonneg (b n - y))]
  rw [hcomp] at hmap
  simpa only [g, max_eq_left hnonneg] using hmap.symm

end DeltaLimsup

section UniformConvexDelta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

private lemma asympCenter_subsingleton_of_uniformConvex
    {b : ℕ → E} (hbdd : IsBounded (range b)) :
    (Metric.asympCenter Set.univ b).Subsingleton := by
  intro xbar hxbar y hy
  rw [Metric.mem_asympCenter_iff] at hxbar hy
  set r : ℝ := Metric.asympRadius Set.univ b
  have hr_nonneg : 0 ≤ r := Metric.asympRadius_nonneg Set.univ b
  have hxbar_lim : limsup (fun n ↦ ‖b n - xbar‖) atTop = r := by
    simpa only [dist_eq_norm, norm_sub_rev] using hxbar.2
  have hy_lim : limsup (fun n ↦ ‖b n - y‖) atTop = r := by
    simpa only [dist_eq_norm, norm_sub_rev] using hy.2
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  set R : ℝ := max M 0 + ‖xbar‖ + ‖y‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨g, _, hg_mono, _, hg0, hxu⟩ :=
    UniformConvexSpace.exists_convex_strictMono_rpow (E := E) (p := 2) (r := R) one_lt_two hR_pos
  set m : E := (1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • y
  have hm_le_r : r ≤ limsup (fun n ↦ ‖b n - m‖) atTop := by
    simpa only [dist_eq_norm, norm_sub_rev] using Metric.asympRadius_le_limsup (x := b) (mem_univ m)
  have hpw : ∀ n : ℕ,
      ‖b n - m‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖b n - xbar‖ ^ 2 + (1 / 2 : ℝ) * ‖b n - y‖ ^ 2 -
          (1 / 4 : ℝ) * g ‖y - xbar‖ := fun n ↦ by
    have hbn : ‖b n‖ ≤ max M 0 := (hM (b n) (mem_range_self n)).trans (le_max_left M 0)
    have hs_mem : b n - xbar ∈ Metric.closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff]
      calc ‖b n - xbar‖ ≤ ‖b n‖ + ‖xbar‖ := norm_sub_le _ _
        _ ≤ R := by dsimp [R]; linarith [norm_nonneg y]
    have ht_mem : b n - y ∈ Metric.closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff]
      calc ‖b n - y‖ ≤ ‖b n‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ R := by dsimp [R]; linarith [norm_nonneg xbar]
    have hcombo : (1 / 2 : ℝ) • (b n - xbar) + (1 - 1 / 2 : ℝ) • (b n - y) = b n - m := by
      dsimp [m]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add]
      have hsub : (b n - xbar) + (b n - y) = (2 : ℝ) • b n - (xbar + y) := by
        rw [two_smul]; abel
      rw [hsub, smul_sub, smul_smul, smul_add]
      norm_num
    have hdiff : (b n - xbar) - (b n - y) = y - xbar := by abel
    have hineq := hxu hs_mem ht_mem (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    rw [hcombo, hdiff, Real.rpow_two, Real.rpow_two, Real.rpow_two,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hineq
    have hw : xuWeight 2 (1 / 2) = 1 / 4 := by
      rw [xuWeight_def]
      norm_num
    rwa [hw] at hineq
  have hbu_sq : ∀ z : E, atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ‖b n - z‖ ^ 2) := fun z ↦ by
    obtain ⟨B, hB⟩ := isBoundedUnder_norm_sub hbdd z
    rw [eventually_map] at hB
    exact ⟨(max B 0) ^ 2, eventually_map.2 (hB.mono fun n hn ↦
      pow_le_pow_left₀ (norm_nonneg _) (hn.trans (le_max_left B 0)) 2)⟩
  have hcu_sq : ∀ z : E, atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ ‖b n - z‖ ^ 2) := fun z ↦
    ⟨0, fun c hc ↦ by
      rw [eventually_map] at hc; obtain ⟨n, hn⟩ := hc.exists; exact (sq_nonneg _).trans hn⟩
  let u₁ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * ‖b n - xbar‖ ^ 2
  let u₂ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * ‖b n - y‖ ^ 2
  let d : ℝ := (1 / 4 : ℝ) * g ‖y - xbar‖
  have hbu₁ : atTop.IsBoundedUnder (· ≤ ·) u₁ := by
    obtain ⟨B, hB⟩ := hbu_sq xbar
    rw [eventually_map] at hB
    exact ⟨(1 / 2 : ℝ) * B, eventually_map.2 (hB.mono fun n hn ↦ by dsimp [u₁]; linarith)⟩
  have hbu₂ : atTop.IsBoundedUnder (· ≤ ·) u₂ := by
    obtain ⟨B, hB⟩ := hbu_sq y
    rw [eventually_map] at hB
    exact ⟨(1 / 2 : ℝ) * B, eventually_map.2 (hB.mono fun n hn ↦ by dsimp [u₂]; linarith)⟩
  have hbu₁_ge : atTop.IsBoundedUnder (· ≥ ·) u₁ :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun n ↦ by dsimp [u₁]; positivity)⟩
  have hcu₂ : atTop.IsCoboundedUnder (· ≤ ·) u₂ :=
    ⟨0, fun c hc ↦ by
      rw [eventually_map] at hc; obtain ⟨n, hn⟩ := hc.exists
      exact (by dsimp [u₂]; positivity : (0 : ℝ) ≤ u₂ n).trans hn⟩
  have hbu_sum : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ u₁ n + u₂ n) := by
    obtain ⟨B₁, hB₁⟩ := hbu₁
    obtain ⟨B₂, hB₂⟩ := hbu₂
    rw [eventually_map] at hB₁ hB₂
    exact ⟨B₁ + B₂, eventually_map.2 ((hB₁.and hB₂).mono fun n ⟨h1, h2⟩ ↦ add_le_add h1 h2)⟩
  have hcu_sum : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ u₁ n + u₂ n) :=
    ⟨0, fun c hc ↦ by
      rw [eventually_map] at hc; obtain ⟨n, hn⟩ := hc.exists
      exact (by dsimp [u₁, u₂]; positivity : (0 : ℝ) ≤ u₁ n + u₂ n).trans hn⟩
  have hbu_rhs : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ u₁ n + u₂ n + (-d)) := by
    obtain ⟨B, hB⟩ := hbu_sum
    rw [eventually_map] at hB
    exact ⟨B + (-d), eventually_map.2 (hB.mono fun n hn ↦ by linarith)⟩
  have hm_limsup :
      limsup (fun n ↦ ‖b n - m‖ ^ 2) atTop ≤ limsup (fun n ↦ u₁ n + u₂ n + (-d)) atTop := by
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_) (hcu_sq m) hbu_rhs
    dsimp [u₁, u₂, d]
    simpa only [sub_eq_add_neg] using hpw n
  have hrhs_shift :
      limsup (fun n ↦ u₁ n + u₂ n + (-d)) atTop =
        limsup (fun n ↦ u₁ n + u₂ n) atTop + (-d) :=
    limsup_add_const atTop (fun n ↦ u₁ n + u₂ n) (-d) hbu_sum hcu_sum
  have hrhs_add :
      limsup (fun n ↦ u₁ n + u₂ n) atTop ≤ limsup u₁ atTop + limsup u₂ atTop :=
    limsup_add_le hbu₁_ge hbu₁ hcu₂ hbu₂
  have hhalf_mono : Monotone (fun t : ℝ ↦ (1 / 2 : ℝ) * t) := fun a₁ a₂ h ↦ by linarith
  have hhalf_cont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t) := continuous_const.mul continuous_id
  have hu₁_eq : limsup u₁ atTop = (1 / 2 : ℝ) * limsup (fun n ↦ ‖b n - xbar‖ ^ 2) atTop :=
    (hhalf_mono.map_limsup_of_continuousAt _ hhalf_cont.continuousAt
      (hbu_sq xbar) (hcu_sq xbar)).symm
  have hu₂_eq : limsup u₂ atTop = (1 / 2 : ℝ) * limsup (fun n ↦ ‖b n - y‖ ^ 2) atTop :=
    (hhalf_mono.map_limsup_of_continuousAt _ hhalf_cont.continuousAt
      (hbu_sq y) (hcu_sq y)).symm
  have hm_sq : r ^ 2 ≤ limsup (fun n ↦ ‖b n - m‖ ^ 2) atTop := by
    rw [limsup_norm_sub_sq_eq hbdd m]
    exact pow_le_pow_left₀ hr_nonneg hm_le_r 2
  rw [limsup_norm_sub_sq_eq hbdd xbar, hxbar_lim] at hu₁_eq
  rw [limsup_norm_sub_sq_eq hbdd y, hy_lim] at hu₂_eq
  have hg_le : g ‖y - xbar‖ ≤ 0 := by
    dsimp [d] at hrhs_shift
    linarith
  by_contra hne
  have hpos : 0 < ‖y - xbar‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hlt : g 0 < g ‖y - xbar‖ := hg_mono (by simp) (norm_nonneg _) hpos
  linarith [hg0]

/-- Equivalence between Solimini–Tintarev limsup $\Delta$-convergence and Edelstein–Lim
asymptotic-center $\Delta$-convergence on bounded sequences in uniformly convex spaces. -/
theorem deltaConvergesToLimsup_iff_metricDeltaConvergesTo
    {a : ℕ → E} (hbdd : IsBounded (range a)) (xbar : E) :
    DeltaConvergesToLimsup a xbar ↔ Metric.DeltaConvergesTo Set.univ a xbar := by
  constructor
  · intro h
    refine ⟨mem_univ xbar, fun φ hφ ↦ ?_⟩
    set b : ℕ → E := a ∘ φ
    have hbdd_b : IsBounded (range b) := hbdd.subset (range_comp_subset_range φ a)
    have hb : DeltaConvergesToLimsup b xbar := h.subseq hφ
    have hmin_le : ∀ x : E,
        limsup (fun n ↦ dist xbar (b n)) atTop ≤ limsup (fun n ↦ dist x (b n)) atTop := by
      intro x
      have hadd := limsup_add_le
        (f := atTop)
        (u := fun n ↦ ‖b n - xbar‖ - ‖b n - x‖)
        (v := fun n ↦ ‖b n - x‖)
        ⟨-‖xbar - x‖, eventually_map.2 (Eventually.of_forall fun n ↦ by
          have h1 : ‖b n - x‖ - ‖b n - xbar‖ ≤ ‖xbar - x‖ := by
            calc ‖b n - x‖ - ‖b n - xbar‖
                ≤ ‖(b n - x) - (b n - xbar)‖ := norm_sub_norm_le _ _
              _ = ‖xbar - x‖ := by congr 1; abel
          linarith)⟩
        (isBoundedUnder_norm_sub_diff b xbar x)
        (isCoboundedUnder_norm_sub b x)
        (isBoundedUnder_norm_sub hbdd_b x)
      have hcongr : (fun n ↦ (‖b n - xbar‖ - ‖b n - x‖) + ‖b n - x‖) =
          fun n ↦ dist xbar (b n) := by
        ext n
        simp only [sub_add_cancel, dist_eq_norm, norm_sub_rev]
      change limsup (fun n ↦ (‖b n - xbar‖ - ‖b n - x‖) + ‖b n - x‖) atTop ≤
        limsup (fun n ↦ ‖b n - xbar‖ - ‖b n - x‖) atTop +
          limsup (fun n ↦ ‖b n - x‖) atTop at hadd
      rw [hcongr] at hadd
      have hx_eq : limsup (fun n ↦ ‖b n - x‖) atTop = limsup (fun n ↦ dist x (b n)) atTop := by
        simp only [dist_eq_norm, norm_sub_rev]
      linarith [hb x]
    have hrad : limsup (fun n ↦ dist xbar (b n)) atTop = Metric.asympRadius Set.univ b := by
      refine le_antisymm ?_ (Metric.asympRadius_le_limsup (mem_univ xbar))
      rw [Metric.asympRadius_def]
      refine le_csInf ((univ_nonempty).image _) ?_
      rintro _ ⟨x, _, rfl⟩
      exact hmin_le x
    exact (asympCenter_subsingleton_of_uniformConvex hbdd_b).eq_singleton_of_mem
      (Metric.mem_asympCenter_iff.2 ⟨mem_univ xbar, hrad⟩)
  · intro h x
    set L : ℝ := limsup (fun n ↦ ‖a n - xbar‖ - ‖a n - x‖) atTop
    obtain ⟨u, hu_lim, hu_top⟩ := exists_seq_tendsto_limsup
      (isCoboundedUnder_norm_sub_diff a xbar x) (isBoundedUnder_norm_sub_diff a xbar x)
    obtain ⟨φ, hφ_mono, hφ_comp⟩ := strictMono_subseq_of_tendsto_atTop hu_top
    have hL_lim : Tendsto (fun k ↦ ‖a (u (φ k)) - xbar‖ - ‖a (u (φ k)) - x‖) atTop (𝓝 L) :=
      hu_lim.comp hφ_mono.tendsto_atTop
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
    have hmem₁ : ∀ k : ℕ, ‖a (u (φ k)) - xbar‖ ∈ Icc (0 : ℝ) (max M 0 + ‖xbar‖) := fun k ↦
      ⟨norm_nonneg _, (norm_sub_le _ _).trans
        (add_le_add ((hM _ (mem_range_self _)).trans (le_max_left M 0)) le_rfl)⟩
    obtain ⟨L₁, -, ψ₁, hψ₁, hL₁⟩ := isCompact_Icc.isSeqCompact hmem₁
    have hmem₂ : ∀ j : ℕ, ‖a (u (φ (ψ₁ j))) - x‖ ∈ Icc (0 : ℝ) (max M 0 + ‖x‖) := fun j ↦
      ⟨norm_nonneg _, (norm_sub_le _ _).trans
        (add_le_add ((hM _ (mem_range_self _)).trans (le_max_left M 0)) le_rfl)⟩
    obtain ⟨L₂, -, ψ₂, hψ₂, hL₂⟩ := isCompact_Icc.isSeqCompact hmem₂
    let σ : ℕ → ℕ := fun j ↦ u (φ (ψ₁ (ψ₂ j)))
    have hσ_mono : StrictMono σ := (hφ_comp.comp hψ₁).comp hψ₂
    have hL₁' : Tendsto (fun j ↦ ‖a (σ j) - xbar‖) atTop (𝓝 L₁) :=
      hL₁.comp hψ₂.tendsto_atTop
    have hL₂' : Tendsto (fun j ↦ ‖a (σ j) - x‖) atTop (𝓝 L₂) := hL₂
    have hL_sub : Tendsto (fun j ↦ ‖a (σ j) - xbar‖ - ‖a (σ j) - x‖) atTop (𝓝 (L₁ - L₂)) :=
      hL₁'.sub hL₂'
    have hL_eq : L = L₁ - L₂ :=
      tendsto_nhds_unique (hL_lim.comp (StrictMono.comp hψ₁ hψ₂).tendsto_atTop) hL_sub
    have hcenter := h.2 σ hσ_mono
    have hxbar_mem : xbar ∈ Metric.asympCenter Set.univ (a ∘ σ) := by
      rw [hcenter]; exact mem_singleton xbar
    have hrad_eq : Metric.asympRadius Set.univ (a ∘ σ) = L₁ := by
      rw [← Metric.limsup_eq_asympRadius_of_mem_asympCenter hxbar_mem]
      change limsup (fun j ↦ dist xbar (a (σ j))) atTop = L₁
      simpa only [dist_eq_norm, norm_sub_rev] using hL₁'.limsup_eq
    have hrad_le : Metric.asympRadius Set.univ (a ∘ σ) ≤ L₂ := by
      have hle := Metric.asympRadius_le_limsup (x := a ∘ σ) (mem_univ x)
      have hlim2 : limsup (fun k ↦ dist x ((a ∘ σ) k)) atTop = L₂ := by
        change limsup (fun j ↦ dist x (a (σ j))) atTop = L₂
        simpa only [dist_eq_norm, norm_sub_rev] using hL₂'.limsup_eq
      rwa [hlim2] at hle
    linarith

end UniformConvexDelta

section LimHelpers

variable {E : Type*} [PseudoMetricSpace E]

private noncomputable def infSubseqRadius (x : ℕ → E) : ℝ :=
  sInf {r : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ r = Metric.asympRadius Set.univ (x ∘ ψ)}

private lemma exists_strictMono_asympRadius_lt (x : ℕ → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Metric.asympRadius Set.univ (x ∘ ψ) < infSubseqRadius x + ε := by
  have hne : {r : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      r = Metric.asympRadius Set.univ (x ∘ ψ)}.Nonempty :=
    ⟨Metric.asympRadius Set.univ x, id, strictMono_id, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      r = Metric.asympRadius Set.univ (x ∘ ψ)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨ψ, _, rfl⟩
    exact Metric.asympRadius_nonneg Set.univ (x ∘ ψ)
  obtain ⟨r, ⟨ψ, hψ, rfl⟩, hr⟩ := (csInf_lt_iff hbdd hne).mp (lt_add_of_pos_right _ hε)
  exact ⟨ψ, hψ, hr⟩

private lemma infSubseqRadius_le_asympRadius_subseq (x : ℕ → E) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    infSubseqRadius x ≤ Metric.asympRadius Set.univ (x ∘ ψ) := by
  refine csInf_le ⟨0, ?_⟩ ⟨ψ, hψ, rfl⟩
  rintro r ⟨ρ, _, rfl⟩
  exact Metric.asympRadius_nonneg Set.univ (x ∘ ρ)

private lemma asympRadius_nat_add (x : ℕ → E) (m : ℕ) :
    Metric.asympRadius Set.univ (fun j ↦ x (m + j)) = Metric.asympRadius Set.univ x := by
  have hlim : ∀ y : E,
      limsup (fun j ↦ dist y (x (m + j))) atTop = limsup (fun n ↦ dist y (x n)) atTop :=
    fun y ↦ by
      rw [Filter.limsup_eq, Filter.limsup_eq]
      congr 1
      ext a
      simp only [mem_ofPred_eq, eventually_atTop]
      constructor
      · rintro ⟨N, hN⟩
        refine ⟨m + N, fun n hn ↦ ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [add_assoc]
        exact hN (N + k) (Nat.le_add_right N k)
      · rintro ⟨N, hN⟩
        exact ⟨N, fun j hj ↦ hN (m + j) (by omega)⟩
  rw [Metric.asympRadius_def, Metric.asympRadius_def]
  simp only [hlim]

end LimHelpers

section LimCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [UniformConvexSpace E] [CompleteSpace E]

private lemma exists_unique_asympCenter_univ
    {b : ℕ → E} (hbdd : IsBounded (range b)) :
    ∃ xbar : E, Metric.asympCenter Set.univ b = {xbar} := by
  have hlim_eq : ∀ y : E,
      limsup (fun k ↦ dist y (b k)) atTop = asymptoticRadiusFun b y := fun y ↦ by
    rw [Filter.limsup_eq, asymptoticRadiusFun_def]
    congr 1
    ext R
    simp only [mem_ofPred_eq, eventually_atTop, mem_eventualNormBounds_iff, dist_eq_norm]
    constructor
    · rintro ⟨N, hN⟩
      have hN' : ∀ n ≥ N, ‖b n - y‖ ≤ R := fun n hn ↦ by
        rw [norm_sub_rev]
        exact hN n hn
      exact ⟨(norm_nonneg (b N - y)).trans (hN' N le_rfl), N, hN'⟩
    · rintro ⟨_, N, hN⟩
      exact ⟨N, fun n hn ↦ by rw [norm_sub_rev]; exact hN n hn⟩
  have hrad_eq : Metric.asympRadius Set.univ b = asymptoticRadiusOn Set.univ b := by
    rw [Metric.asympRadius_def, asymptoticRadiusOn_def]
    simp only [hlim_eq]
  obtain ⟨xbar, ⟨_, hxbar_rad⟩, _⟩ :=
    existsUnique_asymptoticCenter univ_nonempty isClosed_univ convex_univ hbdd
  refine ⟨xbar, (asympCenter_subsingleton_of_uniformConvex hbdd).eq_singleton_of_mem
    (Metric.mem_asympCenter_iff.2 ⟨mem_univ xbar, ?_⟩)⟩
  rw [hlim_eq xbar, hrad_eq, hxbar_rad]

/-- **Lim's 1977 $\Delta$-Convergence Compactness Theorem**: in a uniformly convex real Banach
space `E`, every bounded sequence `a : ℕ → E` admits a strictly increasing subsequence `φ : ℕ → ℕ`
and a vector `xbar : E` such that `Metric.DeltaConvergesTo Set.univ (a ∘ φ) xbar`. -/
theorem exists_subseq_metricDeltaConvergesTo_of_isBounded
    {a : ℕ → E} (hbdd : IsBounded (range a)) :
    ∃ (φ : ℕ → ℕ) (xbar : E), StrictMono φ ∧ Metric.DeltaConvergesTo Set.univ (a ∘ φ) xbar := by
  classical
  let nextSubseq : (ℕ → E) → ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun x n ↦
    ⟨Classical.choose (exists_strictMono_asympRadius_lt x
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))),
      (Classical.choose_spec (exists_strictMono_asympRadius_lt x
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).1⟩
  let σ : ℕ → (ℕ → ℕ) :=
    Nat.rec (nextSubseq a 0).val (fun n s ↦ s ∘ (nextSubseq (a ∘ s) (n + 1)).val)
  let τ : ℕ → (ℕ → ℕ) :=
    Nat.rec (nextSubseq a 0).val (fun n _ ↦ (nextSubseq (a ∘ σ n) (n + 1)).val)
  have hτ : ∀ n : ℕ, StrictMono (τ n) := fun n ↦ by
    cases n with
    | zero => exact (nextSubseq a 0).property
    | succ k => exact (nextSubseq (a ∘ σ k) (k + 1)).property
  have hσ_succ : ∀ n : ℕ, σ (n + 1) = σ n ∘ τ (n + 1) := fun _ ↦ rfl
  have hσ : ∀ n : ℕ, StrictMono (σ n) := fun n ↦ by
    induction n with
    | zero => exact hτ 0
    | succ k ih => rw [hσ_succ k]; exact StrictMono.comp ih (hτ (k + 1))
  have hσ_lt : ∀ k : ℕ,
      Metric.asympRadius Set.univ (a ∘ σ (k + 1)) <
        infSubseqRadius (a ∘ σ k) + 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k ↦
    (Classical.choose_spec (exists_strictMono_asympRadius_lt (a ∘ σ k)
      (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1)))).2
  let η : ℕ → ℕ → (ℕ → ℕ) := fun m ↦
    Nat.rec id (fun k f ↦ f ∘ τ (m + k + 1))
  have hη : ∀ m k : ℕ, StrictMono (η m k) := fun m k ↦ by
    induction k with
    | zero => exact strictMono_id
    | succ j ih => exact StrictMono.comp ih (hτ (m + j + 1))
  have hσ_add : ∀ m k : ℕ, σ (m + k) = σ m ∘ η m k := fun m k ↦ by
    induction k with
    | zero => rfl
    | succ j ih =>
        rw [show m + (j + 1) = (m + j) + 1 by omega, hσ_succ (m + j), ih]
        rfl
  let g : ℕ → ℕ → ℕ := fun m k ↦ η m k (m + k)
  have hg : ∀ m : ℕ, StrictMono (g m) := fun m ↦ by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp [g, η]
    rw [show m + (k + 1) = m + k + 1 by omega]
    apply hη m k
    have hle : m + k + 1 ≤ τ (m + k + 1) (m + k + 1) := (hτ (m + k + 1)).id_le (m + k + 1)
    omega
  let φ : ℕ → ℕ := fun m ↦ σ m m
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hle : m ≤ τ (m + 1) m := (hτ (m + 1)).id_le m
    have hlt : τ (m + 1) m < τ (m + 1) (m + 1) := hτ (m + 1) (Nat.lt_succ_self m)
    calc φ m = σ m m := rfl
      _ ≤ σ m (τ (m + 1) m) := (hσ m).monotone hle
      _ < σ m (τ (m + 1) (m + 1)) := hσ m hlt
      _ = φ (m + 1) := rfl
  let d : ℕ → E := a ∘ φ
  have hbdd_d : IsBounded (range d) := hbdd.subset (range_comp_subset_range φ a)
  have hd_add : ∀ m : ℕ, (fun k ↦ d (m + k)) = (a ∘ σ m) ∘ g m := fun m ↦ by
    ext k
    dsimp [d, φ, g]
    rw [hσ_add m k]
    rfl
  have hrad_subseq : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Metric.asympRadius Set.univ (d ∘ ψ) = Metric.asympRadius Set.univ d := by
    intro ψ hψ
    refine le_antisymm (Metric.asympRadius_subseq_le univ_nonempty hbdd_d hψ) ?_
    have hbound_k : ∀ k : ℕ,
        Metric.asympRadius Set.univ d ≤
          Metric.asympRadius Set.univ (d ∘ ψ) + 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
      let α : ℕ → ℕ := fun j ↦ ψ (k + j) - k
      have hα_add : ∀ j : ℕ, k + α j = ψ (k + j) := fun j ↦
        Nat.add_sub_cancel' ((hψ.id_le k).trans (hψ.monotone (Nat.le_add_right k j)))
      have hα : StrictMono α := fun j₁ j₂ hj ↦ by
        have hle1 : k ≤ ψ (k + j₁) := (hψ.id_le k).trans (hψ.monotone (Nat.le_add_right k j₁))
        have hlt12 : ψ (k + j₁) < ψ (k + j₂) := hψ (Nat.add_lt_add_left hj k)
        dsimp [α]
        omega
      have hcomp_eq : (fun j ↦ (d ∘ ψ) (k + j)) = (a ∘ σ k) ∘ (g k ∘ α) := by
        ext j
        calc (d ∘ ψ) (k + j) = d (ψ (k + j)) := rfl
          _ = d (k + α j) := by rw [hα_add j]
          _ = (a ∘ σ k) (g k (α j)) := congr_fun (hd_add k) (α j)
      have hbdd_σk1 : IsBounded (range (a ∘ σ (k + 1))) :=
        hbdd.subset (range_comp_subset_range (σ (k + 1)) a)
      have h1 : Metric.asympRadius Set.univ d ≤ Metric.asympRadius Set.univ (a ∘ σ (k + 1)) := by
        rw [← asympRadius_nat_add d (k + 1), hd_add (k + 1)]
        exact Metric.asympRadius_subseq_le univ_nonempty hbdd_σk1 (hg (k + 1))
      have h2 : infSubseqRadius (a ∘ σ k) ≤ Metric.asympRadius Set.univ (d ∘ ψ) := by
        calc infSubseqRadius (a ∘ σ k)
            ≤ Metric.asympRadius Set.univ ((a ∘ σ k) ∘ (g k ∘ α)) :=
              infSubseqRadius_le_asympRadius_subseq (a ∘ σ k) (StrictMono.comp (hg k) hα)
          _ = Metric.asympRadius Set.univ (fun j ↦ (d ∘ ψ) (k + j)) := by rw [← hcomp_eq]
          _ = Metric.asympRadius Set.univ (d ∘ ψ) := asympRadius_nat_add (d ∘ ψ) k
      linarith [hσ_lt k]
    have hlim_eps :
        Tendsto (fun k : ℕ ↦ Metric.asympRadius Set.univ (d ∘ ψ) + 1 / (((k + 1 : ℕ) : ℝ) + 1))
          atTop (𝓝 (Metric.asympRadius Set.univ (d ∘ ψ))) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_eps (Eventually.of_forall hbound_k)
  obtain ⟨xbar, hxbar⟩ := exists_unique_asympCenter_univ hbdd_d
  have hxbar_mem : xbar ∈ Metric.asympCenter Set.univ d := by
    rw [hxbar]; exact mem_singleton xbar
  refine ⟨φ, xbar, hφ, mem_univ xbar, fun ψ hψ ↦ ?_⟩
  have hbdd_dψ : IsBounded (range (d ∘ ψ)) := hbdd_d.subset (range_comp_subset_range ψ d)
  have hxbar_dψ : xbar ∈ Metric.asympCenter Set.univ (d ∘ ψ) := by
    refine ⟨mem_univ xbar, le_antisymm ?_ (Metric.asympRadius_le_limsup (mem_univ xbar))⟩
    calc limsup (fun j ↦ dist xbar (d (ψ j))) atTop
        ≤ limsup (fun n ↦ dist xbar (d n)) atTop := Metric.limsup_dist_subseq_le hbdd_d hψ xbar
      _ = Metric.asympRadius Set.univ d := Metric.limsup_eq_asympRadius_of_mem_asympCenter hxbar_mem
      _ = Metric.asympRadius Set.univ (d ∘ ψ) := (hrad_subseq ψ hψ).symm
  exact (asympCenter_subsingleton_of_uniformConvex hbdd_dψ).eq_singleton_of_mem hxbar_dψ

/-- **Lim's 1977 $\Delta$-Convergence Compactness Theorem (limsup formulation)**: in a uniformly
convex real Banach space `E`, every bounded sequence `a : ℕ → E` has a strictly increasing
subsequence `φ : ℕ → ℕ` and a vector `xbar : E` such that `DeltaConvergesToLimsup (a ∘ φ) xbar`. -/
theorem exists_subseq_deltaConvergesToLimsup_of_isBounded
    {a : ℕ → E} (hbdd : IsBounded (range a)) :
    ∃ (φ : ℕ → ℕ) (xbar : E), StrictMono φ ∧ DeltaConvergesToLimsup (a ∘ φ) xbar := by
  obtain ⟨φ, xbar, hφ, hdelta⟩ := exists_subseq_metricDeltaConvergesTo_of_isBounded hbdd
  have hbdd_sub : IsBounded (range (a ∘ φ)) := hbdd.subset (range_comp_subset_range φ a)
  exact ⟨φ, xbar, hφ, (deltaConvergesToLimsup_iff_metricDeltaConvergesTo hbdd_sub xbar).2 hdelta⟩

end LimCompactness

end NormedSpace

section Witnesses

/-- Positive and sharpness witness on `ℝ`: for `T x = x + 1` on the unbounded convex set
`Ici (0 : ℝ)`, `minimalDisplacement T (Ici 0) = 1` (showing boundedness of `X` cannot be dropped
in `Metric.minimalDisplacement_eq_zero_of_isBounded`). -/
theorem Metric.minimalDisplacement_add_one_Ici :
    Metric.minimalDisplacement (fun x : ℝ ↦ x + 1) (Ici (0 : ℝ)) = 1 := by
  have himg : (fun x : ℝ ↦ ‖x - (x + 1)‖) '' Ici (0 : ℝ) = {1} := by
    ext r
    simp only [mem_image, mem_Ici, mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      norm_num
    · rintro rfl
      exact ⟨0, le_rfl, by norm_num⟩
  rw [Metric.minimalDisplacement_def, himg, csInf_singleton]

/-- Positive witness for the Kohlberg–Neyman escape rate on `ℝ`: for `T x = x + 1` on `Ici 0`
starting at `0`, `‖T^[n] 0‖ / n → 1 = minimalDisplacement T (Ici 0)`. -/
theorem Metric.kohlbergNeyman_tendsto_add_one_Ici :
    Tendsto (fun n : ℕ ↦ ‖(fun x : ℝ ↦ x + 1)^[n] 0‖ / (n : ℝ)) atTop
      (𝓝 (Metric.minimalDisplacement (fun x : ℝ ↦ x + 1) (Ici (0 : ℝ)))) := by
  refine Metric.kohlbergNeyman_tendsto ⟨0, le_rfl⟩ (convex_Ici 0) ?_ ?_ le_rfl
  · intro x _ y _
    simp only [Real.norm_eq_abs]
    rw [show x + 1 - (y + 1) = x - y by ring]
  · intro x hx
    exact le_add_of_le_of_nonneg hx zero_le_one

/-- Positive witness for `NormedSpace.DeltaConvergesToLimsup`: the alternating sequence
`a n = (-1 : ℝ) ^ n` admits the even subsequence `φ k = 2 * k` which
`DeltaConvergesToLimsup`-converges to `1`. -/
theorem NormedSpace.exists_subseq_deltaConvergesToLimsup_neg_one_pow :
    ∃ (φ : ℕ → ℕ) (xbar : ℝ), StrictMono φ ∧
      NormedSpace.DeltaConvergesToLimsup ((fun n : ℕ ↦ (-1 : ℝ) ^ n) ∘ φ) xbar := by
  refine ⟨fun k ↦ 2 * k, 1, strictMono_mul_left_of_pos (by norm_num), fun x ↦ ?_⟩
  have hconst : (fun k : ℕ ↦ ‖(-1 : ℝ) ^ (2 * k) - 1‖ - ‖(-1 : ℝ) ^ (2 * k) - x‖) =
      fun _ : ℕ ↦ -|1 - x| := by
    ext k
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    simp only [hpow, sub_self, norm_zero, zero_sub, Real.norm_eq_abs]
  change limsup (fun k : ℕ ↦ ‖(-1 : ℝ) ^ (2 * k) - 1‖ - ‖(-1 : ℝ) ^ (2 * k) - x‖) atTop ≤ 0
  rw [hconst, limsup_const]
  exact neg_nonpos.2 (abs_nonneg _)

end Witnesses
