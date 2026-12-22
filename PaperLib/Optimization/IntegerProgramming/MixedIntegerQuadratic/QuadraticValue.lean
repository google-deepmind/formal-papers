module

public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.QuadraticAttainment

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Parametric MIQP Value Semicontinuity and Joint Continuity

Joint lower semicontinuity under constraint rationality alone and joint value-function continuity
on $\Gamma^*$-invariant domains for parametric mixed-integer quadratic programs (MIQPs):
$$\min_{y \in \mathbb{R}^\iota} \; y^\top Q y + c^\top y
\qquad \text{subject to} \qquad A y \le \eta,\quad y_i \in \mathbb{Z}\ \forall i \in S.$$

This module re-exports
`PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.QuadraticAttainment`
(integral-rational recession cone decomposition, coercive and trivial-recession attainment, and
Bank–Hansel global attainment under rational `Q` and `A`).

## Main declarations

- `PaperLib.Optimization.lowerSemicontinuousOn_mixedIntQuadVal_of_isRational`: Bank–Hansel joint
  lower semicontinuity of `mixedIntQuadVal` on `mixedIntQuadDom Q A S` under `IsRational A` alone
  (arbitrary real `Q`).
- `PaperLib.Optimization.upperSemicontinuousWithinAt_mixedIntQuadVal_projSupersetDom`: pointwise
  upper semicontinuity of `mixedIntQuadVal` within `mixedIntProjSupersetDom A S η₀` for arbitrary
  real `Q`, `A`, and any `S : Set ι`.
- `PaperLib.Optimization.IsTwoPointProjSupersetDom`,
  `PaperLib.Optimization.IsLocallyProjSupersetDom`,
  `PaperLib.Optimization.isTwoPointProjSupersetDom_empty`,
  `PaperLib.Optimization.isTwoPointProjSupersetDom_projEqDom`,
  `PaperLib.Optimization.isLocallyProjSupersetDom_iff_metric`,
  `PaperLib.Optimization.IsTwoPointProjSupersetDom.isLocallyProjSupersetDom`: Bank–Hansel
  $\Gamma^*$-invariance predicates and API.
- `PaperLib.Optimization.continuousOn_mixedIntQuadVal_of_isLocallyProjSupersetDom`,
  `PaperLib.Optimization.continuousOn_mixedIntQuadVal_of_isTwoPointProjSupersetDom`: Bank–Hansel
  joint continuity of `mixedIntQuadVal` under `IsRational A` alone (arbitrary real `Q`).
- `PaperLib.Optimization.not_continuousOn_mixedIntQuadVal_diagonal_sameCost_fin_two`,
  `PaperLib.Optimization.exists_projSupersetDom_separation_fin_two`: sharpness counterexample for
  same-cost $\Gamma^*$ invariance and `[Nontrivial]` separation witnesses on `Fin 2`.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Metric Set Topology
open scoped Matrix Pointwise

namespace PaperLib.Optimization

open _root_.Optimization
open PaperLib.Matrix

/-! ### Bank–Hansel Joint Lower Semicontinuity under Rational `A` Alone -/

section RationalConstraintLowerSemicontinuity

private lemma dotProduct_add_transpose_comm' {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (x y : ι → ℝ) : ((Q + Qᵀ) *ᵥ x) ⬝ᵥ y = x ⬝ᵥ ((Q + Qᵀ) *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_add, transpose_transpose, add_comm,
    dotProduct_comm]

private lemma dotProduct_add_transpose_eq_two_mul_symmHalf' {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ ((Q + Qᵀ) *ᵥ y) = 2 * (x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y)) := by
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

private lemma dotProduct_symmHalf_comm' {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (x y : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y) = y ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) := by
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← dotProduct_add_transpose_comm', dotProduct_comm]

private lemma abs_apply_le_norm' {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma abs_mulVec_apply_le' {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ) (i : κ)
    (v : ι → ℝ) : |(M *ᵥ v) i| ≤ (∑ j : ι, |M i j|) * ‖v‖ := by
  simp only [mulVec, dotProduct]
  calc |∑ j : ι, M i j * v j| ≤ ∑ j : ι, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_norm' v j) (abs_nonneg _)
    _ = (∑ j : ι, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma abs_dotProduct_mulVec_le' {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ (∑ i : ι, ∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ (M *ᵥ v)| ≤ ∑ i : ι, |u i * (M *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, (∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        calc |u i| * |(M *ᵥ v) i| ≤ ‖u‖ * ((∑ j : ι, |M i j|) * ‖v‖) :=
              mul_le_mul (abs_apply_le_norm' u i) (abs_mulVec_apply_le' M i v)
                (abs_nonneg _) (norm_nonneg _)
          _ = (∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := by ring
    _ = (∑ i : ι, ∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma abs_dotProduct_le_card_norm' {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : ι, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_apply_le_norm' u i) (abs_apply_le_norm' v i)
          (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private noncomputable def maxPieceNormSum' {ι : Type*} [Fintype ι]
    (L : List (Finset (ι → ℝ))) : ℝ :=
  L.foldr (fun Z acc ↦ max (∑ z ∈ Z, ‖z‖) acc) 0

private lemma maxPieceNormSum'_nonneg {ι : Type*} [Fintype ι] (L : List (Finset (ι → ℝ))) :
    0 ≤ maxPieceNormSum' L := by
  dsimp [maxPieceNormSum']; induction L with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma sum_norm_le_maxPieceNormSum' {ι : Type*} [Fintype ι] {L : List (Finset (ι → ℝ))}
    {Z : Finset (ι → ℝ)} (hZ : Z ∈ L) : ∑ z ∈ Z, ‖z‖ ≤ maxPieceNormSum' L := by
  dsimp [maxPieceNormSum']; induction L with
  | nil => exact (List.not_mem_nil hZ).elim
  | cons _ _ ih =>
    rcases List.mem_cons.mp hZ with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

private lemma exists_nat_mul_int_approx_on_finset {α : Type*} (s : Finset α) (w : α → ℝ)
    {N : ℕ} (hN : 0 < N) (K : ℕ) :
    ∃ (q : ℕ) (z : α → ℤ), K ≤ q ∧
      ∀ a ∈ s, |(z a : ℝ) - (q : ℝ) * w a| < 1 / (N : ℝ) := by
  classical
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let cell : Fin (N ^ s.card + 1) → ({a // a ∈ s} → Fin N) := fun m a ↦
    let v : ℝ := (N : ℝ) * Int.fract (((m.val * K : ℕ) : ℝ) * w a.val)
    have hfl_lt : ⌊v⌋ < (N : ℤ) := Int.floor_lt.mpr (by
      exact_mod_cast (mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_real).trans_eq (mul_one _))
    ⟨⌊v⌋.toNat, by omega⟩
  have hcard_lt : Fintype.card ({a // a ∈ s} → Fin N) < Fintype.card (Fin (N ^ s.card + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]; exact Nat.lt_succ_self _
  obtain ⟨m₁, m₂, hne, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard_lt
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : Fin (N ^ s.card + 1), i.val < j.val ∧ cell i = cell j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨m₁, m₂, hlt, hcell_eq⟩
    · exact ⟨m₂, m₁, hgt, hcell_eq.symm⟩
  let q : ℕ := (j.val - i.val) * K
  let z : α → ℤ := fun a ↦ ⌊((j.val * K : ℕ) : ℝ) * w a⌋ - ⌊((i.val * K : ℕ) : ℝ) * w a⌋
  refine ⟨q, z, le_mul_of_one_le_left (Nat.zero_le K) (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hij)),
    fun a ha ↦ ?_⟩
  set fi : ℝ := Int.fract (((i.val * K : ℕ) : ℝ) * w a)
  set fj : ℝ := Int.fract (((j.val * K : ℕ) : ℝ) * w a)
  have hfl_eq : ⌊(N : ℝ) * fi⌋ = ⌊(N : ℝ) * fj⌋ := by
    have hnat : ⌊(N : ℝ) * fi⌋.toNat = ⌊(N : ℝ) * fj⌋.toNat :=
      congr_arg Fin.val (congr_fun heq ⟨a, ha⟩)
    have h1 := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hN_real.le (Int.fract_nonneg
      (((i.val * K : ℕ) : ℝ) * w a))))
    have h2 := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hN_real.le (Int.fract_nonneg
      (((j.val * K : ℕ) : ℝ) * w a))))
    dsimp [fi, fj] at *; omega
  have habs_fr : |fi - fj| < 1 / (N : ℝ) := by
    rw [lt_div_iff₀ hN_real, mul_comm, ← abs_of_pos hN_real, ← abs_mul, abs_lt]
    exact ⟨by linarith [Int.floor_le ((N : ℝ) * fi), hfl_eq ▸ Int.lt_floor_add_one ((N : ℝ) * fj)],
      by linarith [Int.lt_floor_add_one ((N : ℝ) * fi), hfl_eq ▸ Int.floor_le ((N : ℝ) * fj)]⟩
  have hq_sub : (q : ℝ) * w a = ((j.val * K : ℕ) : ℝ) * w a - ((i.val * K : ℕ) : ℝ) * w a := by
    dsimp [q]; push_cast; rw [Nat.cast_sub hij.le]; ring
  have hdiff_eq : (z a : ℝ) - (q : ℝ) * w a = fi - fj := by
    dsimp [z]; rw [Int.cast_sub, hq_sub]
    linarith [Int.floor_add_fract (((i.val * K : ℕ) : ℝ) * w a),
      Int.floor_add_fract (((j.val * K : ℕ) : ℝ) * w a)]
  rwa [hdiff_eq]

private lemma quadGradVec_dot_nonneg_zero_ray_of_isRational {ι κ : Type*} [Fintype ι] [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {y : ι → ℝ} (hy : y ∈ mixedIntFeasibleSet A S η)
    {d : ι → ℝ} (hd : d ∈ A.halfspacePolyhedron 0) (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0) :
    0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ d := by
  classical
  cases nonempty_fintype κ
  have hcopos := copositive_halfspacePolyhedron_zero_of_mem_dom_of_isRational hA hdom
  obtain ⟨_, G, _, _, hG_int, _, hrec₀⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron
    hA.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec₀
  have hG_cone (u : ι → ℝ) (hu : u ∈ G) : u ∈ A.halfspacePolyhedron 0 :=
    hrec₀ ▸ PointedCone.subset_hull hu
  have hd_hull : d ∈ PointedCone.hull ℝ (G : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec₀]; exact hd
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hd_hull
  let w : (ι → ℝ) → ℝ := fun u ↦ if u ∈ G then (μ u : ℝ) else 0
  let Gpos : Finset (ι → ℝ) := G.filter fun u ↦ 0 < w u
  have hd_Gpos : d = ∑ u ∈ Gpos, w u • u := by
    have h1 : d = ∑ u ∈ G, w u • u := by
      rw [← show ∑ u ∈ G, (μ u : ℝ) • u = d by simpa only [← Nonneg.coe_smul] using hμ]
      exact Finset.sum_congr rfl fun u hu ↦ by simp [w, hu]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not G (fun u ↦ 0 < w u)]
    have hzero : ∑ u ∈ G.filter (fun u ↦ ¬ 0 < w u), w u • u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hnn : 0 ≤ w u := by simp [w, (Finset.mem_filter.mp hu).1, (μ u).val_nonneg]
        simp [le_antisymm (not_lt.mp (Finset.mem_filter.mp hu).2) hnn]
    rw [hzero, add_zero]
  by_cases hGpos_ne : Gpos.Nonempty
  · have hu_orth : ∀ u ∈ Gpos, u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = 0 := fun u hu ↦
      dotProduct_symmHalf_eq_zero_of_active_halfspace hcopos hd hdQ fun i hi0 ↦ by
        have hsum0 : ∑ v ∈ Gpos, w v * (A *ᵥ v) i = 0 := by
          have hmul : (A *ᵥ ∑ v ∈ Gpos, w v • v) i = ∑ v ∈ Gpos, w v * (A *ᵥ v) i := by
            simp [mulVec_sum, mulVec_smul]
          rw [← hmul, ← hd_Gpos]; exact hi0
        have hnonpos (v : ι → ℝ) (hv : v ∈ Gpos) : w v * (A *ᵥ v) i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Finset.mem_filter.mp hv).2.le
            (hG_cone v (Finset.mem_filter.mp hv).1 i)
        have hrest : ∑ v ∈ Gpos.erase u, w v * (A *ᵥ v) i ≤ 0 :=
          Finset.sum_nonpos fun v hv ↦ hnonpos v (Finset.mem_of_mem_erase hv)
        have hall0 : w u * (A *ᵥ u) i = 0 := le_antisymm (hnonpos u hu) (by
          linarith [Finset.add_sum_erase Gpos (fun v ↦ w v * (A *ᵥ v) i) hu])
        exact (mul_eq_zero.mp hall0).resolve_left (Finset.mem_filter.mp hu).2.ne'
    by_contra hneg; push Not at hneg
    set β : ℝ := mixedIntQuadGradVec Q c y ⬝ᵥ d; have hβ_pos : 0 < -β := neg_pos.mpr hneg
    obtain ⟨B, hB⟩ := hdom.2
    let wMin : ℝ := Gpos.inf' hGpos_ne w
    have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff hGpos_ne).mpr fun u hu ↦
      (Finset.mem_filter.mp hu).2
    let RG : ℝ := ∑ u ∈ Gpos, ‖u‖; let CQ : ℝ := ∑ i : ι, ∑ j : ι, |Q i j|
    let errBound : ℝ := (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c y‖ * RG + CQ * RG ^ 2 + 1
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / wMin) errBound)
    have hN_pos : 0 < N := Nat.cast_pos.mp
      ((div_pos zero_lt_one hwMin_pos).trans_le (le_max_left _ _) |>.trans hN)
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((mixedIntQuadObj Q c y - B + 2) / (-β)))
    have hK_pos : 0 < K := Nat.cast_pos.mp (zero_lt_one.trans ((le_max_left _ _).trans_lt hK))
    obtain ⟨q, z, hq_ge, hz_approx⟩ := exists_nat_mul_int_approx_on_finset Gpos w hN_pos K
    have hz_nn : ∀ u ∈ Gpos, 0 ≤ z u := fun u hu ↦ by
      have h1 : 1 / (N : ℝ) < wMin := (div_lt_iff₀ hN_real_pos).mpr
        (((div_lt_iff₀ hwMin_pos).mp ((le_max_left _ _).trans_lt hN)).trans_eq (mul_comm _ _))
      have hqw : wMin ≤ (q : ℝ) * w u :=
        (Finset.inf'_le w hu).trans_eq (one_mul _).symm |>.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.succ_le_of_lt hK_pos).trans hq_ge) (Finset.mem_filter.mp hu).2.le)
      exact (Int.cast_pos.mp (by linarith [(abs_lt.mp (hz_approx u hu)).1] : (0 : ℝ) < z u)).le
    let uVec : ι → ℝ := ∑ u ∈ Gpos, ((z u).toNat : ℝ) • u
    let rVec : ι → ℝ := ∑ u ∈ Gpos, ((z u : ℝ) - (q : ℝ) * w u) • u
    have huVec_eq : uVec = (q : ℝ) • d + rVec := by
      rw [hd_Gpos, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hcast : (((z u).toNat : ℕ) : ℝ) = (z u : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hz_nn u hu)
      rw [hcast, smul_smul, ← add_smul, add_sub_cancel]
    have huVec_S : uVec ∈ mixedIntFeasibleSet A S 0 :=
      sum_mem_mixedIntFeasibleSet_zero Gpos _ fun u hu ↦
        natCast_smul_mem_mixedIntFeasibleSet_zero ⟨hG_cone u (Finset.mem_filter.mp hu).1,
          fun i _ ↦ mem_intPoints_iff.mp (hG_int (Finset.mem_filter.mp hu).1) i⟩ (z u).toNat
    have hr_orth : rVec ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = 0 := by
      dsimp [rVec]; rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun u hu ↦ by
        rw [smul_dotProduct, hu_orth u hu, smul_eq_mul, mul_zero]
    have huVec_Q : uVec ⬝ᵥ (Q *ᵥ uVec) = rVec ⬝ᵥ (Q *ᵥ rVec) := by
      have hexp := mixedIntQuadObj_add_eq_gradVec Q 0 ((q : ℝ) • d) rVec
      simp only [mixedIntQuadObj_zero_lin, mixedIntQuadGradVec_def, add_zero] at hexp
      rw [huVec_eq, hexp, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hdQ, mul_zero, mul_zero, zero_add, dotProduct_add_transpose_comm',
        dotProduct_add_transpose_eq_two_mul_symmHalf', smul_dotProduct, smul_eq_mul,
        dotProduct_symmHalf_comm', hr_orth, mul_zero, mul_zero, zero_add]
    have hr_norm : ‖rVec‖ ≤ RG / (N : ℝ) := by
      calc ‖rVec‖ ≤ ∑ u ∈ Gpos, ‖((z u : ℝ) - (q : ℝ) * w u) • u‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Gpos, (1 / (N : ℝ)) * ‖u‖ := Finset.sum_le_sum fun u hu ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hz_approx u hu).le (norm_nonneg u)
        _ = RG / (N : ℝ) := by rw [← Finset.mul_sum, one_div_mul_eq_div]
    have hRG_nn : 0 ≤ RG := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hr_norm_sq : ‖rVec‖ ^ 2 ≤ RG ^ 2 / (N : ℝ) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hN_pos)
      exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hRG_nn hN_real_pos.le) |>.mpr hr_norm).trans
        (by rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hN_real_pos) hN_real_pos]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg RG))
    have herr_le1 : rVec ⬝ᵥ (Q *ᵥ rVec) + mixedIntQuadGradVec Q c y ⬝ᵥ rVec ≤ 1 := by
      have hrQ : |rVec ⬝ᵥ (Q *ᵥ rVec)| ≤ CQ * ‖rVec‖ ^ 2 := by
        have h1 := abs_dotProduct_mulVec_le' Q rVec rVec
        dsimp [CQ]; rw [sq, ← mul_assoc]; exact h1
      have hq1 : rVec ⬝ᵥ (Q *ᵥ rVec) ≤ CQ * (RG ^ 2 / (N : ℝ)) :=
        ((le_abs_self _).trans hrQ).trans (mul_le_mul_of_nonneg_left hr_norm_sq hCQ_nn)
      have hgrad1 : mixedIntQuadGradVec Q c y ⬝ᵥ rVec ≤
          (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c y‖ * (RG / (N : ℝ)) :=
        (le_abs_self _).trans ((abs_dotProduct_le_card_norm' _ _).trans
          (mul_le_mul_of_nonneg_left hr_norm (by positivity)))
      have hm : errBound < (N : ℝ) := (le_max_right _ _).trans_lt hN
      have hlt_N : (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c y‖ * RG + CQ * RG ^ 2 ≤
          (N : ℝ) := by dsimp [errBound] at hm; linarith
      have hid : (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c y‖ * (RG / (N : ℝ)) +
          CQ * (RG ^ 2 / (N : ℝ)) =
          ((Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c y‖ * RG + CQ * RG ^ 2) / (N : ℝ) := by
        ring
      exact (show rVec ⬝ᵥ (Q *ᵥ rVec) + mixedIntQuadGradVec Q c y ⬝ᵥ rVec ≤
        ((Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c y‖ * RG + CQ * RG ^ 2) / (N : ℝ) by
        linarith).trans ((div_le_one hN_real_pos).mpr hlt_N)
    have hge_B : B ≤ mixedIntQuadObj Q c (y + uVec) :=
      hB ⟨y + uVec, add_mem_mixedIntFeasibleSet_of_mem_zero hy huVec_S, rfl⟩
    rw [mixedIntQuadObj_add_eq_gradVec, huVec_Q, huVec_eq, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hge_B
    have hq_mul : mixedIntQuadObj Q c y - B + 2 < (q : ℝ) * (-β) :=
      ((div_lt_iff₀ hβ_pos).mp ((le_max_right _ _).trans_lt hK)).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_ge) hβ_pos.le)
    have hqβ : (q : ℝ) * (mixedIntQuadGradVec Q c y ⬝ᵥ d) = -((q : ℝ) * (-β)) := by
      dsimp [β]; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hGpos_ne
    rw [hd_Gpos, hGpos_ne, Finset.sum_empty, dotProduct_zero]

private lemma exists_local_active_cone_polytope {ι κ : Type*} [Fintype ι] [Finite κ]
    (M₀ : Matrix κ ι ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ M₀.halfspacePolyhedron 0) :
    ∃ (r : ℝ) (V : Finset (ι → ℝ)),
      0 < r ∧ V.Nonempty ∧
      (∀ v ∈ convexHull ℝ (V : Set (ι → ℝ)), x₀ + v ∈ M₀.halfspacePolyhedron 0) ∧
      ∀ v : ι → ℝ, x₀ + v ∈ M₀.halfspacePolyhedron 0 → v ≠ 0 → ‖v‖ < r →
        (‖v‖ / r)⁻¹ • v ∈ convexHull ℝ (V : Set (ι → ℝ)) := by
  classical
  cases nonempty_fintype κ
  let I : Finset κ := Finset.univ.filter fun i ↦ (M₀ *ᵥ x₀) i = 0
  let J : Finset κ := Finset.univ.filter fun i ↦ i ∉ I
  let rowSum : ℝ := (∑ i : κ, ∑ j : ι, |M₀ i j|) + 1
  have hrowSum_pos : 0 < rowSum :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      zero_lt_one
  have hJ_pos : ∀ i ∈ J, 0 < -(M₀ *ᵥ x₀) i := fun i hi ↦ neg_pos.mpr <| lt_of_le_of_ne (hx₀ i)
    fun h0 ↦ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
  let r : ℝ := if hJ : J.Nonempty then (J.inf' hJ fun i ↦ -(M₀ *ᵥ x₀) i) / rowSum else 1
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with hJ
    · exact div_pos ((Finset.lt_inf'_iff hJ).mpr hJ_pos) hrowSum_pos
    · exact zero_lt_one
  let BoxIdx := I ⊕ (ι × Bool)
  let A_box : Matrix BoxIdx ι ℝ := Matrix.of fun
    | Sum.inl i, j => M₀ i.val j
    | Sum.inr (j₀, true), j => if j = j₀ then 1 else 0
    | Sum.inr (j₀, false), j => if j = j₀ then -1 else 0
  let b_box : BoxIdx → ℝ := fun | Sum.inl _ => 0 | Sum.inr _ => r
  let Q_box : Set (ι → ℝ) := A_box.halfspacePolyhedron b_box
  have hQ_bdd : Q_box ⊆ Metric.closedBall 0 r := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_pos.le]
    intro j; have hpos := hv (Sum.inr (j, true)); have hneg := hv (Sum.inr (j, false))
    simp only [A_box, b_box, mulVec, dotProduct, of_apply, ite_mul, one_mul, neg_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpos hneg
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hpos⟩
  have hQ_comp : IsCompact Q_box :=
    (isCompact_closedBall 0 r).of_isClosed_subset (A_box.isClosed_halfspacePolyhedron b_box) hQ_bdd
  have hExt_fin : (Set.extremePoints ℝ Q_box).Finite := by
    let act : (ι → ℝ) → Finset BoxIdx := fun v ↦
      Finset.univ.filter fun idx ↦ (A_box *ᵥ v) idx = b_box idx
    refine Set.Finite.of_finite_image (f := act) (Set.toFinite _) fun x hx y hy hxy ↦ ?_
    refine sub_eq_zero.mp
      ((mem_extremePoints_halfspacePolyhedron_iff.mp hx).2 (x - y) fun idx hidx ↦ ?_)
    have hmem : idx ∈ act y := hxy ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩
    rw [mulVec_sub, Pi.sub_apply, hidx, (Finset.mem_filter.mp hmem).2, sub_self]
  let V : Finset (ι → ℝ) := hExt_fin.toFinset
  have hV_hull : Q_box = convexHull ℝ (V : Set (ι → ℝ)) := by
    rw [Set.Finite.coe_toFinset _, ← (hExt_fin.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact (closure_convexHull_extremePoints hQ_comp (A_box.convex_halfspacePolyhedron b_box)).symm
  have hV_ne : V.Nonempty := by
    by_contra hV_emp; rw [Finset.not_nonempty_iff_eq_empty] at hV_emp
    have hzero : (0 : ι → ℝ) ∈ Q_box := fun idx ↦ by
      rcases idx with i | ⟨j₀, b⟩ <;> simp [A_box, b_box, hr_pos.le]
    rw [hV_emp, Finset.coe_empty, convexHull_empty] at hV_hull
    exact Set.notMem_empty 0 (hV_hull ▸ hzero)
  refine ⟨r, V, hr_pos, hV_ne, fun v hv_hull i ↦ ?_, fun v hv_add hv_ne _ ↦ ?_⟩
  · have hv : v ∈ Q_box := hV_hull ▸ hv_hull
    rw [mulVec_add, Pi.add_apply, Pi.zero_apply]
    by_cases hiI : i ∈ I
    · have hi0 : (M₀ *ᵥ x₀) i = 0 := (Finset.mem_filter.mp hiI).2
      have hv_i : (M₀ *ᵥ v) i ≤ 0 := by
        simpa [A_box, b_box, mulVec, dotProduct] using hv (Sum.inl ⟨i, hiI⟩)
      linarith
    · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiI⟩
      have hJ_ne : J.Nonempty := ⟨i, hiJ⟩
      have hr_le : r * rowSum ≤ -(M₀ *ᵥ x₀) i := by
        have hdef : r = (J.inf' hJ_ne fun i' ↦ -(M₀ *ᵥ x₀) i') / rowSum := by
          dsimp [r]; simp [hJ_ne]
        rw [hdef, div_mul_cancel₀ _ hrowSum_pos.ne']; exact Finset.inf'_le _ hiJ
      have hv_norm : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hQ_bdd hv
      have hsum_le : ∑ j : ι, |M₀ i j| ≤ rowSum := by
        have h1 := Finset.single_le_sum (f := fun i' : κ ↦ ∑ j : ι, |M₀ i' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        dsimp [rowSum]; linarith
      have hmv_le : (M₀ *ᵥ v) i ≤ r * rowSum :=
        (le_abs_self _).trans ((abs_mulVec_apply_le' M₀ i v).trans (by
          rw [mul_comm r rowSum]
          exact mul_le_mul hsum_le hv_norm (norm_nonneg _) hrowSum_pos.le))
      linarith
  · rw [← hV_hull]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have ht_pos : 0 < ‖v‖ / r := div_pos hv_pos hr_pos
    intro idx
    rcases idx with ⟨i, hiI⟩ | ⟨j₀, b⟩
    · have hv_i : (M₀ *ᵥ v) i ≤ 0 := by
        have hx_i := hv_add i
        rw [mulVec_add, Pi.add_apply, (Finset.mem_filter.mp hiI).2, zero_add] at hx_i
        exact hx_i
      simp only [A_box, b_box, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hv_i
    · have hu_norm : ‖(‖v‖ / r)⁻¹ • v‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), inv_div,
          div_mul_cancel₀ _ hv_pos.ne']
      have hj_abs : |(‖v‖ / r)⁻¹ * v j₀| ≤ r := by
        have h := norm_le_pi_norm (f := (‖v‖ / r)⁻¹ • v) j₀
        rw [hu_norm, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] at h
        exact h
      rcases b with _ | _ <;>
        simp only [A_box, b_box, mulVec, dotProduct, of_apply, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      · linarith [(abs_le.mp hj_abs).1]
      · exact (abs_le.mp hj_abs).2

private lemma lowerSemicontinuousOn_concaveOn_halfspace_zero {ι κ : Type*} [Fintype ι] [Finite κ]
    (M₀ : Matrix κ ι ℝ) {f : (ι → ℝ) → ℝ} (hf : ConcaveOn ℝ (M₀.halfspacePolyhedron 0) f) :
    LowerSemicontinuousOn f (M₀.halfspacePolyhedron 0) := by
  classical
  intro x₀ hx₀
  refine lowerSemicontinuousWithinAt_iff.mpr fun a ha ↦ ?_
  obtain ⟨r, V, hr_pos, hV_ne, hadd_C, hmem_hull⟩ := exists_local_active_cone_polytope M₀ hx₀
  let mV : ℝ := V.inf' hV_ne fun v ↦ f (x₀ + v)
  let δ₀ : ℝ := f x₀ - a; have hδ₀_pos : 0 < δ₀ := sub_pos.mpr ha
  let δ : ℝ := min (r / 2) (r * (δ₀ / 2) / (|f x₀ - mV| + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, lt_min (half_pos hr_pos) (div_pos (mul_pos hr_pos (half_pos hδ₀_pos)) (by positivity)),
    fun x hx_dist hxC ↦ ?_⟩
  by_cases hxx₀ : x = x₀
  · subst hxx₀; exact ha
  · set v : ι → ℝ := x - x₀; have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxx₀
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_lt_δ : ‖v‖ < δ := by simpa [v, dist_eq_norm] using hx_dist
    have hv_lt_r : ‖v‖ < r := hv_lt_δ.trans_le ((min_le_left _ _).trans_lt (half_lt_self hr_pos)).le
    let t : ℝ := ‖v‖ / r; have ht_pos : 0 < t := div_pos hv_pos hr_pos
    let u : ι → ℝ := t⁻¹ • v
    have hu_hull : u ∈ convexHull ℝ (V : Set (ι → ℝ)) :=
      hmem_hull v (by simpa [v] using hxC) hv_ne hv_lt_r
    obtain ⟨wV, hwV_nn, hwV_sum, hwV_eq⟩ := Finset.mem_convexHull'.mp hu_hull
    have hf_u_ge : mV ≤ f (x₀ + u) := by
      have hx₀u : x₀ + u = ∑ z ∈ V, wV z • (x₀ + z) := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hwV_sum, one_smul, hwV_eq]
      rw [hx₀u]
      have hjens := hf.le_map_sum hwV_nn hwV_sum fun z hz ↦ hadd_C z (subset_convexHull ℝ _ hz)
      have hmin : mV ≤ ∑ z ∈ V, wV z * f (x₀ + z) := by
        calc mV = ∑ z ∈ V, wV z * mV := by rw [← Finset.sum_mul, hwV_sum, one_mul]
          _ ≤ ∑ z ∈ V, wV z * f (x₀ + z) := Finset.sum_le_sum fun z hz ↦
              mul_le_mul_of_nonneg_left (Finset.inf'_le _ hz) (hwV_nn z hz)
      simpa only [smul_eq_mul] using hmin.trans hjens
    have hx_comb : (1 - t) • x₀ + t • (x₀ + u) = x := by
      have htu : t • u = v := smul_inv_smul₀ ht_pos.ne' v
      rw [smul_add, htu, sub_smul, one_smul]; dsimp [v]; abel
    have hconc := hf.2 hx₀ (hadd_C u hu_hull) (sub_nonneg.mpr ((div_lt_one hr_pos).mpr hv_lt_r).le)
      ht_pos.le (sub_add_cancel 1 t)
    rw [hx_comb, smul_eq_mul, smul_eq_mul] at hconc
    have htm : t * mV ≤ t * f (x₀ + u) := mul_le_mul_of_nonneg_left hf_u_ge ht_pos.le
    have hmul : ‖v‖ * (|f x₀ - mV| + 1) < r * (δ₀ / 2) :=
      (lt_div_iff₀ (by positivity)).mp (hv_lt_δ.trans_le (min_le_right _ _))
    have ht_mul : t * (|f x₀ - mV| + 1) < δ₀ / 2 := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ hr_pos]; linarith
    have ht_diff : t * (f x₀ - mV) < δ₀ / 2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le).trans_lt (by nlinarith)
    dsimp [δ₀] at ht_diff hδ₀_pos; linarith

private lemma lowerSemicontinuousOn_val_zero_of_isRational {ι κ : Type*} [Fintype ι] [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    LowerSemicontinuousOn (fun c : ι → ℝ ↦ mixedIntQuadVal Q A S c 0)
      {c | (c, (0 : κ → ℝ)) ∈ mixedIntQuadDom Q A S} := by
  classical
  cases nonempty_fintype κ
  by_cases hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)
  · obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ :=
      exists_recession_quad_cone_decomp_real (Q := Q) (M := A) hcopos
    let U₀ : Finset (ι → ℝ) := L.toFinset.biUnion id
    have hsub_U₀ : ∀ Z ∈ L, Z ⊆ U₀ := fun Z hZ ↦
      Finset.subset_biUnion_of_mem id (List.mem_toFinset.mpr hZ)
    have hU₀_good : ∀ z ∈ U₀, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0 := fun z hz ↦ by
      obtain ⟨Z, hZ, hzZ⟩ := Finset.mem_biUnion.mp hz
      exact (hL_good Z (List.mem_toFinset.mp hZ)).1 z hzZ
    let M₀ : Matrix U₀ ι ℝ := Matrix.of fun u j ↦ -u.val j
    have hcone_iff (c : ι → ℝ) :
        c ∈ M₀.halfspacePolyhedron 0 ↔ (c, (0 : κ → ℝ)) ∈ mixedIntQuadDom Q A S := by
      have hM₀_iff : c ∈ M₀.halfspacePolyhedron 0 ↔ ∀ z ∈ U₀, 0 ≤ c ⬝ᵥ z := by
        rw [mem_halfspacePolyhedron_iff, Pi.le_def]
        simp only [Subtype.forall, M₀, mulVec, dotProduct, of_apply, neg_mul,
          Finset.sum_neg_distrib, Pi.zero_apply, neg_nonpos]
        exact forall₂_congr fun z _ ↦ by
          rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (z j) (c j)]
      rw [hM₀_iff]
      refine ⟨fun hc ↦ ?_, fun hdom z hz ↦ by
        simpa [mixedIntQuadGradVec_zero] using quadGradVec_dot_nonneg_zero_ray_of_isRational hA
          hdom (zero_mem_mixedIntFeasibleSet_zero A S) (hU₀_good z hz).1 (hU₀_good z hz).2⟩
      obtain ⟨M, hM⟩ :=
        exists_lower_bound_of_coercive_add (Q := Q) hγ (maxPieceNormSum'_nonneg L) c
      refine ⟨zero_mem_mixedIntFeasibleDom A S, M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨Z, hZ_L, p_coerc, hp_coerc, β, hp_coerc_Q, hβ_nn, hx_eq⟩ := hL_decomp x hx.1
      obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
      obtain ⟨fVec, mZ, hf_rec, hf_norm, hβ_sum⟩ :=
        exists_fract_add_natCast_sum (fun z hz ↦ (hZ_mem z hz).1) hβ_nn
      let u : ι → ℝ := ∑ z ∈ Z, (mZ z : ℝ) • z
      let y : ι → ℝ := fVec + p_coerc
      have hx_yu : x = y + u := by rw [hx_eq, hβ_sum]; dsimp [y, u]; abel
      have hy_cone : y ∈ A.halfspacePolyhedron 0 := fun i ↦ by
        rw [mulVec_add, Pi.add_apply, Pi.zero_apply]; exact add_nonpos (hf_rec i) (hp_coerc i)
      have hy_le_x : mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x := by
        have hexp := mixedIntQuadObj_add_eq_gradVec Q c y u
        rw [← hx_yu, quad_sum_eq_zero_of_symmHalf_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth,
          add_zero] at hexp
        have hsum_nn : 0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ u := by
          simp only [u, dotProduct_sum, dotProduct_smul, smul_eq_mul]
          refine Finset.sum_nonneg fun z hz ↦ mul_nonneg (Nat.cast_nonneg _) ?_
          rw [mixedIntQuadGradVec_def, add_dotProduct, dotProduct_add_transpose_comm',
            dotProduct_add_transpose_eq_two_mul_symmHalf']
          linarith [hc z (hsub_U₀ Z hZ_L hz),
            dotProduct_symmHalf_nonneg_of_copositive_halfspace hcopos hy_cone
              (hZ_mem z hz).1 (hZ_mem z hz).2]
        linarith
      exact (hM fVec p_coerc (hf_norm.trans (sum_norm_le_maxPieceNormSum' hZ_L)) hp_coerc_Q).trans
        hy_le_x
    rw [show {c : ι → ℝ | (c, (0 : κ → ℝ)) ∈ mixedIntQuadDom Q A S} = M₀.halfspacePolyhedron 0 by
      ext c; exact (hcone_iff c).symm]
    refine lowerSemicontinuousOn_concaveOn_halfspace_zero M₀ ⟨M₀.convex_halfspacePolyhedron 0, ?_⟩
    intro c₁ hc₁ c₂ hc₂ a b ha hb hab
    simp only [smul_eq_mul]
    refine le_mixedIntQuadVal_of_forall
      ((hcone_iff _).mp (M₀.convex_halfspacePolyhedron 0 hc₁ hc₂ ha hb hab)) fun y hy ↦ ?_
    have hobj : mixedIntQuadObj Q (a • c₁ + b • c₂) y =
        a * mixedIntQuadObj Q c₁ y + b * mixedIntQuadObj Q c₂ y := by
      simp only [mixedIntQuadObj_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
      calc y ⬝ᵥ (Q *ᵥ y) + (a * (c₁ ⬝ᵥ y) + b * (c₂ ⬝ᵥ y))
          = (a + b) * (y ⬝ᵥ (Q *ᵥ y)) + (a * (c₁ ⬝ᵥ y) + b * (c₂ ⬝ᵥ y)) := by rw [hab, one_mul]
        _ = a * (y ⬝ᵥ (Q *ᵥ y) + c₁ ⬝ᵥ y) + b * (y ⬝ᵥ (Q *ᵥ y) + c₂ ⬝ᵥ y) := by ring
    rw [hobj]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mixedIntQuadVal_le_of_mem ((hcone_iff c₁).mp hc₁) hy) ha)
      (mul_le_mul_of_nonneg_left (mixedIntQuadVal_le_of_mem ((hcone_iff c₂).mp hc₂) hy) hb)
  · rw [show {c : ι → ℝ | (c, (0 : κ → ℝ)) ∈ mixedIntQuadDom Q A S} = ∅ by
      ext c
      exact ⟨fun h ↦ (hcopos
        (copositive_halfspacePolyhedron_zero_of_mem_dom_of_isRational hA h)).elim, False.elim⟩]
    exact fun _ h ↦ h.elim

/-- **Bank–Hansel Joint Lower Semicontinuity under Rational `A` Alone**: if
`A : Matrix κ ι ℝ` is rational (`IsRational A`), then for **any** real matrix `Q : Matrix ι ι ℝ`
(without assuming `IsRational Q`, symmetry, or convexity) and any `S : Set ι`, the optimal value
function `fun p ↦ mixedIntQuadVal Q A S p.1 p.2` is jointly lower semicontinuous on
`mixedIntQuadDom Q A S`. -/
theorem lowerSemicontinuousOn_mixedIntQuadVal_of_isRational {ι κ : Type*} [Fintype ι] [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) (S : Set ι) :
    LowerSemicontinuousOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A S p.1 p.2)
      (mixedIntQuadDom Q A S) := by
  classical
  cases nonempty_fintype κ
  have hlsc0 := lowerSemicontinuousOn_val_zero_of_isRational Q hA S
  obtain ⟨K, hK_usc, hK_rep⟩ := exists_compact_nonempty_usc_add_zero_of_isRational hA S
  have hgrad_dom : ∀ {c : ι → ℝ} {η : κ → ℝ} {y : ι → ℝ},
      (c, η) ∈ mixedIntQuadDom Q A S → y ∈ mixedIntFeasibleSet A S η →
        (mixedIntQuadGradVec Q c y, (0 : κ → ℝ)) ∈ mixedIntQuadDom Q A S := by
    intro c η y hdom hy; obtain ⟨B, hB⟩ := hdom.2
    refine ⟨zero_mem_mixedIntFeasibleDom A S, B - mixedIntQuadObj Q c y, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    have hge : B ≤ mixedIntQuadObj Q c (y + d) :=
      hB ⟨y + d, add_mem_mixedIntFeasibleSet_of_mem_zero hy hd, rfl⟩
    rw [mixedIntQuadObj_add_eq_gradVec, mixedIntQuadObj_def] at hge
    dsimp only [mixedIntQuadObj_def]; linarith
  have hval_le_grad : ∀ {c : ι → ℝ} {η : κ → ℝ} {y : ι → ℝ},
      (c, η) ∈ mixedIntQuadDom Q A S → y ∈ mixedIntFeasibleSet A S η →
        mixedIntQuadVal Q A S c η ≤
          mixedIntQuadObj Q c y + mixedIntQuadVal Q A S (mixedIntQuadGradVec Q c y) 0 := by
    intro c η y hdom hy
    suffices h : mixedIntQuadVal Q A S c η - mixedIntQuadObj Q c y ≤
        mixedIntQuadVal Q A S (mixedIntQuadGradVec Q c y) 0 by linarith
    refine le_mixedIntQuadVal_of_forall (hgrad_dom hdom hy) fun d hd ↦ ?_
    have hle := mixedIntQuadVal_le_of_mem hdom (add_mem_mixedIntFeasibleSet_of_mem_zero hy hd)
    rw [mixedIntQuadObj_add_eq_gradVec, mixedIntQuadObj_def] at hle
    dsimp only [mixedIntQuadObj_def]; linarith
  intro p₀ hp₀
  refine lowerSemicontinuousWithinAt_iff.mpr fun a ha ↦ ?_
  by_contra hnot
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot; push Not at hnot
  have hex : ∀ t : ℕ, ∃ p ∈ mixedIntQuadDom Q A S,
      dist p p₀ < 1 / ((t : ℝ) + 1) ∧ mixedIntQuadVal Q A S p.1 p.2 ≤ a := fun t ↦ by
    obtain ⟨p, hp_dist, hp_dom, hp_le⟩ := hnot (1 / ((t : ℝ) + 1)) (by positivity)
    exact ⟨p, hp_dom, hp_dist, hp_le⟩
  choose pt hpt_dom hpt_dist hpt_le using hex
  have hpt_lim : Tendsto pt atTop (𝓝 p₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun t ↦ (hpt_dist t).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hc_lim := continuous_fst.continuousAt.tendsto.comp hpt_lim
  have hη_lim := continuous_snd.continuousAt.tendsto.comp hpt_lim
  have hex_slice : ∀ t : ℕ, ∃ (k d : ι → ℝ),
      k ∈ K (pt t).2 ∧ d ∈ mixedIntFeasibleSet A S 0 ∧
      mixedIntQuadObj Q (pt t).1 (k + d) ≤ a + 1 / ((t : ℝ) + 1) := fun t ↦ by
    have hlt : mixedIntQuadVal Q A S (pt t).1 (pt t).2 < a + 1 / ((t : ℝ) + 1) :=
      (hpt_le t).trans_lt (lt_add_of_pos_right a (by positivity))
    obtain ⟨_, ⟨x, hx_feas, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt ((hpt_dom t).1.image _) hlt
    rw [(hK_rep (pt t).2 (hpt_dom t).1).2.2] at hx_feas
    obtain ⟨k, hk, d, hd, rfl⟩ := hx_feas; exact ⟨k, d, hk, hd, hx_lt.le⟩
  choose kt dt hkt_K hdt_zero hkd_obj using hex_slice
  obtain ⟨U, hU_nhds, hU_bdd⟩ :=
    ((hK_usc p₀.2 hp₀.1).isLocallyBounded_iff_isBounded hp₀.1).mpr (hK_rep p₀.2 hp₀.1).1.isBounded
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hη_lim r hr_pos
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : ι → ℝ)
  obtain ⟨kStar, _, φ, hφ_mono, hk_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq (x := fun t ↦ kt (t + N₀)) fun t ↦
      hR (Set.mem_biUnion ⟨hr_ball (hN₀ (t + N₀) (Nat.le_add_left N₀ t)),
        (hpt_dom (t + N₀)).1⟩ (hkt_K (t + N₀)))
  let ψ : ℕ → ℕ := fun j ↦ φ j + N₀
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) N₀
  have hkStar_K : kStar ∈ K p₀.2 :=
    (hK_usc p₀.2 hp₀.1).isOuterSemicontinuousWithinAt (hK_rep p₀.2 hp₀.1).1.isClosed
      (fun j ↦ (hpt_dom (ψ j)).1) (hη_lim.comp hψ_mono.tendsto_atTop) (fun j ↦ hkt_K (ψ j)) hk_lim
  have hK_sub_feas : ∀ {η : κ → ℝ} {k : ι → ℝ}, η ∈ mixedIntFeasibleDom A S → k ∈ K η →
      k ∈ mixedIntFeasibleSet A S η := by
    intro η k hη hk
    have hmem : k + 0 ∈ K η + mixedIntFeasibleSet A S 0 :=
      ⟨k, hk, 0, zero_mem_mixedIntFeasibleSet_zero A S, rfl⟩
    rw [← (hK_rep η hη).2.2] at hmem; simpa using hmem
  have hkStar_feas := hK_sub_feas hp₀.1 hkStar_K
  have hg_mem_seq (j : ℕ) :=
    hgrad_dom (hpt_dom (ψ j)) (hK_sub_feas (hpt_dom (ψ j)).1 (hkt_K (ψ j)))
  have hpair_lim : Tendsto (fun j ↦ ((pt (ψ j)).1, kt (ψ j))) atTop (𝓝 (p₀.1, kStar)) :=
    (hc_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds hk_lim
  have hg_within : Tendsto (fun j ↦ mixedIntQuadGradVec Q (pt (ψ j)).1 (kt (ψ j))) atTop
      (𝓝[{c | (c, (0 : κ → ℝ)) ∈ mixedIntQuadDom Q A S}] (mixedIntQuadGradVec Q p₀.1 kStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_mixedIntQuadGradVec_uncurry Q).continuousAt.tendsto.comp hpair_lim)
      (Eventually.of_forall hg_mem_seq)
  have hobj_lim : Tendsto (fun j ↦ mixedIntQuadObj Q (pt (ψ j)).1 (kt (ψ j))) atTop
      (𝓝 (mixedIntQuadObj Q p₀.1 kStar)) :=
    (continuous_mixedIntQuadObj_uncurry Q).continuousAt.tendsto.comp hpair_lim
  have hlhs_le (j : ℕ) : mixedIntQuadObj Q (pt (ψ j)).1 (kt (ψ j)) +
      mixedIntQuadVal Q A S (mixedIntQuadGradVec Q (pt (ψ j)).1 (kt (ψ j))) 0 ≤
        a + 1 / ((ψ j : ℝ) + 1) := by
    have hstep := hkd_obj (ψ j); rw [mixedIntQuadObj_add_eq_gradVec] at hstep
    have hv_le := mixedIntQuadVal_le_of_mem (hg_mem_seq j) (hdt_zero (ψ j))
    rw [mixedIntQuadObj_def] at hv_le; linarith
  set X : ℝ := mixedIntQuadObj Q p₀.1 kStar +
      mixedIntQuadVal Q A S (mixedIntQuadGradVec Q p₀.1 kStar) 0
  have hgap : 0 < X - a := by
    have hv := hval_le_grad hp₀ hkStar_feas
    linarith
  set δ : ℝ := (X - a) / 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_eq : 4 * δ = X - a := by ring
  have hev_v0 := hg_within.eventually ((lowerSemicontinuousWithinAt_iff.mp
    (hlsc0 (mixedIntQuadGradVec Q p₀.1 kStar) (hgrad_dom hp₀ hkStar_feas))) _
    (sub_lt_self _ hδ_pos))
  have hev_obj := hobj_lim.eventually (lt_mem_nhds (sub_lt_self _ hδ_pos))
  have hev_rhs : ∀ᶠ j in atTop, a + 1 / ((ψ j : ℝ) + 1) < a + δ := by
    have hrhs_lim : Tendsto (fun j ↦ a + 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
    exact hrhs_lim.eventually (gt_mem_nhds (lt_add_of_pos_right a hδ_pos))
  obtain ⟨j, h1, h2, h3⟩ := (hev_v0.and (hev_obj.and hev_rhs)).exists
  have hX_def : X = mixedIntQuadObj Q p₀.1 kStar +
      mixedIntQuadVal Q A S (mixedIntQuadGradVec Q p₀.1 kStar) 0 := rfl
  linarith [hlhs_le j]

end RationalConstraintLowerSemicontinuity

/-! ### Bank–Hansel Pointwise USC and Joint Value Continuity -/

section ValueContinuity

variable {ι κ : Type*} [Fintype ι]

/-- **Upper semicontinuity of `mixedIntQuadVal` within `Γ*(η₀)`**: for arbitrary real `Q`, `A` and
any `S : Set ι`, if `(c₀, η₀) ∈ mixedIntQuadDom Q A S`, then `fun p ↦ mixedIntQuadVal Q A S p.1 p.2`
is upper semicontinuous at `(c₀, η₀)` within
`mixedIntQuadDom Q A S ∩ (Set.univ ×ˢ mixedIntProjSupersetDom A S η₀)`. -/
theorem upperSemicontinuousWithinAt_mixedIntQuadVal_projSupersetDom [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι) {c₀ : ι → ℝ} {η₀ : κ → ℝ}
    (hdom₀ : (c₀, η₀) ∈ mixedIntQuadDom Q A S) :
    UpperSemicontinuousWithinAt (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A S p.1 p.2)
      (mixedIntQuadDom Q A S ∩ (Set.univ ×ˢ mixedIntProjSupersetDom A S η₀)) (c₀, η₀) := by
  classical
  cases nonempty_fintype κ
  rw [upperSemicontinuousWithinAt_iff]
  intro b hb
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt (hdom₀.1.image _) hb
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp
    (continuous_mixedIntQuadObj_uncurry Q).continuousAt (b - mixedIntQuadObj Q c₀ y₀)
    (sub_pos.mpr hy₀_lt)
  have hlsc := isLowerSemicontinuousSetValuedWithinAt_mixedIntFeasibleSet_projSupersetDom A S η₀
  rw [Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric] at hlsc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlsc y₀ hy₀ ε hε_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min ε δ₁, lt_min hε_pos hδ₁_pos, fun p hp_dist ⟨hp_dom, _, hp_sup⟩ ↦ ?_⟩
  have hc_dist : dist p.1 c₀ < ε :=
    ((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans_lt (hp_dist.trans_le (min_le_left _ _))
  have hη_dist : dist p.2 η₀ < δ₁ :=
    ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans_lt (hp_dist.trans_le (min_le_right _ _))
  obtain ⟨y, hy_feas, hy_dist⟩ := hδ₁ p.2 hp_sup hη_dist
  have hdiff := hε (show dist (p.1, y) (c₀, y₀) < ε by
    rw [Prod.dist_eq]; exact max_lt hc_dist hy_dist)
  rw [Real.dist_eq] at hdiff
  exact (mixedIntQuadVal_le_of_mem hp_dom hy_feas).trans_lt (by linarith [(abs_lt.mp hdiff).2])

/-- Two-point $\Gamma^*$-invariance predicate on `E' ⊆ (ι → ℝ) × (κ → ℝ)`:
`E' ⊆ mixedIntQuadDom Q A S` and for every pair `p, p₀ ∈ E'` (allowing `p.1 ≠ p₀.1`),
`p.2 ∈ mixedIntProjSupersetDom A S p₀.2`. -/
@[expose] def IsTwoPointProjSupersetDom (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (E' : Set ((ι → ℝ) × (κ → ℝ))) : Prop :=
  E' ⊆ mixedIntQuadDom Q A S ∧ ∀ p ∈ E', ∀ p₀ ∈ E', p.2 ∈ mixedIntProjSupersetDom A S p₀.2

lemma isTwoPointProjSupersetDom_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (E' : Set ((ι → ℝ) × (κ → ℝ))) :
    IsTwoPointProjSupersetDom Q A S E' =
      (E' ⊆ mixedIntQuadDom Q A S ∧
        ∀ p ∈ E', ∀ p₀ ∈ E', p.2 ∈ mixedIntProjSupersetDom A S p₀.2) := rfl

@[grind =] lemma isTwoPointProjSupersetDom_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {E' : Set ((ι → ℝ) × (κ → ℝ))} :
    IsTwoPointProjSupersetDom Q A S E' ↔
      E' ⊆ mixedIntQuadDom Q A S ∧
        ∀ p ∈ E', ∀ p₀ ∈ E', p.2 ∈ mixedIntProjSupersetDom A S p₀.2 := Iff.rfl

/-- Local Bank–Hansel $\Gamma^*$-invariance predicate on `E' ⊆ (ι → ℝ) × (κ → ℝ)`:
`E' ⊆ mixedIntQuadDom Q A S` and around every `p₀ ∈ E'` there is a neighborhood `U ∈ 𝓝 p₀` such
that every `p ∈ E'` with `p ∈ U` satisfies `p.2 ∈ mixedIntProjSupersetDom A S p₀.2`. -/
@[expose] def IsLocallyProjSupersetDom (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (E' : Set ((ι → ℝ) × (κ → ℝ))) : Prop :=
  E' ⊆ mixedIntQuadDom Q A S ∧
    ∀ p₀ ∈ E', ∃ U ∈ 𝓝 p₀, ∀ p ∈ E', p ∈ U → p.2 ∈ mixedIntProjSupersetDom A S p₀.2

lemma isLocallyProjSupersetDom_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (E' : Set ((ι → ℝ) × (κ → ℝ))) :
    IsLocallyProjSupersetDom Q A S E' =
      (E' ⊆ mixedIntQuadDom Q A S ∧
        ∀ p₀ ∈ E', ∃ U ∈ 𝓝 p₀, ∀ p ∈ E', p ∈ U → p.2 ∈ mixedIntProjSupersetDom A S p₀.2) := rfl

@[grind =] lemma isLocallyProjSupersetDom_iff {Q : Matrix ι ι ℝ}
    {A : Matrix κ ι ℝ} {S : Set ι} {E' : Set ((ι → ℝ) × (κ → ℝ))} :
    IsLocallyProjSupersetDom Q A S E' ↔
      E' ⊆ mixedIntQuadDom Q A S ∧
        ∀ p₀ ∈ E', ∃ U ∈ 𝓝 p₀, ∀ p ∈ E', p ∈ U → p.2 ∈ mixedIntProjSupersetDom A S p₀.2 := Iff.rfl

/-- Without integer constraints (`S = ∅`), every subset `E' ⊆ mixedIntQuadDom Q A ∅` satisfies
`IsTwoPointProjSupersetDom`. -/
theorem isTwoPointProjSupersetDom_empty (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    {E' : Set ((ι → ℝ) × (κ → ℝ))} (hE' : E' ⊆ mixedIntQuadDom Q A ∅) :
    IsTwoPointProjSupersetDom Q A ∅ E' :=
  ⟨hE', fun p hp _ _ ↦ by rw [mixedIntProjSupersetDom_empty]; exact (hE' hp).1⟩

/-- Any subset `E' ⊆ mixedIntQuadDom Q A S ∩ (Set.univ ×ˢ mixedIntProjEqDom A S η₀)` satisfies
`IsTwoPointProjSupersetDom`. -/
theorem isTwoPointProjSupersetDom_projEqDom (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (η₀ : κ → ℝ) {E' : Set ((ι → ℝ) × (κ → ℝ))}
    (hE' : E' ⊆ mixedIntQuadDom Q A S ∩ (Set.univ ×ˢ mixedIntProjEqDom A S η₀)) :
    IsTwoPointProjSupersetDom Q A S E' :=
  ⟨fun _ hp ↦ (hE' hp).1, fun _ hp _ hp₀ ↦
    mixedIntProjEqDom_subset_mixedIntProjSupersetDom A S _
      ((mixedIntProjEqDom_eq_of_mem (hE' hp₀).2.2).symm ▸ (hE' hp).2.2)⟩

/-- Metric characterization of `IsLocallyProjSupersetDom` when `[Fintype κ]`. -/
theorem isLocallyProjSupersetDom_iff_metric [Fintype κ] {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {E' : Set ((ι → ℝ) × (κ → ℝ))} :
    IsLocallyProjSupersetDom Q A S E' ↔
      E' ⊆ mixedIntQuadDom Q A S ∧
        ∀ p₀ ∈ E', ∃ δ > 0, ∀ p ∈ E', dist p p₀ < δ → p.2 ∈ mixedIntProjSupersetDom A S p₀.2 := by
  rw [isLocallyProjSupersetDom_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p₀ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, h⟩; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨δ, hδ, fun p hp hdist ↦ h p hp (hball hdist)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨Metric.ball p₀ δ, Metric.ball_mem_nhds p₀ hδ, fun p hp hball ↦ h p hp hball⟩

/-- Every `IsTwoPointProjSupersetDom` subset satisfies `IsLocallyProjSupersetDom`. -/
theorem IsTwoPointProjSupersetDom.isLocallyProjSupersetDom {Q : Matrix ι ι ℝ}
    {A : Matrix κ ι ℝ} {S : Set ι} {E' : Set ((ι → ℝ) × (κ → ℝ))}
    (h : IsTwoPointProjSupersetDom Q A S E') : IsLocallyProjSupersetDom Q A S E' :=
  ⟨h.1, fun p₀ hp₀ ↦ ⟨Set.univ, Filter.univ_mem, fun p hp _ ↦ h.2 p hp p₀ hp₀⟩⟩

/-- **Bank–Hansel Joint Value Continuity on Locally $\Gamma^*$-Invariant Domains**: if
`A : Matrix κ ι ℝ` is rational (`IsRational A`) and `E' ⊆ mixedIntQuadDom Q A S` satisfies
`IsLocallyProjSupersetDom Q A S E'`, then for **any** real matrix `Q : Matrix ι ι ℝ` (without
assuming `IsRational Q`, symmetry, or convexity), `fun p ↦ mixedIntQuadVal Q A S p.1 p.2` is
jointly continuous on `E'`. -/
theorem continuousOn_mixedIntQuadVal_of_isLocallyProjSupersetDom [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    {E' : Set ((ι → ℝ) × (κ → ℝ))} (hE : IsLocallyProjSupersetDom Q A S E') :
    ContinuousOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A S p.1 p.2) E' := by
  intro p₀ hp₀
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
    ⟨(lowerSemicontinuousOn_mixedIntQuadVal_of_isRational Q hA S p₀ (hE.1 hp₀)).mono hE.1, ?_⟩
  obtain ⟨U, hU, hloc⟩ := hE.2 p₀ hp₀
  have husc := upperSemicontinuousWithinAt_mixedIntQuadVal_projSupersetDom Q A S (hE.1 hp₀)
  rw [upperSemicontinuousWithinAt_iff] at husc ⊢
  intro b hb
  have hev := eventually_nhdsWithin_iff.mp (husc b hb)
  rw [← Prod.eta p₀] at hev ⊢
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin, nhdsWithin_le_nhds hev]
    with p hpU hpE hp_imp
  exact hp_imp ⟨hE.1 hpE, Set.mem_univ p.1, hloc p hpE hpU⟩

/-- Specialization of Bank–Hansel joint value continuity to two-point $\Gamma^*$-invariant subsets
(`IsTwoPointProjSupersetDom`). -/
theorem continuousOn_mixedIntQuadVal_of_isTwoPointProjSupersetDom [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    {E' : Set ((ι → ℝ) × (κ → ℝ))} (hE : IsTwoPointProjSupersetDom Q A S E') :
    ContinuousOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A S p.1 p.2) E' :=
  continuousOn_mixedIntQuadVal_of_isLocallyProjSupersetDom Q hA hE.isLocallyProjSupersetDom

end ValueContinuity

/-! ### Same-Cost Invariance Counterexample and Separation Witnesses (`Fin 2`) -/

section ValueWitnesses

/-- **Sharpness Counterexample for Same-Cost Projection Invariance**: for rational positive
definite $Q = I_2$, rational $A = I_2$, and $S = \mathrm{univ}$, the diagonal subset
$E^* = \{(\eta, \eta) \mid \eta \in \mathbb{R}^2\}$ satisfies
`(c, η), (c, η₀) ∈ E* → η ∈ mixedIntProjSupersetDom A S η₀`, yet `mixedIntQuadVal` fails
`ContinuousOn` along $E^*$ at $(0, 0)$. -/
theorem not_continuousOn_mixedIntQuadVal_diagonal_sameCost_fin_two :
    ∃ E' : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      E' ⊆ mixedIntQuadDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ ∧
      (∀ (c : Fin 2 → ℝ) (η η₀ : Fin 2 → ℝ),
        (c, η) ∈ E' → (c, η₀) ∈ E' →
          η ∈ mixedIntProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ η₀) ∧
      ¬ ContinuousOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        mixedIntQuadVal (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          Set.univ p.1 p.2) E' := by
  have hfeas : ∀ η : Fin 2 → ℝ, η ∈ mixedIntFeasibleDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ :=
    fun η ↦ ⟨fun j ↦ (⌊η j⌋ : ℝ), fun i ↦ by simpa using Int.floor_le (η i),
      fun j _ ↦ ⟨⌊η j⌋, rfl⟩⟩
  let E' : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {p | p.1 = p.2}
  have hE_sub : E' ⊆ mixedIntQuadDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ := fun p _ ↦ by
    refine ⟨hfeas p.2, -(‖p.1‖ ^ 2), ?_⟩
    rintro _ ⟨y, _, rfl⟩
    rw [mixedIntQuadObj_def, one_mulVec]
    have hsq0 : p.1 0 ^ 2 ≤ ‖p.1‖ ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.1 0), abs_apply_le_norm' p.1 0])
        (abs_apply_le_norm' p.1 0)
    have hsq1 : p.1 1 ^ 2 ≤ ‖p.1‖ ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.1 1), abs_apply_le_norm' p.1 1])
        (abs_apply_le_norm' p.1 1)
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (y 0 + p.1 0 / 2), sq_nonneg (y 1 + p.1 1 / 2)]
  refine ⟨E', hE_sub, fun _ η η₀ h1 h2 ↦ ?_, fun hcont ↦ ?_⟩
  · have heq : η = η₀ := h1.symm.trans h2
    subst heq; exact self_mem_mixedIntProjSupersetDom (hfeas η)
  · have h0_mem : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ E' := rfl
    have hval0 : mixedIntQuadVal (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 0 = 0 := by
      refine le_antisymm ?_ (le_mixedIntQuadVal_of_forall (hE_sub h0_mem) fun y _ ↦ by
        simpa [mixedIntQuadObj_def] using
          add_nonneg (mul_self_nonneg (y 0)) (mul_self_nonneg (y 1)))
      have hle := mixedIntQuadVal_le_of_mem (hE_sub h0_mem)
        (zero_mem_mixedIntFeasibleSet_zero (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ)
      simpa [mixedIntQuadObj_zero] using hle
    let ηSeq : ℕ → Fin 2 → ℝ := fun k i ↦ if i = 0 then -(1 / ((k : ℝ) + 2)) else 0
    have hη_lim : Tendsto ηSeq atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · have heq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) =
            (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (· + 1) := by
          ext k; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        have hcomp : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          heq ▸ tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        simpa [ηSeq] using hcomp.neg
      · simp [ηSeq]
    have hv_lim : Tendsto (fun k ↦ mixedIntQuadVal (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ (ηSeq k) (ηSeq k)) atTop (𝓝 0) := by
      have hcw := (hcont (0, 0) h0_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hη_lim.prodMk_nhds hη_lim)
          (Eventually.of_forall fun _ ↦ rfl))
      rwa [hval0] at hcw
    have hv_ge (k : ℕ) : (1 / 2 : ℝ) ≤ mixedIntQuadVal (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ (ηSeq k) (ηSeq k) := by
      refine le_mixedIntQuadVal_of_forall
        (hE_sub (show (ηSeq k, ηSeq k) ∈ E' from rfl)) fun y hy ↦ ?_
      obtain ⟨z, hz⟩ := hy.2 0 (Set.mem_univ 0)
      have hy0_le : y 0 ≤ -(1 / ((k : ℝ) + 2)) := by simpa [ηSeq] using hy.1 0
      have hz_lt : z < 0 := Int.cast_lt_zero.mp
        (by rw [hz]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
      have hy0_neg1 : y 0 ≤ -1 := by
        have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        linarith
      have hη0 : ηSeq k 0 = -(1 / ((k : ℝ) + 2)) := rfl
      have hη1 : ηSeq k 1 = 0 := by simp [ηSeq]
      simp only [mixedIntQuadObj_def, one_mulVec, dotProduct, Fin.sum_univ_two, hη0, hη1]
      nlinarith [mul_self_nonneg (y 1), sq_nonneg (y 0 + 1),
        show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hv_lim (Eventually.of_forall hv_ge)
    norm_num at hle0

/-- `[Nontrivial]` positive and negative witnesses for `IsTwoPointProjSupersetDom` and
`IsLocallyProjSupersetDom` on `Fin 2`. -/
theorem exists_projSupersetDom_separation_fin_two :
    ∃ (E_good E_bad : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
      Nontrivial ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ∧
        E_good.Nontrivial ∧
        IsTwoPointProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ E_good ∧
        IsLocallyProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ E_good ∧
        E_bad ⊆ mixedIntQuadDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ ∧
        ¬ IsLocallyProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ E_bad ∧
        ¬ IsTwoPointProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ E_bad := by
  let E_good : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    Set.univ ×ˢ mixedIntProjEqDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0
  let E_bad : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    mixedIntQuadDom (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ
  have hgood_two : IsTwoPointProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ E_good :=
    isTwoPointProjSupersetDom_projEqDom 1 1 Set.univ 0 fun p hp ↦ ⟨
      (exists_isLeast_mixedIntQuadObj_of_coercive ⟨1, zero_lt_one, fun y ↦ by
        simp only [one_mulVec, dotProduct, Fin.sum_univ_two, one_mul]
        have hle : ‖y‖ ≤ max |y 0| |y 1| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
          fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
        rcases le_total |y 0| |y 1| with h | h
        · have h1 := le_antisymm (hle.trans_eq (max_eq_right h)) (abs_apply_le_norm' y 1)
          rw [h1, sq_abs]; nlinarith [mul_self_nonneg (y 0)]
        · have h0 := le_antisymm (hle.trans_eq (max_eq_left h)) (abs_apply_le_norm' y 0)
          rw [h0, sq_abs]; nlinarith [mul_self_nonneg (y 1)]⟩
        1 Set.univ p.1 hp.2.1).elim fun _ ⟨_, hleast⟩ ↦ ⟨hp.2.1, hleast.bddBelow⟩, hp⟩
  have hnot_loc : ¬ IsLocallyProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ E_bad := fun hloc ↦ by
    obtain ⟨E_diag, hdiag_sub, _, hdiag_not_cont⟩ :=
      not_continuousOn_mixedIntQuadVal_diagonal_sameCost_fin_two
    exact hdiag_not_cont
      ((continuousOn_mixedIntQuadVal_of_isLocallyProjSupersetDom 1 isRational_one hloc).mono
        hdiag_sub)
  have h0_mem : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ E_good :=
    ⟨Set.mem_univ _, self_mem_mixedIntProjEqDom (zero_mem_mixedIntFeasibleDom 1 Set.univ)⟩
  have h1_mem : ((fun _ : Fin 2 ↦ (1 : ℝ)), (0 : Fin 2 → ℝ)) ∈ E_good :=
    ⟨Set.mem_univ _, self_mem_mixedIntProjEqDom (zero_mem_mixedIntFeasibleDom 1 Set.univ)⟩
  refine ⟨E_good, E_bad, inferInstance,
    ⟨_, h0_mem, _, h1_mem, fun h ↦ by have h0 := congrFun (congrArg Prod.fst h) 0; simp at h0⟩,
    hgood_two, hgood_two.isLocallyProjSupersetDom, subset_rfl, hnot_loc,
    fun h ↦ hnot_loc h.isLocallyProjSupersetDom⟩

end ValueWitnesses

end PaperLib.Optimization
