module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Piecewise Linear $p$-Variation Contraction and Wiener–Young Convergence

Exact Wiener $p$-variation contraction (`1 ≤ p`) for piecewise linear interpolants on `[a, b]` and
`Set.univ`, uniform convergence and quantitative Wiener–Young $q$-variation approximation
(`1 ≤ p < q`) as `mesh → 0`, and the discontinuous step-function obstruction `halfStep` showing
necessity of continuity for $q$-variation polygonal convergence.

## Main declarations

- `ePVariationOn_piecewiseLinear_Icc_le`, `ePVariationOn_piecewiseLinear_univ`,
  `ePVariationOn_piecewiseLinear_univ_le`, `HasFinitePVariationOn.piecewiseLinear`,
  `pVariationSeminorm_piecewiseLinear_Icc_le`: exact $p$-variation contraction (`1 ≤ p`) on
  `[a, b]` and `Set.univ`.
- `tendstoUniformlyOn_piecewiseLinear`, `pVariationSeminorm_piecewiseLinear_sub_le`,
  `tendsto_pVariationSeminorm_piecewiseLinear_sub`: uniform convergence and Wiener–Young
  $q$-variation approximation (`1 ≤ p < q`) as `mesh → 0`.
- `halfStep`, `ePVariationOn_halfStep_Icc`, `hasFinitePVariationOn_halfStep_Icc`,
  `pVariationSeminorm_halfStep_Icc`, `half_le_pVariationSeminorm_piecewiseLinear_halfStep_sub`,
  `not_tendsto_pVariationSeminorm_piecewiseLinear_halfStep_sub`: step-function obstruction on
  `[0, 1]` showing necessity of continuity for $q$-variation polygonal convergence.

## References

* Aloïs Duguet, Margarida Carvalho, Gabriele Dragotto, Sandra Ulrich Ngueveu, *Computing
  Approximate Nash Equilibria for Integer Programming Games*, arXiv:2402.04250 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal Topology

/-! ### Exact $p$-variation contraction and Wiener–Young $q$-variation convergence -/

section ContractionAndConvergence
variable {a b : ℝ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma monotoneOn_update_Iic {u : ℕ → ℝ} {m j : ℕ} {s : ℝ} (hu : MonotoneOn u (Iic m))
    (hleft : 0 < j → u (j - 1) ≤ s) (hright : j < m → s ≤ u (j + 1)) :
    MonotoneOn (Function.update u j s) (Iic m) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_cases hxj : x = j
    · subst hxj; simp only [Function.update_self, Function.update_of_ne hlt.ne']
      exact (hright (hlt.trans_le hy)).trans
        (hu ((Nat.succ_le_of_lt hlt).trans hy) hy (Nat.succ_le_of_lt hlt))
    · by_cases hyj : y = j
      · subst hyj; simp only [Function.update_of_ne hxj, Function.update_self]
        exact (hu hx ((Nat.sub_le y 1).trans hy) (Nat.le_sub_one_of_lt hlt)).trans
          (hleft (Nat.zero_lt_of_lt hlt))
      · simp only [Function.update_of_ne hxj, Function.update_of_ne hyj]; exact hu hx hy hxy

private lemma monotoneOn_erase_idx_Iic {v : ℕ → ℝ} {m' j : ℕ} (hv : MonotoneOn v (Iic (m' + 1))) :
    MonotoneOn (fun i ↦ if i < j then v i else v (i + 1)) (Iic m') := by
  intro x hx y hy hxy
  rw [mem_Iic] at hx hy; dsimp only
  split_ifs with hxj hyj hyj
  · exact hv (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) hxy
  · exact hv (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
  · omega
  · exact hv (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)

private lemma sum_edist_rpow_erase_dup {M : Type*} [PseudoEMetricSpace M] (g : ℕ → M) {m' j : ℕ}
    (hj : j < m' + 1) {p : ℝ} (hp : 0 < p) (hdup : g j = g (j + 1)) :
    (∑ i ∈ Finset.range (m' + 1), edist (g (i + 1)) (g i) ^ p) =
      ∑ i ∈ Finset.range m',
        edist ((fun k ↦ if k < j then g k else g (k + 1)) (i + 1))
          ((fun k ↦ if k < j then g k else g (k + 1)) i) ^ p := by
  let g' : ℕ → M := fun k ↦ if k < j then g k else g (k + 1)
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (g (i + 1)) (g i) ^ p) (m' + 1),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ edist (g' (i + 1)) (g' i) ^ p) m']
  let j₀ : Fin (m' + 1) := ⟨j, hj⟩
  rw [Fin.sum_univ_succAbove _ j₀]
  have hj₀ : edist (g ((j₀ : ℕ) + 1)) (g j₀) ^ p = 0 := by
    simp [j₀, ← hdup, ENNReal.zero_rpow_of_pos hp]
  rw [hj₀, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < j
  · have hsa : (j₀.succAbove i : ℕ) = i :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt j₀ i (Fin.lt_def.mpr hi))
    have h1 : g' i = g i := by simp [g', hi]
    have h2 : g' (i + 1) = g (i + 1) := by
      by_cases hi1 : (i : ℕ) + 1 < j
      · simp [g', hi1]
      · simp [g', show (i : ℕ) + 1 = j by omega, ← hdup]
    rw [hsa, h1, h2]
  · have hsa : (j₀.succAbove i : ℕ) = i + 1 :=
      congrArg Fin.val (Fin.succAbove_of_le_castSucc j₀ i (Fin.le_def.mpr (not_lt.mp hi)))
    rw [hsa, show g' i = g (i + 1) by simp [g', hi],
      show g' (i + 1) = g (i + 1 + 1) by simp [g', show ¬ (i : ℕ) + 1 < j by omega]]

private lemma exists_subinterval_of_notMem_range_pts (P : IntervalSubdivision a b) {u : ℕ → ℝ}
    {m j : ℕ} (hu : MonotoneOn u (Iic m)) (hmem : ∀ i ≤ m, u i ∈ Icc a b)
    (hpts : ∀ i < j, u i ∈ range P.pts) (hj : j ≤ m) (huj : u j ∉ range P.pts) :
    ∃ r : Fin P.n, u j ∈ Icc (P.pts r.castSucc) (P.pts r.succ) ∧
      (0 < j → u (j - 1) ≤ P.pts r.castSucc) := by
  obtain ⟨r, hr⟩ := P.exists_mem_Icc (hmem j hj)
  refine ⟨r, hr, fun hpos ↦ ?_⟩
  obtain ⟨idx, hidx⟩ := hpts (j - 1) (Nat.sub_lt hpos zero_lt_one)
  have hle : P.pts idx ≤ u j := hidx ▸ hu ((Nat.sub_le j 1).trans hj) hj (Nat.sub_le j 1)
  have hlt : P.pts idx < P.pts r.succ :=
    (hle.trans hr.2).lt_of_ne fun heq ↦ huj ⟨r.succ, (le_antisymm hr.2 (heq ▸ hle)).symm⟩
  exact hidx ▸ P.monotone (Fin.le_castSucc_iff.mpr (P.monotone.reflect_lt hlt))

private lemma piecewiseLinear_eq_combo_of_mem_Icc (P : IntervalSubdivision a b) (γ : ℝ → E)
    {r : Fin P.n} {A B t : ℝ} (hA : A ∈ Icc (P.pts r.castSucc) (P.pts r.succ))
    (hB : B ∈ Icc (P.pts r.castSucc) (P.pts r.succ)) (ht : t ∈ Icc A B) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      P.piecewiseLinear γ t =
        (1 - c) • P.piecewiseLinear γ A + c • P.piecewiseLinear γ B := by
  have ht_sub : t ∈ Icc (P.pts r.castSucc) (P.pts r.succ) := ⟨hA.1.trans ht.1, ht.2.trans hB.2⟩
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hAB
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rcases le_antisymm ht.2 ht.1 with rfl; simp
  · have hBA : 0 < B - A := sub_pos.mpr hAB
    let c : ℝ := (t - A) / (B - A)
    refine ⟨c, ⟨div_nonneg (sub_nonneg.mpr ht.1) hBA.le,
      (div_le_one hBA).mpr (sub_le_sub_right ht.2 A)⟩, ?_⟩
    rw [P.piecewiseLinear_eq_lineMap γ r ht_sub, P.piecewiseLinear_eq_lineMap γ r hA,
      P.piecewiseLinear_eq_lineMap γ r hB]
    simp only [AffineMap.lineMap_apply_module']
    have haff : ∀ (uA uB : ℝ) (x d : E),
        (1 - c) • (uA • d + x) + c • (uB • d + x) = ((1 - c) * uA + c * uB) • d + x := by
      intro uA uB x d
      rw [smul_add, smul_add, add_add_add_comm, smul_smul, smul_smul, ← add_smul, ← add_smul,
        sub_add_cancel, one_smul]
    rw [haff]; congr 2
    have hBA_ne : B - A ≠ 0 := hBA.ne'
    dsimp only [c]; field_simp; ring

private lemma dist_combo_rpow_le {vA vB z : E} {c p : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hp : 1 ≤ p) :
    dist ((1 - c) • vA + c • vB) z ^ p ≤ (1 - c) * dist vA z ^ p + c * dist vB z ^ p := by
  have hc0 : 0 ≤ c := hc.1
  have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have hsub : (1 - c) • vA + c • vB - z = (1 - c) • (vA - z) + c • (vB - z) := by
    have hz : z = (1 - c) • z + c • z := by rw [← add_smul, sub_add_cancel, one_smul]
    conv_lhs => rw [hz]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  have hdist : dist ((1 - c) • vA + c • vB) z ≤ (1 - c) * dist vA z + c * dist vB z := by
    rw [dist_eq_norm, hsub, dist_eq_norm, dist_eq_norm]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc0])
  exact (Real.rpow_le_rpow dist_nonneg hdist (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).2 (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr dist_nonneg) hc1 hc0
      (sub_add_cancel 1 c))

private lemma sum_edist_rpow_le_combo_update (g : ℕ → E) (m j : ℕ) (vA vB : E) {c p : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hp : 1 ≤ p) (hgj : g j = (1 - c) • vA + c • vB) :
    (∑ i ∈ Finset.range m, edist (g (i + 1)) (g i) ^ p) ≤
      ENNReal.ofReal (1 - c) *
        (∑ i ∈ Finset.range m,
          edist (Function.update g j vA (i + 1)) (Function.update g j vA i) ^ p) +
      ENNReal.ofReal c *
        (∑ i ∈ Finset.range m,
          edist (Function.update g j vB (i + 1)) (Function.update g j vB i) ^ p) := by
  let gA := Function.update g j vA
  let gB := Function.update g j vB
  have hpt : ∀ i : ℕ, g i = (1 - c) • gA i + c • gB i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp [gA, gB, hgj]
    · simp [gA, gB, hij, ← add_smul]
  have hterm : ∀ i : ℕ, edist (g (i + 1)) (g i) ^ p ≤
      ENNReal.ofReal (1 - c) * edist (gA (i + 1)) (gA i) ^ p +
        ENNReal.ofReal c * edist (gB (i + 1)) (gB i) ^ p := fun i ↦ by
    have hdiff : g (i + 1) - g i = (1 - c) • (gA (i + 1) - gA i) + c • (gB (i + 1) - gB i) := by
      rw [hpt (i + 1), hpt i, smul_sub, smul_sub, add_sub_add_comm]
    have hreal : dist (g (i + 1)) (g i) ^ p ≤
        (1 - c) * dist (gA (i + 1)) (gA i) ^ p + c * dist (gB (i + 1)) (gB i) ^ p := by
      simpa only [dist_zero_right, ← hdiff, ← dist_eq_norm] using
        dist_combo_rpow_le (vA := gA (i + 1) - gA i) (vB := gB (i + 1) - gB i) (z := 0) hc hp
    have henn := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hc.2) (Real.rpow_nonneg dist_nonneg p))
      (mul_nonneg hc.1 (Real.rpow_nonneg dist_nonneg p)),
      ENNReal.ofReal_mul (sub_nonneg.mpr hc.2), ENNReal.ofReal_mul hc.1] at henn
    simpa only [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (zero_le_one.trans hp)]
      using henn
  calc ∑ i ∈ Finset.range m, edist (g (i + 1)) (g i) ^ p
      ≤ ∑ i ∈ Finset.range m,
          (ENNReal.ofReal (1 - c) * edist (gA (i + 1)) (gA i) ^ p +
            ENNReal.ofReal c * edist (gB (i + 1)) (gB i) ^ p) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal (1 - c) * (∑ i ∈ Finset.range m, edist (gA (i + 1)) (gA i) ^ p) +
          ENNReal.ofReal c * (∑ i ∈ Finset.range m, edist (gB (i + 1)) (gB i) ^ p) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma update_mem_Icc_of_mem_subinterval (P : IntervalSubdivision a b) {m : ℕ} (j : ℕ)
    {u : ℕ → ℝ} {r : Fin P.n} {s : ℝ} (hmem : ∀ i ≤ m, u i ∈ Icc a b)
    (hs : s ∈ Icc (P.pts r.castSucc) (P.pts r.succ)) :
    ∀ i ≤ m, Function.update u j s i ∈ Icc a b := fun i hi ↦ by
  by_cases hij : i = j
  · subst hij; simp only [Function.update_self]
    exact ⟨(P.pts_mem_Icc r.castSucc).1.trans hs.1, hs.2.trans (P.pts_mem_Icc r.succ).2⟩
  · simp [hij, hmem i hi]

private lemma forall_lt_succ_update_mem_range_pts (P : IntervalSubdivision a b) {j : ℕ} {u : ℕ → ℝ}
    {s : ℝ} (hpts : ∀ i < j, u i ∈ range P.pts) (hs : s ∈ range P.pts) :
    ∀ i < j + 1, Function.update u j s i ∈ range P.pts := fun i hi ↦ by
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
  · simpa [hlt.ne] using hpts i hlt
  · simpa using hs

private lemma right_endpoint_mem_Icc (P : IntervalSubdivision a b) {m j : ℕ} {u : ℕ → ℝ}
    {r : Fin P.n} (hu : MonotoneOn u (Iic m)) (hj : j ≤ m)
    (hr : u j ∈ Icc (P.pts r.castSucc) (P.pts r.succ)) :
    (if j < m then min (u (j + 1)) (P.pts r.succ) else P.pts r.succ) ∈
      Icc (P.pts r.castSucc) (P.pts r.succ) := by
  split_ifs with hjm
  · exact ⟨le_min (hr.1.trans (hu hj (Nat.succ_le_of_lt hjm) (Nat.le_succ j)))
      (P.pts_castSucc_le_succ r), min_le_right _ _⟩
  · exact ⟨P.pts_castSucc_le_succ r, le_rfl⟩

private lemma sum_edist_rpow_piecewiseLinear_update_right_le (P : IntervalSubdivision a b)
    (γ : ℝ → E) {p : ℝ} (hp : 1 ≤ p) {k m j : ℕ} {u : ℕ → ℝ} {r : Fin P.n}
    (ih : ∀ (m' j' : ℕ) (u' : ℕ → ℝ), j' + k = m' + 1 → MonotoneOn u' (Iic m') →
      (∀ i ≤ m', u' i ∈ Icc a b) → (∀ i < j', u' i ∈ range P.pts) →
      (∑ i ∈ Finset.range m',
        edist (P.piecewiseLinear γ (u' (i + 1))) (P.piecewiseLinear γ (u' i)) ^ p) ≤
        ePVariationOn p γ (Icc a b))
    (hjk : j + (k + 1) = m + 1) (hu : MonotoneOn u (Iic m)) (hmem : ∀ i ≤ m, u i ∈ Icc a b)
    (hpts : ∀ i < j, u i ∈ range P.pts) (hj : j ≤ m)
    (hr : u j ∈ Icc (P.pts r.castSucc) (P.pts r.succ))
    (hleft : 0 < j → u (j - 1) ≤ P.pts r.castSucc) :
    (∑ i ∈ Finset.range m,
      edist (P.piecewiseLinear γ
          (Function.update u j
            (if j < m then min (u (j + 1)) (P.pts r.succ) else P.pts r.succ) (i + 1)))
        (P.piecewiseLinear γ
          (Function.update u j
            (if j < m then min (u (j + 1)) (P.pts r.succ) else P.pts r.succ) i)) ^ p) ≤
      ePVariationOn p γ (Icc a b) := by
  let B := if j < m then min (u (j + 1)) (P.pts r.succ) else P.pts r.succ
  have hB_sub : B ∈ Icc (P.pts r.castSucc) (P.pts r.succ) := right_endpoint_mem_Icc P hu hj hr
  have hB_mono : MonotoneOn (Function.update u j B) (Iic m) :=
    monotoneOn_update_Iic hu (fun hpos ↦ (hleft hpos).trans hB_sub.1) fun hjm ↦ by simp [B, hjm]
  have hB_mem := update_mem_Icc_of_mem_subinterval P j hmem hB_sub
  by_cases hB_pts : B ∈ range P.pts
  · exact ih m (j + 1) (Function.update u j B) (by omega) hB_mono hB_mem
      (forall_lt_succ_update_mem_range_pts P hpts hB_pts)
  · have hjm : j < m := by by_contra hnot; exact hB_pts ⟨r.succ, by simp [B, hnot]⟩
    have hB_eq : B = u (j + 1) := by
      have hgt : ¬ P.pts r.succ ≤ u (j + 1) :=
        fun h ↦ hB_pts ⟨r.succ, by simp [B, hjm, min_eq_right h]⟩
      simp [B, hjm, min_eq_left (le_of_not_ge hgt)]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [sum_edist_rpow_erase_dup (fun i ↦ P.piecewiseLinear γ (Function.update u j B i)) hjm
      (zero_lt_one.trans_le hp) (by simp [hB_eq])]
    let u'' : ℕ → ℝ := fun i ↦
      if i < j then Function.update u j B i else Function.update u j B (i + 1)
    have hu''_eq : ∀ i,
        (if i < j then P.piecewiseLinear γ (Function.update u j B i)
          else P.piecewiseLinear γ (Function.update u j B (i + 1))) =
        P.piecewiseLinear γ (u'' i) := fun i ↦ by dsimp only [u'']; split_ifs <;> rfl
    simp_rw [hu''_eq]
    refine ih m' j u'' (by omega) (monotoneOn_erase_idx_Iic hB_mono) (fun i hi ↦ ?_)
      (fun i hi ↦ by dsimp only [u'']; simp [hi, hi.ne, hpts i hi])
    dsimp only [u'']; split_ifs <;> [exact hB_mem i (by omega); exact hB_mem (i + 1) (by omega)]

private lemma sum_edist_rpow_piecewiseLinear_le_aux (P : IntervalSubdivision a b) (γ : ℝ → E)
    {p : ℝ} (hp : 1 ≤ p) :
    ∀ (k m j : ℕ) (u : ℕ → ℝ), j + k = m + 1 → MonotoneOn u (Iic m) →
      (∀ i ≤ m, u i ∈ Icc a b) → (∀ i < j, u i ∈ range P.pts) →
      (∑ i ∈ Finset.range m,
        edist (P.piecewiseLinear γ (u (i + 1))) (P.piecewiseLinear γ (u i)) ^ p) ≤
        ePVariationOn p γ (Icc a b)
  | 0, m, j, u, hjk, hu, hmem, hpts => by
    have heq : ∀ i ∈ Finset.range m,
        edist (P.piecewiseLinear γ (u (i + 1))) (P.piecewiseLinear γ (u i)) ^ p =
          edist (γ (u (i + 1))) (γ (u i)) ^ p := fun i hi ↦ by
      have hi_lt : i < m := Finset.mem_range.mp hi
      obtain ⟨r₁, hr₁⟩ := hpts i (by omega)
      obtain ⟨r₂, hr₂⟩ := hpts (i + 1) (by omega)
      rw [← hr₁, ← hr₂, P.piecewiseLinear_pts, P.piecewiseLinear_pts]
    rw [Finset.sum_congr rfl heq]
    exact ePVariationOn.sum_le_of_monotoneOn_Iic hu hmem
  | k + 1, m, j, u, hjk, hu, hmem, hpts => by
    have hj : j ≤ m := by omega
    by_cases huj : u j ∈ range P.pts
    · refine sum_edist_rpow_piecewiseLinear_le_aux P γ hp k m (j + 1) u (by omega) hu hmem
        fun i hi ↦ ?_
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hpts i hlt
      · exact huj
    · obtain ⟨r, hr, hleft⟩ := exists_subinterval_of_notMem_range_pts P hu hmem hpts hj huj
      let A := P.pts r.castSucc
      let B := if j < m then min (u (j + 1)) (P.pts r.succ) else P.pts r.succ
      have hA_sub : A ∈ Icc (P.pts r.castSucc) (P.pts r.succ) := ⟨le_rfl, P.pts_castSucc_le_succ r⟩
      have hB_sub : B ∈ Icc (P.pts r.castSucc) (P.pts r.succ) := right_endpoint_mem_Icc P hu hj hr
      have huj_AB : u j ∈ Icc A B := by
        refine ⟨hr.1, ?_⟩; dsimp only [B]; split_ifs with hjm
        · exact le_min (hu hj (Nat.succ_le_of_lt hjm) (Nat.le_succ j)) hr.2
        · exact hr.2
      obtain ⟨c, hc, hcombo⟩ := piecewiseLinear_eq_combo_of_mem_Icc P γ hA_sub hB_sub huj_AB
      have hsum_le := sum_edist_rpow_le_combo_update (fun i ↦ P.piecewiseLinear γ (u i)) m j
        (P.piecewiseLinear γ A) (P.piecewiseLinear γ B) hc hp hcombo
      have hupd : ∀ s : ℝ,
          Function.update (fun i ↦ P.piecewiseLinear γ (u i)) j (P.piecewiseLinear γ s) =
            fun i ↦ P.piecewiseLinear γ (Function.update u j s i) :=
        fun s ↦ (Function.comp_update (P.piecewiseLinear γ) u j s).symm
      rw [hupd A, hupd B] at hsum_le
      have hSA : (∑ i ∈ Finset.range m,
          edist (P.piecewiseLinear γ (Function.update u j A (i + 1)))
            (P.piecewiseLinear γ (Function.update u j A i)) ^ p) ≤
            ePVariationOn p γ (Icc a b) :=
        sum_edist_rpow_piecewiseLinear_le_aux P γ hp k m (j + 1) (Function.update u j A) (by omega)
          (monotoneOn_update_Iic hu hleft
            fun hjm ↦ hr.1.trans (hu hj (Nat.succ_le_of_lt hjm) (Nat.le_succ j)))
          (update_mem_Icc_of_mem_subinterval P j hmem hA_sub)
          (forall_lt_succ_update_mem_range_pts P hpts ⟨r.castSucc, rfl⟩)
      have hSB := sum_edist_rpow_piecewiseLinear_update_right_le P γ hp
        (sum_edist_rpow_piecewiseLinear_le_aux P γ hp k) hjk hu hmem hpts hj hr hleft
      calc ∑ i ∈ Finset.range m,
            edist (P.piecewiseLinear γ (u (i + 1))) (P.piecewiseLinear γ (u i)) ^ p
          ≤ ENNReal.ofReal (1 - c) * ePVariationOn p γ (Icc a b) +
              ENNReal.ofReal c * ePVariationOn p γ (Icc a b) :=
            hsum_le.trans (add_le_add (mul_le_mul_right hSA _) (mul_le_mul_right hSB _))
        _ = ePVariationOn p γ (Icc a b) := by
            rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hc.2) hc.1, sub_add_cancel,
              ENNReal.ofReal_one, one_mul]

/-- **Exact $p$-variation contraction (`1 ≤ p`).** For every finite subdivision `P` of `[a, b]` and
every curve `γ : ℝ → E`, `ePVariationOn p (P.piecewiseLinear γ) (Set.Icc a b)` does not exceed
`ePVariationOn p γ (Set.Icc a b)`. -/
theorem ePVariationOn_piecewiseLinear_Icc_le (P : IntervalSubdivision a b) (γ : ℝ → E) {p : ℝ}
    (hp : 1 ≤ p) :
    ePVariationOn p (P.piecewiseLinear γ) (Icc a b) ≤ ePVariationOn p γ (Icc a b) :=
  ePVariationOn_le_iff.mpr fun m u hu hmem ↦
    sum_edist_rpow_piecewiseLinear_le_aux P γ hp (m + 1) m 0 u (zero_add (m + 1)) hu hmem
      fun i hi ↦ (Nat.not_lt_zero i hi).elim

/-- Because `P.piecewiseLinear γ` is constant on `(-∞, a]` and `[b, ∞)`, its global extended
$p$-variation on `Set.univ` equals its extended $p$-variation on `Set.Icc a b`. -/
@[simp]
theorem ePVariationOn_piecewiseLinear_univ (P : IntervalSubdivision a b) (γ : ℝ → E) (p : ℝ) :
    ePVariationOn p (P.piecewiseLinear γ) univ =
      ePVariationOn p (P.piecewiseLinear γ) (Icc a b) := by
  let φ : ℝ → ℝ := fun t ↦ projIcc a b P.hab t
  have hcomp : P.piecewiseLinear γ ∘ φ = P.piecewiseLinear γ :=
    funext fun t ↦ P.piecewiseLinear_projIcc γ t
  have himg : φ '' univ = Icc a b :=
    Subset.antisymm (fun _ ⟨t, _, ht⟩ ↦ ht ▸ (projIcc a b P.hab t).property) fun t ht ↦
      ⟨t, mem_univ t, congrArg Subtype.val (projIcc_of_mem P.hab ht)⟩
  have hmono : MonotoneOn φ univ := fun _ _ _ _ hxy ↦
    Subtype.coe_le_coe.mpr (monotone_projIcc P.hab hxy)
  conv_lhs => rw [← hcomp]
  rw [ePVariationOn.comp_eq_of_monotoneOn (P.piecewiseLinear γ) φ hmono, himg]

/-- Global $p$-variation contraction on `Set.univ` (`1 ≤ p`): `ePVariationOn` of `P.piecewiseLinear`
on all of `ℝ` is bounded by `ePVariationOn p γ (Set.Icc a b)`. -/
theorem ePVariationOn_piecewiseLinear_univ_le (P : IntervalSubdivision a b) (γ : ℝ → E) {p : ℝ}
    (hp : 1 ≤ p) :
    ePVariationOn p (P.piecewiseLinear γ) univ ≤ ePVariationOn p γ (Icc a b) := by
  rw [ePVariationOn_piecewiseLinear_univ]
  exact ePVariationOn_piecewiseLinear_Icc_le P γ hp

/-- Piecewise linear interpolation preserves `HasFinitePVariationOn` on `[a, b]` for `1 ≤ p`. -/
theorem HasFinitePVariationOn.piecewiseLinear {γ : ℝ → E} {p : ℝ}
    (hγ : HasFinitePVariationOn p γ (Icc a b)) (hp : 1 ≤ p) (P : IntervalSubdivision a b) :
    HasFinitePVariationOn p (P.piecewiseLinear γ) (Icc a b) :=
  hasFinitePVariationOn_iff.mpr <|
    ne_top_of_le_ne_top (hasFinitePVariationOn_iff.mp hγ)
      (ePVariationOn_piecewiseLinear_Icc_le P γ hp)

/-- Real $p$-variation seminorm contraction (`1 ≤ p`, `HasFinitePVariationOn p γ (Set.Icc a b)`). -/
theorem pVariationSeminorm_piecewiseLinear_Icc_le (P : IntervalSubdivision a b) {γ : ℝ → E} {p : ℝ}
    (hp : 1 ≤ p) (hγ : HasFinitePVariationOn p γ (Icc a b)) :
    pVariationSeminorm p (P.piecewiseLinear γ) (Icc a b) ≤ pVariationSeminorm p γ (Icc a b) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [pVariationSeminorm_def, pVariationSeminorm_def]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp hγ)
      (ePVariationOn_piecewiseLinear_Icc_le P γ hp))
    (one_div_nonneg.mpr hp0.le)

private lemma dist_piecewiseLinear_le_of_mem_Icc (P : IntervalSubdivision a b) (γ : ℝ → E)
    (i : Fin P.n) {t : ℝ} (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    dist (P.piecewiseLinear γ t) (γ t) ≤
      max (dist (γ (P.pts i.castSucc)) (γ t)) (dist (γ (P.pts i.succ)) (γ t)) := by
  rw [P.piecewiseLinear_eq_lineMap γ i ht]
  exact Metric.mem_closedBall.mp
    ((convex_closedBall (γ t) _).lineMap_mem
      (Metric.mem_closedBall.mpr (le_max_left _ _))
      (Metric.mem_closedBall.mpr (le_max_right _ _))
      (P.subintervalRatio_mem_Icc i ht))

private lemma exists_mesh_lt_dist_piecewiseLinear_lt {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : IntervalSubdivision a b, P.mesh < δ →
      ∀ t ∈ Icc a b, dist (P.piecewiseLinear γ t) (γ t) < ε := by
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) ε hε
  refine ⟨δ, hδ, fun P hP t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := P.exists_mem_Icc ht
  have h1 : dist (γ (P.pts i.castSucc)) (γ t) < ε := by
    apply hdist (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc) t ht
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi.1)]
    exact (sub_le_sub_right hi.2 _).trans_lt ((P.sub_le_mesh i).trans_lt hP)
  have h2 : dist (γ (P.pts i.succ)) (γ t) < ε := by
    apply hdist (P.pts i.succ) (P.pts_mem_Icc i.succ) t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.2)]
    exact (sub_le_sub_left hi.1 _).trans_lt ((P.sub_le_mesh i).trans_lt hP)
  exact (dist_piecewiseLinear_le_of_mem_Icc P γ i hi).trans_lt (max_lt h1 h2)

/-- **Uniform convergence of piecewise linear interpolants.** If `γ` is continuous on `[a, b]` and
the meshes `(P k).mesh` converge to `0` along `l`, then `(P k).piecewiseLinear γ` converges
uniformly to `γ` on `Set.Icc a b`. -/
theorem tendstoUniformlyOn_piecewiseLinear {ι : Type*} {l : Filter ι}
    {P : ι → IntervalSubdivision a b} {γ : ℝ → E} (hcont : ContinuousOn γ (Icc a b))
    (hmesh : Tendsto (fun k ↦ (P k).mesh) l (𝓝 0)) :
    TendstoUniformlyOn (fun k ↦ (P k).piecewiseLinear γ) γ l (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hP⟩ := exists_mesh_lt_dist_piecewiseLinear_lt hcont hε
  filter_upwards [hmesh.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk t ht
  have hlt : (P k).mesh < δ := by
    simpa only [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (P k).mesh_nonneg] using hk
  rw [dist_comm]
  exact hP (P k) hlt t ht

/-- Quantitative Wiener–Young interpolation bound (`1 ≤ p ≤ q`): if `dist (P.piecewiseLinear γ t)
(γ t) ≤ ε` across `Set.Icc a b`, then `‖P.piecewiseLinear γ - γ‖_{q-var, [a, b]}` is bounded by
`(2 * ε) ^ (1 - p / q) * (2 * ‖γ‖_{p-var, [a, b]}) ^ (p / q)`. -/
theorem pVariationSeminorm_piecewiseLinear_sub_le (P : IntervalSubdivision a b) {γ : ℝ → E}
    {p q ε : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hε : 0 ≤ ε)
    (hvar : HasFinitePVariationOn p γ (Icc a b))
    (hunif : ∀ t ∈ Icc a b, dist (P.piecewiseLinear γ t) (γ t) ≤ ε) :
    pVariationSeminorm q (P.piecewiseLinear γ - γ) (Icc a b) ≤
      (2 * ε) ^ (1 - p / q) * (2 * pVariationSeminorm p γ (Icc a b)) ^ (p / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have hP_var : HasFinitePVariationOn p (P.piecewiseLinear γ) (Icc a b) := hvar.piecewiseLinear hp P
  have hΔ_var : HasFinitePVariationOn p (P.piecewiseLinear γ - γ) (Icc a b) := hP_var.sub hvar hp
  have hΔ_p : pVariationSeminorm p (P.piecewiseLinear γ - γ) (Icc a b) ≤
      2 * pVariationSeminorm p γ (Icc a b) :=
    calc pVariationSeminorm p (P.piecewiseLinear γ - γ) (Icc a b)
        ≤ pVariationSeminorm p (P.piecewiseLinear γ) (Icc a b) +
            pVariationSeminorm p γ (Icc a b) := pVariationSeminorm_sub_le hp hP_var hvar
      _ ≤ pVariationSeminorm p γ (Icc a b) + pVariationSeminorm p γ (Icc a b) :=
          add_le_add (pVariationSeminorm_piecewiseLinear_Icc_le P hp hvar) le_rfl
      _ = 2 * pVariationSeminorm p γ (Icc a b) := (two_mul _).symm
  have hΔ_dist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist ((P.piecewiseLinear γ - γ) x) ((P.piecewiseLinear γ - γ) y) ≤ 2 * ε := by
    intro x hx y hy
    calc dist ((P.piecewiseLinear γ - γ) x) ((P.piecewiseLinear γ - γ) y)
        = ‖(P.piecewiseLinear γ x - γ x) - (P.piecewiseLinear γ y - γ y)‖ := dist_eq_norm _ _
      _ ≤ ‖P.piecewiseLinear γ x - γ x‖ + ‖P.piecewiseLinear γ y - γ y‖ := norm_sub_le _ _
      _ = dist (P.piecewiseLinear γ x) (γ x) + dist (P.piecewiseLinear γ y) (γ y) := by
          rw [dist_eq_norm, dist_eq_norm]
      _ ≤ ε + ε := add_le_add (hunif x hx) (hunif y hy)
      _ = 2 * ε := (two_mul ε).symm
  exact (pVariationSeminorm_le_of_dist_le hp_pos hpq hΔ_var hΔ_dist).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pVariationSeminorm_nonneg p _ _) hΔ_p (div_nonneg hp_pos.le hq_pos.le))
      (Real.rpow_nonneg (mul_nonneg zero_le_two hε) _))

/-- **Wiener–Young $q$-variation convergence (`1 ≤ p < q`).** If `γ : ℝ → E` is continuous and of
finite $p$-variation on `[a, b]` and `(P k).mesh → 0` along `l`, then
`pVariationSeminorm q ((P k).piecewiseLinear γ - γ) (Set.Icc a b) → 0`. -/
theorem tendsto_pVariationSeminorm_piecewiseLinear_sub {ι : Type*} {l : Filter ι} {p q : ℝ}
    {P : ι → IntervalSubdivision a b} {γ : ℝ → E} (hp : 1 ≤ p) (hpq : p < q)
    (hcont : ContinuousOn γ (Icc a b)) (hvar : HasFinitePVariationOn p γ (Icc a b))
    (hmesh : Tendsto (fun k ↦ (P k).mesh) l (𝓝 0)) :
    Tendsto (fun k ↦ pVariationSeminorm q ((P k).piecewiseLinear γ - γ) (Icc a b)) l (𝓝 0) := by
  have hq_pos : 0 < q := (zero_lt_one.trans_le hp).trans hpq
  have hexp : 0 < 1 - p / q := sub_pos.mpr ((div_lt_one hq_pos).mpr hpq)
  let K : ℝ := (2 * pVariationSeminorm p γ (Icc a b)) ^ (p / q)
  have hK : 0 ≤ K :=
    Real.rpow_nonneg (mul_nonneg zero_le_two (pVariationSeminorm_nonneg p γ (Icc a b))) _
  let Φ : ℝ → ℝ := fun η ↦ (2 * η) ^ (1 - p / q) * K
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow hexp.ne']
  have hΦ_cont : ContinuousAt Φ 0 :=
    ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hexp.le)).mul continuousAt_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hΦ_cont ε hε)
  have hr2 : 0 < r / 2 := half_pos hr
  have hΦ_lt : Φ (r / 2) < ε := by
    have hdist : dist (Φ (r / 2)) (Φ 0) < ε := hball (by
      rw [Real.dist_0_eq_abs, abs_of_pos hr2]; exact half_lt_self hr)
    have hΦ_nonneg : 0 ≤ Φ (r / 2) :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hr2.le) _) hK
    rwa [hΦ0, Real.dist_0_eq_abs, abs_of_nonneg hΦ_nonneg] at hdist
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_piecewiseLinear hcont hmesh)
    (r / 2) hr2
  filter_upwards [hunif] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (pVariationSeminorm_nonneg q _ _)]
  refine (pVariationSeminorm_piecewiseLinear_sub_le (P k) hp hpq.le hr2.le hvar
    fun t ht ↦ ?_).trans_lt hΦ_lt
  rw [dist_comm]; exact (hk t ht).le

end ContractionAndConvergence

/-! ### Discontinuous step-function obstruction -/

/-- The indicator step function `1_{[1/2, ∞)} : ℝ → ℝ` jumping from `0` to `1` at `t = 1 / 2`. -/
noncomputable def halfStep : ℝ → ℝ := Set.indicator (Ici (1 / 2 : ℝ)) 1

/-- Explicit unfolding of `halfStep`. -/
theorem halfStep_def : halfStep = Set.indicator (Ici (1 / 2 : ℝ)) 1 := by rfl

/-- For `t < 1 / 2`, `halfStep t` vanishes. -/
@[grind =] theorem halfStep_of_lt {t : ℝ} (ht : t < 1 / 2) : halfStep t = 0 :=
  indicator_of_notMem (not_le.mpr ht) 1

/-- For `1 / 2 ≤ t`, `halfStep t` equals `1`. -/
@[grind =] theorem halfStep_of_le {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : halfStep t = 1 :=
  indicator_of_mem ht 1

/-- For `t < 2⁻¹`, `halfStep t` vanishes. -/
@[simp, grind =] theorem halfStep_of_lt_inv {t : ℝ} (ht : t < 2⁻¹) : halfStep t = 0 :=
  halfStep_of_lt (by simpa only [one_div] using ht)

/-- For `2⁻¹ ≤ t`, `halfStep t` equals `1`. -/
@[simp, grind =] theorem halfStep_of_inv_le {t : ℝ} (ht : (2 : ℝ)⁻¹ ≤ t) : halfStep t = 1 :=
  halfStep_of_le (by simpa only [one_div] using ht)

/-- For every `0 < p`, the extended $p$-variation of `halfStep` on `[0, 1]` equals `1`. -/
@[simp]
theorem ePVariationOn_halfStep_Icc {p : ℝ} (hp : 0 < p) :
    ePVariationOn p halfStep (Icc 0 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine ePVariationOn_le_iff.mpr fun m u hu _ ↦ ?_
    let S := (Finset.range m).filter fun i ↦ u i < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ u (i + 1)
    have hout : ∀ i ∈ Finset.range m, i ∉ S →
        edist (halfStep (u (i + 1))) (halfStep (u i)) ^ p = 0 := fun i hi hiS ↦ by
      have him : i < m := Finset.mem_range.mp hi
      have heq : halfStep (u (i + 1)) = halfStep (u i) := by
        by_cases h1 : u i < (1 / 2 : ℝ)
        · have h2 : u (i + 1) < (1 / 2 : ℝ) := by
            by_contra hnot; exact hiS (Finset.mem_filter.mpr ⟨hi, h1, not_lt.mp hnot⟩)
          rw [halfStep_of_lt h2, halfStep_of_lt h1]
        · have h1' : (1 / 2 : ℝ) ≤ u i := not_lt.mp h1
          have h2' : (1 / 2 : ℝ) ≤ u (i + 1) :=
            h1'.trans (hu him.le (Nat.succ_le_of_lt him) (Nat.le_succ i))
          rw [halfStep_of_le h2', halfStep_of_le h1']
      simp [heq, ENNReal.zero_rpow_of_pos hp]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hout]
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      obtain ⟨him, hi1, hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjm, hj1, hj2⟩ := Finset.mem_filter.mp hj
      have him' : i < m := Finset.mem_range.mp him
      have hjm' : j < m := Finset.mem_range.mp hjm
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact absurd (hi2.trans (hu ((Nat.succ_le_of_lt hlt).trans hjm'.le)
          hjm'.le (Nat.succ_le_of_lt hlt))) (not_le_of_gt hj1)
      · rfl
      · exact absurd (hj2.trans (hu ((Nat.succ_le_of_lt hlt).trans him'.le)
          him'.le (Nat.succ_le_of_lt hlt))) (not_le_of_gt hi1)
    have hterm : ∀ i ∈ S, edist (halfStep (u (i + 1))) (halfStep (u i)) ^ p ≤ 1 := fun i hi ↦ by
      obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hi
      simp [halfStep_of_lt hi1, halfStep_of_le hi2]
    calc ∑ i ∈ S, edist (halfStep (u (i + 1))) (halfStep (u i)) ^ p
        ≤ S.card • (1 : ℝ≥0∞) := Finset.sum_le_card_nsmul S _ 1 hterm
      _ ≤ 1 := by interval_cases S.card <;> simp
  · have hlow := edist_rpow_le_ePVariationOn (p := p) (f := halfStep)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    simpa [halfStep_of_lt (show (0 : ℝ) < 1 / 2 by norm_num),
      halfStep_of_le (show (1 / 2 : ℝ) ≤ 1 by norm_num)] using hlow

/-- `halfStep` has finite $p$-variation on `[0, 1]` for every `0 < p`. -/
theorem hasFinitePVariationOn_halfStep_Icc {p : ℝ} (hp : 0 < p) :
    HasFinitePVariationOn p halfStep (Icc 0 1) := by
  simp [ePVariationOn_halfStep_Icc hp]

/-- For every `0 < p`, the real $p$-variation seminorm of `halfStep` on `[0, 1]` equals `1`. -/
@[simp]
theorem pVariationSeminorm_halfStep_Icc {p : ℝ} (hp : 0 < p) :
    pVariationSeminorm p halfStep (Icc 0 1) = 1 := by
  rw [pVariationSeminorm_def, ePVariationOn_halfStep_Icc hp, ENNReal.toReal_one, Real.one_rpow]

/-- **Discontinuous step-function obstruction.** For every finite subdivision `P` of `[0, 1]` and
every `1 ≤ q`, `1 / 2 ≤ pVariationSeminorm q (P.piecewiseLinear halfStep - halfStep)
(Set.Icc 0 1)`. -/
theorem half_le_pVariationSeminorm_piecewiseLinear_halfStep_sub (P : IntervalSubdivision 0 1)
    {q : ℝ} (hq : 1 ≤ q) :
    (1 / 2 : ℝ) ≤ pVariationSeminorm q (P.piecewiseLinear halfStep - halfStep) (Icc 0 1) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hvar : HasFinitePVariationOn q halfStep (Icc 0 1) := hasFinitePVariationOn_halfStep_Icc hq0
  have hΔ_var : HasFinitePVariationOn q (P.piecewiseLinear halfStep - halfStep) (Icc 0 1) :=
    (hvar.piecewiseLinear hq P).sub hvar hq
  obtain ⟨r, hr1, hr2⟩ := P.exists_pts_castSucc_lt_and_le_pts_succ (x := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  let a_r := P.pts r.castSucc
  let b_r := P.pts r.succ
  let m_r := (a_r + b_r) / 2
  have hlt : a_r < b_r := hr1.trans_le hr2
  have hm_sub : m_r ∈ Icc a_r b_r := ⟨by dsimp only [m_r]; linarith, by dsimp only [m_r]; linarith⟩
  have ha_mem : a_r ∈ Icc (0 : ℝ) 1 := P.pts_mem_Icc r.castSucc
  have hm_mem : m_r ∈ Icc (0 : ℝ) 1 :=
    ⟨ha_mem.1.trans hm_sub.1, hm_sub.2.trans (P.pts_mem_Icc r.succ).2⟩
  have hPm : P.piecewiseLinear halfStep m_r = 1 / 2 := by
    rw [P.piecewiseLinear_eq_lineMap halfStep r hm_sub]
    have hratio : (m_r - a_r) / (b_r - a_r) = 1 / 2 := by
      have hne : b_r - a_r ≠ 0 := (sub_pos.mpr hlt).ne'
      dsimp only [m_r]; field_simp; ring
    change AffineMap.lineMap (halfStep a_r) (halfStep b_r) ((m_r - a_r) / (b_r - a_r)) = 1 / 2
    rw [hratio, halfStep_of_lt hr1, halfStep_of_le hr2, AffineMap.lineMap_apply_module]; norm_num
  have hΔa : (P.piecewiseLinear halfStep - halfStep) a_r = 0 := by simp [a_r]
  have hΔm : |(P.piecewiseLinear halfStep - halfStep) m_r| = 1 / 2 := by
    simp only [Pi.sub_apply, hPm]
    by_cases hm : m_r < 1 / 2 <;> [rw [halfStep_of_lt hm]; rw [halfStep_of_le (not_lt.mp hm)]] <;>
      norm_num
  have hdist : dist ((P.piecewiseLinear halfStep - halfStep) m_r)
      ((P.piecewiseLinear halfStep - halfStep) a_r) = 1 / 2 := by
    rw [hΔa, Real.dist_0_eq_abs, hΔm]
  rw [← hdist]
  exact hΔ_var.dist_le_pVariationSeminorm hq0 hm_mem ha_mem

/-- Along the uniform subdivisions of `[0, 1]` (whose meshes converge to `0`), the $q$-variation
error of `halfStep` (`1 ≤ q`) does not converge to `0`. -/
theorem not_tendsto_pVariationSeminorm_piecewiseLinear_halfStep_sub {q : ℝ} (hq : 1 ≤ q) :
    ¬ Tendsto (fun k : ℕ ↦ pVariationSeminorm q
        ((IntervalSubdivision.uniform zero_le_one (k + 1) (Nat.succ_pos k)).piecewiseLinear
          halfStep - halfStep) (Icc 0 1)) atTop (𝓝 0) := by
  intro htend
  linarith [ge_of_tendsto htend (Eventually.of_forall fun k ↦
    half_le_pVariationSeminorm_piecewiseLinear_halfStep_sub
      (IntervalSubdivision.uniform zero_le_one (k + 1) (Nat.succ_pos k)) hq)]

end
