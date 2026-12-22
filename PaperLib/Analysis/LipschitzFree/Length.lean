module

public import PaperLib.Analysis.LipschitzFree.Duality
public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.Path.Variation

/-!
# Length Metric Spaces Imply the Daugavet Property in Lipschitz-Free Spaces

This module proves that for every metric length space `M` (`TauCeti.IsLengthSpace M`) and every
basepoint `p₀ : M`, the Lipschitz-free Banach space `LipschitzFree M p₀` satisfies the
Daugavet property (`PaperLib.NormedSpace.HasDaugavetProperty`).

Given a norm-one element `μ : LipschitzFree M p₀`, a slice `slice φ α` of the closed unit ball, and
`ε > 0`, the proof approximates `μ` by a finitely supported normalized vector `μ₁`, selects a
near-geodesic path realizing `φ` up to small slack, locates a short sub-molecule
`LipschitzFree.molecule p₀ u z` along that path avoiding the finite support of `μ₁` via
preconnectedness and the intermediate value theorem, and constructs a `1`-Lipschitz pointed function
`G` via McShane--Whitney extension that simultaneously norms `μ₁` up to `θ` and sends
`LipschitzFree.molecule p₀ u z` to `-1`.

## Main declarations

* `TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree`: for every metric length space `M` and
  basepoint `p₀ : M`, `LipschitzFree M p₀` satisfies `PaperLib.NormedSpace.HasDaugavetProperty`.
* `NormedSpace.hasDaugavetProperty_lipschitzFree_real`: concrete witness showing that
  `LipschitzFree ℝ (0 : ℝ)` satisfies `PaperLib.NormedSpace.HasDaugavetProperty`.
* `NormedSpace.hasDaugavetProperty_lipschitzFree_punit`: subsingleton witness showing that
  `LipschitzFree PUnit PUnit.unit` satisfies `PaperLib.NormedSpace.HasDaugavetProperty`.

## References

* Jaan Kristjan Kaasik, *A note on attaining diameter two properties in Lipschitz-free spaces*,
  arXiv:2604.05569 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology unitInterval ENNReal

section Helpers

namespace NormedSpace

private lemma dist_le_card_mul_two_mul_of_range_subset {M : Type*} [PseudoMetricSpace M]
    {u v : M} (γ : Path u v) {S : Finset M} {R : ℝ}
    (hcov : Set.range γ ⊆ ⋃ p ∈ S, Metric.ball p R) :
    dist u v ≤ S.card * (2 * R) := by
  classical
  have hu_mem : u ∈ Set.range γ := ⟨0, γ.source⟩
  have hv_mem : v ∈ Set.range γ := ⟨1, γ.target⟩
  obtain ⟨p₀, hp₀S, hu_ball⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hcov hu_mem
  let B₀ : Finset M := S.filter fun p ↦ u ∈ Metric.ball p R
  have hp₀B₀ : p₀ ∈ B₀ := Finset.mem_filter.mpr ⟨hp₀S, hu_ball⟩
  let step : Finset M → Finset M := fun T ↦
    T ∪ S.filter fun q ↦ ∃ p ∈ T, (Metric.ball p R ∩ Metric.ball q R ∩ Set.range γ).Nonempty
  let T : ℕ → Finset M := fun k ↦ step^[k] B₀
  have hT_sub : ∀ k, T k ⊆ S := by
    intro k
    induction k with
    | zero => exact Finset.filter_subset _ _
    | succ k ih =>
      simp only [T, Function.iterate_succ_apply']
      exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hT_mono : ∀ k, T k ⊆ T (k + 1) := fun k ↦ by
    simp only [T, Function.iterate_succ_apply']
    exact Finset.subset_union_left
  have hp₀T : ∀ k, p₀ ∈ T k := fun k ↦ by
    induction k with
    | zero => exact hp₀B₀
    | succ k ih => exact hT_mono k ih
  have hT_dist : ∀ k, ∀ p ∈ T k, dist u p < (2 * (k : ℝ) + 1) * R := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simpa using Metric.mem_ball.mp hp'
    | succ k ih =>
      intro q hq
      simp only [T, Function.iterate_succ_apply'] at hq
      rcases Finset.mem_union.mp hq with hq_old | hq_new
      · have hR_pos : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.mp hu_ball)
        have hlt := ih q hq_old
        have hk_le : (2 * (k : ℝ) + 1) * R ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * R := by
          push_cast
          exact mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
        exact hlt.trans_le hk_le
      · obtain ⟨_, p, hpT, z, ⟨hzp, hzq⟩, _⟩ := Finset.mem_filter.mp hq_new
        have hup : dist u p < (2 * (k : ℝ) + 1) * R := ih p hpT
        have hpz : dist p z < R := by simpa [dist_comm] using Metric.mem_ball.mp hzp
        have hzq' : dist z q < R := Metric.mem_ball.mp hzq
        have htri : dist u q ≤ dist u p + dist p z + dist z q := dist_triangle4 u p z q
        have hsum : dist u p + dist p z + dist z q < (2 * ((k + 1 : ℕ) : ℝ) + 1) * R := by
          push_cast; linarith
        exact htri.trans_lt hsum
  have hex_fix : ∃ k < S.card, T k = T (k + 1) := by
    by_contra hnot
    push Not at hnot
    have hcard : ∀ k ≤ S.card, k + 1 ≤ (T k).card := by
      intro k hk
      induction k with
      | zero => exact Finset.card_pos.mpr ⟨p₀, hp₀B₀⟩
      | succ k ih =>
        have hk_lt : k < S.card := Nat.lt_of_succ_le hk
        have hne : T k ≠ T (k + 1) := hnot k hk_lt
        have hssub : T k ⊂ T (k + 1) := (hT_mono k).ssubset_of_ne hne
        have hlt := Finset.card_lt_card hssub
        exact Nat.succ_le_of_lt ((ih hk_lt.le).trans_lt hlt)
    have hbad := hcard S.card le_rfl
    have hle := Finset.card_le_card (hT_sub S.card)
    omega
  obtain ⟨k, hk_lt, hfix⟩ := hex_fix
  let U : Set M := ⋃ p ∈ T k, Metric.ball p R
  let V : Set M := ⋃ q ∈ S \ T k, Metric.ball q R
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hC_sub : Set.range γ ⊆ U ∪ V := by
    intro z hz
    obtain ⟨q, hqS, hzq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hcov hz
    by_cases hqT : q ∈ T k
    · exact Or.inl (Set.mem_biUnion hqT hzq)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hqS, hqT⟩) hzq)
  have hCU : (Set.range γ ∩ U).Nonempty :=
    ⟨u, hu_mem, Set.mem_biUnion (hp₀T k) hu_ball⟩
  have hC_disj : ¬ (Set.range γ ∩ (U ∩ V)).Nonempty := by
    rintro ⟨z, hzC, hzU, hzV⟩
    simp only [U, V, Set.mem_iUnion, exists_prop] at hzU hzV
    obtain ⟨p, hpT, hzp⟩ := hzU
    obtain ⟨q, hqSdiff, hzq⟩ := hzV
    obtain ⟨hqS, hqNotT⟩ := Finset.mem_sdiff.mp hqSdiff
    have hq_step : q ∈ T (k + 1) := by
      simp only [T, Function.iterate_succ_apply']
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqS, p, hpT, z, ⟨hzp, hzq⟩, hzC⟩)
    exact hqNotT (hfix.symm ▸ hq_step)
  have hC_pre : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
  have hCV_empty : ¬ (Set.range γ ∩ V).Nonempty := fun hCV ↦
    hC_disj (hC_pre U V hU_open hV_open hC_sub hCU hCV)
  have hvU : v ∈ U := by
    rcases hC_sub hv_mem with hvU | hvV
    · exact hvU
    · exact False.elim (hCV_empty ⟨v, hv_mem, hvV⟩)
  simp only [U, Set.mem_iUnion, exists_prop] at hvU
  obtain ⟨p, hpT, hvp⟩ := hvU
  have hup : dist u p < (2 * (k : ℝ) + 1) * R := hT_dist k p hpT
  have hpv : dist p v < R := by simpa [dist_comm] using Metric.mem_ball.mp hvp
  have hR_pos : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.mp hu_ball)
  have htri : dist u v ≤ dist u p + dist p v := dist_triangle u p v
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk_lt
  have hbound : (2 * (k : ℝ) + 1) * R + R ≤ (S.card : ℝ) * (2 * R) := by
    have heq : (2 * (k : ℝ) + 1) * R + R = ((k + 1 : ℕ) : ℝ) * (2 * R) := by
      push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hk_le (by linarith)
  exact (htri.trans_lt (add_lt_add hup hpv)).le.trans hbound

private lemma exists_path_param_avoiding_lf {M : Type*} [PseudoMetricSpace M]
    {u v : M} (γ : Path u v) (S : Finset M) {R : ℝ} (hlt : (S.card : ℝ) * (2 * R) < dist u v) :
    ∃ t : I, ∀ p ∈ S, R ≤ dist (γ t) p := by
  by_contra hnot
  push Not at hnot
  have hcov : Set.range γ ⊆ ⋃ p ∈ S, Metric.ball p R := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨p, hpS, hpdist⟩ := hnot t
    exact Set.mem_biUnion hpS (Metric.mem_ball.mpr hpdist)
  linarith [dist_le_card_mul_two_mul_of_range_subset γ hcov]

private lemma exists_molecule_in_slice_lf {M : Type*} [MetricSpace M] (p₀ : M)
    {f : LipZeroMap M p₀ ℝ} (hf : f ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : M, u ≠ v ∧
      1 - ε < (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
  by_contra hnot
  push Not at hnot
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hbound : ∀ u v : M, ‖f u - f v‖ ≤ (1 - δ) * dist u v := by
    intro u v
    rw [Real.norm_eq_abs]
    rcases eq_or_ne u v with rfl | huv
    · simp
    · have hpos : 0 < dist u v := dist_pos.mpr huv
      have h1 :
          (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) ≤ 1 - δ :=
        (hnot u v huv).trans (by linarith)
      have h2 :
          (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ v u) ≤ 1 - δ :=
        (hnot v u huv.symm).trans (by linarith)
      rw [LipschitzFree.dualEquiv_symm_molecule] at h1 h2
      rw [dist_comm v u, ← neg_sub (f u) (f v), mul_neg] at h2
      have h1' : f u - f v ≤ (1 - δ) * dist u v := by
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rwa [mul_comm ((dist u v)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
      have h2' : -(f u - f v) ≤ (1 - δ) * dist u v := by
        have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
        rwa [neg_mul, mul_comm ((dist u v)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
      exact abs_le.mpr ⟨by linarith, h1'⟩
  have hnorm_le : ‖f‖ ≤ 1 - δ := (LipZeroMap.norm_le_iff (by linarith)).mpr hbound
  have hf_norm : ‖f‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf
  linarith

private lemma molecule_slice_along_path_lf {M : Type*} [MetricSpace M] (p₀ : M)
    {f : LipZeroMap M p₀ ℝ} (hf : f ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x y : M} (hxy : x ≠ y)
    (hslice : 1 - ε < (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ x y))
    (hrd : r < dist x y) (γ : Path x y) (hγ : BoundedVariationOn γ Set.univ)
    {s t : unitInterval} (hst : s ≤ t) (huv : r ≤ dist (γ s) (γ t)) :
    1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / r <
      (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ (γ s) (γ t)) := by
  let u : M := γ s
  let v : M := γ t
  have hf_norm : ‖f‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf
  have hxy_pos : 0 < dist x y := hr.trans hrd
  have huv_pos : 0 < dist u v := hr.trans_le huv
  have hpath : dist x u + dist u v + dist v y ≤ (eVariationOn γ Set.univ).toReal := by
    have h1 : eVariationOn γ (Icc (0 : I) s) + eVariationOn γ (Icc s 1) =
        eVariationOn γ Set.univ := by
      have h := eVariationOn.Icc_add_Icc γ (s := Set.univ) unitInterval.nonneg'
        unitInterval.le_one' (Set.mem_univ s)
      simpa only [Set.univ_inter, ← unitInterval.univ_eq_Icc] using h
    have h2 : eVariationOn γ (Icc s t) + eVariationOn γ (Icc t 1) = eVariationOn γ (Icc s 1) := by
      have h := eVariationOn.Icc_add_Icc γ (s := Set.univ) hst unitInterval.le_one' (Set.mem_univ t)
      simpa only [Set.univ_inter] using h
    have hle1 : edist x u ≤ eVariationOn γ (Icc (0 : I) s) := by
      simpa only [γ.source] using eVariationOn.edist_le γ (s := Icc (0 : I) s) (x := (0 : I))
        (y := s) ⟨le_rfl, unitInterval.nonneg'⟩ ⟨unitInterval.nonneg', le_rfl⟩
    have hle2 : edist u v ≤ eVariationOn γ (Icc s t) :=
      eVariationOn.edist_le γ (s := Icc s t) (x := s) (y := t) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    have hle3 : edist v y ≤ eVariationOn γ (Icc t 1) := by
      simpa only [γ.target] using eVariationOn.edist_le γ (s := Icc t 1) (x := t) (y := (1 : I))
        ⟨le_rfl, unitInterval.le_one'⟩ ⟨unitInterval.le_one', le_rfl⟩
    have hed : edist x u + edist u v + edist v y ≤ eVariationOn γ Set.univ := by
      rw [← h1, ← h2]
      exact (add_le_add (add_le_add hle1 hle2) hle3).trans_eq (add_assoc _ _ _)
    have hof : ENNReal.ofReal (dist x u + dist u v + dist v y) ≤ eVariationOn γ Set.univ := by
      rw [ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
        ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist, ← edist_dist]
      exact hed
    exact (ENNReal.ofReal_le_iff_le_toReal hγ).mp hof
  have h1 : (1 - ε) * dist x y < f x - f y := by
    have hmul : (1 - ε) * dist x y <
        (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ x y) * dist x y :=
      mul_lt_mul_of_pos_right hslice hxy_pos
    rw [LipschitzFree.dualEquiv_symm_molecule, mul_right_comm,
      inv_mul_cancel₀ (dist_ne_zero.mpr hxy), one_mul] at hmul
    exact hmul
  have hxu : f x - f u ≤ dist x u := by
    have hle := f.norm_sub_apply_le x u
    rw [Real.norm_eq_abs, hf_norm, one_mul] at hle
    exact (le_abs_self _).trans hle
  have hvy : f v - f y ≤ dist v y := by
    have hle := f.norm_sub_apply_le v y
    rw [Real.norm_eq_abs, hf_norm, one_mul] at hle
    exact (le_abs_self _).trans hle
  have huv_eq : f u - f v =
      dist u v * (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
    rw [LipschitzFree.dualEquiv_symm_molecule, ← mul_assoc,
      mul_inv_cancel₀ huv_pos.ne', one_mul]
  have hsplit : f x - f y = (f x - f u) + (f u - f v) + (f v - f y) := by ring
  have hdist_xy_le : dist x y ≤ (eVariationOn γ Set.univ).toReal := by
    simpa [γ.source, γ.target] using hγ.dist_le (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I))
  have hgap_nonneg : 0 ≤ (eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y := by
    have h1_le : (1 - ε) * dist x y ≤ 1 * dist x y :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith
  have hstrict : (1 - ε) * dist x y <
      ((eVariationOn γ Set.univ).toReal - dist u v) +
        dist u v * (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
    linarith
  have hlt_duv : 1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / dist u v <
      (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
    have hmul :
        dist u v * (1 - ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / dist u v) <
          dist u v * (LipschitzFree.dualEquiv M p₀).symm f (LipschitzFree.molecule p₀ u v) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ huv_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul huv_pos.le
  have hdiv_le : ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / dist u v ≤
      ((eVariationOn γ Set.univ).toReal - (1 - ε) * dist x y) / r :=
    div_le_div_of_nonneg_left hgap_nonneg hr huv
  linarith

end NormedSpace

end Helpers

section MainTheorem

namespace TauCeti

open NormedSpace

/-- Every metric length space has a Lipschitz-free Banach space satisfying the Daugavet property
(`PaperLib.NormedSpace.HasDaugavetProperty`). -/
theorem IsLengthSpace.hasDaugavetProperty_lipschitzFree {M : Type*} [MetricSpace M]
    [TauCeti.IsLengthSpace M] (p₀ : M) :
    PaperLib.NormedSpace.HasDaugavetProperty (LipschitzFree M p₀) := by
  classical
  rw [PaperLib.NormedSpace.hasDaugavetProperty_iff_forall_lt]
  intro μ hμ φ hφ α hα ε hε
  have hμ_norm : ‖μ‖ = 1 := by simpa [Metric.mem_sphere] using hμ
  have hφ_norm : ‖φ‖ = 1 := by simpa [Metric.mem_sphere] using hφ
  let θ : ℝ := min (min ε α) 1 / 8
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_eps : 8 * θ ≤ ε := by dsimp [θ]; linarith [min_le_left (min ε α) 1, min_le_left ε α]
  have hθ_le_1 : 8 * θ ≤ 1 := by dsimp [θ]; linarith [min_le_right (min ε α) 1]
  obtain ⟨μ₀, hμ₀_span, hμ₀_ball⟩ := Metric.mem_closure_iff.mp
    ((LipschitzFree.dense_span_range_dirac p₀).closure_eq ▸ Set.mem_univ μ) θ hθ_pos
  have hμ₀_dist : ‖μ - μ₀‖ < θ := by simpa [dist_eq_norm] using hμ₀_ball
  have hμ₀_norm_pos : 0 < ‖μ₀‖ := by
    have h1 : 1 - θ < ‖μ₀‖ := by
      have htri : ‖μ‖ - ‖μ₀‖ ≤ ‖μ - μ₀‖ := norm_sub_norm_le _ _
      linarith
    linarith
  let μ₁ : LipschitzFree M p₀ := ‖μ₀‖⁻¹ • μ₀
  have hμ₁_span : μ₁ ∈ Submodule.span ℝ (Set.range (LipschitzFree.dirac p₀)) :=
    Submodule.smul_mem _ _ hμ₀_span
  have hμ₁_norm : ‖μ₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₀_norm_pos.le),
      inv_mul_cancel₀ hμ₀_norm_pos.ne']
  have hμ₁_dist : ‖μ - μ₁‖ < 2 * θ := by
    have hdiff : ‖μ₀ - μ₁‖ = |‖μ₀‖ - 1| := by
      have hid : μ₀ - μ₁ = (1 - ‖μ₀‖⁻¹) • μ₀ := by simp [μ₁, sub_smul]
      rw [hid, norm_smul, Real.norm_eq_abs]
      have hpos_eq : (1 - ‖μ₀‖⁻¹) * ‖μ₀‖ = ‖μ₀‖ - 1 := by field_simp [hμ₀_norm_pos.ne']
      calc
        |1 - ‖μ₀‖⁻¹| * ‖μ₀‖ = |1 - ‖μ₀‖⁻¹| * |‖μ₀‖| := by rw [abs_of_pos hμ₀_norm_pos]
        _ = |(1 - ‖μ₀‖⁻¹) * ‖μ₀‖| := (abs_mul _ _).symm
        _ = |‖μ₀‖ - 1| := by rw [hpos_eq]
    have hnorm_diff : |‖μ₀‖ - 1| < θ := by
      have h1 : |‖μ‖ - ‖μ₀‖| ≤ ‖μ - μ₀‖ := abs_norm_sub_norm_le _ _
      rw [hμ_norm, abs_sub_comm] at h1
      linarith
    calc
      ‖μ - μ₁‖ ≤ ‖μ - μ₀‖ + ‖μ₀ - μ₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < θ + θ := by linarith
      _ = 2 * θ := by ring
  obtain ⟨ψ₀, hψ₀_norm, hψ₀_val⟩ := exists_dual_vector ℝ μ₁ (by rw [hμ₁_norm]; exact one_ne_zero)
  let h₀ : LipZeroMap M p₀ ℝ := LipschitzFree.dualEquiv M p₀ ψ₀
  have hh₀_norm : ‖h₀‖ = 1 := by simpa [h₀] using hψ₀_norm
  have hμ₁_h₀ : ((μ₁ : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) h₀ = 1 := by
    rw [← LipschitzFree.dualEquiv_symm_eq_eval h₀ μ₁]
    dsimp [h₀]
    rw [LinearIsometryEquiv.symm_apply_apply]
    simp [hψ₀_val, hμ₁_norm]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hμ₁_span
  let S₀ : Finset M := insert p₀ c.support
  have hp₀S₀ : p₀ ∈ S₀ := Finset.mem_insert_self _ _
  have hμ₁_eval_eq : ∀ g : LipZeroMap M p₀ ℝ,
      ((μ₁ : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) g =
        ∑ s ∈ c.support, c s * g s := fun g ↦ by
    rw [← LipschitzFree.dualEquiv_symm_eq_eval g μ₁, ← hc, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul, LipschitzFree.dualEquiv_symm_dirac]
  let g_φ : LipZeroMap M p₀ ℝ := LipschitzFree.dualEquiv M p₀ φ
  have hgφ_sphere : g_φ ∈ Metric.sphere (0 : LipZeroMap M p₀ ℝ) 1 := by
    simpa [g_φ, Metric.mem_sphere, dist_zero_right] using hφ_norm
  have hφ_eq_g : (LipschitzFree.dualEquiv M p₀).symm g_φ = φ :=
    (LipschitzFree.dualEquiv M p₀).symm_apply_apply φ
  let η : ℝ := α * θ / (24 * ((S₀.card : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨u₀, v₀, hu₀v₀, hslice₀⟩ := exists_molecule_in_slice_lf p₀ hgφ_sphere hη_pos
  have hu₀v₀_pos : 0 < dist u₀ v₀ := dist_pos.mpr hu₀v₀
  have hlt_len : dist u₀ v₀ < (1 + η) * dist u₀ v₀ :=
    (one_mul (dist u₀ v₀)).symm.trans_lt (mul_lt_mul_of_pos_right (by linarith) hu₀v₀_pos)
  obtain ⟨γ₀, hγ₀, hlen₀⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hlt_len
  let γ : Path u₀ v₀ :=
    { toFun := (Icc (0 : ℝ) 1).domRestrict γ₀
      continuous_toFun := hγ₀.continuousOn.domRestrict
      source' := hγ₀.source
      target' := hγ₀.target }
  have hvar_eq : eVariationOn γ Set.univ = eVariationOn γ₀ (Icc (0 : ℝ) 1) := by
    rw [← γ.eVariationOn_extend]
    exact eVariationOn.eq_of_eqOn fun t ht ↦ γ.extend_apply ht
  have hvar_lt : eVariationOn γ Set.univ < ENNReal.ofReal ((1 + η) * dist u₀ v₀) := by
    rwa [hvar_eq]
  have hbv : BoundedVariationOn γ Set.univ := ne_top_of_lt (lt_trans hvar_lt ENNReal.ofReal_lt_top)
  have htoReal : (eVariationOn γ Set.univ).toReal < (1 + η) * dist u₀ v₀ :=
    ENNReal.toReal_lt_of_lt_ofReal hvar_lt
  let F : Finset M := insert v₀ S₀
  let R : ℝ := dist u₀ v₀ / (3 * ((S₀.card : ℝ) + 1))
  have hR_pos : 0 < R := by positivity
  have hF_lt : (F.card : ℝ) * (2 * R) < dist u₀ v₀ := by
    have hcard : (F.card : ℝ) ≤ (S₀.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le v₀ S₀
    have hmul : (F.card : ℝ) * (2 * R) ≤ ((S₀.card : ℝ) + 1) * (2 * R) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h23 : ((S₀.card : ℝ) + 1) * (2 * R) = (2 / 3 : ℝ) * dist u₀ v₀ := by
      dsimp [R]; field_simp
    linarith
  obtain ⟨tx, htx⟩ := exists_path_param_avoiding_lf γ F hF_lt
  let r : ℝ := (θ / 4) * R
  have hr_pos : 0 < r := by positivity
  have hr_lt_R : r < R := by
    have h1 : θ / 4 < 1 := by linarith
    exact (mul_lt_mul_of_pos_right h1 hR_pos).trans_eq (one_mul R)
  have hR_lt_dist : R < dist u₀ v₀ := by
    dsimp [R]
    refine div_lt_self hu₀v₀_pos ?_
    have : (0 : ℝ) ≤ S₀.card := Nat.cast_nonneg _
    linarith
  have hr_lt_dist : r < dist u₀ v₀ := hr_lt_R.trans hR_lt_dist
  have htx_v₀ : R ≤ dist (γ tx) v₀ := htx v₀ (Finset.mem_insert_self _ _)
  have htx_S₀ : ∀ s ∈ S₀, R ≤ dist (γ tx) s := fun s hs ↦ htx s (Finset.mem_insert_of_mem hs)
  let ψ : ℝ → ℝ := fun t ↦ dist (γ tx) (γ.extend t)
  have hψ_cont : ContinuousOn ψ (Icc (tx : ℝ) 1) :=
    (Continuous.dist continuous_const γ.continuous_extend).continuousOn
  have hψ_a : ψ (tx : ℝ) = 0 := by simp [ψ, γ.extend_extends' tx]
  have hψ_b : ψ 1 = dist (γ tx) v₀ := by simp [ψ, γ.extend_one]
  have hmem : r ∈ Icc (ψ (tx : ℝ)) (ψ 1) := by
    rw [hψ_a, hψ_b]
    exact ⟨hr_pos.le, hr_lt_R.le.trans htx_v₀⟩
  obtain ⟨tz_real, htz_icc, htz_eq⟩ := intermediate_value_Icc tx.property.2 hψ_cont hmem
  let tz : I := ⟨tz_real, tx.property.1.trans htz_icc.1, htz_icc.2⟩
  have htz_ext : γ.extend tz_real = γ tz := γ.extend_extends' tz
  let u : M := γ tx
  let z : M := γ tz
  have huz_dist : dist u z = r := by simpa [ψ, htz_ext, u, z] using htz_eq
  have huz_ne : u ≠ z := fun h ↦ by rw [h, dist_self] at huz_dist; exact hr_pos.ne' huz_dist.symm
  have hslice_uz : 1 - α < φ (LipschitzFree.molecule p₀ u z) := by
    have hlt := molecule_slice_along_path_lf p₀ hgφ_sphere hη_pos hr_pos hu₀v₀ hslice₀
      hr_lt_dist γ hbv htz_icc.1 huz_dist.ge
    rw [hφ_eq_g] at hlt
    have hη_eq : 2 * η * dist u₀ v₀ = α * r := by
      dsimp [η, r, R]
      field_simp
      ring
    have hsub_lt : (eVariationOn γ Set.univ).toReal - (1 - η) * dist u₀ v₀ < α * r := by
      linarith
    have hdiv_lt : ((eVariationOn γ Set.univ).toReal - (1 - η) * dist u₀ v₀) / r < α :=
      (div_lt_iff₀ hr_pos).mpr (by linarith)
    linarith
  have hz_S₀ : ∀ s ∈ S₀, R / 2 ≤ dist z s := fun s hs ↦ by
    have htri : dist u s ≤ dist u z + dist z s := dist_triangle u z s
    have hus := htx_S₀ s hs
    have hr_le : r ≤ R / 2 := by
      have h1 : θ / 4 ≤ 1 / 2 := by linarith
      exact (mul_le_mul_of_nonneg_right h1 hR_pos.le).trans_eq (by ring)
    linarith
  have hu_not_S₀ : u ∉ S₀ := fun huS ↦ by
    have := htx_S₀ u huS
    rw [dist_self] at this
    linarith
  have hz_not_S₀ : z ∉ S₀ := fun hzS ↦ by
    have := hz_S₀ z hzS
    rw [dist_self] at this
    linarith
  let T : Finset M := insert u (insert z S₀)
  have hp₀T : p₀ ∈ (T : Set M) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₀S₀))
  let gVal : M → ℝ := fun p ↦
    if p ∈ S₀ ∨ p = u then (1 - θ) * h₀ p else (1 - θ) * h₀ u + r
  have hgVal_S₀ : ∀ s ∈ S₀, gVal s = (1 - θ) * h₀ s := fun s hs ↦ by
    simp only [gVal, hs, true_or, ↓reduceIte]
  have hgVal_u : gVal u = (1 - θ) * h₀ u := by
    simp only [gVal, or_true, ↓reduceIte]
  have hgVal_z : gVal z = (1 - θ) * h₀ u + r := by
    have hnot : ¬ (z ∈ S₀ ∨ z = u) := fun h ↦ h.elim hz_not_S₀ huz_ne.symm
    simp only [gVal, hnot, ↓reduceIte]
  have hgVal_lip : ∀ a ∈ T, ∀ b ∈ T, |gVal a - gVal b| ≤ dist a b := by
    have hupper : ∀ a ∈ T, ∀ b ∈ T, gVal a - gVal b ≤ dist a b := by
      intro a ha b hb
      have h1θ_nonneg : 0 ≤ 1 - θ := by linarith
      have h1θ_le : 1 - θ ≤ 1 := by linarith
      have h_nonz : ∀ p, p ∈ S₀ ∨ p = u → gVal p = (1 - θ) * h₀ p := fun p hp ↦ by
        simp only [gVal, hp, ↓reduceIte]
      have ha_cases : (a ∈ S₀ ∨ a = u) ∨ a = z := by
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Or.inl (Or.inr rfl)
        · rcases Finset.mem_insert.mp ha' with rfl | ha''
          · exact Or.inr rfl
          · exact Or.inl (Or.inl ha'')
      have hb_cases : (b ∈ S₀ ∨ b = u) ∨ b = z := by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl (Or.inr rfl)
        · rcases Finset.mem_insert.mp hb' with rfl | hb''
          · exact Or.inr rfl
          · exact Or.inl (Or.inl hb'')
      have h_h₀_diff : ∀ p q : M, (1 - θ) * (h₀ p - h₀ q) ≤ (1 - θ) * dist p q := fun p q ↦ by
        have hle := h₀.norm_sub_apply_le p q
        rw [Real.norm_eq_abs, hh₀_norm, one_mul] at hle
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle) h1θ_nonneg
      rcases ha_cases with ha_nz | rfl <;> rcases hb_cases with hb_nz | rfl
      · rw [h_nonz a ha_nz, h_nonz b hb_nz, ← mul_sub]
        exact (h_h₀_diff a b).trans (mul_le_of_le_one_left dist_nonneg h1θ_le)
      · rw [h_nonz a ha_nz, hgVal_z]
        rcases ha_nz with haS | rfl
        · have h1 := h_h₀_diff a u
          have htri : dist a u ≤ dist a z + dist z u := dist_triangle a z u
          rw [dist_comm z u, huz_dist] at htri
          have h2 : (1 - θ) * dist a u ≤ (1 - θ) * (dist a z + r) :=
            mul_le_mul_of_nonneg_left htri h1θ_nonneg
          have h3 : (1 - θ) * dist a z ≤ dist a z := mul_le_of_le_one_left dist_nonneg h1θ_le
          have h4 : (1 - θ) * h₀ a - ((1 - θ) * h₀ u + r) = (1 - θ) * (h₀ a - h₀ u) - r := by
            ring
          have h5 : (1 - θ) * (dist a z + r) - r = (1 - θ) * dist a z - θ * r := by ring
          have hθr : 0 ≤ θ * r := mul_nonneg hθ_pos.le hr_pos.le
          linarith
        · rw [sub_add_cancel_left]
          linarith [hr_pos, dist_nonneg (x := u) (y := z)]
      · rw [hgVal_z, h_nonz b hb_nz]
        rcases hb_nz with hbS | rfl
        · have h1 := h_h₀_diff u b
          have htri : dist u b ≤ dist u z + dist z b := dist_triangle u z b
          rw [huz_dist] at htri
          have h2 : (2 - θ) * r ≤ θ * dist z b := by
            have hzb : R / 2 ≤ dist z b := hz_S₀ b hbS
            have h2θ : (2 - θ) * r ≤ 2 * r :=
              mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
            have h2r : 2 * r = θ * (R / 2) := by dsimp [r]; ring
            have hθz : θ * (R / 2) ≤ θ * dist z b := mul_le_mul_of_nonneg_left hzb hθ_pos.le
            linarith
          have h3 : (1 - θ) * dist u b ≤ (1 - θ) * (r + dist z b) :=
            mul_le_mul_of_nonneg_left htri h1θ_nonneg
          have h4 : (1 - θ) * h₀ u + r - (1 - θ) * h₀ b = (1 - θ) * (h₀ u - h₀ b) + r := by
            ring
          have h5 : (1 - θ) * (r + dist z b) + r = (1 - θ) * dist z b + (2 - θ) * r := by ring
          have h6 : (1 - θ) * dist z b + θ * dist z b = dist z b := by ring
          linarith
        · rw [add_sub_cancel_left, dist_comm z u, huz_dist]
      · rw [sub_self]; exact dist_nonneg
    intro a ha b hb
    rw [abs_le]
    exact ⟨by have := hupper b hb a ha; rw [dist_comm b a] at this; linarith, hupper a ha b hb⟩
  let T_set : Set M := (T : Set M)
  have hp₀T_set : p₀ ∈ T_set := hp₀T
  let g₀ : T_set → ℝ := fun p ↦ gVal p.val
  have hg₀_lip : Metric.IsLipschitz g₀ :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun a b ↦ by
      rw [one_mul, Real.dist_eq, Subtype.dist_eq]
      exact hgVal_lip a.val a.property b.val b.property⟩
  have hg₀_semi : Metric.lipschitzSeminorm g₀ ≤ 1 :=
    Metric.lipschitzSeminorm_le_of_forall zero_le_one fun a b ↦ by
      rw [one_mul, Real.dist_eq, Subtype.dist_eq]
      exact hgVal_lip a.val a.property b.val b.property
  have hg₀_base : g₀ ⟨p₀, hp₀T_set⟩ = 0 := by
    change gVal p₀ = 0
    rw [hgVal_S₀ p₀ hp₀S₀, h₀.map_basepoint, mul_zero]
  obtain ⟨Graw, hGlip, hGsemi, hGext⟩ := hg₀_lip.exists_extension_lipschitzSeminorm_eq
  have hGo : Graw p₀ = 0 := by simpa [hg₀_base] using hGext ⟨p₀, hp₀T_set⟩
  let G : LipZeroMap M p₀ ℝ := LipZeroMap.mkOfIsLipschitz Graw hGlip hGo
  have hG_norm : ‖G‖ ≤ 1 := by
    rw [LipZeroMap.norm_def, LipZeroMap.coe_mkOfIsLipschitz, hGsemi]
    exact hg₀_semi
  have hG_S₀ : ∀ s ∈ S₀, G s = (1 - θ) * h₀ s := fun s hs ↦ by
    have hsT : s ∈ T_set :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))
    rw [show G s = g₀ ⟨s, hsT⟩ from by simpa [G] using hGext ⟨s, hsT⟩]
    exact hgVal_S₀ s hs
  have hG_u : G u = (1 - θ) * h₀ u := by
    have huT : u ∈ T_set := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    rw [show G u = g₀ ⟨u, huT⟩ from by simpa [G] using hGext ⟨u, huT⟩]
    exact hgVal_u
  have hG_z : G z = (1 - θ) * h₀ u + r := by
    have hzT : z ∈ T_set :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [show G z = g₀ ⟨z, hzT⟩ from by simpa [G] using hGext ⟨z, hzT⟩]
    exact hgVal_z
  have hG_μ₁ : ((μ₁ : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) G = 1 - θ := by
    rw [hμ₁_eval_eq G]
    calc
      ∑ s ∈ c.support, c s * G s
          = ∑ s ∈ c.support, c s * ((1 - θ) * h₀ s) :=
            Finset.sum_congr rfl fun s hs ↦ by rw [hG_S₀ s (Finset.mem_insert_of_mem hs)]
      _ = (1 - θ) * ∑ s ∈ c.support, c s * h₀ s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = (1 - θ) * ((μ₁ : LipschitzFree M p₀) : StrongDual ℝ (LipZeroMap M p₀ ℝ)) h₀ := by
            rw [← hμ₁_eval_eq h₀]
      _ = 1 - θ := by rw [hμ₁_h₀, mul_one]
  have hG_mol :
      ((LipschitzFree.molecule p₀ u z : LipschitzFree M p₀) :
        StrongDual ℝ (LipZeroMap M p₀ ℝ)) G = -1 := by
    rw [LipschitzFree.coe_molecule_apply, hG_u, hG_z, huz_dist]
    have hdiff : (1 - θ) * h₀ u - ((1 - θ) * h₀ u + r) = -r := by ring
    rw [hdiff, mul_neg, inv_mul_cancel₀ hr_pos.ne']
  have hdist_μ₁ : 2 - θ ≤ ‖μ₁ - LipschitzFree.molecule p₀ u z‖ := by
    calc
      2 - θ = (1 - θ) - (-1) := by ring
      _ = ((μ₁ - LipschitzFree.molecule p₀ u z : LipschitzFree M p₀) :
            StrongDual ℝ (LipZeroMap M p₀ ℝ)) G := by
          change (1 - θ) - (-1) =
            ((μ₁ : StrongDual ℝ (LipZeroMap M p₀ ℝ)) -
              (LipschitzFree.molecule p₀ u z : StrongDual ℝ (LipZeroMap M p₀ ℝ))) G
          rw [sub_apply, hG_μ₁, hG_mol]
      _ ≤ |((μ₁ - LipschitzFree.molecule p₀ u z : LipschitzFree M p₀) :
            StrongDual ℝ (LipZeroMap M p₀ ℝ)) G| := le_abs_self _
      _ ≤ ‖((μ₁ - LipschitzFree.molecule p₀ u z : LipschitzFree M p₀) :
            StrongDual ℝ (LipZeroMap M p₀ ℝ))‖ * ‖G‖ :=
          ((μ₁ - LipschitzFree.molecule p₀ u z : LipschitzFree M p₀) :
            StrongDual ℝ (LipZeroMap M p₀ ℝ)).le_opNorm G
      _ ≤ ‖μ₁ - LipschitzFree.molecule p₀ u z‖ * 1 :=
          mul_le_mul_of_nonneg_left hG_norm (norm_nonneg _)
      _ = ‖μ₁ - LipschitzFree.molecule p₀ u z‖ := mul_one _
  refine ⟨LipschitzFree.molecule p₀ u z,
    PaperLib.NormedSpace.mem_slice_iff.mpr
      ⟨LipschitzFree.norm_molecule_le_one p₀ u z, hslice_uz⟩, ?_⟩
  have htri :
      ‖μ₁ - LipschitzFree.molecule p₀ u z‖ ≤
        ‖μ₁ - μ‖ + ‖μ - LipschitzFree.molecule p₀ u z‖ := by
    simpa [sub_add_sub_cancel] using
      norm_sub_le_norm_sub_add_norm_sub μ₁ μ (LipschitzFree.molecule p₀ u z)
  rw [norm_sub_rev μ₁ μ] at htri
  linarith

end TauCeti

namespace NormedSpace

/-- Concrete positive witness: `LipschitzFree ℝ (0 : ℝ)` satisfies
`PaperLib.NormedSpace.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_lipschitzFree_real :
    PaperLib.NormedSpace.HasDaugavetProperty (LipschitzFree ℝ (0 : ℝ)) :=
  TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree (0 : ℝ)

/-- Subsingleton witness: `LipschitzFree PUnit PUnit.unit` satisfies
`PaperLib.NormedSpace.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_lipschitzFree_punit :
    PaperLib.NormedSpace.HasDaugavetProperty (LipschitzFree PUnit PUnit.unit) :=
  TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree PUnit.unit

end NormedSpace

end MainTheorem
