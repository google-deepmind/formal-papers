module

public import PaperLib.Analysis.CStarAlgebra.RealRankZero

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# Nontrivial Projections and Projection Spans in Real Rank Zero

This module proves the two fundamental projection-abundance results for unital complex
$C^*$-algebras of real rank zero (`CStarAlgebra.HasRealRankZero`):

1. **Nontrivial projections:** every non-scalar unital complex $C^*$-algebra of real rank zero
   (`(⊥ : Subalgebra ℂ A) ≠ ⊤`) contains a nontrivial $*$-projection `p ≠ 0, 1`.
2. **Projection-span density in $A_{\mathrm{sa}}$:** every self-adjoint element of a unital
   complex $C^*$-algebra of real rank zero is a norm limit of finite real linear combinations of
   $*$-projections (proved via a finite-induction openness-of-units lemma without appealing to the
   Baire category theorem).

Witnesses confirm that $\mathrm{M}_2(\mathbb{C})$ (`CStarMatrix (Fin 2) (Fin 2) ℂ`) contains
nontrivial $*$-projections and that real rank zero is necessary for projection-span density:
in $C([0, 1], \mathbb{C})$, the only $*$-projections are $0$ and $1$, so the self-adjoint
inclusion $t \mapsto t$ does not lie in the closure of the real span of $*$-projections.

## Main declarations

- `CStarAlgebra.HasRealRankZero.exists_nontrivial_isStarProjection`: nontrivial $*$-projection
  existence in non-scalar unital real-rank-zero $C^*$-algebras.
- `CStarAlgebra.HasRealRankZero.exists_real_linear_comb_isStarProjection_norm_sub_lt`: explicit
  $\varepsilon$-approximation of self-adjoint elements by finite real linear combinations of
  $*$-projections.
- `CStarAlgebra.HasRealRankZero.mem_closure_realSpan_isStarProjection`: norm-closure density of
  `Submodule.span ℝ {p : A | IsStarProjection p}` on self-adjoint elements.
- `CStarAlgebra.exists_nontrivial_isStarProjection_cstarMatrix_two`: nontrivial projection witness
  in `CStarMatrix (Fin 2) (Fin 2) ℂ`.
- `CStarAlgebra.isStarProjection_continuousMap_iff`,
  `CStarAlgebra.continuousMap_unitInterval_id_not_mem_closure_realSpan_isStarProjection`:
  connected-domain projection classification and necessity witness in $C([0, 1], \mathbb{C})$.

## References

* Yongqi Fan, Xiaofei Qi, Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of
  Triple Products on $C^*$-Algebras*, arXiv:2607.12623 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexStarModule

namespace CStarAlgebra

private lemma spectrum_shift_mem_sub {A : Type*} [CStarAlgebra A] {a : A} {t m : ℝ}
    (ht : t ∈ spectrum ℝ a) : t - m ∈ spectrum ℝ (a - algebraMap ℝ A m) := by
  rw [spectrum.mem_iff] at ht ⊢
  have heq : algebraMap ℝ A (t - m) - (a - algebraMap ℝ A m) = algebraMap ℝ A t - a := by
    rw [map_sub]; abel
  exact heq.symm ▸ ht

private lemma isSelfAdjoint_algebraMap_real {A : Type*} [CStarAlgebra A] (r : ℝ) :
    IsSelfAdjoint (algebraMap ℝ A r) :=
  cfc_predicate_algebraMap (R := ℝ) r

section NontrivialProjection

/-- **Existence of nontrivial projections in real rank zero:** every non-scalar unital complex
$C^*$-algebra `A` of real rank zero contains a $*$-projection `p` with `p ≠ 0` and `p ≠ 1`. -/
theorem HasRealRankZero.exists_nontrivial_isStarProjection {A : Type*} [CStarAlgebra A]
    (hA : HasRealRankZero A) (hdim : (⊥ : Subalgebra ℂ A) ≠ ⊤) :
    ∃ p : A, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  obtain ⟨x, hx_not⟩ : ∃ x : A, x ∉ (⊥ : Subalgebra ℂ A) := by
    by_contra h
    push Not at h
    exact hdim (eq_top_iff.mpr fun y _ ↦ h y)
  have : Nontrivial A := ⟨⟨x, 0, fun hx0 ↦ hx_not (hx0 ▸ zero_mem _)⟩⟩
  obtain ⟨a, ha_sa, ha_not⟩ : ∃ a : A, IsSelfAdjoint a ∧ a ∉ (⊥ : Subalgebra ℂ A) := by
    by_cases hre : (ℜ x : A) ∈ (⊥ : Subalgebra ℂ A)
    · refine ⟨(ℑ x : A), (ℑ x).property, fun him ↦ hx_not ?_⟩
      rw [← realPart_add_I_smul_imaginaryPart x]
      exact add_mem hre (Subalgebra.smul_mem _ him Complex.I)
    · exact ⟨(ℜ x : A), (ℜ x).property, hre⟩
  have ha_spec_nt : (spectrum ℝ a).Nontrivial := by
    by_contra hnt
    obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) a ha_sa
    have hsub : spectrum ℝ a ⊆ {r} := fun y hy ↦ by
      by_contra hyr
      exact hnt ⟨y, hy, r, hr, hyr⟩
    have ha_eq : a = algebraMap ℝ A r :=
      CFC.eq_algebraMap_of_spectrum_subset_singleton a r hsub ha_sa
    apply ha_not
    rw [ha_eq, IsScalarTower.algebraMap_apply ℝ ℂ A]
    exact algebraMap_mem (⊥ : Subalgebra ℂ A) (r : ℂ)
  obtain ⟨u, hu, v, hv, huv⟩ := ha_spec_nt
  obtain ⟨s, hs, t, ht, hst⟩ : ∃ s ∈ spectrum ℝ a, ∃ t ∈ spectrum ℝ a, s < t := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, hu, v, hv, hlt⟩
    · exact ⟨v, hv, u, hu, hgt⟩
  set m : ℝ := (s + t) / 2
  set ε : ℝ := (t - s) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have ham_sa : IsSelfAdjoint (a - algebraMap ℝ A m) :=
    ha_sa.sub (isSelfAdjoint_algebraMap_real m)
  obtain ⟨b, hb_sa, hb_unit, hb_dist⟩ :=
    (hasRealRankZero_iff_unital A).mp hA (a - algebraMap ℝ A m) ham_sa ε hε
  let p : A := cfc ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) b
  have hp_proj : IsStarProjection p := TauCeti.isStarProjection_cfc_indicator b (Set.Ioi 0)
  have hp_cont : ContinuousOn ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (spectrum ℝ b) :=
    hb_unit.continuousOn_indicator_spectrum frontier_Ioi.subset
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hp0 : p ≠ 0 := by
    intro hp_eq
    have h_eqOn : (spectrum ℝ b).EqOn ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (0 : ℝ → ℝ) :=
      eqOn_of_cfc_eq_cfc (by simpa [p, cfc_zero] using hp_eq) hp_cont continuousOn_const hb_sa
    have hb_nonpos : b ≤ 0 := by
      rw [← map_zero (algebraMap ℝ A)]
      exact le_algebraMap_of_spectrum_le (r := (0 : ℝ)) (fun y hy ↦ by
        by_contra hgt
        have h1 : ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) y = 1 :=
          Set.indicator_of_mem (not_le.mp hgt) 1
        have h0 := h_eqOn hy
        rw [h1] at h0
        exact one_ne_zero h0) hb_sa
    have hdiff_sa : IsSelfAdjoint ((a - algebraMap ℝ A m) - b) := ham_sa.sub hb_sa
    have ham_le : a - algebraMap ℝ A m ≤ algebraMap ℝ A ‖b - (a - algebraMap ℝ A m)‖ := by
      calc a - algebraMap ℝ A m
          = ((a - algebraMap ℝ A m) - b) + b := by abel
        _ ≤ algebraMap ℝ A ‖(a - algebraMap ℝ A m) - b‖ + 0 :=
            add_le_add hdiff_sa.le_algebraMap_norm_self hb_nonpos
        _ = algebraMap ℝ A ‖b - (a - algebraMap ℝ A m)‖ := by rw [add_zero, norm_sub_rev]
    have hspec_le : t - m ≤ ‖b - (a - algebraMap ℝ A m)‖ :=
      (le_algebraMap_iff_spectrum_le ham_sa).mp ham_le (t - m) (spectrum_shift_mem_sub ht)
    have htm : t - m = 2 * ε := by dsimp only [m, ε]; ring
    linarith
  have hp1 : p ≠ 1 := by
    intro hp_eq
    have h_eqOn :
        (spectrum ℝ b).EqOn ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) :=
      eqOn_of_cfc_eq_cfc (by simpa [p, cfc_const_one ℝ b hb_sa] using hp_eq)
        hp_cont continuousOn_const hb_sa
    have hb_nonneg : 0 ≤ b := by
      rw [← map_zero (algebraMap ℝ A)]
      exact algebraMap_le_of_le_spectrum (r := (0 : ℝ)) (fun y hy ↦ by
        by_contra hlt
        have h0 : ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) y = 0 :=
          Set.indicator_of_notMem (not_lt.mpr (not_le.mp hlt).le) 1
        have h1 := h_eqOn hy
        rw [h0] at h1
        exact zero_ne_one h1) hb_sa
    have hdiff_sa : IsSelfAdjoint (b - (a - algebraMap ℝ A m)) := hb_sa.sub ham_sa
    have hle_am : algebraMap ℝ A (-‖b - (a - algebraMap ℝ A m)‖) ≤ a - algebraMap ℝ A m := by
      have hneg : -(a - algebraMap ℝ A m) ≤ algebraMap ℝ A ‖b - (a - algebraMap ℝ A m)‖ := by
        calc -(a - algebraMap ℝ A m)
            = (b - (a - algebraMap ℝ A m)) + (-b) := by abel
          _ ≤ algebraMap ℝ A ‖b - (a - algebraMap ℝ A m)‖ + 0 :=
              add_le_add hdiff_sa.le_algebraMap_norm_self (neg_nonpos.mpr hb_nonneg)
          _ = algebraMap ℝ A ‖b - (a - algebraMap ℝ A m)‖ := add_zero _
      rw [map_neg, neg_le]
      exact hneg
    have hspec_ge : -‖b - (a - algebraMap ℝ A m)‖ ≤ s - m :=
      (algebraMap_le_iff_le_spectrum ham_sa).mp hle_am (s - m) (spectrum_shift_mem_sub hs)
    have hsm : s - m = -(2 * ε) := by dsimp only [m, ε]; ring
    linarith
  exact ⟨p, hp_proj, hp0, hp1⟩

end NontrivialProjection

section ProjectionSpan

private lemma continuousOn_indicator_Ioo_of_notMem {s : Set ℝ} {α β : ℝ} (hαβ : α < β)
    (hα : α ∉ s) (hβ : β ∉ s) :
    ContinuousOn ((Set.Ioo α β).indicator (1 : ℝ → ℝ)) s := by
  classical
  rw [← Set.piecewise_eq_indicator]
  refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
  rw [frontier_Ioo hαβ] at hx
  rcases hx.2 with rfl | rfl
  · exact absurd hx.1 hα
  · exact absurd hx.1 hβ

private lemma exists_isSelfAdjoint_norm_sub_lt_and_forall_exists_isUnit
    {A : Type*} [CStarAlgebra A] (hA : HasRealRankZero A)
    (F : Finset (ℝ × ℝ)) (hF : ∀ p ∈ F, p.1 < p.2)
    {y : A} (hy : IsSelfAdjoint y) {r : ℝ} (hr : 0 < r) :
    ∃ z : A, IsSelfAdjoint z ∧ ‖z - y‖ < r ∧
      ∀ p ∈ F, ∃ t ∈ Set.Ioo p.1 p.2, IsUnit (z - algebraMap ℝ A t) := by
  classical
  induction F using Finset.induction_on generalizing r with
  | empty =>
    exact ⟨y, hy, by simpa using hr, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | @insert q F hqF ih =>
    have hq_lt : q.1 < q.2 := hF q (Finset.mem_insert_self q F)
    have hF_lt : ∀ p ∈ F, p.1 < p.2 := fun p hp ↦ hF p (Finset.mem_insert_of_mem hp)
    obtain ⟨z₀, hz₀_sa, hz₀_dist, hz₀_units⟩ := ih hF_lt (half_pos hr)
    let t : ℝ × ℝ → ℝ := fun p ↦ if hp : p ∈ F then (hz₀_units p hp).choose else 0
    have ht_mem : ∀ p ∈ F, t p ∈ Set.Ioo p.1 p.2 := fun p hp ↦ by
      simpa [t, hp] using (hz₀_units p hp).choose_spec.1
    have ht_unit : ∀ p ∈ F, IsUnit (z₀ - algebraMap ℝ A (t p)) := fun p hp ↦ by
      simpa [t, hp] using (hz₀_units p hp).choose_spec.2
    let U : Set A := ⋂ p ∈ F, (fun z : A ↦ z - algebraMap ℝ A (t p)) ⁻¹' {w : A | IsUnit w}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun p _ ↦ Units.isOpen.preimage (continuous_id.sub continuous_const)
    have hz₀_U : z₀ ∈ U := Set.mem_iInter₂.mpr fun p hp ↦ ht_unit p hp
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_U
    set δ : ℝ := min (r / 2) δ₀
    have hδ_pos : 0 < δ := lt_min (half_pos hr) hδ₀_pos
    set tq : ℝ := (q.1 + q.2) / 2
    have htq_mem : tq ∈ Set.Ioo q.1 q.2 :=
      ⟨by dsimp only [tq]; linarith, by dsimp only [tq]; linarith⟩
    have hsub_sa : IsSelfAdjoint (z₀ - algebraMap ℝ A tq) :=
      hz₀_sa.sub (isSelfAdjoint_algebraMap_real tq)
    obtain ⟨w, hw_sa, hw_unit, hw_dist⟩ :=
      (hasRealRankZero_iff_unital A).mp hA (z₀ - algebraMap ℝ A tq) hsub_sa δ hδ_pos
    refine ⟨w + algebraMap ℝ A tq, hw_sa.add (isSelfAdjoint_algebraMap_real tq), ?_, ?_⟩
    · have hzz₀ : (w + algebraMap ℝ A tq) - z₀ = w - (z₀ - algebraMap ℝ A tq) := by abel
      have hdist_zz₀ : ‖(w + algebraMap ℝ A tq) - z₀‖ < r / 2 :=
        hzz₀ ▸ hw_dist.trans_le (min_le_left _ _)
      calc ‖(w + algebraMap ℝ A tq) - y‖
          = ‖((w + algebraMap ℝ A tq) - z₀) + (z₀ - y)‖ := by congr 1; abel
        _ ≤ ‖(w + algebraMap ℝ A tq) - z₀‖ + ‖z₀ - y‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := add_lt_add hdist_zz₀ hz₀_dist
        _ = r := add_halves r
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpF
      · exact ⟨tq, htq_mem, by simpa using hw_unit⟩
      · have hzz₀ : (w + algebraMap ℝ A tq) - z₀ = w - (z₀ - algebraMap ℝ A tq) := by abel
        have hball : w + algebraMap ℝ A tq ∈ Metric.ball z₀ δ₀ := by
          rw [Metric.mem_ball, dist_eq_norm, hzz₀]
          exact hw_dist.trans_le (min_le_right _ _)
        exact ⟨t p, ht_mem p hpF, Set.mem_iInter₂.mp (hδ₀_ball hball) p hpF⟩

private lemma indicator_step_sum_eval {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {y : ℝ} (hy_low : t 0 < y) (hy_high : y < t (Fin.last m))
    (hy_ne : ∀ j : Fin (m + 1), y ≠ t j) :
    ∃ k₀ : Fin m, y ∈ Set.Ioo (t k₀.castSucc) (t k₀.succ) ∧
      (∑ k : Fin m, t k.succ * (Set.Ioo (t k.castSucc) (t k.succ)).indicator (1 : ℝ → ℝ) y) =
        t k₀.succ := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ t j < y)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_low⟩⟩
  let j₀ : Fin (m + 1) := S.max' hS_ne
  have hj₀_mem : t j₀ < y := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hj₀_ne_last : j₀ ≠ Fin.last m := fun heq ↦ by
    rw [heq] at hj₀_mem; linarith
  have hj₀_lt : j₀.val < m :=
    lt_of_le_of_ne (Fin.is_le j₀) (fun hval ↦ hj₀_ne_last (Fin.ext hval))
  let k₀ : Fin m := ⟨j₀.val, hj₀_lt⟩
  have hk₀_cast : k₀.castSucc = j₀ := Fin.ext rfl
  have hk₀_low : t k₀.castSucc < y := hk₀_cast ▸ hj₀_mem
  have hk₀_not_S : k₀.succ ∉ S := fun hmem ↦ by
    have hle : k₀.succ ≤ j₀ := S.le_max' k₀.succ hmem
    have hlt : j₀ < k₀.succ := hk₀_cast ▸ Fin.castSucc_lt_succ
    exact (not_lt.mpr hle) hlt
  have hk₀_le : y ≤ t k₀.succ := by
    by_contra hlt
    exact hk₀_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
  have hk₀_high : y < t k₀.succ :=
    lt_of_le_of_ne hk₀_le fun heq ↦ hy_ne k₀.succ heq
  refine ⟨k₀, ⟨hk₀_low, hk₀_high⟩, ?_⟩
  rw [Finset.sum_eq_single k₀]
  · have hy_mem : y ∈ Set.Ioo (t k₀.castSucc) (t k₀.succ) := ⟨hk₀_low, hk₀_high⟩
    simp [Set.indicator_of_mem hy_mem]
  · intro k _ hk_ne
    have hnot : y ∉ Set.Ioo (t k.castSucc) (t k.succ) := fun hyk ↦ by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have htk : t k.succ ≤ t k₀.castSucc := ht.monotone hlt
        linarith [hyk.2]
      · have htk : t k₀.succ ≤ t k.castSucc := ht.monotone hgt
        linarith [hyk.1]
    simp [Set.indicator_of_notMem hnot]
  · intro hk₀_mem
    exact (hk₀_mem (Finset.mem_univ k₀)).elim

/-- **Explicit projection-span approximation in real rank zero:** every self-adjoint element `a`
of a unital complex $C^*$-algebra of real rank zero lies within any $\varepsilon > 0$ in norm of a
finite real linear combination of $*$-projections. -/
theorem HasRealRankZero.exists_real_linear_comb_isStarProjection_norm_sub_lt
    {A : Type*} [CStarAlgebra A] (hA : HasRealRankZero A) {a : A} (ha : IsSelfAdjoint a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (p : Fin n → A),
      (∀ i, IsStarProjection (p i)) ∧ ‖(∑ i, r i • p i) - a‖ < ε := by
  set R : ℝ := ‖a‖ + 2
  have hR_pos : 0 < R := by positivity
  set η : ℝ := min (ε / 4) 1
  have hη_pos : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max 1 (2 * R / η))
  set h : ℝ := 2 * R / ((m + 1 : ℕ) : ℝ)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (by positivity) hm1_pos
  have hh_lt_η : h < η := by
    have h2 : 2 * R / η < m := (le_max_right 1 (2 * R / η)).trans_lt hm_gt
    have h3 : 2 * R / η < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (div_lt_iff₀ hm1_pos).mpr <| by
      calc 2 * R = η * (2 * R / η) := (mul_div_cancel₀ _ hη_pos.ne').symm
        _ < η * ((m + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left h3 hη_pos
  have hh_eps : h < ε / 4 := hh_lt_η.trans_le (min_le_left _ _)
  have hh_one : h < 1 := hh_lt_η.trans_le (min_le_right _ _)
  let x : ℕ → ℝ := fun k ↦ -R + (k : ℝ) * h
  have hx_lt (k : ℕ) : x k < x (k + 1) := by
    dsimp only [x]; push_cast; linarith
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun k ↦ (hx_lt k).le
  have hx_last : x (m + 1) = R := by
    dsimp only [x, h]
    rw [mul_div_cancel₀ _ hm1_pos.ne']
    ring
  let F : Finset (ℝ × ℝ) := Finset.univ.image (fun k : Fin (m + 1) ↦ (x k.val, x (k.val + 1)))
  have hF_lt : ∀ q ∈ F, q.1 < q.2 := by
    intro q hq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
    exact hx_lt k.val
  obtain ⟨b, hb_sa, hb_dist, hb_units⟩ :=
    exists_isSelfAdjoint_norm_sub_lt_and_forall_exists_isUnit hA F hF_lt ha hh_pos
  have ht_exists (k : Fin (m + 1)) :
      ∃ u ∈ Set.Ioo (x k.val) (x (k.val + 1)), IsUnit (b - algebraMap ℝ A u) :=
    hb_units _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  choose t ht_mem ht_unit using ht_exists
  have ht_strictMono : StrictMono t := fun i j hij ↦ by
    have hij' : i.val + 1 ≤ j.val := hij
    calc t i < x (i.val + 1) := (ht_mem i).2
      _ ≤ x j.val := hx_mono hij'
      _ < t j := (ht_mem j).1
  have ht_notMem (k : Fin (m + 1)) : t k ∉ spectrum ℝ b := by
    rw [spectrum.mem_iff]
    exact not_not.mpr (by simpa [neg_sub] using (ht_unit k).neg)
  have hb_norm : ‖b‖ < ‖a‖ + 1 := by
    calc ‖b‖ = ‖(b - a) + a‖ := by congr 1; abel
      _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
      _ < h + ‖a‖ := by linarith
      _ < 1 + ‖a‖ := by linarith
      _ = ‖a‖ + 1 := add_comm _ _
  have ht0_lt : t 0 < -(‖a‖ + 1) := by
    have h1 : t 0 < x 1 := (ht_mem 0).2
    have hx1 : x 1 = -(‖a‖ + 2) + h := by simp [x, R]
    linarith
  have ht_last_gt : ‖a‖ + 1 < t (Fin.last m) := by
    have h1 : x m < t (Fin.last m) := (ht_mem (Fin.last m)).1
    have hxm : x m = R - h := by
      have : x m + h = x (m + 1) := by dsimp only [x]; push_cast; ring
      linarith [hx_last]
    have hR : R = ‖a‖ + 2 := rfl
    linarith
  let r : Fin m → ℝ := fun k ↦ t k.succ
  let p : Fin m → A := fun k ↦ cfc ((Set.Ioo (t k.castSucc) (t k.succ)).indicator (1 : ℝ → ℝ)) b
  have hp_proj : ∀ k, IsStarProjection (p k) := fun k ↦
    TauCeti.isStarProjection_cfc_indicator b (Set.Ioo (t k.castSucc) (t k.succ))
  have hp_cont (k : Fin m) :
      ContinuousOn ((Set.Ioo (t k.castSucc) (t k.succ)).indicator (1 : ℝ → ℝ)) (spectrum ℝ b) :=
    continuousOn_indicator_Ioo_of_notMem (ht_strictMono Fin.castSucc_lt_succ)
      (ht_notMem k.castSucc) (ht_notMem k.succ)
  let f : ℝ → ℝ :=
    fun y ↦ ∑ k : Fin m, r k * (Set.Ioo (t k.castSucc) (t k.succ)).indicator (1 : ℝ → ℝ) y
  have hf_cont : ContinuousOn f (spectrum ℝ b) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul (hp_cont k)
  have hcfc_f : cfc f b = ∑ k : Fin m, r k • p k := by
    have hf_sum : f = ∑ k : Fin m,
        fun y : ℝ ↦ r k * (Set.Ioo (t k.castSucc) (t k.succ)).indicator (1 : ℝ → ℝ) y := by
      ext y; simp [f]
    rw [hf_sum, cfc_sum_univ (fun k y ↦ r k * (Set.Ioo (t k.castSucc) (t k.succ)).indicator 1 y)
      b fun k ↦ continuousOn_const.mul (hp_cont k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact cfc_const_mul (r k) _ b (hp_cont k)
  have h_spec_approx : ∀ y ∈ spectrum ℝ b, ‖y - f y‖ ≤ ε / 2 := by
    intro y hy
    have hy_norm : |y| ≤ ‖b‖ := by
      simpa only [Real.norm_eq_abs] using
        IsometricContinuousFunctionalCalculus.norm_spectrum_le b hy hb_sa
    have hy_low : t 0 < y := by linarith [(abs_le.mp hy_norm).1]
    have hy_high : y < t (Fin.last m) := by linarith [(abs_le.mp hy_norm).2]
    obtain ⟨k₀, hyk₀, hfy_eq⟩ :=
      indicator_step_sum_eval ht_strictMono hy_low hy_high fun j heq ↦ ht_notMem j (heq ▸ hy)
    have h_low_x : x k₀.val < t k₀.castSucc := by
      simpa [Fin.val_castSucc] using (ht_mem k₀.castSucc).1
    have h_high_x : t k₀.succ < x (k₀.val + 2) := by
      simpa [Fin.val_succ, add_assoc] using (ht_mem k₀.succ).2
    have h_width : x (k₀.val + 2) - x k₀.val = 2 * h := by
      dsimp only [x]; push_cast; ring
    have hy_diff : |y - f y| ≤ ε / 2 := by
      rw [show f y = t k₀.succ from hfy_eq, abs_of_neg (sub_neg.mpr hyk₀.2), neg_sub]
      linarith [hyk₀.1]
    simpa only [Real.norm_eq_abs] using hy_diff
  have hb_approx : ‖b - ∑ k : Fin m, r k • p k‖ ≤ ε / 2 := by
    have hdiff : b - ∑ k : Fin m, r k • p k = cfc (fun y : ℝ ↦ y - f y) b := by
      rw [← hcfc_f, cfc_sub (fun y : ℝ ↦ y) f b continuousOn_id hf_cont, cfc_id' ℝ b hb_sa]
    rw [hdiff]
    exact norm_cfc_le (by positivity) h_spec_approx
  refine ⟨m, r, p, hp_proj, ?_⟩
  calc ‖(∑ i, r i • p i) - a‖
      = ‖((∑ i, r i • p i) - b) + (b - a)‖ := by congr 1; abel
    _ ≤ ‖(∑ i, r i • p i) - b‖ + ‖b - a‖ := norm_add_le _ _
    _ = ‖b - ∑ i, r i • p i‖ + ‖b - a‖ := by rw [norm_sub_rev]
    _ < ε / 2 + h := add_lt_add_of_le_of_lt hb_approx hb_dist
    _ < ε := by linarith

/-- **Projection-span density in real rank zero:** every self-adjoint element of a unital
complex $C^*$-algebra `A` of real rank zero lies in the norm closure of the real linear span of
$*$-projections in `A`. -/
theorem HasRealRankZero.mem_closure_realSpan_isStarProjection {A : Type*} [CStarAlgebra A]
    (hA : HasRealRankZero A) {a : A} (ha : IsSelfAdjoint a) :
    a ∈ closure ((Submodule.span ℝ {p : A | IsStarProjection p} : Submodule ℝ A) : Set A) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, r, p, hp, hdist⟩ :=
    hA.exists_real_linear_comb_isStarProjection_norm_sub_lt ha hε
  refine ⟨∑ i, r i • p i, ?_, ?_⟩
  · exact SetLike.mem_coe.mpr <| Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (r i) (Submodule.subset_span (hp i))
  · rwa [dist_eq_norm, norm_sub_rev]

end ProjectionSpan

section Witnesses

open scoped ComplexOrder

/-- Witness for `HasRealRankZero.exists_nontrivial_isStarProjection`: the non-scalar real-rank-zero
$C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` contains a nontrivial $*$-projection. -/
theorem exists_nontrivial_isStarProjection_cstarMatrix_two :
    ∃ p : CStarMatrix (Fin 2) (Fin 2) ℂ, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  have hne : (⊥ : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) ≠ ⊤ := by
    intro htop
    let e₀₀ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
    have he₀₀ : e₀₀ ∈ (⊥ : Subalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) := htop ▸ trivial
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp he₀₀
    have h00 : c = 1 := by
      have h := CStarMatrix.ext_iff.mpr hc 0 0
      simpa [e₀₀, Algebra.algebraMap_eq_smul_one] using h
    have h11 : c = 0 := by
      have h := CStarMatrix.ext_iff.mpr hc 1 1
      simpa [e₀₀, Algebra.algebraMap_eq_smul_one] using h
    exact one_ne_zero (h00.symm.trans h11)
  exact (hasRealRankZero_cstarMatrix 2).exists_nontrivial_isStarProjection hne

/-- Over any preconnected topological space `X`, the only $*$-projections in $C(X, \mathbb{C})$ are
$0$ and $1$. -/
theorem isStarProjection_continuousMap_iff {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {p : C(X, ℂ)} : IsStarProjection p ↔ p = 0 ∨ p = 1 := by
  constructor
  · intro hp
    let s : Set X := {x : X | p x = 1}
    have hpt (x : X) : p x = 0 ∨ p x = 1 := by
      by_cases hx : p x = 0
      · exact Or.inl hx
      · exact Or.inr <| mul_left_cancel₀ hx <| by
          simpa using DFunLike.congr_fun hp.isIdempotentElem.eq x
    have hs_closed : IsClosed s := isClosed_singleton.preimage p.continuous
    have hs_compl_closed : IsClosed sᶜ := by
      have heq : sᶜ = {x : X | p x = 0} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, s]
        exact ⟨fun h ↦ (hpt x).resolve_right h, fun h h1 ↦ zero_ne_one (h.symm.trans h1)⟩
      rw [heq]
      exact isClosed_singleton.preimage p.continuous
    have hs_clopen : IsClopen s := ⟨hs_closed, isClosed_compl_iff.mp hs_compl_closed⟩
    rcases isClopen_iff.mp hs_clopen with h_empty | h_univ
    · left
      ext x
      have hne1 : p x ≠ 1 := fun h1 ↦ by
        have hx : x ∈ s := h1
        rw [h_empty] at hx
        exact hx
      exact (hpt x).resolve_right hne1
    · right
      ext x
      have hx : x ∈ s := h_univ ▸ Set.mem_univ x
      exact hx
  · rintro (rfl | rfl)
    · exact .zero _
    · exact .one _

/-- **Sharpness of real rank zero for projection-span density:** the self-adjoint identity map
$t \mapsto (t : \mathbb{C})$ in $C([0, 1], \mathbb{C})$ does not belong to the norm closure of
the real linear span of $*$-projections in $C([0, 1], \mathbb{C})$. -/
theorem continuousMap_unitInterval_id_not_mem_closure_realSpan_isStarProjection :
    IsSelfAdjoint (⟨fun t : unitInterval ↦ ((t : ℝ) : ℂ),
      Complex.continuous_ofReal.comp continuous_subtypeVal⟩ : C(unitInterval, ℂ)) ∧
      (⟨fun t : unitInterval ↦ ((t : ℝ) : ℂ),
        Complex.continuous_ofReal.comp continuous_subtypeVal⟩ : C(unitInterval, ℂ)) ∉
        closure ((Submodule.span ℝ {p : C(unitInterval, ℂ) | IsStarProjection p} :
          Submodule ℝ C(unitInterval, ℂ)) : Set C(unitInterval, ℂ)) := by
  let f : C(unitInterval, ℂ) :=
    ⟨fun t : unitInterval ↦ ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtypeVal⟩
  refine ⟨?_, ?_⟩
  · ext t
    change star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
  · intro hf
    let evDiff : C(unitInterval, ℂ) → ℂ := fun g ↦ g 1 - g 0
    have hev_cont : Continuous evDiff :=
      (continuous_eval_const (1 : unitInterval)).sub (continuous_eval_const (0 : unitInterval))
    have hspan_sub :
        ((Submodule.span ℝ {p : C(unitInterval, ℂ) | IsStarProjection p} :
          Submodule ℝ C(unitInterval, ℂ)) : Set C(unitInterval, ℂ)) ⊆
          evDiff ⁻¹' {(0 : ℂ)} := by
      intro g hg
      have hle : Submodule.span ℝ {p : C(unitInterval, ℂ) | IsStarProjection p} ≤
          Submodule.span ℝ {(1 : C(unitInterval, ℂ))} := by
        rw [Submodule.span_le]
        intro p hp
        rcases isStarProjection_continuousMap_iff.mp hp with rfl | rfl
        · exact zero_mem _
        · exact Submodule.subset_span rfl
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle hg)
      simp [evDiff]
    have hclosed : IsClosed (evDiff ⁻¹' {(0 : ℂ)}) := isClosed_singleton.preimage hev_cont
    have hmem : evDiff f = 0 := (closure_minimal hspan_sub hclosed) hf
    have hval : evDiff f = 1 := by simp [evDiff, f]
    exact one_ne_zero (hval.symm.trans hmem)

end Witnesses

end CStarAlgebra
