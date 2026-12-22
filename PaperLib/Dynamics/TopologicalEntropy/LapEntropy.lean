module

public import PaperLib.Dynamics.Interval.PiecewiseMonotone
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import PaperLib.Dynamics.Interval.UnimodalMap
import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Dynamics.TopologicalEntropy.OpenCover

/-!
# Misiurewicz–Szlenk Theorem and Constant-Slope Piecewise Affine Entropy

This module proves the Misiurewicz–Szlenk theorem identifying the Bowen–Dinaburg topological
entropy $h_{\mathrm{top}}(f; [a, b])$ of a continuous piecewise monotone interval map $f$ with its
exponential lap growth rate $\lim_{n \to \infty} \frac{1}{n} \log \ell(f^n; [a, b])$, together with
the constant-slope piecewise affine formula $h_{\mathrm{top}}(f; [a, b]) = \max\{0, \log |s|\}$.

## Main declarations

- `Dynamics.coverEntropy_Icc_le_log_lapNumber`: single-iterate upper bound
  $h_{\mathrm{top}}(g; [a, b]) \le \log \ell(g; [a, b])$.
- `Dynamics.coverEntropy_Icc_lt_top_of_isPiecewiseMonotone`: finiteness of the topological entropy
  of any continuous piecewise monotone map on $[a, b]$.
- `Dynamics.coverEntropy_Icc_eq_lapGrowthRate`: Misiurewicz–Szlenk theorem equating
  `coverEntropy f (Set.Icc a b)` with `lapGrowthRate f a b` in `EReal`.
- `Dynamics.lapGrowthRate_eq_toReal_coverEntropy`: real-valued form equating `lapGrowthRate f a b`
  with `(coverEntropy f (Set.Icc a b)).toReal`.
- `Dynamics.tendsto_log_lapNumber_div_coverEntropy`: convergence of
  $\frac{1}{n} \log \ell(f^n; [a, b])$ to `coverEntropy f (Set.Icc a b)`.
- `Dynamics.coverEntropy_Icc_eq_log_abs_slope_of_piecewiseAffine`: exact topological entropy
  $\max\{0, \log |s|\}$ for continuous piecewise affine interval maps with constant slope $\pm s$.

## References

* José M. Amigó, Angel Giménez, *A simplified algorithm for the topological entropy of
  multimodal maps*, arXiv:2204.05722 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open ExpGrowth Filter Order Set Topology
open scoped ENNReal SetRel Uniformity

/-! ### Shared Auxiliary Lemmas -/

private lemma continuousOn_iterate_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_maps : MapsTo g (Icc a b) (Icc a b)) (k : ℕ) :
    ContinuousOn (g^[k]) (Icc a b) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact hg_cont.comp ih fun x hx ↦ hg_maps.iterate k hx

private lemma ereal_le_of_forall_gt {a b : EReal} (hb0 : 0 ≤ b)
    (h : ∀ β : ℝ, b < (β : EReal) → a ≤ (β : EReal)) : a ≤ b := by
  induction b with
  | bot => exact absurd hb0 (not_le_of_gt EReal.bot_lt_zero)
  | top => exact le_top
  | coe r =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact absurd (h (r + 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (h (r + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

private lemma exists_strictSubdivision_disjoint_of_finset {a b : ℝ} (hab : a < b) (P : Finset ℝ)
    (hP_sub : (P : Set ℝ) ⊆ Icc a b) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ), 1 ≤ N ∧ N ≤ P.card + 1 ∧
      IsStrictIntervalSubdivision t a b ∧ (∀ p ∈ P, p ∈ range t) ∧
      ∀ i : Fin N, Disjoint (↑P : Set ℝ) (Ioo (t i.castSucc) (t i.succ)) := by
  let Q : Finset ℝ := insert a (insert b P)
  have haQ : a ∈ Q := Finset.mem_insert_self a _
  have hbQ : b ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hQ_gt : 1 < Q.card := Finset.one_lt_card.2 ⟨a, haQ, b, hbQ, hab.ne⟩
  let N : ℕ := Q.card - 1
  have hN : 1 ≤ N := by omega
  have hQN : Q.card = N + 1 := by omega
  let t : Fin (N + 1) → ℝ := Q.orderEmbOfFin hQN
  have hQ_bounds : ∀ q ∈ Q, a ≤ q ∧ q ≤ b := fun q hq ↦ by
    simp only [Q, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hqP
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact hP_sub hqP
  have ht0 : t 0 = a := by
    have hz : t ⟨0, Nat.succ_pos N⟩ = Q.min' ⟨a, haQ⟩ :=
      Finset.orderEmbOfFin_zero hQN (Nat.succ_pos N)
    exact hz.trans (le_antisymm (Q.min'_le a haQ)
      (Q.le_min' ⟨a, haQ⟩ a fun q hq ↦ (hQ_bounds q hq).1))
  have htlast : t (Fin.last N) = b := by
    have hl : t ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N) Nat.one_pos⟩ = Q.max' ⟨b, hbQ⟩ :=
      Finset.orderEmbOfFin_last hQN (Nat.succ_pos N)
    exact hl.trans (le_antisymm (Q.max'_le ⟨b, hbQ⟩ b fun q hq ↦ (hQ_bounds q hq).2)
      (Q.le_max' b hbQ))
  have ht_strict : IsStrictIntervalSubdivision t a b :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨(Q.orderEmbOfFin hQN).strictMono, ht0, htlast⟩
  have ht_range : ∀ p ∈ P, p ∈ range t := fun p hp ↦ by
    rw [Finset.range_orderEmbOfFin Q hQN, Finset.mem_coe]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have ht_disj : ∀ i : Fin N, Disjoint (↑P : Set ℝ) (Ioo (t i.castSucc) (t i.succ)) :=
    fun i ↦ disjoint_left.2 fun q hqP hqIoo ↦ by
      obtain ⟨k₀, rfl⟩ := ht_range q (Finset.mem_coe.1 hqP)
      have hik : i.castSucc < k₀ := (Q.orderEmbOfFin hQN).strictMono.lt_iff_lt.1 hqIoo.1
      have hki : k₀ < i.succ := (Q.orderEmbOfFin hQN).strictMono.lt_iff_lt.1 hqIoo.2
      rw [Fin.lt_def, Fin.val_castSucc] at hik
      rw [Fin.lt_def, Fin.val_succ] at hki
      omega
  have hQ_le1 := Finset.card_insert_le a (insert b P)
  have hQ_le2 := Finset.card_insert_le b P
  have hQ_le : Q.card ≤ P.card + 2 := hQ_le1.trans (Nat.add_le_add_right hQ_le2 1)
  exact ⟨N, t, hN, by omega, ht_strict, ht_range, ht_disj⟩

/-! ### Misiurewicz–Szlenk Upper Bound -/

private lemma exists_finset_cut_monotone_Icc {h : ℝ → ℝ} {a b u v : ℝ} (hab : a < b)
    (huv : u ≤ v) (hcont : ContinuousOn h (Icc u v)) (hmono : IsMonotoneOnSet h (Icc u v))
    (himg : MapsTo h (Icc u v) (Icc a b)) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : Finset ℝ, C.card ≤ K + 3 ∧ u ∈ C ∧ v ∈ C ∧ (C : Set ℝ) ⊆ Icc u v ∧
      ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y → (∀ c ∈ C, ¬ (x < c ∧ c < y)) →
        |h x - h y| ≤ (b - a) / (K : ℝ) := by
  classical
  let p : ℕ → ℝ := fun j ↦ a + (j : ℝ) * (b - a) / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hp0 : p 0 = a := by simp [p]
  have hpK : p K = b := by simp only [p]; field_simp [hK_pos.ne']; ring
  have hp_step (j : ℕ) : p (j + 1) - p j = (b - a) / (K : ℝ) := by
    simp only [p, Nat.cast_add, Nat.cast_one]; ring
  let pick (j : Fin (K + 1)) : ℝ :=
    if hpt : ∃ x ∈ Icc u v, h x = p j.val then Classical.choose hpt else u
  have hpick_mem (j : Fin (K + 1)) : pick j ∈ Icc u v := by
    dsimp only [pick]
    split_ifs with hpt
    · exact (Classical.choose_spec hpt).1
    · exact ⟨le_rfl, huv⟩
  let C : Finset ℝ := insert u (insert v (Finset.univ.image pick))
  refine ⟨C, ?_, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, fun x hx y hy hxy hgap ↦ ?_⟩
  · calc C.card ≤ (insert v (Finset.univ.image pick)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((Finset.univ.image pick).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ (K + 1) + 1 + 1 := by
          gcongr; exact Finset.card_image_le.trans_eq (Finset.card_fin (K + 1))
      _ = K + 3 := by omega
  · intro c hc
    simp only [C, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, image_univ,
      mem_insert_iff, mem_range] at hc
    rcases hc with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨le_rfl, huv⟩
    · exact ⟨huv, le_rfl⟩
    · exact hpick_mem j
  · have hno_grid :
        ∀ j : Fin (K + 1), ¬ (min (h x) (h y) < p j.val ∧ p j.val < max (h x) (h y)) := by
      rintro j ⟨hj_lo, hj_hi⟩
      have hex : ∃ z ∈ Icc u v, h z = p j.val := by
        rcases hmono with hm | ha
        · have hle : h x ≤ h y := hm hx hy hxy
          rw [min_eq_left hle] at hj_lo; rw [max_eq_right hle] at hj_hi
          have hu_le : h u ≤ p j.val := (hm ⟨le_rfl, huv⟩ hx hx.1).trans hj_lo.le
          have hv_ge : p j.val ≤ h v := hj_hi.le.trans (hm hy ⟨huv, le_rfl⟩ hy.2)
          exact intermediate_value_Icc huv hcont ⟨hu_le, hv_ge⟩
        · have hle : h y ≤ h x := ha hx hy hxy
          rw [min_eq_right hle] at hj_lo; rw [max_eq_left hle] at hj_hi
          have hv_le : h v ≤ p j.val := (ha hy ⟨huv, le_rfl⟩ hy.2).trans hj_lo.le
          have hu_ge : p j.val ≤ h u := hj_hi.le.trans (ha ⟨le_rfl, huv⟩ hx hx.1)
          exact intermediate_value_Icc' huv hcont ⟨hv_le, hu_ge⟩
      have hz_eq : h (pick j) = p j.val := by
        simp only [pick, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).2
      have hz_mem : pick j ∈ Icc u v := hpick_mem j
      have hzC : pick j ∈ C :=
        Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      rcases hmono with hm | ha
      · have hle : h x ≤ h y := hm hx hy hxy
        rw [min_eq_left hle] at hj_lo; rw [max_eq_right hle] at hj_hi
        have hlt1 : x < pick j := by
          by_contra! hle1
          exact (hj_lo.trans_eq hz_eq.symm).not_ge (hm hz_mem hx hle1)
        have hlt2 : pick j < y := by
          by_contra! hle2
          exact (hz_eq.symm ▸ hj_hi).not_ge (hm hy hz_mem hle2)
        exact hgap (pick j) hzC ⟨hlt1, hlt2⟩
      · have hle : h y ≤ h x := ha hx hy hxy
        rw [min_eq_right hle] at hj_lo; rw [max_eq_left hle] at hj_hi
        have hlt1 : x < pick j := by
          by_contra! hle1
          exact (hz_eq.symm ▸ hj_hi).not_ge (ha hz_mem hx hle1)
        have hlt2 : pick j < y := by
          by_contra! hle2
          exact (hj_lo.trans_eq hz_eq.symm).not_ge (ha hy hz_mem hle2)
        exact hgap (pick j) hzC ⟨hlt1, hlt2⟩
    let lo := min (h x) (h y)
    let hi := max (h x) (h y)
    have hlo_Icc : lo ∈ Icc a b :=
      ⟨le_min (himg hx).1 (himg hy).1, min_le_of_left_le (himg hx).2⟩
    have hhi_Icc : hi ∈ Icc a b :=
      ⟨le_max_of_le_left (himg hx).1, max_le (himg hx).2 (himg hy).2⟩
    have h_abs_eq : |h x - h y| = hi - lo := by
      rcases le_total (h x) (h y) with hle | hle
      · simp [lo, hi, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      · simp [lo, hi, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [h_abs_eq]
    rcases eq_or_lt_of_le (min_le_max : lo ≤ hi) with heq | hlt
    · have h_eq : lo = hi := heq
      rw [h_eq, sub_self]; exact div_nonneg (sub_nonneg.mpr hab.le) hK_pos.le
    · have hlo_lt_b : lo < b := hlt.trans_le hhi_Icc.2
      let S := Finset.univ.filter (fun j : Fin (K + 1) ↦ p j.val ≤ lo)
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0.symm ▸ hlo_Icc.1⟩⟩
      let j₀ : Fin (K + 1) := S.max' hS_ne
      have hj₀_le : p j₀.val ≤ lo := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hj₀_lt_K : j₀.val < K := by
        by_contra! hge
        have hj₀_eq : j₀.val = K := Nat.le_antisymm (Nat.lt_succ_iff.mp j₀.isLt) hge
        rw [hj₀_eq, hpK] at hj₀_le
        exact hlo_lt_b.not_ge hj₀_le
      let j₁ : Fin (K + 1) := ⟨j₀.val + 1, by omega⟩
      have hlo_lt_j₁ : lo < p j₁.val := by
        by_contra! hle1
        have hj₁_mem : j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩
        have := Finset.le_max' S j₁ hj₁_mem
        change j₀.val + 1 ≤ j₀.val at this
        omega
      have hhi_le_j₁ : hi ≤ p j₁.val := by
        by_contra! hgt1
        exact hno_grid j₁ ⟨hlo_lt_j₁, hgt1⟩
      linarith [hp_step j₀.val]

private lemma coverMincard_Icc_le_of_lapNumber {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_maps : MapsTo g (Icc a b) (Icc a b))
    (hg_pm : IsPiecewiseMonotoneOnIcc g a b) {U : SetRel ℝ ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε_U : ∀ {x y : ℝ}, dist x y < ε → (x, y) ∈ U) (n : ℕ) :
    coverMincard g (Icc a b) U n ≤
      (((2 + n * (⌊(b - a) / ε⌋₊ + 1 + 3)) * (lapNumber g a b) ^ n : ℕ) : ℕ∞) := by
  classical
  let K : ℕ := ⌊(b - a) / ε⌋₊ + 1
  have hK : 1 ≤ K := Nat.succ_pos _
  have hK_lt : (b - a) / (K : ℝ) < ε := by
    have h1 : (b - a) / ε < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [div_lt_iff₀ hK_pos]; rw [div_lt_iff₀ hε] at h1; linarith
  have hiter_pm : ∀ k : ℕ, IsPiecewiseMonotoneOnIcc (g^[k]) a b := fun k ↦ by
    rcases eq_or_lt_of_le k.zero_le with rfl | hk
    · exact ⟨1, le_rfl, fun i ↦ if i = 0 then a else b,
        ⟨Order.isIntervalSubdivision_two_iff.mpr hab.le, fun _ ↦ by
          simpa using isMonotoneOnSet_id _⟩⟩
    · exact hg_pm.iterate hg_cont hg_maps hk
  have hcell_cuts (k : ℕ) : ∃ P_k : Finset ℝ, P_k.card ≤ lapNumber (g^[k]) a b * (K + 3) ∧
      (P_k : Set ℝ) ⊆ Icc a b ∧
      ∃ (L_k : ℕ) (s : Fin (L_k + 1) → ℝ), 1 ≤ L_k ∧ L_k = lapNumber (g^[k]) a b ∧
        IsLapSubdivision (g^[k]) a b s ∧
        (∀ i : Fin L_k, s i.castSucc ∈ P_k ∧ s i.succ ∈ P_k) ∧
        (∀ i : Fin L_k, ∀ x ∈ Icc (s i.castSucc) (s i.succ),
          ∀ y ∈ Icc (s i.castSucc) (s i.succ), x ≤ y →
            (∀ p ∈ P_k, ¬ (x < p ∧ p < y)) → |(g^[k]) x - (g^[k]) y| ≤ (b - a) / (K : ℝ)) := by
    let L_k := lapNumber (g^[k]) a b
    have hL_k : 1 ≤ L_k := (hiter_pm k).one_le_lapNumber
    obtain ⟨s, hs⟩ := (hiter_pm k).exists_isLapSubdivision
    have hcuts : ∀ i : Fin L_k, ∃ C : Finset ℝ, C.card ≤ K + 3 ∧
        s i.castSucc ∈ C ∧ s i.succ ∈ C ∧ (C : Set ℝ) ⊆ Icc (s i.castSucc) (s i.succ) ∧
        ∀ x ∈ Icc (s i.castSucc) (s i.succ), ∀ y ∈ Icc (s i.castSucc) (s i.succ),
          x ≤ y → (∀ c ∈ C, ¬ (x < c ∧ c < y)) →
            |(g^[k]) x - (g^[k]) y| ≤ (b - a) / (K : ℝ) := fun i ↦ by
      have hi_le := hs.isIntervalSubdivision.apply_castSucc_le_succ i
      have hi_sub : Icc (s i.castSucc) (s i.succ) ⊆ Icc a b := fun x hx ↦
        ⟨(hs.isIntervalSubdivision.mem_Icc i.castSucc).1.trans hx.1,
          hx.2.trans (hs.isIntervalSubdivision.mem_Icc i.succ).2⟩
      exact exists_finset_cut_monotone_Icc hab hi_le
        ((continuousOn_iterate_Icc hg_cont hg_maps k).mono hi_sub)
        (hs.isMonotoneOnSet i) ((hg_maps.iterate k).mono_left hi_sub) hK
    choose C hC_card hC_lo hC_hi hC_sub hC_bound using hcuts
    refine ⟨Finset.univ.biUnion C, ?_, ?_, L_k, s, hL_k, rfl, hs,
      fun i ↦ ?_, fun i x hx y hy hxy hgap ↦ ?_⟩
    · calc (Finset.univ.biUnion C).card ≤ ∑ i : Fin L_k, (C i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin L_k, (K + 3) := Finset.sum_le_sum fun i _ ↦ hC_card i
        _ = L_k * (K + 3) := by simp
    · intro p hp
      simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, iUnion_true, mem_iUnion] at hp
      obtain ⟨i, hi⟩ := hp
      exact ⟨(hs.isIntervalSubdivision.mem_Icc i.castSucc).1.trans (hC_sub i hi).1,
        (hC_sub i hi).2.trans (hs.isIntervalSubdivision.mem_Icc i.succ).2⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hC_lo i⟩,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hC_hi i⟩⟩
    · exact hC_bound i x hx y hy hxy fun c hc ↦
        hgap c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩)
  choose P_k hP_card hP_sub L_k s hL_k_pos hL_k_eq hs hP_ends hP_bound using hcell_cuts
  let P : Finset ℝ := insert a (insert b ((Finset.range n).biUnion P_k))
  have ha_P : a ∈ P := Finset.mem_insert_self _ _
  have hb_P : b ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP_card_le : P.card ≤ (2 + n * (K + 3)) * (lapNumber g a b) ^ n := by
    have hL_pow (k : ℕ) (hk : k < n) : lapNumber (g^[k]) a b ≤ (lapNumber g a b) ^ n := by
      rcases k.eq_zero_or_pos with rfl | hk_pos
      · have h1 : lapNumber (g^[0]) a b = 1 := by
          rw [lapNumber_eq_one_iff]; exact ⟨hab.le, isMonotoneOnSet_id _⟩
        rw [h1]; exact Nat.one_le_pow _ _ hg_pm.one_le_lapNumber
      · exact (lapNumber_iterate_le_pow hg_pm hg_cont hg_maps hk_pos).trans
          (Nat.pow_le_pow_right hg_pm.one_le_lapNumber hk.le)
    have h1pow : 1 ≤ (lapNumber g a b) ^ n := Nat.one_le_pow _ _ hg_pm.one_le_lapNumber
    calc P.card ≤ (insert b ((Finset.range n).biUnion P_k)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((Finset.range n).biUnion P_k).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
      _ ≤ (∑ k ∈ Finset.range n, (P_k k).card) + 2 :=
            Nat.add_le_add_right Finset.card_biUnion_le 2
      _ ≤ (∑ k ∈ Finset.range n, lapNumber (g^[k]) a b * (K + 3)) + 2 := by
            gcongr with k _; exact hP_card k
      _ ≤ (∑ _k ∈ Finset.range n, (lapNumber g a b) ^ n * (K + 3)) + 2 := by
            gcongr with k hk; exact hL_pow k (Finset.mem_range.mp hk)
      _ = n * ((lapNumber g a b) ^ n * (K + 3)) + 2 := by simp
      _ ≤ n * ((lapNumber g a b) ^ n * (K + 3)) + 2 * (lapNumber g a b) ^ n := by
            gcongr; exact Nat.le_mul_of_pos_right 2 h1pow
      _ = (2 + n * (K + 3)) * (lapNumber g a b) ^ n := by ring
  let leftPt (x : ℝ) : ℝ :=
    if hx : a ≤ x then (P.filter (· ≤ x)).max' ⟨a, Finset.mem_filter.mpr ⟨ha_P, hx⟩⟩ else a
  have hleft_mem {x : ℝ} (hx : x ∈ Icc a b) : leftPt x ∈ P := by
    dsimp only [leftPt]
    split_ifs with hx'
    · exact (Finset.mem_filter.mp
        (Finset.max'_mem (P.filter (· ≤ x)) ⟨a, Finset.mem_filter.mpr ⟨ha_P, hx'⟩⟩)).1
    · exact absurd hx.1 hx'
  have hleft_le {x : ℝ} (hx : x ∈ Icc a b) : leftPt x ≤ x := by
    dsimp only [leftPt]
    split_ifs with hx'
    · exact (Finset.mem_filter.mp
        (Finset.max'_mem (P.filter (· ≤ x)) ⟨a, Finset.mem_filter.mpr ⟨ha_P, hx'⟩⟩)).2
    · exact absurd hx.1 hx'
  have h_no_gap_of_eq {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y)
      (heq : leftPt x = leftPt y) : ∀ p ∈ P, ¬ (x < p ∧ p < y) := by
    rintro p hp ⟨hxp, hpy⟩
    have hp_le_left : p ≤ leftPt y := by
      dsimp only [leftPt]
      split_ifs with hy'
      · exact Finset.le_max' (P.filter (· ≤ y)) p (Finset.mem_filter.mpr ⟨hp, hpy.le⟩)
      · exact absurd hy.1 hy'
    linarith [hleft_le hx]
  have h_close_of_eq {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (heq : leftPt x = leftPt y) :
      ∀ k < n, dist (g^[k] x) (g^[k] y) < ε := fun k hk ↦ by
    rw [Real.dist_eq]
    have hk_bound {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
        (heq' : leftPt u = leftPt v) : |(g^[k]) u - (g^[k]) v| ≤ (b - a) / (K : ℝ) := by
      rcases eq_or_lt_of_le hu.2 with hub_eq | hub
      · have huv_eq : u = v := le_antisymm huv (hv.2.trans_eq hub_eq.symm)
        rw [huv_eq, sub_self, abs_zero]
        exact div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
      · obtain ⟨i, hi_mem, -⟩ := (hs k).isIntervalSubdivision.existsUnique_mem_Ico ⟨hu.1, hub⟩
        have hP_k_sub : P_k k ⊆ P := fun p hp ↦
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hp⟩))
        have hv_le : v ≤ s k i.succ := by
          by_contra! hlt
          exact h_no_gap_of_eq hu hv huv heq' (s k i.succ) (hP_k_sub (hP_ends k i).2)
            ⟨hi_mem.2, hlt⟩
        exact hP_bound k i u ⟨hi_mem.1, hi_mem.2.le⟩ v ⟨hi_mem.1.trans huv, hv_le⟩ huv
          fun p hp ↦ h_no_gap_of_eq hu hv huv heq' p (hP_k_sub hp)
    rcases le_total x y with hxy | hyx
    · exact (hk_bound hx hy hxy heq).trans_lt hK_lt
    · rw [abs_sub_comm]
      exact (hk_bound hy hx hyx heq.symm).trans_lt hK_lt
  let Q : Finset ℝ := P.filter (fun p ↦ ∃ x ∈ Icc a b, leftPt x = p)
  let rep (p : ℝ) : ℝ :=
    if hp : ∃ x ∈ Icc a b, leftPt x = p then Classical.choose hp else a
  have hrep_spec {p : ℝ} (hp : p ∈ Q) : rep p ∈ Icc a b ∧ leftPt (rep p) = p := by
    have hex : ∃ x ∈ Icc a b, leftPt x = p := (Finset.mem_filter.mp hp).2
    simp only [rep, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let S : Finset ℝ := Q.image rep
  have hcov : IsDynCoverOf g (Icc a b) U n S := fun y hy ↦ by
    have hq : leftPt y ∈ Q := Finset.mem_filter.mpr ⟨hleft_mem hy, y, hy, rfl⟩
    refine ⟨rep (leftPt y), Finset.mem_coe.mpr (Finset.mem_image_of_mem rep hq),
      mem_dynEntourage.mpr fun k hk ↦ hε_U ?_⟩
    rw [dist_comm]
    exact h_close_of_eq (hrep_spec hq).1 hy (hrep_spec hq).2 k hk
  refine hcov.coverMincard_le_card.trans ?_
  norm_cast
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hP_card_le)

private lemma poly_mul_le_exp_eventually (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ Real.exp (δ * (n : ℝ)) := by
  let N : ℕ := ⌊4 * C / δ ^ 2⌋₊ + 1
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hN_gt : 4 * C / δ ^ 2 < (n : ℝ) :=
    (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _ : 4 * C / δ ^ 2 < (N : ℝ)).trans_le
      (Nat.cast_le.mpr hn)
  have hquad : C * (n : ℝ) ≤ (δ * (n : ℝ)) ^ 2 / 4 := by
    have h1 : 4 * C < (n : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN_gt
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hexp_half : δ * (n : ℝ) / 2 + 1 ≤ Real.exp (δ * (n : ℝ) / 2) :=
    Real.add_one_le_exp _
  have hhalf_sq : (δ * (n : ℝ)) ^ 2 / 4 ≤ Real.exp (δ * (n : ℝ)) := by
    have hnn : 0 ≤ δ * (n : ℝ) / 2 := by positivity
    calc (δ * (n : ℝ)) ^ 2 / 4 = (δ * (n : ℝ) / 2) ^ 2 := by ring
      _ ≤ (δ * (n : ℝ) / 2 + 1) ^ 2 := by nlinarith
      _ ≤ (Real.exp (δ * (n : ℝ) / 2)) ^ 2 := by gcongr
      _ = Real.exp (δ * (n : ℝ)) := by rw [sq, ← Real.exp_add]; ring_nf
  exact hquad.trans hhalf_sq

/-- Single-iterate Misiurewicz–Szlenk upper bound: for every continuous piecewise monotone self-map
$g$ of $[a, b]$, $h_{\mathrm{top}}(g; [a, b]) \le \log \ell(g; [a, b])$. -/
theorem coverEntropy_Icc_le_log_lapNumber {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_maps : Set.MapsTo g (Set.Icc a b) (Set.Icc a b))
    (hg_pm : IsPiecewiseMonotoneOnIcc g a b) :
    coverEntropy g (Set.Icc a b) ≤ ((Real.log (lapNumber g a b : ℝ) : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Icc_self, coverEntropy_singleton]
    exact EReal.coe_nonneg.mpr
      (Real.log_nonneg (Nat.one_le_cast.mpr hg_pm.one_le_lapNumber))
  · have hL_ge : 1 ≤ lapNumber g a b := hg_pm.one_le_lapNumber
    have hL_pos : (0 : ℝ) < (lapNumber g a b : ℝ) := Nat.cast_pos.mpr hL_ge
    refine iSup₂_le fun W hW ↦ ?_
    obtain ⟨U, hU_uni, hU_symm, hU_W⟩ := comp_symm_mem_uniformity_sets hW
    obtain ⟨ε, hε, hε_U⟩ := Metric.mem_uniformity_dist.mp hU_uni
    have hle_δ : ∀ δ : ℝ, 0 < δ →
        coverEntropyEntourage g (Icc a b) U ≤
          ((Real.log (lapNumber g a b : ℝ) + δ : ℝ) : EReal) := fun δ hδ ↦ by
      let K₀ : ℕ := ⌊(b - a) / ε⌋₊ + 1
      have hcard_ev : ∀ᶠ n : ℕ in atTop,
          (coverMincard g (Icc a b) U n).toENNReal ≤
            ENNReal.ofReal (Real.exp ((Real.log (lapNumber g a b : ℝ) + δ) * (n : ℝ))) := by
        have hpoly := poly_mul_le_exp_eventually ((2 + (K₀ + 3) : ℕ) : ℝ) hδ
        filter_upwards [eventually_ge_atTop 1, hpoly] with n hn hpoly_n
        have hmin := coverMincard_Icc_le_of_lapNumber hab_lt hg_cont hg_maps hg_pm hε
          (fun hxy ↦ hε_U hxy) n
        have hle_nat : (coverMincard g (Icc a b) U n).toENNReal ≤
            (((2 + n * (K₀ + 3)) * (lapNumber g a b) ^ n : ℕ) : ℝ≥0∞) :=
          (ENat.toENNReal_mono hmin).trans_eq (by simp [K₀])
        refine hle_nat.trans ?_
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnat_le : ((2 + n * (K₀ + 3)) : ℝ) ≤ (2 + (K₀ + 3) : ℕ) * (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          push_cast
          nlinarith
        have hexp_eq : Real.exp ((Real.log (lapNumber g a b : ℝ) + δ) * (n : ℝ)) =
            Real.exp (δ * (n : ℝ)) * (lapNumber g a b : ℝ) ^ n := by
          rw [add_mul, Real.exp_add, mul_comm (Real.log _), Real.exp_natCast_mul,
            Real.exp_log hL_pos, mul_comm]
        rw [hexp_eq]
        push_cast
        exact mul_le_mul_of_nonneg_right (hnat_le.trans hpoly_n) (pow_nonneg hL_pos.le n)
      exact Eventually.expGrowthSup_le hcard_ev
    have hU_le : coverEntropyEntourage g (Icc a b) U ≤
        ((Real.log (lapNumber g a b : ℝ) : ℝ) : EReal) := by
      refine ereal_le_of_forall_gt
        (EReal.coe_nonneg.mpr (Real.log_nonneg (Nat.one_le_cast.mpr hL_ge))) fun β hβ ↦ ?_
      have hβ_gt : Real.log (lapNumber g a b : ℝ) < β := EReal.coe_lt_coe_iff.mp hβ
      exact (hle_δ (β - Real.log (lapNumber g a b : ℝ)) (sub_pos.mpr hβ_gt)).trans_eq
        (by simp [add_sub_cancel])
    calc coverEntropyEntourage g (Icc a b) W
        ≤ coverEntropyEntourage g (Icc a b) (U ○ U) :=
          coverEntropyEntourage_antitone g (Icc a b) hU_W
      _ ≤ coverEntropyEntourage g (Icc a b) U :=
          (coverEntropyEntourage_le_coverEntropyInfEntourage hg_maps).trans
            (coverEntropyInfEntourage_le_coverEntropyEntourage g (Icc a b) U)
      _ ≤ ((Real.log (lapNumber g a b : ℝ) : ℝ) : EReal) := hU_le

/-- Every continuous piecewise monotone self-map of a compact interval $[a, b]$ has finite
topological entropy ($h_{\mathrm{top}}(f; [a, b]) < \top$). -/
theorem coverEntropy_Icc_lt_top_of_isPiecewiseMonotone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) :
    coverEntropy f (Set.Icc a b) < ⊤ :=
  (coverEntropy_Icc_le_log_lapNumber hab hf_cont hmaps hf_pm).trans_lt (EReal.coe_lt_top _)

private lemma coverEntropy_Icc_le_lapGrowthRate {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) :
    coverEntropy f (Icc a b) ≤ ((lapGrowthRate f a b : ℝ) : EReal) := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  have h0 : 0 ≤ coverEntropy f (Icc a b) := coverEntropy_nonneg f hne
  have htop : coverEntropy f (Icc a b) < ⊤ :=
    coverEntropy_Icc_lt_top_of_isPiecewiseMonotone hab hf_cont hmaps hf_pm
  have hcoe : coverEntropy f (Icc a b) = ((coverEntropy f (Icc a b)).toReal : EReal) :=
    (EReal.coe_toReal htop.ne (lt_of_lt_of_le EReal.bot_lt_zero h0).ne').symm
  rw [hcoe, EReal.coe_le_coe_iff, lapGrowthRate_def]
  refine le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_uc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  have h_iter_ent : coverEntropy (f^[m]) (Icc a b) = (m : EReal) * coverEntropy f (Icc a b) :=
    coverEntropy_iterate_of_uniformContinuousOn h_uc subset_rfl hmaps hm
  have h_bound := coverEntropy_Icc_le_log_lapNumber hab (continuousOn_iterate_Icc hf_cont hmaps m)
    (fun x hx ↦ hmaps.iterate m hx) (hf_pm.iterate hf_cont hmaps hm)
  rw [h_iter_ent, hcoe, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h_bound
  calc (coverEntropy f (Icc a b)).toReal
      = ((m : ℝ) * (coverEntropy f (Icc a b)).toReal) / (m : ℝ) := by field_simp [hm_pos.ne']
    _ ≤ Real.log (lapNumber (f^[m]) a b : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right h_bound hm_pos.le

/-! ### Misiurewicz–Szlenk Lower Bound -/

private lemma strictMono_of_minimal_isLapSubdivision {g : ℝ → ℝ} {a b : ℝ}
    {s : Fin (lapNumber g a b + 1) → ℝ}
    (hg_pm : IsPiecewiseMonotoneOnIcc g a b) (hs : IsLapSubdivision g a b s) (hab : a < b) :
    StrictMono s := by
  let r := lapNumber g a b
  have hr : 1 ≤ r := hg_pm.one_le_lapNumber
  change Fin (r + 1) → ℝ at s
  by_contra hnot
  have hex : ∃ j : Fin r, s j.castSucc = s j.succ := by
    by_contra! hall
    exact hnot (Fin.strictMono_iff_lt_succ.mpr fun k ↦
      lt_of_le_of_ne (hs.isIntervalSubdivision.apply_castSucc_le_succ k) (hall k))
  obtain ⟨j, hj_eq⟩ := hex
  have hr2 : 2 ≤ r := by
    by_contra! hr_lt
    have hr1 : r = 1 := by omega
    have hj0 : j.val = 0 := by omega
    have hcast : j.castSucc = 0 := Fin.ext (by simp [hj0])
    have hsucc : j.succ = Fin.last r := Fin.ext (by simp [hj0, hr1])
    have h01 : s 0 = s (Fin.last r) := hcast ▸ hsucc ▸ hj_eq
    rw [hs.isIntervalSubdivision.apply_zero, hs.isIntervalSubdivision.apply_last] at h01
    exact hab.ne h01
  let m : Fin (r + 1) := if j.val = 0 then ⟨1, by omega⟩ else j.castSucc
  have hm_val : m.val = if j.val = 0 then 1 else j.val := by dsimp [m]; split_ifs <;> rfl
  have hm_pos : 0 < m.val := by rw [hm_val]; split_ifs <;> omega
  have hm_lt : m.val < r := by rw [hm_val]; split_ifs <;> omega
  have hm_eq : s ⟨m.val - 1, by omega⟩ = s m ∨ s m = s ⟨m.val + 1, by omega⟩ := by
    by_cases hj0 : j.val = 0
    · left
      have h1 : (⟨m.val - 1, by omega⟩ : Fin (r + 1)) = j.castSucc :=
        Fin.ext (by simp [hm_val, hj0])
      have h2 : m = j.succ := Fin.ext (by simp [hm_val, hj0])
      rw [h1, h2, hj_eq]
    · right
      have h1 : m = j.castSucc := Fin.ext (by simp [hm_val, hj0])
      have h2 : (⟨m.val + 1, by omega⟩ : Fin (r + 1)) = j.succ :=
        Fin.ext (by simp [hm_val, hj0])
      rw [congrArg s h1, congrArg s h2, hj_eq]
  let idx (i : Fin ((r - 1) + 1)) : Fin (r + 1) :=
    if h : i.val < m.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hidx_val (i : Fin ((r - 1) + 1)) :
      (idx i).val = if i.val < m.val then i.val else i.val + 1 := by
    dsimp only [idx]; split_ifs <;> rfl
  have hidx_mono : Monotone idx := fun a₁ a₂ ha ↦ by
    change (idx a₁).val ≤ (idx a₂).val; rw [hidx_val, hidx_val]; have : a₁.val ≤ a₂.val := ha
    split_ifs <;> omega
  have hs_mono (k : ℕ) (hk : k < r) (u v : Fin (r + 1)) (hu : u.val = k) (hv : v.val = k + 1) :
      IsMonotoneOnSet g (Icc (s u) (s v)) := by
    obtain rfl : u = (⟨k, hk⟩ : Fin r).castSucc := Fin.ext (by simp [hu])
    obtain rfl : v = (⟨k, hk⟩ : Fin r).succ := Fin.ext (by simp [hv])
    exact hs.isMonotoneOnSet ⟨k, hk⟩
  let s' : Fin ((r - 1) + 1) → ℝ := fun i ↦ s (idx i)
  have hs'_lap : IsLapSubdivision g a b s' := by
    refine ⟨Order.isIntervalSubdivision_iff.mpr ⟨fun a₁ a₂ ha ↦
        hs.isIntervalSubdivision.monotone (hidx_mono ha), ?_, ?_⟩, fun i ↦ ?_⟩
    · have h0 : idx 0 = 0 := Fin.ext (by simp [hidx_val, hm_pos])
      simpa [s', h0] using hs.isIntervalSubdivision.apply_zero
    · have hnr : ¬ (r - 1 < m.val) := by omega
      have hl : idx (Fin.last (r - 1)) = Fin.last r :=
        Fin.ext (by simp [hidx_val, hnr]; omega)
      simpa [s', hl] using hs.isIntervalSubdivision.apply_last
    · by_cases hi_lt : i.val + 1 < m.val
      · exact hs_mono i.val (by omega) _ _
          (by rw [hidx_val]; simp; omega) (by rw [hidx_val]; simp; omega)
      · by_cases hi_eq : i.val + 1 = m.val
        · rcases hm_eq with hm1 | hm2
          · have hlt : i.val < m.val := by omega
            have h1' : s (idx i.castSucc) = s m :=
              (congrArg s (Fin.ext (by simp [hidx_val, hlt]; omega))).trans hm1
            dsimp only [s']; rw [h1']
            exact hs_mono m.val hm_lt _ _ rfl (by simp [hidx_val, hi_lt]; omega)
          · have hlt : i.val < m.val := by omega
            have h2' : s (idx i.succ) = s m :=
              (congrArg s (Fin.ext (by simp [hidx_val, hi_lt]; omega))).trans hm2.symm
            dsimp only [s']; rw [h2']
            exact hs_mono i.val (by omega) _ _
              (by simp [hidx_val, hlt]) (by omega)
        · exact hs_mono (i.val + 1) (by omega) _ _
            (by rw [hidx_val]; simp; omega) (by rw [hidx_val]; simp; omega)
  have hle : r ≤ r - 1 := lapNumber_le_of_isLapSubdivision (by omega) hs'_lap
  omega

private lemma exists_split_monotone_of_small_diam {g : ℝ → ℝ} {a b : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {s : Fin (N + 1) → ℝ} (hs : IsLapSubdivision g a b s) (hs_strict : StrictMono s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ J : Set ℝ, J ⊆ Icc a b → (∀ x ∈ J, ∀ y ∈ J, |x - y| < δ) →
      ∃ c : ℝ, IsMonotoneOnSet g (J ∩ Iic c) ∧ IsMonotoneOnSet g (J ∩ Ici c) := by
  have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let δ : ℝ := (Finset.univ : Finset (Fin N)).inf' hne_fin fun i ↦ s i.succ - s i.castSucc
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact sub_pos.mpr (hs_strict Fin.castSucc_lt_succ)
  have hδ_le (i₁ i₂ : Fin (N + 1)) (h12 : i₁ < i₂) : δ ≤ s i₂ - s i₁ := by
    have hi_le : i₁.val + 1 ≤ i₂.val := h12
    let j : Fin N := ⟨i₁.val, by omega⟩
    have hj_le : δ ≤ s j.succ - s j.castSucc := Finset.inf'_le _ (Finset.mem_univ j)
    have h2_ge : s j.succ ≤ s i₂ := hs_strict.monotone (Fin.le_def.mpr (by simpa [j] using hi_le))
    have h1_eq : s j.castSucc = s i₁ := rfl
    linarith
  refine ⟨δ, hδ, fun J hJ_sub hJ_diam ↦ ?_⟩
  classical
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun k ↦ ∃ x ∈ J, ∃ y ∈ J, x ≤ s k ∧ s k ≤ y
  by_cases hS : S.Nonempty
  · obtain ⟨k, hk_S⟩ := hS
    obtain ⟨x₀, hx₀, y₀, hy₀, hxk, hky⟩ := (Finset.mem_filter.mp hk_S).2
    refine ⟨s k, ?_, ?_⟩
    · by_cases hlt : ∃ z ∈ J ∩ Iic (s k), z < s k
      · obtain ⟨z, ⟨hzJ, hzk⟩, hz_lt⟩ := hlt
        have hk0 : 0 < k.val := by
          by_contra! hk0'
          have hk_zero : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk0')
          rw [hk_zero, hs.isIntervalSubdivision.apply_zero] at hz_lt
          exact hz_lt.not_ge (hJ_sub hzJ).1
        let i : Fin N := ⟨k.val - 1, by omega⟩
        have hi_succ : i.succ = k := Fin.ext (by simp [i]; omega)
        have hsub : J ∩ Iic (s k) ⊆ Icc (s i.castSucc) (s i.succ) := fun w ⟨hwJ, hwk⟩ ↦ by
          refine ⟨?_, hi_succ ▸ hwk⟩
          by_contra! hw_lt
          have hdist_lt : |y₀ - w| < δ := hJ_diam y₀ hy₀ w hwJ
          have hsep : δ ≤ s k - s i.castSucc :=
            hδ_le i.castSucc k (by rw [← hi_succ]; exact Fin.castSucc_lt_succ)
          have hwy : s i.castSucc ≤ s k :=
            hs_strict.monotone (by rw [← hi_succ]; exact Fin.castSucc_le_succ i)
          have := abs_of_nonneg (sub_nonneg.mpr (by linarith : w ≤ y₀))
          linarith
        exact (hs.isMonotoneOnSet i).mono hsub
      · push Not at hlt
        exact isMonotoneOnSet_of_subsingleton g fun z₁ hz₁ z₂ hz₂ ↦
          (le_antisymm hz₁.2 (hlt z₁ hz₁)).trans (le_antisymm hz₂.2 (hlt z₂ hz₂)).symm
    · by_cases hgt : ∃ z ∈ J ∩ Ici (s k), s k < z
      · obtain ⟨z, ⟨hzJ, hzk⟩, hk_lt⟩ := hgt
        have hkN : k.val < N := by
          by_contra! hkN'
          have hk_last : k = Fin.last N :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) hkN')
          rw [hk_last, hs.isIntervalSubdivision.apply_last] at hk_lt
          exact hk_lt.not_ge (hJ_sub hzJ).2
        let i : Fin N := ⟨k.val, hkN⟩
        have hi_cast : i.castSucc = k := rfl
        have hsub : J ∩ Ici (s k) ⊆ Icc (s i.castSucc) (s i.succ) := fun w ⟨hwJ, hwk⟩ ↦ by
          refine ⟨hi_cast ▸ hwk, ?_⟩
          by_contra! hw_gt
          have hdist_lt : |w - x₀| < δ := hJ_diam w hwJ x₀ hx₀
          have hsep : δ ≤ s i.succ - s k :=
            hδ_le k i.succ (by rw [← hi_cast]; exact Fin.castSucc_lt_succ)
          have := abs_of_nonneg (sub_nonneg.mpr (by linarith : x₀ ≤ w))
          linarith
        exact (hs.isMonotoneOnSet i).mono hsub
      · push Not at hgt
        exact isMonotoneOnSet_of_subsingleton g fun z₁ hz₁ z₂ hz₂ ↦
          (le_antisymm (hgt z₁ hz₁) hz₁.2).trans (le_antisymm (hgt z₂ hz₂) hz₂.2).symm
  · rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨a, Or.inl (by simp [MonotoneOn]), Or.inl (by simp [MonotoneOn])⟩
    · have hIcc_union := hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hN
      have hx₀_Icc : x₀ ∈ ⋃ i : Fin N, Icc (s i.castSucc) (s i.succ) :=
        hIcc_union ▸ hJ_sub hx₀
      obtain ⟨i, hi_mem⟩ := mem_iUnion.mp hx₀_Icc
      have hJ_in : J ⊆ Icc (s i.castSucc) (s i.succ) := fun y hy ↦ by
        refine ⟨?_, ?_⟩
        · by_contra! hy_lt
          exact hS ⟨i.castSucc, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, y, hy, x₀, hx₀, hy_lt.le, hi_mem.1⟩⟩
        · by_contra! hy_gt
          exact hS ⟨i.succ, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, x₀, hx₀, y, hy, hi_mem.2, hy_gt.le⟩⟩
      exact ⟨a, (hs.isMonotoneOnSet i).mono (inter_subset_left.trans hJ_in),
        (hs.isMonotoneOnSet i).mono (inter_subset_left.trans hJ_in)⟩

private lemma ordConnected_inter_preimage_of_isMonotoneOnSet {g : ℝ → ℝ} {J B : Set ℝ}
    (hJ : J.OrdConnected) (hB : B.OrdConnected) (hg : IsMonotoneOnSet g J) :
    (J ∩ g ⁻¹' B).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ⟨hJ.out hx.1 hy.1 hz, ?_⟩⟩
  rcases hg with hm | ha
  · exact hB.out hx.2 hy.2 ⟨hm hx.1 (hJ.out hx.1 hy.1 hz) hz.1, hm (hJ.out hx.1 hy.1 hz) hy.1 hz.2⟩
  · exact hB.out hy.2 hx.2 ⟨ha (hJ.out hx.1 hy.1 hz) hy.1 hz.2, ha hx.1 (hJ.out hx.1 hy.1 hz) hz.1⟩

private lemma dynSetCover_cell_pieces {g : ℝ → ℝ} {a b δ : ℝ}
    (hmaps : MapsTo g (Icc a b) (Icc a b))
    (hsplit : ∀ J : Set ℝ, J ⊆ Icc a b → (∀ x ∈ J, ∀ y ∈ J, |x - y| < δ) →
      ∃ c : ℝ, IsMonotoneOnSet g (J ∩ Iic c) ∧ IsMonotoneOnSet g (J ∩ Ici c))
    (U : Set (Set ℝ)) (hU_diam : ∀ A ∈ U, A.OrdConnected ∧ ∀ x ∈ A, ∀ y ∈ A, |x - y| < δ) :
    ∀ k : ℕ, 1 ≤ k → ∀ A : Fin k → Set ℝ, (∀ t : Fin k, A t ∈ U) →
      ∃ (m : ℕ) (J : Fin m → Set ℝ), m ≤ 2 ^ k ∧
        (∀ r, (J r).OrdConnected ∧ J r ⊆ Icc a b ∧ IsMonotoneOnSet (g^[k]) (J r)) ∧
        (Icc a b ∩ ⋂ t : Fin k, (g^[t.val]) ⁻¹' A t) ⊆ ⋃ r : Fin m, J r := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  induction k' with
  | zero =>
    intro A hA
    have hA0 := hU_diam (A 0) (hA 0)
    let D := Icc a b ∩ A 0
    have hD_sub : D ⊆ Icc a b := inter_subset_left
    have hD_diam : ∀ x ∈ D, ∀ y ∈ D, |x - y| < δ := fun x hx y hy ↦ hA0.2 x hx.2 y hy.2
    obtain ⟨c, hc1, hc2⟩ := hsplit D hD_sub hD_diam
    have hD_ord : D.OrdConnected := ordConnected_Icc.inter hA0.1
    refine ⟨2, fun r ↦ if r = 0 then D ∩ Iic c else D ∩ Ici c,
      by norm_num, fun r ↦ ?_, fun x hx ↦ ?_⟩
    · fin_cases r
      · exact ⟨hD_ord.inter ordConnected_Iic, inter_subset_left.trans hD_sub, by simpa using hc1⟩
      · exact ⟨hD_ord.inter ordConnected_Ici, inter_subset_left.trans hD_sub, by simpa using hc2⟩
    · have hxD : x ∈ D := ⟨hx.1, by simpa using mem_iInter.mp hx.2 0⟩
      rcases le_total x c with hxc | hcx
      · exact mem_iUnion.mpr ⟨0, by simp [hxD, hxc]⟩
      · exact mem_iUnion.mpr ⟨1, by simp [hxD, hcx]⟩
  | succ k' ih =>
    intro A hA
    let A' : Fin (k' + 1) → Set ℝ := fun t ↦ A t.castSucc
    have hA' : ∀ t, A' t ∈ U := fun t ↦ hA t.castSucc
    obtain ⟨m, J, hm_le, hJ_props, hJ_cov⟩ := ih (by omega) A' hA'
    have hA_last := hU_diam (A (Fin.last (k' + 1))) (hA (Fin.last (k' + 1)))
    let B : Set ℝ := Icc a b ∩ A (Fin.last (k' + 1))
    have hB_ord : B.OrdConnected := ordConnected_Icc.inter hA_last.1
    have hB_diam : ∀ x ∈ B, ∀ y ∈ B, |x - y| < δ := fun x hx y hy ↦ hA_last.2 x hx.2 y hy.2
    obtain ⟨c, hc1, hc2⟩ := hsplit B inter_subset_left hB_diam
    let J' : Fin (2 * m) → Set ℝ := fun r ↦
      if r.val % 2 = 0 then J ⟨r.val / 2, by omega⟩ ∩ (g^[k' + 1]) ⁻¹' (B ∩ Iic c)
      else J ⟨r.val / 2, by omega⟩ ∩ (g^[k' + 1]) ⁻¹' (B ∩ Ici c)
    refine ⟨2 * m, J', ?_, fun r ↦ ?_, fun x hx ↦ ?_⟩
    · calc 2 * m ≤ 2 * 2 ^ (k' + 1) := by gcongr
        _ = 2 ^ (k' + 1 + 1) := by ring
    · have hhalf : r.val / 2 < m := by omega
      obtain ⟨hJ_ord, hJ_sub, hJ_mono⟩ := hJ_props ⟨r.val / 2, hhalf⟩
      dsimp only [J']
      split_ifs
      · refine ⟨ordConnected_inter_preimage_of_isMonotoneOnSet hJ_ord
          (hB_ord.inter ordConnected_Iic) hJ_mono, inter_subset_left.trans hJ_sub, ?_⟩
        rw [Function.iterate_succ']
        exact hc1.comp (hJ_mono.mono inter_subset_left)
          ((mapsTo_preimage _ _).mono_left inter_subset_right)
      · refine ⟨ordConnected_inter_preimage_of_isMonotoneOnSet hJ_ord
          (hB_ord.inter ordConnected_Ici) hJ_mono, inter_subset_left.trans hJ_sub, ?_⟩
        rw [Function.iterate_succ']
        exact hc2.comp (hJ_mono.mono inter_subset_left)
          ((mapsTo_preimage _ _).mono_left inter_subset_right)
    · have hx_sub : x ∈ Icc a b ∩ ⋂ t : Fin (k' + 1), (g^[t.val]) ⁻¹' A' t :=
        ⟨hx.1, mem_iInter.mpr fun t ↦ by simpa [A'] using mem_iInter.mp hx.2 t.castSucc⟩
      obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp (hJ_cov hx_sub)
      have hx_last : g^[k' + 1] x ∈ B :=
        ⟨hmaps.iterate (k' + 1) hx.1, by simpa using mem_iInter.mp hx.2 (Fin.last (k' + 1))⟩
      rcases le_total (g^[k' + 1] x) c with hle | hge
      · refine mem_iUnion.mpr ⟨⟨2 * r₀.val, by omega⟩, ?_⟩
        dsimp only [J']
        split_ifs with hmod
        · have hidx : (⟨(2 * r₀.val) / 2, by omega⟩ : Fin m) = r₀ := Fin.ext (by simp)
          rw [hidx]; exact ⟨hr₀, hx_last, hle⟩
        · omega
      · refine mem_iUnion.mpr ⟨⟨2 * r₀.val + 1, by omega⟩, ?_⟩
        dsimp only [J']
        split_ifs with hmod
        · omega
        · have hidx : (⟨(2 * r₀.val + 1) / 2, by omega⟩ : Fin m) = r₀ :=
            Fin.ext (by simp; omega)
          rw [hidx]; exact ⟨hr₀, hx_last, hge⟩

private lemma continuousOn_extend_isMonotoneOnSet_closure {h : ℝ → ℝ} {J : Set ℝ} {a b : ℝ}
    (hJ_ne : J.Nonempty) (hJ_ord : J.OrdConnected) (hJ_sub : J ⊆ Icc a b)
    (hh_cont : ContinuousOn h (Icc a b)) (hh_mono : IsMonotoneOnSet h J) :
    IsMonotoneOnSet h (Icc (sInf J) (sSup J)) := by
  let u := sInf J; let v := sSup J
  have hBdd_lo : BddBelow J := ⟨a, fun _ hx ↦ (hJ_sub hx).1⟩
  have hBdd_hi : BddAbove J := ⟨b, fun _ hx ↦ (hJ_sub hx).2⟩
  have huv : u ≤ v := by
    obtain ⟨w, hw⟩ := hJ_ne; exact (csInf_le hBdd_lo hw).trans (le_csSup hBdd_hi hw)
  have hau : a ≤ u := le_csInf hJ_ne fun _ hx ↦ (hJ_sub hx).1
  have hvb : v ≤ b := csSup_le hJ_ne fun _ hx ↦ (hJ_sub hx).2
  have hIcc_sub : Icc u v ⊆ Icc a b := fun _ hx ↦ ⟨hau.trans hx.1, hx.2.trans hvb⟩
  rcases eq_or_lt_of_le huv with h_eq | huv_lt
  · exact isMonotoneOnSet_of_subsingleton h
      (by dsimp [u, v] at h_eq; rw [h_eq, Icc_self]; exact subsingleton_singleton)
  · have hIoo_sub : Ioo u v ⊆ J := fun z hz ↦ by
      obtain ⟨p, hp, hpu⟩ := (csInf_lt_iff hBdd_lo hJ_ne).mp hz.1
      obtain ⟨q, hq, hqv⟩ := (lt_csSup_iff hBdd_hi hJ_ne).mp hz.2
      exact hJ_ord.out hp hq ⟨hpu.le, hqv.le⟩
    have hcont_uv : ContinuousOn h (Icc u v) := hh_cont.mono hIcc_sub
    have aux : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc u v) → MonotoneOn f (Ioo u v) →
        MonotoneOn f (Icc u v) := fun {f} hf_cont hf_mono x hx y hy hxy ↦ by
      rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · rfl
      · let z : ℝ := (x + y) / 2
        have hxz : x < z := by dsimp [z]; linarith
        have hzy : z < y := by dsimp [z]; linarith
        have hz_Ioo : z ∈ Ioo u v := ⟨hx.1.trans_lt hxz, hzy.trans_le hy.2⟩
        have hlim (d : ℝ) : Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := d)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        let p : ℕ → ℝ := fun n ↦ x + (z - x) / ((n : ℝ) + 1)
        have hp_le (n : ℕ) : p n ≤ z := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have := div_le_self (sub_nonneg.mpr hxz.le) h1; dsimp [p]; linarith
        have hp_Ioo (n : ℕ) : p n ∈ Ioo u v :=
          ⟨hx.1.trans_lt (by
            have hpos : 0 < (z - x) / ((n : ℝ) + 1) :=
              div_pos (sub_pos.mpr hxz) (by positivity)
            dsimp [p]; linarith),
            (hp_le n).trans_lt hz_Ioo.2⟩
        have hfx : f x ≤ f z := le_of_tendsto ((hf_cont.continuousWithinAt hx).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨by simpa [p] using tendsto_const_nhds.add (hlim (z - x)),
            Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hp_Ioo n)⟩))
          (Eventually.of_forall fun n ↦ hf_mono (hp_Ioo n) hz_Ioo (hp_le n))
        let q : ℕ → ℝ := fun n ↦ y - (y - z) / ((n : ℝ) + 1)
        have hq_ge (n : ℕ) : z ≤ q n := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have := div_le_self (sub_nonneg.mpr hzy.le) h1; dsimp [q]; linarith
        have hq_Ioo (n : ℕ) : q n ∈ Ioo u v :=
          ⟨hz_Ioo.1.trans_le (hq_ge n),
            (by
              have hpos : 0 < (y - z) / ((n : ℝ) + 1) :=
                div_pos (sub_pos.mpr hzy) (by positivity)
              dsimp [q]; linarith : q n < y).trans_le hy.2⟩
        have hfy : f z ≤ f y := ge_of_tendsto ((hf_cont.continuousWithinAt hy).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨by simpa [q] using tendsto_const_nhds.sub (hlim (y - z)),
            Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hq_Ioo n)⟩))
          (Eventually.of_forall fun n ↦ hf_mono hz_Ioo (hq_Ioo n) (hq_ge n))
        exact hfx.trans hfy
    rcases hh_mono.mono hIoo_sub with hm | ha
    · exact Or.inl (aux hcont_uv hm)
    · have hm' : MonotoneOn (fun t ↦ -h t) (Icc u v) :=
        aux hcont_uv.neg fun x hx y hy hxy ↦ neg_le_neg (ha hx hy hxy)
      exact Or.inr fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hm' hx hy hxy)

private lemma lapGrowthRate_Icc_le_log_two_add_coverEntropy {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_maps : MapsTo g (Icc a b) (Icc a b))
    (hg_pm : IsPiecewiseMonotoneOnIcc g a b) :
    lapGrowthRate g a b ≤ Real.log 2 + (coverEntropy g (Icc a b)).toReal := by
  classical
  have hL_ge : 1 ≤ lapNumber g a b := hg_pm.one_le_lapNumber
  obtain ⟨s, hs⟩ := hg_pm.exists_isLapSubdivision
  have hs_strict : StrictMono s := strictMono_of_minimal_isLapSubdivision hg_pm hs hab
  obtain ⟨δ, hδ, hsplit⟩ := exists_split_monotone_of_small_diam hL_ge hs hs_strict
  let U : Set (Set ℝ) := range fun x : ℝ ↦ Ioo (x - δ / 3) (x + δ / 3)
  have hU_open : IsOpenCover (Icc a b) U := by
    refine ⟨?_, fun x _ ↦ mem_sUnion.mpr ⟨Ioo (x - δ / 3) (x + δ / 3), ⟨x, rfl⟩, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩; exact isOpen_Ioo
    · constructor <;> linarith
  have hU_diam : ∀ A ∈ U, A.OrdConnected ∧ ∀ x ∈ A, ∀ y ∈ A, |x - y| < δ := by
    rintro _ ⟨z, rfl⟩
    refine ⟨ordConnected_Ioo, fun x hx y hy ↦ abs_lt.mpr ⟨by linarith [hx.1, hy.2],
      by linarith [hx.2, hy.1]⟩⟩
  have hU_lt_top : subcoverMincard (Icc a b) U < ⊤ :=
    subcoverMincard_lt_top_of_isCompact isCompact_Icc hU_open
  have hlap_bound : ∀ k : ℕ, 1 ≤ k →
      lapNumber (g^[k]) a b ≤
        3 * 2 ^ k * (subcoverMincard (Icc a b) (dynSetCover g U k)).toNat := fun k hk ↦ by
    have hk_fin : subcoverMincard (Icc a b) (dynSetCover g U k) < ⊤ :=
      subcoverMincard_dynSetCover_lt_top hg_maps hU_lt_top k
    obtain ⟨G, hGU, hGcov, hGcard⟩ :=
      (subcoverMincard_finite_iff (Icc a b) (dynSetCover g U k)).mp hk_fin
    let M : ℕ := (subcoverMincard (Icc a b) (dynSetCover g U k)).toNat
    have hG_eq : G.card = M := by
      have := congrArg ENat.toNat hGcard; simpa [M] using this
    have hM_ge : 1 ≤ M := by
      have : 1 ≤ subcoverMincard (Icc a b) (dynSetCover g U k) :=
        one_le_subcoverMincard_iff.mpr (nonempty_Icc.mpr hab.le)
      rw [← hGcard] at this
      exact hG_eq ▸ Nat.cast_le.mp this
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hE_pieces (E : Set ℝ) (hEG : E ∈ G) :
        ∃ (m : ℕ) (J : Fin m → Set ℝ), m ≤ 2 ^ k ∧
          (∀ r, (J r).OrdConnected ∧ J r ⊆ Icc a b ∧ IsMonotoneOnSet (g^[k]) (J r)) ∧
          (Icc a b ∩ E) ⊆ ⋃ r : Fin m, J r := by
      have hEdyn : E ∈ dynSetCover g U (k' + 1) := hk' ▸ hGU hEG
      obtain ⟨A, hAU, rfl⟩ := mem_dynSetCover_succ_iff.mp hEdyn
      have hA' : ∀ t : Fin k, A ⟨t.val, by omega⟩ ∈ U := fun t ↦ hAU ⟨t.val, by omega⟩
      obtain ⟨m, J, hm, hJ_props, hJ_cov⟩ :=
        dynSetCover_cell_pieces hg_maps hsplit U hU_diam k hk (fun t ↦ A ⟨t.val, by omega⟩) hA'
      refine ⟨m, J, hm, hJ_props, fun x ⟨hx_Icc, hxE⟩ ↦ hJ_cov ⟨hx_Icc, ?_⟩⟩
      simp only [mem_iInter, mem_preimage] at hxE ⊢
      intro t; exact hxE ⟨t.val, by omega⟩
    choose m_E J_E hm_E hJ_E_props hJ_E_cov using fun E : G ↦ hE_pieces E.val E.property
    let pieces : Finset (Σ E : G, Fin (m_E E)) := Finset.univ
    let P_E (p : Σ E : G, Fin (m_E E)) : Finset ℝ :=
      if (J_E p.1 p.2).Nonempty then {sInf (J_E p.1 p.2), sSup (J_E p.1 p.2)} else ∅
    let P : Finset ℝ := pieces.biUnion P_E
    have hP_sub : (P : Set ℝ) ⊆ Icc a b := by
      intro x hx
      simp only [P, Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨p, _, hp⟩ := hx
      dsimp only [P_E] at hp
      split_ifs at hp with hne
      · have hsub := (hJ_E_props p.1 p.2).2.1
        have h1 : a ≤ sInf (J_E p.1 p.2) := le_csInf hne fun _ hy ↦ (hsub hy).1
        have h2 : sInf (J_E p.1 p.2) ≤ sSup (J_E p.1 p.2) := by
          obtain ⟨w, hw⟩ := hne
          exact (csInf_le ⟨a, fun _ hy ↦ (hsub hy).1⟩ hw).trans
            (le_csSup ⟨b, fun _ hy ↦ (hsub hy).2⟩ hw)
        have h3 : sSup (J_E p.1 p.2) ≤ b := csSup_le hne fun _ hy ↦ (hsub hy).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨h1, h2.trans h3⟩
        · exact ⟨h1.trans h2, h3⟩
      · exact False.elim (Finset.notMem_empty _ hp)
    obtain ⟨N, t, hN, hN_le, ht_strict, _, ht_disj⟩ :=
      exists_strictSubdivision_disjoint_of_finset hab P hP_sub
    have ht_lap : IsLapSubdivision (g^[k]) a b t := by
      refine ⟨ht_strict.isIntervalSubdivision, fun i ↦ ?_⟩
      let x₀ : ℝ := (t i.castSucc + t i.succ) / 2
      have hti : t i.castSucc < t i.succ := ht_strict.apply_castSucc_lt_succ i
      have hx₀_Ioo : x₀ ∈ Ioo (t i.castSucc) (t i.succ) :=
        ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
      have hx₀_Icc : x₀ ∈ Icc a b :=
        ⟨(ht_strict.isIntervalSubdivision.mem_Icc i.castSucc).1.trans hx₀_Ioo.1.le,
          hx₀_Ioo.2.le.trans (ht_strict.isIntervalSubdivision.mem_Icc i.succ).2⟩
      obtain ⟨E, hEG, hx₀E⟩ := mem_iUnion₂.mp (hGcov hx₀_Icc)
      obtain ⟨r, hx₀r⟩ := mem_iUnion.mp (hJ_E_cov ⟨E, hEG⟩ ⟨hx₀_Icc, hx₀E⟩)
      have hJ_ne : (J_E ⟨E, hEG⟩ r).Nonempty := ⟨x₀, hx₀r⟩
      obtain ⟨hJ_ord, hJ_sub, hJ_mono⟩ := hJ_E_props ⟨E, hEG⟩ r
      let p : Σ E : G, Fin (m_E E) := ⟨⟨E, hEG⟩, r⟩
      have hu_mem_P : sInf (J_E p.1 p.2) ∈ P := by
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
        dsimp only [P_E]; split_ifs with h'
        · exact Finset.mem_insert_self _ _
        · exact absurd hJ_ne h'
      have hv_mem_P : sSup (J_E p.1 p.2) ∈ P := by
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
        dsimp only [P_E]; split_ifs with h'
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact absurd hJ_ne h'
      have hu_le_x₀ : sInf (J_E p.1 p.2) ≤ x₀ :=
        csInf_le ⟨a, fun _ hz ↦ (hJ_sub hz).1⟩ hx₀r
      have hx₀_le_v : x₀ ≤ sSup (J_E p.1 p.2) :=
        le_csSup ⟨b, fun _ hz ↦ (hJ_sub hz).2⟩ hx₀r
      have hu_le_lo : sInf (J_E p.1 p.2) ≤ t i.castSucc := by
        by_contra! hgt
        exact (disjoint_left.mp (ht_disj i) hu_mem_P) ⟨hgt, hu_le_x₀.trans_lt hx₀_Ioo.2⟩
      have hi_le_v : t i.succ ≤ sSup (J_E p.1 p.2) := by
        by_contra! hlt
        exact (disjoint_left.mp (ht_disj i) hv_mem_P) ⟨hx₀_Ioo.1.trans_le hx₀_le_v, hlt⟩
      have hcell_sub : Icc (t i.castSucc) (t i.succ) ⊆
          Icc (sInf (J_E p.1 p.2)) (sSup (J_E p.1 p.2)) := fun z hz ↦
        ⟨hu_le_lo.trans hz.1, hz.2.trans hi_le_v⟩
      exact (continuousOn_extend_isMonotoneOnSet_closure hJ_ne hJ_ord hJ_sub
        (continuousOn_iterate_Icc hg_cont hg_maps k) hJ_mono).mono hcell_sub
    have hP_card : P.card ≤ 2 * 2 ^ k * M := by
      have hP_E_card (p : Σ E : G, Fin (m_E E)) : (P_E p).card ≤ 2 := by
        dsimp only [P_E]; split_ifs
        · exact Finset.card_le_two
        · simp
      have hpieces_card : pieces.card ≤ 2 ^ k * M := by
        calc pieces.card = ∑ E : G, m_E E := by simp [pieces]
          _ ≤ ∑ _E : G, 2 ^ k := Finset.sum_le_sum fun E _ ↦ hm_E E
          _ = G.card * 2 ^ k := by simp
          _ = 2 ^ k * M := by rw [hG_eq, mul_comm]
      calc P.card ≤ ∑ p ∈ pieces, (P_E p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ pieces, 2 := Finset.sum_le_sum fun p _ ↦ hP_E_card p
        _ = pieces.card * 2 := by simp
        _ ≤ (2 ^ k * M) * 2 := by gcongr
        _ = 2 * 2 ^ k * M := by ring
    let K_prod : ℕ := 2 ^ k * M
    have hK_prod : 1 ≤ K_prod := Nat.mul_pos (pow_pos (by decide) k) hM_ge
    have hN_bound : N ≤ 3 * 2 ^ k * M := by
      have hP' : P.card ≤ 2 * K_prod := by simpa [K_prod, mul_assoc] using hP_card
      have hN' : N ≤ P.card + 1 := hN_le
      calc N ≤ 2 * K_prod + 1 := by omega
        _ ≤ 3 * K_prod := by omega
        _ = 3 * 2 ^ k * M := by dsimp [K_prod]; ring
    exact (lapNumber_le_of_isLapSubdivision hN ht_lap).trans hN_bound
  have hlog_ev : ∀ᶠ k : ℕ in atTop,
      Real.log (lapNumber (g^[k]) a b : ℝ) / (k : ℝ) ≤
        Real.log 3 / (k : ℝ) + Real.log 2 + akmLogSubcoverSeq g (Icc a b) U k / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_fin : subcoverMincard (Icc a b) (dynSetCover g U k) < ⊤ :=
      subcoverMincard_dynSetCover_lt_top hg_maps hU_lt_top k
    let M : ℕ := (subcoverMincard (Icc a b) (dynSetCover g U k)).toNat
    have hM_ge : 1 ≤ M := by
      have := (one_le_subcoverMincard_iff (C := dynSetCover g U k)).mpr
        (nonempty_Icc.mpr hab.le)
      have hM_coe : (M : ℕ∞) = subcoverMincard (Icc a b) (dynSetCover g U k) :=
        ENat.natCast_toNat hk_fin.ne
      rw [← hM_coe] at this
      exact Nat.cast_le.mp this
    have hiter_pm : IsPiecewiseMonotoneOnIcc (g^[k]) a b := hg_pm.iterate hg_cont hg_maps hk
    have hL_k_pos : (0 : ℝ) < (lapNumber (g^[k]) a b : ℝ) :=
      Nat.cast_pos.mpr hiter_pm.one_le_lapNumber
    have hnat_le : (lapNumber (g^[k]) a b : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ k * (M : ℝ) := by
      have h1 := hlap_bound k hk
      exact_mod_cast h1
    have hlog_le : Real.log (lapNumber (g^[k]) a b : ℝ) ≤
        Real.log 3 + (k : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge
      have hprod : Real.log ((3 : ℝ) * (2 : ℝ) ^ k * (M : ℝ)) =
          Real.log 3 + (k : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        rw [Real.log_mul (by positivity) hM_pos.ne',
          Real.log_mul (by norm_num) (pow_ne_zero k (by norm_num)),
          Real.log_pow]
      exact (Real.log_le_log hL_k_pos hnat_le).trans_eq hprod
    have hdiv : Real.log (lapNumber (g^[k]) a b : ℝ) / (k : ℝ) ≤
        Real.log 3 / (k : ℝ) + Real.log 2 + Real.log (M : ℝ) / (k : ℝ) := by
      have h2 := div_le_div_of_nonneg_right hlog_le hk_pos.le
      calc Real.log (lapNumber (g^[k]) a b : ℝ) / (k : ℝ)
          ≤ (Real.log 3 + (k : ℝ) * Real.log 2 + Real.log (M : ℝ)) / (k : ℝ) := h2
        _ = Real.log 3 / (k : ℝ) + Real.log 2 + Real.log (M : ℝ) / (k : ℝ) := by
          field_simp [hk_pos.ne']
    simpa [akmLogSubcoverSeq_apply, M] using hdiv
  have ht_lap : Tendsto (fun k : ℕ ↦ Real.log (lapNumber (g^[k]) a b : ℝ) / (k : ℝ))
      atTop (𝓝 (lapGrowthRate g a b)) :=
    tendsto_log_lapNumber_div_atTop hg_pm hg_cont hg_maps
  let L_U : ℝ := sInf ((fun n : ℕ ↦ akmLogSubcoverSeq g (Icc a b) U n / (n : ℝ)) '' Ici 1)
  have ht_akm : Tendsto (fun k : ℕ ↦ akmLogSubcoverSeq g (Icc a b) U k / (k : ℝ))
      atTop (𝓝 L_U) :=
    tendsto_akmLogSubcoverSeq_div (nonempty_Icc.mpr hab.le) hg_maps hU_lt_top
  have ht_rhs : Tendsto (fun k : ℕ ↦
        Real.log 3 / (k : ℝ) + Real.log 2 + akmLogSubcoverSeq g (Icc a b) U k / (k : ℝ))
      atTop (𝓝 (0 + Real.log 2 + L_U)) := by
    have ht_zero : Tendsto (fun k : ℕ ↦ Real.log 3 / (k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 3)).mul
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (ht_zero.add tendsto_const_nhds).add ht_akm
  have hle_LU : lapGrowthRate g a b ≤ Real.log 2 + L_U := by
    have h := le_of_tendsto_of_tendsto ht_lap ht_rhs hlog_ev
    linarith
  have hL_U_le_cover : L_U ≤ (coverEntropy g (Icc a b)).toReal := by
    have h_eq : akmCoverEntropy g (Icc a b) U = (L_U : EReal) :=
      akmCoverEntropy_eq_sInf (nonempty_Icc.mpr hab.le) hg_maps hU_lt_top
    have h_le1 : akmCoverEntropy g (Icc a b) U ≤ akmEntropy g (Icc a b) :=
      le_iSup₂ (f := fun V (_ : IsOpenCover (Icc a b) V) ↦ akmCoverEntropy g (Icc a b) V) U
        hU_open
    have h_le2 : akmEntropy g (Icc a b) = coverEntropy g (Icc a b) :=
      akmEntropy_eq_coverEntropy isCompact_Icc hg_maps
    have h0 : 0 ≤ coverEntropy g (Icc a b) := coverEntropy_nonneg g (nonempty_Icc.mpr hab.le)
    have htop : coverEntropy g (Icc a b) < ⊤ :=
      coverEntropy_Icc_lt_top_of_isPiecewiseMonotone hab.le hg_cont hg_maps hg_pm
    have hcoe : coverEntropy g (Icc a b) = ((coverEntropy g (Icc a b)).toReal : EReal) :=
      (EReal.coe_toReal htop.ne (lt_of_lt_of_le EReal.bot_lt_zero h0).ne').symm
    rw [h_eq, h_le2, hcoe, EReal.coe_le_coe_iff] at h_le1
    exact h_le1
  linarith

private lemma lapGrowthRate_iterate {f : ℝ → ℝ} {a b : ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hf_pm : IsPiecewiseMonotoneOnIcc f a b)
    {m : ℕ} (hm : 1 ≤ m) :
    lapGrowthRate (f^[m]) a b = (m : ℝ) * lapGrowthRate f a b := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hiter_cont : ContinuousOn (f^[m]) (Icc a b) := continuousOn_iterate_Icc hf_cont hmaps m
  have hiter_maps : MapsTo (f^[m]) (Icc a b) (Icc a b) := fun x hx ↦ hmaps.iterate m hx
  have hiter_pm : IsPiecewiseMonotoneOnIcc (f^[m]) a b := hf_pm.iterate hf_cont hmaps hm
  have ht1 : Tendsto (fun n : ℕ ↦ Real.log (lapNumber ((f^[m])^[n]) a b : ℝ) / (n : ℝ))
      atTop (𝓝 (lapGrowthRate (f^[m]) a b)) :=
    tendsto_log_lapNumber_div_atTop hiter_pm hiter_cont hiter_maps
  have ht_mul : Tendsto (fun n : ℕ ↦ m * n) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left m h) fun N ↦ ⟨N, by nlinarith⟩
  have ht2_base : Tendsto
      (fun n : ℕ ↦ Real.log (lapNumber (f^[m * n]) a b : ℝ) / ((m * n : ℕ) : ℝ))
      atTop (𝓝 (lapGrowthRate f a b)) :=
    (tendsto_log_lapNumber_div_atTop hf_pm hf_cont hmaps).comp ht_mul
  have ht2 : Tendsto
      (fun n : ℕ ↦ (m : ℝ) * (Real.log (lapNumber (f^[m * n]) a b : ℝ) / ((m * n : ℕ) : ℝ)))
      atTop (𝓝 ((m : ℝ) * lapGrowthRate f a b)) :=
    tendsto_const_nhds.mul ht2_base
  have hev_eq : (fun n : ℕ ↦ Real.log (lapNumber ((f^[m])^[n]) a b : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ (m : ℝ) * (Real.log (lapNumber (f^[m * n]) a b : ℝ) / ((m * n : ℕ) : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [← Function.iterate_mul, Nat.cast_mul]
    field_simp [hm_pos.ne', hn_pos.ne']
  exact tendsto_nhds_unique ht1 (ht2.congr' hev_eq.symm)

/-- **Misiurewicz–Szlenk theorem**: for every continuous piecewise monotone self-map $f$ of a
compact real interval $[a, b]$, the Bowen–Dinaburg topological entropy equals the exponential lap
growth rate in `EReal`: $h_{\mathrm{top}}(f; [a, b]) = h_{\mathrm{lap}}(f; [a, b])$. -/
theorem coverEntropy_Icc_eq_lapGrowthRate {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) :
    coverEntropy f (Set.Icc a b) = ((lapGrowthRate f a b : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Icc_self, coverEntropy_singleton]
    have hrate : lapGrowthRate f a a = 0 := by
      have ht : Tendsto (fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a a : ℝ) / (n : ℝ))
          atTop (𝓝 (lapGrowthRate f a a)) :=
        tendsto_log_lapNumber_div_atTop hf_pm hf_cont hmaps
      have ht0 : Tendsto (fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a a : ℝ) / (n : ℝ))
          atTop (𝓝 0) := by
        simp only [lapNumber_self, Nat.cast_one, Real.log_one, zero_div]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique ht ht0
    simp [hrate]
  · have h_upper := coverEntropy_Icc_le_lapGrowthRate hab hf_cont hmaps hf_pm
    have h0 : 0 ≤ coverEntropy f (Icc a b) := coverEntropy_nonneg f (nonempty_Icc.mpr hab)
    have htop : coverEntropy f (Icc a b) < ⊤ :=
      coverEntropy_Icc_lt_top_of_isPiecewiseMonotone hab hf_cont hmaps hf_pm
    have hcoe : coverEntropy f (Icc a b) = ((coverEntropy f (Icc a b)).toReal : EReal) :=
      (EReal.coe_toReal htop.ne (lt_of_lt_of_le EReal.bot_lt_zero h0).ne').symm
    have h_bound_m : ∀ m : ℕ, 1 ≤ m →
        lapGrowthRate f a b ≤ Real.log 2 / (m : ℝ) + (coverEntropy f (Icc a b)).toReal :=
      fun m hm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hiter_cont : ContinuousOn (f^[m]) (Icc a b) := continuousOn_iterate_Icc hf_cont hmaps m
        have hiter_maps : MapsTo (f^[m]) (Icc a b) (Icc a b) := fun x hx ↦ hmaps.iterate m hx
        have hiter_pm : IsPiecewiseMonotoneOnIcc (f^[m]) a b := hf_pm.iterate hf_cont hmaps hm
        have h_step := lapGrowthRate_Icc_le_log_two_add_coverEntropy hab_lt hiter_cont hiter_maps
          hiter_pm
        have h_uc : UniformContinuousOn f (Icc a b) :=
          isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
        have h_ent : coverEntropy (f^[m]) (Icc a b) = (m : EReal) * coverEntropy f (Icc a b) :=
          coverEntropy_iterate_of_uniformContinuousOn h_uc subset_rfl hmaps hm
        have h_toReal : (coverEntropy (f^[m]) (Icc a b)).toReal =
            (m : ℝ) * (coverEntropy f (Icc a b)).toReal := by
          conv_lhs => rw [h_ent, hcoe, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.toReal_coe]
        rw [lapGrowthRate_iterate hf_cont hmaps hf_pm hm, h_toReal] at h_step
        have hdiv := div_le_div_of_nonneg_right h_step hm_pos.le
        calc lapGrowthRate f a b = ((m : ℝ) * lapGrowthRate f a b) / (m : ℝ) := by
                field_simp [hm_pos.ne']
          _ ≤ (Real.log 2 + (m : ℝ) * (coverEntropy f (Icc a b)).toReal) / (m : ℝ) := hdiv
          _ = Real.log 2 / (m : ℝ) + (coverEntropy f (Icc a b)).toReal := by
                field_simp [hm_pos.ne']
    have ht_rhs : Tendsto (fun m : ℕ ↦ Real.log 2 / (m : ℝ) + (coverEntropy f (Icc a b)).toReal)
        atTop (𝓝 (0 + (coverEntropy f (Icc a b)).toReal)) := by
      have ht0 : Tendsto (fun m : ℕ ↦ Real.log 2 / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul
          tendsto_one_div_atTop_nhds_zero_nat
      exact ht0.add tendsto_const_nhds
    have h_lower_real : lapGrowthRate f a b ≤ (coverEntropy f (Icc a b)).toReal := by
      have h_le := le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs
        (eventually_atTop.mpr ⟨1, h_bound_m⟩)
      simpa using h_le
    rw [hcoe] at h_upper ⊢
    exact le_antisymm h_upper (EReal.coe_le_coe_iff.mpr h_lower_real)

/-- Real-valued Misiurewicz–Szlenk identity: for a continuous piecewise monotone self-map $f$
of $[a, b]$, `lapGrowthRate f a b = (coverEntropy f (Set.Icc a b)).toReal`. -/
theorem lapGrowthRate_eq_toReal_coverEntropy {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) :
    lapGrowthRate f a b = (coverEntropy f (Set.Icc a b)).toReal := by
  rw [coverEntropy_Icc_eq_lapGrowthRate hab hf_cont hmaps hf_pm, EReal.toReal_coe]

/-- Convergence of the normalized logarithmic lap numbers $\frac{1}{n} \log \ell(f^n; [a, b])$ to
the Bowen–Dinaburg topological entropy `(coverEntropy f (Set.Icc a b)).toReal`. -/
theorem tendsto_log_lapNumber_div_coverEntropy {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_pm : IsPiecewiseMonotoneOnIcc f a b) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (coverEntropy f (Set.Icc a b)).toReal) := by
  rw [← lapGrowthRate_eq_toReal_coverEntropy hab hf_cont hmaps hf_pm]
  exact tendsto_log_lapNumber_div_atTop hf_pm hf_cont hmaps

/-! ### Constant-Slope Piecewise Affine Entropy -/

private lemma piecewiseAffine_clamp_step_abs {g : ℝ → ℝ} {a b s : ℝ} {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht : Order.IsIntervalSubdivision t a b)
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        g y - g x = σ * s * (y - x))
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    let w : Fin (M + 1) → ℝ := fun j ↦ max u (min v (t j))
    w 0 = u ∧ w (Fin.last M) = v ∧ Monotone w ∧ (∀ j, w j ∈ Icc u v) ∧
      ∀ j : Fin M, |g (w j.succ) - g (w j.castSucc)| = |s| * (w j.succ - w j.castSucc) := by
  intro w
  have hw0 : w 0 = u := by
    dsimp [w]; rw [ht.apply_zero, min_eq_right (hu.1.trans huv), max_eq_left hu.1]
  have hw_last : w (Fin.last M) = v := by
    dsimp [w]; rw [ht.apply_last, min_eq_left hv.2, max_eq_right huv]
  have hw_mono : Monotone w := fun j₁ j₂ hj ↦
    max_le_max le_rfl (min_le_min le_rfl (ht.monotone hj))
  have hw_Icc (j : Fin (M + 1)) : w j ∈ Icc u v := by
    dsimp [w]; exact ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  refine ⟨hw0, hw_last, hw_mono, hw_Icc, fun j ↦ ?_⟩
  have ht_le : t j.castSucc ≤ t j.succ := ht.apply_castSucc_le_succ j
  have hw_le : w j.castSucc ≤ w j.succ := hw_mono (Fin.castSucc_le_succ j)
  by_cases hv_lo : v ≤ t j.castSucc
  · have h1 : w j.castSucc = v := by dsimp [w]; rw [min_eq_left hv_lo, max_eq_right huv]
    have h2 : w j.succ = v := by
      dsimp [w]; rw [min_eq_left (hv_lo.trans ht_le), max_eq_right huv]
    rw [h1, h2, sub_self, sub_self, abs_zero, mul_zero]
  · by_cases hu_hi : t j.succ ≤ u
    · have h1 : w j.castSucc = u := by
        dsimp [w]; exact max_eq_left (min_le_of_right_le (ht_le.trans hu_hi))
      have h2 : w j.succ = u := by
        dsimp [w]; exact max_eq_left (min_le_of_right_le hu_hi)
      rw [h1, h2, sub_self, sub_self, abs_zero, mul_zero]
    · push Not at hv_lo hu_hi
      have hmem1 : w j.castSucc ∈ Icc (t j.castSucc) (t j.succ) := by
        dsimp [w]
        exact ⟨le_max_of_le_right (le_min hv_lo.le le_rfl),
          max_le hu_hi.le ((min_le_right _ _).trans ht_le)⟩
      have hmem2 : w j.succ ∈ Icc (t j.castSucc) (t j.succ) := by
        dsimp [w]
        exact ⟨le_max_of_le_right (le_min hv_lo.le ht_le),
          max_le hu_hi.le (min_le_right _ _)⟩
      obtain ⟨σ, hσ, haff_j⟩ := haff j
      rw [haff_j (w j.castSucc) hmem1 (w j.succ) hmem2, abs_mul, abs_mul]
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [hσ_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hw_le)]

private lemma lipschitz_of_piecewiseAffine {f : ℝ → ℝ} {a b s : ℝ} {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht : Order.IsIntervalSubdivision t a b)
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        f y - f x = σ * s * (y - x)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f y - f x| ≤ |s| * |y - x| := by
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ |s| * (y - x) := by
    intro x hx y hy hxy
    let u : Fin (M + 1) → ℝ := fun j ↦ max x (min y (t j))
    obtain ⟨hu0, hu_last, _, _, hstep⟩ := piecewiseAffine_clamp_step_abs ht haff hx hy hxy
    calc |f y - f x|
        = |f (u (Fin.last M)) - f (u 0)| := by
            rw [show u 0 = x from hu0, show u (Fin.last M) = y from hu_last]
      _ = |∑ j : Fin M, (f (u j.succ) - f (u j.castSucc))| := by
            rw [Order.sum_sub_apply_succ_castSucc f u]
      _ ≤ ∑ j : Fin M, |f (u j.succ) - f (u j.castSucc)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin M, |s| * (u j.succ - u j.castSucc) := Finset.sum_congr rfl fun j _ ↦ hstep j
      _ = |s| * ∑ j : Fin M, (u j.succ - u j.castSucc) := by rw [← Finset.mul_sum]
      _ = |s| * (y - x) := by
            rw [Order.sum_sub_apply_of_endpoints (fun z ↦ z) hu0 hu_last]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using hle x hx y hy hxy
  · have h := hle y hy x hx hyx
    rw [abs_sub_comm (f y) (f x), abs_sub_comm y x]
    simpa [abs_of_nonneg (sub_nonneg.mpr hyx)] using h

private lemma piecewiseAffine_abs_sub_eq_of_isMonotoneOnSet {g : ℝ → ℝ} {a b s : ℝ} {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht : Order.IsIntervalSubdivision t a b)
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        g y - g x = σ * s * (y - x))
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    (hg_mono : IsMonotoneOnSet g (Icc u v)) :
    |g v - g u| = |s| * (v - u) := by
  let c : Fin (M + 1) → ℝ := fun k ↦ max u (min v (t k))
  obtain ⟨hc0, hc_last, hc_mono, hc_Icc, hstep⟩ :=
    piecewiseAffine_clamp_step_abs ht haff hu hv huv
  rcases hg_mono with hm | ha
  · have hdiff_nn : 0 ≤ g v - g u := sub_nonneg.mpr (hm ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
    rw [abs_of_nonneg hdiff_nn]
    calc g v - g u
        = g (c (Fin.last M)) - g (c 0) := by
            rw [show c 0 = u from hc0, show c (Fin.last M) = v from hc_last]
      _ = ∑ k : Fin M, (g (c k.succ) - g (c k.castSucc)) :=
            (Order.sum_sub_apply_succ_castSucc g c).symm
      _ = ∑ k : Fin M, |s| * (c k.succ - c k.castSucc) := Finset.sum_congr rfl fun k _ ↦ by
            have hnn : 0 ≤ g (c k.succ) - g (c k.castSucc) := sub_nonneg.mpr
              (hm (hc_Icc k.castSucc) (hc_Icc k.succ) (hc_mono (Fin.castSucc_le_succ k)))
            rw [← abs_of_nonneg hnn]; exact hstep k
      _ = |s| * ∑ k : Fin M, (c k.succ - c k.castSucc) := by rw [← Finset.mul_sum]
      _ = |s| * (v - u) := by
            rw [Order.sum_sub_apply_of_endpoints (fun z ↦ z) hc0 hc_last]
  · have hdiff_np : g v - g u ≤ 0 := sub_nonpos.mpr (ha ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
    rw [abs_of_nonpos hdiff_np, neg_sub]
    calc g u - g v
        = g (c 0) - g (c (Fin.last M)) := by
            rw [show c 0 = u from hc0, show c (Fin.last M) = v from hc_last]
      _ = ∑ k : Fin M, (g (c k.castSucc) - g (c k.succ)) := by
            have hneg : (∑ k : Fin M, (g (c k.castSucc) - g (c k.succ))) =
                - ∑ k : Fin M, (g (c k.succ) - g (c k.castSucc)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hneg, Order.sum_sub_apply_succ_castSucc g c]; ring
      _ = ∑ k : Fin M, |s| * (c k.succ - c k.castSucc) := Finset.sum_congr rfl fun k _ ↦ by
            have hnn : 0 ≤ g (c k.castSucc) - g (c k.succ) := sub_nonneg.mpr
              (ha (hc_Icc k.castSucc) (hc_Icc k.succ) (hc_mono (Fin.castSucc_le_succ k)))
            rw [← abs_of_nonneg hnn, abs_sub_comm]; exact hstep k
      _ = |s| * ∑ k : Fin M, (c k.succ - c k.castSucc) := by rw [← Finset.mul_sum]
      _ = |s| * (v - u) := by
            rw [Order.sum_sub_apply_of_endpoints (fun z ↦ z) hc0 hc_last]

private lemma isPiecewiseMonotone_of_piecewiseAffine {f : ℝ → ℝ} {a b s : ℝ} {M : ℕ} (hM : 1 ≤ M)
    {t : Fin (M + 1) → ℝ} (ht : Order.IsIntervalSubdivision t a b)
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        f y - f x = σ * s * (y - x)) :
    IsPiecewiseMonotoneOnIcc f a b := by
  refine ⟨M, hM, t, ht, fun i ↦ ?_⟩
  obtain ⟨σ, _, haff_i⟩ := haff i
  rcases le_total 0 (σ * s) with hpos | hneg
  · left; intro x hx y hy hxy; nlinarith [haff_i x hx y hy, mul_nonneg hpos (sub_nonneg.mpr hxy)]
  · right; intro x hx y hy hxy
    nlinarith [haff_i x hx y hy, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hxy)]

private lemma piecewiseAffine_iterate_partition {f : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hs_gt : 1 < |s|) {M : ℕ} (hM : 1 ≤ M) {t : Fin (M + 1) → ℝ}
    (ht : Order.IsIntervalSubdivision t a b) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b))
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        f y - f x = σ * s * (y - x)) :
    ∀ n : ℕ, ∃ (N : ℕ) (r : Fin (N + 1) → ℝ), 1 ≤ N ∧ Order.IsStrictIntervalSubdivision r a b ∧
      ∀ k : Fin N, ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        ∀ x ∈ Icc (r k.castSucc) (r k.succ), ∀ y ∈ Icc (r k.castSucc) (r k.succ),
          (f^[n]) y - (f^[n]) x = τ * s ^ n * (y - x) := by
  classical
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs_gt; linarith
  intro n
  induction n with
  | zero =>
    exact ⟨1, fun i ↦ if i = 0 then a else b, le_rfl,
      Order.isStrictIntervalSubdivision_two_iff.mpr hab, fun _ ↦ ⟨1, Or.inl rfl, fun _ _ _ _ ↦ by
        simp⟩⟩
  | succ n ih =>
    obtain ⟨N, r, hN, hr, haff_n⟩ := ih
    let preim (k : Fin N) (j : Fin (M + 1)) : Finset ℝ :=
      if h : ∃ z ∈ Icc (r k.castSucc) (r k.succ), (f^[n]) z = t j
      then {Classical.choose h} else ∅
    let P : Finset ℝ :=
      (Finset.univ.image r) ∪ (Finset.univ.biUnion fun p : Fin N × Fin (M + 1) ↦ preim p.1 p.2)
    have hP_sub : (P : Set ℝ) ⊆ Icc a b := by
      intro q hq
      simp only [P, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Prod.exists] at hq
      rcases hq with ⟨k, rfl⟩ | ⟨k, j, hmem⟩
      · exact hr.isIntervalSubdivision.mem_Icc k
      · dsimp only [preim] at hmem
        split_ifs at hmem with hex
        · rw [Finset.mem_singleton] at hmem; rw [hmem]
          have hz := (Classical.choose_spec hex).1
          exact ⟨(hr.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hz.1,
            hz.2.trans (hr.isIntervalSubdivision.mem_Icc k.succ).2⟩
        · exact False.elim (Finset.notMem_empty _ hmem)
    obtain ⟨N', r', hN', _, hr'_strict, _, hr'_disj⟩ :=
      exists_strictSubdivision_disjoint_of_finset hab P hP_sub
    refine ⟨N', r', hN', hr'_strict, fun i ↦ ?_⟩
    let x₀ : ℝ := (r' i.castSucc + r' i.succ) / 2
    have hri_lt : r' i.castSucc < r' i.succ := hr'_strict.apply_castSucc_lt_succ i
    have hx₀_Ioo : x₀ ∈ Ioo (r' i.castSucc) (r' i.succ) :=
      ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hx₀_Icc : x₀ ∈ Icc a b :=
      ⟨(hr'_strict.isIntervalSubdivision.mem_Icc i.castSucc).1.trans hx₀_Ioo.1.le,
        hx₀_Ioo.2.le.trans (hr'_strict.isIntervalSubdivision.mem_Icc i.succ).2⟩
    have h_rk_not_mem (k : Fin (N + 1)) : r k ∉ Ioo (r' i.castSucc) (r' i.succ) :=
      disjoint_left.mp (hr'_disj i)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hIcc_r : Icc (r' i.castSucc) (r' i.succ) ⊆ Icc a b := fun x hx ↦
      ⟨(hr'_strict.isIntervalSubdivision.mem_Icc i.castSucc).1.trans hx.1,
        hx.2.trans (hr'_strict.isIntervalSubdivision.mem_Icc i.succ).2⟩
    obtain ⟨k, hk_mem⟩ : ∃ k : Fin N, x₀ ∈ Icc (r k.castSucc) (r k.succ) :=
      mem_iUnion.mp ((hr.isIntervalSubdivision.iUnion_Icc_castSucc_succ hN) ▸ hx₀_Icc)
    have hsub_r : Icc (r' i.castSucc) (r' i.succ) ⊆ Icc (r k.castSucc) (r k.succ) := by
      have hlo : r k.castSucc ≤ r' i.castSucc := by
        by_contra! hgt; exact h_rk_not_mem k.castSucc ⟨hgt, hk_mem.1.trans_lt hx₀_Ioo.2⟩
      have hhi : r' i.succ ≤ r k.succ := by
        by_contra! hlt; exact h_rk_not_mem k.succ ⟨hx₀_Ioo.1.trans_le hk_mem.2, hlt⟩
      exact fun x hx ↦ ⟨hlo.trans hx.1, hx.2.trans hhi⟩
    obtain ⟨τ, hτ, haff_k⟩ := haff_n k
    have hfn_inj : ∀ z₁ ∈ Icc (r k.castSucc) (r k.succ),
        ∀ z₂ ∈ Icc (r k.castSucc) (r k.succ), (f^[n]) z₁ = (f^[n]) z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hdiff := haff_k z₁ hz₁ z₂ hz₂; rw [heq, sub_self] at hdiff
      have hcoeff_ne : τ * s ^ n ≠ 0 := by rcases hτ with rfl | rfl <;> simp [pow_ne_zero n hs_ne]
      rcases mul_eq_zero.mp hdiff.symm with h0 | h0
      · exact False.elim (hcoeff_ne h0)
      · linarith
    have hpreim_not_mem (j : Fin (M + 1)) (z : ℝ) (hz_sub : z ∈ Icc (r' i.castSucc) (r' i.succ))
        (hzt : (f^[n]) z = t j) : z ∉ Ioo (r' i.castSucc) (r' i.succ) := by
      have hex : ∃ w ∈ Icc (r k.castSucc) (r k.succ), (f^[n]) w = t j :=
        ⟨z, hsub_r hz_sub, hzt⟩
      rw [hfn_inj z (hsub_r hz_sub) (Classical.choose hex) (Classical.choose_spec hex).1
        (hzt.trans (Classical.choose_spec hex).2.symm)]
      refine disjoint_left.mp (hr'_disj i) (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(k, j), Finset.mem_univ _, ?_⟩))
      simp only [preim, hex, ↓reduceDIte]; exact Finset.mem_singleton_self _
    obtain ⟨j, hj_mem⟩ : ∃ j : Fin M, (f^[n]) x₀ ∈ Icc (t j.castSucc) (t j.succ) :=
      mem_iUnion.mp ((ht.iUnion_Icc_castSucc_succ hM) ▸ hmaps.iterate n hx₀_Icc)
    have h_img_sub : MapsTo (f^[n]) (Icc (r' i.castSucc) (r' i.succ))
        (Icc (t j.castSucc) (t j.succ)) := fun w hw ↦ by
      have hcont_cell : ContinuousOn (f^[n]) (Icc (r' i.castSucc) (r' i.succ)) :=
        (continuousOn_iterate_Icc hf_cont hmaps n).mono hIcc_r
      have no_iv (j' : Fin (M + 1)) (hneq : (f^[n]) w ≠ t j')
          (hbetw : (f^[n]) w ≤ t j' ∧ t j' ≤ (f^[n]) x₀ ∨
            (f^[n]) x₀ ≤ t j' ∧ t j' ≤ (f^[n]) w) : False := by
        rcases le_total w x₀ with hwx | hxw
        · have hsub : Icc w x₀ ⊆ Icc (r' i.castSucc) (r' i.succ) := fun _ hz ↦
            ⟨hw.1.trans hz.1, hz.2.trans hx₀_Ioo.2.le⟩
          have hz_ex : ∃ z ∈ Icc w x₀, (f^[n]) z = t j' := by
            rcases hbetw with h | h
            · exact intermediate_value_Icc hwx (hcont_cell.mono hsub) h
            · exact intermediate_value_Icc' hwx (hcont_cell.mono hsub) ⟨h.1, h.2⟩
          obtain ⟨z, hz_mem, hzt⟩ := hz_ex
          have hz_Ioo : z ∈ Ioo (r' i.castSucc) (r' i.succ) :=
            ⟨hw.1.trans_lt (lt_of_le_of_ne hz_mem.1 fun e ↦ hneq (e ▸ hzt)),
              hz_mem.2.trans_lt hx₀_Ioo.2⟩
          exact hpreim_not_mem j' z (Ioo_subset_Icc_self hz_Ioo) hzt hz_Ioo
        · have hsub : Icc x₀ w ⊆ Icc (r' i.castSucc) (r' i.succ) := fun _ hz ↦
            ⟨hx₀_Ioo.1.le.trans hz.1, hz.2.trans hw.2⟩
          have hz_ex : ∃ z ∈ Icc x₀ w, (f^[n]) z = t j' := by
            rcases hbetw with h | h
            · exact intermediate_value_Icc' hxw (hcont_cell.mono hsub) ⟨h.1, h.2⟩
            · exact intermediate_value_Icc hxw (hcont_cell.mono hsub) h
          obtain ⟨z, hz_mem, hzt⟩ := hz_ex
          have hz_Ioo : z ∈ Ioo (r' i.castSucc) (r' i.succ) :=
            ⟨hx₀_Ioo.1.trans_le hz_mem.1,
              (lt_of_le_of_ne hz_mem.2 fun e ↦ hneq (e ▸ hzt)).trans_le hw.2⟩
          exact hpreim_not_mem j' z (Ioo_subset_Icc_self hz_Ioo) hzt hz_Ioo
      refine ⟨by_contra fun hlt ↦ no_iv j.castSucc (ne_of_lt (not_le.mp hlt))
          (Or.inl ⟨(not_le.mp hlt).le, hj_mem.1⟩),
        by_contra fun hgt ↦ no_iv j.succ (ne_of_gt (not_le.mp hgt))
          (Or.inr ⟨hj_mem.2, (not_le.mp hgt).le⟩)⟩
    obtain ⟨σ, hσ, haff_j⟩ := haff j
    refine ⟨σ * τ, ?_, fun x hx y hy ↦ ?_⟩
    · rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp
    · simp only [Function.iterate_succ']
      rw [Function.comp_apply, Function.comp_apply,
        haff_j _ (h_img_sub hx) _ (h_img_sub hy), haff_k x (hsub_r hx) y (hsub_r hy)]
      ring

/-- Topological entropy of a continuous piecewise affine self-map of $[a, b]$ with nonzero constant
absolute slope $|s|$: $h_{\mathrm{top}}(f; [a, b]) = \max\{0, \log |s|\}$. -/
theorem coverEntropy_Icc_eq_log_abs_slope_of_piecewiseAffine {f : ℝ → ℝ} {a b s : ℝ} {M : ℕ}
    (hab : a < b) (hs : s ≠ 0) (hM : 1 ≤ M) {t : Fin (M + 1) → ℝ}
    (ht : Order.IsIntervalSubdivision t a b) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), ∀ y ∈ Set.Icc (t i.castSucc) (t i.succ),
        f y - f x = σ * s * (y - x)) :
    coverEntropy f (Set.Icc a b) = ((max (0 : ℝ) (Real.log |s|) : ℝ) : EReal) := by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hlip := lipschitz_of_piecewiseAffine ht haff
  have hf_cont : ContinuousOn f (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (|s| + 1), div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have h1 := hlip x hx y hy
    have h2 : |s| * |y - x| < (|s| + 1) * (ε / (|s| + 1)) :=
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hxy (by positivity))
    have h3 : (|s| + 1) * (ε / (|s| + 1)) = ε := by field_simp
    linarith
  have hL_ge : 1 ≤ max (1 : ℝ) |s| := le_max_left _ _
  have hlip_L : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ max (1 : ℝ) |s| * |x - y| :=
    fun x hx y hy ↦ by
      rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
      exact (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have h_upper : coverEntropy f (Icc a b) ≤ ((max (0 : ℝ) (Real.log |s|) : ℝ) : EReal) := by
    have h1 := coverEntropy_le_log_of_lipschitz_Icc hab.le hL_ge hmaps hlip_L
    have hlog : Real.log (max (1 : ℝ) |s|) = max (0 : ℝ) (Real.log |s|) := by
      rcases le_or_gt |s| 1 with hle | hgt
      · rw [max_eq_left hle, Real.log_one]
        exact (max_eq_left (Real.log_nonpos hs_pos.le hle)).symm
      · rw [max_eq_right hgt.le, max_eq_right (Real.log_nonneg hgt.le)]
    exact hlog ▸ h1
  rcases le_or_gt |s| 1 with hle | hgt
  · have hmax : max (0 : ℝ) (Real.log |s|) = 0 := max_eq_left (Real.log_nonpos hs_pos.le hle)
    rw [hmax] at h_upper ⊢
    exact le_antisymm h_upper (by simpa using coverEntropy_nonneg f (nonempty_Icc.mpr hab.le))
  · have hmax : max (0 : ℝ) (Real.log |s|) = Real.log |s| :=
      max_eq_right (Real.log_nonneg hgt.le)
    rw [hmax] at h_upper ⊢
    have hf_pm : IsPiecewiseMonotoneOnIcc f a b := isPiecewiseMonotone_of_piecewiseAffine hM ht haff
    have h_ent_eq := coverEntropy_Icc_eq_lapGrowthRate hab.le hf_cont hmaps hf_pm
    rw [h_ent_eq] at h_upper ⊢
    have h_iter_lower : ∀ n : ℕ, 1 ≤ n → Real.log |s| ≤
        Real.log (lapNumber (f^[n]) a b : ℝ) / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      obtain ⟨N, r, _, hr, haff_n⟩ :=
        piecewiseAffine_iterate_partition hab hgt hM ht hf_cont hmaps haff n
      have hiter_pm : IsPiecewiseMonotoneOnIcc (f^[n]) a b := hf_pm.iterate hf_cont hmaps hn
      let L := lapNumber (f^[n]) a b
      have hL_ge : 1 ≤ L := hiter_pm.one_le_lapNumber
      obtain ⟨w, hw⟩ := hiter_pm.exists_isLapSubdivision
      have hcell_bound : ∀ p : Fin L, |s| ^ n * (w p.succ - w p.castSucc) ≤ b - a := fun p ↦ by
        let u := w p.castSucc; let v := w p.succ
        have huv : u ≤ v := hw.isIntervalSubdivision.apply_castSucc_le_succ p
        have hu_Icc : u ∈ Icc a b := hw.isIntervalSubdivision.mem_Icc p.castSucc
        have hv_Icc : v ∈ Icc a b := hw.isIntervalSubdivision.mem_Icc p.succ
        have hf_diff_bound : |(f^[n]) v - (f^[n]) u| ≤ b - a := by
          have hfu := hmaps.iterate n hu_Icc; have hfv := hmaps.iterate n hv_Icc
          exact abs_le.mpr ⟨by linarith [hfu.2, hfv.1], by linarith [hfu.1, hfv.2]⟩
        have h_abs_eq := piecewiseAffine_abs_sub_eq_of_isMonotoneOnSet
          hr.isIntervalSubdivision haff_n hu_Icc hv_Icc huv (hw.isMonotoneOnSet p)
        rw [abs_pow] at h_abs_eq; exact h_abs_eq ▸ hf_diff_bound
      have h_sum_bound : |s| ^ n * (b - a) ≤ (L : ℝ) * (b - a) := by
        calc |s| ^ n * (b - a)
            = |s| ^ n * ∑ p : Fin L, (w p.succ - w p.castSucc) := by
                rw [Order.sum_sub_apply_of_endpoints (fun z ↦ z)
                  hw.isIntervalSubdivision.apply_zero hw.isIntervalSubdivision.apply_last]
          _ = ∑ p : Fin L, |s| ^ n * (w p.succ - w p.castSucc) := Finset.mul_sum _ _ _
          _ ≤ ∑ _p : Fin L, (b - a) := Finset.sum_le_sum fun p _ ↦ hcell_bound p
          _ = (L : ℝ) * (b - a) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow_le : |s| ^ n ≤ (L : ℝ) := (mul_le_mul_iff_left₀ (sub_pos.mpr hab)).mp h_sum_bound
      have hlog_le := Real.log_le_log (pow_pos (by linarith : 0 < |s|) n) hpow_le
      rw [Real.log_pow] at hlog_le; exact (le_div_iff₀ hn_pos).mpr (by linarith)
    have h_lower : Real.log |s| ≤ lapGrowthRate f a b :=
      ge_of_tendsto (tendsto_log_lapNumber_div_atTop hf_pm hf_cont hmaps)
        (eventually_atTop.mpr ⟨1, h_iter_lower⟩)
    exact le_antisymm h_upper (EReal.coe_le_coe_iff.mpr h_lower)

end Dynamics
