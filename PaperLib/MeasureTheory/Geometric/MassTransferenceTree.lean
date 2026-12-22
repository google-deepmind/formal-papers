module

public import PaperLib.MeasureTheory.Geometric.MassTransferenceCantor

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Weighted Cantor-Tree Mass Distribution Principle and Divergent-Ratio Mass Transference

Finite-level weighted Cantor-tree lower bound on generalized Hausdorff measure $\mathcal{H}^f$
and its Vitali-packing application to the divergent-ratio regime ($f(r)/g(r) \to \infty$ as
$r \to 0^+$) of the Beresnevich--Velani Mass Transference Principle.

Using compactness of the nested Cantor levels together with exact finite-level weight
conservation, the proof establishes $\mathcal{H}^f(B(z_0, R) \cap K \cap \limsup_i B_i) = \infty$
directly from Carathéodory's covering definition without constructing an infinite Borel measure
on the Cantor subset.

## Main declarations

- `MeasureTheory.le_gaugeHausdorffMeasure_of_weightedBallBranching`
- `MeasureTheory.gaugeHausdorffMeasure_inter_ball_limsup_eq_top_of_tendsto_div_atTop`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Finite-Level List Helpers -/

section CantorListHelpers

private lemma list_sum_flatMap' {α : Type*} (l : List α) (h : α → List ℝ) :
    (l.flatMap h).sum = (l.map fun a ↦ (h a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_filter_flatMap_eq_of_imp {α β : Type*} (l : List α) (g : α → List β)
    (p : β → Bool) (q : α → Bool) (himp : ∀ a ∈ l, ∀ b ∈ g a, p b = true → q a = true) :
    (l.flatMap g).filter p = (l.filter q).flatMap (fun a ↦ (g a).filter p) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih fun x hx b hb hp ↦ himp x (List.mem_cons_of_mem a hx) b hb hp
    simp only [List.flatMap_cons, List.filter_append, List.filter_cons, ih']
    cases hqa : q a with
    | true => simp
    | false =>
      have hemp : (g a).filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hp
        have := himp a (List.mem_cons_self ..) b hb hp
        rw [hqa] at this; exact Bool.noConfusion this
      simp [hemp]

private lemma list_sum_map_le_of_sublist' {α : Type*} {w : α → ℝ} {s l : List α}
    (hs : s.Sublist l) (hw : ∀ a ∈ l, 0 ≤ w a) : (s.map w).sum ≤ (l.map w).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    have ha : 0 ≤ w a := hw a (List.mem_cons_self ..)
    have hrest := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; linarith
  | cons_cons a _ ih =>
    have hrest := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_map_le_sum_filter {α ι : Type*} (l : List α) (w : α → ℝ) (F : Finset ι)
    (p : ι → α → Bool) (hw : ∀ a ∈ l, 0 ≤ w a)
    (hcov : ∀ a ∈ l, ∃ j ∈ F, p j a = true) :
    (l.map w).sum ≤ ∑ j ∈ F, ((l.filter (p j)).map w).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha_nn : 0 ≤ w a := hw a (List.mem_cons_self ..)
    have ht := ih (fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
      (fun b hb ↦ hcov b (List.mem_cons_of_mem a hb))
    obtain ⟨j₀, hj₀, hpj₀⟩ := hcov a (List.mem_cons_self ..)
    have hstep : ∑ j ∈ F, (((a :: t).filter (p j)).map w).sum =
        (∑ j ∈ F, if p j a = true then w a else 0) + ∑ j ∈ F, ((t.filter (p j)).map w).sum := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [List.filter_cons]
      cases p j a <;> simp
    have hwa : w a ≤ ∑ j ∈ F, if p j a = true then w a else 0 := by
      have hle := Finset.single_le_sum (f := fun j ↦ if p j a = true then w a else 0)
        (fun j _ ↦ by split_ifs <;> linarith) hj₀
      simpa [hpj₀] using hle
    simp only [List.map_cons, List.sum_cons, hstep]; linarith

private lemma sum_inv_two_pow_succ_le_one (F : Finset ℕ) :
    ∑ j ∈ F, (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ∈ F, j < N := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    · exact ⟨F.max' hne + 1, fun j hj ↦ Nat.lt_succ_of_le (Finset.le_max' F j hj)⟩
  have hsub : F ⊆ Finset.range N := fun j hj ↦ Finset.mem_range.mpr (hN j hj)
  have h1 : ∑ j ∈ F, (2 : ℝ)⁻¹ ^ (j + 1) ≤ ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (j + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hclosed : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (j + 1) = 1 - (2 : ℝ)⁻¹ ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hclosed N] at h1
  linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N by positivity]

end CantorListHelpers

/-! ### Weighted Cantor-Tree Mass Distribution Principle and Divergent-Ratio Packing -/

section DivergentRatioTree

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Weighted Cantor-tree mass distribution principle** for generalized Hausdorff measure
$\mathcal{H}^f$. If a compact closed ball $K \cap \overline{B}(z, \rho_0)$ admits a recursive
weighted ball-branching hierarchy whose $n$-th level subballs lie in $E_n$, conserve total weight,
and obey a uniform $f$-gauge ball-intersection bound with constant $C_{\mathrm{ball}} \ge 1$, then
$\mathcal{H}^f(\overline{B}(z, \rho_0) \cap K \cap \bigcap_n E_n) \ge
f(\rho_0) / (C_{\mathrm{ball}} C_f)$. -/
theorem le_gaugeHausdorffMeasure_of_weightedBallBranching
    {f : ℝ → ℝ} (hf_doub : IsDoublingDimensionFunction f)
    {Cf r_f : ℝ} (hCf : 0 < Cf)
    (hf_scale : ∀ t : ℝ, 0 < t → t ≤ r_f → f (4 * t) ≤ Cf * f t)
    {K : Set X} {z : X} (hz : z ∈ K) {ρ₀ C_ball : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀_rf : ρ₀ ≤ r_f) (hC_ball : 1 ≤ C_ball)
    (hK_comp : IsCompact (K ∩ Metric.closedBall z ρ₀))
    {E_seq : ℕ → Set X}
    (hbranch : ∀ (c : X) (r_L w : ℝ) (n : ℕ), c ∈ K → 0 < r_L → r_L ≤ ρ₀ → 0 < w →
      w ≤ (f ρ₀)⁻¹ * f r_L →
      ∃ children : List (X × ℝ × ℝ),
        children ≠ [] ∧
        (∀ b ∈ children, b.1 ∈ K ∧ 0 < b.2.1 ∧ b.2.1 ≤ r_L / 4 ∧
          0 < b.2.2 ∧ b.2.2 ≤ (f ρ₀)⁻¹ * f b.2.1 ∧
          Metric.closedBall b.1 b.2.1 ⊆ Metric.closedBall c r_L ∧
          Metric.closedBall b.1 b.2.1 ⊆ E_seq n) ∧
        (children.map (fun b ↦ b.2.2)).sum = w ∧
        (∀ (y : X) (ρ : ℝ) (S : List (X × ℝ × ℝ)), 0 < ρ → ρ < r_L → S.Sublist children →
          2 ≤ S.length →
          (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
          (S.map (fun b ↦ b.2.2)).sum ≤ (f ρ₀)⁻¹ * C_ball * f ρ)) :
    ENNReal.ofReal (f ρ₀ / (C_ball * Cf)) ≤
      gaugeHausdorffMeasure f (Metric.closedBall z ρ₀ ∩ K ∩ ⋂ n : ℕ, E_seq n) := by
  classical
  have hf := hf_doub.isDimensionFunction
  let A : ℝ := (f ρ₀)⁻¹
  have hA : 0 < A := inv_pos.mpr (hf.pos hρ₀)
  let Good : X × ℝ × ℝ → Prop := fun b ↦
    b.1 ∈ K ∧ 0 < b.2.1 ∧ b.2.1 ≤ ρ₀ ∧ 0 < b.2.2 ∧ b.2.2 ≤ A * f b.2.1 ∧
      Metric.closedBall b.1 b.2.1 ⊆ Metric.closedBall z ρ₀
  let ch : ℕ → (X × ℝ × ℝ) → List (X × ℝ × ℝ) := fun n b ↦
    if h : Good b then Classical.choose (hbranch b.1 b.2.1 b.2.2 n h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1) else []
  have hch_spec : ∀ n b (h : Good b),
      ch n b ≠ [] ∧
      (∀ c ∈ ch n b, Good c ∧ c.2.1 ≤ b.2.1 / 4 ∧
        Metric.closedBall c.1 c.2.1 ⊆ Metric.closedBall b.1 b.2.1 ∧
        Metric.closedBall c.1 c.2.1 ⊆ E_seq n) ∧
      ((ch n b).map (fun c ↦ c.2.2)).sum = b.2.2 ∧
      (∀ (y : X) (ρ : ℝ) (S : List (X × ℝ × ℝ)), 0 < ρ → ρ < b.2.1 → S.Sublist (ch n b) →
        2 ≤ S.length →
        (∀ c ∈ S, (Metric.closedBall c.1 c.2.1 ∩ Metric.ball y ρ).Nonempty) →
        (S.map (fun c ↦ c.2.2)).sum ≤ A * C_ball * f ρ) := by
    intro n b h
    have hsp := Classical.choose_spec (hbranch b.1 b.2.1 b.2.2 n h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1)
    have hch_eq : ch n b = Classical.choose (hbranch b.1 b.2.1 b.2.2 n h.1 h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1) := by simp [ch, h]
    rw [hch_eq]
    refine ⟨hsp.1, fun c hc ↦ ?_, hsp.2.2.1, hsp.2.2.2⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsp.2.1 c hc
    exact ⟨⟨h1, h2, by linarith [h.2.2.1], h4, h5, h6.trans h.2.2.2.2.2⟩, h3, h6, h7⟩
  let level : ℕ → List (X × ℝ × ℝ) := Nat.rec [(z, ρ₀, 1)] fun n prev ↦ prev.flatMap (ch n)
  let desc : ℕ → ℕ → (X × ℝ × ℝ) → List (X × ℝ × ℝ) := fun n ↦
    Nat.rec (fun b ↦ [b]) fun k prev b ↦ (prev b).flatMap (ch (n + k))
  have hlevel_zero : level 0 = [(z, ρ₀, 1)] := rfl
  have hlevel_succ : ∀ n, level (n + 1) = (level n).flatMap (ch n) := fun _ ↦ rfl
  have hdesc_zero : ∀ n b, desc n 0 b = [b] := fun _ _ ↦ rfl
  have hdesc_succ : ∀ n k b, desc n (k + 1) b = (desc n k b).flatMap (ch (n + k)) := fun _ _ _ ↦ rfl
  have hlevel_add : ∀ n k, level (n + k) = (level n).flatMap (desc n k) := by
    intro n k; induction k with
    | zero =>
      simp only [add_zero]
      have hsing : ∀ l : List (X × ℝ × ℝ), l.flatMap (desc n 0) = l := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih => simp [hdesc_zero, ih]
      exact (hsing (level n)).symm
    | succ k ih => rw [← Nat.add_assoc, hlevel_succ, ih, List.flatMap_assoc]
  have hdesc_props : ∀ n k b, Good b →
      (∀ d ∈ desc n k b, Good d ∧ Metric.closedBall d.1 d.2.1 ⊆ Metric.closedBall b.1 b.2.1) ∧
      ((desc n k b).map (fun d ↦ d.2.2)).sum = b.2.2 := by
    intro n k; induction k with
    | zero => intro b hb; simp [hdesc_zero, hb]
    | succ k ih =>
      intro b hb
      obtain ⟨hd_mem, hd_sum⟩ := ih b hb
      constructor
      · intro d hd
        rw [hdesc_succ, List.mem_flatMap] at hd
        obtain ⟨u, hu, hdu⟩ := hd
        obtain ⟨huG, huSub⟩ := hd_mem u hu
        obtain ⟨hdG, -, hdSub, -⟩ := (hch_spec (n + k) u huG).2.1 d hdu
        exact ⟨hdG, hdSub.trans huSub⟩
      · rw [hdesc_succ, List.map_flatMap, list_sum_flatMap']
        have hmap : ((desc n k b).map fun u ↦ ((ch (n + k) u).map (fun d ↦ d.2.2)).sum) =
            (desc n k b).map (fun u ↦ u.2.2) :=
          List.map_congr_left fun u hu ↦ (hch_spec (n + k) u (hd_mem u hu).1).2.2.1
        rw [hmap, hd_sum]
  have hlevel_props : ∀ n,
      (∀ b ∈ level n, Good b ∧ b.2.1 ≤ ρ₀ / 4 ^ n) ∧
      ((level n).map (fun b ↦ b.2.2)).sum = 1 := by
    intro n; induction n with
    | zero =>
      refine ⟨fun b hb ↦ ?_, by simp [hlevel_zero]⟩
      simp only [hlevel_zero, List.mem_singleton] at hb; subst hb
      exact ⟨⟨hz, hρ₀, le_rfl, one_pos, by rw [inv_mul_cancel₀ (hf.pos hρ₀).ne'], Subset.rfl⟩,
        by simp⟩
    | succ n ih =>
      obtain ⟨hprev_mem, hprev_sum⟩ := ih
      constructor
      · intro b hb
        rw [hlevel_succ, List.mem_flatMap] at hb
        obtain ⟨u, hu, hbu⟩ := hb
        obtain ⟨huG, huR⟩ := hprev_mem u hu
        obtain ⟨hbG, hbR, -, -⟩ := (hch_spec n u huG).2.1 b hbu
        refine ⟨hbG, hbR.trans ?_⟩
        rw [pow_succ, ← div_div]; exact div_le_div_of_nonneg_right huR (by norm_num)
      · rw [hlevel_succ, List.map_flatMap, list_sum_flatMap']
        have hmap : ((level n).map fun u ↦ ((ch n u).map (fun c ↦ c.2.2)).sum) =
            (level n).map (fun u ↦ u.2.2) :=
          List.map_congr_left fun u hu ↦ (hch_spec n u (hprev_mem u hu).1).2.2.1
        rw [hmap, hprev_sum]
  have hlevel_E : ∀ n, ∀ b ∈ level (n + 1), Metric.closedBall b.1 b.2.1 ⊆ E_seq n := by
    intro n b hb
    rw [hlevel_succ, List.mem_flatMap] at hb
    obtain ⟨u, hu, hbu⟩ := hb
    exact ((hch_spec n u ((hlevel_props n).1 u hu).1).2.1 b hbu).2.2.2
  have hball_mass : ∀ (N : ℕ) (y : X) (ρ : ℝ), 0 < ρ → ρ < ρ₀ →
      (∀ b ∈ level N, b.2.1 ≤ ρ) →
      (((level N).filter fun b ↦
        decide ((Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)).map
          (fun b ↦ b.2.2)).sum ≤ A * C_ball * f ρ := by
    intro N y ρ hρ hρ_lt hrad_N
    let meets : X × ℝ × ℝ → Bool := fun b ↦
      decide ((Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    have hstep_imp : ∀ n, ∀ b ∈ level n, ∀ c ∈ ch n b, meets c = true → meets b = true := by
      intro n b hb c hc hmc
      have hsub := ((hch_spec n b ((hlevel_props n).1 b hb).1).2.1 c hc).2.2.1
      exact decide_eq_true ((of_decide_eq_true hmc).mono (inter_subset_inter_left _ hsub))
    have hdesc_imp : ∀ n k, ∀ b ∈ level n, ∀ d ∈ desc n k b, meets d = true → meets b = true := by
      intro n k b hb d hd hmd
      have hsub := ((hdesc_props n k b ((hlevel_props n).1 b hb).1).1 d hd).2
      exact decide_eq_true ((of_decide_eq_true hmd).mono (inter_subset_inter_left _ hsub))
    by_cases hlen : ((level N).filter meets).length ≤ 1
    · cases hfl : (level N).filter meets with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        have := hf.pos hρ; positivity
      | cons b rest =>
        cases rest with
        | nil =>
          have hb_mem : b ∈ level N := List.mem_of_mem_filter (hfl ▸ List.mem_cons_self ..)
          have hbG := ((hlevel_props N).1 b hb_mem).1
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          calc b.2.2 ≤ A * f b.2.1 := hbG.2.2.2.2.1
            _ ≤ A * f ρ := mul_le_mul_of_nonneg_left
                (hf.monotoneOn (mem_Ioi.mpr hbG.2.1) (mem_Ioi.mpr hρ) (hrad_N b hb_mem)) hA.le
            _ ≤ A * C_ball * f ρ := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (by nlinarith [hf.pos hρ]) hA.le
        | cons _ _ => rw [hfl] at hlen; simp at hlen
    · push Not at hlen
      let S_le : Finset ℕ := (Finset.range (N + 1)).filter fun n ↦
        ((level n).filter meets).length ≤ 1
      have h0_mem : 0 ∈ S_le := by
        simp only [S_le, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
          hlevel_zero, List.filter_cons, List.filter_nil]
        split_ifs <;> simp
      let n : ℕ := S_le.max' ⟨0, h0_mem⟩
      have hn_mem : n ∈ S_le := Finset.max'_mem S_le ⟨0, h0_mem⟩
      have hn_le_N : n ≤ N :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn_mem).1)
      have hn_len1 : ((level n).filter meets).length ≤ 1 := (Finset.mem_filter.mp hn_mem).2
      have hn_lt_N : n < N := lt_of_le_of_ne hn_le_N fun heq ↦ by
        rw [heq] at hn_len1; omega
      have hn1_len2 : 2 ≤ ((level (n + 1)).filter meets).length := by
        by_contra hlt; push Not at hlt
        have hn1_mem : n + 1 ∈ S_le := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_lt_N), Nat.lt_succ_iff.mp hlt⟩
        exact Nat.not_succ_le_self n (Finset.le_max' S_le (n + 1) hn1_mem)
      have hfilt_n1 : (level (n + 1)).filter meets =
          ((level n).filter meets).flatMap fun b ↦ (ch n b).filter meets :=
        list_filter_flatMap_eq_of_imp (level n) (ch n) meets meets (hstep_imp n)
      cases hfln : (level n).filter meets with
      | nil =>
        rw [hfln, List.flatMap_nil] at hfilt_n1
        rw [hfilt_n1] at hn1_len2; simp at hn1_len2
      | cons L rest =>
        cases rest with
        | cons _ _ => rw [hfln] at hn_len1; simp at hn_len1
        | nil =>
          have hL_mem : L ∈ level n := List.mem_of_mem_filter (hfln ▸ List.mem_cons_self ..)
          have hLG : Good L := ((hlevel_props n).1 L hL_mem).1
          rw [hfln, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfilt_n1
          have hN_eq : N = (n + 1) + (N - (n + 1)) := (Nat.add_sub_of_le hn_lt_N).symm
          have hfilt_N : (level N).filter meets =
              ((level (n + 1)).filter meets).flatMap fun c ↦
                (desc (n + 1) (N - (n + 1)) c).filter meets := by
            conv_lhs => rw [hN_eq, hlevel_add (n + 1) (N - (n + 1))]
            exact list_filter_flatMap_eq_of_imp (level (n + 1)) (desc (n + 1) (N - (n + 1)))
              meets meets (hdesc_imp (n + 1) (N - (n + 1)))
          have hsum_N_le : (((level N).filter meets).map (fun b ↦ b.2.2)).sum ≤
              (((ch n L).filter meets).map (fun c ↦ c.2.2)).sum := by
            rw [hfilt_N, List.map_flatMap, list_sum_flatMap', ← hfilt_n1]
            have hterm_le : ∀ c ∈ (level (n + 1)).filter meets,
                (((desc (n + 1) (N - (n + 1)) c).filter meets).map (fun d ↦ d.2.2)).sum ≤
                  c.2.2 := fun c hc ↦ by
              have hcG : Good c := ((hlevel_props (n + 1)).1 c (List.mem_of_mem_filter hc)).1
              have hdp := hdesc_props (n + 1) (N - (n + 1)) c hcG
              calc (((desc (n + 1) (N - (n + 1)) c).filter meets).map (fun d ↦ d.2.2)).sum
                  ≤ ((desc (n + 1) (N - (n + 1)) c).map (fun d ↦ d.2.2)).sum :=
                    list_sum_map_le_of_sublist' List.filter_sublist fun d hd ↦
                      (hdp.1 d hd).1.2.2.2.1.le
                _ = c.2.2 := hdp.2
            have hlist_le : ∀ (l : List (X × ℝ × ℝ)) (g₁ g₂ : (X × ℝ × ℝ) → ℝ),
                (∀ x ∈ l, g₁ x ≤ g₂ x) → (l.map g₁).sum ≤ (l.map g₂).sum := by
              intro l g₁ g₂ hle; induction l with
              | nil => simp
              | cons a t ih =>
                simp only [List.map_cons, List.sum_cons]
                linarith [hle a (List.mem_cons_self ..),
                  ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx)]
            exact hlist_le _ _ _ hterm_le
          refine hsum_N_le.trans ?_
          by_cases hL_rad : L.2.1 ≤ ρ
          · calc (((ch n L).filter meets).map (fun c ↦ c.2.2)).sum
                ≤ ((ch n L).map (fun c ↦ c.2.2)).sum :=
                  list_sum_map_le_of_sublist' List.filter_sublist fun c hc ↦
                    ((hch_spec n L hLG).2.1 c hc).1.2.2.2.1.le
              _ = L.2.2 := (hch_spec n L hLG).2.2.1
              _ ≤ A * f L.2.1 := hLG.2.2.2.2.1
              _ ≤ A * f ρ := mul_le_mul_of_nonneg_left
                  (hf.monotoneOn (mem_Ioi.mpr hLG.2.1) (mem_Ioi.mpr hρ) hL_rad) hA.le
              _ ≤ A * C_ball * f ρ := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith [hf.pos hρ]) hA.le
          · push Not at hL_rad
            rw [hfilt_n1] at hn1_len2
            exact (hch_spec n L hLG).2.2.2 y ρ ((ch n L).filter meets) hρ hL_rad
              List.filter_sublist hn1_len2 fun c hc ↦ of_decide_eq_true (List.mem_filter.mp hc).2
  let K_level : ℕ → Set X := fun n ↦ ⋃ b ∈ level n, K ∩ Metric.closedBall b.1 b.2.1
  let K_inf : Set X := ⋂ n : ℕ, K_level n
  have hK_level_comp : ∀ n, IsCompact (K_level n) := fun n ↦ by
    have hfin : {b | b ∈ level n}.Finite := List.finite_toSet (level n)
    refine hfin.isCompact_biUnion fun b hb ↦ ?_
    have hsub := ((hlevel_props n).1 b hb).1.2.2.2.2.2
    have heq : K ∩ Metric.closedBall b.1 b.2.1 =
        (K ∩ Metric.closedBall z ρ₀) ∩ Metric.closedBall b.1 b.2.1 := by
      ext x; simp only [mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact hK_comp.inter_right Metric.isClosed_closedBall
  have hK_level_anti : ∀ n, K_level (n + 1) ⊆ K_level n := fun n x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨b, hb, hxK, hxB⟩
    rw [hlevel_succ, List.mem_flatMap] at hb
    obtain ⟨u, hu, hbu⟩ := hb
    have hsub := ((hch_spec n u ((hlevel_props n).1 u hu).1).2.1 b hbu).2.2.1
    exact mem_iUnion₂.mpr ⟨u, hu, hxK, hsub hxB⟩
  have hK_inf_sub : K_inf ⊆ Metric.closedBall z ρ₀ ∩ K ∩ ⋂ n : ℕ, E_seq n := by
    intro x hx
    have h0 := mem_iInter.mp hx 0
    simp only [K_level, hlevel_zero, List.mem_singleton, iUnion_iUnion_eq_left] at h0
    refine ⟨⟨h0.2, h0.1⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rcases mem_iUnion₂.mp (mem_iInter.mp hx (n + 1)) with ⟨b, hb, -, hxB⟩
    exact hlevel_E n b hb hxB
  have hK_inf_comp : IsCompact K_inf :=
    (hK_level_comp 0).of_isClosed_subset
      (isClosed_iInter fun n ↦ (hK_level_comp n).isClosed) (iInter_subset K_level 0)
  refine le_trans ?_ (measure_mono hK_inf_sub)
  rw [gaugeHausdorffMeasure_apply]
  let δ₀ : ℝ≥0∞ := ENNReal.ofReal (ρ₀ / 4)
  have hδ₀_pos : 0 < δ₀ := ENNReal.ofReal_pos.mpr (by positivity)
  refine le_iSup₂_of_le δ₀ hδ₀_pos (le_iInf fun t ↦ le_iInf fun ht_cov ↦ le_iInf fun ht_diam ↦ ?_)
  let M : ℝ := f ρ₀ / (C_ball * Cf)
  have hM_pos : 0 < M := div_pos (hf.pos hρ₀) (mul_pos (zero_lt_one.trans_le hC_ball) hCf)
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal ((1 - ε) * M) ≤
        ∑' j, ⨆ _ : (t j).Nonempty, gaugeWeight f (Metric.ediam (t j)) := by
    intro ε hε hε1
    have hzero_rad : ∀ j : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧
        A * C_ball * f ρ ≤ ε * (2 : ℝ)⁻¹ ^ (j + 1) := fun j ↦ by
      have htarget : 0 < ε * (2 : ℝ)⁻¹ ^ (j + 1) / (A * C_ball) :=
        div_pos (by positivity) (mul_pos hA (zero_lt_one.trans_le hC_ball))
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hf.tendsto_zero.eventually (gt_mem_nhds htarget)))
      let ρ := min (ρ₀ / 2) (δ / 2)
      have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀) (half_pos hδ)
      refine ⟨ρ, hρ_pos, (min_le_left _ _).trans_lt (half_lt_self hρ₀), ?_⟩
      have hlt : f ρ < ε * (2 : ℝ)⁻¹ ^ (j + 1) / (A * C_ball) :=
        hδ_lt (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
          linarith [min_le_right (ρ₀ / 2) (δ / 2)]) (mem_Ioi.mpr hρ_pos)
      exact (le_div_iff₀' (mul_pos hA (zero_lt_one.trans_le hC_ball))).mp hlt.le
    let ρ_j : ℕ → ℝ := fun j ↦
      if hne : (t j).Nonempty then
        if Metric.ediam (t j) ≠ 0 then 2 * (Metric.ediam (t j)).toReal
        else Classical.choose (hzero_rad j)
      else ρ₀ / 2
    let V : ℕ → Set X := fun j ↦
      if hne : (t j).Nonempty then Metric.ball hne.some (ρ_j j) else ∅
    have hV_open : ∀ j, IsOpen (V j) := fun j ↦ by
      dsimp only [V]; split_ifs <;> [exact Metric.isOpen_ball; exact isOpen_empty]
    have hρj_bounds : ∀ j, 0 < ρ_j j ∧ ρ_j j < ρ₀ := fun j ↦ by
      dsimp only [ρ_j]; split_ifs with hne hd0
      · have hd_top : Metric.ediam (t j) ≠ ⊤ :=
          ((ht_diam j).trans_lt ENNReal.ofReal_lt_top).ne
        have hd_pos : 0 < (Metric.ediam (t j)).toReal := ENNReal.toReal_pos hd0 hd_top
        have hd_le : (Metric.ediam (t j)).toReal ≤ ρ₀ / 4 := by
          simpa [δ₀, ENNReal.toReal_ofReal (show 0 ≤ ρ₀ / 4 by positivity)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam j)
        exact ⟨by linarith, by linarith⟩
      · exact ⟨(Classical.choose_spec (hzero_rad j)).1, (Classical.choose_spec (hzero_rad j)).2.1⟩
      · exact ⟨half_pos hρ₀, half_lt_self hρ₀⟩
    have ht_sub_V : ∀ j, t j ⊆ V j := fun j x hx ↦ by
      have hne : (t j).Nonempty := ⟨x, hx⟩
      simp only [V, hne, ↓reduceDIte, Metric.mem_ball]
      have hed_le : edist x hne.some ≤ Metric.ediam (t j) :=
        Metric.edist_le_ediam_of_mem hx hne.some_mem
      have hd_top : Metric.ediam (t j) ≠ ⊤ := ((ht_diam j).trans_lt ENNReal.ofReal_lt_top).ne
      have hdist_le : dist x hne.some ≤ (Metric.ediam (t j)).toReal := by
        rw [dist_edist]; exact ENNReal.toReal_mono hd_top hed_le
      dsimp only [ρ_j]; simp only [hne, ↓reduceDIte]
      split_ifs with hd0
      · have hd_pos : 0 < (Metric.ediam (t j)).toReal := ENNReal.toReal_pos hd0 hd_top
        linarith
      · push Not at hd0; rw [hd0, ENNReal.toReal_zero] at hdist_le
        exact hdist_le.trans_lt (Classical.choose_spec (hzero_rad j)).1
    obtain ⟨F, hF_cov⟩ := hK_inf_comp.elim_finite_subcover V hV_open
      (ht_cov.trans (iUnion_mono ht_sub_V))
    let W : Set X := ⋃ j ∈ F, V j
    have hW_open : IsOpen W := isOpen_biUnion fun j _ ↦ hV_open j
    have hN₀_ex : ∃ N₀ : ℕ, K_level N₀ ⊆ W := by
      by_contra hnot; push Not at hnot
      have hne_diff : ∀ n, (K_level n \ W).Nonempty := fun n ↦
        Set.ne_empty_iff_nonempty.mp (fun h ↦ hnot n (Set.sdiff_eq_empty.mp h))
      have hanti_diff : ∀ n, K_level (n + 1) \ W ⊆ K_level n \ W := fun n ↦
        sdiff_subset_sdiff_left (hK_level_anti n)
      have hcomp0 : IsCompact (K_level 0 \ W) := (hK_level_comp 0).diff hW_open
      have hcl_diff : ∀ n, IsClosed (K_level n \ W) := fun n ↦
        (hK_level_comp n).isClosed.sdiff hW_open
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n ↦ K_level n \ W) hanti_diff hne_diff hcomp0 hcl_diff
      have hp_inf : p ∈ K_inf := mem_iInter.mpr fun n ↦ (mem_iInter.mp hp n).1
      exact (mem_iInter.mp hp 0).2 (hF_cov hp_inf)
    obtain ⟨N₀, hN₀⟩ := hN₀_ex
    let ρ_min : ℝ := if hF : F.Nonempty then F.inf' hF ρ_j else ρ₀ / 2
    have hρ_min_pos : 0 < ρ_min := by
      dsimp only [ρ_min]; split_ifs with hF
      · exact (Finset.lt_inf'_iff hF).mpr fun j _ ↦ (hρj_bounds j).1
      · exact half_pos hρ₀
    have hρ_min_le : ∀ j ∈ F, ρ_min ≤ ρ_j j := fun j hj ↦ by
      have hF : F.Nonempty := ⟨j, hj⟩
      simp only [ρ_min, hF, ↓reduceDIte]
      exact Finset.inf'_le ρ_j hj
    have htend4 : Filter.Tendsto (fun n : ℕ ↦ ρ₀ * ((4 : ℝ)⁻¹ ^ n)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num)).const_mul ρ₀
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend4.eventually (gt_mem_nhds hρ_min_pos))
    let N : ℕ := max N₀ N₁
    have hKN_sub_W : K_level N ⊆ W :=
      (antitone_nat_of_succ_le hK_level_anti (le_max_left N₀ N₁)).trans hN₀
    have hrad_N_le : ∀ j ∈ F, ∀ b ∈ level N, b.2.1 ≤ ρ_j j := fun j hj b hb ↦ by
      have h1 : b.2.1 ≤ ρ₀ / 4 ^ N := ((hlevel_props N).1 b hb).2
      have h2 : ρ₀ / 4 ^ N < ρ_min := by
        simpa [div_eq_mul_inv, inv_pow] using hN₁ N (le_max_right N₀ N₁)
      exact (h1.trans h2.le).trans (hρ_min_le j hj)
    let p_j : ℕ → (X × ℝ × ℝ) → Bool := fun j b ↦
      decide ((Metric.closedBall b.1 b.2.1 ∩ V j).Nonempty)
    have hcov_N : ∀ b ∈ level N, ∃ j ∈ F, p_j j b = true := fun b hb ↦ by
      have hbG := ((hlevel_props N).1 b hb).1
      have hb_in : b.1 ∈ K_level N :=
        mem_iUnion₂.mpr ⟨b, hb, hbG.1, Metric.mem_closedBall_self hbG.2.1.le⟩
      rcases mem_iUnion₂.mp (hKN_sub_W hb_in) with ⟨j, hjF, hbj⟩
      exact ⟨j, hjF, decide_eq_true ⟨b.1, Metric.mem_closedBall_self hbG.2.1.le, hbj⟩⟩
    have hone_le : (1 : ℝ) ≤ ∑ j ∈ F, (((level N).filter (p_j j)).map (fun b ↦ b.2.2)).sum := by
      rw [← (hlevel_props N).2]
      exact list_sum_map_le_sum_filter (level N) (fun b ↦ b.2.2) F p_j
        (fun b hb ↦ ((hlevel_props N).1 b hb).1.2.2.2.1.le) hcov_N
    let F_pos : Finset ℕ := F.filter fun j ↦ (t j).Nonempty ∧ Metric.ediam (t j) ≠ 0
    have hterm_bound : ∀ j ∈ F,
        (((level N).filter (p_j j)).map (fun b ↦ b.2.2)).sum ≤
          (if j ∈ F_pos then A * C_ball * Cf * f (Metric.ediam (t j)).toReal else 0) +
            ε * (2 : ℝ)⁻¹ ^ (j + 1) := by
      intro j hj
      by_cases hne : (t j).Nonempty
      · have hV_eq : V j = Metric.ball hne.some (ρ_j j) := by simp [V, hne]
        have hbm : (((level N).filter (p_j j)).map (fun b ↦ b.2.2)).sum ≤
            A * C_ball * f (ρ_j j) := by
          simpa only [p_j, hV_eq] using
            hball_mass N hne.some (ρ_j j) (hρj_bounds j).1 (hρj_bounds j).2 (hrad_N_le j hj)
        by_cases hd0 : Metric.ediam (t j) ≠ 0
        · have hj_pos : j ∈ F_pos := Finset.mem_filter.mpr ⟨hj, hne, hd0⟩
          have hρj_eq : ρ_j j = 2 * (Metric.ediam (t j)).toReal := by simp [ρ_j, hne, hd0]
          have hd_top : Metric.ediam (t j) ≠ ⊤ :=
            ((ht_diam j).trans_lt ENNReal.ofReal_lt_top).ne
          have hd_pos : 0 < (Metric.ediam (t j)).toReal := ENNReal.toReal_pos hd0 hd_top
          have hd_le_rf : (Metric.ediam (t j)).toReal ≤ r_f := by
            have hle : (Metric.ediam (t j)).toReal ≤ ρ₀ / 4 := by
              simpa [δ₀, ENNReal.toReal_ofReal (show 0 ≤ ρ₀ / 4 by positivity)] using
                ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam j)
            linarith
          have hfd : f (2 * (Metric.ediam (t j)).toReal) ≤ Cf * f (Metric.ediam (t j)).toReal :=
            (hf.monotoneOn (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
              (by linarith)).trans (hf_scale _ hd_pos hd_le_rf)
          have hmul : A * C_ball * f (ρ_j j) ≤ A * C_ball * Cf * f (Metric.ediam (t j)).toReal := by
            rw [hρj_eq, mul_assoc (A * C_ball)]
            exact mul_le_mul_of_nonneg_left hfd (mul_pos hA (zero_lt_one.trans_le hC_ball)).le
          simp only [hj_pos, ↓reduceIte]
          linarith [hbm, hmul, show (0 : ℝ) ≤ ε * (2 : ℝ)⁻¹ ^ (j + 1) by positivity]
        · push Not at hd0
          have hj_not : j ∉ F_pos := fun h ↦ (Finset.mem_filter.mp h).2.2 hd0
          have hρj_eq : ρ_j j = Classical.choose (hzero_rad j) := by simp [ρ_j, hne, hd0]
          have hsp := (Classical.choose_spec (hzero_rad j)).2.2
          rw [← hρj_eq] at hsp
          simp only [hj_not, ↓reduceIte, zero_add]
          exact hbm.trans hsp
      · have hV_eq : V j = ∅ := by simp [V, hne]
        have hfl_nil : (level N).filter (p_j j) = [] := by
          rw [List.filter_eq_nil_iff]; intro b _ h
          simp [p_j, hV_eq] at h
        rw [hfl_nil, List.map_nil, List.sum_nil]
        have hj_not : j ∉ F_pos := fun h ↦ hne (Finset.mem_filter.mp h).2.1
        simp only [hj_not, ↓reduceIte, zero_add]; positivity
    have hsum_le : (1 : ℝ) ≤
        A * C_ball * Cf * (∑ j ∈ F_pos, f (Metric.ediam (t j)).toReal) + ε := by
      have h1 := hone_le.trans (Finset.sum_le_sum hterm_bound)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have hFpos_eq : (∑ j ∈ F, if j ∈ F_pos then A * C_ball * Cf * f (Metric.ediam (t j)).toReal
          else 0) = A * C_ball * Cf * ∑ j ∈ F_pos, f (Metric.ediam (t j)).toReal := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr (by ext j; simp [F_pos]) fun _ _ ↦ rfl
      rw [hFpos_eq] at h1
      have h2 : ε * ∑ j ∈ F, (2 : ℝ)⁻¹ ^ (j + 1) ≤ ε := by
        simpa using mul_le_mul_of_nonneg_left (sum_inv_two_pow_succ_le_one F) hε.le
      linarith
    have hreal_lb : (1 - ε) * M ≤ ∑ j ∈ F_pos, f (Metric.ediam (t j)).toReal := by
      have hK_eq : A * C_ball * Cf = M⁻¹ := by
        dsimp only [A, M]
        have := (hf.pos hρ₀).ne'; have := (zero_lt_one.trans_le hC_ball).ne'; have := hCf.ne'
        field_simp
      have h1 : 1 - ε ≤ M⁻¹ * ∑ j ∈ F_pos, f (Metric.ediam (t j)).toReal := by
        rw [← hK_eq]; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hM_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul
      linarith
    have hnn_F : ∀ j ∈ F_pos, 0 ≤ f (Metric.ediam (t j)).toReal := fun j hj ↦ by
      have hd_top : Metric.ediam (t j) ≠ ⊤ :=
        ((ht_diam j).trans_lt ENNReal.ofReal_lt_top).ne
      exact (hf.pos (ENNReal.toReal_pos (Finset.mem_filter.mp hj).2.2 hd_top)).le
    calc ENNReal.ofReal ((1 - ε) * M)
        ≤ ENNReal.ofReal (∑ j ∈ F_pos, f (Metric.ediam (t j)).toReal) :=
          ENNReal.ofReal_le_ofReal hreal_lb
      _ = ∑ j ∈ F_pos, ENNReal.ofReal (f (Metric.ediam (t j)).toReal) :=
          ENNReal.ofReal_sum_of_nonneg hnn_F
      _ ≤ ∑ j ∈ F_pos, ⨆ _ : (t j).Nonempty, gaugeWeight f (Metric.ediam (t j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨-, hne, hd0⟩ := Finset.mem_filter.mp hj
          have hd_top : Metric.ediam (t j) ≠ ⊤ :=
            ((ht_diam j).trans_lt ENNReal.ofReal_lt_top).ne
          rw [ciSup_pos hne, gaugeWeight_eq_ofReal f hd0 hd_top]
      _ ≤ ∑' j, ⨆ _ : (t j).Nonempty, gaugeWeight f (Metric.ediam (t j)) :=
          sum_le_tsum F_pos
  by_contra hlt; push Not at hlt
  set S : ℝ≥0∞ := ∑' j, ⨆ _ : (t j).Nonempty, gaugeWeight f (Metric.ediam (t j))
  have hS_fin : S ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hS_lt : S.toReal < M := by
    have h1 := (ENNReal.toReal_lt_toReal hS_fin ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal hM_pos.le] at h1
  let ε : ℝ := (M - S.toReal) / (2 * M)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith [ENNReal.toReal_nonneg (a := S)]
  have hle := hε_bound ε hε_pos hε_lt1
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hS_fin).mp hle
  have hcontra : S.toReal < (1 - ε) * M := by
    dsimp only [ε]; field_simp [hM_pos.ne']; linarith
  linarith

/-- **Divergent-ratio Mass Transference Principle**: when $f(r)/g(r) \to \infty$ monotonically as
$r \to 0^+$, Vitali packing of the weighted Cantor-tree lower bound gives
$\mathcal{H}^f(B(z_0, R) \cap K \cap \limsup_i B(x_i, r_i)) = \infty$ for every $z_0 \in K$
and $R > 0$. -/
theorem gaugeHausdorffMeasure_inter_ball_limsup_eq_top_of_tendsto_div_atTop
    {μ : Measure X} {g f : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X}
    (hreg : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K)
    (hg : IsDoublingDimensionFunction g) (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) Filter.atTop)
    (hK_loc : ∀ z ∈ K, ∃ ρ > 0, IsCompact (K ∩ Metric.closedBall z ρ))
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop) =
        μ (Metric.ball z ρ))
    {z₀ : X} (hz₀ : z₀ ∈ K) {R : ℝ} (hR : 0 < R) :
    gaugeHausdorffMeasure f
      (Metric.ball z₀ R ∩ K ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      ⊤ := by
  classical
  have hg_dim := hg.isDimensionFunction
  have hf_doub : IsDoublingDimensionFunction f :=
    IsDoublingDimensionFunction.of_antitoneOn_div hf hg hanti
  obtain ⟨C₅, hC₅, r₅, hr₅, hg₅⟩ := hg.scale_le (k := 5) (by norm_num)
  obtain ⟨Cf, hCf, r_f, hr_f, hf_scale⟩ := hf_doub.scale_le (k := 4) (by norm_num)
  obtain ⟨ρmax, hρmax, C_ball, hC_ball, hbranch⟩ :=
    exists_massTransference_ballBranching hreg hg hf hanti hdiv hx hr hr_tend hfull
  obtain ⟨r_c, hr_c, hcomp_rc⟩ := hK_loc z₀ hz₀
  let R₁ : ℝ := min R (min r_c r₀)
  have hR₁_pos : 0 < R₁ := lt_min hR (lt_min hr_c hreg.r₀_pos)
  have hR₁_R : R₁ ≤ R := min_le_left _ _
  have hR₁_rc : R₁ ≤ r_c := (min_le_right _ _).trans (min_le_left _ _)
  have hR₁_r0 : R₁ ≤ r₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hcomp_R₁ : IsCompact (K ∩ Metric.closedBall z₀ R₁) := by
    have heq : K ∩ Metric.closedBall z₀ R₁ =
        (K ∩ Metric.closedBall z₀ r_c) ∩ Metric.closedBall z₀ R₁ := by
      ext y; simp only [mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Metric.closedBall_subset_closedBall hR₁_rc h2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact hcomp_rc.inter_right Metric.isClosed_closedBall
  let E : Set X := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
  let E_seq : ℕ → Set X := fun n ↦ ⋃ i ≥ n, Metric.ball (x i) (r i)
  have hE_eq : (⋂ n : ℕ, E_seq n) = E := by
    ext y; simp only [E_seq, E, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter,
      Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
  have hE_meas : MeasurableSet E := by
    dsimp only [E]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
  have hge_all : ∀ M : ℝ, 0 < M →
      ENNReal.ofReal M ≤ gaugeHausdorffMeasure f (Metric.ball z₀ R ∩ K ∩ E) := by
    intro M hM
    let c_B : ℝ := c₁ * g (R₁ / 8)
    have hcB_pos : 0 < c_B := mul_pos hreg.c₁_pos (hg_dim.pos (by positivity))
    have hcB_le : ENNReal.ofReal c_B ≤ μ (Metric.ball z₀ (R₁ / 4)) :=
      (hreg.le_measure_closedBall hz₀ (by positivity) (by linarith)).trans
        (measure_mono (Metric.closedBall_subset_ball (by linarith)))
    let K_target : ℝ := 2 * M * C_ball * Cf * c₂ * C₅ / c_B
    obtain ⟨δ_d, hδ_d, hdiv_big⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hdiv.eventually (Filter.eventually_ge_atTop K_target)))
    let ρ : ℝ := min (R₁ / 8) (min (r₀ / 5) (min r₅ (min ρmax (min r_f (δ_d / 2)))))
    have hρ_pos : 0 < ρ :=
      lt_min (by positivity) (lt_min (by linarith [hreg.r₀_pos])
        (lt_min hr₅ (lt_min hρmax (lt_min hr_f (half_pos hδ_d)))))
    have hρ_R1 : ρ ≤ R₁ / 8 := min_le_left _ _
    have hρ_r0 : 5 * ρ ≤ r₀ := by
      have hle : ρ ≤ r₀ / 5 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hρ_r5 : ρ ≤ r₅ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_max : ρ ≤ ρmax := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hρ_rf : ρ ≤ r_f := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hρ_δ : ρ ≤ δ_d / 2 := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hrat_big : K_target ≤ f ρ / g ρ :=
      hdiv_big (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; linarith) (mem_Ioi.mpr hρ_pos)
    let I : Set X := K ∩ Metric.ball z₀ (R₁ / 4)
    obtain ⟨J, hJI, hJ_disj, hJ_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall I id (fun _ ↦ ρ) ρ
        (fun _ _ ↦ le_rfl) 5 (by norm_num)
    have hsub_R₁ : ∀ y ∈ J, Metric.closedBall y ρ ⊆ Metric.closedBall z₀ R₁ := fun y hy w hw ↦ by
      have hyB : dist y z₀ < R₁ / 4 := Metric.mem_ball.mp (hJI hy).2
      rw [Metric.mem_closedBall] at hw ⊢
      linarith [dist_triangle w y z₀]
    have hJ_fin : J.Finite := by
      by_contra hinf
      have hfin_B : μ (Metric.closedBall z₀ R₁) < ⊤ :=
        (hreg.measure_closedBall_le hz₀ hR₁_pos hR₁_r0).trans_lt ENNReal.ofReal_lt_top
      have hlow_y : ∀ y ∈ J, ENNReal.ofReal (c₁ * g ρ) ≤ μ (Metric.closedBall y ρ) := fun y hy ↦
        hreg.le_measure_closedBall (hJI hy).1 hρ_pos (by linarith)
      let N_cap : ℕ := Nat.floor ((μ (Metric.closedBall z₀ R₁)).toReal / (c₁ * g ρ)) + 1
      obtain ⟨F, hFJ, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N_cap
      have hsum_le : ENNReal.ofReal ((N_cap : ℝ) * (c₁ * g ρ)) ≤ μ (Metric.closedBall z₀ R₁) := by
        calc ENNReal.ofReal ((N_cap : ℝ) * (c₁ * g ρ))
            = ∑ _y ∈ F, ENNReal.ofReal (c₁ * g ρ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hFcard,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ∑ y ∈ F, μ (Metric.closedBall y ρ) := Finset.sum_le_sum fun y hy ↦ hlow_y y (hFJ hy)
          _ = μ (⋃ y ∈ F, Metric.closedBall y ρ) :=
              (measure_biUnion_finset (hJ_disj.subset hFJ) fun _ _ ↦ measurableSet_closedBall).symm
          _ ≤ μ (Metric.closedBall z₀ R₁) :=
              measure_mono (iUnion₂_subset fun y hy ↦ hsub_R₁ y (hFJ hy))
      have hreal := (ENNReal.ofReal_le_iff_le_toReal hfin_B.ne).mp hsum_le
      have hpos : 0 < c₁ * g ρ := mul_pos hreg.c₁_pos (hg_dim.pos hρ_pos)
      have hlt : (μ (Metric.closedBall z₀ R₁)).toReal / (c₁ * g ρ) < (N_cap : ℝ) := by
        simpa [N_cap] using Nat.lt_floor_add_one ((μ (Metric.closedBall z₀ R₁)).toReal / (c₁ * g ρ))
      have hmul := (div_lt_iff₀ hpos).mp hlt
      linarith
    let F : Finset X := hJ_fin.toFinset
    have hcov_I : I ⊆ ⋃ y ∈ F, Metric.closedBall y (5 * ρ) := fun w hw ↦ by
      obtain ⟨y, hyJ, hyw⟩ := hJ_cov w hw
      exact mem_iUnion₂.mpr ⟨y, hJ_fin.mem_toFinset.mpr hyJ,
        hyw (Metric.mem_closedBall_self hρ_pos.le)⟩
    have hcard_lb : c_B / (c₂ * C₅ * g ρ) ≤ (F.card : ℝ) := by
      have hμ_le : ENNReal.ofReal c_B ≤ ENNReal.ofReal ((F.card : ℝ) * (c₂ * C₅ * g ρ)) := by
        calc ENNReal.ofReal c_B ≤ μ (Metric.ball z₀ (R₁ / 4)) := hcB_le
          _ = μ I := (hreg.measure_inter_eq _).symm
          _ ≤ μ (⋃ y ∈ F, Metric.closedBall y (5 * ρ)) := measure_mono hcov_I
          _ ≤ ∑ y ∈ F, μ (Metric.closedBall y (5 * ρ)) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _y ∈ F, ENNReal.ofReal (c₂ * C₅ * g ρ) := Finset.sum_le_sum fun y hy ↦ by
              have hyK := (hJI (hJ_fin.mem_toFinset.mp hy)).1
              exact (hreg.measure_closedBall_le hyK (by positivity) hρ_r0).trans
                (ENNReal.ofReal_le_ofReal <| by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (hg₅ ρ hρ_pos hρ_r5) hreg.c₂_pos.le)
          _ = ENNReal.ofReal ((F.card : ℝ) * (c₂ * C₅ * g ρ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
      have hden_pos : 0 < c₂ * C₅ * g ρ :=
        mul_pos (mul_pos hreg.c₂_pos hC₅) (hg_dim.pos hρ_pos)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hμ_le
      exact (div_le_iff₀ hden_pos).mpr hreal
    have hpiece_lb : ∀ y ∈ F,
        ENNReal.ofReal (f ρ / (C_ball * Cf)) ≤
          gaugeHausdorffMeasure f (Metric.closedBall y ρ ∩ K ∩ E) := fun y hy ↦ by
      have hyJ : y ∈ J := hJ_fin.mem_toFinset.mp hy
      have hyK : y ∈ K := (hJI hyJ).1
      have hcomp_y : IsCompact (K ∩ Metric.closedBall y ρ) := by
        have heq : K ∩ Metric.closedBall y ρ =
            (K ∩ Metric.closedBall z₀ R₁) ∩ Metric.closedBall y ρ := by
          ext w; simp only [mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub_R₁ y hyJ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [heq]; exact hcomp_R₁.inter_right Metric.isClosed_closedBall
      rw [← hE_eq]
      exact le_gaugeHausdorffMeasure_of_weightedBallBranching hf_doub hCf hf_scale hyK
        hρ_pos hρ_rf hC_ball hcomp_y fun c r_L w n hc hr_L hr_L_le hw hw_le ↦ by
          obtain ⟨ch, hne, hprops, hsum, -, hball⟩ :=
            hbranch c r_L w (f ρ)⁻¹ n hc hr_L (hr_L_le.trans hρ_max) hw
              (inv_pos.mpr (hf.pos hρ_pos)) hw_le
          refine ⟨ch, hne, fun b hb ↦ ?_, hsum, hball⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, i, hin, hiB⟩ := hprops b hb
          exact ⟨h1, h2, h3, h4, h5, h6, hiB.trans (subset_iUnion₂_of_subset i hin Subset.rfl)⟩
    have hdisj_A : (F : Set X).PairwiseDisjoint (fun y ↦ Metric.closedBall y ρ ∩ K ∩ E) := by
      intro y₁ hy₁ y₂ hy₂ hne
      exact (hJ_disj (hJ_fin.mem_toFinset.mp hy₁) (hJ_fin.mem_toFinset.mp hy₂) hne).mono
        (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
    have hmeas_A : ∀ y ∈ F, MeasurableSet (Metric.closedBall y ρ ∩ K ∩ E) := fun y hy ↦ by
      have hyJ : y ∈ J := hJ_fin.mem_toFinset.mp hy
      have hcomp_y : IsCompact (Metric.closedBall y ρ ∩ K) := by
        rw [inter_comm]
        have heq : K ∩ Metric.closedBall y ρ =
            (K ∩ Metric.closedBall z₀ R₁) ∩ Metric.closedBall y ρ := by
          ext w; simp only [mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub_R₁ y hyJ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [heq]; exact hcomp_R₁.inter_right Metric.isClosed_closedBall
      exact hcomp_y.isClosed.measurableSet.inter hE_meas
    have hsub_ball : (⋃ y ∈ F, Metric.closedBall y ρ ∩ K ∩ E) ⊆ Metric.ball z₀ R ∩ K ∩ E :=
      iUnion₂_subset fun y hy w ⟨⟨hwB, hwK⟩, hwE⟩ ↦ by
        have hyB : dist y z₀ < R₁ / 4 := Metric.mem_ball.mp (hJI (hJ_fin.mem_toFinset.mp hy)).2
        rw [Metric.mem_closedBall] at hwB
        exact ⟨⟨Metric.mem_ball.mpr (by linarith [dist_triangle w y z₀]), hwK⟩, hwE⟩
    have hM_le_prod : M ≤ (F.card : ℝ) * (f ρ / (C_ball * Cf)) := by
      have hC_pos : 0 < C_ball * Cf := mul_pos (zero_lt_one.trans_le hC_ball) hCf
      have h1 : (c_B / (c₂ * C₅ * g ρ)) * (f ρ / (C_ball * Cf)) ≤
          (F.card : ℝ) * (f ρ / (C_ball * Cf)) :=
        mul_le_mul_of_nonneg_right hcard_lb (div_pos (hf.pos hρ_pos) hC_pos).le
      have h2 : 2 * M ≤ (c_B / (c₂ * C₅ * g ρ)) * (f ρ / (C_ball * Cf)) := by
        have halg : (c_B / (c₂ * C₅ * g ρ)) * (f ρ / (C_ball * Cf)) =
            (c_B / (c₂ * C₅ * C_ball * Cf)) * (f ρ / g ρ) := by
          have := hreg.c₂_pos.ne'; have := hC₅.ne'; have := (hg_dim.pos hρ_pos).ne'
          have := (zero_lt_one.trans_le hC_ball).ne'; have := hCf.ne'
          field_simp
        rw [halg]
        have hmul := mul_le_mul_of_nonneg_left hrat_big
          (show 0 ≤ c_B / (c₂ * C₅ * C_ball * Cf) by
            have := hreg.c₂_pos; have := zero_lt_one.trans_le hC_ball; positivity)
        have hK_eq : (c_B / (c₂ * C₅ * C_ball * Cf)) * K_target = 2 * M := by
          dsimp only [K_target]
          have := hcB_pos.ne'; have := hreg.c₂_pos.ne'; have := hC₅.ne'
          have := (zero_lt_one.trans_le hC_ball).ne'; have := hCf.ne'
          field_simp
        linarith
      linarith
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal ((F.card : ℝ) * (f ρ / (C_ball * Cf))) :=
          ENNReal.ofReal_le_ofReal hM_le_prod
      _ = ∑ _y ∈ F, ENNReal.ofReal (f ρ / (C_ball * Cf)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ y ∈ F, gaugeHausdorffMeasure f (Metric.closedBall y ρ ∩ K ∩ E) :=
          Finset.sum_le_sum hpiece_lb
      _ = gaugeHausdorffMeasure f (⋃ y ∈ F, Metric.closedBall y ρ ∩ K ∩ E) :=
          (measure_biUnion_finset hdisj_A hmeas_A).symm
      _ ≤ gaugeHausdorffMeasure f (Metric.ball z₀ R ∩ K ∩ E) := measure_mono hsub_ball
  by_contra hne
  change gaugeHausdorffMeasure f (Metric.ball z₀ R ∩ K ∩ E) ≠ ⊤ at hne
  have hnn : 0 ≤ (gaugeHausdorffMeasure f (Metric.ball z₀ R ∩ K ∩ E)).toReal :=
    ENNReal.toReal_nonneg
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne).mp
    (hge_all ((gaugeHausdorffMeasure f (Metric.ball z₀ R ∩ K ∩ E)).toReal + 1) (by linarith))
  linarith

end DivergentRatioTree

end MeasureTheory
