module

public import PaperLib.MeasureTheory.Geometric.RectangleVitaliPacking
public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Geometric.MassTransferenceTree
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Mass Transference from Rectangles to Rectangles

Wang--Wu rectangle-to-rectangle mass transference principle in both `Fin d → ℝ` ($L^\infty$) and
`EuclideanSpace ℝ (Fin d)` ($L^2$), establishing infinite `wangWuDim a t`-dimensional Hausdorff
measure when `wangWuDim a t < d`, positive Hausdorff measure in all dimensions, and the sharp
Hausdorff dimension lower bound `ENNReal.ofReal (wangWuDim a t) ≤ dimH (B ∩ W)`.

## Main declarations

- `MeasureTheory.hausdorffMeasure_ball_inter_rectLimsup_eq_top`,
  `MeasureTheory.hausdorffMeasure_ball_inter_rectLimsup_pos`,
  `MeasureTheory.le_dimH_ball_inter_rectLimsup`
- `MeasureTheory.hausdorffMeasure_euclidean_ball_inter_rectLimsup_eq_top`,
  `MeasureTheory.hausdorffMeasure_euclidean_ball_inter_rectLimsup_pos`,
  `MeasureTheory.le_dimH_euclidean_ball_inter_rectLimsup`

## References

* Gerardo González Robert, Mumtaz Hussain, Nikita Shulga, Benjamin Ward, *Approximation by
  uniformly distributed sequences*, arXiv:2507.06583 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Auxiliary Ball-Shifting and Round-Summation Estimates -/

section Helpers

private lemma exists_shifted_ball_subset_closedBall {d : ℕ} {x₀ c : Fin d → ℝ}
    {R_K r_L : ℝ} (hc : c ∈ Metric.closedBall x₀ R_K) (hr_L : 0 < r_L) (hr_le : r_L ≤ R_K) :
    ∃ c' : Fin d → ℝ,
      Metric.closedBall c' (r_L / 8) ⊆ Metric.closedBall x₀ R_K ∧
      Metric.closedBall c' (r_L / 8) ⊆ Metric.ball c (r_L / 2) ∧
      Metric.ball c' (r_L / 16) ⊆ Metric.closedBall x₀ R_K := by
  let c' : Fin d → ℝ := fun i ↦ if c i ≤ x₀ i then c i + r_L / 8 else c i - r_L / 8
  have hci : ∀ i, |c i - x₀ i| ≤ R_K := fun i ↦ by
    simpa [Real.dist_eq] using (dist_pi_le_iff (by linarith)).mp (Metric.mem_closedBall.mp hc) i
  refine ⟨c', fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩ <;>
    [rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)];
     rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)];
     rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]] <;> intro i
  · have hwi := (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hw) i
    rw [Real.dist_eq] at hwi ⊢; rw [abs_le]; have := abs_le.mp (hci i)
    by_cases h : c i ≤ x₀ i <;> simp only [c', h, ↓reduceIte] at hwi <;>
      rcases abs_le.mp hwi with ⟨_, _⟩ <;> constructor <;> linarith
  · have hwi := (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hw) i
    rw [Real.dist_eq] at hwi ⊢; rw [abs_lt]
    by_cases h : c i ≤ x₀ i <;> simp only [c', h, ↓reduceIte] at hwi <;>
      rcases abs_le.mp hwi with ⟨_, _⟩ <;> constructor <;> linarith
  · have hwi := (dist_pi_lt_iff (by positivity)).mp (Metric.mem_ball.mp hw) i
    rw [Real.dist_eq] at hwi ⊢; rw [abs_le]; have := abs_le.mp (hci i)
    by_cases h : c i ≤ x₀ i <;> simp only [c', h, ↓reduceIte] at hwi <;>
      rcases abs_lt.mp hwi with ⟨_, _⟩ <;> constructor <;> linarith

private lemma wangWu_coord_count_bound {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) {rk ρ : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∏ i : Fin d, max 1 (ρ / rk ^ a i) * min (rk ^ (a i + t i)) ρ / rk ^ (a i + t i) *
      rk ^ a i) ≤ ρ ^ wangWuDim a t := by
  let A : ℝ := Real.log ρ / Real.log rk
  have hlog_rk : Real.log rk < 0 := Real.log_neg hrk0 hrk1
  have hA_pos : 0 < A := div_pos_of_neg_of_neg (Real.log_neg hρ0 hρ1) hlog_rk
  have hrkA : rk ^ A = ρ := by
    rw [Real.rpow_def_of_pos hrk0, show Real.log rk * A = Real.log ρ by
      dsimp only [A]; field_simp [hlog_rk.ne]]
    exact Real.exp_log hρ0
  have hfactor : ∀ i : Fin d,
      max 1 (ρ / rk ^ a i) * min (rk ^ (a i + t i)) ρ / rk ^ (a i + t i) * rk ^ a i =
        rk ^ (A * min 1 (max (a i / A) (1 - t i / A))) := fun i ↦ by
    have hrka : 0 < rk ^ a i := Real.rpow_pos_of_pos hrk0 _
    have hrkat : 0 < rk ^ (a i + t i) := Real.rpow_pos_of_pos hrk0 _
    by_cases hAa : A ≤ a i
    · have h1 : rk ^ a i ≤ ρ := hrkA ▸ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hAa
      have h2 : rk ^ (a i + t i) ≤ rk ^ a i :=
        Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (by linarith [ht i])
      rw [max_eq_right ((one_le_div hrka).mpr h1), min_eq_left (h2.trans h1),
        min_eq_left (((one_le_div hA_pos).mpr hAa).trans (le_max_left _ _)), mul_one, hrkA]
      field_simp [hrka.ne', hrkat.ne']
    · push Not at hAa
      rw [max_eq_left ((div_lt_one hrka).mpr
        (hrkA ▸ Real.rpow_lt_rpow_of_exponent_gt hrk0 hrk1 hAa)).le, one_mul]
      by_cases hAat : A < a i + t i
      · rw [min_eq_left (hrkA ▸ Real.rpow_lt_rpow_of_exponent_gt hrk0 hrk1 hAat).le,
          max_eq_left (by rw [sub_le_iff_le_add, ← add_div, one_le_div hA_pos]; exact hAat.le),
          min_eq_right ((div_lt_one hA_pos).mpr hAa).le, mul_div_cancel₀ _ hA_pos.ne',
          div_self hrkat.ne', one_mul]
      · push Not at hAat
        rw [min_eq_right (hrkA ▸ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hAat),
          max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA_pos]; exact hAat),
          min_eq_right (sub_le_self 1 (div_nonneg (ht i) hA_pos.le)),
          show A * (1 - t i / A) = A - t i by field_simp [hA_pos.ne'],
          Real.rpow_sub hrk0, hrkA, Real.rpow_add hrk0, div_mul_eq_mul_div]
        field_simp [hrka.ne', (Real.rpow_pos_of_pos hrk0 (t i)).ne']
  simp_rw [hfactor]
  rw [← Real.rpow_sum_of_pos hrk0, ← Finset.mul_sum, ← wangWuCandidate_eq_sum_min_max hA_pos ht]
  refine (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le
    (mul_le_mul_of_nonneg_left (wangWuDim_le_candidate ha ht hA_pos) hA_pos.le)).trans_eq ?_
  rw [Real.rpow_mul hrk0.le, hrkA]

private lemma sublist_rad_le_of_pairwise_three_disjoint {d : ℕ}
    {l S : List ((Fin d → ℝ) × ℝ × ℝ)} (hS : S.Sublist l)
    (hpw : l.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))))
    (hS_len : 2 ≤ S.length) {y : Fin d → ℝ} {ρ : ℝ}
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hpos : ∀ b ∈ l, 0 < b.2.1) : ∀ b ∈ S, b.2.1 ≤ ρ := by
  have hSpw := hpw.sublist hS
  intro b₁ hb₁; by_contra hlt; push Not at hlt
  have hex : ∃ b₂ ∈ S, Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1))
      (Metric.closedBall b₂.1 (3 * b₂.2.1)) := by
    cases S with
    | nil => simp at hS_len
    | cons a t =>
      cases t with
      | nil => simp at hS_len
      | cons c rest =>
        rw [List.pairwise_cons] at hSpw
        rcases List.mem_cons.mp hb₁ with rfl | hb₁t
        · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_self ..),
            hSpw.1 c (List.mem_cons_self ..)⟩
        · exact ⟨a, List.mem_cons_self .., (hSpw.1 b₁ hb₁t).symm⟩
  obtain ⟨b₂, hb₂, hdisj⟩ := hex
  obtain ⟨v₁, hv₁B, hv₁y⟩ := hmeet b₁ hb₁; obtain ⟨v₂, hv₂B, hv₂y⟩ := hmeet b₂ hb₂
  rw [Metric.mem_closedBall] at hv₁B hv₂B; rw [Metric.mem_ball] at hv₁y hv₂y
  have hb₂_pos : 0 < b₂.2.1 := hpos b₂ (hS.subset hb₂)
  refine Set.disjoint_left.mp hdisj ?_ (Metric.closedBall_subset_closedBall (by linarith) hv₂B)
  rw [Metric.mem_closedBall]
  have htri := (dist_triangle v₂ y v₁).trans (add_le_add hv₂y.le (dist_comm v₁ y ▸ hv₁y.le))
  linarith [dist_triangle v₂ v₁ b₁.1]

private lemma wangWu_rounds_sum_le_of_all_le {d : ℕ} {a t : Fin d → ℝ}
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} {c' : Fin d → ℝ} {r_L c_u : ℝ} {m₀ : ℕ}
    {rounds : List (RectRound d)} (hprops : ∀ rd ∈ rounds, RectRoundOk a t J r c' r_L c_u m₀ rd)
    {y : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hR_le : ∀ rd ∈ rounds, ∀ i, rd.R i ≤ ρ)
    {S : List ((Fin d → ℝ) × ℝ × ℝ)} (hS : S.Sublist (rounds.flatMap (·.children)))
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hrad : ∀ b ∈ S, b.2.1 ≤ ρ) :
    (S.map (·.2.2)).sum ≤ (rounds.length : ℝ) * ((18 / 4 : ℝ) ^ d * ρ ^ d) := by
  induction rounds generalizing S with
  | nil => rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS; simp
  | cons rd rest ih =>
    rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    have h1 : (S₁.map (·.2.2)).sum ≤ (18 / 4 : ℝ) ^ d * ρ ^ d := by
      rcases eq_or_ne S₁ [] with rfl | hne
      · simp only [List.map_nil, List.sum_nil]; positivity
      · obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil S₁ hne
        have hr := hprops rd (List.mem_cons_self ..)
        have hδ4 : rd.δ / 4 ≤ ρ := (hr.ch_mem b₁ (hS₁.subset hb₁)).2.1 ▸
          hrad b₁ (List.mem_append_left S₂ hb₁)
        have hR_pos : ∀ i, 0 < rd.R i := fun i ↦ hr.δ_pos.trans_le ((hr.δ_le i).trans (hr.R'_le i))
        have hR'_pos : ∀ i, 0 < rd.R' i := fun i ↦ hr.δ_pos.trans_le (hr.δ_le i)
        refine (hr.ch_bd y ρ S₁ hδ4 hS₁ fun b hb ↦ hmeet b (List.mem_append_left S₂ hb)).trans_eq ?_
        have hmax : ∀ i, max 1 (ρ / rd.R i) = ρ / rd.R i := fun i ↦
          max_eq_right ((one_le_div (hR_pos i)).mpr (hR_le rd (List.mem_cons_self ..) i))
        have hmin : ∀ i, min (rd.R' i) ρ = rd.R' i := fun i ↦
          min_eq_left ((hr.R'_le i).trans (hR_le rd (List.mem_cons_self ..) i))
        simp_rw [hmax, hmin, hr.u_eq]
        simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show (18 / 4 : ℝ) ^ d = 18 ^ d * (4 : ℝ)⁻¹ ^ d by rw [div_eq_mul_inv, mul_pow]]
        have p1 : (∏ i, rd.R i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hR_pos i).ne'
        have p2 : (∏ i, rd.R' i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hR'_pos i).ne'
        field_simp [p1, p2, hr.δ_pos.ne']
    have h2 := ih (fun r' hr' ↦ hprops r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' ↦ hR_le r' (List.mem_cons_of_mem _ hr')) hS₂
      (fun b hb ↦ hmeet b (List.mem_append_right S₁ hb))
      (fun b hb ↦ hrad b (List.mem_append_right S₁ hb))
    simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma wangWu_rounds_sum_le {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ}
    {c' : Fin d → ℝ} {r_L c_u : ℝ} {m₀ : ℕ} {rounds : List (RectRound d)}
    (hprops : ∀ rd ∈ rounds, RectRoundOk a t J r c' r_L c_u m₀ rd)
    (hpw : rounds.Pairwise (fun rd₁ rd₂ ↦ ∀ i, rd₂.R i ≤ rd₁.δ / 8))
    {y : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt1 : ρ < 1)
    {S : List ((Fin d → ℝ) × ℝ × ℝ)} (hS : S.Sublist (rounds.flatMap (·.children)))
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hrad : ∀ b ∈ S, b.2.1 ≤ ρ) :
    (S.map (·.2.2)).sum ≤ (18 / 4 : ℝ) ^ d * ρ ^ wangWuDim a t +
      (rounds.length : ℝ) * ((18 / 4 : ℝ) ^ d * ρ ^ d) := by
  induction rounds generalizing S with
  | nil =>
    rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS
    simp only [List.map_nil, List.sum_nil, List.length_nil]; positivity
  | cons rd rest ih =>
    rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    rcases eq_or_ne S₁ [] with rfl | hne₁
    · simp only [List.nil_append]
      refine (ih (fun r' hr' ↦ hprops r' (List.mem_cons_of_mem _ hr'))
        (List.pairwise_cons.mp hpw).2 hS₂ hmeet hrad).trans ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith [show (0 : ℝ) ≤ (18 / 4 : ℝ) ^ d * ρ ^ d by positivity]
    · obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil S₁ hne₁
      have hr := hprops rd (List.mem_cons_self ..)
      have hδ4 : rd.δ / 4 ≤ ρ := (hr.ch_mem b₁ (hS₁.subset hb₁)).2.1 ▸
        hrad b₁ (List.mem_append_left S₂ hb₁)
      have hS₁_le : (S₁.map (·.2.2)).sum ≤ (18 / 4 : ℝ) ^ d * ρ ^ wangWuDim a t := by
        refine (hr.ch_bd y ρ S₁ hδ4 hS₁ fun b hb ↦ hmeet b (List.mem_append_left S₂ hb)).trans ?_
        have hR_pos : ∀ i, 0 < rd.R i := fun i ↦ hr.δ_pos.trans_le ((hr.δ_le i).trans (hr.R'_le i))
        have hR'_pos : ∀ i, 0 < rd.R' i := fun i ↦ hr.δ_pos.trans_le (hr.δ_le i)
        have p1 : (∏ i, rd.R i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hR_pos i).ne'
        have p2 : (∏ i, rd.R' i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hR'_pos i).ne'
        rw [hr.u_eq, show (18 / 4 : ℝ) ^ d = 18 ^ d * (4 : ℝ)⁻¹ ^ d by rw [div_eq_mul_inv, mul_pow]]
        have halg : 18 ^ d * (∏ i, max 1 (ρ / rd.R i)) * (∏ i, min (rd.R' i) ρ / rd.δ) *
            ((4 : ℝ)⁻¹ ^ d * rd.δ ^ d * (∏ i, rd.R i) / ∏ i, rd.R' i) =
            (18 ^ d * (4 : ℝ)⁻¹ ^ d) * (∏ i, max 1 (ρ / rd.R i) *
              min (rd.R' i) ρ / rd.R' i * rd.R i) := by
          simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          field_simp [p1, p2, hr.δ_pos.ne']
        rw [halg, hr.R_eq, hr.R'_eq]
        exact mul_le_mul_of_nonneg_left
          (wangWu_coord_count_bound ha ht hr.rk_pos hr.rk_lt1 hρ hρ_lt1) (by positivity)
      have hrest_le : ∀ r' ∈ rest, ∀ i, r'.R i ≤ ρ := fun r' hr' i ↦
        ((List.pairwise_cons.mp hpw).1 r' hr' i).trans (by linarith)
      have hS₂_le := wangWu_rounds_sum_le_of_all_le
        (fun r' hr' ↦ hprops r' (List.mem_cons_of_mem _ hr'))
        hρ hrest_le hS₂ (fun b hb ↦ hmeet b (List.mem_append_right S₁ hb))
        (fun b hb ↦ hrad b (List.mem_append_right S₁ hb))
      simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [show (0 : ℝ) ≤ (18 / 4 : ℝ) ^ d * ρ ^ d by positivity]

private lemma wangWu_scale_sum_le {d : ℕ} {α : ℝ} (hα : α ≤ 1)
    {S₀ : List ((Fin d → ℝ) × ℝ × ℝ)} (hnn : ∀ b ∈ S₀, 0 ≤ b.2.2) :
    ((S₀.map fun b ↦ (b.1, b.2.1, α * b.2.2)).map (·.2.2)).sum ≤ (S₀.map (·.2.2)).sum := by
  simp only [List.map_map, Function.comp_def]
  induction S₀ with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_of_le_one_left (hnn b (List.mem_cons_self ..)) hα)
      (ih fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx))

end Helpers

/-! ### Wang--Wu Rectangle-to-Rectangle Mass Transference Principle -/

section RectangleMassTransference

private lemma wangWu_branch_sum_le {d : ℕ} {s r_L ρ₀ ρ c₀ w : ℝ} {T : ℕ}
    (hs_le : s ≤ d) (hr_L : 0 < r_L) (hρ₀ : 0 < ρ₀)
    (hρ : 0 < ρ) (hρ_lt : ρ < r_L) (hr_L_lt1 : r_L < 1) (hc₀_pos : 0 < c₀)
    (hw : 0 < w) (hw_le : w ≤ (ρ₀ ^ s)⁻¹ * r_L ^ s)
    (h1_inv : 1 ≤ (ρ₀ ^ s)⁻¹)
    (hlen : T = max 1 (Nat.ceil (w / (c₀ * r_L ^ d)))) :
    (18 / 4 : ℝ) ^ d * ρ ^ s + (T : ℝ) * ((18 / 4 : ℝ) ^ d * ρ ^ d) ≤
      (ρ₀ ^ s)⁻¹ * ((2 + c₀⁻¹) * (18 / 4 : ℝ) ^ d) * ρ ^ s := by
  have hρ_rL_le : (ρ / r_L) ^ d ≤ (ρ / r_L) ^ s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hr_L)
      ((div_le_one hr_L).mpr hρ_lt.le) hs_le
  have hT_bd : (T : ℝ) ≤ w / (c₀ * r_L ^ d) + 1 := by
    rw [hlen]
    rcases le_or_gt (Nat.ceil (w / (c₀ * r_L ^ d))) 1 with h1 | h1
    · rw [max_eq_left h1]; norm_num; positivity
    · rw [max_eq_right h1.le]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hw_ρ : w * (ρ / r_L) ^ d ≤ (ρ₀ ^ s)⁻¹ * ρ ^ s := by
    calc w * (ρ / r_L) ^ d ≤ ((ρ₀ ^ s)⁻¹ * r_L ^ s) * (ρ / r_L) ^ s :=
          mul_le_mul hw_le hρ_rL_le (by positivity) (by positivity)
      _ = (ρ₀ ^ s)⁻¹ * ρ ^ s := by
          rw [Real.div_rpow hρ.le hr_L.le, mul_assoc,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr_L s).ne']
  have hρd_s : ρ ^ d ≤ ρ ^ s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hρ (hρ_lt.trans hr_L_lt1).le hs_le
  have hT_mul : (T : ℝ) * ((18 / 4 : ℝ) ^ d * ρ ^ d) ≤
      (1 + c₀⁻¹) * (18 / 4 : ℝ) ^ d * ((ρ₀ ^ s)⁻¹ * ρ ^ s) := by
    calc (T : ℝ) * ((18 / 4 : ℝ) ^ d * ρ ^ d)
        ≤ (w / (c₀ * r_L ^ d) + 1) * ((18 / 4 : ℝ) ^ d * ρ ^ d) :=
          mul_le_mul_of_nonneg_right hT_bd (by positivity)
      _ = (18 / 4 : ℝ) ^ d * (c₀⁻¹ * (w * ((ρ / r_L) ^ d)) + ρ ^ d) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (18 / 4 : ℝ) ^ d * (c₀⁻¹ * ((ρ₀ ^ s)⁻¹ * ρ ^ s) + (ρ₀ ^ s)⁻¹ * ρ ^ s) := by
          gcongr; exact hρd_s.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ s).le h1_inv)
      _ = (1 + c₀⁻¹) * (18 / 4 : ℝ) ^ d * ((ρ₀ ^ s)⁻¹ * ρ ^ s) := by ring
  have h1_term : (18 / 4 : ℝ) ^ d * ρ ^ s ≤ (18 / 4 : ℝ) ^ d * ((ρ₀ ^ s)⁻¹ * ρ ^ s) :=
    mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ s).le h1_inv) (by positivity)
  linarith

private lemma wangWu_gaugeHausdorffMeasure_pos_of_lt_dim {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    (hlt : wangWuDim a t < d) {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {c_u : ℝ} (hc_u : 0 < c_u)
    (hubiq : ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r₀ > 0,
      Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c_u * volume (Metric.ball x₀ r₀) ≤
        volume (Metric.ball x₀ r₀ ∩ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i)))) :
    ∃ C_ball : ℝ, 1 ≤ C_ball ∧ ∀ (z : Fin d → ℝ) (ρ₀ : ℝ),
      0 < ρ₀ → ρ₀ ≤ 1 / 2 → Metric.closedBall z ρ₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ENNReal.ofReal (ρ₀ ^ wangWuDim a t / (C_ball * 4 ^ wangWuDim a t)) ≤
        gaugeHausdorffMeasure (fun x : ℝ ↦ x ^ wangWuDim a t)
          (Metric.closedBall z ρ₀ ∩ Set.Icc (0 : Fin d → ℝ) 1 ∩
            Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i + t i)))
              Filter.atTop) := by
  let s : ℝ := wangWuDim a t
  have hs_pos : 0 < s := (wangWuDim_pos_and_le_dim hd ha ht).1
  have hs_le : s ≤ d := (wangWuDim_pos_and_le_dim hd ha ht).2
  have hsum_t : 0 < ∑ i : Fin d, t i := by
    by_contra hle; push Not at hle
    exact hlt.ne ((wangWuDim_eq_dim_iff ha ht).mpr fun i ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ ht j) (Finset.mem_univ i)).trans hle) (ht i))
  let c₀ : ℝ := c_u / (2 * 640 ^ d)
  have hc₀_pos : 0 < c₀ := by positivity
  let C_ball : ℝ := (2 + c₀⁻¹) * (18 / 4 : ℝ) ^ d
  have hC_ball : 1 ≤ C_ball := one_le_mul_of_one_le_of_one_le
    (by linarith [inv_pos.mpr hc₀_pos]) (one_le_pow₀ (by norm_num))
  refine ⟨C_ball, hC_ball, fun z ρ₀ hρ₀ hρ₀_half hK_ball ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ x ^ s
  have hf_doub : IsDoublingDimensionFunction f := isDoublingDimensionFunction_rpow hs_pos
  have hf_scale : ∀ x : ℝ, 0 < x → x ≤ 1 → f (4 * x) ≤ 4 ^ s * f x := fun x hx _ ↦ by
    dsimp only [f]; rw [Real.mul_rpow (by positivity) hx.le]
  have hK_comp : IsCompact (Set.Icc (0 : Fin d → ℝ) 1 ∩ Metric.closedBall z ρ₀) := by
    rw [inter_eq_right.mpr hK_ball]; exact isCompact_closedBall z ρ₀
  let E_seq : ℕ → Set (Fin d → ℝ) := fun n ↦
    ⋃ k ≥ n, ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i + t i))
  have hE_eq : (⋂ n : ℕ, E_seq n) =
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i + t i)))
        Filter.atTop := by
    ext x; simp [E_seq, Filter.limsup_eq_iInf_iSup_of_nat]
  rw [← hE_eq]
  refine le_gaugeHausdorffMeasure_of_weightedBallBranching hf_doub (by positivity) hf_scale
    (hK_ball (Metric.mem_closedBall_self hρ₀.le)) hρ₀ (hρ₀_half.trans (by norm_num)) hC_ball
    hK_comp (E_seq := E_seq) fun c r_L w n hc hr_L hr_L_le hw hw_le ↦ ?_
  have hr_L_lt1 : r_L < 1 := hr_L_le.trans_lt (hρ₀_half.trans_lt (by norm_num))
  have hc_ball : c ∈ Metric.closedBall ((1 / 2 : ℝ) • 1 : Fin d → ℝ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]; intro i
    have hci_l := hc.1 i; have hci_u := hc.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at hci_l hci_u
    rw [Real.dist_eq, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c', hc'_Icc, hc'_c, hc'_16⟩ :=
    exists_shifted_ball_subset_closedBall hc_ball hr_L (hr_L_le.trans hρ₀_half)
  have hc'_sub : Metric.ball c' (r_L / 16) ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun x hx ↦ by
    have h1 := (dist_pi_le_iff (by norm_num)).mp (Metric.mem_closedBall.mp (hc'_16 hx))
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have hi := h1 i
        rw [Real.dist_eq, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, abs_le] at hi
        simp only [Pi.zero_apply, Pi.one_apply]; linarith
  let T : ℕ := max 1 (Nat.ceil (w / (c₀ * r_L ^ d)))
  obtain ⟨rounds, -, hlen, -, -, -, hprops, hpw⟩ :=
    exists_rect_rounds hd ha ht hsum_t hr_pos hr_tend hc_u hubiq hr_L hc'_sub n T
  let all_ch := rounds.flatMap (·.children)
  have hS_total_ge : w ≤ (all_ch.map (·.2.2)).sum := by
    have hsum_rounds : ∀ rs : List (RectRound d),
        (∀ rd ∈ rs, c₀ * r_L ^ d ≤ (rd.children.map (·.2.2)).sum) →
        (rs.length : ℝ) * (c₀ * r_L ^ d) ≤ ((rs.flatMap (·.children)).map (·.2.2)).sum := by
      intro rs hrs; induction rs with
      | nil => simp
      | cons rd rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
          Nat.cast_add, Nat.cast_one, add_one_mul]
        linarith [hrs rd (List.mem_cons_self ..),
          ih fun r' hr' ↦ hrs r' (List.mem_cons_of_mem _ hr')]
    refine le_trans ?_ (hsum_rounds rounds fun rd hrd ↦ (hprops rd hrd).sum_lb)
    rw [hlen]; exact (div_le_iff₀ (by positivity)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
  have hS_total_pos : 0 < (all_ch.map (·.2.2)).sum := hw.trans_le hS_total_ge
  let α : ℝ := w / (all_ch.map (·.2.2)).sum
  have hα_pos : 0 < α := div_pos hw hS_total_pos
  have hα_le1 : α ≤ 1 := (div_le_one hS_total_pos).mpr hS_total_ge
  let children := all_ch.map fun b ↦ (b.1, b.2.1, α * b.2.2)
  have hne_all : all_ch ≠ [] := fun h0 ↦ by
    have : (all_ch.map (·.2.2)).sum = 0 := by simp [h0]
    linarith
  have hfρ₀_le1 : f ρ₀ ≤ 1 := Real.rpow_le_one hρ₀.le (hρ₀_half.trans (by norm_num)) hs_pos.le
  have h1_inv : 1 ≤ (f ρ₀)⁻¹ := (one_le_inv₀ (Real.rpow_pos_of_pos hρ₀ s)).mpr hfρ₀_le1
  refine ⟨children, by simp [children, hne_all], fun b hb ↦ ?_, ?_,
      fun y ρ S hρ hρ_lt hS hS_len hmeet ↦ ?_⟩
  · rcases List.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    rcases List.mem_flatMap.mp hb₀ with ⟨rd, hrd, hb₀_rd⟩
    have hr := hprops rd hrd
    obtain ⟨hbu, hbr, z₀, hz₀, hz₀_sub⟩ := hr.ch_mem b₀ hb₀_rd
    have hb_in_B : Metric.closedBall b₀.1 (rd.δ / 4) ⊆ Metric.closedBall c' (r_L / 8) := fun x hx ↦
      (hr.Gm_sub z₀ hz₀).2 (mem_closedAxisRect_iff.mpr fun i ↦
        ((mem_openAxisRect_iff.mp (hz₀_sub (Metric.closedBall_subset_closedBall
          (by linarith [hbr, hr.δ_pos]) hx)) i).le).trans (hr.R'_le i))
    have hK_b : b₀.1 ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
      have h1 := (dist_pi_le_iff (by norm_num)).mp (Metric.mem_closedBall.mp
        (hc'_Icc (hb_in_B (Metric.mem_closedBall_self (div_pos hr.δ_pos (by norm_num)).le))))
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        · have h2 := h1 i
          rw [Real.dist_eq, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, abs_le] at h2
          simp only [Pi.zero_apply, Pi.one_apply]; linarith
    have hrad_le : rd.δ / 4 ≤ r_L / 4 := by
      linarith [hr.δ_pos, hr.δ_le ⟨0, hd⟩, hr.R'_le ⟨0, hd⟩, hr.R_le ⟨0, hd⟩]
    dsimp only; rw [hbr, hbu]
    refine ⟨hK_b, div_pos hr.δ_pos (by norm_num), hrad_le, mul_pos hα_pos hr.u_pos, ?_,
      hb_in_B.trans (hc'_c.trans ((Metric.ball_subset_ball (by linarith)).trans
        Metric.ball_subset_closedBall)),
      fun x hx ↦ mem_iUnion₂.mpr ⟨rd.k, hr.k_ge, mem_iUnion₂.mpr ⟨z₀, (hr.Gm_sub z₀ hz₀).1, by
        simpa only [hr.R'_eq] using hz₀_sub (Metric.closedBall_subset_closedBall
          (by linarith [hbr, hr.δ_pos]) (hbr ▸ hx))⟩⟩⟩
    calc α * rd.u ≤ 1 * rd.u := mul_le_mul_of_nonneg_right hα_le1 hr.u_pos.le
      _ = rd.u := one_mul _
      _ ≤ f (rd.δ / 4) := hr.u_le
      _ ≤ (f ρ₀)⁻¹ * f (rd.δ / 4) :=
          le_mul_of_one_le_left (Real.rpow_pos_of_pos (div_pos hr.δ_pos (by norm_num)) s).le h1_inv
  · simp only [children, List.map_map, Function.comp_def]
    have hmul : (all_ch.map fun x ↦ α * x.2.2).sum = α * (all_ch.map (·.2.2)).sum := by
      clear hS_total_ge
      induction all_ch with | nil => simp | cons x xs ih => simp [ih, mul_add]
    rw [hmul]; exact div_mul_cancel₀ w hS_total_pos.ne'
  · obtain ⟨S₀, hS₀_sub, rfl⟩ := List.sublist_map_iff.mp hS
    have hall_pw : all_ch.Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) := by
      dsimp only [all_ch]; rw [List.pairwise_flatMap]
      refine ⟨fun rd hrd ↦ (hprops rd hrd).ch_pw,
        hpw.imp_of_mem fun {rd₁ rd₂} hrd₁ hrd₂ h12 b₁ hb₁ b₂ hb₂ ↦ ?_⟩
      obtain ⟨-, -, z₁, hz₁, hsub₁⟩ := (hprops rd₁ hrd₁).ch_mem b₁ hb₁
      obtain ⟨-, -, z₂, hz₂, hsub₂⟩ := (hprops rd₂ hrd₂).ch_mem b₂ hb₂
      exact (h12.2 z₁ hz₁ z₂ hz₂).mono
        (fun x hx ↦ mem_closedAxisRect_iff.mpr fun i ↦ (mem_openAxisRect_iff.mp (hsub₁ hx) i).le)
        (fun x hx ↦ mem_closedAxisRect_iff.mpr fun i ↦
          ((mem_openAxisRect_iff.mp (hsub₂ hx) i).le).trans ((hprops rd₂ hrd₂).R'_le i))
    have hmeet₀ : ∀ b ∈ S₀, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty := fun b hb ↦
      hmeet (b.1, b.2.1, α * b.2.2) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have hpos₀ : ∀ b ∈ all_ch, 0 < b.2.1 := fun b hb ↦ by
      rcases List.mem_flatMap.mp hb with ⟨rd, hrd, hbrd⟩
      rw [(hprops rd hrd).ch_mem b hbrd |>.2.1]; exact div_pos (hprops rd hrd).δ_pos (by norm_num)
    have hrad₀ := sublist_rad_le_of_pairwise_three_disjoint hS₀_sub hall_pw
      (by simpa using hS_len) hmeet₀ hpos₀
    have hsum₀ := wangWu_rounds_sum_le ha ht hprops (hpw.imp fun h ↦ h.1)
      hρ (hρ_lt.trans hr_L_lt1) hS₀_sub hmeet₀ hrad₀
    have hS_scale := wangWu_scale_sum_le hα_le1 fun b hb ↦ by
      rcases List.mem_flatMap.mp (hS₀_sub.subset hb) with ⟨rd, hrd, hbrd⟩
      rw [(hprops rd hrd).ch_mem b hbrd |>.1]; exact (hprops rd hrd).u_pos.le
    rw [hlen] at hsum₀
    exact (hS_scale.trans hsum₀).trans
      (wangWu_branch_sum_le hs_le hr_L hρ₀ hρ hρ_lt hr_L_lt1 hc₀_pos hw hw_le h1_inv rfl)

/-- **Wang--Wu rectangle-to-rectangle mass transference principle (infinite-measure regime)**:
for `wangWuDim a t < d`, local ubiquity on `[0, 1]^d` for `openAxisRect y ((r k) ^ a i)` forces the
shrunk target `limsup` set to have infinite `wangWuDim a t`-dimensional Hausdorff measure inside
every open ball `Metric.ball x₀ r₀ ⊆ [0, 1]^d`. -/
theorem hausdorffMeasure_ball_inter_rectLimsup_eq_top {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) (hlt : wangWuDim a t < d)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
      Metric.ball x r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
        volume (Metric.ball x r_u ∩
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)}))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    μH[wangWuDim a t] (Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)})
      Filter.atTop) = ⊤ := by
  have hd : 1 ≤ d := by
    by_contra h0; push Not at h0
    obtain rfl : d = 0 := by omega
    simp at hlt
  let s : ℝ := wangWuDim a t
  have hs_pos : 0 < s := (wangWuDim_pos_and_le_dim hd ha ht).1
  obtain ⟨C_ball, hC_ball, hloc⟩ :=
    wangWu_gaugeHausdorffMeasure_pos_of_lt_dim hd ha ht hlt hr_pos hr_tend hc hubiq
  let W := rectLimsup J (fun k i ↦ (r k) ^ (a i + t i))
  have hW_meas : MeasurableSet W := measurableSet_rectLimsup J _
  have hge_all : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ μH[s] (Metric.ball x₀ r₀ ∩ W) := fun M hM ↦ by
    let C_const : ℝ := (r₀ / 2) ^ d / (10 ^ d * C_ball * 4 ^ s)
    have hC_pos : 0 < C_const := by positivity
    let ρ₀ : ℝ := min (r₀ / 4) (min (1 / 2) ((M / C_const) ^ (-(1 / (d - s)))))
    have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have hρ₀_le12 : ρ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ₀_le_r : ρ₀ ≤ r₀ / 4 := min_le_left _ _
    have hρ₀_exp : ρ₀ ≤ (M / C_const) ^ (-(1 / (d - s))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hds_pos : 0 < (d : ℝ) - s := sub_pos.mpr hlt
    have hM_le : M ≤ C_const * ρ₀ ^ (s - d) := by
      have hpow : (M / C_const) ≤ ρ₀ ^ (s - d) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hρ₀_pos hρ₀_exp (by linarith : s - d ≤ 0)
        refine le_of_eq_of_le ?_ h1
        rw [← Real.rpow_mul (by positivity),
          show -(1 / ((d : ℝ) - s)) * (s - d) = 1 by field_simp [hds_pos.ne']; ring,
          Real.rpow_one]
      calc M = C_const * (M / C_const) := (mul_div_cancel₀ M hC_pos.ne').symm
        _ ≤ C_const * ρ₀ ^ (s - d) := mul_le_mul_of_nonneg_left hpow hC_pos.le
    obtain ⟨U, hU_sub, hU_disj, hU_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        (Metric.ball x₀ (r₀ / 4)) id (fun _ ↦ ρ₀) ρ₀ (fun _ _ ↦ le_rfl) 5 (by norm_num)
    have hU_in_B : ∀ y ∈ U, Metric.closedBall y ρ₀ ⊆ Metric.ball x₀ r₀ := fun y hy w hw ↦ by
      rw [Metric.mem_closedBall] at hw
      exact Metric.mem_ball.mpr (by linarith [dist_triangle w y x₀, Metric.mem_ball.mp (hU_sub hy)])
    have hU_fin : U.Finite := by
      by_contra hinf
      let N_cap : ℕ := Nat.floor ((2 * r₀) ^ d / (2 * ρ₀) ^ d) + 1
      obtain ⟨F, hFU, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N_cap
      have hB_vol : volume (Metric.ball x₀ r₀) = ENNReal.ofReal ((2 * r₀) ^ d) := by
        rw [Real.volume_pi_ball x₀ hr₀, Fintype.card_fin]
      have hvol_le : ENNReal.ofReal ((N_cap : ℝ) * (2 * ρ₀) ^ d) ≤
          ENNReal.ofReal ((2 * r₀) ^ d) := by
        rw [← hFcard, ← hB_vol]
        calc ENNReal.ofReal ((F.card : ℝ) * (2 * ρ₀) ^ d)
            = ∑ _y ∈ F, volume (Metric.closedBall _ ρ₀) := by
              have hv : ∀ y : Fin d → ℝ, volume (Metric.closedBall y ρ₀) =
                  ENNReal.ofReal ((2 * ρ₀) ^ d) := fun y ↦ by
                rw [Real.volume_pi_closedBall y hρ₀_pos.le, Fintype.card_fin]
              simp [hv, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ = volume (⋃ y ∈ F, Metric.closedBall y ρ₀) :=
              (measure_biUnion_finset (hU_disj.subset hFU) fun _ _ ↦ measurableSet_closedBall).symm
          _ ≤ volume (Metric.ball x₀ r₀) :=
              measure_mono (iUnion₂_subset fun y hy ↦ hU_in_B y (hFU hy))
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
      have hlt_fl := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * ρ₀) ^ d)).mp
        (Nat.lt_floor_add_one ((2 * r₀) ^ d / (2 * ρ₀) ^ d))
      have hN : (N_cap : ℝ) = (Nat.floor ((2 * r₀) ^ d / (2 * ρ₀) ^ d) : ℝ) + 1 := by
        push_cast [N_cap]; rfl
      rw [hN] at hreal; linarith
    let F : Finset (Fin d → ℝ) := hU_fin.toFinset
    have hcov_ball :
        Metric.ball x₀ (r₀ / 4) ⊆ ⋃ y ∈ F, Metric.closedBall y (5 * ρ₀) := fun w hw ↦ by
      obtain ⟨y, hyU, hyw⟩ := hU_cov w hw
      exact mem_iUnion₂.mpr
        ⟨y, hU_fin.mem_toFinset.mpr hyU, hyw (Metric.mem_closedBall_self hρ₀_pos.le)⟩
    have hcard_lb : (r₀ / 2) ^ d / (10 * ρ₀) ^ d ≤ (F.card : ℝ) := by
      have hvol_le : ENNReal.ofReal ((r₀ / 2) ^ d) ≤
          ENNReal.ofReal ((F.card : ℝ) * (10 * ρ₀) ^ d) := by
        calc ENNReal.ofReal ((r₀ / 2) ^ d) = volume (Metric.ball x₀ (r₀ / 4)) := by
              rw [Real.volume_pi_ball x₀ (by positivity), Fintype.card_fin]; congr 1; ring
          _ ≤ volume (⋃ y ∈ F, Metric.closedBall y (5 * ρ₀)) := measure_mono hcov_ball
          _ ≤ ∑ y ∈ F, volume (Metric.closedBall y (5 * ρ₀)) := measure_biUnion_finset_le _ _
          _ = ENNReal.ofReal ((F.card : ℝ) * (10 * ρ₀) ^ d) := by
              have hv : ∀ y : Fin d → ℝ, volume (Metric.closedBall y (5 * ρ₀)) =
                  ENNReal.ofReal ((10 * ρ₀) ^ d) := fun y ↦ by
                rw [Real.volume_pi_closedBall y (by positivity), Fintype.card_fin]; congr 1; ring
              simp_rw [hv, Finset.sum_const, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact (div_le_iff₀ (by positivity)).mpr
        ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le)
    have hM_prod : M ≤ (F.card : ℝ) * (ρ₀ ^ s / (C_ball * 4 ^ s)) := by
      refine hM_le.trans ?_
      calc C_const * ρ₀ ^ (s - d)
          = ((r₀ / 2) ^ d / (10 * ρ₀) ^ d) * (ρ₀ ^ s / (C_ball * 4 ^ s)) := by
            rw [mul_pow, Real.rpow_sub hρ₀_pos, Real.rpow_natCast]
            dsimp only [C_const]; field_simp [hC_pos.ne', hρ₀_pos.ne']
        _ ≤ (F.card : ℝ) * (ρ₀ ^ s / (C_ball * 4 ^ s)) :=
            mul_le_mul_of_nonneg_right hcard_lb (by positivity)
    rw [← gaugeHausdorffMeasure_rpow hs_pos]
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal ((F.card : ℝ) * (ρ₀ ^ s / (C_ball * 4 ^ s))) :=
          ENNReal.ofReal_le_ofReal hM_prod
      _ = ∑ _y ∈ F, ENNReal.ofReal (ρ₀ ^ s / (C_ball * 4 ^ s)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ y ∈ F, gaugeHausdorffMeasure (fun x ↦ x ^ s)
            (Metric.closedBall y ρ₀ ∩ Set.Icc (0 : Fin d → ℝ) 1 ∩ W) := Finset.sum_le_sum fun y hy ↦
          hloc y ρ₀ hρ₀_pos hρ₀_le12 ((hU_in_B y (hU_fin.mem_toFinset.mp hy)).trans hB_sub)
      _ = gaugeHausdorffMeasure (fun x ↦ x ^ s)
            (⋃ y ∈ F, Metric.closedBall y ρ₀ ∩ Set.Icc (0 : Fin d → ℝ) 1 ∩ W) :=
          (measure_biUnion_finset (fun y₁ hy₁ y₂ hy₂ hne ↦
            (hU_disj (hU_fin.mem_toFinset.mp hy₁) (hU_fin.mem_toFinset.mp hy₂) hne).mono
              (inter_subset_left.trans inter_subset_left)
              (inter_subset_left.trans inter_subset_left))
            fun _ _ ↦ (measurableSet_closedBall.inter measurableSet_Icc).inter hW_meas).symm
      _ ≤ gaugeHausdorffMeasure (fun x ↦ x ^ s) (Metric.ball x₀ r₀ ∩ W) :=
          measure_mono (iUnion₂_subset fun y hy w ⟨⟨hwB, _⟩, hwW⟩ ↦
            ⟨hU_in_B y (hU_fin.mem_toFinset.mp hy) hwB, hwW⟩)
  by_contra hne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne).mp
    (hge_all ((μH[s] (Metric.ball x₀ r₀ ∩ W)).toReal + 1) (by positivity))
  have hW_eq : W = Filter.limsup (fun k ↦ ⋃ y ∈ J k,
      {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)}) Filter.atTop := by
    have h_eq : ∀ k, (⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i + t i))) =
        ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)} := fun k ↦ by
      ext z; simp [mem_openAxisRect_iff]
    simp_rw [W, rectLimsup_def, h_eq]
  rw [hW_eq] at hreal
  dsimp only [s] at hreal; linarith

/-- **Wang--Wu rectangle-to-rectangle mass transference principle (positive Hausdorff measure)**:
for all `a i > 0` and `t i ≥ 0`, local ubiquity on `[0, 1]^d` implies positive
`wangWuDim a t`-dimensional Hausdorff measure inside every open ball
`Metric.ball x₀ r₀ ⊆ [0, 1]^d`. -/
theorem hausdorffMeasure_ball_inter_rectLimsup_pos {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
      Metric.ball x r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
        volume (Metric.ball x r_u ∩
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)}))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    0 < μH[wangWuDim a t] (Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)})
      Filter.atTop) := by
  by_cases hd : d = 0
  · subst hd; rw [wangWuDim_zero_dim]
    have hnon : (Metric.ball x₀ r₀ ∩ Filter.limsup
        (fun k ↦ ⋃ y ∈ J k, {z : Fin 0 → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)})
        Filter.atTop).Nonempty := by
      refine ⟨x₀, Metric.mem_ball_self hr₀, Filter.mem_limsup_iff_frequently_mem.mpr ?_⟩
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
        (hubiq x₀ (hB_sub (Metric.mem_ball_self hr₀)) r₀ hr₀ hB_sub)
      refine Filter.frequently_atTop.mpr fun n ↦ ⟨max n m₀, le_max_left _ _, ?_⟩
      have hpos : 0 < volume (Metric.ball x₀ r₀ ∩
          ⋃ y ∈ J (max n m₀), {z : Fin 0 → ℝ | ∀ i, |z i - y i| < (r (max n m₀)) ^ (a i)}) := by
        refine lt_of_lt_of_le ?_ (hm₀ (max n m₀) (le_max_right _ _))
        rw [Real.volume_pi_ball x₀ hr₀]; simp [hc]
      obtain ⟨z, -, hz⟩ := nonempty_of_measure_ne_zero hpos.ne'
      rcases mem_iUnion₂.mp hz with ⟨y, hy, _⟩
      exact mem_iUnion₂.mpr ⟨y, hy, fun i ↦ Fin.elim0 i⟩
    obtain ⟨y, hy⟩ := hnon
    exact lt_of_lt_of_le (by simp) (measure_mono (Set.singleton_subset_iff.mpr hy))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  rcases lt_or_eq_of_le (wangWuDim_pos_and_le_dim hd1 ha ht).2 with hlt | heq
  · rw [hausdorffMeasure_ball_inter_rectLimsup_eq_top ha ht hlt hr_pos hr_tend hc hubiq hr₀
      hB_sub]
    exact ENNReal.zero_lt_top
  · have ht0 : ∀ i, t i = 0 := (wangWuDim_eq_dim_iff ha ht).mp heq
    rw [heq, show (d : ℝ) = ((Fintype.card (Fin d) : ℕ) : ℝ) by simp, hausdorffMeasure_pi_real]
    have hubiq' : ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
        Metric.ball x₀ r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
        ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x₀ r_u) ≤
          volume (Metric.ball x₀ r_u ∩ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))) := by
      intro x hx r_u hr_u hsub
      filter_upwards [hubiq x hx r_u hr_u hsub] with k hk
      have h_eq : (⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))) =
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)} := by
        ext z; simp [mem_openAxisRect_iff]
      rw [h_eq]; exact hk
    have hnull := volume_ball_sdiff_rectLimsup_eq_zero hc hubiq' hr₀ hB_sub
    have heq_set : Filter.limsup (fun k ↦ ⋃ y ∈ J k,
          {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)}) Filter.atTop =
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))) Filter.atTop := by
      have h_eq : ∀ k, (⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)}) =
          ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i)) := fun k ↦ by
        ext z; simp [mem_openAxisRect_iff, ht0]
      simp_rw [h_eq]
    rw [heq_set]
    let W₀ := Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))) Filter.atTop
    have hsub : Metric.ball x₀ r₀ ⊆ (Metric.ball x₀ r₀ ∩ W₀) ∪ (Metric.ball x₀ r₀ \ W₀) :=
      fun z hz ↦ by by_cases hzW : z ∈ W₀ <;> [exact Or.inl ⟨hz, hzW⟩; exact Or.inr ⟨hz, hzW⟩]
    have hvol_pos : 0 < volume (Metric.ball x₀ r₀) := by
      rw [Real.volume_pi_ball x₀ hr₀, Fintype.card_fin]; positivity
    have hadd := hvol_pos.trans_le ((measure_mono hsub).trans (measure_union_le _ _))
    rw [hnull, add_zero] at hadd; exact hadd

/-- **Wang--Wu rectangle-to-rectangle mass transference principle (Hausdorff dimension)**:
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩ W)`. -/
theorem le_dimH_ball_inter_rectLimsup {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
      Metric.ball x r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
        volume (Metric.ball x r_u ∩
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)}))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    ENNReal.ofReal (wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)})
      Filter.atTop) := by
  by_cases hd : d = 0
  · subst hd; simp
  have hs_pos : 0 < wangWuDim a t :=
    (wangWuDim_pos_and_le_dim (Nat.one_le_iff_ne_zero.mpr hd) ha ht).1
  have hpos := hausdorffMeasure_ball_inter_rectLimsup_pos ha ht hr_pos hr_tend hc hubiq hr₀ hB_sub
  let s_nn : ℝ≥0 := ⟨wangWuDim a t, hs_pos.le⟩
  rw [show ENNReal.ofReal (wangWuDim a t) = (s_nn : ℝ≥0∞) from by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl]
  exact le_dimH_of_hausdorffMeasure_ne_zero hpos.ne'

private lemma euclidean_ball_inter_rectLimsup_mono {d : ℕ} (a t : Fin d → ℝ)
    (J : ℕ → Set (Fin d → ℝ)) (r : ℕ → ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}) {s : ℝ} (hs : 0 ≤ s) :
    let e := EuclideanSpace.equiv (Fin d) ℝ
    let s₀ := r₀ / (Real.sqrt d + 1)
    0 < s₀ ∧ Metric.ball (e x₀) s₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1 ∧
      μH[s] (Metric.ball (e x₀) s₀ ∩ Filter.limsup
        (fun k ↦ ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)})
        Filter.atTop) ≤
      μH[s] (Metric.ball x₀ r₀ ∩ Filter.limsup
        (fun k ↦ ⋃ y ∈ J k,
          {z : EuclideanSpace ℝ (Fin d) | ∀ i, |z.ofLp i - y i| < (r k) ^ (a i + t i)})
        Filter.atTop) := by
  intro e s₀
  have hs₀ : 0 < s₀ := div_pos hr₀ (by positivity)
  have hsub : ∀ y ∈ Metric.ball (e x₀) s₀, e.symm y ∈ Metric.ball x₀ r₀ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; rw [← dist_eq_norm] at hy
    have hsq : ‖e.symm y - x₀‖ ^ 2 ≤ (Real.sqrt d * s₀) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, (e.symm y - x₀).ofLp i ^ 2
          ≤ ∑ _i : Fin d, s₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hli : |(e.symm y - x₀).ofLp i| < s₀ := by
              simpa [Real.dist_eq, e] using (dist_pi_lt_iff hs₀).mp hy i
            have h1 := abs_lt.mp hli
            nlinarith
        _ = (d : ℝ) * s₀ ^ 2 := by simp
    have hnorm : ‖e.symm y - x₀‖ ≤ Real.sqrt d * s₀ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact hnorm.trans_lt (by rw [show r₀ = (Real.sqrt d + 1) * s₀ by dsimp only [s₀]; field_simp]
                             linarith)
  have hIcc : Metric.ball (e x₀) s₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun y hy ↦
    ⟨fun i ↦ (hB_sub (hsub y hy) i).1, fun i ↦ (hB_sub (hsub y hy) i).2⟩
  have hlip : LipschitzWith 1 e := by
    rw [lipschitzWith_iff_dist_le_mul]; intro u v
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ PiLp.norm_apply_le (u - v) i
  have himg : Metric.ball (e x₀) s₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i + t i)}) Filter.atTop ⊆
      e '' (Metric.ball x₀ r₀ ∩ Filter.limsup
        (fun k ↦ ⋃ y ∈ J k,
          {z : EuclideanSpace ℝ (Fin d) | ∀ i, |z.ofLp i - y i| < (r k) ^ (a i + t i)})
        Filter.atTop) := fun y ⟨hyB, hyW⟩ ↦ by
    refine ⟨e.symm y, ⟨hsub y hyB, ?_⟩, e.apply_symm_apply y⟩
    rw [Filter.mem_limsup_iff_frequently_mem] at hyW ⊢
    exact hyW.mono fun k hk ↦ by simpa [e] using hk
  exact ⟨hs₀, hIcc, (measure_mono himg).trans <| by simpa using hlip.hausdorffMeasure_image_le hs _⟩

/-- Euclidean $L^2$ counterpart of `hausdorffMeasure_ball_inter_rectLimsup_eq_top`. -/
theorem hausdorffMeasure_euclidean_ball_inter_rectLimsup_eq_top {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) (hlt : wangWuDim a t < d)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
      Metric.ball x r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
        volume (Metric.ball x r_u ∩
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)}))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}) :
    μH[wangWuDim a t] (Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k,
        {z : EuclideanSpace ℝ (Fin d) | ∀ i, |z.ofLp i - y i| < (r k) ^ (a i + t i)})
      Filter.atTop) = ⊤ := by
  have hd : 1 ≤ d := by
    by_contra h0; push Not at h0; obtain rfl : d = 0 := by omega
    simp at hlt
  obtain ⟨hs₀, hIcc, hmono⟩ := euclidean_ball_inter_rectLimsup_mono a t J r hr₀ hB_sub
    (wangWuDim_pos_and_le_dim hd ha ht).1.le
  rw [hausdorffMeasure_ball_inter_rectLimsup_eq_top ha ht hlt hr_pos hr_tend hc hubiq hs₀ hIcc]
    at hmono
  exact top_unique hmono

/-- Euclidean $L^2$ counterpart of `hausdorffMeasure_ball_inter_rectLimsup_pos`. -/
theorem hausdorffMeasure_euclidean_ball_inter_rectLimsup_pos {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
      Metric.ball x r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
        volume (Metric.ball x r_u ∩
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)}))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}) :
    0 < μH[wangWuDim a t] (Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k,
        {z : EuclideanSpace ℝ (Fin d) | ∀ i, |z.ofLp i - y i| < (r k) ^ (a i + t i)})
      Filter.atTop) := by
  have hs_nn : 0 ≤ wangWuDim a t := by
    by_cases hd : d = 0
    · subst hd; simp
    · exact (wangWuDim_pos_and_le_dim (Nat.one_le_iff_ne_zero.mpr hd) ha ht).1.le
  obtain ⟨hs₀, hIcc, hmono⟩ := euclidean_ball_inter_rectLimsup_mono a t J r hr₀ hB_sub hs_nn
  exact (hausdorffMeasure_ball_inter_rectLimsup_pos ha ht hr_pos hr_tend hc hubiq hs₀ hIcc).trans_le
    hmono

/-- Euclidean $L^2$ counterpart of `le_dimH_ball_inter_rectLimsup`. -/
theorem le_dimH_euclidean_ball_inter_rectLimsup {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r_u > 0,
      Metric.ball x r_u ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x r_u) ≤
        volume (Metric.ball x r_u ∩
          ⋃ y ∈ J k, {z : Fin d → ℝ | ∀ i, |z i - y i| < (r k) ^ (a i)}))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}) :
    ENNReal.ofReal (wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k,
        {z : EuclideanSpace ℝ (Fin d) | ∀ i, |z.ofLp i - y i| < (r k) ^ (a i + t i)})
      Filter.atTop) := by
  by_cases hd : d = 0
  · subst hd; simp
  have hs_pos : 0 < wangWuDim a t :=
    (wangWuDim_pos_and_le_dim (Nat.one_le_iff_ne_zero.mpr hd) ha ht).1
  have hpos :=
    hausdorffMeasure_euclidean_ball_inter_rectLimsup_pos ha ht hr_pos hr_tend hc hubiq hr₀ hB_sub
  let s_nn : ℝ≥0 := ⟨wangWuDim a t, hs_pos.le⟩
  rw [show ENNReal.ofReal (wangWuDim a t) = (s_nn : ℝ≥0∞) from by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl]
  exact le_dimH_of_hausdorffMeasure_ne_zero hpos.ne'

end RectangleMassTransference

end MeasureTheory
