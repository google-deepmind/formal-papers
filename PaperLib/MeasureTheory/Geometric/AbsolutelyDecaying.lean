module

public import PaperLib.MeasureTheory.Geometric.HyperplaneGame
public import PaperLib.Topology.MetricSpace.LowerDimension
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lower-Dimension Bounds for Winning Sets and Absolutely Decaying Measures

Establishes the lower-dimension bound $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(E \cap K)$ for
Schmidt winning and hyperplane absolute winning (HAW) sets on closed fractals $K \subseteq
\mathbb{R}^d$, defines absolutely decaying Borel probability measures on $\mathbb{R}^d$, proves
that the support of an absolutely decaying measure is hyperplane diffuse (yielding the Hausdorff
dimension bound for HAW sets intersected with the support), and provides positive and negative
witnesses.

## Main declarations
- `EuclideanSchmidtGame.IsAlphaWinningOn.lowerDim_le_dimH_inter`,
  `EuclideanSchmidtGame.IsWinningOn.lowerDim_le_dimH_inter`,
  `EuclideanSchmidtGame.IsWinningOn.lowerDim_le_dimH`.
- `EuclideanSchmidtGame.IsHAWOn.lowerDim_le_dimH_inter`,
  `EuclideanSchmidtGame.IsHAWOn.lowerDim_le_dimH_inter_of_subset_euclideanUnitCube`.
- `MeasureTheory.IsAbsolutelyDecaying`, `MeasureTheory.isAbsolutelyDecaying_fin_one_iff`,
  `MeasureTheory.IsAbsolutelyDecaying.isHyperplaneDiffuse_support`,
  `MeasureTheory.IsAbsolutelyDecaying.lowerDim_support_le_dimH_inter`.
- `MeasureTheory.isAbsolutelyDecaying_normalized_volume_closedBall_fin_one`,
  `MeasureTheory.not_isAbsolutelyDecaying_dirac`.
-/

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace EuclideanSchmidtGame

/-! ### Lower-dimension bound for winning sets on closed fractals -/

section LowerDimBound

private lemma exists_separated_children_of_hasLowerDimScaling {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {c s : ℝ≥0} (hcs : Metric.HasLowerDimScaling c s K)
    {A : ClosedBall d} (hA_pos : IsPosBall A) (hA_mem : A.center ∈ K) (hA_lt : A.radius < 2)
    {m : ℕ} (hm : 16 ≤ m) :
    let ε : ℝ≥0 := (8 : ℝ≥0) / (m : ℝ≥0)
    let N : ℕ := ⌈((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊
    ∃ p : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ j, p j ∈ K) ∧ (∀ j, dist (p j) A.center < A.radius / 2) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (4 / (m : ℝ)) * A.radius < dist (p j₁) (p j₂)) := by
  classical
  have hm_pos : (0 : ℕ) < m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let ε : ℝ≥0 := (8 : ℝ≥0) / (m : ℝ≥0)
  have hε0 : 0 < ε := div_pos (by norm_num) (Nat.cast_pos.mpr hm_pos)
  have hε1 : ε < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast [ε]; rw [div_lt_one hm_rpos]
    exact_mod_cast (by omega : 8 < m)
  let ρ : ℝ≥0 := ⟨A.radius / 2, by linarith [hA_pos.radius_pos]⟩
  have hρ0 : 0 < ρ := by rw [← NNReal.coe_pos]; exact half_pos hA_pos.radius_pos
  have hρ1 : ρ < 1 := by rw [← NNReal.coe_lt_coe]; change A.radius / 2 < 1; linarith
  obtain ⟨P, hP_sub, hP_sep, hP_card⟩ := hcs.exists_separated_subset hA_mem hε0 hε1 hρ0 hρ1
  let N : ℕ := ⌈((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊
  have hN_le : N ≤ P.card := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_natCast]
      at hP_card
    exact Nat.ceil_le.mpr hP_card
  obtain ⟨Q, hQP, hQ_card⟩ := Finset.exists_subset_card_eq hN_le
  let e : Fin N ≃ Q := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ_card])).symm
  refine ⟨fun j ↦ (e j).val, fun j ↦ (hP_sub (hQP (e j).property)).1,
    fun j ↦ Metric.mem_ball.mp (hP_sub (hQP (e j).property)).2, fun j₁ j₂ hne ↦ ?_⟩
  have hlt : (((ε * ρ : ℝ≥0) : ℝ≥0∞) < edist (e j₁).val (e j₂).val) :=
    hP_sep (hQP (e j₁).property) (hQP (e j₂).property) fun h ↦ hne (e.injective (Subtype.ext h))
  have hd_pos : 0 < dist (e j₁).val (e j₂).val := by
    by_contra h0
    rw [edist_dist, le_antisymm (not_lt.mp h0) dist_nonneg, ENNReal.ofReal_zero] at hlt
    exact not_lt_zero hlt
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hd_pos] at hlt
  have hprod : ((ε * ρ : ℝ≥0) : ℝ) = (4 / (m : ℝ)) * A.radius := by
    change ((8 : ℝ) / (m : ℝ)) * (A.radius / 2) = (4 / (m : ℝ)) * A.radius; ring
  rwa [hprod] at hlt

private noncomputable def lowerDimChildBall {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {c s : ℝ≥0} (hcs : Metric.HasLowerDimScaling c s K) (m : ℕ) (hm : 16 ≤ m) (A : ClosedBall d)
    (j : Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊) : ClosedBall d := by
  classical
  exact if hA : IsPosBall A ∧ A.center ∈ K ∧ A.radius < 2 then
    ⟨(exists_separated_children_of_hasLowerDimScaling hcs hA.1 hA.2.1 hA.2.2 hm).choose j,
      (1 / (m : ℝ)) * A.radius⟩
  else ⟨A.center, (1 / (m : ℝ)) * A.radius⟩

private noncomputable def lowerDimBallTreeHist {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {c s : ℝ≥0} (hcs : Metric.HasLowerDimScaling c s K)
    (B₀ : ClosedBall d) (m : ℕ) (hm : 16 ≤ m) (τ : AliceStrategy d) :
    ∀ k : ℕ, (Fin k → Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊) →
      (Fin (k + 1) → ClosedBall d)
  | 0, _ => fun _ ↦ B₀
  | k + 1, w =>
    let hPrev := lowerDimBallTreeHist hcs B₀ m hm τ k (fun i ↦ w i.castSucc)
    Fin.snoc (α := fun _ ↦ ClosedBall d) hPrev
      (lowerDimChildBall hcs m hm (τ k hPrev) (w (Fin.last k)))

private lemma lowerDimBallTreeHist_snoc {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {c s : ℝ≥0}
    (hcs : Metric.HasLowerDimScaling c s K) (B₀ : ClosedBall d) (m : ℕ) (hm : 16 ≤ m)
    (τ : AliceStrategy d) (k : ℕ)
    (w : Fin k → Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊)
    (j : Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊) :
    lowerDimBallTreeHist hcs B₀ m hm τ (k + 1) (Fin.snoc w j) =
      Fin.snoc (α := fun _ ↦ ClosedBall d) (lowerDimBallTreeHist hcs B₀ m hm τ k w)
        (lowerDimChildBall hcs m hm (τ k (lowerDimBallTreeHist hcs B₀ m hm τ k w)) j) := by
  dsimp only [lowerDimBallTreeHist]
  rw [show (fun i : Fin k ↦ Fin.snoc
      (α := fun _ ↦ Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊)
      w j i.castSucc) = w from funext fun i ↦ by rw [Fin.snoc_castSucc], Fin.snoc_last]

private lemma lowerDimBallTreeHist_prefix_agree {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {c s : ℝ≥0} (hcs : Metric.HasLowerDimScaling c s K) (B₀ : ClosedBall d) (m : ℕ) (hm : 16 ≤ m)
    (τ : AliceStrategy d)
    (ω : ℕ → Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      lowerDimBallTreeHist hcs B₀ m hm τ k (fun r : Fin k ↦ ω r.val) i =
        lowerDimBallTreeHist hcs B₀ m hm τ i.val (fun r : Fin i.val ↦ ω r.val) (Fin.last i.val)
  | 0, i => by obtain rfl : i = 0 := Fin.eq_zero i; rfl
  | k + 1, i => by
    cases i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have hsnoc : (fun r : Fin (k + 1) ↦ ω r.val) =
          Fin.snoc (α := fun _ ↦ Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊)
            (fun r : Fin k ↦ ω r.val) (ω k) := by
        funext r; cases r using Fin.lastCases with
        | last => rw [Fin.snoc_last]; rfl | cast s' => rw [Fin.snoc_castSucc]; rfl
      rw [hsnoc, lowerDimBallTreeHist_snoc, Fin.snoc_castSucc]
      exact lowerDimBallTreeHist_prefix_agree hcs B₀ m hm τ ω k j

private lemma lowerDimBallTreeHist_invariants {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {c s : ℝ≥0} (hcs : Metric.HasLowerDimScaling c s K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {B₀ : ClosedBall d} (hB₀_pos : IsPosBall B₀) (hB₀_mem : B₀.center ∈ K) (hB₀_lt : B₀.radius < 2)
    {m : ℕ} (hm : 16 ≤ m) {τ : AliceStrategy d}
    (hτ_leg : IsLegalAliceStrategy K α (1 / (m : ℝ)) τ) :
    ∀ (k : ℕ) (w : Fin k → Fin ⌈((c * ((8 : ℝ≥0) / (m : ℝ≥0))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊),
      IsLegalBobPrefix K α (1 / (m : ℝ)) k (lowerDimBallTreeHist hcs B₀ m hm τ k w)
          (prefixAlice τ (lowerDimBallTreeHist hcs B₀ m hm τ k w)) ∧
        (lowerDimBallTreeHist hcs B₀ m hm τ k w (Fin.last k)).radius =
          (α * (1 / (m : ℝ))) ^ k * B₀.radius := by
  classical
  set γ : ℝ := 1 / (m : ℝ); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ0 : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 16 := by
    dsimp only [γ]; rw [one_div_le_one_div hm_pos (by norm_num : (0 : ℝ) < 16)]; exact_mod_cast hm
  have hαγ_le1 : α * γ ≤ 1 := by nlinarith
  intro k; induction k with
  | zero => intro w; exact ⟨⟨hB₀_pos, hB₀_mem, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
      by simp [lowerDimBallTreeHist]⟩
  | succ k ih =>
    intro w; obtain ⟨hpre_k, hrad_k⟩ := ih (fun i ↦ w i.castSucc)
    let hPrev := lowerDimBallTreeHist hcs B₀ m hm τ k (fun i ↦ w i.castSucc)
    let A := τ k hPrev; have hA_leg := hτ_leg k hPrev hpre_k
    have hA_lt : A.radius < 2 := by
      have hB_le : (hPrev (Fin.last k)).radius ≤ B₀.radius :=
        hrad_k ▸ mul_le_of_le_one_left hB₀_pos.radius_nonneg
          (pow_le_one₀ (mul_nonneg hα0.le hγ0.le) hαγ_le1)
      have hprev_nn : 0 ≤ (hPrev (Fin.last k)).radius :=
        hrad_k ▸ mul_nonneg (pow_nonneg (mul_nonneg hα0.le hγ0.le) k) hB₀_pos.radius_nonneg
      rw [hA_leg.2.2.2]; nlinarith
    have hA_cond : IsPosBall A ∧ A.center ∈ K ∧ A.radius < 2 := ⟨hA_leg.1, hA_leg.2.1, hA_lt⟩
    let spec := exists_separated_children_of_hasLowerDimScaling hcs hA_leg.1 hA_leg.2.1 hA_lt hm
    have hchild_eq : lowerDimChildBall hcs m hm A (w (Fin.last k)) =
        ⟨spec.choose (w (Fin.last k)), γ * A.radius⟩ := by
      dsimp only [lowerDimChildBall]; split_ifs with h <;> [rfl; exact absurd hA_cond h]
    have hBnext_leg : IsLegalMove K γ A (lowerDimChildBall hcs m hm A (w (Fin.last k))) := by
      rw [hchild_eq]
      exact ⟨mul_pos hγ0 hA_leg.1.radius_pos, spec.choose_spec.1 _,
        ClosedBall.toSet_subset_toSet_of_dist_add_le (by
          change dist (spec.choose (w (Fin.last k))) A.center + γ * A.radius ≤ A.radius
          have := spec.choose_spec.2.1 (w (Fin.last k)); nlinarith [hA_leg.1.radius_pos]), rfl⟩
    let hCur : Fin (k + 2) → ClosedBall d :=
      Fin.snoc (α := fun _ ↦ ClosedBall d) hPrev (lowerDimChildBall hcs m hm A (w (Fin.last k)))
    change IsLegalBobPrefix K α γ (k + 1) hCur (prefixAlice τ hCur) ∧
      (hCur (Fin.last (k + 1))).radius = (α * γ) ^ (k + 1) * B₀.radius
    have hCur_cast : ∀ i : Fin (k + 1), hCur i.castSucc = hPrev i := fun i ↦ by simp [hCur]
    have hCur_zero : hCur 0 = hPrev 0 := by simpa only [Fin.castSucc_zero] using hCur_cast 0
    have hpref_cast : ∀ j : Fin k, prefixAlice τ hCur j.castSucc = prefixAlice τ hPrev j :=
      fun j ↦ by
        rw [prefixAlice_apply, prefixAlice_apply]; congr 1; funext r
        exact hCur_cast ⟨r.val, by have := j.isLt; have := r.isLt; omega⟩
    have hpref_last : prefixAlice τ hCur (Fin.last k) = A := by
      rw [prefixAlice_apply]; congr 1; funext r; exact hCur_cast r
    refine ⟨⟨hCur_zero ▸ hpre_k.1, hCur_zero ▸ hpre_k.2.1, fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · cases j using Fin.lastCases with
      | last => rw [hpref_last, hCur_cast (Fin.last k)]; exact hA_leg
      | cast r => rw [hpref_cast r, hCur_cast r.castSucc]; exact hpre_k.2.2.1 r
    · cases j using Fin.lastCases with
      | last =>
        rw [hpref_last, Fin.succ_last]; dsimp only [hCur]; rw [Fin.snoc_last]; exact hBnext_leg
      | cast r =>
        rw [hpref_cast r, show hCur r.castSucc.succ = hPrev r.succ by
          rw [show r.castSucc.succ = r.succ.castSucc by ext; simp]; exact hCur_cast r.succ]
        exact hpre_k.2.2.2 r
    · dsimp only [hCur]; rw [Fin.snoc_last, hchild_eq]; change γ * A.radius = _
      rw [hA_leg.2.2.2, hrad_k, pow_succ]; ring

private lemma tendsto_lowerDim_ratio {c s : ℝ≥0} (hc : 0 < c) {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun m : ℕ ↦
      Real.log ((c : ℝ) * ((m : ℝ) / 8) ^ (s : ℝ)) / Real.log (α * (1 / (m : ℝ)))⁻¹)
      atTop (𝓝 (s : ℝ)) := by
  set a : ℝ := (c : ℝ) / (8 : ℝ) ^ (s : ℝ); set b : ℝ := α⁻¹
  have ha_pos : 0 < a := div_pos (NNReal.coe_pos.mpr hc) (Real.rpow_pos_of_pos (by norm_num) _)
  have hb_pos : 0 < b := inv_pos.mpr hα0
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun m : ℕ ↦ (s : ℝ) + Real.log a / Real.log (m : ℝ)) atTop
      (𝓝 ((s : ℝ) + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
  have hden : Tendsto (fun m : ℕ ↦ 1 + Real.log b / Real.log (m : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
  have hlim := hnum.div hden (by norm_num); rw [add_zero, add_zero, div_one] at hlim
  refine hlim.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hm
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_gt1
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_gt1).ne'
  rw [show (c : ℝ) * ((m : ℝ) / 8) ^ (s : ℝ) = a * (m : ℝ) ^ (s : ℝ) by
      dsimp only [a]; rw [Real.div_rpow hm_pos.le (by norm_num)]; ring,
    show (α * (1 / (m : ℝ)))⁻¹ = b * (m : ℝ) by dsimp only [b]; field_simp [hα0.ne', hm_pos.ne'],
    Real.log_mul ha_pos.ne' (Real.rpow_pos_of_pos hm_pos _).ne',
    Real.log_rpow hm_pos, Real.log_mul hb_pos.ne' hm_pos.ne']
  dsimp only [Pi.div_apply]
  rw [show (s : ℝ) + Real.log a / Real.log (m : ℝ) =
      ((s : ℝ) * Real.log (m : ℝ) + Real.log a) / Real.log (m : ℝ) by field_simp [hlogm_ne],
    show 1 + Real.log b / Real.log (m : ℝ) = (Real.log b + Real.log (m : ℝ)) / Real.log (m : ℝ) by
      field_simp [hlogm_ne]; ring, div_div_div_cancel_right₀ hlogm_ne]; ring

/-- **Lower-dimension bound for $\alpha$-winning sets**: for closed $K \subseteq \mathbb{R}^d$,
$\alpha \in (0, 1)$, and $\alpha$-winning $E$ on $K$, $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(E
\cap K)$. -/
public theorem IsAlphaWinningOn.lowerDim_le_dimH_inter {d : ℕ}
    {K E : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hK : IsClosed K) (hα0 : 0 < α) (hα1 : α < 1)
    (hE : IsAlphaWinningOn K α E) : Metric.lowerDim K ≤ dimH (E ∩ K) := by
  classical
  rw [Metric.lowerDim_def]; refine iSup₂_le fun s ⟨c, hcs⟩ ↦ ?_
  rcases eq_zero_or_pos s with rfl | hs; · simp
  obtain ⟨x₀, hx₀⟩ := hcs.1; let B₀ : ClosedBall d := ⟨x₀, 1⟩
  have hB₀_pos : IsPosBall B₀ := by rw [isPosBall_iff]; norm_num
  have hB₀_lt : B₀.radius < 2 := by norm_num
  have htend_N : Tendsto (fun m : ℕ ↦ (c : ℝ) * ((m : ℝ) / 8) ^ (s : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (NNReal.coe_pos.mpr hcs.2.1)
      ((tendsto_rpow_atTop (NNReal.coe_pos.mpr hs)).comp
        (Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend_N.eventually_gt_atTop 2)
  have hbound : ∀ m : ℕ, max M₀ 16 ≤ m → ENNReal.ofReal
      (Real.log ((c : ℝ) * ((m : ℝ) / 8) ^ (s : ℝ)) / Real.log (α * (1 / (m : ℝ)))⁻¹) ≤
      dimH (E ∩ K) := fun m hm_all ↦ by
    have hm16 : 16 ≤ m := (le_max_right M₀ 16).trans hm_all
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let γ : ℝ := 1 / (m : ℝ); have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by
      dsimp only [γ]; rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
    obtain ⟨τ, hτ_leg, hτ_win⟩ := hE γ hγ0 hγ1
    let ε : ℝ≥0 := (8 : ℝ≥0) / (m : ℝ≥0); let N : ℕ := ⌈((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊
    have hval_eq : ((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) = (c : ℝ) * ((m : ℝ) / 8) ^ (s : ℝ) := by
      dsimp only [ε]; rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, NNReal.coe_div,
        NNReal.coe_ofNat, NNReal.coe_natCast, inv_div]
    have hgt2 : (2 : ℝ) < ((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) :=
      hval_eq.symm ▸ hM₀ m ((le_max_left M₀ 16).trans hm_all)
    have hN2 : 2 ≤ N := by exact_mod_cast hgt2.le.trans (Nat.le_ceil _)
    let B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d :=
      fun k w ↦ lowerDimBallTreeHist hcs B₀ m hm16 τ k w (Fin.last k)
    have hinv := lowerDimBallTreeHist_invariants hcs hα0 hα1 hB₀_pos hx₀ hB₀_lt hm16 hτ_leg
    have hαγ0 : 0 < α * γ := mul_pos hα0 hγ0
    have hαγ1 : α * γ < 1 := (mul_lt_of_lt_one_left hγ0 hα1).trans hγ1
    have htree : ENNReal.ofReal (Real.log N / Real.log (α * γ)⁻¹) ≤ dimH (E ∩ K) := by
      refine ofReal_le_dimH_of_ballTree hN2 hαγ0 hαγ1 hB₀_pos.radius_pos B
        (fun k w ↦ (hinv k w).2) (fun k w j ↦ ?_) (fun k w j₁ j₂ hne ↦ ?_) (fun ω ↦ ?_)
      · have hA_leg := hτ_leg k _ (hinv k w).1
        have hchild_leg := (hinv (k + 1) (Fin.snoc w j)).1.2.2.2 (Fin.last k)
        have hA_eq : prefixAlice τ
            (lowerDimBallTreeHist hcs B₀ m hm16 τ (k + 1) (Fin.snoc w j)) (Fin.last k) =
            τ k (lowerDimBallTreeHist hcs B₀ m hm16 τ k w) := by
          rw [prefixAlice_apply]; congr 1; funext i
          rw [lowerDimBallTreeHist_snoc]; exact Fin.snoc_castSucc _ _ i
        rw [hA_eq, Fin.succ_last] at hchild_leg; exact hchild_leg.2.2.1.trans hA_leg.2.2.1
      · dsimp only [B]
        rw [lowerDimBallTreeHist_snoc, lowerDimBallTreeHist_snoc, Fin.snoc_last, Fin.snoc_last]
        let A := τ k (lowerDimBallTreeHist hcs B₀ m hm16 τ k w)
        have hA_leg := hτ_leg k _ (hinv k w).1
        have hA_lt : A.radius < 2 := by
          change (τ k (lowerDimBallTreeHist hcs B₀ m hm16 τ k w)).radius < 2
          rw [hA_leg.2.2.2, (hinv k w).2]
          have := mul_le_of_le_one_left hB₀_pos.radius_nonneg
            (pow_le_one₀ (n := k) hαγ0.le hαγ1.le)
          nlinarith [hB₀_pos.radius_pos]
        have hA_cond : IsPosBall A ∧ A.center ∈ K ∧ A.radius < 2 := ⟨hA_leg.1, hA_leg.2.1, hA_lt⟩
        let spec := exists_separated_children_of_hasLowerDimScaling hcs hA_leg.1 hA_leg.2.1 hA_lt
          hm16
        have hc : ∀ j, lowerDimChildBall hcs m hm16 A j = ⟨spec.choose j, γ * A.radius⟩ := fun j ↦
          by dsimp only [lowerDimChildBall]; split_ifs with h <;> [rfl; exact absurd hA_cond h]
        rw [hc j₁, hc j₂, Set.disjoint_left]; intro z hz₁ hz₂
        rw [ClosedBall.mem_toSet_iff] at hz₁ hz₂
        have htri := dist_triangle (spec.choose j₁) z (spec.choose j₂)
        rw [dist_comm (spec.choose j₁) z] at htri
        have hsep : (4 / (m : ℝ)) * A.radius < dist (spec.choose j₁) (spec.choose j₂) :=
          spec.choose_spec.2.2 j₁ j₂ hne
        change dist z (spec.choose j₁) ≤ γ * A.radius at hz₁
        change dist z (spec.choose j₂) ≤ γ * A.radius at hz₂
        have hsum_eq : γ * A.radius + γ * A.radius + (2 / (m : ℝ)) * A.radius =
            (4 / (m : ℝ)) * A.radius := by dsimp only [γ]; ring
        have hpos_term : (0 : ℝ) < (2 / (m : ℝ)) * A.radius := by
          have := hA_leg.1.radius_pos; positivity
        linarith
      · let Bseq : ℕ → ClosedBall d := fun k ↦ B k (fun i : Fin k ↦ ω i.val)
        have hhist_seq : ∀ k, lowerDimBallTreeHist hcs B₀ m hm16 τ k (fun i : Fin k ↦ ω i.val) =
            fun i : Fin (k + 1) ↦ Bseq i.val := fun k ↦
          funext fun i ↦ lowerDimBallTreeHist_prefix_agree hcs B₀ m hm16 τ ω k i
        have hplay : IsLegalPlay K α γ Bseq (playAlice τ Bseq) :=
          ⟨(hinv 0 Fin.elim0).1.1, (hinv 0 Fin.elim0).1.2.1,
            fun k ↦ by
              have hk := (hinv (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).1.2.2.1 (Fin.last k)
              rw [hhist_seq (k + 1)] at hk; exact hk,
            fun k ↦ by
              have hk := (hinv (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).1.2.2.2 (Fin.last k)
              rw [hhist_seq (k + 1)] at hk; exact hk⟩
        intro x hx
        exact ⟨hτ_win Bseq hplay hx,
          (hplay.limitPoint_unique hαγ1 hx) ▸ hplay.limitPoint_mem_of_isClosed hαγ1 hK⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans htree
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos ((one_lt_inv₀ hαγ0).mpr hαγ1)).le
    rw [← hval_eq]; exact Real.log_le_log (by linarith) (Nat.le_ceil _)
  simpa [ENNReal.ofReal_coe_nnreal] using le_of_tendsto
    (ENNReal.tendsto_ofReal (tendsto_lowerDim_ratio hcs.2.1 hα0))
    (Filter.eventually_atTop.mpr ⟨max M₀ 16, hbound⟩)

/-- **Lower-dimension bound for winning sets** (intersection form). -/
public theorem IsWinningOn.lowerDim_le_dimH_inter {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hE : IsWinningOn K E) : Metric.lowerDim K ≤ dimH (E ∩ K) :=
  let ⟨_, hα0, hα1, h⟩ := hE; h.lowerDim_le_dimH_inter hK hα0 hα1

/-- **Lower-dimension bound for winning sets** on closed sets. -/
public theorem IsWinningOn.lowerDim_le_dimH {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hEK : E ⊆ K) (hE : IsWinningOn K E) : Metric.lowerDim K ≤ dimH E := by
  simpa only [Set.inter_eq_left.mpr hEK] using hE.lowerDim_le_dimH_inter hK

/-- **General fractal dimension corollary for HAW sets**: if $K \subseteq L$ is closed and
hyperplane diffuse and $E$ is HAW on $L$, then $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(E \cap
K)$. -/
public theorem IsHAWOn.lowerDim_le_dimH_inter {d : ℕ} {K L E : Set (EuclideanSpace ℝ (Fin d))}
    (hKL : K ⊆ L) (hK : IsClosed K) (hK_diff : IsHyperplaneDiffuse K) (hE : IsHAWOn L E) :
    Metric.lowerDim K ≤ dimH (E ∩ K) :=
  ((hE.mono_support hKL).isWinningOn hK_diff).lowerDim_le_dimH_inter hK

/-- **Fractal dimension corollary on $[0, 1]^d$**: if $E$ is HAW on $[0, 1]^d$ and $K \subseteq
[0, 1]^d$ is closed and hyperplane diffuse, then $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(E \cap
K)$. -/
public theorem IsHAWOn.lowerDim_le_dimH_inter_of_subset_euclideanUnitCube {d : ℕ}
    {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1})
    (hK : IsClosed K) (hK_diff : IsHyperplaneDiffuse K)
    (hE : IsHAWOn {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} E) :
    Metric.lowerDim K ≤ dimH (E ∩ K) :=
  hE.lowerDim_le_dimH_inter hK_sub hK hK_diff

end LowerDimBound
end EuclideanSchmidtGame

/-! ### Absolutely decaying measures and hyperplane diffuseness of their support -/

namespace MeasureTheory

/-- A Borel probability measure $\mu$ on $\mathbb{R}^d$ is *absolutely decaying* if there exist
$C, r_0, s > 0$ such that for all $x \in \mathrm{supp}(\mu)$, $0 < r \le r_0$, $0 < \gamma \le 1$,
and codimension-$1$ hyperplanes $L$,
$\mu(B(x, r) \cap \mathrm{cthickening}\,(\gamma r)\,L) \le C \gamma^s \mu(B(x, r))$. -/
@[expose]
public def IsAbsolutelyDecaying {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ s : ℝ, 0 < s ∧
    ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r ≤ r₀ →
      ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ 1 → ∀ ⦃L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))⦄,
        EuclideanSchmidtGame.IsCodimOneHyperplane L →
        μ (Metric.ball x r ∩ Metric.cthickening (γ * r) (L : Set _)) ≤
          ENNReal.ofReal (C * γ ^ s) * μ (Metric.ball x r)

public theorem isAbsolutelyDecaying_iff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : IsAbsolutelyDecaying μ ↔
      IsProbabilityMeasure μ ∧ ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ s : ℝ, 0 < s ∧
        ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r ≤ r₀ →
          ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ 1 → ∀ ⦃L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))⦄,
            EuclideanSchmidtGame.IsCodimOneHyperplane L →
            μ (Metric.ball x r ∩ Metric.cthickening (γ * r) (L : Set _)) ≤
              ENNReal.ofReal (C * γ ^ s) * μ (Metric.ball x r) := .rfl

/-- In dimension $d = 1$, a Borel probability measure $\mu$ is absolutely decaying iff the decay
bound holds with closed balls $\overline{B}(y, \gamma r)$ in place of hyperplane neighborhoods. -/
public theorem isAbsolutelyDecaying_fin_one_iff (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    IsAbsolutelyDecaying μ ↔ IsProbabilityMeasure μ ∧ ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∃ s : ℝ, 0 < s ∧ ∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄, x ∈ μ.support →
        ∀ ⦃r : ℝ⦄, 0 < r → r ≤ r₀ → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ 1 → ∀ y : EuclideanSpace ℝ (Fin 1),
          μ (Metric.ball x r ∩ Metric.closedBall y (γ * r)) ≤
            ENNReal.ofReal (C * γ ^ s) * μ (Metric.ball x r) := by
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    exists_congr fun r₀ ↦ and_congr_right fun _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x hx r hr0 hrr₀ γ hγ0 hγ1 y ↦ ?_, fun h x hx r hr0 hrr₀ γ hγ0 hγ1 L hL ↦ ?_⟩
  · let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1)) := AffineSubspace.mk' y ⊥
    have hL_set : (L : Set (EuclideanSpace ℝ (Fin 1))) = {y} := by
      ext z; simp [L, AffineSubspace.mem_mk', sub_eq_zero]
    have hbound := h hx hr0 hrr₀ hγ0 hγ1
      ((EuclideanSchmidtGame.isCodimOneHyperplane_fin_one_iff L).mpr ⟨y, hL_set⟩)
    rwa [hL_set, Metric.cthickening_singleton y (mul_nonneg hγ0.le hr0.le)] at hbound
  · obtain ⟨y, hy⟩ := (EuclideanSchmidtGame.isCodimOneHyperplane_fin_one_iff L).mp hL
    rw [hy, Metric.cthickening_singleton y (mul_nonneg hγ0.le hr0.le)]
    exact h hx hr0 hrr₀ hγ0 hγ1 y

private lemma exists_small_decay_param {C s : ℝ} (hC0 : 0 < C) (hs0 : 0 < s) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ C * γ ^ s < 1 := by
  let γ : ℝ := min 1 ((2 * C)⁻¹ ^ (s⁻¹))
  have h2C_pos : 0 < (2 * C)⁻¹ := inv_pos.mpr (by positivity)
  have hγ0 : 0 < γ := lt_min zero_lt_one (Real.rpow_pos_of_pos h2C_pos _)
  refine ⟨γ, hγ0, min_le_left _ _, ?_⟩
  have hpow : γ ^ s ≤ (2 * C)⁻¹ := calc
    γ ^ s ≤ ((2 * C)⁻¹ ^ (s⁻¹)) ^ s := Real.rpow_le_rpow hγ0.le (min_le_right _ _) hs0.le
    _ = (2 * C)⁻¹ := by rw [← Real.rpow_mul h2C_pos.le, inv_mul_cancel₀ hs0.ne', Real.rpow_one]
  have hmul : C * γ ^ s ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hpow hC0.le).trans_eq
    (by field_simp [hC0.ne'])
  linarith

/-- **Support of an absolutely decaying measure is hyperplane diffuse**. -/
public theorem IsAbsolutelyDecaying.isHyperplaneDiffuse_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsAbsolutelyDecaying μ) :
    EuclideanSchmidtGame.IsHyperplaneDiffuse μ.support := by
  classical
  obtain ⟨_, C, hC0, r₀, hr₀, s, hs0, hdec⟩ := hμ
  obtain ⟨γ, hγ0, hγ1, hCγ_lt⟩ := exists_small_decay_param hC0 hs0
  refine ⟨γ, hγ0, r₀, hr₀, fun x hx r hr0 hrr₀ L hL ↦ ?_⟩
  have hball_pos : 0 < μ (Metric.ball x r) :=
    (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr0)
  have hlt1 : ENNReal.ofReal (C * γ ^ s) < 1 := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hCγ_lt
  have hstrict : μ (Metric.ball x r ∩ Metric.cthickening (γ * r) (L : Set _)) <
      μ (Metric.ball x r) := calc
    μ (Metric.ball x r ∩ Metric.cthickening (γ * r) (L : Set _))
        ≤ ENNReal.ofReal (C * γ ^ s) * μ (Metric.ball x r) := hdec hx hr0 hrr₀ hγ0 hγ1 hL
    _ < 1 * μ (Metric.ball x r) := ENNReal.mul_lt_mul_left hball_pos.ne' (measure_ne_top μ _) hlt1
    _ = μ (Metric.ball x r) := one_mul _
  have hdiff_pos : 0 < μ (Metric.ball x r \ Metric.cthickening (γ * r) (L : Set _)) := by
    by_contra hzero; rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hunion : Metric.ball x r ⊆ (Metric.ball x r ∩ Metric.cthickening (γ * r) (L : Set _)) ∪
        (Metric.ball x r \ Metric.cthickening (γ * r) (L : Set _)) := fun z hz ↦ by
      by_cases hT : z ∈ Metric.cthickening (γ * r) (L : Set _)
      · exact Or.inl ⟨hz, hT⟩
      · exact Or.inr ⟨hz, hT⟩
    have hle : μ (Metric.ball x r) ≤
        μ (Metric.ball x r ∩ Metric.cthickening (γ * r) (L : Set _)) :=
      ((measure_mono hunion).trans (measure_union_le _ _)).trans_eq (by rw [hzero, add_zero])
    exact not_lt_of_ge hle hstrict
  obtain ⟨y, hy_diff, hy_supp⟩ := Measure.nonempty_inter_support_of_pos hdiff_pos
  exact ⟨y, hy_supp, hy_diff⟩

/-- Lower-dimension bound on the support of an absolutely decaying measure. -/
public theorem IsAbsolutelyDecaying.lowerDim_support_le_dimH_inter {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {L E : Set (EuclideanSpace ℝ (Fin d))}
    (hμ : IsAbsolutelyDecaying μ) (hsub : μ.support ⊆ L)
    (hE : EuclideanSchmidtGame.IsHAWOn L E) :
    Metric.lowerDim μ.support ≤ dimH (E ∩ μ.support) :=
  hE.lowerDim_le_dimH_inter hsub μ.isClosed_support hμ.isHyperplaneDiffuse_support

/-- Positive witness for `IsAbsolutelyDecaying` on `EuclideanSpace ℝ (Fin 1)`: normalized Lebesgue
measure restricted to $\overline{B}(0, 1)$. -/
public theorem isAbsolutelyDecaying_normalized_volume_closedBall_fin_one :
    IsAbsolutelyDecaying
      ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ •
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))) := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let v₁ : ℝ≥0∞ := volume B; let μ : Measure (EuclideanSpace ℝ (Fin 1)) := v₁⁻¹ • volume.restrict B
  have hv₁_ne0 : v₁ ≠ 0 := (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hv₁_ne_top : v₁ ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top.ne
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hv₁_ne0 hv₁_ne_top⟩
  have hsupp_sub : μ.support ⊆ B :=
    Measure.support_subset_of_isClosed Metric.isClosed_closedBall <|
      mem_ae_iff.mpr <| by
        rw [show μ Bᶜ = v₁⁻¹ * (volume.restrict B) Bᶜ from rfl,
          Measure.restrict_apply Metric.isClosed_closedBall.isOpen_compl.measurableSet,
          Set.compl_inter_self, measure_empty, mul_zero]
  change IsAbsolutelyDecaying μ; rw [isAbsolutelyDecaying_fin_one_iff]
  refine ⟨hprob, 4, by norm_num, 1, zero_lt_one, 1, zero_lt_one,
    fun x hx r hr0 hr1 γ hγ0 hγ1 y ↦ ?_⟩
  have hxB : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hsupp_sub hx)
  let c : EuclideanSpace ℝ (Fin 1) := (1 - r / 2) • x
  have hc_sub : Metric.closedBall c (r / 4) ⊆ Metric.ball x r ∩ B := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz; refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hcx : c - x = (-(r / 2)) • x := by dsimp [c]; rw [sub_smul, one_smul, neg_smul]; abel
      calc ‖z - x‖ = ‖(z - c) + (c - x)‖ := by congr 1; abel
        _ ≤ ‖z - c‖ + ‖c - x‖ := norm_add_le _ _
        _ = ‖z - c‖ + (r / 2) * ‖x‖ := by
            rw [hcx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr0)]
        _ ≤ r / 4 + (r / 2) * 1 := add_le_add hz (mul_le_mul_of_nonneg_left hxB (half_pos hr0).le)
        _ < r := by linarith
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z - c) + c‖ := by congr 1; abel
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = ‖z - c‖ + (1 - r / 2) * ‖x‖ := by
            dsimp only [c]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ ≤ r / 4 + (1 - r / 2) * 1 := add_le_add hz (mul_le_mul_of_nonneg_left hxB (by linarith))
        _ ≤ 1 := by linarith
  have hvol : ∀ (z : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ}, 0 ≤ ρ →
      volume (Metric.closedBall z ρ) = ENNReal.ofReal ρ * v₁ := fun z ρ hρ ↦ by
    rw [Measure.addHaar_closedBall' volume z hρ, finrank_euclideanSpace_fin, pow_one]
  have hlow : v₁⁻¹ * (ENNReal.ofReal (r / 4) * v₁) ≤ μ (Metric.ball x r) := by
    rw [show μ (Metric.ball x r) = v₁⁻¹ * (volume.restrict B) (Metric.ball x r) from rfl,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact mul_le_mul_right ((hvol c (by positivity)).symm.trans_le (measure_mono hc_sub)) v₁⁻¹
  have hup : μ (Metric.ball x r ∩ Metric.closedBall y (γ * r)) ≤
      v₁⁻¹ * (ENNReal.ofReal (γ * r) * v₁) := by
    rw [show μ (Metric.ball x r ∩ Metric.closedBall y (γ * r)) =
        v₁⁻¹ * (volume.restrict B) (Metric.ball x r ∩ Metric.closedBall y (γ * r)) from rfl,
      Measure.restrict_apply
        (Metric.isOpen_ball.measurableSet.inter Metric.isClosed_closedBall.measurableSet)]
    exact mul_le_mul_right ((measure_mono (Set.inter_subset_left.trans Set.inter_subset_right))
      |>.trans_eq (hvol y (mul_nonneg hγ0.le hr0.le))) v₁⁻¹
  have hscale : ENNReal.ofReal (γ * r) =
      ENNReal.ofReal (4 * γ ^ (1 : ℝ)) * ENNReal.ofReal (r / 4) := by
    rw [Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc μ (Metric.ball x r ∩ Metric.closedBall y (γ * r))
      ≤ v₁⁻¹ * (ENNReal.ofReal (γ * r) * v₁) := hup
    _ = ENNReal.ofReal (4 * γ ^ (1 : ℝ)) * (v₁⁻¹ * (ENNReal.ofReal (r / 4) * v₁)) := by
        rw [hscale]; ring
    _ ≤ ENNReal.ofReal (4 * γ ^ (1 : ℝ)) * μ (Metric.ball x r) := mul_le_mul_right hlow _

/-- Negative witness for `IsAbsolutelyDecaying`: for $d > 0$, a Dirac mass $\delta_x$ on
$\mathbb{R}^d$ is not absolutely decaying. -/
public theorem not_isAbsolutelyDecaying_dirac {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ¬ IsAbsolutelyDecaying (Measure.dirac x) := by
  classical
  rintro ⟨_, C, hC0, r₀, hr₀, s, hs0, hbound⟩
  have hx_supp : x ∈ (Measure.dirac x).support :=
    (Measure.mem_support_iff_forall x).mpr fun U hU ↦ lt_of_lt_of_le zero_lt_one <|
      (by simp : (1 : ℝ≥0∞) = (Measure.dirac x) {x}).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  obtain ⟨γ, hγ0, hγ1, hCγ_lt⟩ := exists_small_decay_param hC0 hs0
  obtain ⟨_, hL⟩ := EuclideanSchmidtGame.exists_isCodimOneHyperplane hd
  obtain ⟨u, _, hu, _⟩ := hL.exists_unit_normal
  let Lx := EuclideanSchmidtGame.hyperplaneOfNormal u (inner ℝ u x)
  have hle := hbound (L := Lx) hx_supp hr₀ le_rfl hγ0 hγ1
    (EuclideanSchmidtGame.isCodimOneHyperplane_hyperplaneOfNormal hu (inner ℝ u x))
  have hx_in : x ∈ Metric.ball x r₀ ∩ Metric.cthickening (γ * r₀) (Lx : Set _) :=
    ⟨Metric.mem_ball_self hr₀, (EuclideanSchmidtGame.mem_cthickening_hyperplaneOfNormal_iff hu
      (inner ℝ u x) (mul_nonneg hγ0.le hr₀.le) x).mpr (by simp [mul_nonneg hγ0.le hr₀.le])⟩
  rw [Measure.dirac_apply' x (Metric.isOpen_ball.measurableSet.inter
      Metric.isClosed_cthickening.measurableSet), Set.indicator_of_mem hx_in,
    Measure.dirac_apply' x Metric.isOpen_ball.measurableSet,
    Set.indicator_of_mem (Metric.mem_ball_self hr₀)] at hle
  change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * γ ^ s) * 1 at hle; rw [mul_one] at hle
  exact not_lt_of_ge hle (by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hCγ_lt)

end MeasureTheory
