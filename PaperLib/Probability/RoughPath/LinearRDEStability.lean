module

public import PaperLib.Probability.RoughPath.LinearRDEExistence

/-!
# Global Uniqueness and Itô–Lyons Stability for Linear Rough Differential Equations

Local Lipschitz stability in bounded rough-path balls (linear Itô–Lyons continuity), global
uniqueness, canonical solution map `RoughPath.linearRDESolution`, uniform and pointwise trajectory
convergence along filters, and geometric convergence-rate inheritance for Banach-space linear rough
differential equations $\mathrm{d}Y = L(Y)\,\mathrm{d}\mathbf{X}$ ($\alpha > 1/3$).

## Main declarations

- `RoughPath.exists_lipschitz_isLinearRDESolution_on_ball`: fixed-driver
  $\mathscr{D}_X^{2\alpha}$ Lipschitz bound and two-driver uniform trajectory Lipschitz stability.
- `RoughPath.IsLinearRDESolution.unique`, `RoughPath.existsUnique_isLinearRDESolution`,
  `RoughPath.linearRDESolution`, `RoughPath.linearRDESolution_spec`,
  `RoughPath.eq_linearRDESolution_of_isLinearRDESolution`: global uniqueness and canonical solution.
- `RoughPath.tendstoUniformly_linearRDESolution_path_of_tendsto`,
  `RoughPath.tendsto_linearRDESolution_path_of_tendsto`,
  `RoughPath.exists_norm_linearRDESolution_path_sub_le_geom`: filter convergence and geometric rate
  inheritance.

## References

* Francesco Cellarosi, Zachary Selk, *Rough Paths above Weierstrass Functions*, arXiv:2304.11646
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped NNReal Topology
namespace RoughPath
universe u v w

/-! ### Global uniqueness, Lipschitz rough-path stability, and canonical solution map -/

section StabilityAndUniqueness
variable {V : Type u} {W : Type v} {E : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {B : V →L[ℝ] V →L[ℝ] W} {α : ℝ≥0}

private lemma dist_Icc_of_le {u v : ℝ} {s t : Set.Icc u v} (h : (s : ℝ) ≤ t) :
    dist s t = (t : ℝ) - s := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma rpow_three_le_diam_mul_two {a b : ℝ} (hab : a ≤ b) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (s t : Set.Icc a b) :
    dist s t ^ (3 * (α : ℝ)) ≤ (b - a) ^ (α : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
  have hne : (α : ℝ) + ((2 * α : ℝ≥0) : ℝ) ≠ 0 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith
  rw [show 3 * (α : ℝ) = (α : ℝ) + ((2 * α : ℝ≥0) : ℝ) by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; ring, Real.rpow_add' dist_nonneg hne]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg ((Subtype.dist_eq s t).trans_le
    ((Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) s.property t.property).trans_eq
      (Real.diam_Icc hab))) α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)

private lemma norm_contraction_le {Φ : V →L[ℝ] V →L[ℝ] E} {w : W}
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)) :
    let _ : SeminormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ (V →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
    let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] E) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    ‖Λ Φ w‖ ≤ ‖Λ‖ * ‖Φ‖ * ‖w‖ := by
  let _ : SeminormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] E) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let _ : SeminormedAddCommGroup (W →L[ℝ] E) := ContinuousLinearMap.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (W →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  exact ((Λ Φ).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm Λ Φ) (norm_nonneg w))

private lemma exists_uniform_subdivision_step {a b : ℝ} (hab : a ≤ b)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (M : ℝ) :
    ∃ m : ℕ, ((b - a) / ((m + 1 : ℕ) : ℝ)) ≤ 1 ∧
      M * ((b - a) / ((m + 1 : ℕ) : ℝ)) ^ (α : ℝ) ≤ 1 / 2 := by
  have hα_pos : 0 < (α : ℝ) := by linarith
  let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := min 1 ((1 / (2 * M')) ^ ((α : ℝ)⁻¹))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hstep_le : (b - a) / ((m + 1 : ℕ) : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm1_pos]; have := (div_lt_iff₀ hδ_pos).mp hm
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hstep_nn : 0 ≤ (b - a) / ((m + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hab) hm1_pos.le
  refine ⟨m, hstep_le.trans (min_le_left _ _), ?_⟩
  have hrpow : ((b - a) / ((m + 1 : ℕ) : ℝ)) ^ (α : ℝ) ≤ 1 / (2 * M') :=
    (Real.rpow_le_rpow hstep_nn (hstep_le.trans (min_le_right _ _)) hα_pos.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one])
  exact (mul_le_mul (show M ≤ M' from le_max_left M 1) hrpow (Real.rpow_nonneg hstep_nn _)
    hM'_pos.le).trans_eq (by field_simp [hM'_pos.ne'])

private noncomputable def uniformGrid (a b : ℝ) (m k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / ((m + 1 : ℕ) : ℝ))

private lemma le_uniformGrid {a b : ℝ} (hab : a ≤ b) (m k : ℕ) : a ≤ uniformGrid a b m k := by
  have : 0 ≤ (b - a) / ((m + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  dsimp [uniformGrid]; nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma uniformGrid_le {a b : ℝ} (hab : a ≤ b) {m k : ℕ} (hk : k ≤ m + 1) :
    uniformGrid a b m k ≤ b := by
  have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast hk)
    (div_nonneg (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)))
  rw [mul_div_cancel₀ _ (by positivity)] at h1; dsimp [uniformGrid]; linarith

private lemma uniformGrid_succ_sub (a b : ℝ) (m k : ℕ) :
    uniformGrid a b m (k + 1) - uniformGrid a b m k = (b - a) / ((m + 1 : ℕ) : ℝ) := by
  dsimp [uniformGrid]; push_cast; ring

private lemma uniformGrid_mono {a b : ℝ} (hab : a ≤ b) (m k : ℕ) :
    uniformGrid a b m k ≤ uniformGrid a b m (k + 1) := by
  have : 0 ≤ (b - a) / ((m + 1 : ℕ) : ℝ) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  linarith [uniformGrid_succ_sub a b m k]

private lemma uniformGrid_last (a b : ℝ) (m : ℕ) : uniformGrid a b m (m + 1) = b := by
  dsimp [uniformGrid]; rw [mul_div_cancel₀ _ (by positivity)]; ring

private lemma sub_uniformGrid_last (a b : ℝ) (m : ℕ) :
    b - uniformGrid a b m m = (b - a) / ((m + 1 : ℕ) : ℝ) := by
  have h := uniformGrid_succ_sub a b m m
  rwa [uniformGrid_last] at h

omit [NormedSpace ℝ E] in
private lemma norm_sewingMap_sub_le_of_unordered_coboundary [CompleteSpace E] {u v A₁ A₂ : ℝ}
    (huv : u ≤ v) (hα : (1 / 3 : ℝ) < (α : ℝ)) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) {Ξ : ℝ × ℝ → E}
    (hdiag : ∀ t ∈ Set.Icc u v, Ξ (t, t) = 0)
    (hcob : ∀ s r t : Set.Icc u v, ‖germCoboundary Ξ ((s : ℝ), (r : ℝ), (t : ℝ))‖ ≤
      A₁ * (dist s r ^ ((2 * α : ℝ≥0) : ℝ) * dist r t ^ (α : ℝ)) +
        A₂ * (dist s r ^ (α : ℝ) * dist r t ^ ((2 * α : ℝ≥0) : ℝ)))
    (p q : Set.Icc u v) :
    ‖sewingMap Ξ ((p : ℝ), (q : ℝ)) - Ξ ((p : ℝ), (q : ℝ))‖ ≤
      (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * (A₁ + A₂) *
        (v - u) ^ (α : ℝ) * dist p q ^ ((2 * α : ℝ≥0) : ℝ) := by
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hrpow3 : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ z → y ≤ z →
      x ^ ((2 * α : ℝ≥0) : ℝ) * y ^ (α : ℝ) ≤ z ^ (3 * (α : ℝ)) := fun hx hy hz hxz hyz ↦
    (mul_le_mul (by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; exact Real.rpow_le_rpow hx hxz (by positivity))
      (Real.rpow_le_rpow hy hyz α.coe_nonneg) (Real.rpow_nonneg hy _)
      (Real.rpow_nonneg hz _)).trans_eq (by rw [← Real.rpow_add' hz (by linarith)]; ring_nf)
  have hord : ∀ ⦃s r t : ℝ⦄, s ∈ Set.Icc u v → r ∈ Set.Icc u v → t ∈ Set.Icc u v →
      s ≤ r → r ≤ t → ‖germCoboundary Ξ (s, r, t)‖ ≤ (A₁ + A₂) * (t - s) ^ (3 * (α : ℝ)) := by
    intro s r t hs hr ht hsr hrt
    let s' : Set.Icc u v := ⟨s, hs⟩; let r' : Set.Icc u v := ⟨r, hr⟩
    let t' : Set.Icc u v := ⟨t, ht⟩
    have hd1 : dist s' r' ≤ t - s := by rw [dist_Icc_of_le hsr]; linarith
    have hd2 : dist r' t' ≤ t - s := by rw [dist_Icc_of_le hrt]; linarith
    have hts : 0 ≤ t - s := by linarith
    have hb1 := hrpow3 dist_nonneg dist_nonneg hts hd1 hd2
    have hb2 :
        dist s' r' ^ (α : ℝ) * dist r' t' ^ ((2 * α : ℝ≥0) : ℝ) ≤ (t - s) ^ (3 * (α : ℝ)) := by
      rw [mul_comm]; exact hrpow3 dist_nonneg dist_nonneg hts hd2 hd1
    exact ((hcob s' r' t').trans (add_le_add (mul_le_mul_of_nonneg_left hb1 hA₁)
      (mul_le_mul_of_nonneg_left hb2 hA₂))).trans_eq (by ring)
  have hord_tc : ∀ ⦃s r t : ℝ⦄, s ∈ Set.Icc u v → r ∈ Set.Icc u v → t ∈ Set.Icc u v → s ≤ r →
      r ≤ t → ‖germCoboundary Ξ (s, r, t)‖ ≤ (A₁ + A₂) * (timeControl (s, t) : ℝ) ^ (3 * (α : ℝ)) :=
    fun _ _ _ hs hr ht hsr hrt ↦ by
      rw [timeControl_of_le (hsr.trans hrt)]; exact hord hs hr ht hsr hrt
  have h3bound : ‖sewingMap Ξ ((p : ℝ), (q : ℝ)) - Ξ ((p : ℝ), (q : ℝ))‖ ≤
      (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1) * (A₁ + A₂) * dist p q ^ (3 * (α : ℝ)) := by
    rcases le_total (p : ℝ) (q : ℝ) with hpq | hqp
    · have hle := norm_sewingMap_sub_le (by linarith) (by positivity) hord p.property q.property hpq
      rw [← dist_Icc_of_le hpq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (by
        rw [show (A₁ + A₂) / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) =
          (1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)))) * (A₁ + A₂) by ring]; nlinarith)
        (Real.rpow_nonneg dist_nonneg _))
    · have hswap := sewingMap_swap (isControlOn_timeControl (Set.Icc u v))
        continuous_timeControl.continuousOn (by linarith)
            (by positivity) hord_tc q.property p.property
      have hle := norm_sewingMap_sub_le (by linarith) (by positivity) hord q.property p.property hqp
      rw [← dist_Icc_of_le hqp, dist_comm] at hle
      have hdef : ‖Ξ ((p : ℝ), (q : ℝ)) + Ξ ((q : ℝ), (p : ℝ))‖ ≤
          (A₁ + A₂) * dist p q ^ (3 * (α : ℝ)) := by
        rw [show Ξ ((p : ℝ), (q : ℝ)) + Ξ ((q : ℝ), (p : ℝ)) =
          -germCoboundary Ξ ((p : ℝ), (q : ℝ), (p : ℝ)) by
            rw [germCoboundary_apply, hdiag p p.property]; abel, norm_neg]
        have hc := hcob p q p; rw [dist_comm q p] at hc
        have hb1 := hrpow3 (x := dist p q) (y := dist p q) (z := dist p q)
          dist_nonneg dist_nonneg dist_nonneg le_rfl le_rfl
        have hb2 : dist p q ^ (α : ℝ) * dist p q ^ ((2 * α : ℝ≥0) : ℝ) ≤
            dist p q ^ (3 * (α : ℝ)) := by rw [mul_comm]; exact hb1
        exact (hc.trans (add_le_add (mul_le_mul_of_nonneg_left hb1 hA₁)
          (mul_le_mul_of_nonneg_left hb2 hA₂))).trans_eq (by ring)
      rw [show sewingMap Ξ ((p : ℝ), (q : ℝ)) - Ξ ((p : ℝ), (q : ℝ)) =
        -(sewingMap Ξ ((q : ℝ), (p : ℝ)) - Ξ ((q : ℝ), (p : ℝ))) +
          -(Ξ ((p : ℝ), (q : ℝ)) + Ξ ((q : ℝ), (p : ℝ))) by rw [hswap]; abel]
      exact (((norm_add_le _ _).trans_eq (by rw [norm_neg, norm_neg])).trans
        (add_le_add hle hdef)).trans_eq (by ring)
  exact (h3bound.trans (mul_le_mul_of_nonneg_left (rpow_three_le_diam_mul_two huv hα p q)
    (by positivity))).trans_eq (by ring)

private lemma norm_clm2_bound (L : E →L[ℝ] (V →L[ℝ] E)) {e : E} {v : V} {nL Be Bv : ℝ}
    (hnL : ‖L‖ ≤ nL) (he : ‖e‖ ≤ Be) (hv : ‖v‖ ≤ Bv) : ‖L e v‖ ≤ nL * Be * Bv := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  have hLe : ‖L e‖ ≤ nL * Be :=
    (L.le_opNorm e).trans (mul_le_mul hnL he (norm_nonneg e) ((norm_nonneg L).trans hnL))
  exact (((L e).le_opNorm v).trans (mul_le_mul hLe hv (norm_nonneg v)
    ((norm_nonneg (L e)).trans hLe))).trans_eq (by ring)

private lemma norm_contraction_comp_bound (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (L : E →L[ℝ] (V →L[ℝ] E)) {φ : V →L[ℝ] E} {w : W} {nΛ nL Bφ Bw : ℝ}
    (hnΛ : ‖Λ‖ ≤ nΛ) (hnL : ‖L‖ ≤ nL) (hφ : ‖φ‖ ≤ Bφ) (hw : ‖w‖ ≤ Bw) :
    ‖Λ (L.comp φ) w‖ ≤ nΛ * nL * Bφ * Bw := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (V →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  have hLφ : ‖L.comp φ‖ ≤ nL * Bφ :=
    (L.opNorm_comp_le φ).trans (mul_le_mul hnL hφ (norm_nonneg φ) ((norm_nonneg L).trans hnL))
  have hΛφ : ‖Λ‖ * ‖L.comp φ‖ ≤ nΛ * (nL * Bφ) :=
    mul_le_mul hnΛ hLφ (norm_nonneg _) ((norm_nonneg Λ).trans hnΛ)
  exact ((norm_contraction_le Λ).trans (mul_le_mul hΛφ hw (norm_nonneg w)
    ((mul_nonneg (norm_nonneg Λ) (norm_nonneg _)).trans hΛφ))).trans_eq (by ring)

private lemma norm_contraction_comp2_bound (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (L : E →L[ℝ] (V →L[ℝ] E)) {e : E} {w : W} {nΛ nL Be Bw : ℝ}
    (hnΛ : ‖Λ‖ ≤ nΛ) (hnL : ‖L‖ ≤ nL) (he : ‖e‖ ≤ Be) (hw : ‖w‖ ≤ Bw) :
    ‖Λ (L.comp (L e)) w‖ ≤ nΛ * nL ^ 2 * Be * Bw := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  exact (norm_contraction_comp_bound Λ L hnΛ hnL
    ((L.le_opNorm e).trans (mul_le_mul hnL he (norm_nonneg e) ((norm_nonneg L).trans hnL)))
    hw).trans_eq (by ring)

private lemma coboundary_bilinear_diff (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (L : E →L[ℝ] (V →L[ℝ] E)) (a a' : E) (x x' : V) (φ φ' : V →L[ℝ] E) (w w' : W) :
    (-L a x - Λ (L.comp φ) w) - (-L a' x' - Λ (L.comp φ') w') =
      -(L (a - a') x + L a' (x - x')) -
        (Λ (L.comp (φ - φ')) w + Λ (L.comp φ') (w - w')) := by
  rw [map_sub L, ContinuousLinearMap.comp_sub, map_sub Λ, sub_apply, sub_apply,
    map_sub (L a'), map_sub (Λ (L.comp φ'))]; abel

private lemma exists_short_step_single_bound [CompleteSpace E] (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (x y : V), Λ Φ (B x y) = Φ x y)
    (L : E →L[ℝ] (V →L[ℝ] E)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M₁ ≥ 0, ∃ Cstep ≥ 1,
      ∀ {u v : ℝ} (huv : u ≤ v), v - u ≤ 1 → M₁ * (v - u) ^ (α : ℝ) ≤ 1 / 2 →
        ∀ (X : HolderRoughPath B α (Set.Icc u v)), ‖X.val.1‖ ≤ R → ‖X.val.2‖ ≤ R →
        ∀ {d₀ : E} {D : ControlledPath α u v huv X.val.1 E}, IsLinearRDESolution huv X Λ L d₀ D →
          ‖D‖ ≤ Cstep * ‖d₀‖ ∧ ∀ t : Set.Icc u v, ‖D.path t‖ ≤ (1 + R) * Cstep * ‖d₀‖ := by
  obtain ⟨nΛ, hnΛ0, hnΛ_def⟩ : ∃ c ≥ 0, c = ‖Λ‖ := ⟨_, norm_nonneg Λ, rfl⟩
  obtain ⟨nL, hnL0, hnL_def⟩ : ∃ c ≥ 0, c = ‖L‖ := ⟨_, norm_nonneg L, rfl⟩
  have hnL : ‖L‖ ≤ nL := hnL_def.symm.le
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  obtain ⟨Csew, hCsew, hCsew_def⟩ : ∃ c ≥ 0, c = 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M₁, hM₁0, hM₁_def⟩ : ∃ c ≥ 0, c = nL * ((1 + R) + Csew * (R + nΛ * R) + nΛ * R) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Bball, hBb0, hBb_def⟩ : ∃ c ≥ 0, c = 2 + 2 * R + Csew * (R + nΛ * R) + 2 * nΛ * R :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Cstep, hCs1, hCs_def⟩ :
      ∃ c ≥ 1, c = (1 + nL) + 2 * (1 + (1 + nL) + Bball * nL * (1 + nL)) :=
    ⟨_, by have h0 : 0 ≤ nL + 2 * (1 + (1 + nL) + Bball * nL * (1 + nL)) := by positivity
           linarith, rfl⟩
  refine ⟨M₁, hM₁0, Cstep, hCs1, fun {u v} huv hvu1 hshort X hX1 hX2 {d₀ D} hD ↦ ?_⟩
  obtain ⟨nd₀, hnd₀0, hnd₀_def⟩ : ∃ c ≥ 0, c = ‖d₀‖ := ⟨_, norm_nonneg d₀, rfl⟩
  rw [← hnd₀_def]
  have hrpow1 : (v - u) ^ (α : ℝ) ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr huv) hvu1 α.coe_nonneg
  have hCs_le : shortRoughIntegralConst α X Λ ≤ (1 + R) + Csew * (R + nΛ * R) + nΛ * R := by
    rw [shortRoughIntegralConst_def, hCsew_def, hnΛ_def]; gcongr
  have hBb_le : roughIntegralBoundConst u v X Λ ≤ Bball := by
    rw [roughIntegralBoundConst_def, hBb_def, ← hCsew_def, hnΛ_def]
    have h1 := mul_le_mul (show 1 + (v - u) ^ (α : ℝ) ≤ 2 by linarith) hX1
      (norm_nonneg _) (by linarith)
    have h2 : Csew * (‖X.val.1‖ + ‖Λ‖ * ‖X.val.2‖) * (v - u) ^ (α : ℝ) ≤ Csew * (R + ‖Λ‖ * R) :=
      ((mul_le_mul_of_nonneg_left hrpow1 (by rw [← hnΛ_def]; positivity)).trans_eq
        (mul_one _)).trans (mul_le_mul_of_nonneg_left (by gcongr) hCsew)
    have h3 := mul_le_mul (show 1 + (v - u) ^ (α : ℝ) ≤ 2 by linarith) hX2
      (norm_nonneg _) (by linarith)
    nlinarith [norm_nonneg Λ]
  obtain ⟨Daff, hDaff_def⟩ : ∃ z, z = roughTaylorControlledPath huv X L d₀ := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ z, z = D - Daff := ⟨_, rfl⟩
  have hW_eq : W = (ControlledPath.const huv X.val.1 d₀ - Daff) +
      roughIntegralControlled huv X Λ hΛ hα (Daff.mapCLM L) +
      roughIntegralControlled huv X Λ hΛ hα (W.mapCLM L) := by
    have hfp := (isLinearRDESolution_iff_fixedPt X Λ hΛ hα L d₀ D).mp hD
    have hDW : D = W + Daff := by rw [hW_def, sub_add_cancel]
    have hlin : roughIntegralControlled huv X Λ hΛ hα (D.mapCLM L) =
        roughIntegralControlled huv X Λ hΛ hα (W.mapCLM L) +
        roughIntegralControlled huv X Λ hΛ hα (Daff.mapCLM L) := by
      rw [hDW, ControlledPath.mapCLM_add]
      exact (roughIntegralLinearMap huv X Λ hΛ hα).map_add (W.mapCLM L) (Daff.mapCLM L)
    rw [hlin] at hfp; (conv_lhs => rw [hW_def, ← hfp]); abel
  have hconst_norm : ‖ControlledPath.const huv X.val.1 d₀‖ = nd₀ := by
    let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
    rw [ControlledPath.norm_def, ControlledPath.const_path, ControlledPath.const_deriv,
      ControlledPath.remainder_const, show
          (ControlledPath.const huv X.val.1 d₀).derivIncrement = 0 by
        ext; simp [ControlledPath.derivIncrement_apply], hnd₀_def]; simp
  have hDaff_norm : ‖Daff‖ ≤ (1 + nL) * nd₀ := by
    rw [hDaff_def, hnL_def, hnd₀_def]; exact norm_roughTaylorControlledPath_le huv X L d₀
  have hterm2 : ‖roughIntegralControlled huv X Λ hΛ hα (Daff.mapCLM L)‖ ≤
      Bball * nL * (1 + nL) * nd₀ :=
    ((norm_roughIntegralControlled_le huv X Λ hΛ hα _).trans (mul_le_mul hBb_le
      ((Daff.norm_mapCLM_le L).trans (mul_le_mul hnL hDaff_norm (norm_nonneg _) hnL0))
      (norm_nonneg _) hBb0)).trans_eq (by ring)
  have hterm3 : ‖roughIntegralControlled huv X Λ hΛ hα (W.mapCLM L)‖ ≤ (1 / 2) * ‖W‖ := by
    have hp0 : (W.mapCLM L).path (controlledBasepoint huv) = 0 := by
      rw [ControlledPath.mapCLM_path]; dsimp only
      rw [hW_def, hDaff_def, ControlledPath.path_sub, Pi.sub_apply, hD.path_basepoint,
        roughTaylorControlledPath_path_basepoint, sub_self, map_zero]
    have hd0 : (W.mapCLM L).deriv (controlledBasepoint huv) = 0 := by
      rw [ControlledPath.mapCLM_deriv]; dsimp only
      rw [hW_def, hDaff_def, ControlledPath.deriv_sub, Pi.sub_apply, hD.deriv_basepoint,
        roughTaylorControlledPath_deriv, sub_self, ContinuousLinearMap.comp_zero]
    have h1 := (norm_roughIntegralControlled_le_of_basepoint_zero huv X Λ hΛ hα _ hp0 hd0).trans
      (mul_le_mul_of_nonneg_left ((W.norm_mapCLM_le L).trans (mul_le_mul_of_nonneg_right hnL
        (norm_nonneg W))) (mul_nonneg (zero_le_one.trans
          (one_le_shortRoughIntegralConst hα X Λ)) (Real.rpow_nonneg (sub_nonneg.mpr huv) _)))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCs_le hnL0)
      (Real.rpow_nonneg (sub_nonneg.mpr huv) (α : ℝ))
    rw [← hM₁_def] at h2
    nlinarith [mul_le_mul_of_nonneg_right hshort (norm_nonneg W), norm_nonneg W]
  have hW_tri : ‖W‖ ≤ (1 + (1 + nL) + Bball * nL * (1 + nL)) * nd₀ + (1 / 2) * ‖W‖ := by
    have h1 : ‖ControlledPath.const huv X.val.1 d₀ - Daff‖ ≤ (1 + (1 + nL)) * nd₀ := by
      linarith [norm_sub_le (ControlledPath.const huv X.val.1 d₀) Daff]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 hterm2)) hterm3)
    rw [← hW_eq] at htri; linarith
  have hD_norm : ‖D‖ ≤ Cstep * nd₀ := by
    have : ‖D‖ ≤ ‖Daff‖ + ‖W‖ := by
      rw [← add_sub_cancel Daff D, ← hW_def]; exact norm_add_le Daff W
    have hexp : Cstep * nd₀ = (1 + nL) * nd₀ +
        2 * ((1 + (1 + nL) + Bball * nL * (1 + nL)) * nd₀) := by rw [hCs_def]; ring
    linarith
  refine ⟨hD_norm, fun t ↦ ?_⟩
  have hinc :=
    (mul_le_mul_of_nonneg_left hrpow1 (norm_nonneg D.derivIncrement)).trans_eq (mul_one _)
  have hrem := (mul_le_mul_of_nonneg_left hrpow1 (norm_nonneg D.remainder)).trans_eq (mul_one _)
  have hmid : ((‖D.deriv (controlledBasepoint huv)‖ + ‖D.derivIncrement‖ * (v - u) ^ (α : ℝ)) *
      ‖X.val.1‖ + ‖D.remainder‖ * (v - u) ^ (α : ℝ)) * (v - u) ^ (α : ℝ) ≤
      (‖D.deriv (controlledBasepoint huv)‖ + ‖D.derivIncrement‖) * R + ‖D.remainder‖ := by
    have h1 := mul_le_mul
      (add_le_add (le_rfl : ‖D.deriv (controlledBasepoint huv)‖ ≤ _) hinc)
      hX1 (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact ((mul_le_mul_of_nonneg_left hrpow1 (by positivity)).trans_eq (mul_one _)).trans
      (add_le_add h1 hrem)
  have hp2 : ‖D.path t‖ ≤ ‖D.path (controlledBasepoint huv)‖ +
      ((‖D.deriv (controlledBasepoint huv)‖ + ‖D.derivIncrement‖) * R + ‖D.remainder‖) :=
    (D.norm_path_apply_le t).trans (add_le_add le_rfl hmid)
  obtain ⟨n0, hn0, hn0_def⟩ : ∃ c ≥ 0, c = ‖D.path (controlledBasepoint huv)‖ :=
    ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨n1, hn1, hn1_def⟩ : ∃ c ≥ 0, c = ‖D.deriv (controlledBasepoint huv)‖ :=
    ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨n2, hn2, hn2_def⟩ : ∃ c ≥ 0, c = ‖D.derivIncrement‖ :=
    ⟨‖D.derivIncrement‖,
      by let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
         exact norm_nonneg _, rfl⟩
  obtain ⟨n3, hn3, hn3_def⟩ : ∃ c ≥ 0, c = ‖D.remainder‖ := ⟨_, norm_nonneg _, rfl⟩
  have hDn : n0 + n1 + n2 + n3 ≤ Cstep * nd₀ := by
    rw [hn0_def, hn1_def, hn2_def, hn3_def, ← D.norm_def]; exact hD_norm
  rw [← hn0_def, ← hn1_def, ← hn2_def, ← hn3_def] at hp2
  have hexp : (1 + R) * (n0 + n1 + n2 + n3) =
      n0 + ((n1 + n2) * R + n3) + (n1 + n2 + R * n0 + R * n3) := by ring
  have hle_rhs : (1 + R) * (n0 + n1 + n2 + n3) ≤ (1 + R) * Cstep * nd₀ :=
    (mul_le_mul_of_nonneg_left hDn (show 0 ≤ 1 + R by linarith)).trans_eq (mul_assoc _ _ _).symm
  linarith [mul_nonneg hR hn0, mul_nonneg hR hn3]

private lemma exists_short_step_bounds [CompleteSpace E] (hα : (1 / 3 : ℝ) < (α : ℝ))
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (x y : V), Λ Φ (B x y) = Φ x y)
    (L : E →L[ℝ] (V →L[ℝ] E)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∃ Cstep ≥ 1, ∃ Astep ≥ 1, ∃ Bstep ≥ 0,
      (∀ {u v : ℝ} (huv : u ≤ v), v - u ≤ 1 → M * (v - u) ^ (α : ℝ) ≤ 1 / 2 →
        ∀ (X : HolderRoughPath B α (Set.Icc u v)), ‖X.val.1‖ ≤ R → ‖X.val.2‖ ≤ R →
        ∀ {d₀ : E} {D : ControlledPath α u v huv X.val.1 E}, IsLinearRDESolution huv X Λ L d₀ D →
          ‖D‖ ≤ Cstep * ‖d₀‖ ∧ ∀ t : Set.Icc u v, ‖D.path t‖ ≤ (1 + R) * Cstep * ‖d₀‖) ∧
      (∀ {u v : ℝ} (huv : u ≤ v), v - u ≤ 1 → M * (v - u) ^ (α : ℝ) ≤ 1 / 2 →
        ∀ (X X' : HolderRoughPath B α (Set.Icc u v)),
          ‖X.val.1‖ ≤ R → ‖X.val.2‖ ≤ R → ‖X'.val.1‖ ≤ R → ‖X'.val.2‖ ≤ R →
        ∀ {yu yu' : E} {Y : ControlledPath α u v huv X.val.1 E}
          {Y' : ControlledPath α u v huv X'.val.1 E},
          IsLinearRDESolution huv X Λ L yu Y → IsLinearRDESolution huv X' Λ L yu' Y' →
          ∀ q : Set.Icc u v, ‖Y.path q - Y'.path q‖ ≤ Astep * ‖yu - yu'‖ +
            Bstep * ‖yu'‖ * (‖X.val.1 - X'.val.1‖ + ‖X.val.2 - X'.val.2‖)) := by
  obtain ⟨M₁, hM₁0, Cstep, hCs1, hsingle⟩ := exists_short_step_single_bound (B := B) hα Λ hΛ L hR
  have hCs0 : 0 ≤ Cstep := zero_le_one.trans hCs1
  obtain ⟨nΛ, hnΛ0, hnΛ_def⟩ : ∃ c ≥ 0, c = ‖Λ‖ := ⟨_, norm_nonneg Λ, rfl⟩
  obtain ⟨nL, hnL0, hnL_def⟩ : ∃ c ≥ 0, c = ‖L‖ := ⟨_, norm_nonneg L, rfl⟩
  have hnΛ : ‖Λ‖ ≤ nΛ := hnΛ_def.symm.le; have hnL : ‖L‖ ≤ nL := hnL_def.symm.le
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  obtain ⟨Csew, hCsew, hCsew_def⟩ : ∃ c ≥ 0, c = 1 / (1 - (2 : ℝ) ^ (1 - 3 * (α : ℝ))) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Cpath, hCp0, hCp_def⟩ : ∃ c ≥ 0, c = (1 + R) * Cstep := ⟨_, by positivity, rfl⟩
  obtain ⟨CD1_0, hCD0, hCD0_def⟩ : ∃ c ≥ 0, c = nL * nL * R * (1 + nL * R) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨CD1_err, hCDe, hCDe_def⟩ : ∃ c ≥ 0, c = nL * (nL * R * nL + nL * Cpath) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨CD1_rem, hCDr, hCDr_def⟩ : ∃ c ≥ 0, c = nL * (nL * R + 1) := ⟨_, by positivity, rfl⟩
  obtain ⟨K₀, hK₀0, hK₀_def⟩ :
      ∃ c ≥ 0, c = Csew * nΛ * nL * R * CD1_0 + nΛ * nL ^ 2 * R * (1 + nL * R) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Kerr, hKe0, hKe_def⟩ : ∃ c ≥ 0,
      c = Csew * (nL * Cstep + nΛ * nL * R * CD1_err + nΛ * nL * Cstep) +
        nΛ * nL ^ 2 * R * nL + nΛ * nL ^ 2 * Cpath := ⟨_, by positivity, rfl⟩
  obtain ⟨M₂, hM₂0, hM₂_def⟩ :
      ∃ c ≥ 0, c = Csew * (nL * R + nΛ * nL * R * CD1_rem) + nΛ * nL ^ 2 * R :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Astep, hAs1, hAs_def⟩ : ∃ c ≥ 1, c = (1 + nL * R) + 2 * K₀ :=
    ⟨_, by have h0 : 0 ≤ nL * R + 2 * K₀ := by positivity
           linarith, rfl⟩
  obtain ⟨Bstep, hBs0, hBs_def⟩ : ∃ c ≥ 0, c = nL + 2 * Kerr := ⟨_, by positivity, rfl⟩
  refine ⟨max M₁ M₂, by positivity, Cstep, hCs1, Astep, hAs1, Bstep, hBs0,
    fun huv hvu1 hM ↦ hsingle huv hvu1
      ((mul_le_mul_of_nonneg_right (le_max_left M₁ M₂)
        (Real.rpow_nonneg (sub_nonneg.mpr huv) _)).trans hM), ?_⟩
  intro u v huv hvu1 hM X X' hX1 hX2 hX'1 hX'2 yu yu' Y Y' hY hY'
  have hshort1 : M₁ * (v - u) ^ (α : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂)
      (Real.rpow_nonneg (sub_nonneg.mpr huv) _)).trans hM
  have hshort2 : M₂ * (v - u) ^ (α : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂)
      (Real.rpow_nonneg (sub_nonneg.mpr huv) _)).trans hM
  obtain ⟨hY'_norm, hY'_path⟩ := hsingle huv hvu1 hshort1 X' hX'1 hX'2 hY'
  obtain ⟨nyu', hnyu'0, hnyu'_def⟩ : ∃ c ≥ 0, c = ‖yu'‖ := ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨ndyu, hndyu0, hndyu_def⟩ : ∃ c ≥ 0, c = ‖yu - yu'‖ := ⟨_, norm_nonneg _, rfl⟩
  have hY'_cp : ∀ p : Set.Icc u v, ‖Y'.path p‖ ≤ Cpath * nyu' := fun p ↦ by
    rw [hCp_def, hnyu'_def]; exact hY'_path p
  let t₀ := controlledBasepoint huv; let h : ℝ := v - u; have hh_nn : 0 ≤ h := sub_nonneg.mpr huv
  have hrpow1 : h ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hh_nn hvu1 α.coe_nonneg
  have hY'_inc : ‖Y'.derivIncrement‖ ≤ Cstep * nyu' := by
    rw [hnyu'_def]; have := Y'.norm_def
    linarith [norm_nonneg (Y'.path t₀), norm_nonneg (Y'.deriv t₀), norm_nonneg Y'.remainder]
  have hY'_rem : ‖Y'.remainder‖ ≤ Cstep * nyu' := by
    rw [hnyu'_def]; have := Y'.norm_def
    linarith [norm_nonneg (Y'.path t₀), norm_nonneg (Y'.deriv t₀), norm_nonneg Y'.derivIncrement]
  obtain ⟨Δ, hΔ_def⟩ : ∃ z : Set.Icc u v → E, z = fun t ↦ Y.path t - Y'.path t := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁_def⟩ : ∃ z, z = Y.derivIncrement - Y'.derivIncrement := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂_def⟩ : ∃ z, z = Y.remainder - Y'.remainder := ⟨_, rfl⟩
  obtain ⟨nD₁, hnD₁, hnD₁_def⟩ : ∃ c ≥ 0, c = ‖D₁‖ :=
    ⟨‖D₁‖, by let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
              exact norm_nonneg D₁, rfl⟩
  obtain ⟨nD₂, hnD₂, hnD₂_def⟩ : ∃ c ≥ 0, c = ‖D₂‖ := ⟨‖D₂‖, norm_nonneg D₂, rfl⟩
  obtain ⟨ε₁, hε1_nn, hε₁_def⟩ : ∃ c ≥ 0, c = ‖X.val.1 - X'.val.1‖ := ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨ε₂, hε2_nn, hε₂_def⟩ : ∃ c ≥ 0, c = ‖X.val.2 - X'.val.2‖ := ⟨_, norm_nonneg _, rfl⟩
  have hD₁_le : ∀ s r : Set.Icc u v, ‖D₁ (s, r)‖ ≤ nD₁ * dist s r ^ (α : ℝ) :=
    fun s r ↦ hnD₁_def ▸ D₁.norm_apply_le s r
  have hD₂_le : ∀ s r : Set.Icc u v, ‖D₂ (s, r)‖ ≤ nD₂ * dist s r ^ ((2 * α : ℝ≥0) : ℝ) :=
    fun s r ↦ hnD₂_def ▸ D₂.norm_apply_le s r
  have hΔ_t0 : Δ t₀ = yu - yu' := by
    rw [hΔ_def]; dsimp only; rw [hY.path_basepoint, hY'.path_basepoint]
  have hΔ_inc : ∀ p q : Set.Icc u v, Δ q - Δ p =
      L (Δ p) (X.val.1 (p, q)) + L (Y'.path p) ((X.val.1 - X'.val.1) (p, q)) + D₂ (p, q) :=
          fun p q ↦ by
    have hrY : Y.remainder (p, q) = Y.path q - Y.path p - L (Y.path p) (X.val.1 (p, q)) := by
      rw [ControlledPath.remainder_apply, hY.deriv_apply p]
    have hrY' : Y'.remainder (p, q) = Y'.path q - Y'.path p - L (Y'.path p) (X'.val.1 (p, q)) := by
      rw [ControlledPath.remainder_apply, hY'.deriv_apply p]
    rw [hΔ_def, hD₂_def, TwoParamHolderSpace.sub_apply, TwoParamHolderSpace.sub_apply]
    dsimp only; rw [hrY, hrY', map_sub (L (Y'.path p)), map_sub L, sub_apply]; abel
  have hd_le_h : ∀ p q : Set.Icc u v, dist p q ≤ h := fun p q ↦
    (Subtype.dist_eq p q).trans_le ((Metric.dist_le_diam_of_mem (Metric.isBounded_Icc u v)
      p.property q.property).trans_eq (Real.diam_Icc huv))
  have hrpow2_le : ∀ p q : Set.Icc u v,
      dist p q ^ ((2 * α : ℝ≥0) : ℝ) ≤ h ^ (α : ℝ) * dist p q ^ (α : ℝ) := fun p q ↦ by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_comm (2 : ℝ), Real.rpow_mul dist_nonneg,
      Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg (hd_le_h p q) α.coe_nonneg)
      (Real.rpow_nonneg dist_nonneg _)
  have hΔ_sup : ∀ q : Set.Icc u v, ‖Δ q‖ ≤
      (1 + nL * R) * ndyu + nL * nyu' * ε₁ + h ^ (α : ℝ) * nD₂ := fun q ↦ by
    have hd1 : dist t₀ q ^ (α : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow dist_nonneg (hd_le_h t₀ q) α.coe_nonneg).trans hrpow1
    have hd2 : dist t₀ q ^ ((2 * α : ℝ≥0) : ℝ) ≤ h ^ (α : ℝ) :=
      (hrpow2_le t₀ q).trans ((mul_le_mul_of_nonneg_left hd1 (Real.rpow_nonneg hh_nn _)).trans_eq
        (mul_one _))
    have hnt0 : ‖Δ t₀‖ = ndyu := (congrArg norm hΔ_t0).trans hndyu_def.symm
    have hnyt0 : ‖Y'.path t₀‖ = nyu' := (congrArg norm hY'.path_basepoint).trans hnyu'_def.symm
    have hb1 : ‖L (Δ t₀) (X.val.1 (t₀, q))‖ ≤ nL * R * ndyu :=
      (norm_clm2_bound L hnL hnt0.le ((X.val.1.norm_apply_le t₀ q).trans
        ((mul_le_mul hX1 hd1 (Real.rpow_nonneg dist_nonneg _) hR).trans_eq (mul_one R)))).trans_eq
        (by ring)
    have hb2 : ‖L (Y'.path t₀) ((X.val.1 - X'.val.1) (t₀, q))‖ ≤ nL * nyu' * ε₁ :=
      (norm_clm2_bound L hnL hnyt0.le
        (((X.val.1 - X'.val.1).norm_apply_le t₀ q).trans ((mul_le_mul hε₁_def.symm.le hd1
          (Real.rpow_nonneg dist_nonneg _) hε1_nn).trans_eq (mul_one ε₁)))).trans_eq (by ring)
    have hb3 : ‖D₂ (t₀, q)‖ ≤ h ^ (α : ℝ) * nD₂ :=
      (hD₂_le t₀ q).trans ((mul_le_mul_of_nonneg_left hd2 hnD₂).trans_eq (mul_comm _ _))
    have hinc0 : ‖Δ q - Δ t₀‖ ≤ nL * R * ndyu + nL * nyu' * ε₁ + h ^ (α : ℝ) * nD₂ := by
      rw [hΔ_inc t₀ q]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hb1 hb2)) hb3)
    have htri : ‖Δ q‖ ≤ ‖Δ t₀‖ + ‖Δ q - Δ t₀‖ :=
      (congrArg norm (add_sub_cancel (Δ t₀) (Δ q))).symm.le.trans (norm_add_le _ _)
    have hexp : (1 + nL * R) * ndyu = ndyu + nL * R * ndyu := by ring
    linarith
  have hD1_bound : nD₁ ≤ CD1_0 * ndyu + CD1_err * nyu' * ε₁ + CD1_rem * nD₂ := by
    obtain ⟨C₁, hC₁0, hC₁_def⟩ :
        ∃ c ≥ 0, c = CD1_0 * ndyu + CD1_err * nyu' * ε₁ + CD1_rem * nD₂ :=
      ⟨_, by positivity, rfl⟩
    rw [← hC₁_def, hnD₁_def]
    exact TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ⟨C₁, hC₁0⟩) fun p q ↦ by
      obtain ⟨dpq, _, hdpq_def⟩ : ∃ c ≥ 0, c = dist p q ^ (α : ℝ) :=
        ⟨_, Real.rpow_nonneg dist_nonneg _, rfl⟩
      change ‖D₁ (p, q)‖ ≤ C₁ * dist p q ^ (α : ℝ); rw [← hdpq_def]
      have hD1_pq : D₁ (p, q) = L (Δ q - Δ p) := by
        rw [hD₁_def, TwoParamHolderSpace.sub_apply, ControlledPath.derivIncrement_apply,
          ControlledPath.derivIncrement_apply, hY.deriv_apply, hY.deriv_apply,
          hY'.deriv_apply, hY'.deriv_apply, hΔ_def]
        dsimp only; rw [map_sub, map_sub, map_sub]; abel
      have hΔp_le : ‖Δ p‖ ≤ (1 + nL * R) * ndyu + nL * nyu' * ε₁ + nD₂ :=
        (hΔ_sup p).trans (by linarith [mul_le_mul_of_nonneg_right hrpow1 hnD₂])
      have hb1 := (norm_clm2_bound L hnL hΔp_le (((X.val.1.norm_apply_le p q).trans
        (mul_le_mul_of_nonneg_right hX1 (Real.rpow_nonneg dist_nonneg _))).trans_eq
        (by rw [← hdpq_def]))).trans_eq
        (show _ = nL * R * ((1 + nL * R) * ndyu + nL * nyu' * ε₁ + nD₂) * dpq by ring)
      have hb2 := (norm_clm2_bound L hnL (hY'_cp p)
        (((X.val.1 - X'.val.1).norm_apply_le p q).trans
          ((mul_le_mul_of_nonneg_right hε₁_def.symm.le
            (Real.rpow_nonneg dist_nonneg _)).trans_eq (by rw [← hdpq_def])))).trans_eq
        (show _ = nL * Cpath * nyu' * ε₁ * dpq by ring)
      have hb3 : ‖D₂ (p, q)‖ ≤ nD₂ * dpq :=
        (hD₂_le p q).trans (mul_le_mul_of_nonneg_left ((hrpow2_le p q).trans
          (((mul_le_mul_of_nonneg_right hrpow1 (Real.rpow_nonneg dist_nonneg _)).trans_eq
            (one_mul _)).trans_eq hdpq_def.symm)) hnD₂)
      have hΔ_pq : ‖Δ q - Δ p‖ ≤ (nL * R * ((1 + nL * R) * ndyu + nL * nyu' * ε₁ + nD₂) +
          nL * Cpath * nyu' * ε₁ + nD₂) * dpq := by
        rw [hΔ_inc p q]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hb1 hb2)) hb3)).trans_eq (by ring)
      rw [hD1_pq]
      exact ((L.le_opNorm _).trans (mul_le_mul hnL hΔ_pq (norm_nonneg _) hnL0)).trans_eq
        (by rw [hC₁_def, hCD0_def, hCDe_def, hCDr_def]; ring)
  obtain ⟨WY, hWY_def⟩ : ∃ z, z = Y.mapCLM L := ⟨_, rfl⟩
  obtain ⟨WY', hWY'_def⟩ : ∃ z, z = Y'.mapCLM L := ⟨_, rfl⟩
  obtain ⟨Ξ, hΞ_def⟩ : ∃ z, z = roughGerm huv X Λ WY := ⟨_, rfl⟩
  obtain ⟨Ξ', hΞ'_def⟩ : ∃ z, z = roughGerm huv X' Λ WY' := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁0, hA₁_def⟩ : ∃ c ≥ 0, c = nL * R * nD₂ + nL * Cstep * nyu' * ε₁ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨A₂, hA₂0, hA₂_def⟩ : ∃ c ≥ 0, c = nΛ * nL * R * nD₁ + nΛ * nL * Cstep * nyu' * ε₂ :=
    ⟨_, by positivity, rfl⟩
  have hsew_diff : ∀ p q : Set.Icc u v,
      ‖sewingMap (Ξ - Ξ') ((p : ℝ), (q : ℝ)) - (Ξ - Ξ') ((p : ℝ), (q : ℝ))‖ ≤
        Csew * (A₁ + A₂) * h ^ (α : ℝ) * dist p q ^ ((2 * α : ℝ≥0) : ℝ) := fun p q ↦ by
    rw [hCsew_def]
    refine norm_sewingMap_sub_le_of_unordered_coboundary huv hα hA₁0 hA₂0
      (fun t _ ↦ by rw [Pi.sub_apply, hΞ_def, hΞ'_def, roughGerm_diag, roughGerm_diag, sub_zero])
      (fun s r t ↦ ?_) p q
    obtain ⟨P, hP0, hP_def⟩ : ∃ c ≥ 0, c = dist s r ^ ((2 * α : ℝ≥0) : ℝ) * dist r t ^ (α : ℝ) :=
      ⟨_, by positivity, rfl⟩
    obtain ⟨Q, hQ0, hQ_def⟩ : ∃ c ≥ 0, c = dist s r ^ (α : ℝ) * dist r t ^ ((2 * α : ℝ≥0) : ℝ) :=
      ⟨_, by positivity, rfl⟩
    rw [← hP_def, ← hQ_def]
    have hc1 : germCoboundary Ξ ((s : ℝ), (r : ℝ), (t : ℝ)) =
        -L (Y.remainder (s, r)) (X.val.1 (r, t)) -
          Λ (L.comp (Y.derivIncrement (s, r))) (X.val.2 (r, t)) := by
      rw [hΞ_def, hWY_def]
      exact (germCoboundary_roughGerm_coe X Λ hΛ (Y.mapCLM L) s r t).trans (congrArg₂ (· - ·)
        (congrArg (fun f : V →L[ℝ] E ↦ -f (X.val.1 (r, t))) (Y.remainder_mapCLM_apply L (s, r)))
        (congrArg (fun ψ ↦ Λ ψ (X.val.2 (r, t)))
          (by ext v; simp [ControlledPath.derivIncrement_apply])))
    have hc2 : germCoboundary Ξ' ((s : ℝ), (r : ℝ), (t : ℝ)) =
        -L (Y'.remainder (s, r)) (X'.val.1 (r, t)) -
          Λ (L.comp (Y'.derivIncrement (s, r))) (X'.val.2 (r, t)) := by
      rw [hΞ'_def, hWY'_def]
      exact (germCoboundary_roughGerm_coe X' Λ hΛ (Y'.mapCLM L) s r t).trans (congrArg₂ (· - ·)
        (congrArg (fun f : V →L[ℝ] E ↦ -f (X'.val.1 (r, t))) (Y'.remainder_mapCLM_apply L (s, r)))
        (congrArg (fun ψ ↦ Λ ψ (X'.val.2 (r, t)))
          (by ext v; simp [ControlledPath.derivIncrement_apply])))
    have hsplit_c : germCoboundary (Ξ - Ξ') ((s : ℝ), (r : ℝ), (t : ℝ)) =
        -(L (D₂ (s, r)) (X.val.1 (r, t)) + L (Y'.remainder (s, r)) ((X.val.1 - X'.val.1) (r, t))) -
        (Λ (L.comp (D₁ (s, r))) (X.val.2 (r, t)) +
          Λ (L.comp (Y'.derivIncrement (s, r))) ((X.val.2 - X'.val.2) (r, t))) := by
      rw [hD₂_def, hD₁_def, TwoParamHolderSpace.sub_apply, TwoParamHolderSpace.sub_apply,
        TwoParamHolderSpace.sub_apply, TwoParamHolderSpace.sub_apply]
      exact (congrFun (germCoboundary_sub Ξ Ξ') ((s : ℝ), (r : ℝ), (t : ℝ))).trans
        ((congrArg₂ (· - ·) hc1 hc2).trans (coboundary_bilinear_diff Λ L
          (Y.remainder (s, r)) (Y'.remainder (s, r)) (X.val.1 (r, t)) (X'.val.1 (r, t))
          (Y.derivIncrement (s, r)) (Y'.derivIncrement (s, r)) (X.val.2 (r, t)) (X'.val.2 (r, t))))
    have ht1 := ((norm_clm2_bound L hnL (hD₂_le s r) ((X.val.1.norm_apply_le r t).trans
      (mul_le_mul_of_nonneg_right hX1 (Real.rpow_nonneg dist_nonneg _)))).trans_eq
      (show _ = (nL * R * nD₂) * P by rw [hP_def]; ring))
    have ht2 := ((norm_clm2_bound L hnL ((Y'.remainder.norm_apply_le s r).trans
      (mul_le_mul_of_nonneg_right hY'_rem (Real.rpow_nonneg dist_nonneg _)))
      (((X.val.1 - X'.val.1).norm_apply_le r t).trans (mul_le_mul_of_nonneg_right hε₁_def.symm.le
        (Real.rpow_nonneg dist_nonneg _)))).trans_eq
      (show _ = (nL * Cstep * nyu' * ε₁) * P by rw [hP_def]; ring))
    have ht3 := ((norm_contraction_comp_bound Λ L hnΛ hnL (hD₁_le s r)
      ((X.val.2.norm_apply_le r t).trans (mul_le_mul_of_nonneg_right hX2
        (Real.rpow_nonneg dist_nonneg _)))).trans_eq
      (show _ = (nΛ * nL * R * nD₁) * Q by rw [hQ_def]; ring))
    have ht4 := ((norm_contraction_comp_bound Λ L hnΛ hnL
      ((Y'.derivIncrement.norm_apply_le s r).trans
        (mul_le_mul_of_nonneg_right hY'_inc (Real.rpow_nonneg dist_nonneg _)))
      (((X.val.2 - X'.val.2).norm_apply_le r t).trans (mul_le_mul_of_nonneg_right hε₂_def.symm.le
        (Real.rpow_nonneg dist_nonneg _)))).trans_eq
      (show _ = (nΛ * nL * Cstep * nyu' * ε₂) * Q by rw [hQ_def]; ring))
    rw [hsplit_c, sub_eq_add_neg]
    exact (((norm_add_le _ _).trans_eq (by rw [norm_neg, norm_neg])).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2))
        ((norm_add_le _ _).trans (add_le_add ht3 ht4)))).trans_eq
      (by rw [hA₁_def, hA₂_def]; ring)
  have hD2_pre : nD₂ ≤ K₀ * ndyu + Kerr * nyu' * (ε₁ + ε₂) + M₂ * h ^ (α : ℝ) * nD₂ := by
    obtain ⟨C₂, hC₂0, hC₂_def⟩ :
        ∃ c ≥ 0, c = K₀ * ndyu + Kerr * nyu' * (ε₁ + ε₂) + M₂ * h ^ (α : ℝ) * nD₂ :=
      ⟨_, by positivity, rfl⟩
    rw [← hC₂_def, hnD₂_def]
    refine TwoParamHolderSpace.norm_le_of_twoParamHolderWith (C := ⟨C₂, hC₂0⟩) fun p q ↦ ?_
    obtain ⟨dpq2, _, hdpq2_def⟩ : ∃ c ≥ 0, c = dist p q ^ ((2 * α : ℝ≥0) : ℝ) :=
      ⟨_, Real.rpow_nonneg dist_nonneg _, rfl⟩
    obtain ⟨ha, hha0, hha_def⟩ : ∃ c ≥ 0, c = h ^ (α : ℝ) :=
      ⟨_, Real.rpow_nonneg hh_nn _, rfl⟩
    change ‖D₂ (p, q)‖ ≤ C₂ * dist p q ^ ((2 * α : ℝ≥0) : ℝ); rw [← hdpq2_def]
    have hsew_sub : sewingMap Ξ ((p : ℝ), (q : ℝ)) - sewingMap Ξ' ((p : ℝ), (q : ℝ)) =
        sewingMap (Ξ - Ξ') ((p : ℝ), (q : ℝ)) := by
      rw [hΞ_def, hΞ'_def]
      exact (sewingMap_sub (isControlOn_timeControl (Set.Icc u v))
        continuous_timeControl.continuousOn (by linarith : (1 : ℝ) < 3 * (α : ℝ))
        (roughCoboundaryConst_nonneg X Λ WY) (roughCoboundaryConst_nonneg X' Λ WY')
        (fun _ _ _ hs hr ht hsr hrt ↦ by
          rw [timeControl_of_le (hsr.trans hrt)]
          exact norm_germCoboundary_roughGerm_le X Λ hΛ WY hs hr ht hsr hrt)
        (fun _ _ _ hs hr ht hsr hrt ↦ by
          rw [timeControl_of_le (hsr.trans hrt)]
          exact norm_germCoboundary_roughGerm_le X' Λ hΛ WY' hs hr ht hsr hrt) p.property
              q.property).symm
    have hD2_pq : D₂ (p, q) =
        (sewingMap (Ξ - Ξ') ((p : ℝ), (q : ℝ)) - (Ξ - Ξ') ((p : ℝ), (q : ℝ))) +
        (Λ (L.comp (L (Δ p))) (X.val.2 (p, q)) +
          Λ (L.comp (L (Y'.path p))) ((X.val.2 - X'.val.2) (p, q))) := by
      have hYr : Y.remainder (p, q) =
          sewingMap Ξ ((p : ℝ), (q : ℝ)) - L (Y.path p) (X.val.1 (p, q)) := by
        rw [ControlledPath.remainder_apply, hY.path_sub_eq_roughIntegral hΛ hα p q,
          hY.deriv_apply p, roughIntegral_apply, ← hWY_def, ← hΞ_def]
      have hY'r : Y'.remainder (p, q) =
          sewingMap Ξ' ((p : ℝ), (q : ℝ)) - L (Y'.path p) (X'.val.1 (p, q)) := by
        rw [ControlledPath.remainder_apply, hY'.path_sub_eq_roughIntegral hΛ hα p q,
          hY'.deriv_apply p, roughIntegral_apply, ← hWY'_def, ← hΞ'_def]
      have hΞp : Ξ ((p : ℝ), (q : ℝ)) =
          L (Y.path p) (X.val.1 (p, q)) + Λ (L.comp (L (Y.path p))) (X.val.2 (p, q)) := by
        rw [hΞ_def, hWY_def]
        exact (roughGerm_coe huv X Λ (Y.mapCLM L) p q).trans (by
          change L (Y.path p) (X.val.1 (p, q)) + Λ (L.comp (Y.deriv p)) (X.val.2 (p, q)) = _
          rw [hY.deriv_apply p])
      have hΞ'p : Ξ' ((p : ℝ), (q : ℝ)) =
          L (Y'.path p) (X'.val.1 (p, q)) + Λ (L.comp (L (Y'.path p))) (X'.val.2 (p, q)) := by
        rw [hΞ'_def, hWY'_def]
        exact (roughGerm_coe huv X' Λ (Y'.mapCLM L) p q).trans (by
          change L (Y'.path p) (X'.val.1 (p, q)) + Λ (L.comp (Y'.deriv p)) (X'.val.2 (p, q)) = _
          rw [hY'.deriv_apply p])
      rw [hD₂_def, TwoParamHolderSpace.sub_apply, TwoParamHolderSpace.sub_apply, hΔ_def]
      dsimp only
      rw [hYr, hY'r, ← hsew_sub, Pi.sub_apply, hΞp, hΞ'p,
        map_sub L (Y.path p) (Y'.path p), ContinuousLinearMap.comp_sub, map_sub Λ, sub_apply,
        map_sub (Λ (L.comp (L (Y'.path p))))]; abel
    have hA_le : A₁ + A₂ ≤ (nΛ * nL * R * CD1_0) * ndyu +
        (nL * Cstep + nΛ * nL * R * CD1_err + nΛ * nL * Cstep) * nyu' * (ε₁ + ε₂) +
        (nL * R + nΛ * nL * R * CD1_rem) * nD₂ := by
      have h1 := mul_le_mul_of_nonneg_left hD1_bound (by positivity : 0 ≤ nΛ * nL * R)
      have h2 : 0 ≤ (nL * Cstep + nΛ * nL * R * CD1_err) * nyu' * ε₂ := by positivity
      have h3 : 0 ≤ (nΛ * nL * Cstep) * nyu' * ε₁ := by positivity
      have hexp : (nL * Cstep + nΛ * nL * R * CD1_err + nΛ * nL * Cstep) * nyu' * (ε₁ + ε₂) =
          nL * Cstep * nyu' * ε₁ + nΛ * nL * R * (CD1_err * nyu' * ε₁) +
          (nL * Cstep + nΛ * nL * R * CD1_err) * nyu' * ε₂ +
          (nΛ * nL * Cstep) * nyu' * ε₁ + nΛ * nL * Cstep * nyu' * ε₂ := by ring
      have hexp2 : (nΛ * nL * R) * (CD1_0 * ndyu + CD1_err * nyu' * ε₁ +
          CD1_rem * nD₂) = (nΛ * nL * R * CD1_0) * ndyu +
          nΛ * nL * R * (CD1_err * nyu' * ε₁) + nΛ * nL * R * CD1_rem * nD₂ := by ring
      have hexp3 : (nL * R + nΛ * nL * R * CD1_rem) * nD₂ =
          nL * R * nD₂ + nΛ * nL * R * CD1_rem * nD₂ := by ring
      rw [hA₁_def, hA₂_def]; linarith
    have hb_sew : ‖sewingMap (Ξ - Ξ') ((p : ℝ), (q : ℝ)) - (Ξ - Ξ') ((p : ℝ), (q : ℝ))‖ ≤
        (Csew * nΛ * nL * R * CD1_0 * ndyu +
          Csew * (nL * Cstep + nΛ * nL * R * CD1_err + nΛ * nL * Cstep) * nyu' * (ε₁ + ε₂) +
          Csew * (nL * R + nΛ * nL * R * CD1_rem) * ha * nD₂) * dpq2 := by
      have hsd := hsew_diff p q; rw [← hha_def, ← hdpq2_def] at hsd
      refine hsd.trans (mul_le_mul_of_nonneg_right ?_ (by
        linarith [Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) ((2 * α : ℝ≥0) : ℝ),
          hdpq2_def]))
      obtain ⟨S0, hS0, hS0_def⟩ : ∃ c ≥ 0,
          c = Csew * nΛ * nL * R * CD1_0 * ndyu +
            Csew * (nL * Cstep + nΛ * nL * R * CD1_err + nΛ * nL * Cstep) *
              nyu' * (ε₁ + ε₂) := ⟨_, by positivity, rfl⟩
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le hCsew) hha0
      have hha1 : ha ≤ 1 := by rw [hha_def]; exact hrpow1
      have hle1 : S0 * ha ≤ S0 := (mul_le_mul_of_nonneg_left hha1 hS0).trans_eq (mul_one _)
      have hexp : Csew * ((nΛ * nL * R * CD1_0) * ndyu +
          (nL * Cstep + nΛ * nL * R * CD1_err + nΛ * nL * Cstep) * nyu' * (ε₁ + ε₂) +
          (nL * R + nΛ * nL * R * CD1_rem) * nD₂) * ha =
          S0 * ha + Csew * (nL * R + nΛ * nL * R * CD1_rem) * ha * nD₂ := by
        rw [hS0_def]; ring
      rw [← hS0_def]; linarith
    have hΔp' : ‖Δ p‖ ≤ (1 + nL * R) * ndyu + nL * nyu' * (ε₁ + ε₂) + ha * nD₂ := by
      rw [hha_def]
      exact (hΔ_sup p).trans (by
        have : nL * nyu' * (ε₁ + ε₂) = nL * nyu' * ε₁ + nL * nyu' * ε₂ := by ring
        linarith [show 0 ≤ nL * nyu' * ε₂ by positivity])
    have hb_ll1 := (norm_contraction_comp2_bound Λ L hnΛ hnL hΔp'
      (((X.val.2.norm_apply_le p q).trans (mul_le_mul_of_nonneg_right hX2
        (Real.rpow_nonneg dist_nonneg _))).trans_eq (by rw [← hdpq2_def]))).trans_eq
      (show _ = nΛ * nL ^ 2 * R * ((1 + nL * R) * ndyu + nL * nyu' * (ε₁ + ε₂) +
        ha * nD₂) * dpq2 by ring)
    have hb_ll2 := (norm_contraction_comp2_bound Λ L hnΛ hnL (hY'_cp p)
      ((((X.val.2 - X'.val.2).norm_apply_le p q).trans (mul_le_mul_of_nonneg_right
        (hε₂_def.symm.le.trans (le_add_of_nonneg_left hε1_nn))
        (Real.rpow_nonneg dist_nonneg _))).trans_eq (by rw [← hdpq2_def]))).trans_eq
      (show _ = nΛ * nL ^ 2 * Cpath * nyu' * (ε₁ + ε₂) * dpq2 by ring)
    have hnormD2 := (congrArg norm hD2_pq).le.trans
      ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _)))
    exact (hnormD2.trans (add_le_add hb_sew (add_le_add hb_ll1 hb_ll2))).trans_eq
      (by rw [hC₂_def, hK₀_def, hKe_def, hM₂_def, ← hha_def]; ring)
  have hD2_bound : nD₂ ≤ 2 * K₀ * ndyu + 2 * Kerr * nyu' * (ε₁ + ε₂) := by
    have := mul_le_mul_of_nonneg_right (show M₂ * h ^ (α : ℝ) ≤ 1 / 2 from hshort2) hnD₂; linarith
  intro q; rw [← hndyu_def, ← hnyu'_def, ← hε₁_def, ← hε₂_def,
    show Y.path q - Y'.path q = Δ q by rw [hΔ_def]]
  have hd2_le : h ^ (α : ℝ) * nD₂ ≤ nD₂ :=
    (mul_le_mul_of_nonneg_right hrpow1 hnD₂).trans_eq (one_mul _)
  have hLε : nL * nyu' * ε₁ ≤ nL * nyu' * (ε₁ + ε₂) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε2_nn) (by positivity)
  exact (show ‖Δ q‖ ≤ ((1 + nL * R) * ndyu + 2 * K₀ * ndyu) +
      (nL * nyu' * (ε₁ + ε₂) + 2 * Kerr * nyu' * (ε₁ + ε₂)) by linarith [hΔ_sup q]).trans_eq
    (by rw [hAs_def, hBs_def]; ring)

/-- Local Lipschitz continuity of linear RDE solutions on bounded rough-path balls (linear
Itô–Lyons continuity): fixed-driver $\mathscr{D}_X^{2\alpha}$ Lipschitz stability and two-driver
uniform trajectory Lipschitz stability across the $R$-ball. -/
theorem exists_lipschitz_isLinearRDESolution_on_ball [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v)
    (hα : (1 / 3 : ℝ) < (α : ℝ)) (L : E →L[ℝ] (V →L[ℝ] E)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C₀ ≥ 0, ∃ C ≥ 0,
      (∀ (X : HolderRoughPath B α (Set.Icc a b)), ‖X.val.1‖ ≤ R → ‖X.val.2‖ ≤ R →
        ∀ {y₀ y₀' : E} {Y Y' : ControlledPath α a b hab X.val.1 E},
          IsLinearRDESolution hab X Λ L y₀ Y → IsLinearRDESolution hab X Λ L y₀' Y' →
            ‖Y - Y'‖ ≤ C₀ * ‖y₀ - y₀'‖) ∧
      (∀ (X X' : HolderRoughPath B α (Set.Icc a b)),
        ‖X.val.1‖ ≤ R → ‖X.val.2‖ ≤ R → ‖X'.val.1‖ ≤ R → ‖X'.val.2‖ ≤ R →
        ∀ {y₀ y₀' : E} {Y : ControlledPath α a b hab X.val.1 E}
          {Y' : ControlledPath α a b hab X'.val.1 E},
          IsLinearRDESolution hab X Λ L y₀ Y → IsLinearRDESolution hab X' Λ L y₀' Y' →
            ∀ t : Set.Icc a b, ‖Y.path t - Y'.path t‖ ≤ C * (1 + ‖y₀'‖) *
              (‖y₀ - y₀'‖ + ‖X.val.1 - X'.val.1‖ + ‖X.val.2 - X'.val.2‖)) := by
  let _ : NormedAddCommGroup (V →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨M, hM0, Cstep, hCstep_one, Astep, hAstep_one, Bstep, hBstep_nn, hsingle, htwo_short⟩ :=
    exists_short_step_bounds (B := B) hα Λ hΛ L hR
  obtain ⟨Cpath, hCpath_one, hCp_def⟩ : ∃ c ≥ 1, c = (1 + R) * Cstep :=
    ⟨_, by nlinarith, rfl⟩
  have hCs0 : 0 ≤ Cstep := zero_le_one.trans hCstep_one
  have hCp0 : 0 ≤ Cpath := zero_le_one.trans hCpath_one
  obtain ⟨m, hh1, hstep⟩ := exists_uniform_subdivision_step hab hα M
  let h : ℝ := (b - a) / ((m + 1 : ℕ) : ℝ); let u := uniformGrid a b m
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  obtain ⟨Bpiece, hBpiece_nn, hBp_def⟩ : ∃ c ≥ 0, c = Cstep * Cpath ^ (m + 1) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C₀, hC₀_nn, hC₀_def⟩ : ∃ c ≥ 0, c = 1 + ‖L‖ + ((m + 2 : ℕ) : ℝ) * Bpiece +
      ((m + 2 : ℕ) : ℝ) * (1 + ((m + 3 : ℕ) : ℝ) * R) * Bpiece := ⟨_, by positivity, rfl⟩
  obtain ⟨G, hG_one, hG_def⟩ : ∃ c ≥ 1, c = Astep + Bstep * Cpath ^ (m + 1) :=
    ⟨_, by nlinarith [pow_nonneg hCp0 (m + 1)], rfl⟩
  have hsingle_grid : ∀ (X : HolderRoughPath B α (Set.Icc a b)), ‖X.val.1‖ ≤ R → ‖X.val.2‖ ≤ R →
      ∀ {d₀ : E} {D : ControlledPath α a b hab X.val.1 E}, IsLinearRDESolution hab X Λ L d₀ D →
        (∀ k (hk : k ≤ m), ‖D.path ⟨u k, le_uniformGrid hab m k,
          uniformGrid_le hab (by omega)⟩‖ ≤ Cpath ^ k * ‖d₀‖) ∧ ‖D‖ ≤ C₀ * ‖d₀‖ := by
    intro X hX1 hX2 d₀ D hD
    have hgrid_path : ∀ k (hk : k ≤ m), ‖D.path ⟨u k, le_uniformGrid hab m k,
        uniformGrid_le hab (by omega)⟩‖ ≤ Cpath ^ k * ‖d₀‖ := by
      intro k; induction k with
      | zero =>
        intro _; have heq : (⟨u 0, le_uniformGrid hab m 0, uniformGrid_le hab (by omega)⟩ :
            Set.Icc a b) = controlledBasepoint hab := Subtype.ext (by simp [u, uniformGrid])
        rw [heq, hD.path_basepoint, pow_zero, one_mul]
      | succ k ih =>
        intro hk; have hub : u (k + 1) ≤ b := uniformGrid_le hab (by omega)
        have hlen := uniformGrid_succ_sub a b m k
        have hsb := (hsingle (uniformGrid_mono hab m k) (hlen.trans_le hh1)
          (by rw [hlen]; exact hstep) (X.restrict (le_uniformGrid hab m k) hub)
          ((X.val.1.norm_restrictIcc_le _ _).trans hX1)
              ((X.val.2.norm_restrictIcc_le _ _).trans hX2)
          (hD.restrict (le_uniformGrid hab m k) (uniformGrid_mono hab m k) hub hΛ hα)).2
          ⟨u (k + 1), uniformGrid_mono hab m k, le_rfl⟩
        exact ((hCp_def ▸ hsb).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hCp0)).trans_eq
          (by rw [pow_succ']; ring)
    refine ⟨hgrid_path, ?_⟩
    have hpiece : ∀ {p q : ℝ} (ap : a ≤ p) (hpq : p ≤ q) (qb : q ≤ b), q - p ≤ 1 →
        M * (q - p) ^ (α : ℝ) ≤ 1 / 2 →
        ‖D.path ⟨p, ap, hpq.trans qb⟩‖ ≤ Cpath ^ (m + 1) * ‖d₀‖ →
        ‖(D.restrict ap hpq qb).derivIncrement‖ ≤ Bpiece * ‖d₀‖ ∧
          ‖(D.restrict ap hpq qb).remainder‖ ≤ Bpiece * ‖d₀‖ := by
      intro p q ap hpq qb hlen hM hp_bd
      have hle : ‖D.restrict ap hpq qb‖ ≤ Bpiece * ‖d₀‖ :=
        (((hsingle hpq hlen hM (X.restrict ap qb)
          ((X.val.1.norm_restrictIcc_le _ _).trans hX1)
              ((X.val.2.norm_restrictIcc_le _ _).trans hX2)
          (hD.restrict ap hpq qb hΛ hα)).1).trans
          (mul_le_mul_of_nonneg_left hp_bd hCs0)).trans_eq (by rw [hBp_def]; ring)
      have := (D.restrict ap hpq qb).norm_def
      exact ⟨by linarith [norm_nonneg ((D.restrict ap hpq qb).path (controlledBasepoint hpq)),
        norm_nonneg ((D.restrict ap hpq qb).deriv (controlledBasepoint hpq)),
        norm_nonneg (D.restrict ap hpq qb).remainder],
        by linarith [norm_nonneg ((D.restrict ap hpq qb).path (controlledBasepoint hpq)),
        norm_nonneg ((D.restrict ap hpq qb).deriv (controlledBasepoint hpq)),
        norm_nonneg (D.restrict ap hpq qb).derivIncrement]⟩
    have hglue_step : ∀ {c q : ℝ} {k : ℕ}, k ≤ m → (ac : a ≤ c) → (hcq : c ≤ q) → (qb : q ≤ b) →
        ‖(D.restrict le_rfl ac (hcq.trans qb)).derivIncrement‖ ≤ ((k + 1 : ℕ) : ℝ) * Bpiece * ‖d₀‖ →
        ‖(D.restrict le_rfl ac (hcq.trans qb)).remainder‖ ≤
          ((k + 1 : ℕ) : ℝ) * (1 + ((m + 3 : ℕ) : ℝ) * R) * Bpiece * ‖d₀‖ →
        ‖(D.restrict ac hcq qb).derivIncrement‖ ≤ Bpiece * ‖d₀‖ →
        ‖(D.restrict ac hcq qb).remainder‖ ≤ Bpiece * ‖d₀‖ →
        ‖(D.restrict le_rfl (ac.trans hcq) qb).derivIncrement‖ ≤ ((k + 2 : ℕ) : ℝ) * Bpiece * ‖d₀‖ ∧
        ‖(D.restrict le_rfl (ac.trans hcq) qb).remainder‖ ≤
          ((k + 2 : ℕ) : ℝ) * (1 + ((m + 3 : ℕ) : ℝ) * R) * Bpiece * ‖d₀‖ := by
      intro c q k hk ac hcq qb hi_l hr_l hi_r hr_r
      let Dq := D.restrict le_rfl (ac.trans hcq) qb
      let Dl := Dq.restrict le_rfl ac hcq; let Dr := Dq.restrict ac hcq le_rfl
      have hglue :=
        (ControlledPath.glue_restrict_self ac hcq (X.restrict le_rfl qb).property.fst_add Dq).symm
      have hleq : Dl = D.restrict le_rfl ac (hcq.trans qb) :=
        ControlledPath.restrict_restrict D _ _ _ _ _ _
      have hreq : Dr = D.restrict ac hcq qb := ControlledPath.restrict_restrict D _ _ _ _ _ _
      have hg_inc := (congrArg (fun Z ↦ ‖Z.derivIncrement‖) hglue).le.trans
        ((ControlledPath.norm_derivIncrement_glue_le (hab := ac.trans hcq) ac hcq
          (X.restrict le_rfl qb).property.fst_add Dl Dr rfl rfl).trans_eq
          (congrArg₂ (· + ·) (congrArg (fun Z ↦ ‖Z.derivIncrement‖) hleq)
            (congrArg (fun Z ↦ ‖Z.derivIncrement‖) hreq)))
      have hg_rem := (congrArg (fun Z ↦ ‖Z.remainder‖) hglue).le.trans
        ((ControlledPath.norm_remainder_glue_le (hab := ac.trans hcq) ac hcq
          (X.restrict le_rfl qb).property.fst_add Dl Dr rfl rfl).trans_eq
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (fun Z ↦ ‖Z.remainder‖) hleq)
            (congrArg (fun Z ↦ ‖Z.remainder‖) hreq)) (congrArg (· * ‖(X.restrict le_rfl qb).val.1‖)
              (congrArg₂ (· + ·) (congrArg (fun Z ↦ ‖Z.derivIncrement‖) hleq)
                (congrArg (fun Z ↦ ‖Z.derivIncrement‖) hreq)))))
      dsimp only [Dq] at hg_inc hg_rem
      refine ⟨(hg_inc.trans (add_le_add hi_l hi_r)).trans_eq (by push_cast; ring), ?_⟩
      have hkm : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hcross : (‖(D.restrict le_rfl ac (hcq.trans qb)).derivIncrement‖ +
          ‖(D.restrict ac hcq qb).derivIncrement‖) * ‖(X.restrict le_rfl qb).val.1‖ ≤
          ((m + 3 : ℕ) : ℝ) * R * Bpiece * ‖d₀‖ :=
        ((mul_le_mul (add_le_add hi_l hi_r) ((X.val.1.norm_restrictIcc_le _ _).trans hX1)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hkm hR) hBpiece_nn) (norm_nonneg d₀))
      exact (hg_rem.trans (add_le_add (add_le_add hr_l hr_r) hcross)).trans_eq (by push_cast; ring)
    have hind_norm : ∀ k (hk : k ≤ m),
        ‖(D.restrict le_rfl (le_uniformGrid hab m k)
          (uniformGrid_le hab (by omega))).derivIncrement‖ ≤ ((k + 1 : ℕ) : ℝ) * Bpiece * ‖d₀‖ ∧
        ‖(D.restrict le_rfl (le_uniformGrid hab m k) (uniformGrid_le hab (by omega))).remainder‖ ≤
          ((k + 1 : ℕ) : ℝ) * (1 + ((m + 3 : ℕ) : ℝ) * R) * Bpiece * ‖d₀‖ := by
      intro k; induction k with
      | zero =>
        intro _; have h0 : u 0 - a = 0 := by simp [u, uniformGrid]
        obtain ⟨hi, hr⟩ := hpiece le_rfl (le_uniformGrid hab m 0) (uniformGrid_le hab (by omega))
          (by linarith) (by rw [h0, Real.zero_rpow (by linarith : (α : ℝ) ≠ 0), mul_zero]; norm_num)
          (by rw [show (⟨a, le_rfl, (le_uniformGrid hab m 0).trans
                (uniformGrid_le hab (by omega))⟩ : Set.Icc a b) = controlledBasepoint hab from
                Subtype.ext rfl, hD.path_basepoint]
              exact le_mul_of_one_le_left (norm_nonneg d₀) (one_le_pow₀ hCpath_one))
        refine ⟨by simpa using hi, ?_⟩
        have : 0 ≤ ((m + 3 : ℕ) : ℝ) * R * Bpiece * ‖d₀‖ := by positivity
        have : ((0 + 1 : ℕ) : ℝ) * (1 + ((m + 3 : ℕ) : ℝ) * R) * Bpiece * ‖d₀‖ =
            Bpiece * ‖d₀‖ + ((m + 3 : ℕ) : ℝ) * R * Bpiece * ‖d₀‖ := by push_cast; ring
        linarith
      | succ k ih =>
        intro hk; obtain ⟨hi_k, hr_k⟩ := ih (by omega)
        have hub : u (k + 1) ≤ b := uniformGrid_le hab (by omega)
        have hlen := uniformGrid_succ_sub a b m k
        obtain ⟨hi_w, hr_w⟩ := hpiece (le_uniformGrid hab m k) (uniformGrid_mono hab m k) hub
          (hlen.trans_le hh1) (by rw [hlen]; exact hstep) ((hgrid_path k (by omega)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCpath_one (by omega)) (norm_nonneg d₀)))
        exact hglue_step (by omega) (le_uniformGrid hab m k) (uniformGrid_mono hab m k) hub
          hi_k hr_k hi_w hr_w
    obtain ⟨hi_m, hr_m⟩ := hind_norm m le_rfl
    have hum_le_b : u m ≤ b := uniformGrid_le hab (Nat.le_succ m)
    have hlen_last := sub_uniformGrid_last a b m
    obtain ⟨hi_last, hr_last⟩ := hpiece (le_uniformGrid hab m m) hum_le_b le_rfl
      (hlen_last.trans_le hh1) (by rw [hlen_last]; exact hstep) ((hgrid_path m le_rfl).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCpath_one (Nat.le_succ m))
          (norm_nonneg d₀)))
    obtain ⟨h1, h2⟩ := hglue_step le_rfl (le_uniformGrid hab m m) hum_le_b le_rfl
      hi_m hr_m hi_last hr_last
    have hres_id : D.restrict le_rfl hab le_rfl = D := by ext t <;> rfl
    rw [hres_id] at h1 h2
    rw [D.norm_def, hD.path_basepoint, hD.deriv_basepoint]
    exact (add_le_add (add_le_add (add_le_add le_rfl (L.le_opNorm d₀)) h1) h2).trans_eq
      (by rw [hC₀_def]; ring)
  refine ⟨C₀, hC₀_nn, G ^ (m + 1), by positivity,
    fun X hX1 hX2 _ _ _ _ hY hY' ↦ (hsingle_grid X hX1 hX2 (hY.sub hΛ hα hY')).2, ?_⟩
  intro X X' hX1 hX2 hX'1 hX'2 y₀ y₀' Y Y' hY hY'
  have hY'_grid := (hsingle_grid X' hX'1 hX'2 hY').1
  obtain ⟨S, hS_nn, hS_def⟩ :
      ∃ c ≥ 0, c = (1 + ‖y₀'‖) * (‖y₀ - y₀'‖ + ‖X.val.1 - X'.val.1‖ + ‖X.val.2 - X'.val.2‖) :=
    ⟨_, by positivity, rfl⟩
  have htwo_piece : ∀ {p q : ℝ} (ap : a ≤ p) (hpq : p ≤ q) (qb : q ≤ b), q - p = h →
      ‖Y'.path ⟨p, ap, hpq.trans qb⟩‖ ≤ Cpath ^ (m + 1) * ‖y₀'‖ →
      ∀ {k : ℕ}, ‖Y.path ⟨p, ap, hpq.trans qb⟩ - Y'.path ⟨p, ap, hpq.trans qb⟩‖ ≤ G ^ k * S →
      ∀ (t : Set.Icc a b), p ≤ t → (t : ℝ) ≤ q → ‖Y.path t - Y'.path t‖ ≤ G ^ (k + 1) * S := by
    intro p q ap hpq qb hlen hp_Y' k hp_Δ t hpt htq
    have htb := htwo_short hpq (hlen.trans_le hh1) (by rw [hlen]; exact hstep)
      (X.restrict ap qb) (X'.restrict ap qb)
      ((X.val.1.norm_restrictIcc_le _ _).trans hX1) ((X.val.2.norm_restrictIcc_le _ _).trans hX2)
      ((X'.val.1.norm_restrictIcc_le _ _).trans hX'1)
          ((X'.val.2.norm_restrictIcc_le _ _).trans hX'2)
      (hY.restrict ap hpq qb hΛ hα) (hY'.restrict ap hpq qb hΛ hα) ⟨t.val, hpt, htq⟩
    have hε1 : ‖(X.restrict ap qb).val.1 - (X'.restrict ap qb).val.1‖ ≤ ‖X.val.1 - X'.val.1‖ := by
      rw [HolderRoughPath.fst_restrict, HolderRoughPath.fst_restrict,
        ← TwoParamHolderSpace.restrictIcc_sub]; exact (X.val.1 - X'.val.1).norm_restrictIcc_le ap qb
    have hε2 : ‖(X.restrict ap qb).val.2 - (X'.restrict ap qb).val.2‖ ≤ ‖X.val.2 - X'.val.2‖ := by
      rw [HolderRoughPath.snd_restrict, HolderRoughPath.snd_restrict,
        ← TwoParamHolderSpace.restrictIcc_sub]; exact (X.val.2 - X'.val.2).norm_restrictIcc_le ap qb
    have hyS : ‖y₀'‖ * (‖(X.restrict ap qb).val.1 - (X'.restrict ap qb).val.1‖ +
        ‖(X.restrict ap qb).val.2 - (X'.restrict ap qb).val.2‖) ≤ S := by
      rw [hS_def]; exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (by linarith [norm_nonneg (y₀ - y₀')]) (by positivity) (by positivity)
    have hsrc : Bstep * ‖Y'.path ⟨p, ap, hpq.trans qb⟩‖ *
        (‖(X.restrict ap qb).val.1 - (X'.restrict ap qb).val.1‖ +
          ‖(X.restrict ap qb).val.2 - (X'.restrict ap qb).val.2‖) ≤
        Bstep * Cpath ^ (m + 1) * (G ^ k * S) :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_Y' hBstep_nn)
        (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
        (hyS.trans (le_mul_of_one_le_left hS_nn (one_le_pow₀ hG_one))) (by positivity))
    have hA := mul_le_mul_of_nonneg_left hp_Δ (zero_le_one.trans hAstep_one)
    change ‖Y.path t - Y'.path t‖ ≤ _ at htb
    exact (show ‖Y.path t - Y'.path t‖ ≤ Astep * (G ^ k * S) + Bstep * Cpath ^ (m + 1) * (G ^ k * S)
      by linarith).trans_eq (by rw [hG_def, pow_succ']; ring)
  have hind_two : ∀ k (hk : k ≤ m) (t : Set.Icc a b), (t : ℝ) ≤ u k →
      ‖Y.path t - Y'.path t‖ ≤ G ^ k * S := by
    intro k; induction k with
    | zero =>
      intro _ t ht
      rw [show t = controlledBasepoint hab from
        Subtype.ext (le_antisymm (ht.trans (by simp [u, uniformGrid])) t.property.1),
        hY.path_basepoint, hY'.path_basepoint, pow_zero, one_mul, hS_def]
      exact (show ‖y₀ - y₀'‖ ≤ 1 * (‖y₀ - y₀'‖ + ‖X.val.1 - X'.val.1‖ + ‖X.val.2 - X'.val.2‖) by
        linarith [norm_nonneg (X.val.1 - X'.val.1), norm_nonneg (X.val.2 - X'.val.2)]).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg y₀')) (by positivity))
    | succ k ih =>
      intro hk t ht; rcases le_total (t : ℝ) (u k) with hle | hge
      · exact (ih (by omega) t hle).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hG_one (Nat.le_succ k)) hS_nn)
      · have hub : u (k + 1) ≤ b := uniformGrid_le hab (by omega)
        exact htwo_piece (le_uniformGrid hab m k) (uniformGrid_mono hab m k) hub
          (uniformGrid_succ_sub a b m k) ((hY'_grid k (by omega)).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hCpath_one (by omega)) (norm_nonneg y₀')))
          (ih (by omega) ⟨u k, le_uniformGrid hab m k, (uniformGrid_mono hab m k).trans hub⟩ le_rfl)
          t hge ht
  intro t; refine (?_ : ‖Y.path t - Y'.path t‖ ≤ G ^ (m + 1) * S).trans_eq (by rw [hS_def]; ring)
  rcases le_total (t : ℝ) (u m) with hle | hge
  · exact (hind_two m le_rfl t hle).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hG_one (Nat.le_succ m)) hS_nn)
  · have hum_le_b : u m ≤ b := uniformGrid_le hab (Nat.le_succ m)
    exact htwo_piece (le_uniformGrid hab m m) hum_le_b le_rfl (sub_uniformGrid_last a b m)
      ((hY'_grid m le_rfl).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hCpath_one (Nat.le_succ m)) (norm_nonneg y₀')))
      (hind_two m le_rfl ⟨u m, le_uniformGrid hab m m, hum_le_b⟩ le_rfl) t hge t.property.2

/-- Global uniqueness of controlled solutions to $\mathrm{d}Y = L(Y)\,\mathrm{d}\mathbf{X}$. -/
theorem IsLinearRDESolution.unique [CompleteSpace E] {a b : ℝ} {hab : a ≤ b}
    {X : HolderRoughPath B α (Set.Icc a b)} {Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)}
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    {L : E →L[ℝ] (V →L[ℝ] E)} {y₀ : E} {Y₁ Y₂ : ControlledPath α a b hab X.val.1 E}
    (h₁ : IsLinearRDESolution hab X Λ L y₀ Y₁) (h₂ : IsLinearRDESolution hab X Λ L y₀ Y₂) :
    Y₁ = Y₂ := by
  obtain ⟨_, _, _, _, hfixed, _⟩ := exists_lipschitz_isLinearRDESolution_on_ball hab Λ hΛ hα L
    ((norm_nonneg X.val.1).trans (le_max_left ‖X.val.1‖ ‖X.val.2‖))
  have hb := hfixed X (le_max_left _ _) (le_max_right _ _) h₁ h₂
  rw [sub_self, norm_zero, mul_zero] at hb; exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

section SolutionMap
variable [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) (X : HolderRoughPath B α (Set.Icc a b))
  (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
  (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
  (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E)
include hΛ hα

/-- Global existence and uniqueness of a controlled solution to $\mathrm{d}Y = L(Y)\,
\mathrm{d}\mathbf{X}$ ($1/3 < \alpha$). -/
theorem existsUnique_isLinearRDESolution :
    ∃! Y : ControlledPath α a b hab X.val.1 E, IsLinearRDESolution hab X Λ L y₀ Y :=
  let ⟨Y, hY⟩ := exists_isLinearRDESolution hab X Λ hΛ hα L y₀
  ⟨Y, hY, fun _ hY' ↦ hY'.unique hΛ hα hY⟩

/-- Canonical global controlled solution of $\mathrm{d}Y = L(Y)\,\mathrm{d}\mathbf{X}$. -/
noncomputable def linearRDESolution : ControlledPath α a b hab X.val.1 E :=
  (existsUnique_isLinearRDESolution hab X Λ hΛ hα L y₀).choose

/-- `RoughPath.linearRDESolution` solves `RoughPath.IsLinearRDESolution`. -/
theorem linearRDESolution_spec :
    IsLinearRDESolution hab X Λ L y₀ (linearRDESolution hab X Λ hΛ hα L y₀) :=
  (existsUnique_isLinearRDESolution hab X Λ hΛ hα L y₀).choose_spec.1

/-- Initial value `(linearRDESolution ...).path (controlledBasepoint hab) = y₀`. -/
@[simp, grind =] theorem linearRDESolution_path_basepoint :
    (linearRDESolution hab X Λ hΛ hα L y₀).path (controlledBasepoint hab) = y₀ :=
  (linearRDESolution_spec hab X Λ hΛ hα L y₀).path_basepoint

/-- Initial derivative `(linearRDESolution ...).deriv (controlledBasepoint hab) = L y₀`. -/
@[simp, grind =] theorem linearRDESolution_deriv_basepoint :
    (linearRDESolution hab X Λ hΛ hα L y₀).deriv (controlledBasepoint hab) = L y₀ :=
  (linearRDESolution_spec hab X Λ hΛ hα L y₀).deriv_basepoint
end SolutionMap

/-- Uniqueness characterization: every solution equals `RoughPath.linearRDESolution`. -/
theorem eq_linearRDESolution_of_isLinearRDESolution [CompleteSpace E] {a b : ℝ} {hab : a ≤ b}
    {X : HolderRoughPath B α (Set.Icc a b)} {Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E)}
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    {L : E →L[ℝ] (V →L[ℝ] E)} {y₀ : E} {Y : ControlledPath α a b hab X.val.1 E}
    (hY : IsLinearRDESolution hab X Λ L y₀ Y) : Y = linearRDESolution hab X Λ hΛ hα L y₀ :=
  hY.unique hΛ hα (linearRDESolution_spec hab X Λ hΛ hα L y₀)

/-- Uniform trajectory convergence of `RoughPath.linearRDESolution` under rough-path and
initial-condition convergence along an arbitrary filter. -/
theorem tendstoUniformly_linearRDESolution_path_of_tendsto [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b) {X : HolderRoughPath B α (Set.Icc a b)}
    {Xseq : ι → HolderRoughPath B α (Set.Icc a b)} (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (L : E →L[ℝ] (V →L[ℝ] E)) {y₀ : E} {yseq : ι → E}
    (hX : Filter.Tendsto (fun i ↦ (Xseq i).val) l (𝓝 X.val)) (hy : Filter.Tendsto yseq l (𝓝 y₀)) :
    TendstoUniformly (fun i t ↦ (linearRDESolution hab (Xseq i) Λ hΛ hα L (yseq i)).path t)
      (fun t ↦ (linearRDESolution hab X Λ hΛ hα L y₀).path t) l := by
  let R : ℝ := max ‖X.val.1‖ ‖X.val.2‖ + 1
  have hR_nn : 0 ≤ R := by have := norm_nonneg X.val.1; dsimp [R]; positivity
  obtain ⟨_, _, C, hC, _, htwo⟩ := exists_lipschitz_isLinearRDESolution_on_ball hab Λ hΛ hα L hR_nn
  have hX1 := continuous_fst.continuousAt.tendsto.comp hX
  have hX2 := continuous_snd.continuousAt.tendsto.comp hX
  have hev1 : ∀ᶠ i in l, ‖(Xseq i).val.1 - X.val.1‖ < 1 :=
    (Metric.tendsto_nhds.mp hX1 1 zero_lt_one).mono fun _ hi ↦ by rwa [dist_eq_norm] at hi
  have hev2 : ∀ᶠ i in l, ‖(Xseq i).val.2 - X.val.2‖ < 1 :=
    (Metric.tendsto_nhds.mp hX2 1 zero_lt_one).mono fun _ hi ↦ by rwa [dist_eq_norm] at hi
  have hsum0 : Filter.Tendsto (fun i ↦ (C + 1) * (1 + ‖y₀‖) *
      (‖yseq i - y₀‖ + ‖(Xseq i).val.1 - X.val.1‖ + ‖(Xseq i).val.2 - X.val.2‖)) l (𝓝 0) := by
    have hd1 : Filter.Tendsto (fun i ↦ ‖yseq i - y₀‖) l (𝓝 0) := by
      simpa [sub_self] using (hy.sub (tendsto_const_nhds (x := y₀))).norm
    have hd2 : Filter.Tendsto (fun i ↦ ‖(Xseq i).val.1 - X.val.1‖) l (𝓝 0) := by
      simpa [sub_self] using (hX1.sub (tendsto_const_nhds (x := X.val.1))).norm
    have hd3 : Filter.Tendsto (fun i ↦ ‖(Xseq i).val.2 - X.val.2‖) l (𝓝 0) := by
      simpa [sub_self] using (hX2.sub (tendsto_const_nhds (x := X.val.2))).norm
    simpa using tendsto_const_nhds.mul ((hd1.add hd2).add hd3)
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [hev1, hev2, hsum0.eventually (gt_mem_nhds hε)] with i hi1 hi2 hiε t
  have hlip := htwo (Xseq i) X
    (by have := norm_sub_norm_le (Xseq i).val.1 X.val.1; have := le_max_left ‖X.val.1‖ ‖X.val.2‖
        change ‖(Xseq i).val.1‖ ≤ max ‖X.val.1‖ ‖X.val.2‖ + 1; linarith)
    (by have := norm_sub_norm_le (Xseq i).val.2 X.val.2; have := le_max_right ‖X.val.1‖ ‖X.val.2‖
        change ‖(Xseq i).val.2‖ ≤ max ‖X.val.1‖ ‖X.val.2‖ + 1; linarith)
    ((le_max_left _ _).trans (show max ‖X.val.1‖ ‖X.val.2‖ ≤
        max ‖X.val.1‖ ‖X.val.2‖ + 1 by linarith))
    ((le_max_right _ _).trans (show max ‖X.val.1‖ ‖X.val.2‖ ≤
        max ‖X.val.1‖ ‖X.val.2‖ + 1 by linarith))
    (linearRDESolution_spec hab (Xseq i) Λ hΛ hα L (yseq i))
    (linearRDESolution_spec hab X Λ hΛ hα L y₀) t
  rw [dist_comm, dist_eq_norm]
  exact (hlip.trans (show C * (1 + ‖y₀‖) * (‖yseq i - y₀‖ + ‖(Xseq i).val.1 - X.val.1‖ +
    ‖(Xseq i).val.2 - X.val.2‖) ≤
        (C + 1) * (1 + ‖y₀‖) * (‖yseq i - y₀‖ + ‖(Xseq i).val.1 - X.val.1‖ +
    ‖(Xseq i).val.2 - X.val.2‖) by gcongr; linarith)).trans_lt hiε

/-- Pointwise trajectory convergence of `RoughPath.linearRDESolution` under rough-path and
initial-condition convergence along an arbitrary filter. -/
theorem tendsto_linearRDESolution_path_of_tendsto [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b) {X : HolderRoughPath B α (Set.Icc a b)}
    {Xseq : ι → HolderRoughPath B α (Set.Icc a b)} (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (L : E →L[ℝ] (V →L[ℝ] E)) {y₀ : E} {yseq : ι → E}
    (hX : Filter.Tendsto (fun i ↦ (Xseq i).val) l (𝓝 X.val)) (hy : Filter.Tendsto yseq l (𝓝 y₀))
    (t : Set.Icc a b) :
    Filter.Tendsto (fun i ↦ (linearRDESolution hab (Xseq i) Λ hΛ hα L (yseq i)).path t) l
      (𝓝 ((linearRDESolution hab X Λ hΛ hα L y₀).path t)) :=
  (tendstoUniformly_linearRDESolution_path_of_tendsto hab Λ hΛ hα L hX hy).tendsto_at t

/-- Geometric convergence-rate inheritance for `RoughPath.linearRDESolution`. -/
theorem exists_norm_linearRDESolution_path_sub_le_geom [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (X : HolderRoughPath B α (Set.Icc a b)) (Xseq : ℕ → HolderRoughPath B α (Set.Icc a b))
    (Λ : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] (W →L[ℝ] E))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] E) (u v : V), Λ Φ (B u v) = Φ u v) (hα : (1 / 3 : ℝ) < (α : ℝ))
    (L : E →L[ℝ] (V →L[ℝ] E)) (y₀ : E) {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hrate : ∀ n : ℕ, ‖X.val - (Xseq n).val‖ ≤ K * ρ ^ n) :
    ∃ C' ≥ 0, ∀ (n : ℕ) (t : Set.Icc a b),
      ‖(linearRDESolution hab X Λ hΛ hα L y₀).path t -
          (linearRDESolution hab (Xseq n) Λ hΛ hα L y₀).path t‖ ≤ C' * ρ ^ n := by
  let R : ℝ := max ‖X.val.1‖ ‖X.val.2‖ + K
  have hR_nn : 0 ≤ R := by have := norm_nonneg X.val.1; dsimp [R]; positivity
  obtain ⟨_, _, C, hC, _, htwo⟩ := exists_lipschitz_isLinearRDESolution_on_ball hab Λ hΛ hα L hR_nn
  refine ⟨2 * C * (1 + ‖y₀‖) * K, by positivity, fun n t ↦ ?_⟩
  have hpow1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hd1 : ‖(Xseq n).val.1 - X.val.1‖ ≤ K * ρ ^ n := by
    rw [norm_sub_rev]; exact (norm_fst_le (X.val - (Xseq n).val)).trans (hrate n)
  have hd2 : ‖(Xseq n).val.2 - X.val.2‖ ≤ K * ρ ^ n := by
    rw [norm_sub_rev]; exact (norm_snd_le (X.val - (Xseq n).val)).trans (hrate n)
  have hlip := htwo (Xseq n) X
    (by have := norm_sub_norm_le (Xseq n).val.1 X.val.1; have := mul_le_mul_of_nonneg_left hpow1 hK
        have := le_max_left ‖X.val.1‖ ‖X.val.2‖; change ‖(Xseq n).val.1‖ ≤
            max ‖X.val.1‖ ‖X.val.2‖ + K
        linarith)
    (by have := norm_sub_norm_le (Xseq n).val.2 X.val.2; have := mul_le_mul_of_nonneg_left hpow1 hK
        have := le_max_right ‖X.val.1‖ ‖X.val.2‖; change ‖(Xseq n).val.2‖ ≤
            max ‖X.val.1‖ ‖X.val.2‖ + K
        linarith)
    ((le_max_left _ _).trans (show max ‖X.val.1‖ ‖X.val.2‖ ≤
        max ‖X.val.1‖ ‖X.val.2‖ + K by linarith))
    ((le_max_right _ _).trans (show max ‖X.val.1‖ ‖X.val.2‖ ≤
        max ‖X.val.1‖ ‖X.val.2‖ + K by linarith))
    (linearRDESolution_spec hab (Xseq n) Λ hΛ hα L y₀)
    (linearRDESolution_spec hab X Λ hΛ hα L y₀) t
  rw [norm_sub_rev]
  exact (hlip.trans (mul_le_mul_of_nonneg_left (show ‖y₀ - y₀‖ + ‖(Xseq n).val.1 - X.val.1‖ +
    ‖(Xseq n).val.2 - X.val.2‖ ≤ 0 + K * ρ ^ n + K * ρ ^ n by rw [sub_self, norm_zero]; linarith)
    (by positivity))).trans_eq (by ring)
end StabilityAndUniqueness
end RoughPath
