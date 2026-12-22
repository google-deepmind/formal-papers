module

public import PaperLib.Analysis.FixedPoint.LocalConvergence

/-!
# Shifted-Tail Delayed Recurrences, Root-Rate Transfer, and Tail Anderson Convergence

Shifted-tail (`∀ k ≥ N`) delayed-recurrence and R-linear root-rate machinery, dynamic-depth
shifted-tail Anderson($m$) and EDIIS($m$) trajectories ($m_k \le \min(k, m)$), and shifted-tail
$C^{1,1}$ local convergence and convergent-tail R-linear rate upgrades.
-/

@[expose] public section

section DelayedTailRecurrences

open Filter Topology

/-- Geometric envelope for a shifted-tail delayed contraction ($0 \le q < 1$): if $y_k \ge 0$ for
$k \ge N$ and $\forall k \ge N + m,\, \exists j \le m,\, y_{k+1} \le q\,y_{k-j}$, then
$\exists M \ge 0,\, \forall k \ge N,\, y_k \le M q^{\lfloor (k - N) / (m + 1) \rfloor}$. -/
theorem exists_geom_envelope_of_tail_delayed_contraction {y : ℕ → ℝ} {N m : ℕ} {q : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ k ≥ N + m, ∃ j ≤ m, y (k + 1) ≤ q * y (k - j)) :
    ∃ M ≥ 0, ∀ k ≥ N, y k ≤ M * q ^ ((k - N) / (m + 1)) := by
  let M : ℝ := (Finset.Icc N (N + m)).sup' ⟨N, Finset.left_mem_Icc.mpr (Nat.le_add_right N m)⟩ y
  have hM_ge : ∀ i, N ≤ i → i ≤ N + m → y i ≤ M := fun i hNi hi ↦
    Finset.le_sup' (s := Finset.Icc N (N + m)) y (Finset.mem_Icc.mpr ⟨hNi, hi⟩)
  have hM_nn : 0 ≤ M := (hy_nn N le_rfl).trans (hM_ge N le_rfl (Nat.le_add_right N m))
  refine ⟨M, hM_nn, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; rw [Nat.add_sub_cancel_left]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d ≤ m
    · rw [Nat.div_eq_of_lt (Nat.lt_succ_of_le hd), pow_zero, mul_one]
      exact hM_ge (N + d) (Nat.le_add_right N d) (Nat.add_le_add_left hd N)
    · rcases d with _ | d'
      · omega
      · obtain ⟨j, hj_le, hstep⟩ := hrec (N + d') (by omega)
        have hih : y (N + d' - j) ≤ M * q ^ ((d' - j) / (m + 1)) := by
          rw [show N + d' - j = N + (d' - j) by omega]; exact ih (d' - j) (by omega)
        have hdiv : (d' + 1) / (m + 1) ≤ (d' - j) / (m + 1) + 1 :=
          (Nat.div_le_div_right (by omega : d' + 1 ≤ (d' - j) + (m + 1))).trans_eq
            (Nat.add_div_right (d' - j) (Nat.succ_pos m))
        rw [← Nat.add_assoc]
        exact (hstep.trans (mul_le_mul_of_nonneg_left hih hq0)).trans
          ((by rw [pow_succ']; ring : q * (M * q ^ ((d' - j) / (m + 1))) =
            M * q ^ ((d' - j) / (m + 1) + 1)).trans_le
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hdiv) hM_nn))

/-- Convergence to $0$ of any shifted-tail delayed contraction ($0 \le q < 1$). -/
theorem tendsto_zero_of_tail_delayed_contraction {y : ℕ → ℝ} {N m : ℕ} {q : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ k ≥ N + m, ∃ j ≤ m, y (k + 1) ≤ q * y (k - j)) : Tendsto y atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_geom_envelope_of_tail_delayed_contraction hy_nn hq0 hq1 hrec
  have hidx : Tendsto (fun k : ℕ ↦ (k - N) / (m + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨N + b * (m + 1), fun k hk ↦
      (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by rw [Nat.succ_eq_add_one]; omega)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hidx).const_mul M)
    ((eventually_ge_atTop N).mono hy_nn) ((eventually_ge_atTop N).mono hM)

/-- Arbitrarily sharp shifted geometric bound for a converging delayed quadratic recurrence: for
every $\hat{c} \in (c, 1)$, $\exists C > 0,\, \forall k \ge N,\, y_k \le C \hat{c}^{k - N}$. -/
theorem exists_geom_bound_of_tail_delayed_quadratic {y : ℕ → ℝ} {N m : ℕ} {c A : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hy_tendsto : Tendsto y atTop (𝓝 0)) (hc0 : 0 ≤ c)
    (hrec : ∀ k ≥ N + m, ∃ j ≤ m, y (k + 1) ≤ c * y k + A * y (k - j) ^ 2)
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k ≥ N, y k ≤ C * cHat ^ (k - N) := by
  have hcHat_pos : 0 < cHat := lt_of_le_of_lt hc0 hcHat_gt
  let η : ℝ := cHat ^ m * (cHat - c)
  have hη_pos : 0 < η := mul_pos (pow_pos hcHat_pos m) (sub_pos.mpr hcHat_gt)
  obtain ⟨K₀, hK₀⟩ := (tendsto_order.mp (by simpa using hy_tendsto.const_mul A :
    Tendsto (fun i ↦ A * y i) atTop (𝓝 0))).2 η hη_pos |> eventually_atTop.mp
  let N₁ : ℕ := max N K₀ + m
  have hN_le_N₁ : N ≤ N₁ := (le_max_left N K₀).trans (Nat.le_add_right _ m)
  let M₁ : ℝ := (Finset.Icc N N₁).sup' ⟨N, Finset.left_mem_Icc.mpr hN_le_N₁⟩ y + 1
  have hM₁_pos : 0 < M₁ := lt_of_le_of_lt ((hy_nn N le_rfl).trans
    (Finset.le_sup' (s := Finset.Icc N N₁) y (Finset.left_mem_Icc.mpr hN_le_N₁))) (by linarith)
  let C : ℝ := M₁ * (cHat ^ (N₁ - N))⁻¹
  have hC_pos : 0 < C := mul_pos hM₁_pos (inv_pos.mpr (pow_pos hcHat_pos (N₁ - N)))
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; rw [Nat.add_sub_cancel_left]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : N + d ≤ N₁
    · have hle : y (N + d) ≤ M₁ := (Finset.le_sup' (s := Finset.Icc N N₁) y
        (Finset.mem_Icc.mpr ⟨Nat.le_add_right N d, hd⟩)).trans (by dsimp only [M₁]; linarith)
      have h1 : 1 ≤ (cHat ^ (N₁ - N))⁻¹ * cHat ^ d :=
        (le_inv_mul_iff₀ (pow_pos hcHat_pos (N₁ - N))).mpr
          (by simpa using pow_le_pow_of_le_one hcHat_pos.le hcHat_lt.le (by omega : d ≤ N₁ - N))
      exact (by simpa using hle : y (N + d) ≤ M₁ * 1).trans
        ((mul_le_mul_of_nonneg_left h1 hM₁_pos.le).trans_eq (by dsimp only [C]; ring))
    · rcases d with _ | d'
      · omega
      · obtain ⟨j, hj_le, hstep⟩ := hrec (N + d') (by omega)
        have hih_i : y (N + d' - j) ≤ C * cHat ^ (d' - m) := by
          rw [show N + d' - j = N + (d' - j) by omega]
          exact (ih (d' - j) (by omega)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hcHat_pos.le hcHat_lt.le (by omega)) hC_pos.le)
        have hquad : A * y (N + d' - j) ^ 2 ≤ η * (C * cHat ^ (d' - m)) := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul (hK₀ _ (by omega)).le hih_i (hy_nn _ (by omega)) hη_pos.le
        have hdm : cHat ^ m * cHat ^ (d' - m) = cHat ^ d' := by
          rw [← pow_add, show m + (d' - m) = d' by omega]
        rw [← Nat.add_assoc]
        exact hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih d' (Nat.lt_succ_self d')) hc0)
          hquad).trans_eq (by
            dsimp only [η]
            rw [show c * (C * cHat ^ d') + cHat ^ m * (cHat - c) * (C * cHat ^ (d' - m)) =
              C * (c * cHat ^ d' + (cHat - c) * (cHat ^ m * cHat ^ (d' - m))) by ring, hdm,
              pow_succ']; ring))

/-- Unshifted-exponent geometric bound corollary: for $\hat{c} \in (c, 1)$,
$\exists C > 0,\, \forall k \ge N,\, y_k \le C \hat{c}^k$. -/
theorem exists_geom_bound_pow_of_tail_delayed_quadratic {y : ℕ → ℝ} {N m : ℕ} {c A : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hy_tendsto : Tendsto y atTop (𝓝 0)) (hc0 : 0 ≤ c)
    (hrec : ∀ k ≥ N + m, ∃ j ≤ m, y (k + 1) ≤ c * y k + A * y (k - j) ^ 2)
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k ≥ N, y k ≤ C * cHat ^ k := by
  have hcHat_pos : 0 < cHat := lt_of_le_of_lt hc0 hcHat_gt
  obtain ⟨C, hC_pos, hC⟩ := exists_geom_bound_of_tail_delayed_quadratic hy_nn hy_tendsto hc0 hrec
    hcHat_gt hcHat_lt
  exact ⟨C * (cHat ^ N)⁻¹, mul_pos hC_pos (inv_pos.mpr (pow_pos hcHat_pos N)), fun k hk ↦
    (hC k hk).trans_eq (by
      rw [show cHat ^ k = cHat ^ N * cHat ^ (k - N) by rw [← pow_add, Nat.add_sub_of_le hk]]
      field_simp [(pow_pos hcHat_pos N).ne'])⟩

/-- Positive witness for `tendsto_zero_of_tail_delayed_contraction`: $y_k = (1/2)^k$ on
$\mathbb{R}$ satisfies the delayed contraction with $N = 1$, $m = 1$, $q = 1/2$ and tends to $0$. -/
theorem exists_tail_delayed_contraction_witness :
    ∃ y : ℕ → ℝ, (∀ k ≥ 1, 0 ≤ y k) ∧
      (∀ k ≥ 1 + 1, ∃ j ≤ 1, y (k + 1) ≤ (1 / 2 : ℝ) * y (k - j)) ∧ Tendsto y atTop (𝓝 0) :=
  have hnn : ∀ k ≥ 1, 0 ≤ (1 / 2 : ℝ) ^ k := fun _ _ ↦ by positivity
  have hrec : ∀ k ≥ 1 + 1, ∃ j ≤ 1, (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - j) :=
    fun _ _ ↦ ⟨0, Nat.zero_le 1, by simp [pow_succ']⟩
  ⟨fun k ↦ (1 / 2 : ℝ) ^ k, hnn, hrec,
    tendsto_zero_of_tail_delayed_contraction hnn (by norm_num) (by norm_num) hrec⟩

/-- Sharpness counterexample: $q = 1$ does not force $y_k \to 0$ ($y_k \equiv 1$ satisfies
$y_{k+1} \le 1 \cdot y_{k-j}$ yet fails $y_k \to 0$). -/
theorem not_tendsto_zero_tail_delayed_unit (N m : ℕ) :
    ∃ y : ℕ → ℝ, (∀ k ≥ N, 0 ≤ y k) ∧
      (∀ k ≥ N + m, ∃ j ≤ m, y (k + 1) ≤ (1 : ℝ) * y (k - j)) ∧ ¬ Tendsto y atTop (𝓝 0) :=
  ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ _ ↦ ⟨0, Nat.zero_le m, by norm_num⟩, fun hlim ↦ by
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim; norm_num at h10⟩

end DelayedTailRecurrences

section RootRateLimsupTransfer

open Filter Topology

private lemma tendsto_rpow_inv_nat_mul_const {B r : ℝ} (hB : 0 < B) :
    Tendsto (fun k : ℕ ↦ B ^ ((1 : ℝ) / (k : ℝ)) * r) atTop (𝓝 r) := by
  have h : Tendsto (fun k : ℕ ↦ B ^ ((1 : ℝ) / (k : ℝ)) * r) atTop (𝓝 (1 * r)) := by
    rw [← Real.rpow_zero B]
    refine (tendsto_const_nhds.rpow ?_ (Or.inl hB.ne')).mul_const r
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  rwa [one_mul] at h

/-- Eventual root-rate bound from a shifted-tail geometric estimate: if $0 \le y_k \le C r^{k - N}$
($k \ge N$, $C > 0$, $r \ge 0$) and $r < r'$, then eventually $y_k^{1/k} \le r'$. -/
theorem eventually_rpow_inv_le_of_tail_geom {y : ℕ → ℝ} {N : ℕ} {C r r' : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hC : 0 < C) (hr0 : 0 ≤ r) (hr' : r < r')
    (hbound : ∀ k ≥ N, y k ≤ C * r ^ (k - N)) :
    ∀ᶠ k : ℕ in atTop, y k ^ ((1 : ℝ) / (k : ℝ)) ≤ r' := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · filter_upwards [eventually_ge_atTop (N + 1)] with k hk
    have hy0 : y k = 0 := le_antisymm
      ((hbound k (by omega)).trans_eq (by rw [zero_pow (by omega : k - N ≠ 0), mul_zero]))
      (hy_nn k (by omega))
    rw [hy0, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]; exact hr'.le
  · let B : ℝ := C / r ^ N; have hB_pos : 0 < B := div_pos hC (pow_pos hr_pos N)
    filter_upwards [eventually_ge_atTop (max N 1),
      (tendsto_order.mp (tendsto_rpow_inv_nat_mul_const (r := r) hB_pos)).2 r' hr'] with k hk hk_lt
    have hkN : N ≤ k := (le_max_left N 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    have hy_le : y k ≤ B * r ^ k := (hbound k hkN).trans_eq <| by
      rw [show r ^ k = r ^ N * r ^ (k - N) by rw [← pow_add, Nat.add_sub_of_le hkN]]
      dsimp only [B]; field_simp [(pow_pos hr_pos N).ne']
    refine (Real.rpow_le_rpow (hy_nn k hkN) hy_le (by positivity)).trans ?_
    rw [Real.mul_rpow hB_pos.le (pow_nonneg hr_pos.le k), ← Real.rpow_natCast r k,
      ← Real.rpow_mul hr_pos.le, mul_one_div_cancel (Nat.cast_pos.mpr (by omega)).ne',
      Real.rpow_one]
    exact hk_lt.le

/-- Normalized eventual root-rate bound $(y_k / D)^{1/k} \le r'$ for $D > 0$. -/
theorem eventually_rpow_inv_div_le_of_tail_geom {y : ℕ → ℝ} {N : ℕ} {C D r r' : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hC : 0 < C) (hD : 0 < D) (hr0 : 0 ≤ r) (hr' : r < r')
    (hbound : ∀ k ≥ N, y k ≤ C * r ^ (k - N)) :
    ∀ᶠ k : ℕ in atTop, (y k / D) ^ ((1 : ℝ) / (k : ℝ)) ≤ r' :=
  eventually_rpow_inv_le_of_tail_geom (fun k hk ↦ div_nonneg (hy_nn k hk) hD.le)
    (div_pos hC hD) hr0 hr' fun k hk ↦ by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hbound k hk) hD.le

/-- Normalized eventual root-rate bound for $D \ge 0$ when $D = 0 \implies \forall k \ge N,\,
y_k = 0$. -/
theorem eventually_rpow_inv_div_le_of_tail_geom_of_nonneg {y : ℕ → ℝ} {N : ℕ} {C D r r' : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hC : 0 < C) (hD : 0 ≤ D) (hD0 : D = 0 → ∀ k ≥ N, y k = 0)
    (hr0 : 0 ≤ r) (hr' : r < r') (hbound : ∀ k ≥ N, y k ≤ C * r ^ (k - N)) :
    ∀ᶠ k : ℕ in atTop, (y k / D) ^ ((1 : ℝ) / (k : ℝ)) ≤ r' := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · filter_upwards [eventually_ge_atTop (max N 1)] with k hk
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    rw [hD0 rfl k ((le_max_left N 1).trans hk), zero_div,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]; exact hr0.trans hr'.le
  · exact eventually_rpow_inv_div_le_of_tail_geom hy_nn hC hD_pos hr0 hr' hbound

/-- Eventual upper boundedness (`IsBoundedUnder`) of $y_k^{1/k}$ from a tail geometric bound. -/
theorem isBoundedUnder_rpow_inv_of_tail_geom {y : ℕ → ℝ} {N : ℕ} {C r : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hC : 0 < C) (hr0 : 0 ≤ r)
    (hbound : ∀ k ≥ N, y k ≤ C * r ^ (k - N)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ y k ^ ((1 : ℝ) / (k : ℝ))) :=
  isBoundedUnder_of_eventually_le <|
    eventually_rpow_inv_le_of_tail_geom hy_nn hC hr0 (lt_add_one r) hbound

/-- Co-boundedness below (`IsCoboundedUnder`) of $y_k^{1/k}$ when $y_k \ge 0$ for $k \ge N$. -/
theorem isCoboundedUnder_rpow_inv_of_nonneg {y : ℕ → ℝ} {N : ℕ} (hy_nn : ∀ k ≥ N, 0 ≤ y k) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ y k ^ ((1 : ℝ) / (k : ℝ))) :=
  IsCoboundedUnder.of_frequently_ge <|
    ((eventually_ge_atTop N).mono fun k hk ↦ Real.rpow_nonneg (hy_nn k hk) _).frequently

/-- Unnormalized `Filter.limsup` root-rate bound from shifted-tail geometric bounds. -/
theorem limsup_rpow_inv_le_of_forall_tail_geom {y : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hgeom : ∀ r' : ℝ, c < r' → r' < 1 → ∃ C > 0, ∀ k ≥ N, y k ≤ C * r' ^ (k - N)) :
    limsup (fun k : ℕ ↦ y k ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r' : ℝ := min (c + ε / 2) ((c + 1) / 2)
  have hr'_gt : c < r' := lt_min (by linarith) (by linarith)
  obtain ⟨C, hC, hbound⟩ := hgeom r' hr'_gt ((min_le_right _ _).trans_lt (by linarith))
  exact limsup_le_of_le (isCoboundedUnder_rpow_inv_of_nonneg hy_nn) <|
    eventually_rpow_inv_le_of_tail_geom hy_nn hC (hc0.trans hr'_gt.le)
      ((min_le_left _ _).trans_lt (by linarith)) hbound

/-- Normalized `Filter.limsup` root-rate bound for $D > 0$ from shifted-tail geometric bounds. -/
theorem limsup_rpow_inv_div_le_of_forall_tail_geom {y : ℕ → ℝ} {N : ℕ} {c D : ℝ}
    (hy_nn : ∀ k ≥ N, 0 ≤ y k) (hc0 : 0 ≤ c) (hc1 : c < 1) (hD : 0 < D)
    (hgeom : ∀ r' : ℝ, c < r' → r' < 1 → ∃ C > 0, ∀ k ≥ N, y k ≤ C * r' ^ (k - N)) :
    limsup (fun k : ℕ ↦ (y k / D) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_rpow_inv_le_of_forall_tail_geom (fun k hk ↦ div_nonneg (hy_nn k hk) hD.le) hc0 hc1
    fun r' hgt hlt ↦ let ⟨C, hC, hbound⟩ := hgeom r' hgt hlt
      ⟨C / D, div_pos hC hD, fun k hk ↦ by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hbound k hk) hD.le⟩

/-- Transfer of `IsBoundedUnder` for $k$-th roots under $0 \le a_k \le L b_k$ ($L > 0$). -/
theorem isBoundedUnder_rpow_inv_of_mul_le {a b : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (ha_nn : ∀ k ≥ N, 0 ≤ a k) (hb_nn : ∀ k ≥ N, 0 ≤ b k) (hL : 0 < L)
    (hle : ∀ k ≥ N, a k ≤ L * b k)
    (hBdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ b k ^ ((1 : ℝ) / (k : ℝ)))) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ a k ^ ((1 : ℝ) / (k : ℝ))) := by
  obtain ⟨M, hM⟩ := hBdd; let M' : ℝ := max M 0 + 1
  refine isBoundedUnder_of_eventually_le (a := M' + 1) ?_
  filter_upwards [eventually_ge_atTop N, hM, (tendsto_order.mp
    (tendsto_rpow_inv_nat_mul_const (r := M') hL)).2 (M' + 1) (lt_add_one M')] with k hk hbk hLt
  exact ((Real.rpow_le_rpow (ha_nn k hk) (hle k hk) (by positivity)).trans_eq
    (Real.mul_rpow hL.le (hb_nn k hk))).trans ((mul_le_mul_of_nonneg_left
      (hbk.trans ((le_max_left M 0).trans (by dsimp only [M']; linarith)))
      (Real.rpow_nonneg hL.le _)).trans hLt.le)

/-- Monotonicity of unnormalized `Filter.limsup` root rates under $0 \le a_k \le L b_k$. -/
theorem limsup_rpow_inv_le_of_mul_le {a b : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (ha_nn : ∀ k ≥ N, 0 ≤ a k) (hb_nn : ∀ k ≥ N, 0 ≤ b k) (hL : 0 < L)
    (hle : ∀ k ≥ N, a k ≤ L * b k)
    (hBdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ b k ^ ((1 : ℝ) / (k : ℝ)))) :
    limsup (fun k : ℕ ↦ a k ^ ((1 : ℝ) / (k : ℝ))) atTop ≤
      limsup (fun k : ℕ ↦ b k ^ ((1 : ℝ) / (k : ℝ))) atTop := by
  set Λ : ℝ := limsup (fun k : ℕ ↦ b k ^ ((1 : ℝ) / (k : ℝ))) atTop
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le
    (isCoboundedUnder_rpow_inv_of_nonneg ha_nn) ?_
  filter_upwards [eventually_ge_atTop N,
    eventually_lt_of_limsup_lt (by linarith : Λ < Λ + ε / 2) hBdd,
    (tendsto_order.mp (tendsto_rpow_inv_nat_mul_const (r := Λ + ε / 2) hL)).2 (Λ + ε)
      (by linarith)] with k hk hbk hLt
  exact ((Real.rpow_le_rpow (ha_nn k hk) (hle k hk) (by positivity)).trans_eq
    (Real.mul_rpow hL.le (hb_nn k hk))).trans
      ((mul_le_mul_of_nonneg_left hbk.le (Real.rpow_nonneg hL.le _)).trans hLt.le)

private lemma div_le_mul_div_of_mul_le {x y L a0 b0 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0)
    (h : x ≤ L * y) : x / a0 ≤ L * b0 / a0 * (y / b0) := by
  rw [show L * b0 / a0 * (y / b0) = L * y / a0 by field_simp [ha0.ne', hb0.ne']]
  exact div_le_div_of_nonneg_right h ha0.le

/-- Monotonicity of normalized `Filter.limsup` root rates under $0 \le a_k \le L b_k$. -/
theorem limsup_rpow_inv_div_le_of_mul_le {a b : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (ha_nn : ∀ k ≥ N, 0 ≤ a k) (hb_nn : ∀ k ≥ N, 0 ≤ b k) (hL : 0 < L)
    (hle : ∀ k ≥ N, a k ≤ L * b k) (ha0 : 0 < a 0) (hb0 : 0 < b 0)
    (hBdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (b k / b 0) ^ ((1 : ℝ) / (k : ℝ)))) :
    limsup (fun k : ℕ ↦ (a k / a 0) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤
      limsup (fun k : ℕ ↦ (b k / b 0) ^ ((1 : ℝ) / (k : ℝ))) atTop :=
  limsup_rpow_inv_le_of_mul_le (fun k hk ↦ div_nonneg (ha_nn k hk) ha0.le)
    (fun k hk ↦ div_nonneg (hb_nn k hk) hb0.le) (div_pos (mul_pos hL hb0) ha0)
    (fun k hk ↦ div_le_mul_div_of_mul_le ha0 hb0 (hle k hk)) hBdd

/-- Bi-Lipschitz invariance of normalized `Filter.limsup` root rates ($L_1 b_k \le a_k \le
L_2 b_k$ for $k \ge N$ with $L_1, L_2, a_0, b_0 > 0$). -/
theorem limsup_rpow_inv_eq_of_bilipschitz {a b : ℕ → ℝ} {N : ℕ} {L₁ L₂ : ℝ}
    (hb_nn : ∀ k ≥ N, 0 ≤ b k) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hlow : ∀ k ≥ N, L₁ * b k ≤ a k) (hup : ∀ k ≥ N, a k ≤ L₂ * b k)
    (ha0 : 0 < a 0) (hb0 : 0 < b 0)
    (hBdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (b k / b 0) ^ ((1 : ℝ) / (k : ℝ)))) :
    limsup (fun k : ℕ ↦ (a k / a 0) ^ ((1 : ℝ) / (k : ℝ))) atTop =
      limsup (fun k : ℕ ↦ (b k / b 0) ^ ((1 : ℝ) / (k : ℝ))) atTop :=
  have ha_nn : ∀ k ≥ N, 0 ≤ a k := fun k hk ↦ (mul_nonneg hL₁.le (hb_nn k hk)).trans (hlow k hk)
  le_antisymm (limsup_rpow_inv_div_le_of_mul_le ha_nn hb_nn hL₂ hup ha0 hb0 hBdd)
    (limsup_rpow_inv_div_le_of_mul_le hb_nn ha_nn (inv_pos.mpr hL₁)
      (fun k hk ↦ (le_inv_mul_iff₀ hL₁).mpr (hlow k hk)) hb0 ha0
      (isBoundedUnder_rpow_inv_of_mul_le (fun k hk ↦ div_nonneg (ha_nn k hk) ha0.le)
        (fun k hk ↦ div_nonneg (hb_nn k hk) hb0.le) (div_pos (mul_pos hL₂ hb0) ha0)
        (fun k hk ↦ div_le_mul_div_of_mul_le ha0 hb0 (hup k hk)) hBdd))

end RootRateLimsupTransfer

section TailAndersonTrajectories

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Sliding history window $(u_k, u_{k-1}, \dots, u_{k - d})$ of explicit depth $d \in \mathbb{N}$
extracted from $u : \mathbb{N} \to X$ at step $k$. -/
def andersonDepthWindow {X : Type*} (u : ℕ → X) (k d : ℕ) (j : Fin (d + 1)) : X := u (k - j.val)

lemma andersonDepthWindow_def {X : Type*} (u : ℕ → X) (k d : ℕ) :
    andersonDepthWindow u k d = fun j : Fin (d + 1) ↦ u (k - j.val) := rfl

@[simp, grind =]
lemma andersonDepthWindow_apply {X : Type*} (u : ℕ → X) (k d : ℕ) (j : Fin (d + 1)) :
    andersonDepthWindow u k d j = u (k - j.val) := rfl

@[simp, grind =]
lemma andersonDepthWindow_min_eq {X : Type*} (u : ℕ → X) (m k : ℕ) :
    andersonDepthWindow u k (min k m) = andersonWindow u m k := rfl

/-- Shifted-tail Anderson acceleration trajectory predicate with dynamic bounded depth: for all
$k \ge N$, $m_k \le \min(k, m)$, $\alpha_k$ satisfies `IsAndersonMinimizer`, and $u_{k+1}$ is
updated by `andersonStep`. -/
def IsTailAndersonTrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (G : E → E) (N m : ℕ)
    (mSeq : ℕ → ℕ) (β : ℕ → ℝ) (u : ℕ → E) (α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ) : Prop :=
  ∀ k : ℕ, N ≤ k → mSeq k ≤ min k m ∧
    IsAndersonMinimizer B (fun j ↦ andersonResidual G (andersonDepthWindow u k (mSeq k) j))
      (α k) ∧ u (k + 1) = andersonStep G (andersonDepthWindow u k (mSeq k)) (α k) (β k)

@[simp, grind =]
lemma isTailAndersonTrajectory_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {N m : ℕ}
    {mSeq : ℕ → ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ} :
    IsTailAndersonTrajectory B G N m mSeq β u α ↔
      ∀ k : ℕ, N ≤ k → mSeq k ≤ min k m ∧
        IsAndersonMinimizer B (fun j ↦ andersonResidual G (andersonDepthWindow u k (mSeq k) j))
          (α k) ∧ u (k + 1) = andersonStep G (andersonDepthWindow u k (mSeq k)) (α k) (β k) :=
  Iff.rfl

/-- Shifting the starting index forward preserves `IsTailAndersonTrajectory`. -/
lemma IsTailAndersonTrajectory.mono {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {N₁ N₂ m : ℕ}
    {mSeq : ℕ → ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ}
    (h : IsTailAndersonTrajectory B G N₁ m mSeq β u α) (hN : N₁ ≤ N₂) :
    IsTailAndersonTrajectory B G N₂ m mSeq β u α := fun k hk ↦ h k (hN.trans hk)

/-- Every full `IsAndersonTrajectory` is an `IsTailAndersonTrajectory` for any $N \ge 1$. -/
lemma IsAndersonTrajectory.isTailAndersonTrajectory {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {m : ℕ}
    {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsAndersonTrajectory B G m β u α) {N : ℕ} (hN : 1 ≤ N) :
    IsTailAndersonTrajectory B G N m (fun k ↦ min k m) β u α := fun k hk ↦
  let ⟨hmin, hstep⟩ := (isAndersonTrajectory_iff.mp h).2 k (hN.trans hk)
  ⟨le_rfl, hmin, hstep⟩

/-- Shifted-tail simplex-constrained Anderson (EDIIS) trajectory predicate with dynamic bounded
depth: for all $k \ge N$, $m_k \le \min(k, m)$, $\alpha_k$ satisfies
`IsSimplexAndersonMinimizer`, and $u_{k+1}$ is updated by `andersonStep`. -/
def IsTailSimplexAndersonTrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (G : E → E) (N m : ℕ)
    (mSeq : ℕ → ℕ) (β : ℕ → ℝ) (u : ℕ → E) (α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ) : Prop :=
  ∀ k : ℕ, N ≤ k → mSeq k ≤ min k m ∧
    IsSimplexAndersonMinimizer B (fun j ↦ andersonResidual G (andersonDepthWindow u k (mSeq k) j))
      (α k) ∧ u (k + 1) = andersonStep G (andersonDepthWindow u k (mSeq k)) (α k) (β k)

@[simp, grind =]
lemma isTailSimplexAndersonTrajectory_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {N m : ℕ}
    {mSeq : ℕ → ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ} :
    IsTailSimplexAndersonTrajectory B G N m mSeq β u α ↔
      ∀ k : ℕ, N ≤ k → mSeq k ≤ min k m ∧
        IsSimplexAndersonMinimizer B
          (fun j ↦ andersonResidual G (andersonDepthWindow u k (mSeq k) j)) (α k) ∧
        u (k + 1) = andersonStep G (andersonDepthWindow u k (mSeq k)) (α k) (β k) := Iff.rfl

/-- Shifting the starting index forward preserves `IsTailSimplexAndersonTrajectory`. -/
lemma IsTailSimplexAndersonTrajectory.mono {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {G : E → E} {N₁ N₂ m : ℕ}
    {mSeq : ℕ → ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ}
    (h : IsTailSimplexAndersonTrajectory B G N₁ m mSeq β u α) (hN : N₁ ≤ N₂) :
    IsTailSimplexAndersonTrajectory B G N₂ m mSeq β u α := fun k hk ↦ h k (hN.trans hk)

/-- Every full `IsSimplexAndersonTrajectory` is an `IsTailSimplexAndersonTrajectory` ($N \ge 1$). -/
lemma IsSimplexAndersonTrajectory.isTailSimplexAndersonTrajectory {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {G : E → E} {m : ℕ} {β : ℕ → ℝ} {u : ℕ → E} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (h : IsSimplexAndersonTrajectory B G m β u α) {N : ℕ} (hN : 1 ≤ N) :
    IsTailSimplexAndersonTrajectory B G N m (fun k ↦ min k m) β u α := fun k hk ↦
  let ⟨hmin, hstep⟩ := (isSimplexAndersonTrajectory_iff.mp h).2 k (hN.trans hk)
  ⟨le_rfl, hmin, hstep⟩

private noncomputable def tailPicardSeq : ℕ → ℝ | 0 => 5 | k + 1 => (1 / 2 : ℝ) ^ k

private lemma tailPicardSeq_step {k : ℕ} (hk : 1 ≤ k) :
    tailPicardSeq (k + 1) = andersonStep (fun x : ℝ ↦ x / 2)
      (andersonDepthWindow tailPicardSeq k 0) (Pi.single 0 1) 1 := by
  rcases k with _ | k'
  · omega
  · simp [andersonDepthWindow_apply, tailPicardSeq, pow_succ, div_eq_mul_inv]

private lemma const_two_step_false (haff : IsAffineWeight (Pi.single (0 : Fin 1) (1 : ℝ)))
    (hstep : (2 : ℝ) = andersonStep (fun x : ℝ ↦ x / 2)
      (andersonDepthWindow (fun _ ↦ (2 : ℝ)) 1 0) (Pi.single 0 1) 1) : False := by
  rw [andersonStep_one_eq_affineComb, affineComb_const (v := (1 : ℝ))
    (fun _ ↦ by norm_num [andersonDepthWindow_apply]) haff] at hstep
  norm_num at hstep

/-- Positive witness for `IsTailAndersonTrajectory` on $\mathbb{R}$ with $G(x) = x / 2$: jumps at
$k = 0$ ($u_1 = 1 \ne G(u_0) = 5/2$) and follows Anderson updates for all $k \ge 1$. -/
theorem exists_isTailAndersonTrajectory_not_full :
    ∃ (u : ℕ → ℝ) (α : ∀ _ : ℕ, Fin (0 + 1) → ℝ),
      IsTailAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 1
        (fun _ ↦ 0) (fun _ ↦ 1) u α ∧
      ∀ α' : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ,
        ¬ IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 (fun _ ↦ 1) u α' := by
  refine ⟨tailPicardSeq, fun _ ↦ Pi.single 0 1,
    fun k hk ↦ ⟨Nat.zero_le _, ⟨isAffineWeight_single_zero 0, fun α' hα' ↦ ?_⟩,
      tailPicardSeq_step hk⟩,
    fun _ hfull ↦ by
      have h1 := (isAndersonTrajectory_iff.mp hfull).1; norm_num [tailPicardSeq] at h1⟩
  have h0 : α' 0 = 1 := by simpa [isAffineWeight_iff] using hα'
  rw [affineComb_single_zero, affineComb_def, Fin.sum_univ_one, h0, one_smul]

/-- Negative non-tautology witness for `IsTailAndersonTrajectory` on $\mathbb{R}$. -/
theorem exists_not_isTailAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ _ : ℕ, Fin (0 + 1) → ℝ),
      ¬ IsTailAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 1
        (fun _ ↦ 0) (fun _ ↦ 1) u α :=
  ⟨fun _ ↦ 2, fun _ ↦ Pi.single 0 1, fun h ↦
    let ⟨_, hmin, hstep⟩ := h 1 le_rfl; const_two_step_false hmin.isAffineWeight hstep⟩

/-- Positive witness for `IsTailSimplexAndersonTrajectory` on $\mathbb{R}$ with $G(x) = x / 2$
that jumps at $k = 0$ and follows simplex-constrained updates for $k \ge 1$. -/
theorem exists_isTailSimplexAndersonTrajectory_not_full :
    ∃ (u : ℕ → ℝ) (α : ∀ _ : ℕ, Fin (0 + 1) → ℝ),
      IsTailSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 1
        (fun _ ↦ 0) (fun _ ↦ 1) u α ∧
      ∀ α' : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ,
        ¬ IsSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1
          (fun _ ↦ 1) u α' := by
  refine ⟨tailPicardSeq, fun _ ↦ Pi.single 0 1,
    fun k hk ↦ ⟨Nat.zero_le _, ⟨ProbabilityTheory.isProbDist_pi_single 0, fun α' hα' ↦ ?_⟩,
      tailPicardSeq_step hk⟩,
    fun _ hfull ↦ by
      have h1 := (isSimplexAndersonTrajectory_iff.mp hfull).1; norm_num [tailPicardSeq] at h1⟩
  have h0 : α' 0 = 1 := by simpa using hα'.sum_eq_one
  rw [affineComb_single_zero, affineComb_def, Fin.sum_univ_one, h0, one_smul]

/-- Negative non-tautology witness for `IsTailSimplexAndersonTrajectory` on $\mathbb{R}$. -/
theorem exists_not_isTailSimplexAndersonTrajectory :
    ∃ (u : ℕ → ℝ) (α : ∀ _ : ℕ, Fin (0 + 1) → ℝ),
      ¬ IsTailSimplexAndersonTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 1
        (fun _ ↦ 0) (fun _ ↦ 1) u α :=
  ⟨fun _ ↦ 2, fun _ ↦ Pi.single 0 1, fun h ↦
    let ⟨_, hmin, hstep⟩ := h 1 le_rfl; const_two_step_false hmin.isAffineWeight hstep⟩

end TailAndersonTrajectories

section TailC11Convergence

open Filter Topology

private lemma norm_sub_fixedPt_le_div_one_sub {E : Type*} [NormedAddCommGroup E]
    {G : E → E} {u uStar : E} (hFix : G uStar = uStar) {c : ℝ} (hc1 : c < 1)
    (hLip : ‖G u - G uStar‖ ≤ c * ‖u - uStar‖) :
    ‖u - uStar‖ ≤ ‖andersonResidual G u‖ / (1 - c) := by
  have h1 : ‖u - uStar‖ - ‖G u - G uStar‖ ≤ ‖(u - uStar) - (G u - G uStar)‖ := norm_sub_norm_le _ _
  rw [show (u - uStar) - (G u - G uStar) = -andersonResidual G u by
    rw [andersonResidual_apply, hFix]; abel, norm_neg] at h1
  rw [le_div_iff₀ (sub_pos.mpr hc1)]; linarith

private lemma norm_andersonResidual_le_one_add_mul {E : Type*} [NormedAddCommGroup E]
    {G : E → E} {u uStar : E} (hFix : G uStar = uStar) {c : ℝ}
    (hLip : ‖G u - G uStar‖ ≤ c * ‖u - uStar‖) :
    ‖andersonResidual G u‖ ≤ (1 + c) * ‖u - uStar‖ := by
  rw [show andersonResidual G u = (G u - G uStar) - (u - uStar) by
    rw [andersonResidual_apply, hFix]; abel]
  exact (norm_sub_le _ _).trans (by linarith)

section GeneralNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev IsTailBallC11 (G : E → E) (uStar : E) (r c a : ℝ) : Prop :=
  G uStar = uStar ∧ 0 < r ∧ 0 ≤ c ∧ c < 1 ∧ 0 ≤ a ∧
  (∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖) ∧
  (∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z) ∧
  (∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)

private abbrev IsTailStepHyp (G : E → E) (N m : ℕ) (mSeq : ℕ → ℕ) (Mα : ℝ)
    (u : ℕ → E) (α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ) : Prop :=
  ∀ k ≥ N,
    mSeq k ≤ min k m ∧ IsAffineWeight (α k) ∧ (∑ j : Fin (mSeq k + 1), |α k j| ≤ Mα) ∧
    ‖affineComb (fun j ↦ andersonResidual G (andersonDepthWindow u k (mSeq k) j)) (α k)‖ ≤
      ‖andersonResidual G (u k)‖ ∧
    u (k + 1) = andersonStep G (andersonDepthWindow u k (mSeq k)) (α k) 1

private lemma norm_affineComb_sub_le {d : ℕ} {v : Fin (d + 1) → E} {uStar : E}
    {α : Fin (d + 1) → ℝ} (hα : IsAffineWeight α) {M R : ℝ}
    (hM : ∑ j : Fin (d + 1), |α j| ≤ M) (hR : 0 ≤ R) (hv : ∀ j, ‖v j - uStar‖ ≤ R) :
    ‖affineComb v α - uStar‖ ≤ M * R := by
  rw [show affineComb v α - uStar = ∑ j : Fin (d + 1), α j • (v j - uStar) by
    simp only [affineComb_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      isAffineWeight_iff.mp hα, one_smul]]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
    ((Finset.sum_mul (Finset.univ : Finset (Fin (d + 1))) (fun j ↦ |α j|) R).symm ▸
      mul_le_mul_of_nonneg_right hM hR))
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private lemma tail_c11_one_step_quad {G : E → E} {uStar : E} {r c a Mα : ℝ}
    (hC : IsTailBallC11 G uStar r c a) {m k d : ℕ} (hd : d ≤ min k m)
    {u : ℕ → E} {αk : Fin (d + 1) → ℝ} (hα_aff : IsAffineWeight αk)
    (hα_l1 : ∑ j : Fin (d + 1), |αk j| ≤ Mα)
    (hα_comb : ‖affineComb (fun j ↦ andersonResidual G (andersonDepthWindow u k d j)) αk‖ ≤
      ‖andersonResidual G (u k)‖)
    (hu_next : u (k + 1) = andersonStep G (andersonDepthWindow u k d) αk 1)
    (hwin_ball : ∀ j : Fin (d + 1), andersonDepthWindow u k d j ∈ Metric.closedBall uStar r)
    (huBar_ball : affineComb (andersonDepthWindow u k d) αk ∈ Metric.closedBall uStar r)
    (huNext_ball : u (k + 1) ∈ Metric.closedBall uStar r) :
    ∃ j ≤ min k m, ‖andersonResidual G (u (k + 1))‖ ≤ c * ‖andersonResidual G (u k)‖ +
      a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2) * ‖andersonResidual G (u (k - j))‖ ^ 2 := by
  rcases hC with ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (d + 1) ↦ ‖andersonResidual G (u (k - j.val))‖) ⟨0, Finset.mem_univ 0⟩
  let uBar : E := affineComb (andersonDepthWindow u k d) αk
  have hsub : u (k + 1) - uBar =
      affineComb (fun j ↦ andersonResidual G (andersonDepthWindow u k d j)) αk := by
    rw [hu_next, andersonStep_eq_add_smul_residual, one_smul]; dsimp only [uBar]; abel
  refine ⟨jMax.val, (Nat.lt_succ_iff.mp jMax.isLt).trans hd, ?_⟩
  rw [show andersonResidual G (u (k + 1)) = (G (u (k + 1)) - G uBar) +
    (G uBar - affineComb (G ∘ andersonDepthWindow u k d) αk) by
      rw [andersonResidual_apply, hu_next, andersonStep_one_eq_affineComb]
      dsimp only [Function.comp_def]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((hLipG _ huNext_ball uBar huBar_ball).trans (hsub ▸ mul_le_mul_of_nonneg_left hα_comb hc0))
    ((norm_multi_point_affine_defect_le (convex_closedBall uStar r) hDiffG ha hLipDG
      (Metric.mem_closedBall_self hr.le) hwin_ball hα_aff hα_l1 huBar_ball
      (div_nonneg (norm_nonneg _) h1mc.le) fun j ↦
        (norm_sub_fixedPt_le_div_one_sub hFix hc1
          (hLipG _ (hwin_ball j) uStar (Metric.mem_closedBall_self hr.le))).trans
          (div_le_div_of_nonneg_right (hjMax j (Finset.mem_univ j)) h1mc.le)).trans_eq
      (by field_simp [h1mc.ne'])))

private lemma lift_tail_geom_prefix {f : ℕ → ℝ} {N K : ℕ} {cHat Ck : ℝ}
    (hNK : N ≤ K) (hcHat_pos : 0 < cHat) (hcHat_lt : cHat < 1) (hCk : 0 < Ck)
    (hf : ∀ k ≥ K, f k ≤ Ck * cHat ^ (k - K)) : ∃ C > 0, ∀ k ≥ N, f k ≤ C * cHat ^ (k - N) := by
  let Mp : ℝ := max ((Finset.Icc N K).sup' ⟨N, Finset.left_mem_Icc.mpr hNK⟩ f) 0 + 1
  have hpow_pos : 0 < cHat ^ (K - N) := pow_pos hcHat_pos (K - N)
  refine ⟨max (Ck * (cHat ^ (K - N))⁻¹) (Mp * (cHat ^ (K - N))⁻¹),
    lt_of_lt_of_le (mul_pos hCk (inv_pos.mpr hpow_pos)) (le_max_left _ _), fun k hk ↦ ?_⟩
  by_cases hkK : K ≤ k
  · have hpow : cHat ^ (k - N) = cHat ^ (K - N) * cHat ^ (k - K) := by
      rw [← pow_add, show K - N + (k - K) = k - N by omega]
    exact ((hf k hkK).trans_eq (by rw [hpow]; field_simp [hpow_pos.ne'])).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hcHat_pos.le _))
  · have hf_le : f k ≤ Mp := ((Finset.le_sup' (s := Finset.Icc N K) f
        (Finset.mem_Icc.mpr ⟨hk, by omega⟩)).trans (le_max_left _ 0)).trans
      (by dsimp only [Mp]; linarith)
    have h1 : 1 ≤ (cHat ^ (K - N))⁻¹ * cHat ^ (k - N) := (le_inv_mul_iff₀ hpow_pos).mpr
      (by simpa using pow_le_pow_of_le_one hcHat_pos.le hcHat_lt.le (by omega : k - N ≤ K - N))
    exact ((by simpa using hf_le : f k ≤ Mp * 1).trans
      ((mul_le_mul_of_nonneg_left h1 (by dsimp only [Mp]; positivity)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hcHat_pos.le _))

private lemma tail_c11_tendsto_geom_core {G : E → E} {uStar : E} {r c a Mα : ℝ}
    (hC : IsTailBallC11 G uStar r c a) (hMα : 1 ≤ Mα) {N m : ℕ} {mSeq : ℕ → ℕ}
    {u : ℕ → E} {α : ∀ k : ℕ, Fin (mSeq k + 1) → ℝ}
    (hu_tendsto : Tendsto u atTop (𝓝 uStar)) (hStep : IsTailStepHyp G N m mSeq Mα u α)
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    (∃ C > 0, ∀ k ≥ N, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ (k - N)) ∧
    (∃ C > 0, ∀ k ≥ N, ‖u k - uStar‖ ≤ C * cHat ^ (k - N)) := by
  have ⟨hFix, hr, hc0, hc1, _, hLipG, _, _⟩ := hC
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have hMα_pos : 0 < Mα := lt_of_lt_of_le zero_lt_one hMα
  have hcHat_pos : 0 < cHat := lt_of_le_of_lt hc0 hcHat_gt
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto)).2 (r / Mα)
      (div_pos hr hMα_pos)
  let K : ℕ := max N K₀
  have hball_K : ∀ k ≥ K, ‖u k - uStar‖ ≤ r / Mα := fun k hk ↦
    (hK₀ k ((le_max_right N K₀).trans hk)).le
  have hball_r : ∀ k ≥ K, u k ∈ Metric.closedBall uStar r := fun k hk ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hball_K k hk).trans (div_le_self hr.le hMα)
  have hres_tendsto : Tendsto (fun k ↦ ‖andersonResidual G (u k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto).const_mul (1 + c))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop K).mono fun k hk ↦
        norm_andersonResidual_le_one_add_mul hFix
          (hLipG _ (hball_r k hk) uStar (Metric.mem_closedBall_self hr.le)))
  have hrec : ∀ k ≥ K + m, ∃ j ≤ m, ‖andersonResidual G (u (k + 1))‖ ≤
      c * ‖andersonResidual G (u k)‖ + a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2) *
        ‖andersonResidual G (u (k - j))‖ ^ 2 := fun k hk ↦ by
    obtain ⟨hm_le, hα_aff, hα_l1, hα_comb, hu_next⟩ := hStep k (by omega)
    have hwin_K : ∀ j : Fin (mSeq k + 1), K ≤ k - j.val := fun j ↦ by
      have := (Nat.lt_succ_iff.mp j.isLt).trans (hm_le.trans (min_le_right k m)); omega
    have huBar_ball : affineComb (andersonDepthWindow u k (mSeq k)) (α k) ∈
        Metric.closedBall uStar r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_affineComb_sub_le hα_aff hα_l1 (div_nonneg hr.le hMα_pos.le)
        fun j ↦ hball_K _ (hwin_K j)).trans_eq (mul_div_cancel₀ r hMα_pos.ne')
    obtain ⟨j, hj, hstep⟩ := tail_c11_one_step_quad hC hm_le hα_aff hα_l1 hα_comb hu_next
      (fun j ↦ hball_r _ (hwin_K j)) huBar_ball (hball_r (k + 1) (by omega))
    exact ⟨j, hj.trans (min_le_right k m), hstep⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_geom_bound_of_tail_delayed_quadratic
    (fun _ _ ↦ norm_nonneg _) hres_tendsto hc0 hrec hcHat_gt hcHat_lt
  exact ⟨lift_tail_geom_prefix (le_max_left N K₀) hcHat_pos hcHat_lt hC₁_pos hC₁,
    lift_tail_geom_prefix (le_max_left N K₀) hcHat_pos hcHat_lt (div_pos hC₁_pos h1mc) fun k hk ↦
      ((norm_sub_fixedPt_le_div_one_sub hFix hc1
        (hLipG _ (hball_r k hk) uStar (Metric.mem_closedBall_self hr.le))).trans
        (div_le_div_of_nonneg_right (hC₁ k hk) h1mc.le)).trans_eq (by ring)⟩

section TailC11Common

variable {G : E → E} {uStar : E} (hFix : G uStar = uStar) {r c a Mα : ℝ}
  (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a) (hMα : 1 ≤ Mα)
  (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖G x - G y‖ ≤ c * ‖x - y‖)
  (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
  (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
  {N m : ℕ} {mSeq : ℕ → ℕ} {u : ℕ → E} {α : ∀ k, Fin (mSeq k + 1) → ℝ}
  (hStep : ∀ k ≥ N, mSeq k ≤ min k m ∧ IsAffineWeight (α k) ∧ (∑ j, |α k j| ≤ Mα) ∧
    ‖affineComb (fun j ↦ andersonResidual G (andersonDepthWindow u k (mSeq k) j)) (α k)‖ ≤
      ‖andersonResidual G (u k)‖ ∧
    u (k + 1) = andersonStep G (andersonDepthWindow u k (mSeq k)) (α k) 1)

include hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG hStep

/-- Convergent-tail R-linear geometric residual bound on a $C^{1,1}$ contraction. -/
theorem exists_norm_andersonResidual_le_geom_of_tendsto_tail_c11
    (hu_tendsto : Tendsto u atTop (𝓝 uStar)) {cHat : ℝ} (hcHat_gt : c < cHat)
    (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k ≥ N, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ (k - N) :=
  (tail_c11_tendsto_geom_core ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα hu_tendsto
    hStep hcHat_gt hcHat_lt).1

/-- Convergent-tail R-linear geometric distance bound on a $C^{1,1}$ contraction. -/
theorem exists_norm_sub_le_geom_of_tendsto_tail_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k ≥ N, ‖u k - uStar‖ ≤ C * cHat ^ (k - N) :=
  (tail_c11_tendsto_geom_core ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα hu_tendsto
    hStep hcHat_gt hcHat_lt).2

/-- Unconditional unnormalized residual root-rate bound $\limsup_k \|w(u_k)\|^{1/k} \le c$. -/
theorem limsup_root_rate_unnorm_le_of_tendsto_tail_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar)) :
    limsup (fun k : ℕ ↦ ‖andersonResidual G (u k)‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_rpow_inv_le_of_forall_tail_geom (N := N) (fun _ _ ↦ norm_nonneg _) hc0 hc1
    fun _ hgt hlt ↦ exists_norm_andersonResidual_le_geom_of_tendsto_tail_c11 hFix hr hc0 hc1 ha
      hMα hLipG hDiffG hLipDG hStep hu_tendsto hgt hlt

/-- Normalized residual root-rate bound $\limsup_k (\|w(u_k)\| / \|w(u_0)\|)^{1/k} \le c$. -/
theorem limsup_root_rate_le_of_tendsto_tail_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    (hw0 : andersonResidual G (u 0) ≠ 0) :
    limsup (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤
        c :=
  limsup_rpow_inv_div_le_of_forall_tail_geom (N := N) (fun _ _ ↦ norm_nonneg _) hc0 hc1
    (norm_pos_iff.mpr hw0) fun _ hgt hlt ↦
      exists_norm_andersonResidual_le_geom_of_tendsto_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG
        hLipDG hStep hu_tendsto hgt hlt

/-- Normalized distance root-rate bound $\limsup_k (\|u_k - u^*\| / \|u_0 - u^*\|)^{1/k} \le c$. -/
theorem limsup_dist_root_rate_le_of_tendsto_tail_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    (hu0 : u 0 ≠ uStar) :
    limsup (fun k : ℕ ↦ (‖u k - uStar‖ / ‖u 0 - uStar‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_rpow_inv_div_le_of_forall_tail_geom (N := N) (fun _ _ ↦ norm_nonneg _) hc0 hc1
    (norm_pos_iff.mpr (sub_ne_zero.mpr hu0)) fun _ hgt hlt ↦
      exists_norm_sub_le_geom_of_tendsto_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG hStep
        hu_tendsto hgt hlt

/-- Shifted-tail local convergence on a $C^{1,1}$ contraction when the initial window
$\{u_{N - j} : j \le \min(N, m)\}$ lies in $\overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$. -/
theorem tendsto_of_tail_c11
    (hInit : ∀ j ≤ min N m, u (N - j) ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    Tendsto u atTop (𝓝 uStar) := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have h1pc : 0 < 1 + c := by linarith
  have hMα_pos : 0 < Mα := lt_of_lt_of_le zero_lt_one hMα
  let δ₁ : ℝ := andersonC11Radius r c a Mα
  have hδ₁_pos : 0 < δ₁ := andersonC11Radius_pos hr hc0 hc1 ha hMα
  let R₀ : ℝ := (1 + c) * δ₁; have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have huStar_mem : uStar ∈ Metric.closedBall uStar r := Metric.mem_closedBall_self hr.le
  have hMα_R₀_le_r : Mα / (1 - c) * R₀ ≤ r := by
    have h := mul_le_mul_of_nonneg_left (min_le_left _ _ : δ₁ ≤ (1 - c) / (Mα * (1 + c)) * r)
      (mul_pos hMα_pos h1pc).le
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hMα_pos h1pc).ne'] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ h1mc, mul_comm r (1 - c)]
    exact (mul_assoc Mα (1 + c) δ₁).symm.trans_le h
  let C₂ : ℝ := a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2)
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₂_R₀_le : C₂ * R₀ ≤ (1 - c) / 2 := by
    have hmul : (a * (Mα ^ 2 + Mα) + 1) * (1 + c) * δ₁ ≤ (1 - c) ^ 3 :=
      (le_div_iff₀' (by positivity : 0 < (a * (Mα ^ 2 + Mα) + 1) * (1 + c))).mp (min_le_right _ _)
    have hnum : a * (Mα ^ 2 + Mα) * R₀ ≤ (1 - c) ^ 3 :=
      (by dsimp only [R₀]; nlinarith :
        a * (Mα ^ 2 + Mα) * R₀ ≤ (a * (Mα ^ 2 + Mα) + 1) * (1 + c) * δ₁).trans hmul
    dsimp only [C₂]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (1 - c) ^ 2)]
    linarith [show (1 - c) / 2 * (2 * (1 - c) ^ 2) = (1 - c) ^ 3 by ring]
  have hInit_ball : ∀ j ≤ min N m, u (N - j) ∈ Metric.closedBall uStar r := fun j hj ↦
    Metric.closedBall_subset_closedBall (andersonC11Radius_le hr.le hc0 hMα) (hInit j hj)
  have hInit_res : ∀ j ≤ min N m, ‖andersonResidual G (u (N - j))‖ ≤ R₀ := fun j hj ↦
    (norm_andersonResidual_le_one_add_mul hFix (hLipG _ (hInit_ball j hj) uStar huStar_mem)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hInit j hj) h1pc.le)
  have hInv : ∀ d : ℕ, u (N + d) ∈ Metric.closedBall uStar r ∧
      ‖andersonResidual G (u (N + d))‖ ≤ R₀ ∧
      (∀ d', d = d' + 1 → ∃ j ≤ m, ‖andersonResidual G (u (N + d' + 1))‖ ≤
        c * ‖andersonResidual G (u (N + d'))‖ +
          C₂ * ‖andersonResidual G (u (N + d' - j))‖ ^ 2) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | d'
      · exact ⟨by simpa using hInit_ball 0 (Nat.zero_le _),
          by simpa using hInit_res 0 (Nat.zero_le _), fun _ h ↦ absurd h (by omega)⟩
      · set k := N + d'
        obtain ⟨hm_le, hα_aff, hα_l1, hα_comb, hu_next⟩ := hStep k (Nat.le_add_right N d')
        have hlook : ∀ j ≤ min k m,
            u (k - j) ∈ Metric.closedBall uStar r ∧ ‖andersonResidual G (u (k - j))‖ ≤ R₀ :=
          fun j hj ↦ by
            by_cases hge : N ≤ k - j
            · rw [show k - j = N + (k - j - N) by omega]
              exact ⟨(ih _ (by omega)).1, (ih _ (by omega)).2.1⟩
            · rw [show k - j = N - (N - (k - j)) by omega]
              exact ⟨hInit_ball _ (by omega), hInit_res _ (by omega)⟩
        have hwin : ∀ j : Fin (mSeq k + 1), u (k - j.val) ∈ Metric.closedBall uStar r ∧
            ‖andersonResidual G (u (k - j.val))‖ ≤ R₀ := fun j ↦
          hlook j.val ((Nat.lt_succ_iff.mp j.isLt).trans hm_le)
        have hwin_dist : ∀ j : Fin (mSeq k + 1),
            ‖andersonDepthWindow u k (mSeq k) j - uStar‖ ≤ R₀ / (1 - c) := fun j ↦
          (norm_sub_fixedPt_le_div_one_sub hFix hc1 (hLipG _ (hwin j).1 uStar huStar_mem)).trans
            (div_le_div_of_nonneg_right (hwin j).2 h1mc.le)
        have huBar_ball : affineComb (andersonDepthWindow u k (mSeq k)) (α k) ∈
            Metric.closedBall uStar r := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (norm_affineComb_sub_le hα_aff hα_l1 (div_nonneg hR₀_nn h1mc.le) hwin_dist).trans
            ((by ring : Mα * (R₀ / (1 - c)) = Mα / (1 - c) * R₀).trans_le hMα_R₀_le_r)
        have huNext_ball : u (k + 1) ∈ Metric.closedBall uStar r := by
          rw [Metric.mem_closedBall, dist_eq_norm, hu_next, andersonStep_one_eq_affineComb, ← hFix]
          exact ((norm_affineComb_sub_le hα_aff hα_l1 (mul_nonneg hc0 (div_nonneg hR₀_nn h1mc.le))
            fun j ↦ (hLipG _ (hwin j).1 uStar huStar_mem).trans
              (mul_le_mul_of_nonneg_left (hwin_dist j) hc0)).trans
            (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (div_nonneg hR₀_nn h1mc.le) hc1.le)
              hMα_pos.le)).trans
            ((by ring : Mα * (R₀ / (1 - c)) = Mα / (1 - c) * R₀).trans_le hMα_R₀_le_r)
        obtain ⟨j, hj_le, hstep⟩ := tail_c11_one_step_quad ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG,
          hLipDG⟩ hm_le hα_aff hα_l1 hα_comb hu_next (fun j ↦ (hwin j).1) huBar_ball huNext_ball
        have hres_next : ‖andersonResidual G (u (k + 1))‖ ≤ R₀ := by
          have hxk : ‖andersonResidual G (u k)‖ ≤ R₀ := by simpa using (hwin 0).2
          have hsq : C₂ * ‖andersonResidual G (u (k - j))‖ ^ 2 ≤ ((1 - c) / 2) * R₀ := by
            rw [sq, ← mul_assoc]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (hlook j hj_le).2 hC₂_nn) (hlook j hj_le).2
              (norm_nonneg _) (mul_nonneg hC₂_nn hR₀_nn)).trans
              (mul_le_mul_of_nonneg_right hC₂_R₀_le hR₀_nn)
          have hsum := hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hxk hc0) hsq); nlinarith
        rw [show N + (d' + 1) = k + 1 by omega]
        refine ⟨huNext_ball, hres_next, fun d'' hd'' ↦ ?_⟩
        have hEq : d'' = d' := by omega
        subst hEq; exact ⟨j, hj_le.trans (min_le_right k m), hstep⟩
  have hRecDelay : ∀ k ≥ N + m, ∃ j ≤ m, ‖andersonResidual G (u (k + 1))‖ ≤
      ((1 + c) / 2) * ‖andersonResidual G (u (k - j))‖ := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k by omega)
    obtain ⟨j, hj_le, hstep⟩ := (hInv (d + 1)).2.2 d rfl
    obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le (show N ≤ N + d - j by omega)
    have hquad : C₂ * ‖andersonResidual G (u (N + d - j))‖ ^ 2 ≤
        ((1 - c) / 2) * ‖andersonResidual G (u (N + d - j))‖ := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hd₂ ▸ (hInv d₂).2.1) hC₂_nn).trans hC₂_R₀_le) (norm_nonneg _)
    rcases le_total ‖andersonResidual G (u (N + d))‖ ‖andersonResidual G (u (N + d - j))‖
      with hle | hge
    · exact ⟨j, hj_le, (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hle hc0) hquad)).trans_eq
        (by ring)⟩
    · exact ⟨0, Nat.zero_le m, by
        rw [Nat.sub_zero]
        exact (hstep.trans (add_le_add le_rfl (hquad.trans (mul_le_mul_of_nonneg_left hge
          (by linarith))))).trans_eq (by ring)⟩
  have hres_tendsto : Tendsto (fun k ↦ ‖andersonResidual G (u k)‖) atTop (𝓝 0) :=
    tendsto_zero_of_tail_delayed_contraction (fun _ _ ↦ norm_nonneg _)
      (by linarith) (by linarith) hRecDelay
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hres_tendsto.div_const (1 - c)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop N).mono fun k hk ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact norm_sub_fixedPt_le_div_one_sub hFix hc1 (hLipG _ (hInv d).1 uStar huStar_mem))

end TailC11Common

end GeneralNormedSpace

section HilbertTailSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isTailStepHyp_of_tailAnderson {G : H → H} {N m : ℕ} {mSeq : ℕ → ℕ}
    {u : ℕ → H} {α : ∀ k, Fin (mSeq k + 1) → ℝ} {Mα : ℝ}
    (hTraj : IsTailAndersonTrajectory (innerₗ H) G N m mSeq (fun _ ↦ 1) u α)
    (hWeights : ∀ k ≥ N, ∑ j, |α k j| ≤ Mα) : IsTailStepHyp G N m mSeq Mα u α := fun k hk ↦
  let ⟨hm, hmin, hs⟩ := hTraj k hk
  ⟨hm, hmin.isAffineWeight, hWeights k hk, by simpa using hmin.formNorm_affineComb_le_zero, hs⟩

private lemma isTailStepHyp_of_tailSimplex {G : H → H} {N m : ℕ} {mSeq : ℕ → ℕ}
    {u : ℕ → H} {α : ∀ k, Fin (mSeq k + 1) → ℝ}
    (hTraj : IsTailSimplexAndersonTrajectory (innerₗ H) G N m mSeq (fun _ ↦ 1) u α) :
    IsTailStepHyp G N m mSeq 1 u α := fun k hk ↦ by
  obtain ⟨hm, hmin, hs⟩ := hTraj k hk
  have hl1 : ∑ j, |α k j| ≤ 1 := by
    rw [show (∑ j, |α k j|) = ∑ j, α k j from
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hmin.nonneg j), hmin.isProbDist.sum_eq_one]
  exact ⟨hm, hmin.isAffineWeight, hl1, by simpa using hmin.formNorm_affineComb_le_zero, hs⟩

namespace IsTailAndersonTrajectory

variable {G : H → H} {N m : ℕ} {mSeq : ℕ → ℕ} {u : ℕ → H} {α : ∀ k, Fin (mSeq k + 1) → ℝ}
  (hTraj : IsTailAndersonTrajectory (innerₗ H) G N m mSeq (fun _ ↦ 1) u α)
  {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
  (ha : 0 ≤ a) (hMα : 1 ≤ Mα)
  (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖G x - G y‖ ≤ c * ‖x - y‖)
  (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
  (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
  (hWeights : ∀ k ≥ N, ∑ j, |α k j| ≤ Mα)

include hTraj hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG hWeights

/-- Convergent-tail geometric residual bound for an undamped `IsTailAndersonTrajectory`. -/
theorem exists_norm_andersonResidual_le_geom_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k ≥ N, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ (k - N) :=
  exists_norm_andersonResidual_le_geom_of_tendsto_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG
    hLipDG (isTailStepHyp_of_tailAnderson hTraj hWeights) hu_tendsto hcHat_gt hcHat_lt

/-- Unnormalized residual root-rate bound for a convergent undamped `IsTailAndersonTrajectory`. -/
theorem limsup_root_rate_unnorm_le_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar)) :
    limsup (fun k : ℕ ↦ ‖andersonResidual G (u k)‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_root_rate_unnorm_le_of_tendsto_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailAnderson hTraj hWeights) hu_tendsto

/-- Normalized residual root-rate bound for a convergent `IsTailAndersonTrajectory`. -/
theorem limsup_root_rate_le_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    (hw0 : andersonResidual G (u 0) ≠ 0) :
    limsup (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤
        c :=
  limsup_root_rate_le_of_tendsto_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailAnderson hTraj hWeights) hu_tendsto hw0

/-- Normalized distance root-rate bound for a convergent `IsTailAndersonTrajectory`. -/
theorem limsup_dist_root_rate_le_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    (hu0 : u 0 ≠ uStar) :
    limsup (fun k : ℕ ↦ (‖u k - uStar‖ / ‖u 0 - uStar‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_dist_root_rate_le_of_tendsto_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailAnderson hTraj hWeights) hu_tendsto hu0

/-- Small-window local convergence for an undamped `IsTailAndersonTrajectory`. -/
theorem tendsto_of_c11
    (hInit : ∀ j ≤ min N m, u (N - j) ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    Tendsto u atTop (𝓝 uStar) :=
  tendsto_of_tail_c11 hFix hr hc0 hc1 ha hMα hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailAnderson hTraj hWeights) hInit

end IsTailAndersonTrajectory

namespace IsTailSimplexAndersonTrajectory

variable {G : H → H} {N m : ℕ} {mSeq : ℕ → ℕ} {u : ℕ → H} {α : ∀ k, Fin (mSeq k + 1) → ℝ}
  (hTraj : IsTailSimplexAndersonTrajectory (innerₗ H) G N m mSeq (fun _ ↦ 1) u α)
  {uStar : H} (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
  (ha : 0 ≤ a)
  (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖G x - G y‖ ≤ c * ‖x - y‖)
  (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
  (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)

include hTraj hFix hr hc0 hc1 ha hLipG hDiffG hLipDG

/-- Convergent-tail geometric residual bound for an undamped `IsTailSimplexAndersonTrajectory`. -/
theorem exists_norm_andersonResidual_le_geom_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k ≥ N, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ (k - N) :=
  exists_norm_andersonResidual_le_geom_of_tendsto_tail_c11 hFix hr hc0 hc1 ha le_rfl hLipG hDiffG
    hLipDG (isTailStepHyp_of_tailSimplex hTraj) hu_tendsto hcHat_gt hcHat_lt

/-- Unnormalized residual root-rate bound for a convergent `IsTailSimplexAndersonTrajectory`. -/
theorem limsup_root_rate_unnorm_le_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar)) :
    limsup (fun k : ℕ ↦ ‖andersonResidual G (u k)‖ ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_root_rate_unnorm_le_of_tendsto_tail_c11 hFix hr hc0 hc1 ha le_rfl hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailSimplex hTraj) hu_tendsto

/-- Normalized residual root-rate bound for a convergent `IsTailSimplexAndersonTrajectory`. -/
theorem limsup_root_rate_le_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    (hw0 : andersonResidual G (u 0) ≠ 0) :
    limsup (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤
        c :=
  limsup_root_rate_le_of_tendsto_tail_c11 hFix hr hc0 hc1 ha le_rfl hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailSimplex hTraj) hu_tendsto hw0

/-- Normalized distance root-rate bound for a convergent `IsTailSimplexAndersonTrajectory`. -/
theorem limsup_dist_root_rate_le_of_tendsto_c11 (hu_tendsto : Tendsto u atTop (𝓝 uStar))
    (hu0 : u 0 ≠ uStar) :
    limsup (fun k : ℕ ↦ (‖u k - uStar‖ / ‖u 0 - uStar‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  limsup_dist_root_rate_le_of_tendsto_tail_c11 hFix hr hc0 hc1 ha le_rfl hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailSimplex hTraj) hu_tendsto hu0

/-- Small-window local convergence for an undamped `IsTailSimplexAndersonTrajectory`. -/
theorem tendsto_of_c11
    (hInit : ∀ j ≤ min N m, u (N - j) ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) :
    Tendsto u atTop (𝓝 uStar) :=
  tendsto_of_tail_c11 hFix hr hc0 hc1 ha le_rfl hLipG hDiffG hLipDG
    (isTailStepHyp_of_tailSimplex hTraj) hInit

end IsTailSimplexAndersonTrajectory

end HilbertTailSpecializations

end TailC11Convergence
