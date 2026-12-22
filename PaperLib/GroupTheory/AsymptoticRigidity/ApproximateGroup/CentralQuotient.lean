module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.NilpotentLie

/-!
# Central Quotients and Dichotomy for Connected Nilpotent Lie Groups

This module develops central quotients of a connected locally compact Hausdorff first-countable
nilpotent group `L` equipped with a `Group.GleasonFrame L`:

* `Group.LieSpace.central_quotient_lie_structure`: quotients by closed central exponential
  subgroups carry a `GleasonFrame` of dimension `dim L - dim V` and admit a local linear chart.
* `Group.LieSpace.exists_compact_central_or_real_central`: dichotomy into either a nontrivial
  compact central quotient (`ker exp ≠ 0`) or a closed central `ℝ`-line (`ker exp = 0`) whose
  quotient has no positive-dimensional compact central subgroup.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

namespace LieSpace

/-! ### Central Quotients: Local Charts, No Small Subgroups, and Dimension Formula -/

section CentralQuotient

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

private lemma oneParam_map_natMul {G : Type*} [Group G] [TopologicalSpace G]
    (γ : OneParam G) (n : ℕ) (s : ℝ) : γ ((n : ℝ) * s) = γ s ^ n := by
  induction n with
  | zero => simp [γ.map_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, γ.map_add, ih, pow_succ]

private lemma oneParam_map_intMul {G : Type*} [Group G] [TopologicalSpace G]
    (γ : OneParam G) (z : ℤ) (s : ℝ) : γ ((z : ℝ) * s) = γ s ^ z := by
  cases z with
  | ofNat n => simpa using oneParam_map_natMul γ n s
  | negSucc n =>
    have h : ((Int.negSucc n : ℤ) : ℝ) * s = -(((n + 1 : ℕ) : ℝ) * s) := by
      push_cast; ring
    rw [h, γ.map_neg, oneParam_map_natMul, zpow_negSucc]

private lemma exp_zsmul_zpow {D : GleasonFrame L} (z : ℤ) (x : LieSpace D) :
    exp ((z : ℝ) • x) = exp x ^ z := by
  rw [exp_smul, ← mul_one (z : ℝ), oneParam_map_intMul, ← exp_smul, one_smul]

/-- Local chart, no small subgroups, and exact Lie-algebra dimension drop for a quotient `L ⧸ N`
by a closed central subgroup `N = exp '' V` satisfying `exp X ∈ N ↔ X ∈ V` on a small ball. -/
theorem central_quotient_lie_structure [LocallyCompactSpace L] [FirstCountableTopology L]
    [ConnectedSpace L] (D : GleasonFrame L)
    {V : Submodule ℝ (LieSpace D)} (hV_cent : V ≤ centralLieSpace D)
    {N : Subgroup L} [N.Normal] (hN_closed : IsClosed (N : Set L))
    (hN_eq : (N : Set L) = exp '' (V : Set (LieSpace D)))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hN_ball : ∀ x ∈ Metric.ball (0 : LieSpace D) r₀, exp x ∈ N → x ∈ V) :
    let _ : T2Space (L ⧸ N) := t2Space_quotient_of_isClosed N hN_closed
    let _ : LocallyCompactSpace (L ⧸ N) := locallyCompactSpace_quotient N
    let _ : FirstCountableTopology (L ⧸ N) := firstCountableTopology_quotient N
    let _ : ConnectedSpace (L ⧸ N) :=
      QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
    ∃ (W : Submodule ℝ (LieSpace D)), IsCompl V W ∧
      (∃ r₂ : ℝ, 0 < r₂ ∧
        IsOpen ((QuotientGroup.mk' N ∘ exp) '' ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂)) ∧
        (1 : L ⧸ N) ∈ (QuotientGroup.mk' N ∘ exp) '' ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂) ∧
        Set.InjOn (QuotientGroup.mk' N ∘ exp) ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂) ∧
        (∀ S : Set (LieSpace D), IsOpen S →
          IsOpen ((QuotientGroup.mk' N ∘ exp) ''
            (S ∩ ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))))) ∧
      TopologicalGroup.HasNoSmallSubgroups (L ⧸ N) ∧
      ∀ D' : GleasonFrame (L ⧸ N),
        Module.finrank ℝ (LieSpace D') + Module.finrank ℝ V =
          Module.finrank ℝ (LieSpace D) := by
  let _ : T2Space (L ⧸ N) := t2Space_quotient_of_isClosed N hN_closed
  let _ : LocallyCompactSpace (L ⧸ N) := locallyCompactSpace_quotient N
  let _ : FirstCountableTopology (L ⧸ N) := firstCountableTopology_quotient N
  let π : L →* L ⧸ N := QuotientGroup.mk' N
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hπ_open : IsOpenMap π := QuotientGroup.isOpenMap_coe
  obtain ⟨r₁, logL, hr₁_pos, -, hBo, h1B, -, -, hlog_exp, -, hlog_cont, -⟩ :=
    exists_exp_localHomeomorph D
  let r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  have hr_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_r₁ : r ≤ r₁ := min_le_right _ _
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  -- Choose `r₂ > 0` so `(exp '' ball 0 r₂)⁻¹ * (exp '' ball 0 r₂) ⊆ exp '' ball 0 (r/2)`
  -- and `ball 0 (r/2) + ball 0 r₂ ⊆ ball 0 r`.
  have hB_half_open : IsOpen (exp '' Metric.ball (0 : LieSpace D) (r / 2)) := by
    have heq : exp '' Metric.ball (0 : LieSpace D) (r / 2) =
        (exp '' Metric.ball (0 : LieSpace D) r₁) ∩
          (logL ⁻¹' Metric.ball (0 : LieSpace D) (r / 2)) := by
      ext g
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx1 : x ∈ Metric.ball (0 : LieSpace D) r₁ :=
          Metric.ball_subset_ball (by linarith) hx
        refine ⟨⟨x, hx1, rfl⟩, ?_⟩
        change logL (exp x) ∈ Metric.ball 0 (r / 2)
        rwa [hlog_exp x (Metric.ball_subset_closedBall hx1)]
      · rintro ⟨⟨x, hx1, rfl⟩, hxlog⟩
        change logL (exp x) ∈ Metric.ball 0 (r / 2) at hxlog
        rw [hlog_exp x (Metric.ball_subset_closedBall hx1)] at hxlog
        exact ⟨x, hxlog, rfl⟩
    rw [heq]
    exact (hlog_cont.mono (Set.image_mono Metric.ball_subset_closedBall)).isOpen_inter_preimage
      hBo Metric.isOpen_ball
  have hB_half_nhds : exp '' Metric.ball (0 : LieSpace D) (r / 2) ∈ 𝓝 (1 : L) :=
    hB_half_open.mem_nhds ⟨0, Metric.mem_ball_self (by linarith), exp_zero⟩
  have hmul_cont : Continuous (fun p : LieSpace D × LieSpace D ↦ (exp p.1)⁻¹ * exp p.2) :=
    ((continuous_exp D).comp continuous_fst).inv.mul ((continuous_exp D).comp continuous_snd)
  have hpre_nhds : (fun p : LieSpace D × LieSpace D ↦ (exp p.1)⁻¹ * exp p.2) ⁻¹'
      (exp '' Metric.ball (0 : LieSpace D) (r / 2)) ∈ 𝓝 ((0 : LieSpace D), (0 : LieSpace D)) :=
    hmul_cont.continuousAt.preimage_mem_nhds (by simpa [exp_zero] using hB_half_nhds)
  rw [Metric.mem_nhds_iff] at hpre_nhds
  obtain ⟨ε, hε, hε_sub⟩ := hpre_nhds
  let r₂ : ℝ := min (r / 4) ε
  have hr₂_pos : 0 < r₂ := lt_min (by linarith) hε
  have hr₂_r : r₂ ≤ r / 4 := min_le_left _ _
  -- Helper: `π ∘ exp` is injective on `W ∩ ball 0 r₂`.
  have hinj : Set.InjOn (π ∘ exp) ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂) := by
    intro w₁ ⟨hw₁W, hw₁B⟩ w₂ ⟨hw₂W, hw₂B⟩ hEq
    have hmemN : (exp w₁)⁻¹ * exp w₂ ∈ N := by
      exact (QuotientGroup.eq).mp hEq
    have hprod_ball : (exp w₁)⁻¹ * exp w₂ ∈ exp '' Metric.ball (0 : LieSpace D) (r / 2) := by
      have hpair : (w₁, w₂) ∈ Metric.ball ((0 : LieSpace D), (0 : LieSpace D)) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.ball_subset_ball (min_le_right _ _) hw₁B,
          Metric.ball_subset_ball (min_le_right _ _) hw₂B⟩
      exact hε_sub hpair
    obtain ⟨v, hvB, hv_eq⟩ := hprod_ball
    have hv_r₀ : v ∈ Metric.ball (0 : LieSpace D) r₀ :=
      Metric.ball_subset_ball (by linarith) hvB
    have hvV : v ∈ V := hN_ball v hv_r₀ (hv_eq.symm ▸ hmemN)
    have hexp_eq : exp w₂ = exp (w₁ + v) := by
      rw [exp_add_of_central D w₁ v (hV_cent hvV), hv_eq]
      group
    have hw₁v_ball : w₁ + v ∈ Metric.closedBall (0 : LieSpace D) r₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hw₁B hvB
      calc ‖w₁ + v‖ ≤ ‖w₁‖ + ‖v‖ := norm_add_le w₁ v
        _ ≤ r₂ + r / 2 := by linarith
        _ ≤ r₁ := by linarith
    have hw₂_cb : w₂ ∈ Metric.closedBall (0 : LieSpace D) r₁ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw₂B)
    have hadd_eq : w₂ = w₁ + v := by
      rw [← hlog_exp w₂ hw₂_cb, ← hlog_exp (w₁ + v) hw₁v_ball, hexp_eq]
    have hv_in_W : v ∈ W := by
      have : v = w₂ - w₁ := by rw [hadd_eq]; abel
      rw [this]
      exact W.sub_mem hw₂W hw₁W
    have hv0 : v = 0 := by
      have hmem : v ∈ V ⊓ W := ⟨hvV, hv_in_W⟩
      rw [hVW.inf_eq_bot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    rw [hadd_eq, hv0, add_zero]
  -- Helper: `(π ∘ exp) '' (S ∩ (W ∩ ball 0 r₂))` is open in `L ⧸ N` for any open `S ⊆ LieSpace D`.
  have hopen_chart : ∀ S : Set (LieSpace D), IsOpen S →
      IsOpen ((π ∘ exp) '' (S ∩ ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))) := by
    intro S hSo
    -- Use the continuous linear projection `pW : LieSpace D →L[ℝ] LieSpace D` onto `W` along `V`.
    let eVW : (V × W) ≃ₗ[ℝ] LieSpace D := Submodule.prodEquivOfIsCompl V W hVW
    let pW_lin : LieSpace D →ₗ[ℝ] LieSpace D :=
      (W.subtype.comp (LinearMap.snd ℝ V W)).comp eVW.symm.toLinearMap
    let pV_lin : LieSpace D →ₗ[ℝ] LieSpace D :=
      (V.subtype.comp (LinearMap.fst ℝ V W)).comp eVW.symm.toLinearMap
    have hpW_cont : Continuous pW_lin := LinearMap.continuous_of_finiteDimensional pW_lin
    have hpV_cont : Continuous pV_lin := LinearMap.continuous_of_finiteDimensional pV_lin
    have hdecomp : ∀ x : LieSpace D, x = pW_lin x + pV_lin x := by
      intro x
      have h1 := eVW.apply_symm_apply x
      dsimp only [pW_lin, pV_lin]
      simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
      rw [add_comm]
      exact h1.symm
    have hpV_mem : ∀ x : LieSpace D, pV_lin x ∈ V := fun x ↦ (eVW.symm x).1.property
    have hpW_mem : ∀ x : LieSpace D, pW_lin x ∈ W := fun x ↦ (eVW.symm x).2.property
    have hpW_on_W : ∀ w ∈ W, pW_lin w = w := fun w hw ↦ by
      have hsymm : eVW.symm w = (0, ⟨w, hw⟩) := by
        apply eVW.injective
        rw [eVW.apply_symm_apply]
        change w = 0 + w
        exact (zero_add w).symm
      dsimp only [pW_lin]
      simp [hsymm]
    -- Define the open set `Ω ⊆ ball 0 r₁` of `x` with `pW x ∈ S ∩ ball 0 r₂`.
    let Ω : Set (LieSpace D) :=
      Metric.ball 0 r₁ ∩ pW_lin ⁻¹' (S ∩ Metric.ball 0 r₂)
    have hΩo : IsOpen Ω :=
      Metric.isOpen_ball.inter ((hSo.inter Metric.isOpen_ball).preimage hpW_cont)
    have hexpΩ_open : IsOpen (exp '' Ω) := by
      have heq : exp '' Ω = (exp '' Metric.ball (0 : LieSpace D) r₁) ∩ (logL ⁻¹' Ω) := by
        ext g
        constructor
        · rintro ⟨x, hxΩ, rfl⟩
          refine ⟨⟨x, hxΩ.1, rfl⟩, ?_⟩
          change logL (exp x) ∈ Ω
          rwa [hlog_exp x (Metric.ball_subset_closedBall hxΩ.1)]
        · rintro ⟨⟨x, hx1, rfl⟩, hxlog⟩
          change logL (exp x) ∈ Ω at hxlog
          rw [hlog_exp x (Metric.ball_subset_closedBall hx1)] at hxlog
          exact ⟨x, hxlog, rfl⟩
      rw [heq]
      exact (hlog_cont.mono (Set.image_mono Metric.ball_subset_closedBall)).isOpen_inter_preimage
        hBo hΩo
    have himg_eq : (π ∘ exp) '' (S ∩ ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂)) =
        π '' (exp '' Ω) := by
      ext q
      constructor
      · rintro ⟨w, ⟨hwS, hwW, hwB⟩, rfl⟩
        have hw1 : w ∈ Metric.ball (0 : LieSpace D) r₁ :=
          Metric.ball_subset_ball (by linarith) hwB
        have hwΩ : w ∈ Ω :=
          ⟨hw1, by change pW_lin w ∈ S ∩ Metric.ball 0 r₂; rw [hpW_on_W w hwW]; exact ⟨hwS, hwB⟩⟩
        exact ⟨exp w, ⟨w, hwΩ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, ⟨_, hxW_S, hxW_B⟩, rfl⟩, rfl⟩
        refine ⟨pW_lin x, ⟨hxW_S, hpW_mem x, hxW_B⟩, ?_⟩
        change π (exp (pW_lin x)) = π (exp x)
        conv_rhs => rw [hdecomp x, exp_add_of_central D (pW_lin x) (pV_lin x)
          (hV_cent (hpV_mem x))]
        rw [map_mul]
        have hker : π (exp (pV_lin x)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (by rw [← SetLike.mem_coe, hN_eq]; exact ⟨pV_lin x, hpV_mem x, rfl⟩)
        rw [hker, mul_one]
    rw [himg_eq]
    exact hπ_open _ hexpΩ_open
  have hUQ_open : IsOpen ((π ∘ exp) '' ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂)) := by
    simpa [Set.univ_inter] using hopen_chart Set.univ isOpen_univ
  have h1UQ : (1 : L ⧸ N) ∈ (π ∘ exp) '' ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂) :=
    ⟨0, ⟨W.zero_mem, Metric.mem_ball_self hr₂_pos⟩, by simp [exp_zero]⟩
  -- Prove `HasNoSmallSubgroups (L ⧸ N)` via `U₀ := (π ∘ exp) '' (W ∩ ball 0 (r₂/2))`.
  have hNSS : TopologicalGroup.HasNoSmallSubgroups (L ⧸ N) := by
    let U₀ : Set (L ⧸ N) :=
      (π ∘ exp) '' (Metric.ball (0 : LieSpace D) (r₂ / 2) ∩
        ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))
    have hU₀o : IsOpen U₀ := hopen_chart (Metric.ball 0 (r₂ / 2)) Metric.isOpen_ball
    have h1U₀ : (1 : L ⧸ N) ∈ U₀ :=
      ⟨0, ⟨Metric.mem_ball_self (by linarith), W.zero_mem, Metric.mem_ball_self hr₂_pos⟩,
        by simp [exp_zero]⟩
    refine ⟨U₀, hU₀o.mem_nhds h1U₀, fun H hHU₀ ↦ ?_⟩
    rw [Subgroup.eq_bot_iff_forall]
    intro h hhH
    by_contra hhne
    obtain ⟨w, ⟨hw_half, hwW, hw_r₂⟩, hw_eq⟩ := hHU₀ hhH
    have hw_ne0 : w ≠ 0 := by
      intro hw0; apply hhne; rw [← hw_eq, hw0]; simp [exp_zero]
    have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
    rw [Metric.mem_ball, dist_zero_right] at hw_half
    let k : ℕ := ⌊(r₂ / 2) / ‖w‖⌋₊ + 1
    have hk_gt : r₂ / 2 < (k : ℝ) * ‖w‖ := by
      have h1 := Nat.lt_floor_add_one ((r₂ / 2) / ‖w‖)
      have h2 : (r₂ / 2) / ‖w‖ < (k : ℝ) := by simpa [k, Nat.cast_add, Nat.cast_one] using h1
      exact (div_lt_iff₀ hwnorm_pos).mp h2
    have hk_lt : (k : ℝ) * ‖w‖ < r₂ := by
      have h1 : (⌊(r₂ / 2) / ‖w‖⌋₊ : ℝ) ≤ (r₂ / 2) / ‖w‖ :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hwnorm_pos))
      have h2 : (⌊(r₂ / 2) / ‖w‖⌋₊ : ℝ) * ‖w‖ ≤ r₂ / 2 := by
        calc (⌊(r₂ / 2) / ‖w‖⌋₊ : ℝ) * ‖w‖ ≤ ((r₂ / 2) / ‖w‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hwnorm_pos)
          _ = r₂ / 2 := div_mul_cancel₀ _ (ne_of_gt hwnorm_pos)
      have h3 : (k : ℝ) * ‖w‖ = (⌊(r₂ / 2) / ‖w‖⌋₊ : ℝ) * ‖w‖ + ‖w‖ := by
        dsimp only [k]; push_cast; ring
      linarith
    have hhk_mem : h ^ k ∈ U₀ := hHU₀ (H.pow_mem hhH k)
    obtain ⟨w', ⟨hw'_half, hw'W, hw'_r₂⟩, hw'_eq⟩ := hhk_mem
    have hkw_eq : (π ∘ exp) ((k : ℝ) • w) = (π ∘ exp) w' := by
      change π (exp ((k : ℝ) • w)) = π (exp w')
      rw [exp_nsmul_pow, map_pow]
      exact (congrArg (· ^ k) hw_eq).trans hw'_eq.symm
    have hkw_W : (k : ℝ) • w ∈ W := W.smul_mem (k : ℝ) hwW
    have hkw_ball : (k : ℝ) • w ∈ Metric.ball (0 : LieSpace D) r₂ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg k)]
      exact hk_lt
    have heq_w : (k : ℝ) • w = w' := hinj ⟨hkw_W, hkw_ball⟩ ⟨hw'W, hw'_r₂⟩ hkw_eq
    rw [Metric.mem_ball, dist_zero_right] at hw'_half
    have hnorm_eq : ‖w'‖ = (k : ℝ) * ‖w‖ := by
      rw [← heq_w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    linarith
  -- Step 4: For any `D' : GleasonFrame (L ⧸ N)`, `dπ : LieSpace D →ₗ[ℝ] LieSpace D'` is surjective
  -- with kernel `V`, giving `finrank (LieSpace D') + finrank V = finrank (LieSpace D)`.
  refine ⟨W, hVW, ⟨r₂, hr₂_pos, hUQ_open, h1UQ, hinj, hopen_chart⟩, hNSS, fun D' ↦ ?_⟩
  let dπ_fun : LieSpace D → LieSpace D' := fun x ↦
    ⟨{ toFun := fun t ↦ π (x.val t)
       map_add' := fun a b ↦ by rw [x.val.map_add, map_mul]
       continuous' := hπ_cont.comp x.val.continuous }⟩
  have hdπ_smul : ∀ (c : ℝ) (x : LieSpace D), dπ_fun (c • x) = c • dπ_fun x := by
    intro c x
    apply LieSpace.ext
    ext t
    rfl
  have hdπ_add : ∀ x y : LieSpace D, dπ_fun (x + y) = dπ_fun x + dπ_fun y := by
    intro x y
    let M : ℝ := ‖x‖ + ‖y‖ + ‖dπ_fun x‖ + ‖dπ_fun y‖ + 1
    have hMpos : 0 < M := by positivity
    let δ₀ : ℝ := min (D.δ / 2) (D'.δ / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [D.δ_pos]) (by linarith [D'.δ_pos])
    have hsmall : ∀ t : ℝ, M * |t| < δ₀ → (dπ_fun (x + y)).val t = (dπ_fun x + dπ_fun y).val t := by
      intro t ht
      have ht1 : (‖x‖ + ‖y‖) * |t| < D.δ / 2 := by
        have h1 : (‖x‖ + ‖y‖) * |t| ≤ M * |t| :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [M]; linarith [norm_nonneg (dπ_fun x), norm_nonneg (dπ_fun y)])
            (abs_nonneg t)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le ht (min_le_left _ _))
      have ht2 : (‖dπ_fun x‖ + ‖dπ_fun y‖) * |t| < D'.δ / 2 := by
        have h1 : (‖dπ_fun x‖ + ‖dπ_fun y‖) * |t| ≤ M * |t| :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [M]; linarith [norm_nonneg x, norm_nonneg y])
            (abs_nonneg t)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le ht (min_le_right _ _))
      have hlim1 := (hπ_cont.continuousAt.tendsto).comp (tendsto_trotter_pow_small D x y ht1)
      have hlim2 := tendsto_trotter_pow_small D' (dπ_fun x) (dπ_fun y) ht2
      have hfun_eq : (fun n : ℕ ↦ π ((x.val (t / ((n + 1 : ℕ) : ℝ)) *
          y.val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))) =
          (fun n : ℕ ↦ ((dπ_fun x).val (t / ((n + 1 : ℕ) : ℝ)) *
            (dπ_fun y).val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) := by
        funext n
        rw [map_pow, map_mul]
        rfl
      have hlim1' : Tendsto (fun n : ℕ ↦ ((dπ_fun x).val (t / ((n + 1 : ℕ) : ℝ)) *
          (dπ_fun y).val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))
          atTop (𝓝 ((dπ_fun (x + y)).val t)) := by
        change Tendsto _ atTop (𝓝 (π ((x + y).val t)))
        simpa only [Function.comp_def, hfun_eq] using hlim1
      exact tendsto_nhds_unique hlim1' hlim2
    apply LieSpace.ext
    ext t
    obtain ⟨m, hm⟩ := exists_nat_gt (M * |t| / δ₀)
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have htm : M * |t / ((m + 1 : ℕ) : ℝ)| < δ₀ := by
      rw [abs_div, abs_of_pos hmpos, mul_div_assoc', div_lt_iff₀ hmpos]
      have h1 := (div_lt_iff₀ hδ₀_pos).mp hm
      have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      nlinarith
    have hst := hsmall (t / ((m + 1 : ℕ) : ℝ)) htm
    have hmul_t : ((m + 1 : ℕ) : ℝ) * (t / ((m + 1 : ℕ) : ℝ)) = t := by
      field_simp [ne_of_gt hmpos]
    have hpow1 : (dπ_fun (x + y)).val t =
        ((dπ_fun (x + y)).val (t / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by
      rw [← oneParam_map_natMul, hmul_t]
    have hpow2 : (dπ_fun x + dπ_fun y).val t =
        ((dπ_fun x + dπ_fun y).val (t / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by
      rw [← oneParam_map_natMul, hmul_t]
    rw [hpow1, hpow2, hst]
  let dπ : LieSpace D →ₗ[ℝ] LieSpace D' :=
    { toFun := dπ_fun
      map_add' := hdπ_add
      map_smul' := fun c x ↦ hdπ_smul c x }
  -- Kernel of `dπ` is `V`.
  have hker : LinearMap.ker dπ = V := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx0
      obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ / r₀)
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      let t : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have ht_pos : 0 < t := one_div_pos.mpr hmpos
      have htx_ball : t • x ∈ Metric.ball (0 : LieSpace D) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have h1 := (div_lt_iff₀ hr₀_pos).mp hm
        have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        dsimp only [t]
        rw [one_div_mul_eq_div, div_lt_iff₀ hmpos]
        nlinarith
      have hmemN : exp (t • x) ∈ N := by
        have hval : π (x.val t) = 1 :=
          congrFun (congrArg (fun z : LieSpace D' ↦ (z.val : ℝ → L ⧸ N)) hx0) t
        rw [exp_smul]
        exact (QuotientGroup.eq_one_iff _).mp hval
      have htxV : t • x ∈ V := hN_ball (t • x) htx_ball hmemN
      have h1 : t⁻¹ • (t • x) = x := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
      rw [← h1]
      exact V.smul_mem t⁻¹ htxV
    · intro hxV
      apply LieSpace.ext
      ext t
      change π (x.val t) = 1
      rw [← exp_smul]
      exact (QuotientGroup.eq_one_iff _).mpr
        (by rw [← SetLike.mem_coe, hN_eq]; exact ⟨t • x, V.smul_mem t hxV, rfl⟩)
  -- Surjectivity of `dπ` via unique square roots in `D'` and the local chart `W ∩ ball 0 r₂`.
  have hsurj : Function.Surjective dπ := by
    intro y
    obtain ⟨r_sq, hr_sq_pos, -, hsq⟩ := D'.exists_unique_sqrt
    -- Shrink `r₂` to `r₃ ≤ r₂` so that `(π ∘ exp) '' (W ∩ ball 0 r₃)` has `gleasonNorm < r_sq`.
    have hgle_nhds : {q : L ⧸ N | gleasonNorm D'.U₀ q < r_sq} ∈ 𝓝 (1 : L ⧸ N) := by
      have hsub : {q : L ⧸ N | escapeNorm D'.U₀ q < r_sq} ⊆
          {q : L ⧸ N | gleasonNorm D'.U₀ q < r_sq} :=
        fun q hq ↦ lt_of_le_of_lt (gleasonNorm_le_escapeNorm _ _) hq
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / r_sq)
      have hmpos : 0 < m + 1 := Nat.succ_pos m
      have hpow_nhds : {q : L ⧸ N | ∀ j < m + 1, q ^ j ∈ D'.U₀} ∈ 𝓝 (1 : L ⧸ N) := by
        have h1 : ∀ j ∈ Finset.range (m + 1), {q : L ⧸ N | q ^ j ∈ D'.U₀} ∈ 𝓝 (1 : L ⧸ N) :=
          fun j _ ↦ (continuous_pow j).continuousAt.preimage_mem_nhds
            (by simpa [one_pow] using D'.mem_nhds_U₀)
        have hinter : (⋂ j ∈ Finset.range (m + 1), {q : L ⧸ N | q ^ j ∈ D'.U₀}) ∈ 𝓝 (1 : L ⧸ N) :=
          (Filter.biInter_finset_mem _).mpr h1
        refine Filter.mem_of_superset hinter fun q hq j hj ↦ ?_
        exact Set.mem_iInter₂.mp hq j (Finset.mem_range.mpr hj)
      refine Filter.mem_of_superset hpow_nhds fun q hq ↦ hsub ?_
      have hesc := escapeNorm_le_inv_of_forall_lt hmpos hq
      have hlt : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < r_sq := by
        have hmR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hmR]
        have h1 := (div_lt_iff₀ hr_sq_pos).mp hm
        have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        nlinarith
      exact lt_of_le_of_lt hesc hlt
    have hpre_sq : (π ∘ exp) ⁻¹' {q : L ⧸ N | gleasonNorm D'.U₀ q < r_sq} ∈ 𝓝 (0 : LieSpace D) :=
      (hπ_cont.comp (continuous_exp D)).continuousAt.preimage_mem_nhds
        (by simpa [exp_zero] using hgle_nhds)
    obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp hpre_sq
    let r₄ : ℝ := min r₂ r₃
    have hr₄_pos : 0 < r₄ := lt_min hr₂_pos hr₃_pos
    let U₄ : Set (L ⧸ N) :=
      (π ∘ exp) '' (Metric.ball (0 : LieSpace D) r₄ ∩
        ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))
    have hU₄o : IsOpen U₄ := hopen_chart (Metric.ball 0 r₄) Metric.isOpen_ball
    have h1U₄ : (1 : L ⧸ N) ∈ U₄ :=
      ⟨0, ⟨Metric.mem_ball_self hr₄_pos, W.zero_mem, Metric.mem_ball_self hr₂_pos⟩,
        by simp [exp_zero]⟩
    have hy_pre : (y.val : ℝ → L ⧸ N) ⁻¹' (U₄ ∩ {q : L ⧸ N | gleasonNorm D'.U₀ q < r_sq}) ∈
        𝓝 (0 : ℝ) := by
      refine (y.val.continuous.continuousAt (x := (0 : ℝ))).preimage_mem_nhds ?_
      rw [y.val.map_zero]
      exact Filter.inter_mem (hU₄o.mem_nhds h1U₄) hgle_nhds
    obtain ⟨ε, hε_pos, hε_sub'⟩ := Metric.mem_nhds_iff.mp hy_pre
    let t₀ : ℝ := ε / 2
    have ht₀_pos : 0 < t₀ := by positivity
    have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp only [t₀]; linarith
    obtain ⟨w₀, ⟨hw₀_r₄, hw₀W, -⟩, hw₀_eq⟩ := (hε_sub' ht₀_mem).1
    have hdyadic : ∀ n : ℕ, π (exp (((1 / (2 : ℝ) ^ n)) • w₀)) = y.val (t₀ / (2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simpa using hw₀_eq
      | succ n ih =>
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        have hnorm_w : ((1 / (2 : ℝ) ^ (n + 1)) • w₀) ∈ Metric.ball (0 : LieSpace D) r₃ := by
          rw [Metric.mem_ball, dist_zero_right] at hw₀_r₄ ⊢
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h2pos)]
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.one_le_two_pow
          have hdiv_le : 1 / (2 : ℝ) ^ (n + 1) ≤ 1 := div_le_one_of_le₀ h2ge1 (le_of_lt h2pos)
          have h1 : (1 / (2 : ℝ) ^ (n + 1)) * ‖w₀‖ ≤ 1 * ‖w₀‖ :=
            mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg w₀)
          linarith [min_le_right r₂ r₃]
        have hgn1 : gleasonNorm D'.U₀ (π (exp ((1 / (2 : ℝ) ^ (n + 1)) • w₀))) < r_sq :=
          hr₃_sub hnorm_w
        have ht_mem : t₀ / (2 : ℝ) ^ (n + 1) ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos ht₀_pos h2pos)]
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.one_le_two_pow
          have : t₀ / (2 : ℝ) ^ (n + 1) ≤ t₀ := div_le_self (le_of_lt ht₀_pos) h2ge1
          dsimp only [t₀] at this ⊢; linarith
        have hgn2 : gleasonNorm D'.U₀ (y.val (t₀ / (2 : ℝ) ^ (n + 1))) < r_sq :=
          (hε_sub' ht_mem).2
        refine hsq _ _ hgn1 hgn2 ?_
        have hsq1 : (π (exp ((1 / (2 : ℝ) ^ (n + 1)) • w₀))) ^ 2 =
            π (exp ((1 / (2 : ℝ) ^ n) • w₀)) := by
          rw [← map_pow, ← exp_nsmul_pow, smul_smul]
          congr 2
          push_cast; rw [pow_succ]; field_simp
        have hsq2 : (y.val (t₀ / (2 : ℝ) ^ (n + 1))) ^ 2 = y.val (t₀ / (2 : ℝ) ^ n) := by
          rw [← oneParam_map_natMul]
          congr 1
          push_cast; rw [pow_succ]; field_simp
        rw [hsq1, hsq2, ih]
    refine ⟨t₀⁻¹ • w₀, ?_⟩
    apply LieSpace.ext
    ext t
    change π ((t₀⁻¹ • w₀).val t) = y.val t
    rw [← exp_smul, smul_smul]
    have hcont1 : Continuous (fun s : ℝ ↦ π (exp ((s * t₀⁻¹) • w₀))) :=
      hπ_cont.comp ((continuous_exp D).comp
        ((continuous_id.mul continuous_const).smul continuous_const))
    have hlim1 : Tendsto (fun k : ℕ ↦
        π (exp ((((((⌊(t / t₀) * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) * t₀) * t₀⁻¹) • w₀)))
        atTop (𝓝 (π (exp ((t * t₀⁻¹) • w₀)))) := by
      have htend := (tendsto_dyadic_floor (t / t₀)).mul_const t₀
      have hsimp : (t / t₀) * t₀ = t := div_mul_cancel₀ t (ne_of_gt ht₀_pos)
      rw [hsimp] at htend
      exact (hcont1.continuousAt.tendsto).comp htend
    have hlim2 : Tendsto (fun k : ℕ ↦
        y.val (((((⌊(t / t₀) * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) * t₀)))
        atTop (𝓝 (y.val t)) := by
      have htend := (tendsto_dyadic_floor (t / t₀)).mul_const t₀
      have hsimp : (t / t₀) * t₀ = t := div_mul_cancel₀ t (ne_of_gt ht₀_pos)
      rw [hsimp] at htend
      exact (y.val.continuous.continuousAt.tendsto).comp htend
    have hfun : ∀ k : ℕ,
        π (exp ((((((⌊(t / t₀) * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) * t₀) * t₀⁻¹) • w₀)) =
        y.val ((((⌊(t / t₀) * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) * t₀) := by
      intro k
      set z : ℤ := ⌊(t / t₀) * (2 : ℝ) ^ k⌋
      have h1 : (((z : ℝ) / (2 : ℝ) ^ k) * t₀) * t₀⁻¹ = (z : ℝ) * (1 / (2 : ℝ) ^ k) := by
        field_simp [ne_of_gt ht₀_pos]
      have h2 : ((z : ℝ) / (2 : ℝ) ^ k) * t₀ = (z : ℝ) * (t₀ / (2 : ℝ) ^ k) := by ring
      rw [h1, h2, mul_smul, exp_zsmul_zpow, map_zpow, hdyadic k, ← oneParam_map_intMul]
    simp_rw [hfun] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hrange : LinearMap.range dπ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker dπ
  rw [hrange, finrank_top, hker] at hrn
  exact hrn

end CentralQuotient

/-! ### Dichotomy: Nontrivial Compact Central Quotient vs Closed Central `ℝ`-Line -/

section Dichotomy

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

/-- **Structure Dichotomy for Positive-Dimensional Connected Nilpotent Lie Groups**:
either `L` admits a nontrivial compact central subgroup `N = exp '' V` (`0 < dim V`) satisfying
the local chart hypothesis, OR `ker (exp|_{centralLieSpace D}) = 0` and there exists a closed
central subgroup `R₁ = exp '' (ℝ • v)` topologically isomorphic to `(ℝ, +)` such that every
compact central subgroup of `L ⧸ R₁` is 0-dimensional (contains no nontrivial 1-parameter
subgroup). -/
theorem exists_compact_central_or_real_central [LocallyCompactSpace L] [FirstCountableTopology L]
    [ConnectedSpace L] (D : GleasonFrame L) {s : ℕ} (hnil : IsNilpotentOfStep L s)
    (hdim : 0 < Module.finrank ℝ (LieSpace D)) :
    (∃ (V : Submodule ℝ (LieSpace D)) (N : Subgroup L) (_ : N.Normal) (r₀ : ℝ),
      0 < Module.finrank ℝ V ∧ V ≤ centralLieSpace D ∧ N ≤ Subgroup.center L ∧
      IsCompact (N : Set L) ∧ (N : Set L) = exp '' (V : Set (LieSpace D)) ∧ 0 < r₀ ∧
      (∀ x ∈ Metric.ball (0 : LieSpace D) r₀, exp x ∈ N → x ∈ V)) ∨
    (∃ (v : LieSpace D) (R₁ : Subgroup L) (_ : R₁.Normal) (r₀ : ℝ),
      v ∈ centralLieSpace D ∧ v ≠ 0 ∧ R₁ ≤ Subgroup.center L ∧ IsClosed (R₁ : Set L) ∧
      (R₁ : Set L) = exp '' (Submodule.span ℝ ({v} : Set (LieSpace D)) : Set (LieSpace D)) ∧
      0 < r₀ ∧
      (∀ x ∈ Metric.ball (0 : LieSpace D) r₀,
        exp x ∈ R₁ → x ∈ Submodule.span ℝ ({v} : Set (LieSpace D))) ∧
      Topology.IsClosedEmbedding (fun t : ℝ ↦ exp (t • v)) ∧
      ∀ (hR₁_closed : IsClosed (R₁ : Set L)),
        let _ : T2Space (L ⧸ R₁) := t2Space_quotient_of_isClosed R₁ hR₁_closed
        ∀ (D₁ : GleasonFrame (L ⧸ R₁)) (T₁ : Subgroup (L ⧸ R₁)),
          T₁ ≤ Subgroup.center (L ⧸ R₁) → IsCompact (T₁ : Set (L ⧸ R₁)) →
          ∀ y : LieSpace D₁, (∀ t : ℝ, exp (t • y) ∈ T₁) → y = 0) := by
  obtain ⟨r₁, logL, hr₁_pos, -, hBo, h1B, -, -, hlog_exp, hexp_log, hlog_cont, -⟩ :=
    exists_exp_localHomeomorph D
  let E := centralLieSpace D
  let Γ : Set (LieSpace D) := {x : LieSpace D | x ∈ E ∧ exp x = 1}
  by_cases hΓ : ∃ γ ∈ Γ, γ ≠ 0
  · -- Case 1: `Γ ≠ {0}`, so `V := span ℝ Γ` has `0 < dim V` and `N := exp '' V` is compact central.
    left
    let V : Submodule ℝ (LieSpace D) := Submodule.span ℝ Γ
    have hV_le_E : V ≤ E := Submodule.span_le.mpr fun _ h ↦ h.1
    obtain ⟨γ₀, hγ₀Γ, hγ₀ne⟩ := hΓ
    have hV_pos : 0 < Module.finrank ℝ V := by
      have hne : Nontrivial V := ⟨⟨⟨γ₀, Submodule.subset_span hγ₀Γ⟩, 0,
        fun h ↦ hγ₀ne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    let N : Subgroup L :=
      { carrier := exp '' (V : Set (LieSpace D))
        one_mem' := ⟨0, V.zero_mem, exp_zero⟩
        mul_mem' := by
          rintro _ _ ⟨x, hxV, rfl⟩ ⟨y, hyV, rfl⟩
          exact ⟨x + y, V.add_mem hxV hyV, exp_add_of_central D x y (hV_le_E hyV)⟩
        inv_mem' := by
          rintro _ ⟨x, hxV, rfl⟩
          exact ⟨-x, V.neg_mem hxV, exp_neg x⟩ }
    have hN_cent : N ≤ Subgroup.center L := by
      rintro _ ⟨x, hxV, rfl⟩
      simpa using hV_le_E hxV 1
    have hN_norm : N.Normal := Subgroup.normal_of_le_center hN_cent
    -- Compactness of `N = exp '' V`: pick a finite `ℝ`-basis of `V` inside `Γ` and reduce mod `ℤ`.
    have hN_comp : IsCompact (N : Set L) := by
      let ΓV : Set V := (Subtype.val : V → LieSpace D) ⁻¹' Γ
      have hspan_ΓV : Submodule.span ℝ ΓV = ⊤ := by
        apply Submodule.map_injective_of_injective (f := V.subtype) Subtype.val_injective
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
        have himg : V.subtype '' ΓV = Γ := by
          ext x
          simp only [Set.mem_image, Submodule.coe_subtype, Set.mem_preimage, ΓV]
          exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv,
            fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
        rw [himg]
      -- Extract a finite basis from `ΓV`.
      obtain ⟨Bset, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ ΓV
      have _ : Finite Bset := hBli.finite
      classical
      let _ : Fintype Bset := Fintype.ofFinite Bset
      let bas : Module.Basis Bset ℝ V :=
        Module.Basis.mk hBli (by rw [top_le_iff, Subtype.range_coe, hBspan, hspan_ΓV])
      let K_box : Set (LieSpace D) :=
        (fun c : Bset → ℝ ↦ ∑ i : Bset, c i • (i.val : LieSpace D)) ''
          Set.pi Set.univ (fun _ : Bset ↦ Set.Icc (0 : ℝ) 1)
      have hK_comp : IsCompact K_box :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (by fun_prop)
      have hN_eq_img : (N : Set L) = exp '' K_box := by
        ext g
        constructor
        · rintro ⟨x, hxV, rfl⟩
          let c : Bset → ℝ := fun i ↦ bas.repr ⟨x, hxV⟩ i
          let f : Bset → ℝ := fun i ↦ c i - (⌊c i⌋ : ℝ)
          have hf_mem : f ∈ Set.pi Set.univ (fun _ : Bset ↦ Set.Icc (0 : ℝ) 1) := fun i _ ↦
            ⟨sub_nonneg.mpr (Int.floor_le (c i)), by linarith [Int.lt_floor_add_one (c i)]⟩
          let x' : LieSpace D := ∑ i : Bset, f i • (i.val : LieSpace D)
          refine ⟨x', ⟨f, hf_mem, rfl⟩, ?_⟩
          have hx_sum : x = ∑ i : Bset, c i • (i.val : LieSpace D) := by
            have h1 := bas.sum_repr ⟨x, hxV⟩
            have h2 := congrArg (Subtype.val : V → LieSpace D) h1
            simpa [c, bas] using h2.symm
          have hdiff_exp : ∀ (S : Finset Bset),
              exp (∑ i ∈ S, ((⌊c i⌋ : ℤ) : ℝ) • (i.val : LieSpace D)) = 1 := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp [exp_zero]
            | @insert i S hiS ih =>
              rw [Finset.sum_insert hiS]
              have hS_cent : (∑ j ∈ S, ((⌊c j⌋ : ℤ) : ℝ) • (j.val : LieSpace D)) ∈ E :=
                E.sum_mem fun j _ ↦ E.smul_mem _ (hV_le_E j.val.property)
              rw [exp_add_of_central D _ _ hS_cent, ih, mul_one]
              have hiΓ : (i.val : LieSpace D) ∈ Γ := hBsub i.property
              rw [exp_zsmul_zpow, hiΓ.2, one_zpow]
          have hdecomp : x = x' + ∑ i : Bset, ((⌊c i⌋ : ℤ) : ℝ) • (i.val : LieSpace D) := by
            rw [hx_sum]; dsimp only [x', f]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← add_smul, sub_add_cancel]
          have htail_cent : (∑ i : Bset, ((⌊c i⌋ : ℤ) : ℝ) • (i.val : LieSpace D)) ∈ E :=
            E.sum_mem fun i _ ↦ E.smul_mem _ (hV_le_E i.val.property)
          rw [hdecomp, exp_add_of_central D _ _ htail_cent, hdiff_exp, mul_one]
        · rintro ⟨_, ⟨f, -, rfl⟩, rfl⟩
          exact ⟨∑ i : Bset, f i • (i.val : LieSpace D),
            V.sum_mem fun i _ ↦ V.smul_mem (f i) i.val.property, rfl⟩
      rw [hN_eq_img]
      exact hK_comp.image (continuous_exp D)
    have hN_ball : ∀ x ∈ Metric.ball (0 : LieSpace D) r₁, exp x ∈ N → x ∈ V := by
      intro x hxB hxN
      have hxE : x ∈ E :=
        mem_centralLieSpace_of_exp_mem_center D hlog_exp hxB (hN_cent hxN)
      obtain ⟨v, hvV, hv_eq⟩ := hxN
      have hdiffΓ : x - v ∈ Γ := by
        refine ⟨E.sub_mem hxE (hV_le_E hvV), ?_⟩
        rw [exp_sub_of_central D (hV_le_E hvV), hv_eq, mul_inv_cancel]
      have hdiffV : x - v ∈ V := Submodule.subset_span hdiffΓ
      have heq : x = (x - v) + v := by abel
      rw [heq]
      exact V.add_mem hdiffV hvV
    exact ⟨V, N, hN_norm, r₁, hV_pos, hV_le_E, hN_cent, hN_comp, rfl, hr₁_pos, hN_ball⟩
  · -- Case 2: `Γ = {0}`, so `exp : E → L` is a closed topological embedding onto an open subgroup
    -- of `center L`, and any nonzero `v ∈ E` generates a closed central line `R₁ ≅ ℝ`.
    right
    push Not at hΓ
    have hexp_E_inj : Set.InjOn (exp : LieSpace D → L) (E : Set (LieSpace D)) := by
      intro x hxE y hyE hxy
      have h0 : exp (x - y) = 1 := by
        rw [exp_sub_of_central D hyE, hxy, mul_inv_cancel]
      exact sub_eq_zero.mp (hΓ (x - y) ⟨E.sub_mem hxE hyE, h0⟩)
    -- `H_Z := exp '' E` is closed in `L` and `exp|_E : E → L` is a closed embedding!
    let HZ : Subgroup L :=
      { carrier := exp '' (E : Set (LieSpace D))
        one_mem' := ⟨0, E.zero_mem, exp_zero⟩
        mul_mem' := by
          rintro _ _ ⟨x, hxE, rfl⟩ ⟨y, hyE, rfl⟩
          exact ⟨x + y, E.add_mem hxE hyE, exp_add_of_central D x y hyE⟩
        inv_mem' := by
          rintro _ ⟨x, hxE, rfl⟩
          exact ⟨-x, E.neg_mem hxE, exp_neg x⟩ }
    have hHZ_le_cent : HZ ≤ Subgroup.center L := by
      rintro _ ⟨x, hxE, rfl⟩; simpa using hxE 1
    have hHZ_open_in_cent : IsOpen ((Subtype.val : Subgroup.center L → L) ⁻¹' (HZ : Set L)) := by
      let Wc : Set (Subgroup.center L) :=
        (Subtype.val : Subgroup.center L → L) ⁻¹' (exp '' Metric.ball (0 : LieSpace D) r₁)
      have hWco : IsOpen Wc := hBo.preimage continuous_subtypeVal
      have h1Wc : (1 : Subgroup.center L) ∈ Wc := h1B
      have hWc_sub : Wc ⊆ (Subtype.val : Subgroup.center L → L) ⁻¹' (HZ : Set L) := by
        rintro ⟨g, hgC⟩ ⟨x, hxB, hgx⟩
        exact ⟨x, mem_centralLieSpace_of_exp_mem_center D hlog_exp hxB (hgx.symm ▸ hgC), hgx⟩
      let HZ_in_C : Subgroup (Subgroup.center L) := HZ.comap (Subgroup.center L).subtype
      exact Subgroup.isOpen_of_mem_nhds HZ_in_C
        (Filter.mem_of_superset (hWco.mem_nhds h1Wc) hWc_sub)
    have hHZ_closed : IsClosed (HZ : Set L) := by
      let HZ_in_C : Subgroup (Subgroup.center L) := HZ.comap (Subgroup.center L).subtype
      have hclosed_in_C : IsClosed (HZ_in_C : Set (Subgroup.center L)) :=
        Subgroup.isClosed_of_isOpen HZ_in_C hHZ_open_in_cent
      have hcent_closed : IsClosed (Subgroup.center L : Set L) := by
        rw [← upperCentralSeries_one]
        exact isClosed_upperCentralSeries 1
      have himg : (HZ : Set L) =
          (Subtype.val : Subgroup.center L → L) '' (HZ_in_C : Set (Subgroup.center L)) := by
        ext g
        constructor
        · intro hg; exact ⟨⟨g, hHZ_le_cent hg⟩, hg, rfl⟩
        · rintro ⟨⟨g, _⟩, hg, rfl⟩; exact hg
      rw [himg]
      exact (Topology.IsClosedEmbedding.subtypeVal hcent_closed).isClosedMap _ hclosed_in_C
    -- `exp|_E : E → L` is a closed embedding!
    have hexp_E_closedEmb : Topology.IsClosedEmbedding (fun x : E ↦ exp (x : LieSpace D)) := by
      have hinjE : Function.Injective (fun x : E ↦ exp (x : LieSpace D)) := fun a b hab ↦
        Subtype.ext (hexp_E_inj a.property b.property hab)
      have hcontE : Continuous (fun x : E ↦ exp (x : LieSpace D)) :=
        (continuous_exp D).comp continuous_subtypeVal
      have hrangeE : Set.range (fun x : E ↦ exp (x : LieSpace D)) = (HZ : Set L) := by
        ext g
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      refine ⟨⟨?_, hinjE⟩, by rw [hrangeE]; exact hHZ_closed⟩
      -- Prove `IsInducing`: neighborhoods of `x` in `E` map to open neighborhoods in `HZ`.
      rw [Topology.isInducing_iff_nhds]
      intro a
      refine le_antisymm (hcontE.continuousAt.tendsto.le_comap) ?_
      intro U hU
      rw [Filter.mem_comap]
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
      let ρ : ℝ := min r₁ ε
      have hρ_pos : 0 < ρ := lt_min hr₁_pos hε_pos
      have hBρ_open : IsOpen (exp '' Metric.ball (0 : LieSpace D) ρ) := by
        have heq : exp '' Metric.ball (0 : LieSpace D) ρ =
            (exp '' Metric.ball (0 : LieSpace D) r₁) ∩ (logL ⁻¹' Metric.ball 0 ρ) := by
          ext g
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx1 : x ∈ Metric.ball (0 : LieSpace D) r₁ :=
              Metric.ball_subset_ball (min_le_left _ _) hx
            refine ⟨⟨x, hx1, rfl⟩, ?_⟩
            change logL (exp x) ∈ Metric.ball 0 ρ
            rwa [hlog_exp x (Metric.ball_subset_closedBall hx1)]
          · rintro ⟨⟨x, hx1, rfl⟩, hxlog⟩
            change logL (exp x) ∈ Metric.ball 0 ρ at hxlog
            rw [hlog_exp x (Metric.ball_subset_closedBall hx1)] at hxlog
            exact ⟨x, hxlog, rfl⟩
        rw [heq]
        exact (hlog_cont.mono (Set.image_mono Metric.ball_subset_closedBall)).isOpen_inter_preimage
          hBo Metric.isOpen_ball
      let V_nhds : Set L := exp (a : LieSpace D) • (exp '' Metric.ball (0 : LieSpace D) ρ)
      refine ⟨V_nhds, (hBρ_open.smul (exp (a : LieSpace D))).mem_nhds
        ⟨1, ⟨0, Metric.mem_ball_self hρ_pos, exp_zero⟩, mul_one _⟩, ?_⟩
      intro b hb
      obtain ⟨_, ⟨z, hzB, rfl⟩, hz_eq⟩ := hb
      have hdiff_eq : exp ((b : LieSpace D) - (a : LieSpace D)) = exp z := by
        rw [exp_sub_of_central D a.property]
        have h1 : exp (b : LieSpace D) = exp (a : LieSpace D) * exp z := hz_eq.symm
        have hcomm : exp (a : LieSpace D) * exp z = exp z * exp (a : LieSpace D) :=
          (Subgroup.mem_center_iff.mp (by simpa using a.property 1) (exp z)).symm
        rw [h1, hcomm, mul_inv_cancel_right]
      have hz_r₁ : z ∈ Metric.ball (0 : LieSpace D) r₁ :=
        Metric.ball_subset_ball (min_le_left _ _) hzB
      have hzE : z ∈ E :=
        mem_centralLieSpace_of_exp_mem_center D hlog_exp hz_r₁
          (hdiff_eq ▸ hHZ_le_cent ⟨(b : LieSpace D) -
              (a : LieSpace D), E.sub_mem b.property a.property, rfl⟩)
      have hba_eq : (b : LieSpace D) - (a : LieSpace D) = z :=
        hexp_E_inj (E.sub_mem b.property a.property) hzE hdiff_eq
      refine hε_sub ?_
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hba_eq]
      rw [Metric.mem_ball, dist_zero_right] at hzB
      exact lt_of_lt_of_le hzB (min_le_right _ _)
    -- Pick a nonzero central direction `v ∈ E`.
    obtain ⟨v, hvE, hv_ne⟩ := exists_nonzero_mem_centralLieSpace D hnil hdim
    let V1 : Submodule ℝ (LieSpace D) := Submodule.span ℝ ({v} : Set (LieSpace D))
    have hV1_le_E : V1 ≤ E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvE)
    let R₁ : Subgroup L :=
      { carrier := exp '' (V1 : Set (LieSpace D))
        one_mem' := ⟨0, V1.zero_mem, exp_zero⟩
        mul_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, V1.add_mem hx hy, exp_add_of_central D x y (hV1_le_E hy)⟩
        inv_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨-x, V1.neg_mem hx, exp_neg x⟩ }
    have hR₁_cent : R₁ ≤ Subgroup.center L := by
      rintro _ ⟨x, hx, rfl⟩; simpa using hV1_le_E hx 1
    have hR₁_norm : R₁.Normal := Subgroup.normal_of_le_center hR₁_cent
    have hline_emb : Topology.IsClosedEmbedding (fun t : ℝ ↦ (⟨t • v, E.smul_mem t hvE⟩ : E)) := by
      have hinj : Function.Injective (fun t : ℝ ↦ (⟨t • v, E.smul_mem t hvE⟩ : E)) := by
        intro s t hst
        have h1 : s • v = t • v := congrArg Subtype.val hst
        exact smul_left_injective ℝ hv_ne h1
      -- Linear injective map on finite-dimensional spaces is a closed embedding.
      let f_lin : ℝ →ₗ[ℝ] E :=
        { toFun := fun t ↦ ⟨t • v, E.smul_mem t hvE⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
          map_smul' := fun c a ↦ Subtype.ext (smul_assoc c a v) }
      exact LinearMap.isClosedEmbedding_of_injective (f := f_lin) (LinearMap.ker_eq_bot.mpr hinj)
    have hR₁_emb : Topology.IsClosedEmbedding (fun t : ℝ ↦ exp (t • v)) :=
      hexp_E_closedEmb.comp hline_emb
    have hR₁_closed : IsClosed (R₁ : Set L) := by
      have heq : (R₁ : Set L) = Set.range (fun t : ℝ ↦ exp (t • v)) := by
        ext g
        constructor
        · rintro ⟨_, hx, rfl⟩
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
          exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t • v, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, rfl⟩
      rw [heq]
      exact hR₁_emb.isClosed_range
    have hR₁_ball : ∀ x ∈ Metric.ball (0 : LieSpace D) r₁, exp x ∈ R₁ → x ∈ V1 := by
      intro x hxB hxR₁
      have hxE : x ∈ E := mem_centralLieSpace_of_exp_mem_center D hlog_exp hxB (hR₁_cent hxR₁)
      obtain ⟨w, hwV1, hw_eq⟩ := hxR₁
      have hxw : x = w := hexp_E_inj hxE (hV1_le_E hwV1) hw_eq.symm
      rwa [hxw]
    -- Apply `central_quotient_lie_structure` to `R₁` for the local chart.
    obtain ⟨W, hVW, ⟨r₂, hr₂_pos, hUQ_open, h1UQ, hinj, hopen_chart⟩, -, -⟩ :=
      central_quotient_lie_structure D hV1_le_E hR₁_closed rfl hr₁_pos hR₁_ball
    refine ⟨v, R₁, hR₁_norm, r₁, hvE, hv_ne, hR₁_cent, hR₁_closed, rfl, hr₁_pos, hR₁_ball,
      hR₁_emb, fun _ D₁ T₁ hT₁_cent hT₁_comp y hyT₁ ↦ ?_⟩
    -- Prove `y = 0`: lift `y` to `x : LieSpace D`, use compactness of `T₁` to extract `a_k ≥ 1`.
    let _ : T2Space (L ⧸ R₁) := t2Space_quotient_of_isClosed R₁ hR₁_closed
    let _ : LocallyCompactSpace (L ⧸ R₁) := locallyCompactSpace_quotient R₁
    let _ : FirstCountableTopology (L ⧸ R₁) := firstCountableTopology_quotient R₁
    let π : L →* L ⧸ R₁ := QuotientGroup.mk' R₁
    have hπ_cont : Continuous π := QuotientGroup.continuous_mk
    -- First lift `y` to some `x : LieSpace D` via `dπ` (re-using `dπ` surjectivity via the chart).
    by_contra hy_ne
    -- Extract `x : LieSpace D` with `π (exp (t • x)) = exp (t • y)` via `D₁.exists_unique_sqrt`.
    have hex_lift : ∃ x : LieSpace D, ∀ t : ℝ, π (exp (t • x)) = exp (t • y) := by
      obtain ⟨r_sq, hr_sq_pos, -, hsq⟩ := D₁.exists_unique_sqrt
      have hgle_nhds : {q : L ⧸ R₁ | gleasonNorm D₁.U₀ q < r_sq} ∈ 𝓝 (1 : L ⧸ R₁) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / r_sq)
        have h1 : ∀ j ∈ Finset.range (m + 1), {q : L ⧸ R₁ | q ^ j ∈ D₁.U₀} ∈ 𝓝 (1 : L ⧸ R₁) :=
          fun j _ ↦ (continuous_pow j).continuousAt.preimage_mem_nhds
            (by simpa [one_pow] using D₁.mem_nhds_U₀)
        refine Filter.mem_of_superset ((Filter.biInter_finset_mem _).mpr h1) fun q hq ↦ ?_
        have hesc := escapeNorm_le_inv_of_forall_lt (Nat.succ_pos m) fun j hj ↦
          Set.mem_iInter₂.mp hq j (Finset.mem_range.mpr hj)
        have hlt : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < r_sq := by
          have hmR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          rw [div_lt_iff₀ hmR]
          have h2 := (div_lt_iff₀ hr_sq_pos).mp hm
          have h3 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
          nlinarith
        exact lt_of_le_of_lt ((gleasonNorm_le_escapeNorm _ _).trans hesc) hlt
      obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp
        (((hπ_cont.comp (continuous_exp D)).continuousAt (x := (0 : LieSpace D))).preimage_mem_nhds
          (by simpa [Function.comp_def, exp_zero, map_one] using hgle_nhds))
      let r₄ : ℝ := min r₂ r₃
      have hr₄_pos : 0 < r₄ := lt_min hr₂_pos hr₃_pos
      let U₄ : Set (L ⧸ R₁) :=
        (π ∘ exp) '' (Metric.ball (0 : LieSpace D) r₄ ∩ ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))
      have hU₄o : IsOpen U₄ := hopen_chart (Metric.ball 0 r₄) Metric.isOpen_ball
      have h1U₄ : (1 : L ⧸ R₁) ∈ U₄ :=
        ⟨0, ⟨Metric.mem_ball_self hr₄_pos, W.zero_mem, Metric.mem_ball_self hr₂_pos⟩,
          by simp [exp_zero]⟩
      have hy_pre : y.val ⁻¹' (U₄ ∩ {q : L ⧸ R₁ | gleasonNorm D₁.U₀ q < r_sq}) ∈ 𝓝 (0 : ℝ) := by
        refine (y.val.continuous.continuousAt (x := (0 : ℝ))).preimage_mem_nhds ?_
        rw [y.val.map_zero]
        exact Filter.inter_mem (hU₄o.mem_nhds h1U₄) hgle_nhds
      obtain ⟨ε, hε_pos, hε_sub'⟩ := Metric.mem_nhds_iff.mp hy_pre
      let t₀ : ℝ := ε / 2
      have ht₀_pos : 0 < t₀ := by positivity
      have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        dsimp only [t₀]; linarith
      obtain ⟨w₀, ⟨hw₀_r₄, -, -⟩, hw₀_eq⟩ := (hε_sub' ht₀_ball).1
      have hdyadic : ∀ n : ℕ, π (exp ((1 / (2 : ℝ) ^ n) • w₀)) = y.val (t₀ / (2 : ℝ) ^ n) := by
        intro n
        induction n with
        | zero => simpa using hw₀_eq
        | succ n ih =>
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.one_le_two_pow
          have hgn1 : gleasonNorm D₁.U₀ (π (exp ((1 / (2 : ℝ) ^ (n + 1)) • w₀))) < r_sq := by
            refine hr₃_sub ?_
            rw [Metric.mem_ball, dist_zero_right] at hw₀_r₄ ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h2pos)]
            have h1 : (1 / (2 : ℝ) ^ (n + 1)) * ‖w₀‖ ≤ 1 * ‖w₀‖ :=
              mul_le_mul_of_nonneg_right (div_le_one_of_le₀ h2ge1 (le_of_lt h2pos)) (norm_nonneg w₀)
            linarith [min_le_right r₂ r₃]
          have hgn2 : gleasonNorm D₁.U₀ (y.val (t₀ / (2 : ℝ) ^ (n + 1))) < r_sq :=
            (hε_sub' (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos ht₀_pos h2pos)]
              have hle : t₀ / (2 : ℝ) ^ (n + 1) ≤ t₀ := div_le_self (le_of_lt ht₀_pos) h2ge1
              dsimp only [t₀] at hle ⊢; linarith)).2
          refine hsq _ _ hgn1 hgn2 ?_
          have hsq1 : (π (exp ((1 / (2 : ℝ) ^ (n + 1)) • w₀))) ^ 2 =
              π (exp ((1 / (2 : ℝ) ^ n) • w₀)) := by
            rw [← map_pow, ← exp_nsmul_pow, smul_smul]
            congr 2; push_cast; rw [pow_succ]; field_simp
          have hsq2 : (y.val (t₀ / (2 : ℝ) ^ (n + 1))) ^ 2 = y.val (t₀ / (2 : ℝ) ^ n) := by
            rw [← oneParam_map_natMul]; congr 1; push_cast; rw [pow_succ]; field_simp
          rw [hsq1, hsq2, ih]
      refine ⟨t₀⁻¹ • w₀, fun t ↦ ?_⟩
      rw [smul_smul]
      rw [exp_smul (x := y)]
      have hcont1 : Continuous (fun s : ℝ ↦ π (exp ((s * t₀⁻¹) • w₀))) :=
        hπ_cont.comp ((continuous_exp D).comp
          ((continuous_id.mul continuous_const).smul continuous_const))
      have htend := (tendsto_dyadic_floor (t / t₀)).mul_const t₀
      rw [div_mul_cancel₀ t (ne_of_gt ht₀_pos)] at htend
      have hlim1 := (hcont1.continuousAt.tendsto).comp htend
      have hlim2 := (y.val.continuous.continuousAt.tendsto).comp htend
      have hfun : ∀ k : ℕ,
          π (exp ((((((⌊(t / t₀) * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) * t₀) * t₀⁻¹) • w₀)) =
          y.val ((((⌊(t / t₀) * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) * t₀) := fun k ↦ by
        set z : ℤ := ⌊(t / t₀) * (2 : ℝ) ^ k⌋
        have h1 : (((z : ℝ) / (2 : ℝ) ^ k) * t₀) * t₀⁻¹ = (z : ℝ) * (1 / (2 : ℝ) ^ k) := by
          field_simp [ne_of_gt ht₀_pos]
        have h2 : ((z : ℝ) / (2 : ℝ) ^ k) * t₀ = (z : ℝ) * (t₀ / (2 : ℝ) ^ k) := by ring
        rw [h1, h2, mul_smul, exp_zsmul_zpow, map_zpow, hdyadic k, ← oneParam_map_intMul]
      exact tendsto_nhds_unique (hlim1.congr hfun) hlim2
    obtain ⟨x, hx_lift⟩ := hex_lift
    have hx_notV1 : x ∉ V1 := by
      intro hxV1
      apply hy_ne
      apply LieSpace.ext
      ext t
      have h1 : π (exp (t • x)) = y.val t := by
        simpa only [exp_smul] using hx_lift t
      rw [← h1]
      change π (exp (t • x)) = 1
      exact (QuotientGroup.eq_one_iff _).mpr ⟨t • x, V1.smul_mem t hxV1, rfl⟩
    -- For every `g : L`, `Ad g x - x ∈ V1 = ℝ • v`, so `∃ c g : ℝ, Ad g x - x = c g • v`.
    have hAd_in_V1 : ∀ g : L, ∃ c : ℝ, Ad g x - x = c • v := by
      intro g
      have hmem_R1 : ∀ t : ℝ, exp (t • (Ad g x - x)) ∈ R₁ := by
        have hsmall : ∀ t : ℝ, (‖Ad g x‖ + ‖-x‖) * |t| < D.δ / 2 →
            exp (t • (Ad g x - x)) ∈ R₁ := fun t ht ↦ by
          have hlim := tendsto_trotter_pow_small D (Ad g x) (-x) ht
          have hval : (Ad g x + -x).val t = exp (t • (Ad g x - x)) := by
            rw [← sub_eq_add_neg, exp_smul]
          rw [hval] at hlim
          refine hR₁_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
          have hterm : (Ad g x).val (t / ((n + 1 : ℕ) : ℝ)) *
              (-x).val (t / ((n + 1 : ℕ) : ℝ)) = ⁅g, exp ((t / ((n + 1 : ℕ) : ℝ)) • x)⁆ := by
            rw [← exp_smul, ← exp_smul, smul_neg, exp_neg, ← map_smul, exp_Ad,
              commutatorElement_def]
          rw [hterm]
          have hcomm_R1 : ⁅g, exp ((t / ((n + 1 : ℕ) : ℝ)) • x)⁆ ∈ R₁ := by
            have hq : π ⁅g, exp ((t / ((n + 1 : ℕ) : ℝ)) • x)⁆ = 1 := by
              rw [map_commutatorElement, hx_lift]
              have hcent_y := hT₁_cent (hyT₁ (t / ((n + 1 : ℕ) : ℝ)))
              rw [commutatorElement_def, Subgroup.mem_center_iff.mp hcent_y (π g)]
              group
            exact (QuotientGroup.eq_one_iff _).mp hq
          exact R₁.pow_mem hcomm_R1 (n + 1)
        intro t
        let M : ℝ := ‖Ad g x‖ + ‖-x‖ + 1
        obtain ⟨m, hm⟩ := exists_nat_gt (2 * M * |t| / D.δ)
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have htm : (‖Ad g x‖ + ‖-x‖) * |t / ((m + 1 : ℕ) : ℝ)| < D.δ / 2 := by
          rw [abs_div, abs_of_pos hmpos]
          have h1 := (div_lt_iff₀ D.δ_pos).mp hm
          have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
          have h3 : M * (|t| / ((m + 1 : ℕ) : ℝ)) < D.δ / 2 := by
            rw [mul_div_assoc', div_lt_iff₀ hmpos]; nlinarith [D.δ_pos]
          have h4 : (‖Ad g x‖ + ‖-x‖) * (|t| / ((m + 1 : ℕ) : ℝ)) ≤
              M * (|t| / ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
              (div_nonneg (abs_nonneg t) (le_of_lt hmpos))
          linarith
        have hpow : exp (t • (Ad g x - x)) =
            exp ((t / ((m + 1 : ℕ) : ℝ)) • (Ad g x - x)) ^ (m + 1) := by
          rw [← exp_nsmul_pow, smul_smul]; congr 2; field_simp [ne_of_gt hmpos]
        rw [hpow]
        exact R₁.pow_mem (hsmall _ htm) (m + 1)
      obtain ⟨m, hm⟩ := exists_nat_gt (‖Ad g x - x‖ / r₁)
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      let t : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have ht_pos : 0 < t := one_div_pos.mpr hmpos
      have hball : t • (Ad g x - x) ∈ Metric.ball (0 : LieSpace D) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have h1 := (div_lt_iff₀ hr₁_pos).mp hm
        have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        dsimp only [t]
        rw [one_div_mul_eq_div, div_lt_iff₀ hmpos]
        nlinarith
      have htV1 : t • (Ad g x - x) ∈ V1 := hR₁_ball _ hball (hmem_R1 t)
      have hV1_mem : Ad g x - x ∈ V1 := by
        have h1 : t⁻¹ • (t • (Ad g x - x)) = Ad g x - x := by
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
        rw [← h1]
        exact V1.smul_mem t⁻¹ htV1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hV1_mem
      exact ⟨c, hc.symm⟩
    -- Extract a sequence `a_k ≥ 1` with `exp (a_k • y) → 1` in `L ⧸ R₁` from compact `T₁`.
    have hseq_mem : ∀ n : ℕ, exp ((n : ℝ) • y) ∈ (T₁ : Set (L ⧸ R₁)) :=
      fun n ↦ hyT₁ (n : ℝ)
    obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ := hT₁_comp.tendsto_subseq hseq_mem
    let a : ℕ → ℝ := fun k ↦ ((φ (k + 1) - φ k : ℕ) : ℝ)
    have ha_ge1 : ∀ k : ℕ, 1 ≤ a k := fun k ↦ by
      have hlt : φ k < φ (k + 1) := hφ_mono (Nat.lt_succ_self k)
      dsimp only [a]
      exact_mod_cast (by omega : 1 ≤ φ (k + 1) - φ k)
    have ha_lim : Tendsto (fun k ↦ π (exp (a k • x))) atTop (𝓝 (1 : L ⧸ R₁)) := by
      have h1 : Tendsto (fun k ↦ exp ((φ (k + 1) : ℝ) • y) *
          (exp ((φ k : ℝ) • y))⁻¹) atTop (𝓝 (z * z⁻¹)) :=
        (hφ_lim.comp (tendsto_add_atTop_nat 1)).mul hφ_lim.inv
      rw [mul_inv_cancel] at h1
      refine h1.congr fun k ↦ ?_
      rw [hx_lift (a k), exp_smul, exp_smul, exp_smul, ← y.val.map_neg, ← y.val.map_add]
      congr 1
      have hle : φ k ≤ φ (k + 1) := le_of_lt (hφ_mono (Nat.lt_succ_self k))
      dsimp only [a]
      rw [Nat.cast_sub hle, sub_eq_add_neg]
    -- Lift `π (exp (a k • x)) → 1` along the local chart `W ∩ ball 0 r₂` to `w k → 0` in `W`.
    have hex_w : ∃ (w : ℕ → LieSpace D) (r_seq : ℕ → ℝ),
        Tendsto w atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, exp (w k) = exp (a k • x) * exp (r_seq k • v) := by
      -- For every `ε > 0`, eventually `π (exp (a k • x)) ∈ (π ∘ exp) '' (W ∩ ball 0 (min r₂ ε))`.
      let U_of : ℝ → Set (L ⧸ R₁) := fun ε ↦
        (π ∘ exp) '' (Metric.ball (0 : LieSpace D) ε ∩ ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))
      have hU_nhds : ∀ ε > 0, U_of ε ∈ 𝓝 (1 : L ⧸ R₁) := fun ε hε ↦
        (hopen_chart (Metric.ball 0 ε) Metric.isOpen_ball).mem_nhds
          ⟨0, ⟨Metric.mem_ball_self hε, W.zero_mem, Metric.mem_ball_self hr₂_pos⟩,
            by simp [exp_zero]⟩
      classical
      let w : ℕ → LieSpace D := fun k ↦
        if h : ∃ u ∈ (W : Set (LieSpace D)) ∩ Metric.ball 0 r₂, π (exp u) = π (exp (a k • x))
        then h.choose else 0
      have hw_ev : ∀ᶠ k in atTop,
          ∃ u ∈ (W : Set (LieSpace D)) ∩ Metric.ball 0 r₂, π (exp u) = π (exp (a k • x)) :=
        (ha_lim.eventually (hU_nhds r₂ hr₂_pos)).mono fun k ⟨u, ⟨_, huW, huB⟩, hu_eq⟩ ↦
          ⟨u, ⟨huW, huB⟩, hu_eq⟩
      have hw_lim : Tendsto w atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        refine (ha_lim.eventually (hU_nhds ε hε)).mono fun k ⟨u, ⟨huε, huW, huB⟩, hu_eq⟩ ↦ ?_
        have hex : ∃ u' ∈ (W : Set (LieSpace D)) ∩ Metric.ball 0 r₂,
            π (exp u') = π (exp (a k • x)) := ⟨u, ⟨huW, huB⟩, hu_eq⟩
        have hw_eq_u : w k = u := by
          simp only [w, hex, ↓reduceDIte]
          exact hinj hex.choose_spec.1 ⟨huW, huB⟩ (hex.choose_spec.2.trans hu_eq.symm)
        rw [hw_eq_u]
        exact huε
      have hex_r : ∀ᶠ k in atTop, ∃ rk : ℝ, exp (w k) = exp (a k • x) * exp (rk • v) := by
        refine hw_ev.mono fun k hk ↦ ?_
        have hπ_eq : π (exp (w k)) = π (exp (a k • x)) := by
          simp only [w, hk, ↓reduceDIte]; exact hk.choose_spec.2
        have hmemR1 : (exp (a k • x))⁻¹ * exp (w k) ∈ R₁ :=
          (QuotientGroup.eq).mp hπ_eq.symm
        obtain ⟨u, huV1, hu_eq⟩ := hmemR1
        obtain ⟨rk, rfl⟩ := Submodule.mem_span_singleton.mp huV1
        refine ⟨rk, ?_⟩
        rw [hu_eq, mul_inv_cancel_left]
      let r_seq : ℕ → ℝ := fun k ↦
        if h : ∃ rk : ℝ, exp (w k) = exp (a k • x) * exp (rk • v) then h.choose else 0
      refine ⟨w, r_seq, hw_lim, hex_r.mono fun k hk ↦ ?_⟩
      simp only [r_seq, hk, ↓reduceDIte]
      exact hk.choose_spec
    obtain ⟨w, r_seq, hw_lim, hw_rel⟩ := hex_w
    have hexpw_lim : Tendsto (fun k ↦ exp (w k)) atTop (𝓝 (1 : L)) := by
      simpa [Function.comp_def, exp_zero] using
        ((continuous_exp D).continuousAt.tendsto).comp hw_lim
    -- Step A: `Ad g x = x` for all `g : L`, hence `x ∈ E`.
    have hxE : x ∈ E := by
      intro t
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨c, hc⟩ := hAd_in_V1 g
      have hc0 : c = 0 := by
        have hcomm_lim : Tendsto (fun k ↦ ⁅g, exp (w k)⁆) atTop (𝓝 (1 : L)) := by
          have hc_cont : Continuous (fun h : L ↦ ⁅g, h⁆) := by
            change Continuous fun h : L ↦ g * h * g⁻¹ * h⁻¹
            fun_prop
          simpa [Function.comp_def] using (hc_cont.continuousAt.tendsto).comp hexpw_lim
        have hcomm_eq : ∀ᶠ k in atTop, ⁅g, exp (w k)⁆ = exp ((a k * c) • v) := by
          refine hw_rel.mono fun k hk ↦ ?_
          rw [hk]
          have hrv_cent : exp (r_seq k • v) ∈ Subgroup.center L :=
            hR₁_cent ⟨r_seq k • v, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
          have hconj : g * exp (a k • x) * g⁻¹ = exp (a k • x) * exp ((a k * c) • v) := by
            have hAd_eq : Ad g x = x + c • v := by rw [← hc]; abel
            rw [← exp_Ad, map_smul, hAd_eq,
              smul_add, smul_smul, exp_add_of_central D _ _ (E.smul_mem _ hvE)]
          have hcomm_v := Subgroup.mem_center_iff.mp hrv_cent
          calc ⁅g, exp (a k • x) * exp (r_seq k • v)⁆
              = g * (exp (a k • x) * exp (r_seq k • v)) * g⁻¹ *
                  (exp (a k • x) * exp (r_seq k • v))⁻¹ := rfl
            _ = (g * exp (a k • x) * g⁻¹) * (g * exp (r_seq k • v) * g⁻¹) *
                  ((exp (r_seq k • v))⁻¹ * (exp (a k • x))⁻¹) := by group
            _ = (exp (a k • x) * exp ((a k * c) • v)) * exp (r_seq k • v) *
                  ((exp (r_seq k • v))⁻¹ * (exp (a k • x))⁻¹) := by
                rw [hconj, hcomm_v g, mul_inv_cancel_right]
            _ = exp (a k • x) * exp ((a k * c) • v) * (exp (a k • x))⁻¹ := by group
            _ = exp ((a k * c) • v) := by
                have hcv : exp ((a k * c) • v) ∈ Subgroup.center L :=
                  hR₁_cent ⟨(a k * c) • v, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
                rw [Subgroup.mem_center_iff.mp hcv (exp (a k • x)), mul_inv_cancel_right]
        have hlin_lim : Tendsto ((fun s : ℝ ↦ exp (s • v)) ∘ fun k ↦ a k * c) atTop
            (𝓝 (exp ((0 : ℝ) • v))) := by
          simpa [Function.comp_def, zero_smul, exp_zero] using hcomm_lim.congr' hcomm_eq
        have hac_lim : Tendsto (fun k ↦ a k * c) atTop (𝓝 0) :=
          hR₁_emb.isInducing.tendsto_nhds_iff.mpr hlin_lim
        by_contra hcne
        have hpos : 0 < |c| := abs_pos.mpr hcne
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hac_lim) |c| hpos
        have h1 := hK K le_rfl
        have haK_pos : 0 < a K := lt_of_lt_of_le zero_lt_one (ha_ge1 K)
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos haK_pos] at h1
        have h2 : |c| ≤ a K * |c| := by nlinarith [ha_ge1 K]
        linarith
      have hAdg : Ad g x = x := sub_eq_zero.mp (by rw [hc, hc0, zero_smul])
      have heq := exp_Ad g (t • x)
      rw [map_smul, hAdg] at heq
      calc g * exp (t • x) = (g * exp (t • x) * g⁻¹) * g := by group
        _ = exp (t • x) * g := by rw [← heq]
    -- Step B: Now `x, v ∈ E` are linearly independent, yet `a k • x + r_seq k • v → 0` in `E`.
    have hsum_lim : Tendsto (fun k ↦
        (⟨a k • x + r_seq k • v, E.add_mem (E.smul_mem _ hxE) (E.smul_mem _ hvE)⟩ : E))
        atTop (𝓝 (0 : E)) := by
      refine hexp_E_closedEmb.isInducing.tendsto_nhds_iff.mpr ?_
      have heq_ev : ∀ᶠ k in atTop, exp (w k) = exp (a k • x + r_seq k • v) :=
        hw_rel.mono fun k hk ↦ by
          rw [hk, exp_add_of_central D _ _ (E.smul_mem _ hvE)]
      simpa [Function.comp_def, exp_zero] using hexpw_lim.congr' heq_ev
    -- Construct a linear functional `f : E →ₗ[ℝ] ℝ` with `f ⟨v, hvE⟩ = 0` and `f ⟨x, hxE⟩ = 1`.
    let V1E : Submodule ℝ E := Submodule.span ℝ ({(⟨v, hvE⟩ : E)} : Set E)
    have hx_not_V1E : (⟨x, hxE⟩ : E) ∉ V1E := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact hx_notV1 (Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)
    obtain ⟨U_c, hUc⟩ := Submodule.exists_isCompl V1E
    let e_c : (V1E × U_c) ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl V1E U_c hUc
    let qU : E →ₗ[ℝ] U_c := (LinearMap.snd ℝ V1E U_c).comp e_c.symm.toLinearMap
    have hqU_v : qU ⟨v, hvE⟩ = 0 := by
      have hv_mem : (⟨v, hvE⟩ : E) ∈ V1E := Submodule.subset_span rfl
      have hsym : e_c.symm ⟨v, hvE⟩ = (⟨⟨v, hvE⟩, hv_mem⟩, 0) := by
        apply e_c.injective
        rw [e_c.apply_symm_apply]
        change (⟨v, hvE⟩ : E) = (⟨v, hvE⟩ : E) + 0
        exact (add_zero _).symm
      dsimp only [qU]; simp [hsym]
    have hqU_x_ne : qU ⟨x, hxE⟩ ≠ 0 := by
      intro h0
      have hsym : (e_c.symm ⟨x, hxE⟩).1.val + (e_c.symm ⟨x, hxE⟩).2.val = ⟨x, hxE⟩ :=
        e_c.apply_symm_apply ⟨x, hxE⟩
      have h2 : (e_c.symm ⟨x, hxE⟩).2 = 0 := h0
      have hx_in : (⟨x, hxE⟩ : E) = (e_c.symm ⟨x, hxE⟩).1.val := by
        rw [h2, Submodule.coe_zero, add_zero] at hsym
        exact hsym.symm
      exact hx_not_V1E (hx_in ▸ (e_c.symm ⟨x, hxE⟩).1.property)
    let ux : U_c := qU ⟨x, hxE⟩
    let Lx : Submodule ℝ U_c := ℝ ∙ ux
    obtain ⟨Wx, hWx⟩ := Submodule.exists_isCompl Lx
    let ex : (Lx × Wx) ≃ₗ[ℝ] U_c := Submodule.prodEquivOfIsCompl Lx Wx hWx
    let qLx : U_c →ₗ[ℝ] Lx := (LinearMap.fst ℝ Lx Wx).comp ex.symm.toLinearMap
    let toR : Lx →ₗ[ℝ] ℝ := (LinearEquiv.toSpanNonzeroSingleton ℝ U_c ux hqU_x_ne).symm.toLinearMap
    let f : E →ₗ[ℝ] ℝ := (toR.comp qLx).comp qU
    have hf_cont : Continuous f := LinearMap.continuous_of_finiteDimensional f
    have hf_v : f ⟨v, hvE⟩ = 0 := by dsimp only [f]; simp [hqU_v]
    have hf_x : f ⟨x, hxE⟩ = 1 := by
      have hsym_ux : ex.symm ux = (⟨ux, Submodule.mem_span_singleton_self ux⟩, 0) := by
        apply ex.injective
        rw [ex.apply_symm_apply]
        change ux = ux + 0
        exact (add_zero _).symm
      have hqLx_ux : qLx ux = ⟨ux, Submodule.mem_span_singleton_self ux⟩ := by
        dsimp only [qLx]; simp [hsym_ux]
      have htoR_ux : toR ⟨ux, Submodule.mem_span_singleton_self ux⟩ = 1 := by
        let eSpan := LinearEquiv.toSpanNonzeroSingleton ℝ U_c ux hqU_x_ne
        change eSpan.symm ⟨ux, Submodule.mem_span_singleton_self ux⟩ = 1
        apply eSpan.injective
        rw [eSpan.apply_symm_apply]
        exact Subtype.ext (one_smul ℝ ux).symm
      change toR (qLx ux) = 1
      rw [hqLx_ux, htoR_ux]
    have hfa_lim : Tendsto (fun k ↦ a k) atTop (𝓝 0) := by
      have h1 := (hf_cont.continuousAt.tendsto).comp hsum_lim
      rw [map_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hsplit : (⟨a k • x + r_seq k • v,
          E.add_mem (E.smul_mem _ hxE) (E.smul_mem _ hvE)⟩ : E) =
          a k • (⟨x, hxE⟩ : E) + r_seq k • (⟨v, hvE⟩ : E) := rfl
      rw [Function.comp_apply, hsplit, map_add, map_smul, map_smul, hf_x, hf_v, smul_eq_mul,
        smul_eq_mul, mul_one, mul_zero, add_zero]
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfa_lim) (1 / 2) (by norm_num)
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le zero_lt_one (ha_ge1 K))] at h1
    linarith [ha_ge1 K]

end Dichotomy

end LieSpace

end Group
