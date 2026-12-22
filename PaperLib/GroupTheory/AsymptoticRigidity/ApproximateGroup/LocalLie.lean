module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.LieAlgebra

/-!
# Local Lie Structure of No-Small-Subgroups Groups

From the finite-dimensional normed Lie space `Group.LieSpace D` constructed in `LieAlgebra.lean`,
this module develops the local Lie theory of a locally compact Hausdorff first-countable
topological group `G` with no small subgroups:

* `Group.GleasonFrame.gleasonNorm_pow_ge`: linear lower bound on small powers in the Gleason norm.
* `Group.LieSpace.exp`, `Group.LieSpace.continuous_exp`: continuous exponential map
  `exp : LieSpace D → G`.
* `Group.LieSpace.Ad`, `Group.LieSpace.continuous_Ad`: continuous adjoint representation
  `Ad : G → (LieSpace D →L[ℝ] LieSpace D)`.
* `Group.LieSpace.exp_closedBall_mem_nhds`, `Group.LieSpace.exists_exp_localHomeomorph`:
  Gleason–Montgomery–Zippin local surjectivity and local homeomorphism of `exp`, local logarithm
  with quantitative Baker–Campbell–Hausdorff product and commutator estimates, openness of the
  connected component of the identity, and discreteness when `finrank ℝ (LieSpace D) = 0`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-! ### Linear Lower Bound on Small Powers -/

section PowerLowerBound

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Linear Lower Bound on Small Powers**: if `k * gleasonNorm D.U₀ z ≤ D.δ / 2`, then
`(D.δ / 2) * k * gleasonNorm D.U₀ z ≤ gleasonNorm D.U₀ (z ^ k)`. -/
theorem GleasonFrame.gleasonNorm_pow_ge (D : GleasonFrame G) {z : G} {k : ℕ}
    (hk : (k : ℝ) * gleasonNorm D.U₀ z ≤ D.δ / 2) :
    (D.δ / 2) * (k : ℝ) * gleasonNorm D.U₀ z ≤ gleasonNorm D.U₀ (z ^ k) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [gleasonNorm_one]
  set r : ℝ := gleasonNorm D.U₀ z
  have hrnn : 0 ≤ r := gleasonNorm_nonneg D.U₀ z
  by_cases hr0 : r = 0
  · simp [hr0, gleasonNorm_nonneg]
  have hrpos : 0 < r := lt_of_le_of_ne hrnn (Ne.symm hr0)
  have hesc_pos : 0 < escapeNorm D.U₀ z := lt_of_lt_of_le hrpos (gleasonNorm_le_escapeNorm D.U₀ z)
  obtain ⟨N, -, hesc_eq, hNnot, -⟩ := exists_escapeTime_of_escapeNorm_pos D.one_mem hesc_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < (1 : ℝ) / (N : ℝ) := hesc_eq ▸ hesc_pos
    exact (one_div_pos).mp this
  have hNr_le : (N : ℝ) * r ≤ 1 := by
    have h1 : r ≤ 1 / (N : ℝ) := hesc_eq ▸ gleasonNorm_le_escapeNorm D.U₀ z
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
    rw [mul_one_div_cancel (ne_of_gt hNpos)] at h2
    exact h2
  have hδ_le : D.δ ≤ gleasonNorm D.U₀ (z ^ N) := by
    by_contra hlt
    exact hNnot (D.mem_of_norm_lt (lt_of_not_ge hlt))
  let q : ℕ := N / k
  let rem : ℕ := N % k
  have hdiv : k * q + rem = N := Nat.div_add_mod N k
  have hrem_lt : rem < k := Nat.mod_lt N (Nat.pos_of_ne_zero hk0)
  have hpow : z ^ N = (z ^ k) ^ q * z ^ rem := by
    rw [← pow_mul, ← pow_add, hdiv]
  have htri : gleasonNorm D.U₀ (z ^ N) ≤ (q : ℝ) * gleasonNorm D.U₀ (z ^ k) + (rem : ℝ) * r := by
    rw [hpow]
    calc gleasonNorm D.U₀ ((z ^ k) ^ q * z ^ rem)
        ≤ gleasonNorm D.U₀ ((z ^ k) ^ q) + gleasonNorm D.U₀ (z ^ rem) :=
          gleasonNorm_mul_le D.U₀ _ _
      _ ≤ (q : ℝ) * gleasonNorm D.U₀ (z ^ k) + (rem : ℝ) * r :=
          add_le_add (gleasonNorm_pow_le D.U₀ _ q) (gleasonNorm_pow_le D.U₀ z rem)
  have hrem_le : (rem : ℝ) * r ≤ D.δ / 2 := by
    calc (rem : ℝ) * r ≤ (k : ℝ) * r :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hrem_lt) hrnn
      _ ≤ D.δ / 2 := hk
  have hq_ge : D.δ / 2 ≤ (q : ℝ) * gleasonNorm D.U₀ (z ^ k) := by linarith
  have hkr_nn : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg k) hrnn
  have hqkr_le : (q : ℝ) * ((k : ℝ) * r) ≤ 1 := by
    have hkq_le : ((k * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le.intro hdiv
    calc (q : ℝ) * ((k : ℝ) * r) = ((k * q : ℕ) : ℝ) * r := by push_cast; ring
      _ ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_right hkq_le hrnn
      _ ≤ 1 := hNr_le
  calc (D.δ / 2) * (k : ℝ) * r
      = (D.δ / 2) * ((k : ℝ) * r) := by ring
    _ ≤ ((q : ℝ) * gleasonNorm D.U₀ (z ^ k)) * ((k : ℝ) * r) :=
        mul_le_mul_of_nonneg_right hq_ge hkr_nn
    _ = ((q : ℝ) * ((k : ℝ) * r)) * gleasonNorm D.U₀ (z ^ k) := by ring
    _ ≤ 1 * gleasonNorm D.U₀ (z ^ k) :=
        mul_le_mul_of_nonneg_right hqkr_le (gleasonNorm_nonneg D.U₀ _)
    _ = gleasonNorm D.U₀ (z ^ k) := one_mul _

end PowerLowerBound

/-! ### Exponential Map and Continuity -/

namespace LieSpace

section ExpAndAd

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private lemma isCompact_closedBall_radius (D : GleasonFrame G) (R : ℝ) :
    IsCompact (Metric.closedBall (0 : LieSpace D) R) := by
  let c : ℝ := max R 1 / (D.δ / 4)
  have hcpos : 0 < c :=
    div_pos (lt_of_lt_of_le zero_lt_one (le_max_right R 1)) (by linarith [D.δ_pos])
  have himg : IsCompact ((fun x : LieSpace D ↦ c • x) '' Metric.closedBall 0 (D.δ / 4)) :=
    (LieSpace.isCompact_closedBall D).image (continuous_const_smul c)
  refine himg.of_isClosed_subset Metric.isClosed_closedBall fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hcpos) x⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hcpos)]
  have hc_mul : c * (D.δ / 4) = max R 1 := div_mul_cancel₀ _ (by linarith [D.δ_pos])
  have hx_le : ‖x‖ ≤ c * (D.δ / 4) := by rw [hc_mul]; exact le_trans hx (le_max_left R 1)
  have h1 := mul_le_mul_of_nonneg_left hx_le (le_of_lt (inv_pos.mpr hcpos))
  rwa [inv_mul_cancel_left₀ (ne_of_gt hcpos)] at h1

/-- Exponential map `exp : LieSpace D → G`, evaluating a one-parameter subgroup at `1`. -/
def exp {D : GleasonFrame G} (x : LieSpace D) : G := x.val 1

@[simp] theorem exp_zero {D : GleasonFrame G} : exp (0 : LieSpace D) = 1 := rfl

theorem exp_smul {D : GleasonFrame G} (t : ℝ) (x : LieSpace D) : exp (t • x) = x.val t := by
  simp [exp, OneParam.scale_apply]

theorem exp_neg {D : GleasonFrame G} (x : LieSpace D) : exp (-x) = (exp x)⁻¹ := by
  simp [exp, OneParam.scale_apply, OneParam.map_neg]

theorem exp_nsmul_pow {D : GleasonFrame G} (n : ℕ) (x : LieSpace D) :
    exp ((n : ℝ) • x) = (exp x) ^ n := by
  rw [exp_smul, ← mul_one (n : ℝ), x.val.map_nat_mul]; rfl

theorem gleasonNorm_exp_le {D : GleasonFrame G} (x : LieSpace D) :
    gleasonNorm D.U₀ (exp x) ≤ ‖x‖ := by
  have h := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ x.val 1
  simpa [exp, norm_def] using h

theorem gleasonNorm_exp_ge {D : GleasonFrame G} {x : LieSpace D} (hx : ‖x‖ ≤ D.δ / 2) :
    (D.δ / 2) * ‖x‖ ≤ gleasonNorm D.U₀ (exp x) := by
  have hx' : oneParamNorm D.U₀ x.val * |(1 : ℝ)| ≤ D.δ / 2 := by
    simpa [norm_def] using hx
  have h := D.gleasonNorm_ge_mul_oneParamNorm x.val hx'
  simpa [exp, norm_def] using h

/-- **Continuity of the Exponential Map**: `exp : LieSpace D → G` is globally continuous. -/
theorem continuous_exp (D : GleasonFrame G) : Continuous (exp : LieSpace D → G) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let m : ℕ := Nat.ceil (4 * (‖x₀‖ + 1) / D.δ) + 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : 4 * (‖x₀‖ + 1) / D.δ < (m : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
  have hm_bd : (‖x₀‖ + 1) / (m : ℝ) ≤ D.δ / 4 := by
    have h1 : 4 * (‖x₀‖ + 1) < (m : ℝ) * D.δ := (div_lt_iff₀ D.δ_pos).mp hm_ge
    rw [div_le_iff₀ hmpos]
    linarith
  let c : ℝ := 1 / (m : ℝ)
  have hcpos : 0 < c := one_div_pos.mpr hmpos
  have hpow_eq : ∀ x : LieSpace D, exp x = (exp (c • x)) ^ m := fun x ↦ by
    rw [← exp_nsmul_pow, smul_smul]
    have hmc : (m : ℝ) * c = 1 := mul_one_div_cancel (ne_of_gt hmpos)
    rw [hmc, one_smul]
  have hstep : Tendsto (fun x : LieSpace D ↦ exp (c • x)) (𝓝 x₀) (𝓝 (exp (c • x₀))) := by
    have hmul_lim : Tendsto (fun x : LieSpace D ↦ exp (c • x) * (exp (c • x₀))⁻¹)
        (𝓝 x₀) (𝓝 (1 : G)) := by
      refine D.tendsto_of_tendsto_gleasonNorm ?_
      let L : ℝ := (1 + D.cConj ^ 2 * D.cComm * ‖c • x₀‖) * c
      have hL_lim : Tendsto (fun x : LieSpace D ↦ L * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
        have hdist : Tendsto (fun x : LieSpace D ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
          have h := (continuous_norm.comp
            (continuous_id.sub (continuous_const (y := x₀)))).continuousAt (x := x₀)
          simpa [Function.comp_def] using h.tendsto
        simpa using hdist.const_mul L
      refine squeeze_zero' (Eventually.of_forall fun x ↦ gleasonNorm_nonneg D.U₀ _) ?_ hL_lim
      have hball : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ zero_lt_one
      refine Filter.mem_of_superset hball fun x hx ↦ ?_
      change gleasonNorm D.U₀ (exp (c • x) * (exp (c • x₀))⁻¹ * 1⁻¹) ≤ L * ‖x - x₀‖
      rw [inv_one, mul_one]
      have hdiff_le : ‖x - x₀‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact le_of_lt hx
      have hsum_le : (oneParamNorm D.U₀ (c • (x - x₀)).val + oneParamNorm D.U₀ (c • x₀).val) *
          |(1 : ℝ)| ≤ D.δ / 2 := by
        rw [abs_one, mul_one, ← norm_def, ← norm_def, norm_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos hcpos]
        calc c * ‖x - x₀‖ + c * ‖x₀‖
            ≤ c * 1 + c * ‖x₀‖ := by
              nlinarith [le_of_lt hcpos]
          _ = (‖x₀‖ + 1) / (m : ℝ) := by dsimp [c]; ring
          _ ≤ D.δ / 4 := hm_bd
          _ ≤ D.δ / 2 := by linarith [D.δ_pos]
      have hdecomp : c • x = c • (x - x₀) + c • x₀ := by
        rw [← smul_add, sub_add_cancel]
      have hid : exp (c • x) * (exp (c • x₀))⁻¹ =
          (exp (c • x) * (exp (c • (x - x₀)) * exp (c • x₀))⁻¹) * exp (c • (x - x₀)) := by
        group
      have happrox := D.trotterAdd_approx (c • (x - x₀)).val (c • x₀).val hsum_le
      have hval : (D.trotterAdd (c • (x - x₀)).val (c • x₀).val) 1 = exp (c • x) := by
        rw [← add_val, ← hdecomp]; rfl
      rw [hval, ← norm_def, ← norm_def, one_pow, mul_one] at happrox
      have h2 : gleasonNorm D.U₀ (exp (c • (x - x₀))) ≤ ‖c • (x - x₀)‖ := gleasonNorm_exp_le _
      rw [hid]
      calc gleasonNorm D.U₀
            ((exp (c • x) * (exp (c • (x - x₀)) * exp (c • x₀))⁻¹) * exp (c • (x - x₀)))
          ≤ gleasonNorm D.U₀ (exp (c • x) * (exp (c • (x - x₀)) * exp (c • x₀))⁻¹) +
              gleasonNorm D.U₀ (exp (c • (x - x₀))) := gleasonNorm_mul_le D.U₀ _ _
        _ ≤ D.cConj ^ 2 * D.cComm * ‖c • (x - x₀)‖ * ‖c • x₀‖ + ‖c • (x - x₀)‖ :=
            add_le_add happrox h2
        _ = (1 + D.cConj ^ 2 * D.cComm * ‖c • x₀‖) * ‖c • (x - x₀)‖ := by ring
        _ = L * ‖x - x₀‖ := by
            rw [norm_smul c (x - x₀), Real.norm_eq_abs, abs_of_pos hcpos]; dsimp [L]; ring
    have hmul := hmul_lim.mul (tendsto_const_nhds (x := exp (c • x₀)))
    rw [one_mul] at hmul
    exact hmul.congr fun x ↦ by group
  have hpow := ((continuous_pow m).continuousAt.tendsto).comp hstep
  rw [← hpow_eq x₀] at hpow
  exact hpow.congr fun x ↦ by simp only [Function.comp_apply, ← hpow_eq x]

/-! ### Continuous Adjoint Representation -/

/-- Conjugation of a continuous one-parameter subgroup by an ambient group element `g`. -/
def conjOneParam (g : G) (γ : OneParam G) : OneParam G where
  toFun t := g * γ t * g⁻¹
  map_add' s t := by rw [γ.map_add]; group
  continuous' := (continuous_const.mul γ.continuous).mul continuous_const

omit [T2Space G] in
@[simp] theorem conjOneParam_apply (g : G) (γ : OneParam G) (t : ℝ) :
    conjOneParam g γ t = g * γ t * g⁻¹ := rfl

omit [T2Space G] in
theorem conjOneParam_scale (g : G) (γ : OneParam G) (c : ℝ) :
    conjOneParam g (γ.scale c) = (conjOneParam g γ).scale c := by
  ext t; simp [OneParam.scale_apply]

theorem conjOneParam_trotterAdd (D : GleasonFrame G) (g : G) (α β : OneParam G) :
    conjOneParam g (D.trotterAdd α β) =
      D.trotterAdd (conjOneParam g α) (conjOneParam g β) := by
  obtain ⟨Cg, hCg1, hCg⟩ := exists_gleasonNorm_conj_le
    D.isCompact_U₀ D.mem_nhds_U₀ D.inv_U₀ D.nss1 D.δ_pos D.escape_sum (K := {g})
    isCompact_singleton
  have hCg_apply : ∀ x : G, gleasonNorm D.U₀ (g * x * g⁻¹) ≤ Cg * gleasonNorm D.U₀ x :=
    fun x ↦ hCg g rfl x
  let M : ℝ := oneParamNorm D.U₀ α + oneParamNorm D.U₀ β
  have hMnn : 0 ≤ M := add_nonneg (oneParamNorm_nonneg D.mem_nhds_U₀ α)
    (oneParamNorm_nonneg D.mem_nhds_U₀ β)
  let r : ℝ := D.δ / (2 * (M + 1))
  have hrpos : 0 < r := div_pos D.δ_pos (by linarith)
  refine D.eq_trotterAdd_of_O_sq
    (B := Cg * D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β) hrpos
    fun t ht ↦ ?_
  have hMt : M * |t| ≤ D.δ / 2 := by
    calc M * |t| ≤ M * r := mul_le_mul_of_nonneg_left (le_of_lt ht) hMnn
      _ ≤ (M + 1) * r := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hrpos)
      _ = D.δ / 2 := by dsimp [r]; field_simp [ne_of_gt (show 0 < M + 1 by linarith)]
  have hconj_eq : conjOneParam g (D.trotterAdd α β) t *
      (conjOneParam g α t * conjOneParam g β t)⁻¹ =
      g * ((D.trotterAdd α β) t * (α t * β t)⁻¹) * g⁻¹ := by
    simp only [conjOneParam_apply]; group
  rw [hconj_eq]
  have happrox := D.trotterAdd_approx α β hMt
  calc gleasonNorm D.U₀ (g * ((D.trotterAdd α β) t * (α t * β t)⁻¹) * g⁻¹)
      ≤ Cg * gleasonNorm D.U₀ ((D.trotterAdd α β) t * (α t * β t)⁻¹) := hCg_apply _
    _ ≤ Cg * (D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2) :=
        mul_le_mul_of_nonneg_left happrox (le_trans zero_le_one hCg1)
    _ = Cg * D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2 := by
        ring

/-- Linear adjoint action `AdLinear g : LieSpace D →ₗ[ℝ] LieSpace D`. -/
noncomputable def AdLinear {D : GleasonFrame G} (g : G) : LieSpace D →ₗ[ℝ] LieSpace D where
  toFun x := ⟨conjOneParam g x.val⟩
  map_add' x y := LieSpace.ext (conjOneParam_trotterAdd D g x.val y.val)
  map_smul' c x := LieSpace.ext (conjOneParam_scale g x.val c)

/-- Continuous adjoint representation `Ad : G → (LieSpace D →L[ℝ] LieSpace D)`. -/
noncomputable def Ad {D : GleasonFrame G} (g : G) : LieSpace D →L[ℝ] LieSpace D :=
  (AdLinear g).toContinuousLinearMap

@[simp] theorem Ad_apply_val {D : GleasonFrame G} (g : G) (x : LieSpace D) (t : ℝ) :
    (Ad g x).val t = g * x.val t * g⁻¹ := rfl

theorem exp_Ad {D : GleasonFrame G} (g : G) (x : LieSpace D) :
    exp (Ad g x) = g * exp x * g⁻¹ := rfl

@[simp] theorem Ad_one (D : GleasonFrame G) :
    Ad (D := D) (1 : G) = ContinuousLinearMap.id ℝ (LieSpace D) := by
  ext x t; simp [Ad_apply_val]

theorem Ad_mul {D : GleasonFrame G} (g h : G) :
    Ad (D := D) (g * h) = (Ad g).comp (Ad h) := by
  ext x t; simp [Ad_apply_val, mul_assoc]

theorem norm_Ad_le_of_mem_U₀ {D : GleasonFrame G} {g : G} (hg : g ∈ D.U₀) (x : LieSpace D) :
    ‖Ad g x‖ ≤ D.cConj * ‖x‖ := by
  rw [norm_def]
  refine oneParamNorm_le fun t ↦ ?_
  calc gleasonNorm D.U₀ ((Ad g x).val t)
      = gleasonNorm D.U₀ (g * x.val t * g⁻¹) := rfl
    _ ≤ D.cConj * gleasonNorm D.U₀ (x.val t) := D.conj_le g hg (x.val t)
    _ ≤ D.cConj * (‖x‖ * |t|) :=
        mul_le_mul_of_nonneg_left (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ x.val t)
          (le_of_lt D.cConj_pos)
    _ = (D.cConj * ‖x‖) * |t| := by ring

/-- Pointwise continuity of the adjoint representation `g ↦ Ad g x`. -/
theorem continuous_Ad_apply {D : GleasonFrame G} (x : LieSpace D) :
    Continuous (fun g : G ↦ Ad g x) := by
  have hAt1 : ∀ y : LieSpace D, ContinuousAt (fun g : G ↦ Ad g y) 1 := fun y ↦ by
    rw [ContinuousAt, Ad_one, ContinuousLinearMap.id_apply]
    let R : ℝ := D.cConj * ‖y‖
    have hcomp : IsCompact (Metric.closedBall (0 : LieSpace D) R) :=
      isCompact_closedBall_radius D R
    rw [tendsto_iff_ultrafilter]
    intro f hf
    have hU₀_mem : D.U₀ ∈ (f : Filter G) := hf D.mem_nhds_U₀
    have hball_mem : Metric.closedBall (0 : LieSpace D) R ∈ f.map (fun g ↦ Ad g y) := by
      change {g : G | Ad g y ∈ Metric.closedBall (0 : LieSpace D) R} ∈ f
      refine Filter.mem_of_superset hU₀_mem fun g hg ↦ ?_
      change dist (Ad g y) 0 ≤ R
      rw [dist_zero_right]
      exact norm_Ad_le_of_mem_U₀ hg y
    obtain ⟨w, -, hw⟩ := hcomp.ultrafilter_le_nhds (f.map (fun g ↦ Ad g y))
      (Filter.le_principal_iff.mpr hball_mem)
    have hweq : w = y := by
      ext t
      have heval_cont : Continuous (fun z : LieSpace D ↦ z.val t) := by
        have h : (fun z : LieSpace D ↦ z.val t) = fun z ↦ exp (t • z) := by
          ext z; exact (exp_smul t z).symm
        rw [h]
        exact (continuous_exp D).comp (continuous_const_smul t)
      have hlim1 : Tendsto (fun g : G ↦ (Ad g y).val t) (f : Filter G) (𝓝 (w.val t)) :=
        heval_cont.continuousAt.tendsto.comp hw
      have hlim2 : Tendsto (fun g : G ↦ g * y.val t * g⁻¹) (f : Filter G) (𝓝 (y.val t)) := by
        have hcont : Continuous (fun g : G ↦ g * y.val t * g⁻¹) :=
          (continuous_id.mul continuous_const).mul continuous_inv
        have h := hcont.continuousAt (x := (1 : G)) |>.tendsto.comp hf
        simpa [Function.comp_def] using h
      exact tendsto_nhds_unique hlim1 hlim2
    rwa [hweq] at hw
  rw [continuous_iff_continuousAt]
  intro g₀
  have hshift : Tendsto (fun g : G ↦ g * g₀⁻¹) (𝓝 g₀) (𝓝 (1 : G)) := by
    simpa using (continuous_mul_const g₀⁻¹).continuousAt (x := g₀) |>.tendsto
  have h1 := (hAt1 (Ad g₀ x)).tendsto.comp hshift
  simp only [Ad_one, ContinuousLinearMap.id_apply] at h1
  refine h1.congr fun g ↦ ?_
  simp only [Function.comp_apply]
  change ((Ad (g * g₀⁻¹)).comp (Ad g₀)) x = Ad g x
  rw [← Ad_mul, inv_mul_cancel_right]

/-- **Continuity of the Adjoint Representation**: `Ad : G → (LieSpace D →L[ℝ] LieSpace D)` is
continuous in the operator norm topology. -/
theorem continuous_Ad (D : GleasonFrame G) :
    Continuous (Ad (D := D) : G → (LieSpace D →L[ℝ] LieSpace D)) :=
  continuous_clm_apply.mpr continuous_Ad_apply

/-! ### Local Surjectivity of `exp` (Gleason–Montgomery–Zippin) -/

omit [IsTopologicalGroup G] [T2Space G] in
private lemma zpow_mem_U₀_pow {D : GleasonFrame G} {h : G} {N : ℕ}
    (hstep : ∀ k : ℕ, k ≤ N → h ^ k ∈ D.U₀) :
    ∀ (m : ℕ) (k : ℤ), k.natAbs ≤ m * N → h ^ k ∈ D.U₀ ^ m := by
  have hnat : ∀ (m n : ℕ), n ≤ m * N → h ^ n ∈ D.U₀ ^ m := fun m ↦ by
    induction m with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      simp [hn0]
    | succ m ih =>
      intro n hn
      let a : ℕ := min n N
      have ha_le_N : a ≤ N := min_le_right n N
      have ha_le_n : a ≤ n := min_le_left n N
      have hrem : n - a ≤ m * N := by
        dsimp [a]
        by_cases hle : n ≤ N
        · rw [min_eq_left hle]; omega
        · rw [min_eq_right (le_of_not_ge hle)]
          rw [Nat.succ_mul] at hn; omega
      have hsplit : h ^ n = h ^ (n - a) * h ^ a := by
        rw [← pow_add, Nat.sub_add_cancel ha_le_n]
      rw [hsplit, pow_succ]
      exact Set.mul_mem_mul (ih (n - a) hrem) (hstep a ha_le_N)
  intro m k hk
  have hpow_inv : (D.U₀ ^ m)⁻¹ = D.U₀ ^ m := by
    rw [← inv_pow, D.inv_U₀]
  by_cases hkn : 0 ≤ k
  · have hk_eq : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hkn).symm
    rw [hk_eq, zpow_natCast]
    exact hnat m k.natAbs hk
  · have hk_eq : k = -(k.natAbs : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast, ← hpow_inv, Set.mem_inv, inv_inv]
    exact hnat m k.natAbs hk

omit [T2Space G] in
private lemma isCompact_U₀_pow (D : GleasonFrame G) (m : ℕ) : IsCompact (D.U₀ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact ih.mul D.isCompact_U₀

/-- **Gleason–Montgomery–Zippin Local Surjectivity of `exp`**: if `r > 0` and `exp` is injective
on `Metric.closedBall (0 : LieSpace D) r`, then `exp '' Metric.closedBall 0 r ∈ 𝓝 1`. -/
theorem exp_closedBall_mem_nhds [FirstCountableTopology G] (D : GleasonFrame G) {r : ℝ}
    (hrpos : 0 < r) (hrinj : Set.InjOn (exp : LieSpace D → G) (Metric.closedBall 0 r)) :
    exp '' Metric.closedBall (0 : LieSpace D) r ∈ 𝓝 (1 : G) := by
  by_contra hnot
  have hcomp_ball : IsCompact (Metric.closedBall (0 : LieSpace D) r) :=
    isCompact_closedBall_radius D r
  have hne_ball : (Metric.closedBall (0 : LieSpace D) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_of_lt hrpos)⟩
  -- Build a sequence `g n → 1` outside `exp '' closedBall 0 r`.
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
  have hg_ex : ∀ n : ℕ, ∃ y : G, y ∈ B n ∧ y ∉ exp '' Metric.closedBall (0 : LieSpace D) r := by
    intro n
    by_contra hall
    push Not at hall
    exact hnot (Filter.mem_of_superset (hB.mem n) hall)
  choose g hgB hgnot using hg_ex
  have hg_lim : Tendsto g atTop (𝓝 (1 : G)) :=
    hB.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hB.antitone hm (hgB m)⟩
  -- For each `n`, minimize `gleasonNorm D.U₀ (g n * (exp x)⁻¹)` on `closedBall 0 r`.
  have hmin_ex : ∀ n : ℕ, ∃ x : LieSpace D, x ∈ Metric.closedBall (0 : LieSpace D) r ∧
      ∀ y ∈ Metric.closedBall (0 : LieSpace D) r,
        gleasonNorm D.U₀ (g n * (exp x)⁻¹) ≤ gleasonNorm D.U₀ (g n * (exp y)⁻¹) := fun n ↦ by
    have hcont : Continuous (fun y : LieSpace D ↦ gleasonNorm D.U₀ (g n * (exp y)⁻¹)) :=
      (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).comp
        (continuous_const.mul (continuous_inv.comp (continuous_exp D)))
    obtain ⟨x, hxmem, hxmin⟩ := hcomp_ball.exists_isMinOn hne_ball hcont.continuousOn
    exact ⟨x, hxmem, fun y hy ↦ hxmin hy⟩
  choose x hxmem hxmin using hmin_ex
  let h : ℕ → G := fun n ↦ g n * (exp (x n))⁻¹
  let ε : ℕ → ℝ := fun n ↦ gleasonNorm D.U₀ (h n)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by
    have hne : h n ≠ 1 := fun h1 ↦ by
      have heq : g n = exp (x n) := eq_of_mul_inv_eq_one h1
      exact hgnot n ⟨x n, hxmem n, heq.symm⟩
    exact lt_of_le_of_ne (gleasonNorm_nonneg D.U₀ _)
      (Ne.symm fun h0 ↦ hne ((D.norm_eq_zero_iff (h n)).mp h0))
  have hε_le_g : ∀ n : ℕ, ε n ≤ gleasonNorm D.U₀ (g n) := fun n ↦ by
    have h0 := hxmin n 0 (Metric.mem_closedBall_self (le_of_lt hrpos))
    simpa [h, ε] using h0
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hg_gn : Tendsto (fun n ↦ gleasonNorm D.U₀ (g n)) atTop (𝓝 0) := by
      have h1 := (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt (x := (1 : G))
        |>.tendsto.comp hg_lim
      simpa [Function.comp_def, gleasonNorm_one] using h1
    exact squeeze_zero (fun n ↦ le_of_lt (hε_pos n)) hε_le_g hg_gn
  have hh_lim : Tendsto h atTop (𝓝 (1 : G)) :=
    D.tendsto_of_tendsto_gleasonNorm (by simpa [ε] using hε_lim)
  have hexpx_lim : Tendsto (fun n ↦ exp (x n)) atTop (𝓝 (1 : G)) := by
    have hinv := (continuous_inv.continuousAt (x := (1 : G))).tendsto.comp hh_lim
    rw [inv_one] at hinv
    have hmul := hinv.mul hg_lim
    rw [one_mul] at hmul
    exact hmul.congr fun n ↦ by simp only [Function.comp_apply, h]; group
  have hx_lim : Tendsto x atTop (𝓝 (0 : LieSpace D)) := by
    rw [tendsto_iff_ultrafilter]
    intro v hv
    have hball_v : Metric.closedBall (0 : LieSpace D) r ∈ v.map x := by
      change {n : ℕ | x n ∈ Metric.closedBall (0 : LieSpace D) r} ∈ v
      exact Filter.Eventually.of_forall hxmem
    obtain ⟨x₀, hx₀mem, hx₀lim⟩ := hcomp_ball.ultrafilter_le_nhds (v.map x)
      (Filter.le_principal_iff.mpr hball_v)
    have hexp_x₀ : Tendsto (fun n ↦ exp (x n)) (v : Filter ℕ) (𝓝 (exp x₀)) :=
      (continuous_exp D).continuousAt.tendsto.comp hx₀lim
    have hexp_1 : Tendsto (fun n ↦ exp (x n)) (v : Filter ℕ) (𝓝 (exp (0 : LieSpace D))) := by
      simpa using hexpx_lim.mono_left hv
    have hxeq : x₀ = 0 := hrinj hx₀mem (Metric.mem_closedBall_self (le_of_lt hrpos))
      (tendsto_nhds_unique hexp_x₀ hexp_1)
    rwa [hxeq] at hx₀lim
  -- Choose scaling sequence `N n := ⌊(D.δ / 4) / ε n⌋₊`.
  let N : ℕ → ℕ := fun n ↦ Nat.floor ((D.δ / 4) / ε n)
  have hev_small : ∀ᶠ n in atTop, ε n ≤ D.δ / 8 :=
    (Metric.tendsto_nhds.mp hε_lim) (D.δ / 8) (by linarith [D.δ_pos]) |>.mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hn
      exact le_of_lt hn
  have hN_bounds : ∀ᶠ n in atTop,
      1 ≤ N n ∧ D.δ / 8 ≤ (N n : ℝ) * ε n ∧ (N n : ℝ) * ε n ≤ D.δ / 4 := by
    refine hev_small.mono fun n hn ↦ ?_
    have hdiv_ge : (2 : ℝ) ≤ (D.δ / 4) / ε n := by
      rw [le_div_iff₀ (hε_pos n)]; linarith
    have hN_ge2 : 2 ≤ N n := (Nat.le_floor_iff (by positivity)).mpr hdiv_ge
    have hN_le : (N n : ℝ) ≤ (D.δ / 4) / ε n := Nat.floor_le (div_nonneg (by linarith [D.δ_pos])
      (le_of_lt (hε_pos n)))
    have hN_gt : (D.δ / 4) / ε n - 1 < (N n : ℝ) := Nat.sub_one_lt_floor _
    refine ⟨by omega, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (le_of_lt hN_gt) (le_of_lt (hε_pos n))
      have h2 : ((D.δ / 4) / ε n - 1) * ε n = D.δ / 4 - ε n := by
        field_simp [ne_of_gt (hε_pos n)]
      linarith
    · exact (le_div_iff₀ (hε_pos n)).mp hN_le
  have hN_atTop : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let B' : ℝ := max B 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hlt := (Metric.tendsto_nhds.mp hε_lim) ((D.δ / 8) / B')
      (div_pos (by linarith [D.δ_pos]) hB')
    have hev : ∀ᶠ n in atTop, B ≤ (N n : ℝ) := by
      filter_upwards [hN_bounds, hlt] with n ⟨_, hlow, _⟩ hεlt
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hεlt
      have h1 : B' * ε n < D.δ / 8 := by
        have := (lt_div_iff₀ hB').mp hεlt; linarith
      have h2 : B' < (N n : ℝ) := by
        by_contra hle
        push Not at hle
        have := mul_le_mul_of_nonneg_right hle (le_of_lt (hε_pos n))
        linarith
      exact le_trans (le_max_left B 1) (le_of_lt h2)
    exact Filter.eventually_atTop.mp hev
  -- Fix a nonprincipal ultrafilter `u ≤ atTop` and extract the limiting 1-parameter subgroup `γ`.
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hpt : ∀ t : ℝ, ∃ y : G,
      Tendsto (fun n : ℕ ↦ h n ^ (⌊t * (N n : ℝ)⌋ : ℤ)) (u : Filter ℕ) (𝓝 y) := fun t ↦ by
    let m : ℕ := Nat.ceil |t| + 2
    have hmem : ∀ᶠ n in (u : Filter ℕ), h n ^ (⌊t * (N n : ℝ)⌋ : ℤ) ∈ D.U₀ ^ m := by
      refine hu_le (hN_bounds.mono fun n ⟨hN1, _, hNup⟩ ↦ ?_)
      have hstep : ∀ k : ℕ, k ≤ N n → h n ^ k ∈ D.U₀ := fun k hk ↦ D.mem_of_norm_lt (by
        calc gleasonNorm D.U₀ (h n ^ k) ≤ (k : ℝ) * ε n := gleasonNorm_pow_le D.U₀ (h n) k
          _ ≤ (N n : ℝ) * ε n :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt (hε_pos n))
          _ ≤ D.δ / 4 := hNup
          _ < D.δ := by linarith [D.δ_pos])
      refine zpow_mem_U₀_pow hstep m ⌊t * (N n : ℝ)⌋ ?_
      have habs_le : (|(⌊t * (N n : ℝ)⌋ : ℤ)| : ℝ) ≤ (|t| + 1) * (N n : ℝ) := by
        have h1 : t * (N n : ℝ) - 1 < (⌊t * (N n : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
        have h2 : (⌊t * (N n : ℝ)⌋ : ℝ) ≤ t * (N n : ℝ) := Int.floor_le _
        have hN1R : (1 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN1
        rw [abs_le]
        constructor
        · have : -|t| * (N n : ℝ) ≤ t * (N n : ℝ) :=
            mul_le_mul_of_nonneg_right (neg_abs_le t) (by linarith)
          linarith
        · have : t * (N n : ℝ) ≤ |t| * (N n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self t) (by linarith)
          linarith
      have hceil : |t| + 1 ≤ (m : ℝ) := by
        have h := Nat.le_ceil |t|
        dsimp [m]; push_cast; linarith
      have hnat_R : ((⌊t * (N n : ℝ)⌋.natAbs : ℕ) : ℝ) ≤ ((m * N n : ℕ) : ℝ) := by
        calc ((⌊t * (N n : ℝ)⌋.natAbs : ℕ) : ℝ)
            = (|(⌊t * (N n : ℝ)⌋ : ℤ)| : ℝ) := by
              rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          _ ≤ (|t| + 1) * (N n : ℝ) := habs_le
          _ ≤ (m : ℝ) * (N n : ℝ) := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
          _ = ((m * N n : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast hnat_R
    obtain ⟨y, -, hy⟩ := (isCompact_U₀_pow D m).ultrafilter_le_nhds
      (u.map fun n ↦ h n ^ (⌊t * (N n : ℝ)⌋ : ℤ)) (Filter.le_principal_iff.mpr hmem)
    exact ⟨y, hy⟩
  choose γfun hγlim using hpt
  have hγ_add : ∀ s t : ℝ, γfun (s + t) = γfun s * γfun t := fun s t ↦ by
    have hdiff : Tendsto (fun n : ℕ ↦
        h n ^ (⌊(s + t) * (N n : ℝ)⌋ : ℤ) * (h n ^ (⌊s * (N n : ℝ)⌋ : ℤ) *
          h n ^ (⌊t * (N n : ℝ)⌋ : ℤ))⁻¹) (u : Filter ℕ) (𝓝 (1 : G)) := by
      refine D.tendsto_of_tendsto_gleasonNorm ?_
      refine squeeze_zero (fun n ↦ gleasonNorm_nonneg D.U₀ _) (fun n ↦ ?_) (hε_lim.mono_left hu_le)
      rw [inv_one, mul_one]
      let a : ℤ := ⌊s * (N n : ℝ)⌋
      let b : ℤ := ⌊t * (N n : ℝ)⌋
      let c : ℤ := ⌊(s + t) * (N n : ℝ)⌋
      have ha1 : (a : ℝ) ≤ s * (N n : ℝ) := Int.floor_le _
      have hb1 : (b : ℝ) ≤ t * (N n : ℝ) := Int.floor_le _
      have ha2 : s * (N n : ℝ) < (a : ℝ) + 1 := Int.lt_floor_add_one _
      have hb2 : t * (N n : ℝ) < (b : ℝ) + 1 := Int.lt_floor_add_one _
      have hc_ge : a + b ≤ c := Int.le_floor.mpr (by push_cast; linarith)
      have hc_lt : c < a + b + 2 := by
        have hlt : (s + t) * (N n : ℝ) < ((a + b + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact Int.floor_lt.mpr hlt
      have heq : h n ^ c * (h n ^ a * h n ^ b)⁻¹ = h n ^ (c - (a + b)) := by
        rw [← zpow_add, ← zpow_sub]
      rw [heq]
      have hcase : c - (a + b) = 0 ∨ c - (a + b) = 1 := by omega
      rcases hcase with h0 | h1
      · rw [h0, zpow_zero, gleasonNorm_one]; exact le_of_lt (hε_pos n)
      · rw [h1, zpow_one]
    have hmul := hdiff.mul ((hγlim s).mul (hγlim t))
    rw [one_mul] at hmul
    have hmul' : Tendsto (fun n : ℕ ↦ h n ^ (⌊(s + t) * (N n : ℝ)⌋ : ℤ)) (u : Filter ℕ)
        (𝓝 (γfun s * γfun t)) := hmul.congr fun n ↦ by group
    exact tendsto_nhds_unique (hγlim (s + t)) hmul'
  have hγ_norm_le : ∀ t : ℝ, gleasonNorm D.U₀ (γfun t) ≤ (D.δ / 4) * |t| := fun t ↦ by
    have hlim := (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt.tendsto.comp
      (hγlim t)
    have hbound : Tendsto (fun n ↦ (D.δ / 4) * |t| + ε n) (u : Filter ℕ)
        (𝓝 ((D.δ / 4) * |t|)) := by
      simpa using tendsto_const_nhds.add (hε_lim.mono_left hu_le)
    refine le_of_tendsto_of_tendsto hlim hbound (hu_le (hN_bounds.mono fun n ⟨_, _, hNup⟩ ↦ ?_))
    have hfloor : (|(⌊t * (N n : ℝ)⌋ : ℤ)| : ℝ) ≤ |t| * (N n : ℝ) + 1 := by
      have h1 : t * (N n : ℝ) - 1 < (⌊t * (N n : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
      have h2 : (⌊t * (N n : ℝ)⌋ : ℝ) ≤ t * (N n : ℝ) := Int.floor_le _
      rw [abs_le]
      constructor
      · have : -|t| * (N n : ℝ) ≤ t * (N n : ℝ) :=
          mul_le_mul_of_nonneg_right (neg_abs_le t) (Nat.cast_nonneg _)
        linarith
      · have : t * (N n : ℝ) ≤ |t| * (N n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self t) (Nat.cast_nonneg _)
        linarith
    calc gleasonNorm D.U₀ (h n ^ (⌊t * (N n : ℝ)⌋ : ℤ))
        ≤ (|(⌊t * (N n : ℝ)⌋ : ℤ)| : ℝ) * ε n := gleasonNorm_zpow_le D.inv_U₀ (h n) _
      _ ≤ (|t| * (N n : ℝ) + 1) * ε n := mul_le_mul_of_nonneg_right hfloor (le_of_lt (hε_pos n))
      _ = |t| * ((N n : ℝ) * ε n) + ε n := by ring
      _ ≤ |t| * (D.δ / 4) + ε n := add_le_add
            (mul_le_mul_of_nonneg_left hNup (abs_nonneg t)) le_rfl
      _ = (D.δ / 4) * |t| + ε n := by ring
  have hγ0 : γfun 0 = 1 := by
    have h0 := hγ_norm_le 0
    simp only [abs_zero, mul_zero] at h0
    exact (D.norm_eq_zero_iff (γfun 0)).mp (le_antisymm h0 (gleasonNorm_nonneg D.U₀ _))
  have hγ_cont : Continuous γfun := by
    have hcont0 : ContinuousAt γfun 0 := by
      rw [ContinuousAt, hγ0]
      refine D.tendsto_of_tendsto_gleasonNorm ?_
      have h0 : Tendsto (fun t : ℝ ↦ (D.δ / 4) * |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_abs.const_mul (D.δ / 4)).continuousAt (x := (0 : ℝ)) |>.tendsto
      refine squeeze_zero (fun t ↦ gleasonNorm_nonneg D.U₀ _) (fun t ↦ ?_) h0
      rw [inv_one, mul_one]
      exact hγ_norm_le t
    rw [continuous_iff_continuousAt]
    intro t₀
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      simpa using (continuous_sub_right t₀).continuousAt (x := t₀) |>.tendsto
    have h1 := ((continuous_const_mul (γfun t₀)).continuousAt.tendsto).comp
      (hcont0.tendsto.comp hshift)
    rw [hγ0, mul_one] at h1
    exact h1.congr fun t ↦ by simp only [Function.comp_apply, ← hγ_add, add_sub_cancel]
  let γ : LieSpace D := ⟨⟨γfun, hγ_add, hγ_cont⟩⟩
  have hγ_norm : ‖γ‖ ≤ D.δ / 4 := oneParamNorm_le hγ_norm_le
  -- Step 6: Show `(N n : ℝ) * gleasonNorm D.U₀ (h n * (γ.val (1 / N n))⁻¹) → 0` along `u`.
  let t₀ : ℝ := min 1 ((D.δ / 4) / (D.cConj * D.cComm * ‖γ‖ + 1))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos (by linarith [D.δ_pos]) (by
    have hnn : 0 ≤ D.cConj * D.cComm * ‖γ‖ :=
      mul_nonneg (mul_nonneg (le_of_lt D.cConj_pos) (le_of_lt D.cComm_pos)) (norm_nonneg γ)
    linarith))
  have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
  have ht₀_mul : t₀ * D.cConj * D.cComm * ‖γ‖ ≤ D.δ / 4 := by
    have h1 : t₀ ≤ (D.δ / 4) / (D.cConj * D.cComm * ‖γ‖ + 1) := min_le_right _ _
    have hden : 0 < D.cConj * D.cComm * ‖γ‖ + 1 := by
      have hnn : 0 ≤ D.cConj * D.cComm * ‖γ‖ :=
        mul_nonneg (mul_nonneg (le_of_lt D.cConj_pos) (le_of_lt D.cComm_pos)) (norm_nonneg γ)
      linarith
    have h2 : t₀ * (D.cConj * D.cComm * ‖γ‖ + 1) ≤ D.δ / 4 := (le_div_iff₀ hden).mp h1
    linarith
  let M : ℕ → ℕ := fun n ↦ Nat.floor (t₀ * (N n : ℝ))
  let b : ℕ → G := fun n ↦ γ.val (1 / (N n : ℝ))
  let z : ℕ → G := fun n ↦ h n * (b n)⁻¹
  have hMN_lim : Tendsto (fun n ↦ (M n : ℝ) / (N n : ℝ)) atTop (𝓝 t₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n ↦ t₀ - 1 / (N n : ℝ)) (h := fun _ ↦ t₀) ?_ tendsto_const_nhds ?_ ?_
    · have hinv : Tendsto (fun n ↦ (1 : ℝ) / (N n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hN_atTop
      simpa using tendsto_const_nhds.sub hinv
    · refine hN_bounds.mono fun n ⟨hN1, _, _⟩ ↦ ?_
      have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
      have hgt : t₀ * (N n : ℝ) - 1 < (M n : ℝ) := Nat.sub_one_lt_floor _
      rw [le_div_iff₀ hNpos, sub_mul, one_div_mul_cancel (ne_of_gt hNpos)]
      exact le_of_lt hgt
    · refine hN_bounds.mono fun n ⟨hN1, _, _⟩ ↦ ?_
      have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
      have hle : (M n : ℝ) ≤ t₀ * (N n : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hNpos))
      exact (div_le_iff₀ hNpos).mpr hle
  have herr_lim : Tendsto (fun n ↦ gleasonNorm D.U₀ (h n ^ M n * (b n ^ M n)⁻¹))
      (u : Filter ℕ) (𝓝 0) := by
    have hhM : Tendsto (fun n ↦ h n ^ M n) (u : Filter ℕ) (𝓝 (γ.val t₀)) := by
      refine (hγlim t₀).congr' (hu_le (hN_bounds.mono fun n ⟨_, _, _⟩ ↦ ?_))
      have hnn : 0 ≤ t₀ * (N n : ℝ) := mul_nonneg (le_of_lt ht₀_pos) (Nat.cast_nonneg _)
      have hcast : (⌊t₀ * (N n : ℝ)⌋ : ℤ) = (M n : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨Nat.floor_le hnn, Nat.lt_floor_add_one _⟩
      rw [hcast, zpow_natCast]
    have hbM : Tendsto (fun n ↦ b n ^ M n) (u : Filter ℕ) (𝓝 (γ.val t₀)) := by
      have h1 := γ.val.continuous.continuousAt (x := t₀) |>.tendsto.comp (hMN_lim.mono_left hu_le)
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_apply, b, ← γ.val.map_nat_mul]
      congr 1; ring
    have hprod := hhM.mul ((continuous_inv.continuousAt.tendsto).comp hbM)
    rw [mul_inv_cancel] at hprod
    have hgn := (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt (x := (1 : G))
      |>.tendsto.comp hprod
    simpa only [Function.comp_def, gleasonNorm_one] using hgn
  have hNz_lim : Tendsto (fun n ↦ (N n : ℝ) * gleasonNorm D.U₀ (z n)) (u : Filter ℕ) (𝓝 0) := by
    have hM_ge : ∀ᶠ n in atTop, (t₀ / 2) * (N n : ℝ) ≤ (M n : ℝ) := by
      have hlt := (Metric.tendsto_nhds.mp hMN_lim) (t₀ / 2) (by linarith)
      filter_upwards [hN_bounds, hlt] with n ⟨hN1, _, _⟩ hdist
      have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
      rw [Real.dist_eq, abs_lt] at hdist
      exact (le_div_iff₀ hNpos).mp (by linarith)
    have hscaled : Tendsto (fun n ↦ (8 / (D.δ * t₀)) *
        gleasonNorm D.U₀ (h n ^ M n * (b n ^ M n)⁻¹)) (u : Filter ℕ) (𝓝 0) := by
      simpa using herr_lim.const_mul (8 / (D.δ * t₀))
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg _) (gleasonNorm_nonneg D.U₀ _)) ?_ hscaled
    filter_upwards [hu_le hN_bounds, hu_le hM_ge] with n ⟨hN1, _, hNup⟩ hMlow
    have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
    have hM_le : (M n : ℝ) ≤ t₀ * (N n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hNpos))
    have hbn_le : gleasonNorm D.U₀ (b n) ≤ ‖γ‖ / (N n : ℝ) := by
      have h1 := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ γ.val (1 / (N n : ℝ))
      rw [abs_of_pos (one_div_pos.mpr hNpos), ← norm_def, mul_one_div] at h1
      exact h1
    have hzn_le : gleasonNorm D.U₀ (z n) ≤ (D.δ / 2) / (N n : ℝ) := by
      calc gleasonNorm D.U₀ (z n)
          ≤ gleasonNorm D.U₀ (h n) + gleasonNorm D.U₀ ((b n)⁻¹) := gleasonNorm_mul_le D.U₀ _ _
        _ = ε n + gleasonNorm D.U₀ (b n) := by rw [gleasonNorm_inv D.inv_U₀]
        _ ≤ (D.δ / 4) / (N n : ℝ) + (D.δ / 4) / (N n : ℝ) := by
            refine add_le_add ((le_div_iff₀ hNpos).mpr (by linarith)) ?_
            exact le_trans hbn_le (div_le_div_of_nonneg_right hγ_norm (le_of_lt hNpos))
        _ = (D.δ / 2) / (N n : ℝ) := by ring
    have hMzn_le : (M n : ℝ) * gleasonNorm D.U₀ (z n) ≤ D.δ / 2 := by
      calc (M n : ℝ) * gleasonNorm D.U₀ (z n)
          ≤ (t₀ * (N n : ℝ)) * ((D.δ / 2) / (N n : ℝ)) :=
            mul_le_mul hM_le hzn_le (gleasonNorm_nonneg D.U₀ _)
              (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hNpos))
        _ = t₀ * (D.δ / 2) := by field_simp [ne_of_gt hNpos]
        _ ≤ 1 * (D.δ / 2) := mul_le_mul_of_nonneg_right ht₀_le1 (by linarith [D.δ_pos])
        _ = D.δ / 2 := one_mul _
    have hz_mem : ∀ j : ℕ, j ≤ M n → z n ^ j ∈ D.U₀ := fun j hj ↦ D.mem_of_norm_lt (by
      calc gleasonNorm D.U₀ (z n ^ j) ≤ (j : ℝ) * gleasonNorm D.U₀ (z n) :=
            gleasonNorm_pow_le D.U₀ _ j
        _ ≤ (M n : ℝ) * gleasonNorm D.U₀ (z n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (gleasonNorm_nonneg D.U₀ _)
        _ ≤ D.δ / 2 := hMzn_le
        _ < D.δ := by linarith [D.δ_pos])
    have hb_mem : ∀ j : ℕ, j ≤ M n → b n ^ j ∈ D.U₀ := fun j hj ↦ D.mem_of_norm_lt (by
      calc gleasonNorm D.U₀ (b n ^ j) ≤ (j : ℝ) * gleasonNorm D.U₀ (b n) :=
            gleasonNorm_pow_le D.U₀ _ j
        _ ≤ (M n : ℝ) * (‖γ‖ / (N n : ℝ)) :=
            mul_le_mul (by exact_mod_cast hj) hbn_le (gleasonNorm_nonneg D.U₀ _)
              (Nat.cast_nonneg _)
        _ ≤ (t₀ * (N n : ℝ)) * ((D.δ / 4) / (N n : ℝ)) :=
            mul_le_mul hM_le (div_le_div_of_nonneg_right hγ_norm (le_of_lt hNpos))
              (div_nonneg (norm_nonneg γ) (le_of_lt hNpos))
              (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hNpos))
        _ = t₀ * (D.δ / 4) := by field_simp [ne_of_gt hNpos]
        _ ≤ D.δ / 4 := by nlinarith [D.δ_pos]
        _ < D.δ := by linarith [D.δ_pos])
    have hcomm := D.norm_mul_pow_mul_inv_pow_mul_pow_le hz_mem hb_mem
    have hzb : z n * b n = h n := by simp [z]
    rw [hzb] at hcomm
    have hzM_id : z n ^ M n =
        (h n ^ M n * (z n ^ M n * b n ^ M n)⁻¹)⁻¹ * (h n ^ M n * (b n ^ M n)⁻¹) := by group
    have hzM_le : gleasonNorm D.U₀ (z n ^ M n) ≤
        (M n : ℝ) ^ 2 * D.cConj * D.cComm * gleasonNorm D.U₀ (z n) * gleasonNorm D.U₀ (b n) +
          gleasonNorm D.U₀ (h n ^ M n * (b n ^ M n)⁻¹) := by
      rw [hzM_id]
      calc gleasonNorm D.U₀
            ((h n ^ M n * (z n ^ M n * b n ^ M n)⁻¹)⁻¹ * (h n ^ M n * (b n ^ M n)⁻¹))
          ≤ gleasonNorm D.U₀ (h n ^ M n * (z n ^ M n * b n ^ M n)⁻¹) +
              gleasonNorm D.U₀ (h n ^ M n * (b n ^ M n)⁻¹) := by
              rw [← gleasonNorm_inv D.inv_U₀ (h n ^ M n * (z n ^ M n * b n ^ M n)⁻¹)]
              exact gleasonNorm_mul_le D.U₀ _ _
        _ ≤ _ := add_le_add hcomm le_rfl
    have hpow_ge := D.gleasonNorm_pow_ge hMzn_le
    have hquad_le : (M n : ℝ) ^ 2 * D.cConj * D.cComm * gleasonNorm D.U₀ (z n) *
        gleasonNorm D.U₀ (b n) ≤ (D.δ / 4) * (M n : ℝ) * gleasonNorm D.U₀ (z n) := by
      have hfac_nn : 0 ≤ (M n : ℝ) * D.cConj * D.cComm * gleasonNorm D.U₀ (z n) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt D.cConj_pos))
          (le_of_lt D.cComm_pos)) (gleasonNorm_nonneg D.U₀ _)
      calc (M n : ℝ) ^ 2 * D.cConj * D.cComm * gleasonNorm D.U₀ (z n) * gleasonNorm D.U₀ (b n)
          = ((M n : ℝ) * D.cConj * D.cComm * gleasonNorm D.U₀ (z n)) *
              ((M n : ℝ) * gleasonNorm D.U₀ (b n)) := by ring
        _ ≤ ((M n : ℝ) * D.cConj * D.cComm * gleasonNorm D.U₀ (z n)) * (t₀ * ‖γ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hfac_nn
            calc (M n : ℝ) * gleasonNorm D.U₀ (b n)
                ≤ (t₀ * (N n : ℝ)) * (‖γ‖ / (N n : ℝ)) :=
                  mul_le_mul hM_le hbn_le (gleasonNorm_nonneg D.U₀ _)
                    (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hNpos))
              _ = t₀ * ‖γ‖ := by field_simp [ne_of_gt hNpos]
        _ = (t₀ * D.cConj * D.cComm * ‖γ‖) * ((M n : ℝ) * gleasonNorm D.U₀ (z n)) := by ring
        _ ≤ (D.δ / 4) * ((M n : ℝ) * gleasonNorm D.U₀ (z n)) :=
            mul_le_mul_of_nonneg_right ht₀_mul
              (mul_nonneg (Nat.cast_nonneg _) (gleasonNorm_nonneg D.U₀ _))
        _ = (D.δ / 4) * (M n : ℝ) * gleasonNorm D.U₀ (z n) := by ring
    have hMzn_err : (D.δ / 4) * (M n : ℝ) * gleasonNorm D.U₀ (z n) ≤
        gleasonNorm D.U₀ (h n ^ M n * (b n ^ M n)⁻¹) := by linarith
    have hlow_err : (D.δ * t₀ / 8) * ((N n : ℝ) * gleasonNorm D.U₀ (z n)) ≤
        gleasonNorm D.U₀ (h n ^ M n * (b n ^ M n)⁻¹) := by
      have h1 : (D.δ * t₀ / 8) * ((N n : ℝ) * gleasonNorm D.U₀ (z n)) =
          (D.δ / 4) * ((t₀ / 2) * (N n : ℝ)) * gleasonNorm D.U₀ (z n) := by ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMlow (by linarith [D.δ_pos])) (gleasonNorm_nonneg D.U₀ _))
        hMzn_err
    have hdt_pos : 0 < D.δ * t₀ := mul_pos D.δ_pos ht₀_pos
    have hmul := mul_le_mul_of_nonneg_left hlow_err
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) (le_of_lt hdt_pos))
    have hcancel : (8 / (D.δ * t₀)) * ((D.δ * t₀ / 8) * ((N n : ℝ) * gleasonNorm D.U₀ (z n))) =
        (N n : ℝ) * gleasonNorm D.U₀ (z n) := by
      field_simp [ne_of_gt D.δ_pos, ne_of_gt ht₀_pos]
    linarith
  -- Step 7: Perturb `x n` to `x' n := (1 / N n) • γ + x n` and contradict `D.δ / 8 ≤ N n * ε n`.
  have hNε_lim : Tendsto (fun n ↦ (N n : ℝ) * ε n) (u : Filter ℕ) (𝓝 0) := by
    let err2 : ℕ → ℝ := fun n ↦
      (N n : ℝ) * gleasonNorm D.U₀ (z n) + D.cConj ^ 2 * D.cComm * ‖γ‖ * ‖x n‖
    have herr2_lim : Tendsto err2 (u : Filter ℕ) (𝓝 0) := by
      have hx_norm_lim : Tendsto (fun n ↦ ‖x n‖) (u : Filter ℕ) (𝓝 0) := by
        have h := continuous_norm.continuousAt (x := (0 : LieSpace D)) |>.tendsto.comp
          (hx_lim.mono_left hu_le)
        simpa [Function.comp_def] using h
      have h2 := hx_norm_lim.const_mul (D.cConj ^ 2 * D.cComm * ‖γ‖)
      simpa [err2] using hNz_lim.add h2
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hε_pos n))) ?_ herr2_lim
    have hx_small : ∀ᶠ n in atTop, ‖x n‖ ≤ min (r / 2) (D.δ / 4) := by
      have hpos : 0 < min (r / 2) (D.δ / 4) := lt_min (by linarith) (by linarith [D.δ_pos])
      exact (Metric.tendsto_nhds.mp hx_lim) _ hpos |>.mono fun n hn ↦ by
        rw [dist_zero_right] at hn; exact le_of_lt hn
    have hγN_small : ∀ᶠ n in atTop, ‖γ‖ / (N n : ℝ) ≤ min (r / 2) (D.δ / 4) := by
      have hlim : Tendsto (fun n ↦ ‖γ‖ / (N n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hN_atTop
      have hpos : 0 < min (r / 2) (D.δ / 4) := lt_min (by linarith) (by linarith [D.δ_pos])
      exact (Metric.tendsto_nhds.mp hlim) _ hpos |>.mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg γ) (Nat.cast_nonneg _))]
          at hn
        exact le_of_lt hn
    filter_upwards [hu_le hN_bounds, hu_le hx_small, hu_le hγN_small] with n ⟨hN1, _, _⟩ hxsm hγsm
    have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
    let y : LieSpace D := (1 / (N n : ℝ)) • γ
    have hy_norm : ‖y‖ = ‖γ‖ / (N n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos), one_div, div_eq_inv_mul]
    let x' : LieSpace D := y + x n
    have hx'_mem : x' ∈ Metric.closedBall (0 : LieSpace D) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y + x n‖ ≤ ‖y‖ + ‖x n‖ := norm_add_le y (x n)
        _ ≤ r / 2 + r / 2 := add_le_add (hy_norm ▸ le_trans hγsm (min_le_left _ _))
              (le_trans hxsm (min_le_left _ _))
        _ = r := by ring
    have hmin_le : ε n ≤ gleasonNorm D.U₀ (g n * (exp x')⁻¹) := hxmin n x' hx'_mem
    have hsum_le : (oneParamNorm D.U₀ y.val + oneParamNorm D.U₀ (x n).val) * |(1 : ℝ)| ≤
        D.δ / 2 := by
      rw [abs_one, mul_one, ← norm_def, ← norm_def, hy_norm]
      linarith [le_trans hγsm (min_le_right _ _), le_trans hxsm (min_le_right _ _)]
    have happrox := D.trotterAdd_approx y.val (x n).val hsum_le
    have hy1 : y.val 1 = b n := by simp [y, b, OneParam.scale_apply]
    have hx'1 : (D.trotterAdd y.val (x n).val) 1 = exp x' := rfl
    rw [hy1, hx'1, ← norm_def, ← norm_def, hy_norm, one_pow, mul_one] at happrox
    have hsplit : g n * (exp x')⁻¹ = z n * (exp x' * (b n * exp (x n))⁻¹)⁻¹ := by
      simp only [z, h]; group
    have hε_bd : ε n ≤ gleasonNorm D.U₀ (z n) +
        D.cConj ^ 2 * D.cComm * (‖γ‖ / (N n : ℝ)) * ‖x n‖ := by
      calc ε n ≤ gleasonNorm D.U₀ (g n * (exp x')⁻¹) := hmin_le
        _ = gleasonNorm D.U₀ (z n * (exp x' * (b n * exp (x n))⁻¹)⁻¹) := by rw [hsplit]
        _ ≤ gleasonNorm D.U₀ (z n) + gleasonNorm D.U₀ (exp x' * (b n * exp (x n))⁻¹) := by
            rw [← gleasonNorm_inv D.inv_U₀ (exp x' * (b n * exp (x n))⁻¹)]
            exact gleasonNorm_mul_le D.U₀ _ _
        _ ≤ gleasonNorm D.U₀ (z n) + D.cConj ^ 2 * D.cComm * (‖γ‖ / (N n : ℝ)) * ‖x n‖ :=
            add_le_add le_rfl happrox
    have hmul := mul_le_mul_of_nonneg_left hε_bd (le_of_lt hNpos)
    have hrhs : (N n : ℝ) * (gleasonNorm D.U₀ (z n) +
        D.cConj ^ 2 * D.cComm * (‖γ‖ / (N n : ℝ)) * ‖x n‖) = err2 n := by
      dsimp [err2]; field_simp [ne_of_gt hNpos]
    linarith
  have hge : D.δ / 8 ≤ 0 :=
    ge_of_tendsto hNε_lim (hu_le (hN_bounds.mono fun n ⟨_, hlow, _⟩ ↦ hlow))
  linarith [D.δ_pos]

/-! ### Local Homeomorphism, Quantitative BCH, and Open Connected Component -/

/-- **Local Homeomorphism & Quantitative BCH**: there exist an open radius `r₁ > 0` and a local
logarithm `log : G → LieSpace D` such that `exp '' Metric.ball 0 r₁` is an open symmetric identity
neighborhood homeomorphic to `Metric.ball 0 r₁`, with two-sided Gleason-norm equivalence and
quantitative Baker–Campbell–Hausdorff product estimates. -/
theorem exists_exp_localHomeomorph [FirstCountableTopology G] (D : GleasonFrame G) :
    ∃ (r₁ : ℝ) (log : G → LieSpace D),
      0 < r₁ ∧ r₁ ≤ D.δ / 8 ∧
      IsOpen (exp '' Metric.ball (0 : LieSpace D) r₁) ∧
      (1 : G) ∈ exp '' Metric.ball (0 : LieSpace D) r₁ ∧
      (exp '' Metric.ball (0 : LieSpace D) r₁)⁻¹ = exp '' Metric.ball (0 : LieSpace D) r₁ ∧
      exp '' Metric.closedBall (0 : LieSpace D) r₁ ⊆ D.U₀ ∧
      (∀ x ∈ Metric.closedBall (0 : LieSpace D) r₁, log (exp x) = x) ∧
      (∀ g ∈ exp '' Metric.closedBall (0 : LieSpace D) r₁, exp (log g) = g) ∧
      ContinuousOn log (exp '' Metric.closedBall (0 : LieSpace D) r₁) ∧
      (∀ x y : LieSpace D, ‖x‖ < r₁ / 3 → ‖y‖ < r₁ / 3 →
        exp x * exp y ∈ exp '' Metric.ball (0 : LieSpace D) r₁ ∧
        ‖log (exp x * exp y) - (x + y)‖ ≤
          (4 * D.cConj ^ 2 * D.cComm / D.δ) * ‖x‖ * ‖y‖) := by
  obtain ⟨r_inj, hr_inj_pos, _, hr_inj⟩ := D.oneParam_eq_of_eval_one_eq
  let r₀ : ℝ := min (r_inj / 2) (min (D.δ / 8)
    ((D.δ / 4) / (D.cConj ^ 2 * D.cComm + 1)))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by linarith)
      (lt_min (by linarith [D.δ_pos]) (div_pos (by linarith [D.δ_pos]) ?_))
    have hnn : 0 ≤ D.cConj ^ 2 * D.cComm := mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
    linarith
  have hr₀_inj : Set.InjOn (exp : LieSpace D → G) (Metric.closedBall 0 r₀) := by
    intro x hx y hy hxy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hr_lt : r₀ < r_inj := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact LieSpace.ext (hr_inj x.val y.val (lt_of_le_of_lt hx hr_lt) (lt_of_le_of_lt hy hr_lt) hxy)
  have hE_nhds : exp '' Metric.closedBall (0 : LieSpace D) r₀ ∈ 𝓝 (1 : G) :=
    exp_closedBall_mem_nhds D hr₀_pos hr₀_inj
  let K : Set (LieSpace D) := Metric.closedBall (0 : LieSpace D) r₀
  let E : Set G := exp '' K
  have hK_comp : IsCompact K := isCompact_closedBall_radius D r₀
  let e : K ≃ E := Equiv.Set.imageOfInjOn exp K hr₀_inj
  have he_cont : Continuous e :=
    Continuous.subtype_mk ((continuous_exp D).comp continuous_subtypeVal) _
  have hK_compSpace : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let hHomeo : K ≃ₜ E := @Continuous.homeoOfEquivCompactToT2 K E _ _ hK_compSpace _ e he_cont
  have hpre_open : IsOpen (exp ⁻¹' interior E) := isOpen_interior.preimage (continuous_exp D)
  have h0_mem : (0 : LieSpace D) ∈ exp ⁻¹' interior E := by
    change exp (0 : LieSpace D) ∈ interior E
    rw [exp_zero]
    exact mem_interior_iff_mem_nhds.mpr hE_nhds
  obtain ⟨r_int, hr_int_pos, hr_int_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  let r₁ : ℝ := min (r₀ / 2) (min (r_int / 2) ((D.δ / 8) / (D.cConj ^ 2 * D.cComm + 1)))
  have hr₁_pos : 0 < r₁ := by
    refine lt_min (by linarith) (lt_min (by linarith) (div_pos (by linarith [D.δ_pos]) ?_))
    have hnn : 0 ≤ D.cConj ^ 2 * D.cComm := mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
    linarith
  have hr₁_le_r₀ : r₁ ≤ r₀ := le_trans (min_le_left _ _) (by linarith)
  have hr₁_le_δ : r₁ ≤ D.δ / 8 :=
    le_trans hr₁_le_r₀ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hball_open_of_le : ∀ r' : ℝ, 0 < r' → r' ≤ r₁ →
      IsOpen (exp '' Metric.ball (0 : LieSpace D) r') := fun r' hr'pos hr'le ↦ by
    have hsub_K : Metric.ball (0 : LieSpace D) r' ⊆ K := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hsub_int : exp '' Metric.ball (0 : LieSpace D) r' ⊆ interior E := by
      rintro _ ⟨x, hx, rfl⟩
      exact hr_int_sub (by
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢
        have : r₁ < r_int := lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        linarith)
    let S : Set K := (Subtype.val : K → LieSpace D) ⁻¹' Metric.ball (0 : LieSpace D) r'
    have hS_open : IsOpen S := Metric.isOpen_ball.preimage continuous_subtypeVal
    have himg_open : IsOpen (hHomeo '' S) := hHomeo.isOpenMap S hS_open
    rw [isOpen_induced_iff] at himg_open
    obtain ⟨W, hW_open, hW_eq⟩ := himg_open
    have heq_set : exp '' Metric.ball (0 : LieSpace D) r' = W ∩ interior E := by
      ext g
      constructor
      · intro hg
        have hgE : g ∈ E := interior_subset (hsub_int hg)
        refine ⟨?_, hsub_int hg⟩
        have hg' : (⟨g, hgE⟩ : E) ∈ hHomeo '' S := by
          rcases hg with ⟨x, hx, rfl⟩
          exact ⟨⟨x, hsub_K hx⟩, hx, rfl⟩
        rw [← hW_eq] at hg'
        exact hg'
      · rintro ⟨hgW, hgint⟩
        have hg' : (⟨g, interior_subset hgint⟩ : E) ∈ (Subtype.val : E → G) ⁻¹' W := hgW
        rw [hW_eq] at hg'
        rcases hg' with ⟨⟨x, hxK⟩, hxS, hxe⟩
        exact ⟨x, hxS, congrArg Subtype.val hxe⟩
    rw [heq_set]
    exact hW_open.inter isOpen_interior
  have hpre_mul : IsOpen ((fun p : LieSpace D × LieSpace D ↦ exp p.1 * exp p.2) ⁻¹'
      (exp '' Metric.ball (0 : LieSpace D) r₁)) :=
    (hball_open_of_le r₁ hr₁_pos le_rfl).preimage
      (((continuous_exp D).comp continuous_fst).mul ((continuous_exp D).comp continuous_snd))
  have h00 : ((0 : LieSpace D), (0 : LieSpace D)) ∈
      (fun p : LieSpace D × LieSpace D ↦ exp p.1 * exp p.2) ⁻¹'
        (exp '' Metric.ball (0 : LieSpace D) r₁) := by
    simp only [Set.mem_preimage, exp_zero, mul_one]
    exact ⟨0, Metric.mem_ball_self hr₁_pos, exp_zero⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hpre_mul (0, 0) h00
  let r_fin : ℝ := min r₁ r₂
  have hr_fin_pos : 0 < r_fin := lt_min hr₁_pos hr₂_pos
  have hr_fin_le1 : r_fin ≤ r₁ := min_le_left _ _
  have hr_fin_le_r₀ : r_fin ≤ r₀ := le_trans hr_fin_le1 hr₁_le_r₀
  classical
  let log : G → LieSpace D := fun g ↦ if hg : g ∈ E then (hHomeo.symm ⟨g, hg⟩).val else 0
  have hlog_exp : ∀ x ∈ K, log (exp x) = x := fun x hx ↦ by
    have hxE : exp x ∈ E := ⟨x, hx, rfl⟩
    have hlg : log (exp x) = (hHomeo.symm ⟨exp x, hxE⟩).val := by simp [log, hxE]
    rw [hlg]
    have h1 : (⟨exp x, hxE⟩ : E) = hHomeo ⟨x, hx⟩ := rfl
    rw [h1, hHomeo.symm_apply_apply]
  have hexp_log : ∀ g ∈ E, exp (log g) = g := fun g hg ↦ by
    have hlg : log g = (hHomeo.symm ⟨g, hg⟩).val := by simp [log, hg]
    rw [hlg]
    exact congrArg Subtype.val (hHomeo.apply_symm_apply ⟨g, hg⟩)
  have hlog_cont : ContinuousOn log E := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : E.domRestrict log = Subtype.val ∘ hHomeo.symm := by
      funext ⟨g, hg⟩
      simp [Set.domRestrict, log, hg]
    rw [heq]
    exact continuous_subtypeVal.comp hHomeo.symm.continuous
  have hsub_K_fin : Metric.closedBall (0 : LieSpace D) r_fin ⊆ K :=
    Metric.closedBall_subset_closedBall hr_fin_le_r₀
  have hsub_E_fin : exp '' Metric.closedBall (0 : LieSpace D) r_fin ⊆ E :=
    Set.image_mono hsub_K_fin
  refine ⟨r_fin, log, hr_fin_pos, le_trans hr_fin_le1 hr₁_le_δ,
    hball_open_of_le r_fin hr_fin_pos hr_fin_le1,
    ⟨0, Metric.mem_ball_self hr_fin_pos, exp_zero⟩, ?_, ?_,
    fun x hx ↦ hlog_exp x (hsub_K_fin hx),
    fun g hg ↦ hexp_log g (hsub_E_fin hg),
    hlog_cont.mono hsub_E_fin, ?_⟩
  · ext g
    simp only [Set.mem_inv, Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, hgx⟩
      refine ⟨-x, by rwa [norm_neg], ?_⟩
      rw [exp_neg, hgx, inv_inv]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨-x, by rwa [norm_neg], ?_⟩
      rw [exp_neg]
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine D.mem_of_norm_lt (lt_of_le_of_lt (gleasonNorm_exp_le x) ?_)
    linarith [le_trans hr_fin_le1 hr₁_le_δ, D.δ_pos]
  · intro x y hx hy
    have hxy_ball : ((x, y) : LieSpace D × LieSpace D) ∈ Metric.ball ((0 : LieSpace D), 0) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
      have hrf : r_fin ≤ r₂ := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hprod_in_r1 : exp x * exp y ∈ exp '' Metric.ball (0 : LieSpace D) r₁ := hr₂_sub hxy_ball
    have hprod_E : exp x * exp y ∈ E := by
      rcases hprod_in_r1 with ⟨u, hu, heq⟩
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact ⟨u, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, heq⟩
    let z : LieSpace D := log (exp x * exp y)
    have hz_exp : exp z = exp x * exp y := hexp_log _ hprod_E
    have hz_norm : ‖z‖ < r₁ := by
      rcases hprod_in_r1 with ⟨u, hu, heq⟩
      rw [Metric.mem_ball, dist_zero_right] at hu
      have huK : u ∈ K := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have : z = u := by dsimp [z]; rw [← heq, hlog_exp u huK]
      rwa [this]
    let w : LieSpace D := z - (x + y)
    have hxy_norm : ‖x + y‖ ≤ r_fin := by
      calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
        _ ≤ r_fin / 3 + r_fin / 3 := add_le_add (le_of_lt hx) (le_of_lt hy)
        _ ≤ r_fin := by linarith
    have hw_tri : ‖w‖ ≤ ‖z‖ + ‖x + y‖ := norm_sub_le z (x + y)
    have hw_norm : ‖w‖ ≤ D.δ / 2 := by
      linarith [hz_norm, hxy_norm, hr₁_le_δ, hr_fin_le1, D.δ_pos]
    have hsum_w : (oneParamNorm D.U₀ w.val + oneParamNorm D.U₀ (x + y).val) * |(1 : ℝ)| ≤
        D.δ / 2 := by
      rw [abs_one, mul_one, ← norm_def, ← norm_def]
      linarith [hw_tri, hz_norm, hxy_norm, hr₁_le_δ, hr_fin_le1, D.δ_pos]
    have happrox1 := D.trotterAdd_approx w.val (x + y).val hsum_w
    have hwxy : w + (x + y) = z := sub_add_cancel z (x + y)
    have hval1 : (D.trotterAdd w.val (x + y).val) 1 = exp z := by
      rw [← add_val, hwxy]; rfl
    rw [hval1, ← norm_def, ← norm_def, one_pow, mul_one] at happrox1
    have hsum_xy : (oneParamNorm D.U₀ x.val + oneParamNorm D.U₀ y.val) * |(1 : ℝ)| ≤ D.δ / 2 := by
      rw [abs_one, mul_one, ← norm_def, ← norm_def]
      linarith [le_trans hr_fin_le1 hr₁_le_δ, D.δ_pos]
    have happrox2 := D.trotterAdd_approx x.val y.val hsum_xy
    have hval2 : (D.trotterAdd x.val y.val) 1 = exp (x + y) := rfl
    rw [hval2, ← norm_def, ← norm_def, one_pow, mul_one] at happrox2
    have hid_w : exp w =
        (exp z * (exp w * exp (x + y))⁻¹)⁻¹ * (exp (x + y) * (exp x * exp y)⁻¹)⁻¹ := by
      rw [hz_exp]; group
    have hgn_w_le : gleasonNorm D.U₀ (exp w) ≤
        D.cConj ^ 2 * D.cComm * ‖w‖ * ‖x + y‖ + D.cConj ^ 2 * D.cComm * ‖x‖ * ‖y‖ := by
      rw [hid_w]
      calc gleasonNorm D.U₀
            ((exp z * (exp w * exp (x + y))⁻¹)⁻¹ * (exp (x + y) * (exp x * exp y)⁻¹)⁻¹)
          ≤ gleasonNorm D.U₀ (exp z * (exp w * exp (x + y))⁻¹) +
              gleasonNorm D.U₀ (exp (x + y) * (exp x * exp y)⁻¹) := by
              rw [← gleasonNorm_inv D.inv_U₀ (exp z * (exp w * exp (x + y))⁻¹),
                ← gleasonNorm_inv D.inv_U₀ (exp (x + y) * (exp x * exp y)⁻¹)]
              exact gleasonNorm_mul_le D.U₀ _ _
        _ ≤ _ := add_le_add happrox1 happrox2
    have hlow_w := gleasonNorm_exp_ge hw_norm
    have hC_r₁ : D.cConj ^ 2 * D.cComm * r₁ ≤ D.δ / 8 := by
      have hr₁_c : r₁ ≤ (D.δ / 8) / (D.cConj ^ 2 * D.cComm + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hnn : 0 ≤ D.cConj ^ 2 * D.cComm := mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
      have hden : 0 < D.cConj ^ 2 * D.cComm + 1 := by linarith
      have h1 : r₁ * (D.cConj ^ 2 * D.cComm + 1) ≤ D.δ / 8 := (le_div_iff₀ hden).mp hr₁_c
      nlinarith [hr₁_pos]
    have habsorb : D.cConj ^ 2 * D.cComm * ‖x + y‖ ≤ D.δ / 4 := by
      have hnn : 0 ≤ D.cConj ^ 2 * D.cComm := mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
      calc D.cConj ^ 2 * D.cComm * ‖x + y‖ ≤ D.cConj ^ 2 * D.cComm * r₁ :=
            mul_le_mul_of_nonneg_left (le_trans hxy_norm hr_fin_le1) hnn
        _ ≤ D.δ / 8 := hC_r₁
        _ ≤ D.δ / 4 := by linarith [D.δ_pos]
    have h4w : (D.δ / 4) * ‖w‖ ≤ D.cConj ^ 2 * D.cComm * ‖x‖ * ‖y‖ := by
      have h1 : D.cConj ^ 2 * D.cComm * ‖w‖ * ‖x + y‖ ≤ (D.δ / 4) * ‖w‖ := by
        calc D.cConj ^ 2 * D.cComm * ‖w‖ * ‖x + y‖
            = (D.cConj ^ 2 * D.cComm * ‖x + y‖) * ‖w‖ := by ring
          _ ≤ (D.δ / 4) * ‖w‖ := mul_le_mul_of_nonneg_right habsorb (norm_nonneg w)
      linarith
    have hw_bd : ‖w‖ ≤ (4 * D.cConj ^ 2 * D.cComm / D.δ) * ‖x‖ * ‖y‖ := by
      have hmul := mul_le_mul_of_nonneg_left h4w
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt D.δ_pos))
      have hcancel : (4 / D.δ) * ((D.δ / 4) * ‖w‖) = ‖w‖ := by field_simp [ne_of_gt D.δ_pos]
      have hrhs : (4 / D.δ) * (D.cConj ^ 2 * D.cComm * ‖x‖ * ‖y‖) =
          (4 * D.cConj ^ 2 * D.cComm / D.δ) * ‖x‖ * ‖y‖ := by ring
      linarith
    have hw_half : ‖w‖ ≤ (1 / 2) * ‖y‖ := by
      have hnn : 0 ≤ D.cConj ^ 2 * D.cComm := mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
      have hx_r1 : ‖x‖ ≤ r₁ := by linarith
      have h1 : D.cConj ^ 2 * D.cComm * ‖x‖ ≤ D.δ / 8 :=
        le_trans (mul_le_mul_of_nonneg_left hx_r1 hnn) hC_r₁
      have h2 : (4 * D.cConj ^ 2 * D.cComm / D.δ) * ‖x‖ ≤ 1 / 2 := by
        have hrew : (4 * D.cConj ^ 2 * D.cComm / D.δ) * ‖x‖ =
            (4 / D.δ) * (D.cConj ^ 2 * D.cComm * ‖x‖) := by ring
        rw [hrew]
        calc (4 / D.δ) * (D.cConj ^ 2 * D.cComm * ‖x‖)
            ≤ (4 / D.δ) * (D.δ / 8) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) (le_of_lt D.δ_pos))
          _ = 1 / 2 := by field_simp [ne_of_gt D.δ_pos]; norm_num
      exact le_trans hw_bd (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
    refine ⟨⟨z, ?_, hz_exp⟩, hw_bd⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hz_tri : ‖z‖ ≤ ‖x + y‖ + ‖w‖ := by
      have : z = (x + y) + w := by dsimp [w]; abel
      rw [this]; exact norm_add_le (x + y) w
    have hxy_tri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    linarith

/-- **Openness of the Connected Component of an NSS Group**: in any locally compact Hausdorff
first-countable topological group `G` admitting a `GleasonFrame`, the identity component
`Subgroup.connectedComponentOfOne G` is open in `G`. -/
theorem isOpen_connectedComponentOfOne [FirstCountableTopology G] (D : GleasonFrame G) :
    IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
  obtain ⟨r₁, _, hr₁_pos, _, hopen, h1mem, -, -, -, -, -, -⟩ := exists_exp_localHomeomorph D
  have hconn : IsConnected (exp '' Metric.ball (0 : LieSpace D) r₁) :=
    ((convex_ball (0 : LieSpace D) r₁).isConnected
      ⟨0, Metric.mem_ball_self hr₁_pos⟩).image exp (continuous_exp D).continuousOn
  have hsub : exp '' Metric.ball (0 : LieSpace D) r₁ ⊆
      (Subgroup.connectedComponentOfOne G : Set G) :=
    hconn.subset_connectedComponent h1mem
  exact Subgroup.isOpen_of_mem_nhds (Subgroup.connectedComponentOfOne G)
    (Filter.mem_of_superset (hopen.mem_nhds h1mem) hsub)

/-- **Discreteness at Lie Dimension Zero**: if `Module.finrank ℝ (LieSpace D) = 0`, then `G` is
discrete. -/
theorem discreteTopology_of_finrank_eq_zero [FirstCountableTopology G] (D : GleasonFrame G)
    (h0 : Module.finrank ℝ (LieSpace D) = 0) : DiscreteTopology G := by
  obtain ⟨r₁, _, hr₁_pos, _, hopen, _, -, -, -, -, -, -⟩ := exists_exp_localHomeomorph D
  have hsub : Subsingleton (LieSpace D) := Module.finrank_zero_iff.mp h0
  have heq : exp '' Metric.ball (0 : LieSpace D) r₁ = {1} := by
    ext g
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, rfl⟩
      rw [Subsingleton.elim x 0, exp_zero]
    · rintro rfl
      exact ⟨0, Metric.mem_ball_self hr₁_pos, exp_zero⟩
  rw [heq] at hopen
  exact discreteTopology_iff_isOpen_singleton.mpr fun g ↦ by
    have htrans : ({g} : Set G) = (fun y ↦ g⁻¹ * y) ⁻¹' ({1} : Set G) := by
      ext y; simp [eq_comm]
    rw [htrans]
    exact hopen.preimage (continuous_const.mul continuous_id)

end ExpAndAd

end LieSpace

end Group

