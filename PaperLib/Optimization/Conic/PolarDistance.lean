module

public import PaperLib.Optimization.Conic.VolumeCharacteristic

/-!
# Cone Distance Duality, Cone Order Laws, and Conic Lifting

This module develops Hilbert-space distance-to-cone duality, algebraic laws for cone-induced
preorders, and perspective conic lifting of bounded closed convex sets:

1. **Distance-to-cone duality**: in any complete real inner product space `E` (without
   finite-dimensionality assumptions), `Metric.infDist u (K : Set E)` equals `‖u - K.proj u‖`
   and `‖K.polar.proj u‖`, dualizes to `Metric.infDist u (K.polar : Set E) = ‖K.proj u‖`, and
   equals the attained support supremum over `(K.polar : Set E) ∩ Metric.closedBall 0 1` (and
   symmetrically for `K.polar` over `(K : Set E) ∩ Metric.closedBall 0 1`).
2. **Cone order algebraic laws**: compatibility of `ProperCone.ConeLe` with addition, nonnegative
   scalar multiplication, cancellation of cone summands, and the distance bound
   `Metric.infDist y (K : Set E) ≤ ‖x‖` whenever `K.ConeLe x y`.
3. **Conic lifting (`ProperCone.liftedCone`)**: perspective closure
   `{(0, 0)} ∪ {(t, v) | 0 < t ∧ (κ / t) • v ∈ X}` of a bounded closed convex set `X` at height
   `κ > 0` in `WithLp 2 (ℝ × E)`, with scaling characterizations, polar characterization,
   self-containment `-u ∈ polar` under `∀ x ∈ X, ‖x‖ ≤ κ`, and lifted norm bounds.
4. **Nontrivial witnesses**: concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` for
   `liftedCone` on the closed unit ball, its polar cone, and distance-to-cone duality on
   `ProperCone.nonnegOrthant (Fin 2)`.

## Main declarations

- `ProperCone.infDist_eq_norm_sub_proj`, `ProperCone.infDist_eq_norm_polar_proj`,
  `ProperCone.infDist_polar_eq_norm_proj`, `ProperCone.norm_proj_le_norm`,
  `ProperCone.norm_polar_proj_le_norm`, `ProperCone.infDist_polar_eq_norm_of_mem`,
  `ProperCone.infDist_eq_sSup_inner_polar_inter_closedBall`,
  `ProperCone.exists_mem_polar_inter_closedBall_inner_eq_infDist`,
  `ProperCone.infDist_polar_eq_sSup_inner_inter_closedBall`,
  `ProperCone.exists_mem_inter_closedBall_inner_eq_infDist_polar`.
- `ProperCone.ConeLe.add`, `ProperCone.ConeLe.smul`, `ProperCone.ConeLe.of_add_mem_left`,
  `ProperCone.ConeLe.of_add_mem_right`, `ProperCone.infDist_le_norm_of_coneLe`.
- `ProperCone.liftedCone`, `ProperCone.mem_liftedCone_iff`, `ProperCone.mem_liftedCone_kappa_smul`,
  `ProperCone.mem_liftedCone_iff_exists_smul`, `ProperCone.mem_polar_liftedCone_iff`,
  `ProperCone.neg_mem_polar_liftedCone_of_mem`, `ProperCone.norm_toLp_le_sqrt_two_mul_of_norm_le`.

## References

* Julien Grand-Clément, Christian Kroer, *Solving optimization problems with Blackwell
  approachability*, arXiv:2202.12277 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ProperCone

/-! ### Distance-to-cone duality in complete real inner product spaces -/

section DistanceDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The metric distance from `u` to a proper cone `K` equals `‖u - K.proj u‖`. -/
theorem infDist_eq_norm_sub_proj (K : ProperCone ℝ E) (u : E) :
    Metric.infDist u (K : Set E) = ‖u - K.proj u‖ := by
  refine le_antisymm ?_ ?_
  · exact dist_eq_norm u (K.proj u) ▸ Metric.infDist_le_dist_of_mem (K.proj_mem u)
  · rw [K.norm_sub_proj_eq_iInf u]
    refine (Metric.le_infDist K.nonempty).mpr fun w hw ↦ ?_
    rw [dist_eq_norm]
    exact ciInf_le (f := fun v : ↥(K : Set E) ↦ ‖u - v.val‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨w, hw⟩

/-- The metric distance from `u` to a proper cone `K` equals the norm of its polar projection
`‖K.polar.proj u‖`. -/
theorem infDist_eq_norm_polar_proj (K : ProperCone ℝ E) (u : E) :
    Metric.infDist u (K : Set E) = ‖K.polar.proj u‖ := by
  rw [K.infDist_eq_norm_sub_proj u, ← eq_sub_of_add_eq' (K.add_polar_proj_eq_self u)]

/-- The metric distance from `u` to the polar cone `K.polar` equals `‖K.proj u‖`. -/
theorem infDist_polar_eq_norm_proj (K : ProperCone ℝ E) (u : E) :
    Metric.infDist u (K.polar : Set E) = ‖K.proj u‖ := by
  rw [K.polar.infDist_eq_norm_polar_proj u, K.polar_polar]

/-- The metric projection onto a proper cone `K` does not increase norms: `‖K.proj u‖ ≤ ‖u‖`. -/
theorem norm_proj_le_norm (K : ProperCone ℝ E) (u : E) : ‖K.proj u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [K.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq u]
  linarith [sq_nonneg ‖K.polar.proj u‖]

/-- The metric projection onto the polar cone `K.polar` does not increase norms:
`‖K.polar.proj u‖ ≤ ‖u‖`. -/
theorem norm_polar_proj_le_norm (K : ProperCone ℝ E) (u : E) : ‖K.polar.proj u‖ ≤ ‖u‖ :=
  K.polar.norm_proj_le_norm u

/-- For any vector `u ∈ K`, the distance from `u` to the polar cone `K.polar` equals `‖u‖`. -/
theorem infDist_polar_eq_norm_of_mem {K : ProperCone ℝ E} {u : E} (hu : u ∈ K) :
    Metric.infDist u (K.polar : Set E) = ‖u‖ := by
  rw [K.infDist_polar_eq_norm_proj u, K.proj_of_mem hu]

private lemma inner_le_infDist_of_mem_polar_inter_closedBall (K : ProperCone ℝ E) (u : E)
    {w : E} (hw : w ∈ (K.polar : Set E) ∩ Metric.closedBall (0 : E) 1) :
    inner ℝ u w ≤ Metric.infDist u (K : Set E) := by
  have hw_pol : w ∈ K.polar := hw.1
  have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
  have hle_zero : inner ℝ (K.proj u) w ≤ 0 := mem_polar_iff.mp hw_pol (K.proj u) (K.proj_mem u)
  have hcs : inner ℝ (K.polar.proj u) w ≤ ‖K.polar.proj u‖ := by
    calc
      inner ℝ (K.polar.proj u) w ≤ ‖K.polar.proj u‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖K.polar.proj u‖ * 1 := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
      _ = ‖K.polar.proj u‖ := mul_one _
  calc
    inner ℝ u w = inner ℝ (K.proj u + K.polar.proj u) w := by rw [K.add_polar_proj_eq_self u]
    _ = inner ℝ (K.proj u) w + inner ℝ (K.polar.proj u) w := inner_add_left _ _ _
    _ ≤ 0 + ‖K.polar.proj u‖ := add_le_add hle_zero hcs
    _ = Metric.infDist u (K : Set E) := by rw [zero_add, K.infDist_eq_norm_polar_proj u]

/-- Attainment in the dual representation of `Metric.infDist u (K : Set E)` over
`(K.polar : Set E) ∩ Metric.closedBall (0 : E) 1`, valid in arbitrary complete real inner product
spaces. -/
theorem exists_mem_polar_inter_closedBall_inner_eq_infDist (K : ProperCone ℝ E) (u : E) :
    ∃ w ∈ (K.polar : Set E) ∩ Metric.closedBall (0 : E) 1,
      inner ℝ u w = Metric.infDist u (K : Set E) := by
  by_cases hu : u ∈ K
  · refine ⟨0, ⟨K.polar.zero_mem, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩
    rw [inner_zero_right, Metric.infDist_zero_of_mem hu]
  · set q : E := K.polar.proj u
    have hq_ne : q ≠ 0 := by
      intro hq0
      have huK : u ∈ K := by
        have h := K.add_polar_proj_eq_self u
        rw [show K.polar.proj u = q from rfl, hq0, add_zero] at h
        rw [← h]
        exact K.proj_mem u
      exact hu huK
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    refine ⟨‖q‖⁻¹ • q, ⟨K.polar.smul_mem (K.polar.proj_mem u) (inv_nonneg.mpr hq_pos.le), ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
    · calc
        inner ℝ u (‖q‖⁻¹ • q) = inner ℝ (K.proj u + q) (‖q‖⁻¹ • q) := by
          rw [K.add_polar_proj_eq_self u]
        _ = ‖q‖⁻¹ * inner ℝ (K.proj u) q + ‖q‖⁻¹ * inner ℝ q q := by
          rw [inner_add_left, inner_smul_right, inner_smul_right]
        _ = ‖q‖⁻¹ * ‖q‖ ^ 2 := by
          rw [K.inner_proj_polar_proj u, real_inner_self_eq_norm_sq, mul_zero, zero_add]
        _ = ‖q‖ := by field_simp
        _ = Metric.infDist u (K : Set E) := (K.infDist_eq_norm_polar_proj u).symm

/-- Dual variational formula for the distance to a proper cone `K` in any complete real inner
product space: `Metric.infDist u (K : Set E)` equals the supremum of `inner ℝ u w` over
`w ∈ (K.polar : Set E) ∩ Metric.closedBall 0 1`. -/
theorem infDist_eq_sSup_inner_polar_inter_closedBall (K : ProperCone ℝ E) (u : E) :
    Metric.infDist u (K : Set E) =
      sSup ((inner ℝ u ·) '' ((K.polar : Set E) ∩ Metric.closedBall (0 : E) 1)) := by
  have hne : ((inner ℝ u ·) '' ((K.polar : Set E) ∩ Metric.closedBall (0 : E) 1)).Nonempty :=
    ⟨inner ℝ u 0, 0, ⟨K.polar.zero_mem, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
  have hbdd : BddAbove ((inner ℝ u ·) '' ((K.polar : Set E) ∩ Metric.closedBall (0 : E) 1)) :=
    ⟨Metric.infDist u (K : Set E), by
      rintro _ ⟨w, hw, rfl⟩
      exact K.inner_le_infDist_of_mem_polar_inter_closedBall u hw⟩
  refine le_antisymm ?_ (csSup_le hne (by
    rintro _ ⟨w, hw, rfl⟩
    exact K.inner_le_infDist_of_mem_polar_inter_closedBall u hw))
  obtain ⟨w, hw, heq⟩ := K.exists_mem_polar_inter_closedBall_inner_eq_infDist u
  rw [← heq]
  exact le_csSup hbdd ⟨w, hw, rfl⟩

/-- Dual variational formula for the distance to the polar cone `K.polar` in any complete real inner
product space: `Metric.infDist u (K.polar : Set E)` equals the supremum of `inner ℝ u w` over
`w ∈ (K : Set E) ∩ Metric.closedBall 0 1`. -/
theorem infDist_polar_eq_sSup_inner_inter_closedBall (K : ProperCone ℝ E) (u : E) :
    Metric.infDist u (K.polar : Set E) =
      sSup ((inner ℝ u ·) '' ((K : Set E) ∩ Metric.closedBall (0 : E) 1)) := by
  simpa only [K.polar_polar] using K.polar.infDist_eq_sSup_inner_polar_inter_closedBall u

/-- Attainment in the dual representation of `Metric.infDist u (K.polar : Set E)` over
`(K : Set E) ∩ Metric.closedBall (0 : E) 1`. -/
theorem exists_mem_inter_closedBall_inner_eq_infDist_polar (K : ProperCone ℝ E) (u : E) :
    ∃ w ∈ (K : Set E) ∩ Metric.closedBall (0 : E) 1,
      inner ℝ u w = Metric.infDist u (K.polar : Set E) := by
  simpa only [K.polar_polar] using K.polar.exists_mem_polar_inter_closedBall_inner_eq_infDist u

end DistanceDuality

/-! ### Algebraic laws for `ProperCone.ConeLe` and distance bounds -/

section ConeOrderLaws

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- Addition preserves the cone-induced preorder `ProperCone.ConeLe`. -/
theorem ConeLe.add {K : ProperCone ℝ E} {x₁ y₁ x₂ y₂ : E}
    (h₁ : PaperLib.ProperCone.ConeLe K x₁ y₁) (h₂ : PaperLib.ProperCone.ConeLe K x₂ y₂) :
    PaperLib.ProperCone.ConeLe K (x₁ + x₂) (y₁ + y₂) :=
  PointedCone.coneLe_add h₁ h₂

/-- Nonnegative scalar multiplication preserves the cone-induced preorder `ProperCone.ConeLe`. -/
theorem ConeLe.smul {K : ProperCone ℝ E} {c : ℝ} (hc : 0 ≤ c) {x y : E}
    (h : PaperLib.ProperCone.ConeLe K x y) :
    PaperLib.ProperCone.ConeLe K (c • x) (c • y) :=
  PointedCone.coneLe_smul hc h

/-- Dropping a cone element added on the left weakens a `ProperCone.ConeLe` inequality. -/
theorem ConeLe.of_add_mem_left {K : ProperCone ℝ E} {x x' y : E}
    (hx' : x' ∈ K) (h : PaperLib.ProperCone.ConeLe K (x' + x) y) :
    PaperLib.ProperCone.ConeLe K x y :=
  PointedCone.coneLe_of_add_mem_left hx' h

/-- Dropping a cone element added on the right weakens a `ProperCone.ConeLe` inequality. -/
theorem ConeLe.of_add_mem_right {K : ProperCone ℝ E} {x x' y : E}
    (hx' : x' ∈ K) (h : PaperLib.ProperCone.ConeLe K (x + x') y) :
    PaperLib.ProperCone.ConeLe K x y :=
  PointedCone.coneLe_of_add_mem_right hx' h

end ConeOrderLaws

section ConeOrderNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `K.ConeLe x y`, then the metric distance from `y` to `K` is at most `‖x‖`. -/
theorem infDist_le_norm_of_coneLe {K : ProperCone ℝ E} {x y : E}
    (h : PaperLib.ProperCone.ConeLe K x y) :
    Metric.infDist y (K : Set E) ≤ ‖x‖ := by
  have hmem : y - x ∈ K := PaperLib.ProperCone.coneLe_iff.mp h
  calc
    Metric.infDist y (K : Set E) ≤ dist y (y - x) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖x‖ := by rw [dist_eq_norm, sub_sub_cancel]

end ConeOrderNormed

/-! ### Conic lifting of bounded closed convex sets -/

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

section LiftedConeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perspective conic lifting of a bounded closed convex set `X ⊆ E` at height `κ > 0`
inside `WithLp 2 (ℝ × E)`: `{(0, 0)} ∪ {z | 0 < z.fst ∧ (κ / z.fst) • z.snd ∈ X}`. -/
@[expose] def liftedCone (κ : ℝ) (hκ : 0 < κ) {X : Set E} (hX_conv : Convex ℝ X)
    (hX_closed : IsClosed X) (hX_bdd : Bornology.IsBounded X) :
    ProperCone ℝ (WithLp 2 (ℝ × E)) where
  carrier := {z | (z.fst = 0 ∧ z.snd = 0) ∨ (0 < z.fst ∧ (κ / z.fst) • z.snd ∈ X)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at ha hb ⊢
    rcases ha with ⟨ha₀, ha₁⟩ | ⟨ha_pos, haX⟩ <;>
      rcases hb with ⟨hb₀, hb₁⟩ | ⟨hb_pos, hbX⟩
    · exact Or.inl ⟨by simp [ha₀, hb₀], by simp [ha₁, hb₁]⟩
    · exact Or.inr ⟨by linarith, by simpa [ha₀, ha₁] using hbX⟩
    · exact Or.inr ⟨by linarith, by simpa [hb₀, hb₁] using haX⟩
    · have hsum_pos : 0 < a.fst + b.fst := add_pos ha_pos hb_pos
      refine Or.inr ⟨hsum_pos, ?_⟩
      have hconv := hX_conv haX hbX
        (div_nonneg ha_pos.le hsum_pos.le) (div_nonneg hb_pos.le hsum_pos.le)
        (by rw [← add_div, div_self hsum_pos.ne'])
      have hcomb :
          (κ / (a.fst + b.fst)) • (a.snd + b.snd) =
            (a.fst / (a.fst + b.fst)) • ((κ / a.fst) • a.snd) +
              (b.fst / (a.fst + b.fst)) • ((κ / b.fst) • b.snd) := by
        rw [smul_add, smul_smul, smul_smul]
        congr 1
        · congr 1; field_simp [ha_pos.ne', hsum_pos.ne']
        · congr 1; field_simp [hb_pos.ne', hsum_pos.ne']
      rwa [hcomb]
  zero_mem' := Or.inl ⟨rfl, rfl⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases eq_or_lt_of_le c.val_nonneg with hc0 | hc_pos
    · have hc_val : (c : ℝ) = 0 := hc0.symm
      change ((c : ℝ) * a.fst = 0 ∧ (c : ℝ) • a.snd = 0) ∨ _
      exact Or.inl ⟨by simp [hc_val], by simp [hc_val]⟩
    · rcases ha with ⟨ha₀, ha₁⟩ | ⟨ha_pos, haX⟩
      · change ((c : ℝ) * a.fst = 0 ∧ (c : ℝ) • a.snd = 0) ∨ _
        exact Or.inl ⟨by simp [ha₀], by simp [ha₁]⟩
      · change _ ∨ (0 < (c : ℝ) * a.fst ∧ (κ / ((c : ℝ) * a.fst)) • ((c : ℝ) • a.snd) ∈ X)
        refine Or.inr ⟨mul_pos hc_pos ha_pos, ?_⟩
        rw [smul_smul]
        have hcoef : (κ / ((c : ℝ) * a.fst)) * (c : ℝ) = κ / a.fst := by
          field_simp [hc_pos.ne', ha_pos.ne']
        rwa [hcoef]
  isClosed' := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq z hseq hlim
    obtain ⟨R, hR⟩ := hX_bdd.exists_norm_le
    have hfst : Filter.Tendsto (fun n ↦ (seq n).fst) Filter.atTop (nhds z.fst) :=
      (WithLp.fstL 2 ℝ ℝ E).continuous.continuousAt.tendsto.comp hlim
    have hsnd : Filter.Tendsto (fun n ↦ (seq n).snd) Filter.atTop (nhds z.snd) :=
      (WithLp.sndL 2 ℝ ℝ E).continuous.continuousAt.tendsto.comp hlim
    have hfst_nonneg : ∀ n, 0 ≤ (seq n).fst := fun n ↦ by
      rcases hseq n with ⟨h₀, _⟩ | ⟨hpos, _⟩
      · exact h₀.ge
      · exact hpos.le
    have hbound : ∀ n, ‖(seq n).snd‖ ≤ ((seq n).fst / κ) * R := fun n ↦ by
      rcases hseq n with ⟨h₀, h₁⟩ | ⟨hpos, hX⟩
      · simp [h₀, h₁]
      · have hnormX : ‖(κ / (seq n).fst) • (seq n).snd‖ ≤ R := hR _ hX
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hκ.le hpos.le)] at hnormX
        have hdiv : ‖(seq n).snd‖ = ((seq n).fst / κ) * ((κ / (seq n).fst) * ‖(seq n).snd‖) := by
          field_simp [hκ.ne', hpos.ne']
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left hnormX (div_nonneg hpos.le hκ.le)
    have hz_nonneg : 0 ≤ z.fst := ge_of_tendsto hfst (Filter.Eventually.of_forall hfst_nonneg)
    rcases eq_or_lt_of_le hz_nonneg with hz0 | hz_pos
    · have hsnd_norm : Filter.Tendsto (fun n ↦ ‖(seq n).snd‖) Filter.atTop (nhds ‖z.snd‖) :=
        hsnd.norm
      have hrhs : Filter.Tendsto (fun n ↦ ((seq n).fst / κ) * R) Filter.atTop (nhds 0) := by
        simpa [← hz0] using (hfst.div_const κ).mul_const R
      have hnorm0 : ‖z.snd‖ ≤ 0 :=
        le_of_tendsto_of_tendsto hsnd_norm hrhs (Filter.Eventually.of_forall hbound)
      exact Or.inl ⟨hz0.symm, norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg z.snd))⟩
    · refine Or.inr ⟨hz_pos, ?_⟩
      have hev_pos : ∀ᶠ n in Filter.atTop, 0 < (seq n).fst :=
        hfst.eventually (Ioi_mem_nhds hz_pos)
      have hev_mem : ∀ᶠ n in Filter.atTop, (κ / (seq n).fst) • (seq n).snd ∈ X := by
        refine hev_pos.mono fun n hn ↦ ?_
        rcases hseq n with ⟨h₀, _⟩ | ⟨_, hX⟩
        · exact absurd h₀ hn.ne'
        · exact hX
      have htend : Filter.Tendsto (fun n ↦ (κ / (seq n).fst) • (seq n).snd) Filter.atTop
          (nhds ((κ / z.fst) • z.snd)) :=
        (tendsto_const_nhds.div hfst hz_pos.ne').smul hsnd
      exact hX_closed.mem_of_tendsto htend hev_mem

/-- Definitional carrier equality for `ProperCone.liftedCone`. -/
lemma liftedCone_def (κ : ℝ) (hκ : 0 < κ) {X : Set E} (hX_conv : Convex ℝ X)
    (hX_closed : IsClosed X) (hX_bdd : Bornology.IsBounded X) :
    (liftedCone κ hκ hX_conv hX_closed hX_bdd : Set (WithLp 2 (ℝ × E))) =
      {z | (z.fst = 0 ∧ z.snd = 0) ∨ (0 < z.fst ∧ (κ / z.fst) • z.snd ∈ X)} := rfl

/-- Membership characterization for `ProperCone.liftedCone`. -/
@[simp, grind =] lemma mem_liftedCone_iff {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {z : WithLp 2 (ℝ × E)} :
    z ∈ liftedCone κ hκ hX_conv hX_closed hX_bdd ↔
      (z.fst = 0 ∧ z.snd = 0) ∨ (0 < z.fst ∧ (κ / z.fst) • z.snd ∈ X) := .rfl

/-- Every vector in `ProperCone.liftedCone` has nonnegative first coordinate. -/
theorem fst_nonneg_of_mem_liftedCone {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {z : WithLp 2 (ℝ × E)} (hz : z ∈ liftedCone κ hκ hX_conv hX_closed hX_bdd) :
    0 ≤ z.fst := by
  rcases mem_liftedCone_iff.mp hz with ⟨h₀, _⟩ | ⟨hpos, _⟩
  · exact h₀.ge
  · exact hpos.le

/-- Any nonnegative multiple `α • WithLp.toLp 2 (κ, x)` with `x ∈ X` lies in
`ProperCone.liftedCone`. -/
theorem mem_liftedCone_kappa_smul {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {α : ℝ} (hα : 0 ≤ α) {x : E} (hx : x ∈ X) :
    α • WithLp.toLp 2 (κ, x) ∈ liftedCone κ hκ hX_conv hX_closed hX_bdd := by
  rw [mem_liftedCone_iff]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact Or.inl ⟨by simp, by simp⟩
  · refine Or.inr ⟨mul_pos hα_pos hκ, ?_⟩
    simp only [WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul, WithLp.smul_snd, WithLp.toLp_snd]
    rw [smul_smul]
    have hcoef : (κ / (α * κ)) * α = 1 := by field_simp [hα_pos.ne', hκ.ne']
    rwa [hcoef, one_smul]

/-- When `X` is nonempty, `ProperCone.liftedCone` consists precisely of all nonnegative scalar
multiples of points `WithLp.toLp 2 (κ, x)` with `x ∈ X`. -/
theorem mem_liftedCone_iff_exists_smul {κ : ℝ} {hκ : 0 < κ} {X : Set E} (hX_ne : X.Nonempty)
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {z : WithLp 2 (ℝ × E)} :
    z ∈ liftedCone κ hκ hX_conv hX_closed hX_bdd ↔
      ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X, z = α • WithLp.toLp 2 (κ, x) := by
  refine ⟨fun hz ↦ ?_, fun ⟨α, hα, x, hx, hzeq⟩ ↦ hzeq ▸ mem_liftedCone_kappa_smul hα hx⟩
  rcases mem_liftedCone_iff.mp hz with ⟨h₀, h₁⟩ | ⟨hpos, hX⟩
  · obtain ⟨x, hx⟩ := hX_ne
    exact ⟨0, le_rfl, x, hx, prodLp_ext (by simp [h₀]) (by simp [h₁])⟩
  · refine ⟨z.fst / κ, div_nonneg hpos.le hκ.le, (κ / z.fst) • z.snd, hX, prodLp_ext ?_ ?_⟩
    · simp only [WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul]
      field_simp [hκ.ne']
    · simp only [WithLp.smul_snd, WithLp.toLp_snd]
      rw [smul_smul]
      have hcoef : (z.fst / κ) * (κ / z.fst) = 1 := by field_simp [hκ.ne', hpos.ne']
      rw [hcoef, one_smul]

end LiftedConeNormed

section LiftedConePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Polar cone characterization for `ProperCone.liftedCone`: `y` belongs to the polar cone of
`liftedCone κ hκ hX_conv hX_closed hX_bdd` iff `κ * y.fst + inner ℝ x y.snd ≤ 0` for all
`x ∈ X`. -/
theorem mem_polar_liftedCone_iff {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {y : WithLp 2 (ℝ × E)} :
    y ∈ (liftedCone κ hκ hX_conv hX_closed hX_bdd).polar ↔
      ∀ x ∈ X, κ * y.fst + inner ℝ x y.snd ≤ 0 := by
  rw [mem_polar_iff]
  refine ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz_mem : WithLp.toLp 2 (κ, x) ∈ liftedCone κ hκ hX_conv hX_closed hX_bdd := by
      rw [← one_smul ℝ (WithLp.toLp 2 (κ, x))]
      exact mem_liftedCone_kappa_smul zero_le_one hx
    have hinner := h (WithLp.toLp 2 (κ, x)) hz_mem
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp] at hinner
    change inner ℝ κ y.fst + inner ℝ x y.snd ≤ 0 at hinner
    rwa [RCLike.inner_apply, RCLike.conj_to_real, mul_comm] at hinner
  · rcases mem_liftedCone_iff.mp hz with ⟨h₀, h₁⟩ | ⟨hpos, hX⟩
    · have hz0 : z = 0 := prodLp_ext h₀ h₁
      rw [hz0, inner_zero_left]
    · have hbase := h ((κ / z.fst) • z.snd) hX
      rw [inner_smul_left, RCLike.conj_to_real] at hbase
      have hscale :
          inner ℝ z y = (z.fst / κ) * (κ * y.fst + (κ / z.fst) * inner ℝ z.snd y.snd) := by
        rw [WithLp.prod_inner_apply]
        change inner ℝ z.fst y.fst + inner ℝ z.snd y.snd = _
        rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm y.fst z.fst]
        field_simp [hκ.ne', hpos.ne']
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpos.le hκ.le) hbase

/-- If every vector in `X` has norm at most `κ`, then the lifted cone is contained in its dual
cone, i.e., `-u ∈ (liftedCone κ hκ hX_conv hX_closed hX_bdd).polar` for all `u` in the lifted
cone. -/
theorem neg_mem_polar_liftedCone_of_mem {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (hκX : ∀ x ∈ X, ‖x‖ ≤ κ) {u : WithLp 2 (ℝ × E)}
    (hu : u ∈ liftedCone κ hκ hX_conv hX_closed hX_bdd) :
    -u ∈ (liftedCone κ hκ hX_conv hX_closed hX_bdd).polar := by
  rw [mem_polar_liftedCone_iff]
  intro x hx
  simp only [WithLp.neg_fst, WithLp.neg_snd, inner_neg_right, mul_neg, ← neg_add, neg_nonpos]
  rcases mem_liftedCone_iff.mp hu with ⟨h₀, h₁⟩ | ⟨hpos, hX⟩
  · simp [h₀, h₁]
  · have hy_norm : ‖(κ / u.fst) • u.snd‖ ≤ κ := hκX _ hX
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hκ.le hpos.le)] at hy_norm
    have hu_snd_le : ‖u.snd‖ ≤ u.fst := by
      have hmul := mul_le_mul_of_nonneg_left hy_norm (div_nonneg hpos.le hκ.le)
      have h1 : (u.fst / κ) * ((κ / u.fst) * ‖u.snd‖) = ‖u.snd‖ := by
        field_simp [hκ.ne', hpos.ne']
      have h2 : (u.fst / κ) * κ = u.fst := by field_simp [hκ.ne']
      rwa [h1, h2] at hmul
    have hcs : -inner ℝ x u.snd ≤ κ * u.fst := by
      calc
        -inner ℝ x u.snd ≤ ‖x‖ * ‖u.snd‖ := by
          rw [← inner_neg_right]
          simpa only [norm_neg] using real_inner_le_norm x (-u.snd)
        _ ≤ κ * u.fst := mul_le_mul (hκX x hx) hu_snd_le (norm_nonneg _) hκ.le
    linarith

end LiftedConePolar

section ToLpNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- If `0 ≤ κ` and `‖x‖ ≤ κ`, then the `WithLp 2` norm of `(κ, x)` is at most `√2 * κ`. -/
theorem norm_toLp_le_sqrt_two_mul_of_norm_le {κ : ℝ} (hκ : 0 ≤ κ) {x : E} (hx : ‖x‖ ≤ κ) :
    ‖WithLp.toLp 2 (κ, x)‖ ≤ √2 * κ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_of_nonneg hκ,
    mul_pow, Real.sq_sqrt zero_le_two]
  have hx_sq : ‖x‖ ^ 2 ≤ κ ^ 2 := (sq_le_sq₀ (norm_nonneg x) hκ).mpr hx
  linarith

end ToLpNorm

/-! ### Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Nonzero membership witness for `ProperCone.liftedCone` on the closed unit ball of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem liftedCone_closedBall_fin2_mem_witness :
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.isClosed_closedBall Metric.isBounded_closedBall ∧
      WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  refine ⟨?_, fun h0 ↦ ?_⟩
  · refine mem_liftedCone_iff.mpr (Or.inr ⟨zero_lt_one, ?_⟩)
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, div_one, one_smul, Metric.mem_closedBall,
      dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  · have hfst := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.fst) h0
    simp at hfst

/-- Exterior non-membership witness for `ProperCone.liftedCone` on the closed unit ball of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem liftedCone_closedBall_fin2_not_mem_witness :
    WithLp.toLp 2 ((1 : ℝ), (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))) ∉
      liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.isClosed_closedBall Metric.isBounded_closedBall := by
  rw [mem_liftedCone_iff]
  rintro (⟨h₀, _⟩ | ⟨_, hX⟩)
  · simp at h₀
  · simp only [WithLp.toLp_fst, WithLp.toLp_snd, div_one, one_smul, Metric.mem_closedBall,
      dist_zero_right] at hX
    rw [EuclideanSpace.norm_eq] at hX
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs] at hX
    simp at hX

/-- Concrete polar witness instantiating `ProperCone.neg_mem_polar_liftedCone_of_mem` on the closed
unit ball of `EuclideanSpace ℝ (Fin 2)`. -/
theorem liftedCone_closedBall_fin2_neg_mem_polar_witness :
    -WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      (liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.isClosed_closedBall Metric.isBounded_closedBall).polar ∧
      -WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  have hmem := liftedCone_closedBall_fin2_mem_witness
  refine ⟨neg_mem_polar_liftedCone_of_mem
    (fun x hx ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at hx) hmem.1, ?_⟩
  simp [hmem.2]

/-- Existence of a nonzero vector in the polar cone of `ProperCone.liftedCone` on the closed unit
ball of `EuclideanSpace ℝ (Fin 2)`. -/
theorem liftedCone_closedBall_fin2_exists_polar_ne_zero :
    ∃ w ∈ (liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall).polar, w ≠ 0 :=
  ⟨_, liftedCone_closedBall_fin2_neg_mem_polar_witness.1,
    liftedCone_closedBall_fin2_neg_mem_polar_witness.2⟩

/-- Concrete distance-to-cone duality witness on `ProperCone.nonnegOrthant (Fin 2)` at
`!₂[-3, 4]`. -/
theorem nonnegOrthant_fin2_infDist_and_sSup_witness :
    Metric.infDist (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2))
        (nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) = 3 ∧
      sSup ((inner ℝ (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2)) ·) ''
        (((nonnegOrthant (Fin 2)).polar : Set (EuclideanSpace ℝ (Fin 2))) ∩
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 3 ∧
      Metric.infDist (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2))
        ((nonnegOrthant (Fin 2)).polar : Set (EuclideanSpace ℝ (Fin 2))) = 4 := by
  have hproj :
      (nonnegOrthant (Fin 2)).proj (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2)) = !₂[0, 4] := by
    ext i; fin_cases i <;> simp
  have hnorm_sub : ‖(!₂[-3, 4] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 4]‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show ((-3 - 0 : ℝ) ^ 2 + (4 - 4 : ℝ) ^ 2) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_proj : ‖(!₂[0, 4] : EuclideanSpace ℝ (Fin 2))‖ = 4 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [show ((0 : ℝ) ^ 2 + (4 : ℝ) ^ 2) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd : Metric.infDist (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2))
      (nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) = 3 := by
    rw [infDist_eq_norm_sub_proj, hproj, hnorm_sub]
  refine ⟨hd, ?_, ?_⟩
  · rw [← infDist_eq_sSup_inner_polar_inter_closedBall, hd]
  · rw [infDist_polar_eq_norm_proj, hproj, hnorm_proj]

/-- Concrete witness for `ProperCone.infDist_le_norm_of_coneLe` on
`ProperCone.nonnegOrthant (Fin 2)`. -/
theorem nonnegOrthant_fin2_coneLe_infDist_witness :
    PaperLib.ProperCone.ConeLe (nonnegOrthant (Fin 2))
        (!₂[-3, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-3, 4] ∧
      Metric.infDist (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2))
        (nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) ≤
        ‖(!₂[-3, 0] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hle : PaperLib.ProperCone.ConeLe (nonnegOrthant (Fin 2))
      (!₂[-3, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-3, 4] := by
    rw [PaperLib.ProperCone.coneLe_iff, mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp
  exact ⟨hle, infDist_le_norm_of_coneLe hle⟩

end Witnesses

end ProperCone
