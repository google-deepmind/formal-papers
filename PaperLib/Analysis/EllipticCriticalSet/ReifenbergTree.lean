module

public import PaperLib.Analysis.EllipticCriticalSet.JonesBeta
public import PaperLib.Analysis.EllipticCriticalSet.ReifenbergChain

/-!
# Multi-Scale Reifenberg Tree and Sub-Chain Packing

This module provides the dimension-dependent constants, local degeneracy and plane-tilt
estimates, multi-scale stopping-time tree construction (`ScaleTree`, `build_scaleTree`), and
sub-chain packing bounds (`sum_stopped_pow_le`, `sum_good_leaves_pow_le`) used to prove the
discrete Reifenberg packing theorem in `DiscreteReifenberg.lean`.
-/

open scoped InnerProductSpace BigOperators
open Metric Set

public section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Dyadic Scale Sequence and Smallness Threshold Specialization -/

/-- Dyadic-power scale sequence `r_m = 2 * (1 / 64)^m` for the Reifenberg tree. -/
noncomputable def reifenbergScale (m : ℕ) : ℝ :=
  PaperLib.Analysis.Reifenberg.geomScale 2 (1 / 64) m

theorem reifenbergScale_pos (m : ℕ) : 0 < reifenbergScale m :=
  PaperLib.Analysis.Reifenberg.geomScale_pos (by norm_num) (by norm_num) m

@[simp]
theorem reifenbergScale_zero : reifenbergScale 0 = 2 :=
  PaperLib.Analysis.Reifenberg.geomScale_zero 2 (1 / 64)

theorem reifenbergScale_succ (m : ℕ) :
    reifenbergScale (m + 1) = reifenbergScale m / 64 := by
  rw [reifenbergScale, PaperLib.Analysis.Reifenberg.geomScale_succ, ← reifenbergScale]
  ring

theorem reifenbergScale_le_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    reifenbergScale m₂ ≤ reifenbergScale m₁ :=
  PaperLib.Analysis.Reifenberg.geomScale_le_of_le (by norm_num) (by norm_num) (by norm_num) h

theorem sum_reifenbergScale_range_le (a b : ℕ) :
    ∑ j ∈ Finset.Ico a b, reifenbergScale j ≤ (64 / 63 : ℝ) * reifenbergScale a := by
  have h := PaperLib.Analysis.Reifenberg.sum_geomScale_range_le
    (r₀ := 2) (ρ := 1 / 64) (by norm_num) (by norm_num) (by norm_num) a b
  norm_num at h
  simpa only [reifenbergScale] using h

/-- Uniform smallness threshold `chainEpsMax d (1 / 64)` specialized to the dyadic tree. -/
noncomputable def chainEpsMax (d : ℕ) : ℝ :=
  PaperLib.Analysis.Reifenberg.chainEpsMax d (1 / 64)

theorem chainEpsMax_pos (d : ℕ) : 0 < chainEpsMax d :=
  PaperLib.Analysis.Reifenberg.chainEpsMax_pos d (by norm_num)

private lemma chainEpsMax_le_inv (d : ℕ) : chainEpsMax d ≤ (100000 : ℝ)⁻¹ := by
  rw [chainEpsMax, PaperLib.Analysis.Reifenberg.chainEpsMax_eq]
  have hCd : (40 : ℝ) ≤ reifenbergDerivConst d := by
    rw [reifenbergDerivConst_eq]
    have h15 : (1 : ℝ) ≤ (15 : ℝ) ^ (2 * d) := one_le_pow₀ (by norm_num)
    linarith
  have hden : (100000 : ℝ) ≤
      100 * reifenbergDerivConst d * (reifenbergDerivConst d + (1 / 64 : ℝ)⁻¹) := by
    norm_num; nlinarith
  exact inv_anti₀ (by norm_num) hden

/-! ### Dimension-Dependent Constants -/

/-- Strong-induction packing constant at dyadic sub-scales. -/
noncomputable def reifenbergIndConst (d : ℕ) : ℝ :=
  2 * ((1020 : ℝ) ^ d + (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ d * (408 : ℝ) ^ d)

/-- Explicit formula for `reifenbergIndConst d`. -/
theorem reifenbergIndConst_eq (d : ℕ) :
    reifenbergIndConst d =
      2 * ((1020 : ℝ) ^ d + (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ d * (408 : ℝ) ^ d) := by
  rfl

/-- Positivity of `reifenbergIndConst d`. -/
theorem reifenbergIndConst_pos (d : ℕ) : 0 < reifenbergIndConst d := by
  unfold reifenbergIndConst; positivity

/-- Tube-width threshold `γ(d)` separating degenerate and non-degenerate balls. -/
noncomputable def reifenbergGamma (d : ℕ) : ℝ :=
  (2560 + (20 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d))⁻¹

/-- Positivity of `reifenbergGamma d`. -/
theorem reifenbergGamma_pos (d : ℕ) : 0 < reifenbergGamma d := by
  unfold reifenbergGamma; have := reifenbergIndConst_pos d; positivity

/-- Upper bound `reifenbergGamma d ≤ 1 / 2560`. -/
theorem reifenbergGamma_le_inv (d : ℕ) : reifenbergGamma d ≤ (2560 : ℝ)⁻¹ := by
  unfold reifenbergGamma; have := reifenbergIndConst_pos d
  exact inv_anti₀ (by norm_num) (by linarith only [show (0 : ℝ) ≤ (20 : ℝ) ^ d *
    ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) by positivity])

/-- Key cancellation bound for covering small balls inside a degenerate tube. -/
theorem reifenbergGamma_tube_bound (d : ℕ) :
    (20 : ℝ) ^ d * reifenbergGamma d *
      ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) ≤ 1 := by
  unfold reifenbergGamma; have := reifenbergIndConst_pos d
  set A : ℝ := (20 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d)
  have hA : 0 < A := by dsimp only [A]; positivity
  rw [show (20 : ℝ) ^ d * (2560 + A)⁻¹ *
      ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) =
    A * (2560 + A)⁻¹ by dsimp only [A]; ring]
  exact (mul_le_mul_of_nonneg_right (by linarith only) (by positivity)).trans
    (le_of_eq (mul_inv_cancel₀ (by positivity)))

private noncomputable def maxTiltConst (d : ℕ) (γ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), tiltConst j γ

private lemma maxTiltConst_pos (d : ℕ) {γ : ℝ} (hγ : 0 < γ) : 0 < maxTiltConst d γ :=
  Finset.sum_pos (fun j _ ↦ tiltConst_pos j hγ) ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩

private lemma tiltConst_le_maxTiltConst {d k : ℕ} (hkd : k ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    tiltConst k γ ≤ maxTiltConst d γ :=
  Finset.single_le_sum (fun j _ ↦ (tiltConst_pos j hγ).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd))

private noncomputable def reifenbergTiltFactor (d : ℕ) : ℝ :=
  10 * maxTiltConst d (reifenbergGamma d) * Real.sqrt (2 * (1024 : ℝ) ^ (d + 2))

private lemma reifenbergTiltFactor_pos (d : ℕ) : 0 < reifenbergTiltFactor d := by
  unfold reifenbergTiltFactor; have := maxTiltConst_pos d (reifenbergGamma_pos d); positivity

/-- Cone `β²`-sum stopping threshold `ε_cone(d)`. -/
noncomputable def reifenbergConeEps (d : ℕ) : ℝ :=
  chainEpsMax d / (Real.sqrt ((2 : ℝ) ^ (d + 3)) * reifenbergTiltFactor d)

/-- Positivity of `reifenbergConeEps d`. -/
theorem reifenbergConeEps_pos (d : ℕ) : 0 < reifenbergConeEps d := by
  unfold reifenbergConeEps; have := chainEpsMax_pos d
  have := reifenbergTiltFactor_pos d; positivity

private lemma reifenbergConeEps_sq_eq (d : ℕ) :
    (2 : ℝ) ^ (d + 3) * (reifenbergTiltFactor d) ^ 2 * (reifenbergConeEps d) ^ 2 =
      (chainEpsMax d) ^ 2 := by
  unfold reifenbergConeEps; have htf := reifenbergTiltFactor_pos d
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (d + 3) := by positivity
  rw [div_pow, mul_pow, Real.sq_sqrt h2.le]; field_simp [h2.ne', htf.ne']

private noncomputable def reifenbergDeltaDenom (d : ℕ) : ℝ :=
  2 * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 +
  4 * (1024000 : ℝ) ^ 2 * (33 : ℝ) ^ d +
  4 * (2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
    ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2

private lemma reifenbergDeltaDenom_pos (d : ℕ) : 0 < reifenbergDeltaDenom d := by
  unfold reifenbergDeltaDenom; have := reifenbergIndConst_pos d
  have := reifenbergConeEps_pos d; positivity

/-- Dimension-dependent smallness threshold `δ(d)` in the discrete Reifenberg theorem. -/
noncomputable def reifenbergDelta (d : ℕ) : ℝ :=
  (Real.sqrt (reifenbergDeltaDenom d))⁻¹

/-- Positivity of the discrete Reifenberg smallness threshold `reifenbergDelta d`. -/
theorem reifenbergDelta_pos (d : ℕ) : 0 < reifenbergDelta d := by
  unfold reifenbergDelta; have := reifenbergDeltaDenom_pos d; positivity

/-- Quantitative bootstrap inequalities satisfied by `reifenbergDelta d`. -/
theorem reifenbergDelta_bounds (d : ℕ) :
    ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) * (reifenbergDelta d) ^ 2 ≤
      (reifenbergConeEps d) ^ 2 / 2 ∧
    (1024000 : ℝ) ^ 2 * (33 : ℝ) ^ d * (reifenbergDelta d) ^ 2 ≤ 1 / 4 ∧
    (2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
      ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 *
        (reifenbergDelta d) ^ 2 ≤ 1 / 4 := by
  have hsq : (reifenbergDelta d) ^ 2 = (reifenbergDeltaDenom d)⁻¹ := by
    unfold reifenbergDelta; rw [inv_pow, Real.sq_sqrt (reifenbergDeltaDenom_pos d).le]
  rw [hsq]; have hC := reifenbergIndConst_pos d; have hε := reifenbergConeEps_pos d
  set A := 2 * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) /
    (reifenbergConeEps d) ^ 2
  set B := 4 * (1024000 : ℝ) ^ 2 * (33 : ℝ) ^ d
  set C := 4 * (2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
    ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC' : 0 < C := by dsimp only [C]; positivity
  have hdiv : ∀ X : ℝ, X ≤ A + B + C → X * (reifenbergDeltaDenom d)⁻¹ ≤ 1 := by
    intro X hX; change X * (A + B + C)⁻¹ ≤ 1
    exact (mul_le_mul_of_nonneg_right hX (by positivity)).trans
      (le_of_eq (mul_inv_cancel₀ (by linarith only [hA, hB, hC'])))
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (hdiv A (by linarith only [hB, hC']))
      (by positivity : 0 ≤ (reifenbergConeEps d) ^ 2 / 2)
    have h2 : A * (reifenbergDeltaDenom d)⁻¹ * ((reifenbergConeEps d) ^ 2 / 2) =
        ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
          (reifenbergDeltaDenom d)⁻¹ := by
      dsimp only [A]; field_simp [hε.ne']
    linarith only [h1, h2]
  · have hB_eq : B * (reifenbergDeltaDenom d)⁻¹ =
        4 * ((1024000 : ℝ) ^ 2 * (33 : ℝ) ^ d * (reifenbergDeltaDenom d)⁻¹) := by
      dsimp only [B]; ring
    linarith only [hdiv B (by linarith only [hA, hC']), hB_eq]
  · have hC_eq : C * (reifenbergDeltaDenom d)⁻¹ =
        4 * ((2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
          ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 *
          (reifenbergDeltaDenom d)⁻¹) := by dsimp only [C]; ring
    linarith only [hdiv C (by linarith only [hA, hB]), hC_eq]

/-- Dimension-dependent packing constant in the discrete Reifenberg theorem. -/
noncomputable def reifenbergPackConst (d : ℕ) : ℝ :=
  (20481 : ℝ) ^ d + (8193 : ℝ) ^ d * reifenbergIndConst d

/-- Explicit formula for `reifenbergPackConst d`. -/
theorem reifenbergPackConst_eq (d : ℕ) :
    reifenbergPackConst d = (20481 : ℝ) ^ d + (8193 : ℝ) ^ d * reifenbergIndConst d := by
  rfl

/-- Positivity of the discrete Reifenberg packing constant `reifenbergPackConst d`. -/
theorem reifenbergPackConst_pos (d : ℕ) : 0 < reifenbergPackConst d := by
  unfold reifenbergPackConst; have := reifenbergIndConst_pos d; positivity

/-! ### Rescaling and Scale Formula Helpers -/

/-- Distance scaling under the affine rescaling `y ↦ α⁻¹ • (y - u)`. -/
theorem norm_inv_smul_sub {d : ℕ} {α : ℝ} (hα : 0 < α)
    (u y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖α⁻¹ • (y₁ - u) - α⁻¹ • (y₂ - u)‖ = α⁻¹ * ‖y₁ - y₂‖ := by
  have hsub : α⁻¹ • (y₁ - u) - α⁻¹ • (y₂ - u) = α⁻¹ • (y₁ - y₂) := by
    rw [← smul_sub]; congr 1; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]

/-- Closed-form formula `reifenbergScale m = 2 * (1 / 64) ^ m`. -/
theorem reifenbergScale_eq_formula (m : ℕ) :
    reifenbergScale m = 2 * (1 / 64 : ℝ) ^ m := by
  induction m with
  | zero => simp [reifenbergScale_zero]
  | succ m ih => rw [reifenbergScale_succ, ih, pow_succ]; ring

/-- Multiplicative shift law for `reifenbergScale`. -/
theorem reifenbergScale_add (j m : ℕ) :
    reifenbergScale (j + m) = (reifenbergScale j / 2) * reifenbergScale m := by
  rw [reifenbergScale_eq_formula, reifenbergScale_eq_formula, reifenbergScale_eq_formula, pow_add]
  ring

/-! ### Local Plane Degeneracy and Non-Degenerate Plane Tilt -/

/-- A ball `ball z s` is `(γ, θ)`-degenerate with respect to `(k - 1)`-planes if all but
`< θ s^k` of the discrete mass lies within `γ s` of some affine `(k - 1)`-plane. -/
def IsDegenerateBall {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) (s γ θ : ℝ) : Prop :=
  ∃ (p₀ : EuclideanSpace ℝ (Fin d))
    (u : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)),
    Orthonormal ℝ u ∧
    discreteMass k x r J
      {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖} < θ * s ^ k

/-- Characterization of `IsDegenerateBall`. -/
theorem isDegenerateBall_iff {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {z : EuclideanSpace ℝ (Fin d)} {s γ θ : ℝ} :
    IsDegenerateBall k x r J z s γ θ ↔
      ∃ (p₀ : EuclideanSpace ℝ (Fin d))
        (u : Fin (d - (k - 1)) → EuclideanSpace ℝ (Fin d)),
        Orthonormal ℝ u ∧
        discreteMass k x r J
          {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖} < θ * s ^ k := by
  rfl

private lemma plane_tilt_of_not_degenerateBall {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → Euc d} {r : Fin n → ℝ} {J : Finset (Fin n)} {z : Euc d} {s γ E : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hE : 0 ≤ E) (hr : ∀ i ∈ J, 0 ≤ r i)
    (hnondeg : ¬ IsDegenerateBall k x r J z s γ 1) {p₁ p₂ : Euc d}
    {w₁ w₂ : Fin (d - k) → Euc d}
    (hw₁ : Orthonormal ℝ w₁) (hw₂ : Orthonormal ℝ w₂)
    (hE_ge : planeEnergy k x r J z s p₁ w₁ + planeEnergy k x r J z s p₂ w₂ ≤ E) :
    ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤ tiltConst k γ * Real.sqrt (2 * E) ∧
    ∀ y : Euc d, ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤
      tiltConst k γ * Real.sqrt (2 * E) * (‖y - z‖ + 2 * s) := by
  classical
  have hpos : ∀ E' : ℝ, 0 < E' →
      planeEnergy k x r J z s p₁ w₁ + planeEnergy k x r J z s p₂ w₂ ≤ E' →
      ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤ tiltConst k γ * Real.sqrt (2 * E') ∧
      ∀ y : Euc d, ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤
        tiltConst k γ * Real.sqrt (2 * E') * (‖y - z‖ + 2 * s) := fun E' hE' hE'_ge ↦ by
    set η := Real.sqrt (2 * E'); have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    let G := J.filter (fun i ↦ x i ∈ ball z s ∧
      ‖normalProjCLM w₁ (x i - p₁)‖ ≤ η * s ∧
      ‖normalProjCLM w₂ (x i - p₂)‖ ≤ η * s)
    have hcomp : discreteMass k x r (J \ G) (ball z s) < s ^ k := by
      let S₁ := {y | y ∈ ball z s ∧ η * s < ‖normalProjCLM w₁ (y - p₁)‖}
      let S₂ := {y | y ∈ ball z s ∧ η * s < ‖normalProjCLM w₂ (y - p₂)‖}
      have hle : discreteMass k x r (J \ G) (ball z s) ≤
          discreteMass k x r J (S₁ ∪ S₂) := by
        rw [discreteMass_eq_sum_filter, discreteMass_eq_sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
          (fun i hi _ ↦ pow_nonneg (hr i (Finset.mem_of_mem_filter _ hi)) k)
        obtain ⟨hiJG, hb⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiJ, hng⟩ := Finset.mem_sdiff.mp hiJG
        refine Finset.mem_filter.mpr ⟨hiJ, ?_⟩; by_contra hnot
        exact hng (Finset.mem_filter.mpr ⟨hiJ, hb, not_lt.mp fun h ↦ hnot (Or.inl ⟨hb, h⟩),
          not_lt.mp fun h ↦ hnot (Or.inr ⟨hb, h⟩)⟩)
      have hsum : discreteMass k x r J (S₁ ∪ S₂) ≤ η⁻¹ ^ 2 * s ^ k * E' :=
        (discreteMass_union_le hr).trans ((add_le_add
          (discreteMass_offPlane_le (x := x) (z := z) (w := w₁) (p := p₁) hs hη_pos hr)
          (discreteMass_offPlane_le (x := x) (z := z) (w := w₂) (p := p₂) hs hη_pos hr)).trans
          (by
            rw [show η⁻¹ ^ 2 * s ^ k * planeEnergy k x r J z s p₁ w₁ +
              η⁻¹ ^ 2 * s ^ k * planeEnergy k x r J z s p₂ w₂ = η⁻¹ ^ 2 * s ^ k *
              (planeEnergy k x r J z s p₁ w₁ + planeEnergy k x r J z s p₂ w₂) by ring]
            exact mul_le_mul_of_nonneg_left hE'_ge (by positivity)))
      have heval : η⁻¹ ^ 2 * s ^ k * E' = s ^ k / 2 := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp [hE'.ne']
      linarith only [hle, hsum, heval, pow_pos hs k]
    have hstep : ∀ (p₀ : Euc d) (u : Fin (d - (k - 1)) → Euc d),
        Orthonormal ℝ u → ∃ i ∈ G, γ * s < ‖normalProjCLM u (x i - p₀)‖ := by
      intro p₀ u hu; let S := {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖}
      have hge : s ^ k ≤ discreteMass k x r J S := by
        by_contra hlt; exact hnondeg ⟨p₀, u, hu, by rw [one_mul]; exact not_le.mp hlt⟩
      have hsplit : discreteMass k x r J S =
          discreteMass k x r G S + discreteMass k x r (J \ G) S := by
        rw [discreteMass_eq_sum_filter, discreteMass_eq_sum_filter, discreteMass_eq_sum_filter,
          ← Finset.sum_union (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
          ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.filter_subset _ J)]
      have hcs := discreteMass_mono_set (k := k) (x := x) (r := r) (J := J \ G)
        (fun i hi ↦ hr i (Finset.sdiff_subset hi)) (fun _ (hy : _ ∈ S) ↦ hy.1)
      by_contra hnone; push Not at hnone
      have hG0 : discreteMass k x r G S = 0 := by
        rw [discreteMass_eq_sum_filter]
        exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2.2
          (not_lt_of_ge (hnone i (Finset.mem_of_mem_filter _ hi)))
      linarith only [hge, hsplit, hcs, hcomp, hG0]
    have hbuild : ∀ m ≤ k + 1, ∃ q : ℕ → Euc d, (∀ j < m, ∃ i ∈ G, x i = q j) ∧
        (∀ j, 0 < j → j < m → ∀ v ∈ Submodule.span ℝ
          (Set.range fun i : Fin (j - 1) ↦ q (i.val + 1) - q 0),
          γ * s ≤ ‖(q j - q 0) - v‖) := by
      intro m hm; induction m with
      | zero => exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ _ h ↦ by omega⟩
      | succ m ih =>
        obtain ⟨q, hqG, hqsep⟩ := ih (Nat.le_of_succ_le hm)
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · obtain ⟨u₀, hu₀⟩ :=
            exists_orthonormal_frame (d := d) (m := d - (k - 1)) (Nat.sub_le _ _)
          obtain ⟨i₀, hi₀, _⟩ := hstep z u₀ hu₀
          exact ⟨fun _ ↦ x i₀, fun _ _ ↦ ⟨i₀, hi₀, rfl⟩, fun _ _ _ ↦ by omega⟩
        · let vecs : Fin (m - 1) → Euc d := fun i ↦ q (i.val + 1) - q 0
          let W : Submodule ℝ (Euc d) := Submodule.span ℝ (Set.range vecs)
          have hW_le : Module.finrank ℝ W ≤ k - 1 := by
            have h1 : Module.finrank ℝ W ≤ (Set.range vecs).toFinset.card :=
              finrank_span_le_card (R := ℝ) (Set.range vecs)
            have hsub : (Set.range vecs).toFinset ⊆ Finset.univ.image vecs := fun y hy ↦ by
              rcases Set.mem_toFinset.mp hy with ⟨i, rfl⟩
              exact Finset.mem_image_of_mem vecs (Finset.mem_univ i)
            have h2 : (Set.range vecs).toFinset.card ≤ m - 1 :=
              (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            omega
          have hdim : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = d := by
            simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
          let b := stdOrthonormalBasis ℝ Wᗮ
          let u : Fin (d - (k - 1)) → Euc d := fun a ↦ (b ⟨a.val, by omega⟩ : Euc d)
          have hu : Orthonormal ℝ u := ⟨fun _ ↦ b.orthonormal.1 _, fun _ _ hne ↦
            b.orthonormal.2 fun h ↦
              hne (Fin.ext (congrArg (Fin.val (n := Module.finrank ℝ Wᗮ)) h))⟩
          obtain ⟨i_new, hi_new, hfar⟩ := hstep (q 0) u hu
          refine ⟨fun idx ↦ if idx = m then x i_new else q idx, fun j hj ↦ ?_,
            fun j hj0 hjm v hv ↦ ?_⟩
          · by_cases h : j = m
            · subst h; simp only [↓reduceIte]; exact ⟨i_new, hi_new, rfl⟩
            · simp only [h, ↓reduceIte]; exact hqG j (by omega)
          · have h0ne : (0 : ℕ) ≠ m := hm_pos.ne
            have hspan : ∀ r ≤ m, (Set.range fun i : Fin (r - 1) ↦
                (if i.val + 1 = m then x i_new else q (i.val + 1)) -
                  if 0 = m then x i_new else q 0) =
                Set.range (fun i : Fin (r - 1) ↦ q (i.val + 1) - q 0) := fun r hr' ↦ by
              ext w; simp only [Set.mem_range]; constructor <;>
                (rintro ⟨i, rfl⟩; exact ⟨i, by simp [show i.val + 1 ≠ m by omega, h0ne]⟩)
            rw [hspan j (by omega)] at hv; simp only [h0ne, ↓reduceIte]
            by_cases h : j = m
            · subst h; simp only [↓reduceIte]
              have hu_ker : normalProjCLM u v = 0 := by
                rw [normalProjCLM_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
                have h0 : ⟪u a, v⟫_ℝ = 0 := by
                  rw [real_inner_comm]
                  exact (Submodule.mem_orthogonal W (u a)).mp
                    (b ⟨a.val, by omega⟩).property v hv
                rw [h0, zero_smul]
              have heq : normalProjCLM u ((x i_new - q 0) - v) =
                  normalProjCLM u (x i_new - q 0) := by
                rw [map_sub (normalProjCLM u) (x i_new - q 0) v, hu_ker, sub_zero]
              calc γ * s ≤ ‖normalProjCLM u (x i_new - q 0)‖ := hfar.le
                _ = ‖normalProjCLM u ((x i_new - q 0) - v)‖ := by rw [heq]
                _ ≤ ‖(x i_new - q 0) - v‖ := norm_normalProjCLM_le hu _
            · simp only [h, ↓reduceIte]; exact hqsep j hj0 (by omega) v hv
    obtain ⟨q, hqG, hqsep⟩ := hbuild (k + 1) le_rfl
    have hq_ball : ∀ j < k + 1, q j ∈ ball z s := fun j hj ↦ by
      obtain ⟨i, hi, hxi⟩ := hqG j hj; rw [← hxi]; exact (Finset.mem_filter.mp hi).2.1
    obtain ⟨hang, haff⟩ := plane_tilt_of_separated_points (q := fun j : Fin (k + 1) ↦ q j.val)
      hkd hγ hs hη_pos.le
      (fun j ↦ by
        simp only [Fin.val_succ, Fin.val_zero]
        have h1 : ‖q (j.val + 1) - z‖ < s := by
          simpa only [mem_ball, dist_eq_norm] using hq_ball (j.val + 1) (by omega)
        have h0 : ‖z - q 0‖ < s := by
          rw [norm_sub_rev]
          simpa only [mem_ball, dist_eq_norm] using hq_ball 0 (Nat.zero_lt_succ k)
        linarith only [norm_sub_le_norm_sub_add_norm_sub (q (j.val + 1)) z (q 0), h1, h0])
      (fun j v hv ↦ by
        simp only [Fin.val_succ, Fin.val_zero] at hv ⊢
        exact hqsep (j.val + 1) (Nat.succ_pos j.val) (by omega) v hv) hw₁ hw₂
      (fun j ↦ by
        obtain ⟨i, hi, hxi⟩ := hqG j.val j.isLt; rw [← hxi]; exact (Finset.mem_filter.mp hi).2.2.1)
      (fun j ↦ by
        obtain ⟨i, hi, hxi⟩ := hqG j.val j.isLt; rw [← hxi]; exact (Finset.mem_filter.mp hi).2.2.2)
    refine ⟨hang, fun y ↦ (haff y).trans ?_⟩; simp only [Fin.val_zero]
    have hq0 : ‖z - q 0‖ < s := by
      rw [norm_sub_rev]; simpa only [mem_ball, dist_eq_norm] using hq_ball 0 (Nat.zero_lt_succ k)
    exact mul_le_mul_of_nonneg_left
      (by linarith only [norm_sub_le_norm_sub_add_norm_sub y z (q 0), hq0])
      (mul_nonneg (tiltConst_pos k hγ).le hη_pos.le)
  rcases hE.eq_or_lt with rfl | hE_pos
  · have hzero : ∀ (v C : ℝ), 0 < C →
        (∀ E' > 0, v ≤ C * Real.sqrt (2 * E')) → v ≤ 0 := by
      intro v C hC hv; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
      have hb := hv ((ε / C) ^ 2 / 2) (by positivity)
      rwa [show 2 * ((ε / C) ^ 2 / 2) = (ε / C) ^ 2 by ring, Real.sqrt_sq (by positivity),
        mul_div_cancel₀ _ hC.ne'] at hb
    rw [mul_zero, Real.sqrt_zero, mul_zero]
    refine ⟨hzero _ _ (tiltConst_pos k hγ) fun E' hE' ↦ (hpos E' hE' (hE_ge.trans hE'.le)).1,
      fun y ↦ ?_⟩
    rw [zero_mul]
    refine hzero _ (tiltConst k γ * (‖y - z‖ + 2 * s))
      (by have := tiltConst_pos k hγ; positivity) fun E' hE' ↦ ?_
    have hb := (hpos E' hE' (hE_ge.trans hE'.le)).2 y
    linarith only [hb, show tiltConst k γ * Real.sqrt (2 * E') * (‖y - z‖ + 2 * s) =
      tiltConst k γ * (‖y - z‖ + 2 * s) * Real.sqrt (2 * E') by ring]
  · exact hpos E hE_pos hE_ge

/-! ### Multi-Scale Stopping-Time Tree -/

/-- Ancestor of a tree vertex `z` at scale `t` walked up to scale `j` via parent map `par`. -/
noncomputable def treeAnc {d : ℕ}
    (par : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, _, z => z
  | t + 1, j, z => if j ≤ t then treeAnc par t j (par t z) else z

/-- At scale `0`, `treeAnc` is the identity. -/
@[simp]
theorem treeAnc_zero {d : ℕ}
    (par : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : treeAnc par 0 j z = z := by
  rfl

/-- Walking from scale `j` to scale `j` leaves `z` unchanged. -/
@[simp]
theorem treeAnc_self {d : ℕ}
    (par : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : treeAnc par j j z = z := by
  cases j with | zero => rfl | succ j => simp [treeAnc]

/-- One-step recursion for `treeAnc` when `j ≤ t`. -/
theorem treeAnc_succ_of_le {d : ℕ}
    (par : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t j : ℕ} (h : j ≤ t) (z : EuclideanSpace ℝ (Fin d)) :
    treeAnc par (t + 1) j z = treeAnc par t j (par t z) := by
  simp [treeAnc, h]

private lemma affinePlaneProj_rescale {d k : ℕ} (p u y : Euc d) {α : ℝ}
    (w : Fin (d - k) → Euc d) :
    affinePlaneProj (α⁻¹ • (p - u)) w (α⁻¹ • (y - u)) =
      α⁻¹ • (affinePlaneProj p w y - u) := by
  simp only [affinePlaneProj_apply]
  have h1 : α⁻¹ • (y - u) - α⁻¹ • (p - u) = α⁻¹ • (y - p) := by
    rw [← smul_sub]; congr 1; abel
  rw [h1, map_smul,
    show y - normalProjCLM w (y - p) - u = (y - u) - normalProjCLM w (y - p) by abel, ← smul_sub]

/-- Cumulative `β²`-sum along scales `0, ..., m` centered at `z`. -/
noncomputable def coneBetaSum {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (m : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale j)) z (64 * reifenbergScale j)

/-- Explicit formula for `coneBetaSum`. -/
theorem coneBetaSum_eq {d k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (m : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    coneBetaSum k x r J m z = ∑ j ∈ Finset.range (m + 1),
      jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale j))
        z (64 * reifenbergScale j) := by
  rfl

/-- A tree vertex `(m, z)` is good if its ball is non-degenerate and its cone sum is small. -/
def isGoodCenter {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (m : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ¬ IsDegenerateBall k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
      z (2 * reifenbergScale m) (reifenbergGamma d) 1 ∧
    coneBetaSum k x r J m z ≤ (reifenbergConeEps d) ^ 2

/-- Characterization of `isGoodCenter`. -/
theorem isGoodCenter_iff {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} {m : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    isGoodCenter k x r J m z ↔
      ¬ IsDegenerateBall k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
          z (2 * reifenbergScale m) (reifenbergGamma d) 1 ∧
        coneBetaSum k x r J m z ≤ (reifenbergConeEps d) ^ 2 := by
  rfl

private noncomputable def treeTau {d : ℕ} (k : ℕ) {n : ℕ}
    (x : Fin n → Euc d) (r : Fin n → ℝ)
    (J : Finset (Fin n)) : ℕ → Euc d → ℝ
  | 0, z => reifenbergTiltFactor d *
      Real.sqrt (jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale 0))
        z (32 * reifenbergScale 0))
  | m + 1, z => reifenbergTiltFactor d *
      Real.sqrt (jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1)))
          z (32 * reifenbergScale (m + 1)) +
        jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
          z (32 * reifenbergScale m))

private lemma treeTau_nonneg {d : ℕ} (k : ℕ) {n : ℕ} (x : Fin n → Euc d) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (m : ℕ) (z : Euc d) : 0 ≤ treeTau k x r J m z := by
  cases m <;> exact mul_nonneg (reifenbergTiltFactor_pos d).le (Real.sqrt_nonneg _)

private lemma jonesBetaSq_ball_ratio {d k n : ℕ} (hkd : k ≤ d) {x : Fin n → Euc d}
    {r : Fin n → ℝ} {J : Finset (Fin n)} {z₁ z₂ : Euc d} {s₁ s₂ c : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hr : ∀ i ∈ J, 0 ≤ r i)
    (hsub : ball z₁ s₁ ⊆ ball z₂ s₂) (hc : s₂ = c * s₁) :
    jonesBetaSq k x r J z₁ s₁ ≤ c ^ (k + 2) * jonesBetaSq k x r J z₂ s₂ := by
  have hb := jonesBetaSq_ball_mono hkd (x := x) (r := r) (J := J) hs₁ hs₂ hr hsub
  refine (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < s₁ ^ (k + 2))).mp ?_
  rw [hc] at hb ⊢; rw [mul_pow] at hb
  linarith only [hb, show c ^ (k + 2) * s₁ ^ (k + 2) * jonesBetaSq k x r J z₂ (c * s₁) =
    s₁ ^ (k + 2) * (c ^ (k + 2) * jonesBetaSq k x r J z₂ (c * s₁)) by ring]

private lemma planeEnergy_to_beta_le {d k n : ℕ} (hkd : k ≤ d) {x : Fin n → Euc d}
    {r : Fin n → ℝ} {J : Finset (Fin n)} {z₁ z₂ z₃ p : Euc d} {w : Fin (d - k) → Euc d}
    {s₁ s₂ s₃ c : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃)
    (hr : ∀ i ∈ J, 0 ≤ r i)
    (h12 : ball z₁ s₁ ⊆ ball z₂ s₂) (h23 : ball z₂ s₂ ⊆ ball z₃ s₃)
    (hmin : planeEnergy k x r J z₂ s₂ p w = jonesBetaSq k x r J z₂ s₂)
    (hc : s₃ = c * s₁) :
    planeEnergy k x r J z₁ s₁ p w ≤ c ^ (k + 2) * jonesBetaSq k x r J z₃ s₃ := by
  have ha := planeEnergy_ball_mono (x := x) (p := p) (w := w) hs₁ hs₂ hr h12
  have hb := jonesBetaSq_ball_mono hkd (x := x) (r := r) (J := J) hs₂ hs₃ hr h23
  rw [hmin] at ha
  refine (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < s₁ ^ (k + 2))).mp ?_
  rw [hc] at hb ⊢; rw [mul_pow] at hb
  linarith only [ha, hb, show c ^ (k + 2) * s₁ ^ (k + 2) * jonesBetaSq k x r J z₃ (c * s₁) =
    s₁ ^ (k + 2) * (c ^ (k + 2) * jonesBetaSq k x r J z₃ (c * s₁)) by ring]

private lemma tilt_of_energy_le {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {x : Fin n → Euc d}
    {r : Fin n → ℝ} {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 ≤ r i) {z p₁ p₂ : Euc d}
    {w₁ w₂ : Fin (d - k) → Euc d} {s B T : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hw₁ : Orthonormal ℝ w₁) (hw₂ : Orthonormal ℝ w₂)
    (hnondeg : ¬ IsDegenerateBall k x r J z (2 * s) (reifenbergGamma d) 1)
    (hE : planeEnergy k x r J z (2 * s) p₁ w₁ + planeEnergy k x r J z (2 * s) p₂ w₂ ≤
      (1024 : ℝ) ^ (d + 2) * B) (hT : reifenbergTiltFactor d * Real.sqrt B ≤ T) :
    ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤ T ∧
    ∀ y : Euc d, ‖y - z‖ < 6 * s →
      ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤ T * s := by
  set E := (1024 : ℝ) ^ (d + 2) * B
  obtain ⟨hang, haff⟩ := plane_tilt_of_not_degenerateBall hk1 hkd (by positivity)
    (reifenbergGamma_pos d) (by dsimp only [E]; positivity) hr hnondeg hw₁ hw₂ hE
  have hfac : 10 * tiltConst k (reifenbergGamma d) * Real.sqrt (2 * E) ≤ T := by
    have hsq : Real.sqrt (2 * E) = Real.sqrt (2 * (1024 : ℝ) ^ (d + 2)) * Real.sqrt B := by
      dsimp only [E]; rw [← mul_assoc, Real.sqrt_mul (by positivity)]
    rw [hsq]
    have h1 : 10 * tiltConst k (reifenbergGamma d) * (Real.sqrt (2 * (1024 : ℝ) ^ (d + 2)) *
        Real.sqrt B) ≤ reifenbergTiltFactor d * Real.sqrt B := by
      unfold reifenbergTiltFactor; rw [← mul_assoc]
      have hmt := tiltConst_le_maxTiltConst hkd (reifenbergGamma_pos d)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmt (by norm_num)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact h1.trans hT
  have htc : 0 ≤ tiltConst k (reifenbergGamma d) * Real.sqrt (2 * E) :=
    mul_nonneg (tiltConst_pos k (reifenbergGamma_pos d)).le (Real.sqrt_nonneg _)
  exact ⟨hang.trans (by linarith only [hfac, htc]), fun y hy ↦ (haff y).trans
    ((mul_le_mul_of_nonneg_left (by linarith only [hy, hs] : ‖y - z‖ + 2 * (2 * s) ≤ 10 * s)
      htc).trans (by
      rw [show tiltConst k (reifenbergGamma d) * Real.sqrt (2 * E) * (10 * s) =
        (10 * tiltConst k (reifenbergGamma d) * Real.sqrt (2 * E)) * s by ring]
      exact mul_le_mul_of_nonneg_right hfac hs.le))⟩

private lemma treeTau_same_tilt {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {x : Fin n → Euc d}
    {r : Fin n → ℝ} {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 ≤ r i) {m : ℕ}
    {z₁ z₂ p₁ p₂ : Euc d} {w₁ w₂ : Fin (d - k) → Euc d} (hw₁ : Orthonormal ℝ w₁)
    (hw₂ : Orthonormal ℝ w₂)
    (hmin₁ : planeEnergy k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
      z₁ (16 * reifenbergScale m) p₁ w₁ =
      jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
        z₁ (16 * reifenbergScale m))
    (hmin₂ : planeEnergy k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
      z₂ (16 * reifenbergScale m) p₂ w₂ =
      jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
        z₂ (16 * reifenbergScale m))
    (hnondeg : ¬ IsDegenerateBall k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
      z₁ (2 * reifenbergScale m) (reifenbergGamma d) 1)
    (hclose : ‖z₂ - z₁‖ < 12 * reifenbergScale m) :
    ‖tangentProjCLM w₂ - tangentProjCLM w₁‖ ≤ treeTau k x r J m z₁ ∧
    ∀ y : Euc d, ‖y - z₁‖ < 6 * reifenbergScale m →
      ‖affinePlaneProj p₂ w₂ y - affinePlaneProj p₁ w₁ y‖ ≤
        treeTau k x r J m z₁ * reifenbergScale m := by
  set Jm := J.filter (fun i ↦ r i ≤ reifenbergScale m)
  set sm := reifenbergScale m; have hsm : 0 < sm := reifenbergScale_pos m
  have hrm : ∀ i ∈ Jm, 0 ≤ r i := fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi)
  have he1 := planeEnergy_to_beta_le hkd (by positivity) (by positivity) (by positivity) hrm
    (Metric.ball_subset_ball (by linarith only [hsm]))
    (Metric.ball_subset_ball (by linarith only [hsm])) hmin₁ (by ring : 32 * sm = 16 * (2 * sm))
  have he2 := planeEnergy_to_beta_le hkd (by positivity) (by positivity) (by positivity) hrm
    (fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy ⊢; rw [norm_sub_rev z₂ z₁] at hclose
      linarith only [norm_sub_le_norm_sub_add_norm_sub y z₁ z₂, hy, hclose, hsm])
    (fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      linarith only [norm_sub_le_norm_sub_add_norm_sub y z₂ z₁, hy, hclose, hsm])
    hmin₂ (by ring : 32 * sm = 16 * (2 * sm))
  have h16 : 2 * (16 : ℝ) ^ (k + 2) ≤ (1024 : ℝ) ^ (d + 2) := by
    calc 2 * (16 : ℝ) ^ (k + 2) ≤ (32 : ℝ) ^ (k + 2) := by
          rw [show (32 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 2) * (16 : ℝ) ^ (k + 2) by
            rw [← mul_pow]; norm_num]
          gcongr; exact le_self_pow₀ (by norm_num) (by omega)
      _ ≤ (1024 : ℝ) ^ (k + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (1024 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb_nn := jonesBetaSq_nonneg hkd (x := x) (r := r) (J := Jm) (z := z₁) (s := 32 * sm)
    (by positivity) hrm
  refine tilt_of_energy_le hk1 hkd hrm hsm hb_nn hw₂ hw₁ hnondeg
    (by have hm := mul_le_mul_of_nonneg_right h16 hb_nn; linarith only [he1, he2, hm]) ?_
  cases m with
  | zero => exact le_rfl
  | succ m' =>
    unfold treeTau
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (reifenbergTiltFactor_pos d).le
    have hnn := jonesBetaSq_nonneg hkd (x := x) (r := r)
      (J := J.filter (fun i ↦ r i ≤ reifenbergScale m'))
      (z := z₁) (s := 32 * reifenbergScale m')
      (by have := reifenbergScale_pos m'; positivity)
      (fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi))
    linarith only [hnn]

private lemma treeTau_parent_tilt {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → Euc d}
    {r : Fin n → ℝ} {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 ≤ r i) {m : ℕ}
    {z z' p₁ p' : Euc d} {w₁ w' : Fin (d - k) → Euc d} (hw₁ : Orthonormal ℝ w₁)
    (hw' : Orthonormal ℝ w')
    (hmin₁ : planeEnergy k x r (J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1)))
      z (16 * reifenbergScale (m + 1)) p₁ w₁ =
      jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1)))
        z (16 * reifenbergScale (m + 1)))
    (hmin' : planeEnergy k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
      z' (16 * reifenbergScale m) p' w' =
      jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
        z' (16 * reifenbergScale m))
    (hnondeg : ¬ IsDegenerateBall k x r (J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1)))
      z (2 * reifenbergScale (m + 1)) (reifenbergGamma d) 1)
    (hclose : ‖z - z'‖ < 6 * reifenbergScale m) :
    ‖tangentProjCLM w₁ - tangentProjCLM w'‖ ≤ treeTau k x r J (m + 1) z ∧
    ∀ y : Euc d, ‖y - z‖ < 6 * reifenbergScale (m + 1) →
      ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p' w' y‖ ≤
        treeTau k x r J (m + 1) z * reifenbergScale (m + 1) := by
  set J1 := J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1))
  set J0 := J.filter (fun i ↦ r i ≤ reifenbergScale m)
  set s1 := reifenbergScale (m + 1); set s0 := reifenbergScale m
  have hs1 : 0 < s1 := reifenbergScale_pos (m + 1); have hs0 : 0 < s0 := reifenbergScale_pos m
  have hsc : s0 = 64 * s1 := by dsimp only [s0, s1]; rw [reifenbergScale_succ]; ring
  have hr1 : ∀ i ∈ J1, 0 ≤ r i := fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi)
  have hr0 : ∀ i ∈ J0, 0 ≤ r i := fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi)
  have hJsub : J1 ⊆ J0 := fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_filter _ hi, (Finset.mem_filter.mp hi).2.trans
      (reifenbergScale_le_of_le (Nat.le_succ m))⟩
  have h16_le : (16 : ℝ) ^ (k + 2) ≤ (1024 : ℝ) ^ (d + 2) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (16 : ℝ) ≤ 1024) (k + 2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1024 : (1024 : ℝ) ^ (k + 2) ≤ (1024 : ℝ) ^ (d + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he1 := (planeEnergy_to_beta_le hkd (by positivity) (by positivity) (by positivity) hr1
    (Metric.ball_subset_ball (by linarith only [hs1]))
    (Metric.ball_subset_ball (by linarith only [hs1])) hmin₁
    (by ring : 32 * s1 = 16 * (2 * s1))).trans (mul_le_mul_of_nonneg_right h16_le
      (jonesBetaSq_nonneg hkd (by positivity) hr1))
  have he2 := ((planeEnergy_mono_index (z := z) (p := p') (w := w') (s := 2 * s1) (by positivity)
      hr0 hJsub).trans (planeEnergy_to_beta_le hkd (by positivity) (by positivity) (by positivity)
      hr0 (fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        linarith only [norm_sub_le_norm_sub_add_norm_sub y z z', hy, hclose, hsc, hs1])
      (fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy ⊢; rw [norm_sub_rev z z'] at hclose
        linarith only [norm_sub_le_norm_sub_add_norm_sub y z' z, hy, hclose, hs0])
      hmin' (by rw [hsc]; ring : 32 * s0 = 1024 * (2 * s1)))).trans (mul_le_mul_of_nonneg_right
      h1024 (jonesBetaSq_nonneg hkd (by positivity) hr0))
  refine tilt_of_energy_le hk1 hkd hr1 hs1 (add_nonneg (jonesBetaSq_nonneg hkd (by positivity) hr1)
    (jonesBetaSq_nonneg hkd (by positivity) hr0)) hw₁ hw' hnondeg
    (by linarith only [he1, he2]) le_rfl

private lemma treeTau_cone_sum_le {d k n : ℕ} (hkd : k ≤ d)
    {x : Fin n → Euc d} {r : Fin n → ℝ}
    {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 ≤ r i) {m : ℕ} {zm : Euc d}
    (hcone : coneBetaSum k x r J m zm ≤ (reifenbergConeEps d) ^ 2) {seq : ℕ → Euc d}
    (hseq : ∀ j ≤ m, ‖seq j - zm‖ < 7 * reifenbergScale j) :
    ∑ j ∈ Finset.range (m + 1), (treeTau k x r J j (seq j)) ^ 2 ≤ (chainEpsMax d) ^ 2 := by
  let b : ℕ → ℝ := fun t ↦
    jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale t)) zm (64 * reifenbergScale t)
  have hb_nn : ∀ t, 0 ≤ b t := fun t ↦
    jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos t; positivity)
      (fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi))
  have hmono : ∀ t (v : Euc d), ‖v - zm‖ < 32 * reifenbergScale t →
      jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale t))
        v (32 * reifenbergScale t) ≤ (2 : ℝ) ^ (k + 2) * b t := fun t v hv ↦
    jonesBetaSq_ball_ratio hkd (by have := reifenbergScale_pos t; positivity)
      (by have := reifenbergScale_pos t; positivity)
      (fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi))
      (fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        linarith only [norm_sub_le_norm_sub_add_norm_sub y v zm, hy, hv]) (by ring)
  have hterm : ∀ j ∈ Finset.range (m + 1), (treeTau k x r J j (seq j)) ^ 2 ≤
      (reifenbergTiltFactor d) ^ 2 * (2 : ℝ) ^ (k + 2) *
        (b j + if j = 0 then 0 else b (j - 1)) := fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      simp only [↓reduceIte, add_zero]; unfold treeTau
      rw [mul_pow, Real.sq_sqrt (jonesBetaSq_nonneg hkd
        (by have := reifenbergScale_pos 0; positivity)
        (fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi))), mul_assoc]
      have h0 := hseq 0 hjm
      exact mul_le_mul_of_nonneg_left
        (hmono 0 (seq 0) (by linarith only [h0, reifenbergScale_pos 0])) (by positivity)
    | succ t =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      unfold treeTau
      rw [mul_pow, Real.sq_sqrt (add_nonneg
        (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos (t + 1); positivity)
          (fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi)))
        (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos t; positivity)
          (fun i hi ↦ hr i (Finset.mem_of_mem_filter _ hi)))), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hst := hseq (t + 1) hjm
      have h1 := hmono (t + 1) (seq (t + 1)) (by linarith only [hst, reifenbergScale_pos (t + 1)])
      have h2 := hmono t (seq (t + 1))
        (by linarith only [hst, reifenbergScale_le_of_le (Nat.le_succ t), reifenbergScale_pos t])
      linarith only [h1, h2]
  have hshift : ∑ j ∈ Finset.range (m + 1), (if j = 0 then 0 else b (j - 1)) ≤
      ∑ j ∈ Finset.range (m + 1), b j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    linarith only [hb_nn m]
  have h2p : (2 : ℝ) ^ (k + 2) * 2 ≤ (2 : ℝ) ^ (d + 3) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum_b : ∑ j ∈ Finset.range (m + 1), b j = coneBetaSum k x r J m zm := rfl
  calc ∑ j ∈ Finset.range (m + 1), (treeTau k x r J j (seq j)) ^ 2
      ≤ (reifenbergTiltFactor d) ^ 2 * (2 : ℝ) ^ (k + 2) *
          ((∑ j ∈ Finset.range (m + 1), b j) +
            ∑ j ∈ Finset.range (m + 1), if j = 0 then 0 else b (j - 1)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (2 : ℝ) ^ (k + 2) * 2 * (reifenbergTiltFactor d) ^ 2 * coneBetaSum k x r J m zm := by
        rw [show (2 : ℝ) ^ (k + 2) * 2 * (reifenbergTiltFactor d) ^ 2 * coneBetaSum k x r J m zm =
          (reifenbergTiltFactor d) ^ 2 * (2 : ℝ) ^ (k + 2) * (2 * coneBetaSum k x r J m zm)
          by ring]
        exact mul_le_mul_of_nonneg_left (by linarith only [hshift, hsum_b]) (by positivity)
    _ ≤ (2 : ℝ) ^ (d + 3) * (reifenbergTiltFactor d) ^ 2 * (reifenbergConeEps d) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2p (by positivity))
          hcone (Finset.sum_nonneg fun t _ ↦ hb_nn t) (by positivity)
    _ = (chainEpsMax d) ^ 2 := reifenbergConeEps_sq_eq d

/-- Multi-scale stopping-time tree of separated active nets and minimizing `k`-planes. -/
structure ScaleTree {d k n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (J : Finset (Fin n)) where
  /-- Terminal scale index (`reifenbergScale M < r i` for all `i ∈ J`). -/
  M : ℕ
  /-- Active net at each scale `m`. -/
  A : ℕ → Finset (EuclideanSpace ℝ (Fin d))
  /-- Minimizing `k`-plane basepoints at `(m, z)`. -/
  p : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Minimizing `k`-plane normal frames at `(m, z)`. -/
  w : ℕ → EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d)
  /-- Parent map from scale `m + 1` to scale `m`. -/
  par : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- All radii in `J` strictly exceed `reifenbergScale M`. -/
  hM_lt : ∀ i ∈ J, reifenbergScale M < r i
  /-- Scale `0` net is the singleton `{0}`. -/
  hA0 : A 0 = {0}
  /-- The root `(0, 0)` is good. -/
  h0_good : isGoodCenter k x r J 0 0
  /-- Vertices at scale `m` are `reifenbergScale m`-separated. -/
  hA_sep : ∀ m, ∀ z₁ ∈ A m, ∀ z₂ ∈ A m, z₁ ≠ z₂ →
    reifenbergScale m ≤ ‖z₁ - z₂‖
  /-- Normal frames are orthonormal at every `(m, z)`. -/
  hw : ∀ m z, Orthonormal ℝ (w m z)
  /-- Basepoints lie in `ball z (16 * reifenbergScale m)`. -/
  hp_ball : ∀ m z, p m z ∈ ball z (16 * reifenbergScale m)
  /-- Minimizing planes achieve `jonesBetaSq` on `ball z (16 * reifenbergScale m)`. -/
  hmin : ∀ m z, planeEnergy k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m))
      z (16 * reifenbergScale m) (p m z) (w m z) =
    jonesBetaSq k x r (J.filter (fun i ↦ r i ≤ reifenbergScale m)) z (16 * reifenbergScale m)
  /-- Every vertex at scale `m + 1` has a good parent at scale `m` close to it and its plane. -/
  hpar_good : ∀ m z, z ∈ A (m + 1) → par m z ∈ A m ∧ isGoodCenter k x r J m (par m z) ∧
    ‖z - par m z‖ < reifenbergScale m ∧
    ‖normalProjCLM (w m (par m z)) (z - p m (par m z))‖ ≤
      (1 / 64000 : ℝ) * reifenbergScale m
  /-- Vertices at scale `m + 1` avoid the doubled balls of earlier stopped vertices. -/
  hstop_avoid : ∀ m z, z ∈ A (m + 1) →
    ∀ t ≤ m, ∀ zs ∈ A t, ¬ isGoodCenter k x r J t zs →
    z ∉ ball zs (2 * reifenbergScale t)
  /-- Maximality covering property of the net `A (m + 1)`. -/
  hA_cov : ∀ m, ∀ i ∈ J, r i ≤ reifenbergScale (m + 1) →
    (∃ z' ∈ A m, isGoodCenter k x r J m z' ∧ ‖x i - z'‖ < reifenbergScale m ∧
      ‖normalProjCLM (w m z') (x i - p m z')‖ ≤ (1 / 64000 : ℝ) * reifenbergScale m) →
    (∀ t ≤ m, ∀ zs ∈ A t, ¬ isGoodCenter k x r J t zs →
      x i ∉ ball zs (2 * reifenbergScale t)) →
    ∃ z ∈ A (m + 1), ‖x i - z‖ < reifenbergScale (m + 1)

/-- Existence of a `ScaleTree` whenever the root `(0, 0)` is good. -/
theorem build_scaleTree {d k n : ℕ} (hkd : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 < r i)
    (h0_good : isGoodCenter k x r J 0 0) :
    Nonempty (ScaleTree (k := k) x r J) := by
  classical
  have hM_ex : ∃ M : ℕ, ∀ i ∈ J, reifenbergScale M < r i := by
    by_cases hJ : J.Nonempty
    · obtain ⟨i₀, hi₀, hmin_r⟩ := J.exists_min_image r hJ
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos (hr i₀ hi₀))
        (by norm_num : (1 / 64 : ℝ) < 1)
      refine ⟨M, fun i hi ↦ ?_⟩
      rw [reifenbergScale_eq_formula]; linarith only [hM, hmin_r i hi]
    · exact ⟨0, fun i hi ↦ absurd ⟨i, hi⟩ hJ⟩
  obtain ⟨M, hM_lt⟩ := hM_ex
  choose p w hw hp_ball hmin using fun m (z : Euc d) ↦
    exists_minimizing_plane (k := k) (x := x) (r := r)
      (J := J.filter (fun i ↦ r i ≤ reifenbergScale m)) (z := z) (s := 16 * reifenbergScale m)
      hkd (by have := reifenbergScale_pos m; positivity)
      (fun i hi ↦ (hr i (Finset.mem_of_mem_filter _ hi)).le)
  let step : ℕ → Finset (Euc d) × Finset (ℕ × Euc d) :=
    Nat.rec ({0}, ∅) fun m prev ↦
      let cand := (J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1) ∧
        (∃ z' ∈ prev.1, isGoodCenter k x r J m z' ∧ ‖x i - z'‖ < reifenbergScale m ∧
          ‖normalProjCLM (w m z') (x i - p m z')‖ ≤ (1 / 64000 : ℝ) * reifenbergScale m) ∧
        (∀ s ∈ prev.2, x i ∉ ball s.2 (2 * reifenbergScale s.1)))).image x
      let Anext := Classical.choose
        (exists_maximal_separated_subset cand (reifenbergScale_pos (m + 1)))
      (Anext, prev.2 ∪ (Anext.filter (fun z ↦ ¬ isGoodCenter k x r J (m + 1) z)).image
        (fun z ↦ (m + 1, z)))
  let A : ℕ → Finset (Euc d) := fun m ↦ (step m).1
  let S : ℕ → Finset (ℕ × Euc d) := fun m ↦ (step m).2
  have hS_iff : ∀ m t zs, (t, zs) ∈ S m ↔
      t ≤ m ∧ zs ∈ A t ∧ ¬ isGoodCenter k x r J t zs := by
    intro m; induction m with
    | zero =>
      intro t zs; change (t, zs) ∈ (∅ : Finset _) ↔ _
      simp only [Finset.notMem_empty, false_iff, not_and, not_not]
      intro ht hzs
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht; subst ht0
      have h0 : zs = 0 := Finset.mem_singleton.mp hzs; subst h0; exact h0_good
    | succ m ih =>
      intro t zs
      change (t, zs) ∈ S m ∪
        ((A (m + 1)).filter (fun z ↦ ¬ isGoodCenter k x r J (m + 1) z)).image
          (fun z ↦ (m + 1, z)) ↔ _
      rw [Finset.mem_union, ih, Finset.mem_image]
      constructor
      · rintro (⟨htm, hA, hng⟩ | ⟨z, hz, heq⟩)
        · exact ⟨Nat.le_succ_of_le htm, hA, hng⟩
        · cases heq; exact ⟨le_rfl, Finset.mem_of_mem_filter _ hz, (Finset.mem_filter.mp hz).2⟩
      · rintro ⟨htm, hA, hng⟩
        rcases htm.eq_or_lt with rfl | hlt
        · exact Or.inr ⟨zs, Finset.mem_filter.mpr ⟨hA, hng⟩, rfl⟩
        · exact Or.inl ⟨Nat.lt_succ_iff.mp hlt, hA, hng⟩
  have hAnext : ∀ m,
      let cand := (J.filter (fun i ↦ r i ≤ reifenbergScale (m + 1) ∧
        (∃ z' ∈ A m, isGoodCenter k x r J m z' ∧ ‖x i - z'‖ < reifenbergScale m ∧
          ‖normalProjCLM (w m z') (x i - p m z')‖ ≤ (1 / 64000 : ℝ) * reifenbergScale m) ∧
        (∀ s ∈ S m, x i ∉ ball s.2 (2 * reifenbergScale s.1)))).image x
      A (m + 1) ⊆ cand ∧
      (∀ z₁ ∈ A (m + 1), ∀ z₂ ∈ A (m + 1), z₁ ≠ z₂ →
        reifenbergScale (m + 1) ≤ ‖z₁ - z₂‖) ∧
      (∀ y ∈ cand, ∃ z ∈ A (m + 1), ‖y - z‖ < reifenbergScale (m + 1)) := fun m ↦
    Classical.choose_spec (exists_maximal_separated_subset _ (reifenbergScale_pos (m + 1)))
  have hpar_ex : ∀ m z, ∃ z', z ∈ A (m + 1) →
      z' ∈ A m ∧ isGoodCenter k x r J m z' ∧ ‖z - z'‖ < reifenbergScale m ∧
      ‖normalProjCLM (w m z') (z - p m z')‖ ≤ (1 / 64000 : ℝ) * reifenbergScale m := by
    intro m z; by_cases hz : z ∈ A (m + 1)
    · rcases Finset.mem_image.mp ((hAnext m).1 hz) with ⟨i, hi, rfl⟩
      obtain ⟨z', hz'⟩ := (Finset.mem_filter.mp hi).2.2.1; exact ⟨z', fun _ ↦ hz'⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose par hpar using hpar_ex
  refine ⟨⟨M, A, p, w, par, hM_lt, rfl, h0_good, ?_, hw, hp_ball, hmin,
    fun m z hz ↦ hpar m z hz, ?_, ?_⟩⟩
  · intro m z₁ hz₁ z₂ hz₂ hne; cases m with
    | zero =>
      exact absurd ((Finset.mem_singleton.mp hz₁).trans (Finset.mem_singleton.mp hz₂).symm) hne
    | succ m => exact (hAnext m).2.1 z₁ hz₁ z₂ hz₂ hne
  · intro m z hz t htm zs hzs hng hmem
    rcases Finset.mem_image.mp ((hAnext m).1 hz) with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2.2.2 (t, zs) ((hS_iff m t zs).mpr ⟨htm, hzs, hng⟩)
      (by simpa only [mem_ball, dist_comm] using hmem)
  · intro m i hi hri hgood hnot
    exact (hAnext m).2.2 (x i) (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨hi, hri, hgood,
      fun s hs ↦ by
        obtain ⟨htm, hzs, hng⟩ := (hS_iff m s.1 s.2).mp hs; exact hnot s.1 htm s.2 hzs hng⟩))

/-- Membership, goodness, and telescoping distance bound for tree ancestors. -/
theorem treeAnc_mem_and_dist {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} (T : ScaleTree (k := k) x r J) :
    ∀ t j, j ≤ t → ∀ z ∈ T.A t,
      treeAnc T.par t j z ∈ T.A j ∧ (j < t → isGoodCenter k x r J j (treeAnc T.par t j z)) ∧
      ‖z - treeAnc T.par t j z‖ ≤ ∑ s ∈ Finset.Ico j t, reifenbergScale s := by
  intro t; induction t with
  | zero =>
    intro j hj z hz; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0
    rw [treeAnc_self]; exact ⟨hz, fun h ↦ by omega, by simp⟩
  | succ t ih =>
    intro j hj z hz; rcases hj.eq_or_lt with rfl | hlt
    · rw [treeAnc_self]; exact ⟨hz, fun h ↦ by omega, by simp⟩
    · have hjt : j ≤ t := Nat.lt_succ_iff.mp hlt
      rw [treeAnc_succ_of_le T.par hjt]
      obtain ⟨hpA, hpgood, hpdist, _⟩ := T.hpar_good t z hz
      obtain ⟨hmem, hgood, hdist⟩ := ih j hjt (T.par t z) hpA
      refine ⟨hmem, fun _ ↦ ?_, ?_⟩
      · rcases hjt.eq_or_lt with rfl | hjltt
        · rw [treeAnc_self]; exact hpgood
        · exact hgood hjltt
      · rw [show Finset.Ico j (t + 1) = insert t (Finset.Ico j t) by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        linarith only [norm_sub_le_norm_sub_add_norm_sub z (T.par t z)
          (treeAnc T.par t j (T.par t z)), hpdist, hdist]

/-- Every vertex of a `ScaleTree` has norm at most `4`. -/
theorem tree_norm_le_four {d k n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} (T : ScaleTree (k := k) x r J) (m : ℕ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ T.A m) : ‖z‖ ≤ 4 := by
  obtain ⟨h0, _, hdist⟩ := treeAnc_mem_and_dist T m 0 (Nat.zero_le m) z hz
  rw [T.hA0] at h0; rw [Finset.mem_singleton.mp h0, sub_zero] at hdist
  have hsum := sum_reifenbergScale_range_le 0 m; rw [reifenbergScale_zero] at hsum
  linarith only [hdist, hsum]

/-! ### Sub-Chain Packing Bounds -/

private noncomputable def subchain_of_tree {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → Euc d} {r : Fin n → ℝ} {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 ≤ r i)
    (T : ScaleTree (k := k) x r J) {j : ℕ} {u : Euc d}
    (huA : u ∈ T.A j) (hugood : isGoodCenter k x r J j u) :
    PaperLib.Analysis.Reifenberg.ReifenbergChain d k := by
  classical
  let α : ℝ := reifenbergScale j / 2
  have hα : 0 < α := by dsimp only [α]; have := reifenbergScale_pos j; positivity
  have hsc : ∀ m, reifenbergScale (j + m) = α * reifenbergScale m := reifenbergScale_add j
  let Φ : Euc d → Euc d := fun y ↦ α⁻¹ • (y - u)
  let Ψ : Euc d → Euc d := fun v ↦ u + α • v
  have hΨΦ : ∀ y, Ψ (Φ y) = y := fun y ↦ by
    dsimp only [Φ, Ψ]; rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; abel
  have hΦΨ : ∀ v, Φ (Ψ v) = v := fun v ↦ by
    dsimp only [Φ, Ψ]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hΦ_dist : ∀ y₁ y₂, ‖Φ y₁ - Φ y₂‖ = α⁻¹ * ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ norm_inv_smul_sub hα u y₁ y₂
  have hΨ_lt : ∀ m c v₁ v₂, ‖v₁ - v₂‖ < c * reifenbergScale m →
      ‖Ψ v₁ - Ψ v₂‖ < c * reifenbergScale (j + m) := fun m c v₁ v₂ h ↦ by
    rw [← hΦΨ v₁, ← hΦΨ v₂, hΦ_dist] at h; rw [hsc]
    have hm := mul_lt_mul_of_pos_left h hα
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul,
      show α * (c * reifenbergScale m) = c * (α * reifenbergScale m) by ring] at hm
  let Z : ℕ → Finset (Euc d) := fun m ↦
    (((T.A (j + m)).filter (fun z ↦ isGoodCenter k x r J (j + m) z)).filter
      (fun y ↦ treeAnc T.par (j + m) j y = u)).image Φ
  have hZ_mem : ∀ m v, v ∈ Z m → Ψ v ∈ T.A (j + m) ∧
      isGoodCenter k x r J (j + m) (Ψ v) ∧ treeAnc T.par (j + m) j (Ψ v) = u := by
    intro m v hv; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩; rw [hΨΦ]
    have hyG := Finset.mem_of_mem_filter _ hy
    exact ⟨Finset.mem_of_mem_filter _ hyG, (Finset.mem_filter.mp hyG).2,
      (Finset.mem_filter.mp hy).2⟩
  refine
    { hk := hkd, r₀ := 2, ρ := 1 / 64, z₀ := 0, Z := Z, p := fun m v ↦ Φ (T.p (j + m) (Ψ v)),
      w := fun m v ↦ T.w (j + m) (Ψ v), τ := fun m v ↦ treeTau k x r J (j + m) (Ψ v),
      ε := chainEpsMax d, baseOffset := 32, parentTol := 1 / 64000,
      sameRadius := 12, parentRadius := 6, coneRadius := 7,
      hr₀_pos := by norm_num, hρ_pos := by norm_num, hρ_le := by norm_num,
      hε_pos := chainEpsMax_pos d, hbase_nn := by norm_num, hpar_nn := by norm_num,
      hpar_le := by norm_num, hsame_ge := le_rfl, hparRad_ge := le_rfl, hconeRad_ge := le_rfl,
      hZ0 := ?_, hsep := ?_,
      hw := fun m v _ ↦ T.hw (j + m) (Ψ v), hp0 := ?_, hparent := ?_,
      hτ_nn := fun m v ↦ treeTau_nonneg k x r J (j + m) (Ψ v), hτ_le := ?_,
      hangle_same := fun m v₁ hv₁ v₂ _ hcl ↦
        (treeTau_same_tilt hk1 hkd hr (T.hw _ _) (T.hw _ _) (T.hmin _ _) (T.hmin _ _)
          (hZ_mem m v₁ hv₁).2.1.1 (hΨ_lt m 12 v₂ v₁ hcl)).1,
      hplane_same := fun m v₁ hv₁ v₂ _ hcl y hy ↦ by
        have haff := (treeTau_same_tilt hk1 hkd hr (T.hw _ _) (T.hw _ _) (T.hmin _ _) (T.hmin _ _)
          (hZ_mem m v₁ hv₁).2.1.1 (hΨ_lt m 12 v₂ v₁ hcl)).2 (Ψ y) (hΨ_lt m 6 y v₁ hy)
        rw [hsc] at haff
        rw [← hΦΨ y, affinePlaneProj_rescale, affinePlaneProj_rescale, hΦ_dist]
        have hm := mul_le_mul_of_nonneg_left haff (inv_pos.mpr hα).le
        have heq : α⁻¹ * (treeTau k x r J (j + m) (Ψ v₁) * (α * reifenbergScale m)) =
            treeTau k x r J (j + m) (Ψ v₁) * reifenbergScale m := by field_simp [hα.ne']
        change _ ≤ treeTau k x r J (j + m) (Ψ v₁) * reifenbergScale m
        linarith only [hm, heq],
      hangle_parent := fun m v hv v' _ hcl ↦ (treeTau_parent_tilt hk1 hkd hr (T.hw _ _) (T.hw _ _)
        (T.hmin _ _) (T.hmin _ _) (hZ_mem (m + 1) v hv).2.1.1 (hΨ_lt m 6 v v' hcl)).1,
      hplane_parent := fun m v hv v' _ hcl y hy ↦ by
        have hy' : ‖Ψ y - Ψ v‖ < 6 * reifenbergScale ((j + m) + 1) := by
          simpa only [Nat.add_assoc] using hΨ_lt (m + 1) 6 y v hy
        have haff := (treeTau_parent_tilt hk1 hkd hr (T.hw _ _) (T.hw _ _) (T.hmin _ _) (T.hmin _ _)
          (hZ_mem (m + 1) v hv).2.1.1 (hΨ_lt m 6 v v' hcl)).2 (Ψ y) hy'
        change ‖affinePlaneProj (T.p (j + (m + 1)) (Ψ v)) (T.w (j + (m + 1)) (Ψ v)) (Ψ y) -
          affinePlaneProj (T.p (j + m) (Ψ v')) (T.w (j + m) (Ψ v')) (Ψ y)‖ ≤
          treeTau k x r J (j + (m + 1)) (Ψ v) * reifenbergScale (j + (m + 1)) at haff
        rw [hsc] at haff
        rw [← hΦΨ y, affinePlaneProj_rescale, affinePlaneProj_rescale, hΦ_dist]
        have hm := mul_le_mul_of_nonneg_left haff (inv_pos.mpr hα).le
        change _ ≤ treeTau k x r J (j + (m + 1)) (Ψ v) * reifenbergScale (m + 1)
        linarith only [hm, show α⁻¹ * (treeTau k x r J (j + (m + 1)) (Ψ v) *
          (α * reifenbergScale (m + 1))) =
          treeTau k x r J (j + (m + 1)) (Ψ v) * reifenbergScale (m + 1) by field_simp [hα.ne']],
      hcone := ?_ }
  · ext v; simp only [Z, add_zero, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨y, ⟨_, ha⟩, he⟩ ↦ ?_,
      fun hv ↦ ⟨u, ⟨⟨huA, hugood⟩, treeAnc_self T.par j u⟩, by rw [hv]; simp [Φ]⟩⟩
    rw [treeAnc_self] at ha; subst ha; rw [← he]; simp [Φ]
  · intro m v₁ hv₁ v₂ hv₂ hne
    have hsep := T.hA_sep (j + m)
      (Ψ v₁) (hZ_mem m v₁ hv₁).1 (Ψ v₂) (hZ_mem m v₂ hv₂).1
      (fun h ↦ hne (by rw [← hΦΨ v₁, ← hΦΨ v₂, h]))
    rw [hsc] at hsep; rw [← hΦΨ v₁, ← hΦΨ v₂, hΦ_dist]
    have hm := mul_le_mul_of_nonneg_left hsep (inv_pos.mpr hα).le
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hm
  · simp only [add_zero, sub_zero, Ψ, smul_zero]
    have hp : ‖T.p j u - u‖ < 32 * α := by
      have h1 := T.hp_ball j u; rw [mem_ball, dist_eq_norm] at h1
      linarith only [h1, show 16 * reifenbergScale j = 32 * α by dsimp only [α]; ring]
    rw [show ‖Φ (T.p j u)‖ = α⁻¹ * ‖T.p j u - u‖ by
      dsimp only [Φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]]
    have hm := mul_le_mul_of_nonneg_left hp.le (inv_pos.mpr hα).le
    rwa [mul_comm 32 α, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hm
  · intro m v hv
    obtain ⟨hyA, _, hyanc⟩ := hZ_mem (m + 1) v hv
    obtain ⟨hpA, hpgood, hpdist, hpnorm⟩ := T.hpar_good (j + m) (Ψ v) hyA
    refine ⟨Φ (T.par (j + m) (Ψ v)), Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hpA, hpgood⟩, by
        rw [← treeAnc_succ_of_le T.par (Nat.le_add_right j m)]; exact hyanc⟩, rfl⟩, ?_, ?_⟩
    · rw [hsc] at hpdist
      have hd : ‖v - Φ (T.par (j + m) (Ψ v))‖ =
          α⁻¹ * ‖Ψ v - T.par (j + m) (Ψ v)‖ := by
        conv_lhs => enter [1, 1]; rw [← hΦΨ v]
        exact hΦ_dist _ _
      rw [hd]; have hm := mul_lt_mul_of_pos_left hpdist (inv_pos.mpr hα)
      rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hm
    · rw [hΨΦ]
      have hsub : v - Φ (T.p (j + m) (T.par (j + m) (Ψ v))) =
          α⁻¹ • (Ψ v - T.p (j + m) (T.par (j + m) (Ψ v))) := by
        conv_lhs => enter [1]; rw [← hΦΨ v]
        dsimp only [Φ]; rw [← smul_sub]; congr 1; abel
      rw [hsub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
      rw [hsc] at hpnorm
      have hm := mul_le_mul_of_nonneg_left hpnorm (inv_pos.mpr hα).le
      change _ ≤ (1 / 64000 : ℝ) * reifenbergScale m
      linarith only [hm, show α⁻¹ * ((1 / 64000 : ℝ) * (α * reifenbergScale m)) =
        (1 / 64000 : ℝ) * reifenbergScale m by field_simp [hα.ne']]
  · intro m v hv; obtain ⟨hyA, hygood, _⟩ := hZ_mem m v hv
    have hcs := treeTau_cone_sum_le hkd hr hygood.2 fun t ht ↦ by
      obtain ⟨_, _, hd⟩ := treeAnc_mem_and_dist T (j + m) t ht (Ψ v) hyA
      rw [norm_sub_rev]; linarith only [hd, sum_reifenbergScale_range_le t (j + m),
        reifenbergScale_pos t]
    have hle := (Finset.single_le_sum (f := fun t ↦ (treeTau k x r J t (treeAnc T.par (j + m) t
      (Ψ v))) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans hcs
    rw [treeAnc_self] at hle
    nlinarith only [hle, treeTau_nonneg k x r J (j + m) (Ψ v), chainEpsMax_pos d]
  · intro m vm hvm seq hseq; obtain ⟨hymA, hymgood, _⟩ := hZ_mem m vm hvm
    let seq' : ℕ → Euc d := fun t ↦
      if t < j then treeAnc T.par (j + m) t (Ψ vm) else Ψ (seq (t - j))
    have hcs := treeTau_cone_sum_le hkd hr hymgood.2 (seq := seq') fun t ht ↦ by
      by_cases hlt : t < j
      · simp only [seq', hlt, ↓reduceIte]
        obtain ⟨_, _, hd⟩ := treeAnc_mem_and_dist T (j + m) t ht (Ψ vm) hymA
        rw [norm_sub_rev]; linarith only [hd, sum_reifenbergScale_range_le t (j + m),
          reifenbergScale_pos t]
      · simp only [seq', hlt, ↓reduceIte]
        have h1 := hΨ_lt (t - j) 7 (seq (t - j)) vm (hseq (t - j) (by omega)).2
        rwa [show j + (t - j) = t by omega] at h1
    have heq : ∑ t ∈ Finset.range (m + 1), (treeTau k x r J (j + t) (Ψ (seq t))) ^ 2 =
        ∑ s ∈ Finset.Ico j (j + m + 1), (treeTau k x r J s (seq' s)) ^ 2 :=
      Finset.sum_bij (fun t _ ↦ j + t)
        (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ⟨s - j, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hs; omega),
          by rw [Finset.mem_Ico] at hs; omega⟩)
        (fun t _ ↦ by simp only [seq', show ¬ j + t < j by omega, ↓reduceIte,
          Nat.add_sub_cancel_left])
    rw [heq]; refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
      (fun _ _ _ ↦ sq_nonneg _)).trans hcs

/-- Packing bound for stopped descendants of a good tree vertex `(j, u)`. -/
theorem sum_stopped_pow_le {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 ≤ r i) (T : ScaleTree (k := k) x r J)
    {j : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (huA : u ∈ T.A j) (hugood : isGoodCenter k x r J j u)
    (F : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (hF : ∀ t, j < t → t ≤ T.M →
      ∀ z ∈ F t, z ∈ T.A t ∧ ¬ isGoodCenter k x r J t z) :
    ∑ t ∈ Finset.Icc (j + 1) T.M,
      ∑ _z ∈ (F t).filter (fun z ↦ treeAnc T.par t j z = u), (reifenbergScale t) ^ k ≤
      (204 : ℝ) ^ k * (reifenbergScale j) ^ k := by
  classical
  let D := subchain_of_tree hk1 hkd hr T huA hugood
  obtain ⟨f, hf_lip, hf_bd, hf_pull⟩ := PaperLib.Analysis.Reifenberg.exists_reifenberg_chain_map D
    (by dsimp only [D, subchain_of_tree]; exact le_rfl) (T.M - j)
  let α : ℝ := reifenbergScale j / 2
  have hα : 0 < α := by dsimp only [α]; have := reifenbergScale_pos j; positivity
  let P_idx := (Finset.Icc (j + 1) T.M).sigma
    (fun t ↦ (F t).filter (fun z ↦ treeAnc T.par t j z = u))
  have hpull_idx : ∀ idx ∈ P_idx, ∃ q : Euc k,
      ‖f q - α⁻¹ • (idx.2 - u)‖ ≤ (2 / 125 : ℝ) * reifenbergScale (idx.1 - j) := by
    intro ⟨t, z⟩ hidx
    simp only [P_idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hidx
    obtain ⟨⟨hjt, htM⟩, hzF, hzanc⟩ := hidx
    obtain ⟨hzA, _⟩ := hF t (by omega) htM z hzF
    let m := t - 1 - j; have hjm : j + m = t - 1 := by omega
    have htsucc : t = (t - 1) + 1 := by omega
    obtain ⟨hpA, hpgood, hpdist, hpnorm⟩ := T.hpar_good (t - 1) z (htsucc ▸ hzA)
    have hpanc : treeAnc T.par (t - 1) j (T.par (t - 1) z) = u := by
      have h1 := treeAnc_succ_of_le T.par (t := t - 1) (j := j) (by omega) z
      rw [← htsucc] at h1; exact h1.symm.trans hzanc
    have hv'_mem : α⁻¹ • (T.par (t - 1) z - u) ∈ D.Z m :=
      Finset.mem_image.mpr ⟨T.par (t - 1) z, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hjm.symm ▸ hpA, hjm.symm ▸ hpgood⟩,
          by simpa only [hjm] using hpanc⟩, rfl⟩
    have hback : u + α • (α⁻¹ • (T.par (t - 1) z - u)) = T.par (t - 1) z := by
      rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; abel
    have hsc : reifenbergScale (t - 1) = α * reifenbergScale m := by
      rw [← hjm, reifenbergScale_add]
    have hdist_v :
        ‖α⁻¹ • (z - u) - α⁻¹ • (T.par (t - 1) z - u)‖ < reifenbergScale m := by
      rw [norm_inv_smul_sub hα]; rw [hsc] at hpdist
      have hm := mul_lt_mul_of_pos_left hpdist (inv_pos.mpr hα)
      rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hm
    have hnorm_v : ‖normalProjCLM (D.w m (α⁻¹ • (T.par (t - 1) z - u)))
        (α⁻¹ • (z - u) - D.p m (α⁻¹ • (T.par (t - 1) z - u)))‖ ≤
        (1 / 64000 : ℝ) * reifenbergScale m := by
      change ‖normalProjCLM (T.w (j + m) (u + α • (α⁻¹ • (T.par (t - 1) z - u))))
        (α⁻¹ • (z - u) -
          α⁻¹ • (T.p (j + m) (u + α • (α⁻¹ • (T.par (t - 1) z - u))) - u))‖ ≤ _
      rw [hback, hjm, show α⁻¹ • (z - u) - α⁻¹ • (T.p (t - 1) (T.par (t - 1) z) - u) =
          α⁻¹ • (z - T.p (t - 1) (T.par (t - 1) z)) by rw [← smul_sub]; congr 1; abel,
        map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
      rw [hsc] at hpnorm
      have hm := mul_le_mul_of_nonneg_left hpnorm (inv_pos.mpr hα).le
      linarith only [hm, show α⁻¹ * ((1 / 64000 : ℝ) * (α * reifenbergScale m)) =
        (1 / 64000 : ℝ) * reifenbergScale m by field_simp [hα.ne']]
    obtain ⟨q, hq⟩ := hf_pull m (by omega) _ hv'_mem _ hdist_v hnorm_v
    refine ⟨q, ?_⟩
    have hce := chainEpsMax_le_inv d
    have hrm := reifenbergScale_pos m
    have hq' : ‖f q - α⁻¹ • (z - u)‖ ≤ (1 / 4000 : ℝ) * reifenbergScale m := by
      change ‖f q - α⁻¹ • (z - u)‖ ≤
        (1 / 64000 + 3 * chainEpsMax d) * reifenbergScale m at hq
      nlinarith only [hq, hce, hrm]
    exact hq'.trans (le_of_eq (by
      rw [show t - j = m + 1 by omega, reifenbergScale_succ]; ring))
  choose qOf hqOf using fun idx (h : idx ∈ P_idx) ↦ hpull_idx idx h
  let qMap : (Σ _ : ℕ, Euc d) → Euc k := fun idx ↦ if h : idx ∈ P_idx then qOf idx h else 0
  have hpack := sum_pow_le_of_disjoint_balls P_idx qMap
    (fun idx ↦ reifenbergScale (idx.1 - j) / 8) 0 51 (by norm_num)
    (fun idx _ ↦ by have := reifenbergScale_pos (idx.1 - j); positivity)
    (fun ⟨t, z⟩ hidx ↦ by
      have hq : ‖f (qMap ⟨t, z⟩) - α⁻¹ • (z - u)‖ ≤
          (2 / 125 : ℝ) * reifenbergScale (t - j) := by
        simp only [qMap, hidx, ↓reduceDIte]; exact hqOf ⟨t, z⟩ hidx
      simp only [P_idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hidx
      obtain ⟨_, _, hdist⟩ := treeAnc_mem_and_dist T t j (by omega) z
        (hF t (by omega) hidx.1.2 z hidx.2.1).1
      rw [hidx.2.2] at hdist
      have hv_norm : ‖α⁻¹ • (z - u)‖ ≤ 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
        have hm := mul_le_mul_of_nonneg_left (hdist.trans (sum_reifenbergScale_range_le j t))
          (inv_pos.mpr hα).le
        linarith only [hm, show α⁻¹ * ((64 / 63 : ℝ) * reifenbergScale j) = 128 / 63 by
          dsimp only [α]; field_simp [(reifenbergScale_pos j).ne']; ring]
      have hst_le : reifenbergScale (t - j) ≤ 2 := by
        rw [← reifenbergScale_zero]; exact reifenbergScale_le_of_le (Nat.zero_le _)
      have hq50 : ‖qMap ⟨t, z⟩‖ < 50 := by
        have hbd := hf_bd (qMap ⟨t, z⟩)
        dsimp only [D, subchain_of_tree] at hbd; rw [sub_zero] at hbd
        have htri := norm_add_le (f (qMap ⟨t, z⟩) - α⁻¹ • (z - u)) (α⁻¹ • (z - u))
        rw [sub_add_cancel] at htri; linarith only [hbd, htri, hq, hv_norm, hst_le]
      intro y hy; simp only [mem_ball, dist_eq_norm, sub_zero] at hy ⊢
      have htri := norm_add_le (y - qMap ⟨t, z⟩) (qMap ⟨t, z⟩); rw [sub_add_cancel] at htri
      linarith only [htri, hy, hq50, hst_le])
    (fun ⟨t₁, z₁⟩ h₁ ⟨t₂, z₂⟩ h₂ hne ↦ by
      refine Metric.ball_disjoint_ball ?_; simp only [dist_eq_norm]
      have hq₁ : ‖f (qMap ⟨t₁, z₁⟩) - α⁻¹ • (z₁ - u)‖ ≤
          (2 / 125 : ℝ) * reifenbergScale (t₁ - j) := by
        simp only [qMap, h₁, ↓reduceDIte]; exact hqOf ⟨t₁, z₁⟩ h₁
      have hq₂ : ‖f (qMap ⟨t₂, z₂⟩) - α⁻¹ • (z₂ - u)‖ ≤
          (2 / 125 : ℝ) * reifenbergScale (t₂ - j) := by
        simp only [qMap, h₂, ↓reduceDIte]; exact hqOf ⟨t₂, z₂⟩ h₂
      simp only [P_idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h₁ h₂
      obtain ⟨hz₁A, hz₁ng⟩ := hF t₁ (by omega) h₁.1.2 z₁ h₁.2.1
      obtain ⟨hz₂A, hz₂ng⟩ := hF t₂ (by omega) h₂.1.2 z₂ h₂.2.1
      have hsep_z : reifenbergScale t₁ / 2 + reifenbergScale t₂ / 2 ≤ ‖z₁ - z₂‖ := by
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · have hnot := T.hstop_avoid (t₂ - 1) z₂ (by rwa [Nat.sub_add_cancel (by omega)]) t₁
            (by omega) z₁ hz₁A hz₁ng
          rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hnot
          linarith only [hnot, reifenbergScale_le_of_le hlt.le, reifenbergScale_pos t₁]
        · linarith only [T.hA_sep t₁ z₁ hz₁A z₂ hz₂A (fun h ↦ hne (by subst h; rfl))]
        · have hnot := T.hstop_avoid (t₁ - 1) z₁ (by rwa [Nat.sub_add_cancel (by omega)]) t₂
            (by omega) z₂ hz₂A hz₂ng
          rw [mem_ball, dist_eq_norm, not_lt] at hnot
          linarith only [hnot, reifenbergScale_le_of_le hgt.le, reifenbergScale_pos t₂]
      have hsep_v : reifenbergScale (t₁ - j) / 2 + reifenbergScale (t₂ - j) / 2 ≤
          ‖α⁻¹ • (z₁ - u) - α⁻¹ • (z₂ - u)‖ := by
        rw [norm_inv_smul_sub hα]
        rw [show reifenbergScale t₁ = α * reifenbergScale (t₁ - j) by
            rw [← reifenbergScale_add]; congr 1; omega,
          show reifenbergScale t₂ = α * reifenbergScale (t₂ - j) by
            rw [← reifenbergScale_add]; congr 1; omega] at hsep_z
        have hm := mul_le_mul_of_nonneg_left hsep_z (inv_pos.mpr hα).le
        linarith only [hm, show α⁻¹ * (α * reifenbergScale (t₁ - j) / 2 +
          α * reifenbergScale (t₂ - j) / 2) =
          reifenbergScale (t₁ - j) / 2 + reifenbergScale (t₂ - j) / 2 by field_simp [hα.ne']]
      have htri1 := norm_sub_le_norm_sub_add_norm_sub
        (α⁻¹ • (z₁ - u)) (f (qMap ⟨t₁, z₁⟩)) (α⁻¹ • (z₂ - u))
      have htri2 := norm_sub_le_norm_sub_add_norm_sub
        (f (qMap ⟨t₁, z₁⟩)) (f (qMap ⟨t₂, z₂⟩)) (α⁻¹ • (z₂ - u))
      rw [norm_sub_rev (α⁻¹ • (z₁ - u)) (f (qMap ⟨t₁, z₁⟩))] at htri1
      have hlip := hf_lip (qMap ⟨t₁, z₁⟩) (qMap ⟨t₂, z₂⟩)
      linarith only [hsep_v, htri1, htri2, hq₁, hq₂, hlip,
        reifenbergScale_pos (t₁ - j), reifenbergScale_pos (t₂ - j)])
  have hsum_eq : ∑ t ∈ Finset.Icc (j + 1) T.M,
      ∑ _z ∈ (F t).filter (fun z ↦ treeAnc T.par t j z = u), (reifenbergScale t) ^ k =
      (4 * reifenbergScale j) ^ k * ∑ idx ∈ P_idx, (reifenbergScale (idx.1 - j) / 8) ^ k := by
    rw [Finset.sum_sigma', Finset.mul_sum]; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    rw [Finset.mem_sigma, Finset.mem_Icc] at hidx; rw [← mul_pow]; congr 1
    rw [show reifenbergScale idx.1 = α * reifenbergScale (idx.1 - j) by
      rw [← reifenbergScale_add]; congr 1; omega]
    dsimp only [α]; ring
  rw [hsum_eq]
  exact (mul_le_mul_of_nonneg_left hpack (by have := reifenbergScale_pos j; positivity)).trans
    (le_of_eq (by
      rw [← mul_pow, mul_comm (4 * reifenbergScale j) 51, ← mul_assoc, mul_pow]; norm_num))

/-- Packing bound for separated good-leaf balls attached to good centers of a `ScaleTree`. -/
theorem sum_good_leaves_pow_le {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {J : Finset (Fin n)} (hr : ∀ i ∈ J, 0 < r i) (T : ScaleTree (k := k) x r J)
    {G : Finset (Fin n)} (hGJ : G ⊆ J)
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    (hG : ∀ i ∈ G, ∃ m ≤ T.M, ∃ z ∈ T.A m, isGoodCenter k x r J m z ∧
      ‖x i - z‖ < reifenbergScale m ∧
      ‖normalProjCLM (T.w m z) (x i - T.p m z)‖ ≤ (1 / 64000 : ℝ) * reifenbergScale m ∧
      reifenbergScale (m + 1) < r i ∧ r i ≤ reifenbergScale m) :
    ∑ i ∈ G, r i ^ k ≤ (1020 : ℝ) ^ k := by
  classical
  have h0A : (0 : Euc d) ∈ T.A 0 := by rw [T.hA0]; exact Finset.mem_singleton_self 0
  let D := subchain_of_tree hk1 hkd (fun i hi ↦ (hr i hi).le) T h0A T.h0_good
  obtain ⟨f, hf_lip, hf_bd, hf_pull⟩ := PaperLib.Analysis.Reifenberg.exists_reifenberg_chain_map D
    (by dsimp only [D, subchain_of_tree]; exact le_rfl) T.M
  have hα1 : reifenbergScale 0 / 2 = 1 := by rw [reifenbergScale_zero]; norm_num
  have hpull : ∀ i ∈ G, ∃ q : Euc k,
      ‖f q - x i‖ ≤ (2 / 125 : ℝ) * r i ∧ ‖q‖ < 50 ∧ r i ≤ 2 := fun i hi ↦ by
    obtain ⟨m, hmM, z, hzA, hzgood, hdist, hnorm, hr_lo, hr_hi⟩ := hG i hi
    have hzanc : treeAnc T.par m 0 z = 0 := by
      have h0 := (treeAnc_mem_and_dist T m 0 (Nat.zero_le m) z hzA).1
      rw [T.hA0] at h0; exact Finset.mem_singleton.mp h0
    have hzZ : z ∈ D.Z m := Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by simpa only [zero_add] using hzA,
        by simpa only [zero_add] using hzgood⟩,
        by simpa only [zero_add] using hzanc⟩, by rw [hα1, inv_one, one_smul, sub_zero]⟩
    have hnormD : ‖normalProjCLM (D.w m z) (x i - D.p m z)‖ ≤
        (1 / 64000 : ℝ) * reifenbergScale m := by
      change ‖normalProjCLM (T.w (0 + m) (0 + (reifenbergScale 0 / 2) • z))
        (x i - (reifenbergScale 0 / 2)⁻¹ •
          (T.p (0 + m) (0 + (reifenbergScale 0 / 2) • z) - 0))‖ ≤ _
      simpa only [zero_add, hα1, inv_one, one_smul, sub_zero] using hnorm
    obtain ⟨q, hq⟩ := hf_pull m hmM z hzZ (x i) hdist hnormD
    have hce := chainEpsMax_le_inv d
    have hrm := reifenbergScale_pos m
    have hq' : ‖f q - x i‖ ≤ (1 / 4000 : ℝ) * reifenbergScale m := by
      change ‖f q - x i‖ ≤ (1 / 64000 + 3 * chainEpsMax d) * reifenbergScale m at hq
      nlinarith only [hq, hce, hrm]
    have hsm_le : reifenbergScale m ≤ 2 := by
      rw [← reifenbergScale_zero]; exact reifenbergScale_le_of_le (Nat.zero_le m)
    have hfq : ‖f q - x i‖ ≤ (2 / 125 : ℝ) * r i := by
      rw [show reifenbergScale m = 64 * reifenbergScale (m + 1) by rw [reifenbergScale_succ]; ring]
        at hq'
      linarith only [hq', hr_lo]
    have hq50 : ‖q‖ < 50 := by
      have hbd := hf_bd q
      dsimp only [D, subchain_of_tree] at hbd; rw [sub_zero] at hbd
      have hz4 := tree_norm_le_four T m hzA
      have h1 := norm_add_le (f q - x i) (x i); rw [sub_add_cancel] at h1
      have h2 := norm_add_le (x i - z) z; rw [sub_add_cancel] at h2
      linarith only [hbd, h1, h2, hq', hdist, hz4, hsm_le]
    exact ⟨q, hfq, hq50, hr_hi.trans hsm_le⟩
  choose qOf hqOf using fun i (h : i ∈ G) ↦ hpull i h
  let qMap : Fin n → Euc k := fun i ↦ if h : i ∈ G then qOf i h else 0
  have hpack := sum_pow_le_of_disjoint_balls G qMap (fun i ↦ r i / 20) 0 51 (by norm_num)
    (fun i hi ↦ by have := hr i (hGJ hi); positivity)
    (fun i hi y hy ↦ by
      obtain ⟨_, hq50, hri2⟩ := hqOf i hi
      simp only [qMap, hi, ↓reduceDIte, mem_ball, dist_eq_norm, sub_zero] at hy ⊢
      have htri := norm_add_le (y - qOf i hi) (qOf i hi); rw [sub_add_cancel] at htri
      linarith only [htri, hy, hq50, hri2])
    (fun i hi j hj hne ↦ by
      refine Metric.ball_disjoint_ball ?_; simp only [qMap, hi, hj, ↓reduceDIte, dist_eq_norm]
      obtain ⟨hqi, _, _⟩ := hqOf i hi; obtain ⟨hqj, _, _⟩ := hqOf j hj
      have h1 := norm_sub_le_norm_sub_add_norm_sub (x i) (f (qOf i hi)) (x j)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f (qOf i hi)) (f (qOf j hj)) (x j)
      rw [norm_sub_rev (x i) (f (qOf i hi))] at h1
      linarith only [hsep i hi j hj hne, h1, h2, hqi, hqj, hf_lip (qOf i hi) (qOf j hj),
        hr i (hGJ hi), hr j (hGJ hj)])
  have hsc : ∑ i ∈ G, r i ^ k = (20 : ℝ) ^ k * ∑ i ∈ G, (r i / 20) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_pow]; congr 1; ring
  rw [hsc]
  exact (mul_le_mul_of_nonneg_left hpack (by positivity)).trans
    (le_of_eq (by rw [← mul_pow]; norm_num))

end
