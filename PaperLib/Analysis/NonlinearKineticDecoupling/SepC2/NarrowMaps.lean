module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.NarrowGeometry

/-!
# Affine Frequency Maps for Narrow Hyperplane Decoupling

Provides the exact affine frequency equivalences, vertical remainder identities, shared
narrow-regime helpers, and Case 1 (`‖modelTail H‖ ≤ K ^ (-γ)`) narrow decoupling estimate used in
`NarrowHyperplane.lean`.

## Main declarations

- Telescoping and box-radius bounds: `MeasureTheory.prod_range_step_rpow`,
  `MeasureTheory.decouplingBound_of_box_radius`.
- Affine frequency equivalences and vertical remainders: `MeasureTheory.quadSliceCLE`,
  `MeasureTheory.quadSliceCLE_fst_castSucc`, `MeasureTheory.quadSliceCLE_fst_last`,
  `MeasureTheory.quadSlice_vertical_sub`, `MeasureTheory.orthQuadSliceCLE`,
  `MeasureTheory.orthQuadSliceCLE_fst_castSucc`, `MeasureTheory.orthQuadSliceCLE_fst_last`,
  `MeasureTheory.orthQuadSlice_vertical_sub`, `MeasureTheory.nullPlaneModelCLE`,
  `MeasureTheory.nullPlaneModelCLE_fst_zero`, `MeasureTheory.nullPlaneModelCLE_fst_succ`,
  `MeasureTheory.nullPlaneModelCLE_fst_last`, `MeasureTheory.nullPlaneModel_vertical_sub`.
- Shared narrow-regime helpers and Case 1: `MeasureTheory.decouplingBound_empty_of_one_lt`,
  `MeasureTheory.norm_sub_le_sqrt_mul`, `MeasureTheory.norm_modelTail_sub_capTail_le`,
  `MeasureTheory.narrow_diff_identity`, `MeasureTheory.liftTailVec`,
  `MeasureTheory.norm_liftTailVec`, `MeasureTheory.inner_liftTailVec`,
  `MeasureTheory.narrow_case1_small_v`.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Affine Frequency Equivalences and Shared Helpers -/

section AffineFrequencyMaps

/-- Telescoping product of power-law step factors `B * (r (j + 1) / r j) ^ (-e)`. -/
lemma prod_range_step_rpow (B e : ℝ) (r : ℕ → ℝ) :
    ∀ J : ℕ, (∀ j ≤ J, 0 < r j) →
      ∏ j ∈ Finset.range J, (B * (r (j + 1) / r j) ^ (-e)) =
        B ^ J * (r J / r 0) ^ (-e)
  | 0, hr => by
    have h0 : 0 < r 0 := hr 0 le_rfl
    simp [div_self h0.ne']
  | J + 1, hr => by
    rw [Finset.prod_range_succ, prod_range_step_rpow B e r J (fun j hj ↦ hr j (by omega)),
      pow_succ]
    have hr0 : 0 < r 0 := hr 0 (Nat.zero_le _)
    have hrJ : 0 < r J := hr J (Nat.le_succ _)
    have hrJ1 : 0 < r (J + 1) := hr (J + 1) le_rfl
    have hmul : (r J / r 0) ^ (-e) * (r (J + 1) / r J) ^ (-e) = (r (J + 1) / r 0) ^ (-e) := by
      rw [← Real.mul_rpow (div_pos hrJ hr0).le (div_pos hrJ1 hrJ).le]
      congr 1
      field_simp [hr0.ne', hrJ.ne']
    calc B ^ J * (r J / r 0) ^ (-e) * (B * (r (J + 1) / r J) ^ (-e))
        = (B ^ J * B) * ((r J / r 0) ^ (-e) * (r (J + 1) / r J) ^ (-e)) := by ring
      _ = B ^ J * B * (r (J + 1) / r 0) ^ (-e) := by rw [hmul]

/-- Trivial decoupling bound for any subset `S ⊆ 𝓣` contained in a box of radius `R` around
`c₀`. -/
lemma decouplingBound_of_box_radius {m d : ℕ} {r R p : ℝ}
    {𝓣 S : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsPartialCubeTiling m r 𝓣)
    (hS : S ⊆ 𝓣) (hR : 0 ≤ R) (hp1 : 1 ≤ p) (c₀ : EuclideanSpace ℝ (Fin m))
    (hbox : ∀ c ∈ S, ∀ i : Fin m, |c i - c₀ i| ≤ R)
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    HypersurfaceDecouplingBound S f p p ((2 * R / r + 1) ^ m) := by
  have hp_pos : 0 < p := by linarith
  have hcard : (S.card : ℝ) ≤ (2 * R / r + 1) ^ m := card_subset_box_le h𝓣 hS hR c₀ hbox
  have hbase_ge1 : (1 : ℝ) ≤ (2 * R / r + 1) ^ m :=
    one_le_pow₀ (by have : 0 ≤ 2 * R / r := div_nonneg (by linarith) h𝓣.1.le; linarith)
  have hexp_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1
    linarith
  have hexp_le1 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  refine hypersurfaceDecouplingBound_mono ?_ (hypersurfaceDecouplingBound_trivial S f hp1)
  calc (S.card : ℝ) ^ (1 - 1 / p)
      ≤ ((2 * R / r + 1) ^ m) ^ (1 - 1 / p) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp_nn
    _ ≤ ((2 * R / r + 1) ^ m) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
    _ = (2 * R / r + 1) ^ m := Real.rpow_one _

private lemma snoc_cons_zero {n : ℕ} (a : ℝ) (f : Fin n → ℝ) (z : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) a f) z 0 = a := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.cons_zero]

/-- **Case 1 frequency equivalence**: maps `ξ ∈ ℝ^{m + 4}` to
`((s⁻¹ ξ', s⁻²(ξ_last - g₀ ξ_0 - ⟪D x₀, ξ'⟫)), (ξ_0)) ∈ ℝ^{m + 3} × ℝ^1`. -/
noncomputable def quadSliceCLE {m : ℕ} (σ : Fin (m + 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (m + 2))) (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin (m + 4)) ≃L[ℝ] EuclideanSpace ℝ (Fin (((m + 1) + 2) + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        (splitEuclideanCLE ((m + 1) + 2) 1).symm
          (WithLp.toLp 2 (Fin.snoc
            (fun j : Fin (m + 2) ↦ s⁻¹ * modelTail ξ j)
            ((s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
              ⟪diagSignLM σ x₀, modelTail ξ⟫))),
           WithLp.toLp 2 (fun _ : Fin 1 ↦ ξ 0)),
      invFun := fun ζ ↦
        let p := splitEuclideanCLE ((m + 1) + 2) 1 ζ
        let t : ℝ := p.2 0
        let x' : EuclideanSpace ℝ (Fin (m + 2)) :=
          WithLp.toLp 2 fun j : Fin (m + 2) ↦ s * p.1 j.castSucc
        let z : ℝ := s ^ 2 * p.1 (Fin.last (m + 2)) + g₀ * t + ⟪diagSignLM σ x₀, x'⟫
        WithLp.toLp 2 (Fin.snoc (Fin.cons t fun j : Fin (m + 2) ↦ x' j) z),
      map_add' := fun ξ₁ ξ₂ ↦ by
        rw [← map_add]
        congr 1
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have ht : modelTail (ξ₁ + ξ₂) = modelTail ξ₁ + modelTail ξ₂ := by ext j; simp
            simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last, ht,
              inner_add_right]
            ring
          · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc,
              modelTail_apply]
            ring
        · ext i; simp
      map_smul' := fun r ξ ↦ by
        rw [← map_smul]
        congr 1
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have ht : modelTail (r • ξ) = r • modelTail ξ := by ext j; simp
            simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Fin.snoc_last, ht, inner_smul_right]
            ring
          · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Fin.snoc_castSucc, modelTail_apply]
            ring
        · ext i; simp
      left_inv := fun ξ ↦ by
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        have hx' : (WithLp.toLp 2 fun j : Fin (m + 2) ↦ s * (s⁻¹ * modelTail ξ j)) =
            modelTail ξ := by
          ext j; simp [← mul_assoc, mul_inv_cancel₀ hs]
        ext i
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, hx']
          field_simp [hs]; ring
        · refine Fin.cases ?_ (fun j ↦ ?_) a
          · simp
          · simp only [Fin.snoc_castSucc, Fin.cons_succ, modelTail_apply]
            rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      right_inv := fun ζ ↦ by
        apply (splitEuclideanCLE ((m + 1) + 2) 1).injective
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        let p := splitEuclideanCLE ((m + 1) + 2) 1 ζ
        have htail : modelTail (WithLp.toLp 2 (Fin.snoc
            (Fin.cons (p.2 0) fun j : Fin (m + 2) ↦ s * p.1 j.castSucc)
            (s ^ 2 * p.1 (Fin.last (m + 2)) + g₀ * p.2 0 +
              ⟪diagSignLM σ x₀, WithLp.toLp 2 fun j : Fin (m + 2) ↦ s * p.1 j.castSucc⟫))) =
            WithLp.toLp 2 fun j : Fin (m + 2) ↦ s * p.1 j.castSucc := by
          ext j; simp only [modelTail_apply, Fin.snoc_castSucc, Fin.cons_succ]
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last, snoc_cons_zero]
            rw [htail]; field_simp [hs]; ring
          · simp only [Fin.snoc_castSucc]
            rw [htail]; change s⁻¹ * (s * p.1 j.castSucc) = p.1 j.castSucc
            rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
        · ext i; fin_cases i
          simp only [snoc_cons_zero]; rfl }

/-- First-block horizontal coordinate `j.castSucc` of `quadSliceCLE`. -/
lemma quadSliceCLE_fst_castSucc {m : ℕ} (σ : Fin (m + 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (m + 2))) (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 4))) (j : Fin (m + 2)) :
    (splitEuclideanCLE ((m + 1) + 2) 1 (quadSliceCLE σ x₀ g₀ hs ξ)).1 j.castSucc =
      s⁻¹ * modelTail ξ j := by
  simp [quadSliceCLE]

/-- First-block vertical (last) coordinate of `quadSliceCLE`. -/
lemma quadSliceCLE_fst_last {m : ℕ} (σ : Fin (m + 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (m + 2))) (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    (splitEuclideanCLE ((m + 1) + 2) 1 (quadSliceCLE σ x₀ g₀ hs ξ)).1 (Fin.last (m + 2)) =
      (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 - ⟪diagSignLM σ x₀, modelTail ξ⟫) := by
  simp [quadSliceCLE]

/-- Exact vertical remainder for `quadSliceCLE` against `quadPhase σ`. -/
lemma quadSlice_vertical_sub {m : ℕ} (η : ℝ → ℝ) (σ : Fin (m + 2) → ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2))) (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    let b := (splitEuclideanCLE ((m + 1) + 2) 1).symm
      (WithLp.toLp 2 (Fin.snoc
        (fun j : Fin (m + 2) ↦ -s⁻¹ * x₀ j)
        ((s ^ 2)⁻¹ * (-η t₀ + g₀ * t₀ + (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (x₀ j) ^ 2))),
       0)
    let w := (splitEuclideanCLE ((m + 1) + 2) 1 (quadSliceCLE σ x₀ g₀ hs ξ + b)).1
    (∀ j : Fin (m + 2), hypersurfaceHorizProj w j = s⁻¹ * (modelTail ξ j - x₀ j)) ∧
    w (Fin.last (m + 2)) - quadPhase σ (hypersurfaceHorizProj w) =
      (s ^ 2)⁻¹ * ((ξ (Fin.last (m + 3)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
        (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀))) := by
  intro b w
  have hw_j : ∀ j : Fin (m + 2), hypersurfaceHorizProj w j = s⁻¹ * (modelTail ξ j - x₀ j) := by
    intro j
    simp only [w, b, hypersurfaceHorizProj_apply, map_add, ContinuousLinearEquiv.apply_symm_apply,
      Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, quadSliceCLE_fst_castSucc, Fin.snoc_castSucc]
    ring
  refine ⟨hw_j, ?_⟩
  have hw_last : w (Fin.last (m + 2)) =
      (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 - ⟪diagSignLM σ x₀, modelTail ξ⟫ -
        η t₀ + g₀ * t₀ + (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (x₀ j) ^ 2) := by
    simp only [w, b, map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add,
      WithLp.ofLp_add, Pi.add_apply, quadSliceCLE_fst_last, Fin.snoc_last]
    ring
  have hquad : quadPhase σ (hypersurfaceHorizProj w) =
      (s ^ 2)⁻¹ * ((1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j - x₀ j) ^ 2) := by
    rw [quadPhase_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_j j]; ring
  have hinner : ⟪diagSignLM σ x₀, modelTail ξ⟫ =
      ∑ j : Fin (m + 2), σ j * x₀ j * modelTail ξ j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, diagSignLM_apply]; ring
  have hqsum : (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (x₀ j) ^ 2 -
      ⟪diagSignLM σ x₀, modelTail ξ⟫ -
      (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j - x₀ j) ^ 2 =
      -(1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j) ^ 2 := by
    rw [hinner, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmp : modelPhase η σ (hypersurfaceHorizProj ξ) =
      η (ξ 0) + (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j) ^ 2 := by
    rw [modelPhase_apply]; rfl
  rw [hw_last, hquad, hmp]
  calc (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 - ⟪diagSignLM σ x₀, modelTail ξ⟫ -
          η t₀ + g₀ * t₀ + (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (x₀ j) ^ 2) -
        (s ^ 2)⁻¹ * ((1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j - x₀ j) ^ 2)
      = (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * (ξ 0 - t₀) - η t₀ +
          ((1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (x₀ j) ^ 2 - ⟪diagSignLM σ x₀, modelTail ξ⟫ -
            (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j - x₀ j) ^ 2)) := by ring
    _ = (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * (ξ 0 - t₀) - η t₀ +
          (-(1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j) ^ 2)) := by rw [hqsum]
    _ = (s ^ 2)⁻¹ * ((ξ (Fin.last (m + 3)) -
          (η (ξ 0) + (1 / 2 : ℝ) * ∑ j : Fin (m + 2), σ j * (modelTail ξ j) ^ 2)) +
          (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀))) := by ring

/-- **Case 2 frequency equivalence**: given an orthonormal basis `{b₁, e_0, ..., e_m}` of
`ℝ^{m + 2}`, weights `(s_eig, τ)`, center `x₀`, slope `g₀`, and nonzero scale `s`, maps
`ξ ∈ ℝ^{m + 4}` into `ℝ^{m + 2} × ℝ^2` with `s⁻¹ ⟪e_j, modelTail ξ⟫` and the `s⁻²`-rescaled
vertical shear on the first block and `(ξ 0, ⟪b₁, modelTail ξ⟫)` as the two flat coordinates. -/
noncomputable def orthQuadSliceCLE {m : ℕ}
    (b₁ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)))
    (hb₁ : ‖b₁‖ = 1) (he : Orthonormal ℝ e) (horth : ∀ j, ⟪b₁, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪b₁, x⟫ • b₁ + ∑ j : Fin (m + 1), ⟪e j, x⟫ • e j)
    (s_eig : ℝ) (τ : Fin (m + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin (m + 4)) ≃L[ℝ] EuclideanSpace ℝ (Fin ((m + 2) + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        (splitEuclideanCLE (m + 2) 2).symm
          (WithLp.toLp 2 (Fin.snoc
            (fun j : Fin (m + 1) ↦ s⁻¹ * ⟪e j, modelTail ξ⟫)
            ((s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
              s_eig * ⟪b₁, x₀⟫ * ⟪b₁, modelTail ξ⟫ -
              ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫))),
           WithLp.toLp 2 ![ξ 0, ⟪b₁, modelTail ξ⟫]),
      invFun := fun ζ ↦
        let p := splitEuclideanCLE (m + 2) 2 ζ
        let t : ℝ := p.2 0
        let a : ℝ := p.2 1
        let x' : EuclideanSpace ℝ (Fin (m + 2)) :=
          a • b₁ + ∑ j : Fin (m + 1), (s * p.1 j.castSucc) • e j
        let z : ℝ := s ^ 2 * p.1 (Fin.last (m + 1)) + g₀ * t +
          s_eig * ⟪b₁, x₀⟫ * a + ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * (s * p.1 j.castSucc)
        WithLp.toLp 2 (Fin.snoc (Fin.cons t fun i : Fin (m + 2) ↦ x' i) z),
      map_add' := fun ξ₁ ξ₂ ↦ by
        rw [← map_add]
        congr 1
        have ht : modelTail (ξ₁ + ξ₂) = modelTail ξ₁ + modelTail ξ₂ := by ext j; simp
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last, ht,
              inner_add_right]
            have hsum : ∑ j : Fin (m + 1),
                  τ j * ⟪e j, x₀⟫ * (⟪e j, modelTail ξ₁⟫ + ⟪e j, modelTail ξ₂⟫) =
                (∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ₁⟫) +
                (∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ₂⟫) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum]; ring
          · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc, ht,
              inner_add_right]
            ring
        · ext i; fin_cases i <;> simp [ht, inner_add_right]
      map_smul' := fun r ξ ↦ by
        rw [← map_smul]
        congr 1
        have ht : modelTail (r • ξ) = r • modelTail ξ := by ext j; simp
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Fin.snoc_last, ht, inner_smul_right]
            have hsum : ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * (r * ⟪e j, modelTail ξ⟫) =
                r * ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum]; ring
          · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Fin.snoc_castSucc, ht, inner_smul_right]
            ring
        · ext i; fin_cases i <;> simp [ht, inner_smul_right]
      left_inv := fun ξ ↦ by
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        have hx' : ⟪b₁, modelTail ξ⟫ • b₁ +
            ∑ j : Fin (m + 1), (s * (s⁻¹ * ⟪e j, modelTail ξ⟫)) • e j = modelTail ξ := by
          have h1 : ∀ j : Fin (m + 1), s * (s⁻¹ * ⟪e j, modelTail ξ⟫) = ⟪e j, modelTail ξ⟫ :=
            fun j ↦ by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
          simp_rw [h1]
          exact (hexp (modelTail ξ)).symm
        ext i
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsum : ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * (s * (s⁻¹ * ⟪e j, modelTail ξ⟫)) =
              ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc s, mul_inv_cancel₀ hs, one_mul]
          rw [hsum]; field_simp [hs]; ring
        · refine Fin.cases ?_ (fun j ↦ ?_) a
          · simp
          · simp only [Fin.snoc_castSucc, Fin.cons_succ, Matrix.cons_val_one]
            exact congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v j) hx'
      right_inv := fun ζ ↦ by
        apply (splitEuclideanCLE (m + 2) 2).injective
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        let p := splitEuclideanCLE (m + 2) 2 ζ
        let x' : EuclideanSpace ℝ (Fin (m + 2)) :=
          p.2 1 • b₁ + ∑ j : Fin (m + 1), (s * p.1 j.castSucc) • e j
        have htail : modelTail (WithLp.toLp 2 (Fin.snoc
            (Fin.cons (p.2 0) fun i : Fin (m + 2) ↦ x' i)
            (s ^ 2 * p.1 (Fin.last (m + 1)) + g₀ * p.2 0 + s_eig * ⟪b₁, x₀⟫ * p.2 1 +
              ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * (s * p.1 j.castSucc)))) = x' := by
          ext j; simp only [modelTail_apply, Fin.snoc_castSucc, Fin.cons_succ]
        have hb₁x' : ⟪b₁, x'⟫ = p.2 1 := by
          simp [x', inner_add_right, inner_smul_right, inner_sum, hb₁, horth]
        have hex' : ∀ j : Fin (m + 1), ⟪e j, x'⟫ = s * p.1 j.castSucc := fun j ↦ by
          simp only [x', inner_add_right, inner_smul_right, inner_sum, real_inner_comm b₁ (e j),
            horth j, mul_zero, zero_add]
          rw [Finset.sum_eq_single j]
          · rw [(orthonormal_iff_ite.mp he) j j]; simp
          · intro b _ hbj
            rw [(orthonormal_iff_ite.mp he) j b]; simp [hbj.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last, snoc_cons_zero]
            rw [htail, hb₁x']
            simp_rw [hex']
            field_simp [hs]; ring
          · simp only [Fin.snoc_castSucc]
            rw [htail, hex' j]; field_simp [hs]; rfl
        · ext i
          fin_cases i
          · simp only [snoc_cons_zero]; rfl
          · change ⟪b₁, modelTail _⟫ = p.2 1; rw [htail, hb₁x'] }

/-- First-block horizontal coordinate `j.castSucc` of `orthQuadSliceCLE`. -/
lemma orthQuadSliceCLE_fst_castSucc {m : ℕ}
    (b₁ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)))
    (hb₁ : ‖b₁‖ = 1) (he : Orthonormal ℝ e) (horth : ∀ j, ⟪b₁, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪b₁, x⟫ • b₁ + ∑ j : Fin (m + 1), ⟪e j, x⟫ • e j)
    (s_eig : ℝ) (τ : Fin (m + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 4))) (j : Fin (m + 1)) :
    (splitEuclideanCLE (m + 2) 2
      (orthQuadSliceCLE b₁ e hb₁ he horth hexp s_eig τ x₀ g₀ hs ξ)).1 j.castSucc =
      s⁻¹ * ⟪e j, modelTail ξ⟫ := by
  simp [orthQuadSliceCLE]

/-- First-block vertical (last) coordinate of `orthQuadSliceCLE`. -/
lemma orthQuadSliceCLE_fst_last {m : ℕ}
    (b₁ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)))
    (hb₁ : ‖b₁‖ = 1) (he : Orthonormal ℝ e) (horth : ∀ j, ⟪b₁, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪b₁, x⟫ • b₁ + ∑ j : Fin (m + 1), ⟪e j, x⟫ • e j)
    (s_eig : ℝ) (τ : Fin (m + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    (splitEuclideanCLE (m + 2) 2
      (orthQuadSliceCLE b₁ e hb₁ he horth hexp s_eig τ x₀ g₀ hs ξ)).1 (Fin.last (m + 1)) =
      (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
        s_eig * ⟪b₁, x₀⟫ * ⟪b₁, modelTail ξ⟫ -
        ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫) := by
  simp [orthQuadSliceCLE]

/-- Exact vertical remainder for `orthQuadSliceCLE` against `quadPhase τ`. -/
lemma orthQuadSlice_vertical_sub {m : ℕ} (η : ℝ → ℝ) (σ : Fin (m + 2) → ℝ)
    (b₁ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 2)))
    (hb₁ : ‖b₁‖ = 1) (he : Orthonormal ℝ e) (horth : ∀ j, ⟪b₁, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪b₁, x⟫ • b₁ + ∑ j : Fin (m + 1), ⟪e j, x⟫ • e j)
    (s_eig : ℝ) (τ : Fin (m + 1) → ℝ)
    (hquad : ∀ x, (1 / 2 : ℝ) * ∑ i : Fin (m + 2), σ i * (x i) ^ 2 =
      (1 / 2 : ℝ) * s_eig * ⟪b₁, x⟫ ^ 2 +
        (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, x⟫ ^ 2)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2))) (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    let b := (splitEuclideanCLE (m + 2) 2).symm
      (WithLp.toLp 2 (Fin.snoc
        (fun j : Fin (m + 1) ↦ -s⁻¹ * ⟪e j, x₀⟫)
        ((s ^ 2)⁻¹ * (-η t₀ + g₀ * t₀ + (1 / 2 : ℝ) * s_eig * ⟪b₁, x₀⟫ ^ 2 +
          (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ ^ 2))),
       0)
    let w := (splitEuclideanCLE (m + 2) 2
      (orthQuadSliceCLE b₁ e hb₁ he horth hexp s_eig τ x₀ g₀ hs ξ + b)).1
    (∀ j : Fin (m + 1), hypersurfaceHorizProj w j = s⁻¹ * ⟪e j, modelTail ξ - x₀⟫) ∧
    w (Fin.last (m + 1)) - quadPhase τ (hypersurfaceHorizProj w) =
      (s ^ 2)⁻¹ * ((ξ (Fin.last (m + 3)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
        (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀)) +
        (1 / 2 : ℝ) * s_eig * ⟪b₁, modelTail ξ - x₀⟫ ^ 2) := by
  intro b w
  have hw_j : ∀ j : Fin (m + 1), hypersurfaceHorizProj w j = s⁻¹ * ⟪e j, modelTail ξ - x₀⟫ := by
    intro j
    simp only [w, b, hypersurfaceHorizProj_apply, map_add, ContinuousLinearEquiv.apply_symm_apply,
      Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, orthQuadSliceCLE_fst_castSucc, Fin.snoc_castSucc,
      inner_sub_right]
    ring
  refine ⟨hw_j, ?_⟩
  have hw_last : w (Fin.last (m + 1)) =
      (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
        s_eig * ⟪b₁, x₀⟫ * ⟪b₁, modelTail ξ⟫ -
        ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
        η t₀ + g₀ * t₀ + (1 / 2 : ℝ) * s_eig * ⟪b₁, x₀⟫ ^ 2 +
        (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ ^ 2) := by
    simp only [w, b, map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add,
      WithLp.ofLp_add, Pi.add_apply, orthQuadSliceCLE_fst_last, Fin.snoc_last]
    ring
  have hq : quadPhase τ (hypersurfaceHorizProj w) =
      (s ^ 2)⁻¹ *
        ((1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2) := by
    rw [quadPhase_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_j j, inner_sub_right]; ring
  have hqsum : (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ ^ 2 -
      ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
      (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2 =
      -(1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, modelTail ξ⟫ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmp : modelPhase η σ (hypersurfaceHorizProj ξ) =
      η (ξ 0) + (1 / 2 : ℝ) * s_eig * ⟪b₁, modelTail ξ⟫ ^ 2 +
        (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, modelTail ξ⟫ ^ 2 := by
    have h1 := hquad (modelTail ξ)
    rw [modelPhase_apply]
    change η (ξ 0) + (1 / 2 : ℝ) * ∑ i : Fin (m + 2), σ i * (modelTail ξ i) ^ 2 = _
    linarith
  rw [hw_last, hq, hmp, inner_sub_right]
  calc (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
          s_eig * ⟪b₁, x₀⟫ * ⟪b₁, modelTail ξ⟫ -
          ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
          η t₀ + g₀ * t₀ + (1 / 2 : ℝ) * s_eig * ⟪b₁, x₀⟫ ^ 2 +
          (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ ^ 2) -
        (s ^ 2)⁻¹ * ((1 / 2 : ℝ) * ∑ j : Fin (m + 1),
          τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2)
      = (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * (ξ 0 - t₀) - η t₀ -
          s_eig * ⟪b₁, x₀⟫ * ⟪b₁, modelTail ξ⟫ + (1 / 2 : ℝ) * s_eig * ⟪b₁, x₀⟫ ^ 2 +
          ((1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ ^ 2 -
            ∑ j : Fin (m + 1), τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
            (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2)) := by
        ring
    _ = (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * (ξ 0 - t₀) - η t₀ -
          s_eig * ⟪b₁, x₀⟫ * ⟪b₁, modelTail ξ⟫ + (1 / 2 : ℝ) * s_eig * ⟪b₁, x₀⟫ ^ 2 +
          (-(1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, modelTail ξ⟫ ^ 2)) := by rw [hqsum]
    _ = (s ^ 2)⁻¹ * ((ξ (Fin.last (m + 3)) -
          (η (ξ 0) + (1 / 2 : ℝ) * s_eig * ⟪b₁, modelTail ξ⟫ ^ 2 +
            (1 / 2 : ℝ) * ∑ j : Fin (m + 1), τ j * ⟪e j, modelTail ξ⟫ ^ 2)) +
          (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀)) +
          (1 / 2 : ℝ) * s_eig * (⟪b₁, modelTail ξ⟫ - ⟪b₁, x₀⟫) ^ 2) := by ring

/-- **Case 3 frequency equivalence**: given an orthonormal basis `{n₁, n₂, e_0, ..., e_{m-1}}` of
`ℝ^{m + 2}`, weights `τ`, center `x₀`, slope `g₀`, and nonzero scale `s`, maps `ξ ∈ ℝ^{m + 4}`
into `ℝ^{m + 2} × ℝ^2` with `(s⁻¹ ξ 0, (s⁻¹ ⟪e_j, modelTail ξ⟫)_j)` and the `s⁻²`-rescaled
vertical shear on the first block and `(⟪n₁, modelTail ξ⟫, ⟪n₂, modelTail ξ⟫)` as the two flat
coordinates. -/
noncomputable def nullPlaneModelCLE {m : ℕ}
    (n₁ n₂ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin m → EuclideanSpace ℝ (Fin (m + 2)))
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₁₂ : ⟪n₁, n₂⟫ = 0)
    (he : Orthonormal ℝ e) (horth₁ : ∀ j, ⟪n₁, e j⟫ = 0) (horth₂ : ∀ j, ⟪n₂, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j)
    (τ : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin (m + 4)) ≃L[ℝ] EuclideanSpace ℝ (Fin ((m + 2) + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        (splitEuclideanCLE (m + 2) 2).symm
          (WithLp.toLp 2 (Fin.snoc
            (Fin.cons (s⁻¹ * ξ 0) fun j : Fin m ↦ s⁻¹ * ⟪e j, modelTail ξ⟫)
            ((s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
              ⟪n₂, x₀⟫ * ⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫ * ⟪n₂, modelTail ξ⟫ -
              ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫))),
           WithLp.toLp 2 ![⟪n₁, modelTail ξ⟫, ⟪n₂, modelTail ξ⟫]),
      invFun := fun ζ ↦
        let p := splitEuclideanCLE (m + 2) 2 ζ
        let t : ℝ := s * p.1 0
        let a₁ : ℝ := p.2 0
        let a₂ : ℝ := p.2 1
        let x' : EuclideanSpace ℝ (Fin (m + 2)) :=
          a₁ • n₁ + a₂ • n₂ + ∑ j : Fin m, (s * p.1 j.succ.castSucc) • e j
        let z : ℝ := s ^ 2 * p.1 (Fin.last (m + 1)) + g₀ * t +
          ⟪n₂, x₀⟫ * a₁ + ⟪n₁, x₀⟫ * a₂ +
          ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * (s * p.1 j.succ.castSucc)
        WithLp.toLp 2 (Fin.snoc (Fin.cons t fun i : Fin (m + 2) ↦ x' i) z),
      map_add' := fun ξ₁ ξ₂ ↦ by
        rw [← map_add]
        congr 1
        have ht : modelTail (ξ₁ + ξ₂) = modelTail ξ₁ + modelTail ξ₂ := by ext j; simp
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last, ht,
              inner_add_right]
            have hsum : ∑ j : Fin m,
                  τ j * ⟪e j, x₀⟫ * (⟪e j, modelTail ξ₁⟫ + ⟪e j, modelTail ξ₂⟫) =
                (∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ₁⟫) +
                (∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ₂⟫) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum]; ring
          · refine Fin.cases ?_ (fun j ↦ ?_) a
            · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc,
                Fin.cons_zero]
              ring
            · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc,
                Fin.cons_succ, ht, inner_add_right]
              ring
        · ext i; fin_cases i <;> simp [ht, inner_add_right]
      map_smul' := fun r ξ ↦ by
        rw [← map_smul]
        congr 1
        have ht : modelTail (r • ξ) = r • modelTail ξ := by ext j; simp
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Fin.snoc_last, ht, inner_smul_right]
            have hsum : ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * (r * ⟪e j, modelTail ξ⟫) =
                r * ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum]; ring
          · refine Fin.cases ?_ (fun j ↦ ?_) a
            · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Fin.snoc_castSucc, Fin.cons_zero]
              ring
            · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Fin.snoc_castSucc, Fin.cons_succ, ht, inner_smul_right]
              ring
        · ext i; fin_cases i <;> simp [ht, inner_smul_right]
      left_inv := fun ξ ↦ by
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        have hx' : ⟪n₁, modelTail ξ⟫ • n₁ + ⟪n₂, modelTail ξ⟫ • n₂ +
            ∑ j : Fin m, (s * (s⁻¹ * ⟪e j, modelTail ξ⟫)) • e j = modelTail ξ := by
          have h1 : ∀ j : Fin m, s * (s⁻¹ * ⟪e j, modelTail ξ⟫) = ⟪e j, modelTail ξ⟫ :=
            fun j ↦ by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
          simp_rw [h1]
          exact (hexp (modelTail ξ)).symm
        ext i
        refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_succ, Matrix.cons_val_zero,
            Matrix.cons_val_one, snoc_cons_zero]
          have hsum : ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * (s * (s⁻¹ * ⟪e j, modelTail ξ⟫)) =
              ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc s, mul_inv_cancel₀ hs, one_mul]
          rw [hsum]; field_simp [hs]; ring
        · refine Fin.cases ?_ (fun j ↦ ?_) a
          · simp only [Fin.snoc_castSucc, snoc_cons_zero, Fin.castSucc_zero]
            field_simp [hs]
          · simp only [Fin.snoc_castSucc, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v j) hx'
      right_inv := fun ζ ↦ by
        apply (splitEuclideanCLE (m + 2) 2).injective
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        let p := splitEuclideanCLE (m + 2) 2 ζ
        let x' : EuclideanSpace ℝ (Fin (m + 2)) :=
          p.2 0 • n₁ + p.2 1 • n₂ + ∑ j : Fin m, (s * p.1 j.succ.castSucc) • e j
        have htail : modelTail (WithLp.toLp 2 (Fin.snoc
            (Fin.cons (s * p.1 0) fun i : Fin (m + 2) ↦ x' i)
            (s ^ 2 * p.1 (Fin.last (m + 1)) + g₀ * (s * p.1 0) +
              ⟪n₂, x₀⟫ * p.2 0 + ⟪n₁, x₀⟫ * p.2 1 +
              ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * (s * p.1 j.succ.castSucc)))) = x' := by
          ext j; simp only [modelTail_apply, Fin.snoc_castSucc, Fin.cons_succ]
        have hn₁x' : ⟪n₁, x'⟫ = p.2 0 := by
          simp [x', inner_add_right, inner_smul_right, inner_sum, hn₁, hn₁₂, horth₁]
        have hn₂x' : ⟪n₂, x'⟫ = p.2 1 := by
          simp [x', inner_add_right, inner_smul_right, inner_sum, hn₂, real_inner_comm n₁ n₂,
            hn₁₂, horth₂]
        have hex' : ∀ j : Fin m, ⟪e j, x'⟫ = s * p.1 j.succ.castSucc := fun j ↦ by
          simp only [x', inner_add_right, inner_smul_right, inner_sum,
            real_inner_comm n₁ (e j), real_inner_comm n₂ (e j), horth₁ j, horth₂ j,
            mul_zero, zero_add]
          rw [Finset.sum_eq_single j]
          · rw [(orthonormal_iff_ite.mp he) j j]; simp
          · intro b _ hbj
            rw [(orthonormal_iff_ite.mp he) j b]; simp [hbj.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        refine Prod.ext ?_ ?_
        · ext i
          refine Fin.lastCases ?_ (fun a ↦ ?_) i
          · simp only [Fin.snoc_last, snoc_cons_zero]
            rw [htail, hn₁x', hn₂x']
            simp_rw [hex']
            field_simp [hs]; ring
          · refine Fin.cases ?_ (fun j ↦ ?_) a
            · simp only [Fin.snoc_castSucc, Fin.cons_zero, snoc_cons_zero]
              rw [Fin.castSucc_zero]; field_simp [hs]
            · simp only [Fin.snoc_castSucc, Fin.cons_succ]
              rw [htail, hex' j]; field_simp [hs]; rfl
        · ext i
          fin_cases i
          · change ⟪n₁, modelTail _⟫ = p.2 0; rw [htail, hn₁x']
          · change ⟪n₂, modelTail _⟫ = p.2 1; rw [htail, hn₂x'] }

/-- First-block initial coordinate `(0 : Fin (m + 1)).castSucc` of `nullPlaneModelCLE`. -/
lemma nullPlaneModelCLE_fst_zero {m : ℕ}
    (n₁ n₂ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin m → EuclideanSpace ℝ (Fin (m + 2)))
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₁₂ : ⟪n₁, n₂⟫ = 0)
    (he : Orthonormal ℝ e) (horth₁ : ∀ j, ⟪n₁, e j⟫ = 0) (horth₂ : ∀ j, ⟪n₂, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j)
    (τ : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    (splitEuclideanCLE (m + 2) 2
      (nullPlaneModelCLE n₁ n₂ e hn₁ hn₂ hn₁₂ he horth₁ horth₂ hexp τ x₀ g₀ hs ξ)).1
        (0 : Fin (m + 1)).castSucc = s⁻¹ * ξ 0 := by
  simp [nullPlaneModelCLE]

/-- First-block tail coordinate `j.succ.castSucc` of `nullPlaneModelCLE`. -/
lemma nullPlaneModelCLE_fst_succ {m : ℕ}
    (n₁ n₂ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin m → EuclideanSpace ℝ (Fin (m + 2)))
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₁₂ : ⟪n₁, n₂⟫ = 0)
    (he : Orthonormal ℝ e) (horth₁ : ∀ j, ⟪n₁, e j⟫ = 0) (horth₂ : ∀ j, ⟪n₂, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j)
    (τ : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 4))) (j : Fin m) :
    (splitEuclideanCLE (m + 2) 2
      (nullPlaneModelCLE n₁ n₂ e hn₁ hn₂ hn₁₂ he horth₁ horth₂ hexp τ x₀ g₀ hs ξ)).1
        j.succ.castSucc = s⁻¹ * ⟪e j, modelTail ξ⟫ := by
  dsimp only [nullPlaneModelCLE]
  change (splitEuclideanCLE (m + 2) 2 ((splitEuclideanCLE (m + 2) 2).symm _)).1 j.succ.castSucc = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) _ _) _ j.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

/-- First-block vertical (last) coordinate of `nullPlaneModelCLE`. -/
lemma nullPlaneModelCLE_fst_last {m : ℕ}
    (n₁ n₂ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin m → EuclideanSpace ℝ (Fin (m + 2)))
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₁₂ : ⟪n₁, n₂⟫ = 0)
    (he : Orthonormal ℝ e) (horth₁ : ∀ j, ⟪n₁, e j⟫ = 0) (horth₂ : ∀ j, ⟪n₂, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j)
    (τ : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2)))
    (g₀ : ℝ) {s : ℝ} (hs : s ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    (splitEuclideanCLE (m + 2) 2
      (nullPlaneModelCLE n₁ n₂ e hn₁ hn₂ hn₁₂ he horth₁ horth₂ hexp τ x₀ g₀ hs ξ)).1
        (Fin.last (m + 1)) =
      (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
        ⟪n₂, x₀⟫ * ⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫ * ⟪n₂, modelTail ξ⟫ -
        ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫) := by
  simp [nullPlaneModelCLE]

/-- Exact vertical remainder for `nullPlaneModelCLE` against
`modelPhase (parabolicRescaleCurve η t₀ s) τ` — with ZERO `η` Taylor error. -/
lemma nullPlaneModel_vertical_sub {m : ℕ} (η : ℝ → ℝ) (σ : Fin (m + 2) → ℝ)
    (n₁ n₂ : EuclideanSpace ℝ (Fin (m + 2))) (e : Fin m → EuclideanSpace ℝ (Fin (m + 2)))
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₁₂ : ⟪n₁, n₂⟫ = 0)
    (he : Orthonormal ℝ e) (horth₁ : ∀ j, ⟪n₁, e j⟫ = 0) (horth₂ : ∀ j, ⟪n₂, e j⟫ = 0)
    (hexp : ∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j)
    (τ : Fin m → ℝ)
    (hquad : ∀ x, (1 / 2 : ℝ) * ∑ i : Fin (m + 2), σ i * (x i) ^ 2 =
      ⟪n₁, x⟫ * ⟪n₂, x⟫ + (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x⟫ ^ 2)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin (m + 2))) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 4))) :
    let g₀ := deriv η t₀
    let b := (splitEuclideanCLE (m + 2) 2).symm
      (WithLp.toLp 2 (Fin.snoc
        (Fin.cons (-s⁻¹ * t₀) fun j : Fin m ↦ -s⁻¹ * ⟪e j, x₀⟫)
        ((s ^ 2)⁻¹ * (-η t₀ + g₀ * t₀ + ⟪n₁, x₀⟫ * ⟪n₂, x₀⟫ +
          (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x₀⟫ ^ 2))),
       0)
    let w := (splitEuclideanCLE (m + 2) 2
      (nullPlaneModelCLE n₁ n₂ e hn₁ hn₂ hn₁₂ he horth₁ horth₂ hexp τ x₀ g₀ hs ξ + b)).1
    hypersurfaceHorizProj w 0 = s⁻¹ * (ξ 0 - t₀) ∧
    (∀ j : Fin m, hypersurfaceHorizProj w j.succ = s⁻¹ * ⟪e j, modelTail ξ - x₀⟫) ∧
    w (Fin.last (m + 1)) -
        modelPhase (parabolicRescaleCurve η t₀ s) τ (hypersurfaceHorizProj w) =
      (s ^ 2)⁻¹ * ((ξ (Fin.last (m + 3)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
        ⟪n₁, modelTail ξ - x₀⟫ * ⟪n₂, modelTail ξ - x₀⟫) := by
  intro g₀ b w
  have hw0 : hypersurfaceHorizProj w 0 = s⁻¹ * (ξ 0 - t₀) := by
    simp only [w, b, hypersurfaceHorizProj_apply, map_add, ContinuousLinearEquiv.apply_symm_apply,
      Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, nullPlaneModelCLE_fst_zero, Fin.snoc_castSucc,
      Fin.cons_zero]
    ring
  have hwj : ∀ j : Fin m, hypersurfaceHorizProj w j.succ = s⁻¹ * ⟪e j, modelTail ξ - x₀⟫ := by
    intro j
    simp only [w, b, hypersurfaceHorizProj_apply, map_add, ContinuousLinearEquiv.apply_symm_apply,
      Prod.fst_add, WithLp.ofLp_add, Pi.add_apply, nullPlaneModelCLE_fst_succ, Fin.snoc_castSucc,
      Fin.cons_succ, inner_sub_right]
    ring
  refine ⟨hw0, hwj, ?_⟩
  have hw_last : w (Fin.last (m + 1)) =
      (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
        ⟪n₂, x₀⟫ * ⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫ * ⟪n₂, modelTail ξ⟫ -
        ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
        η t₀ + g₀ * t₀ + ⟪n₁, x₀⟫ * ⟪n₂, x₀⟫ +
        (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x₀⟫ ^ 2) := by
    simp only [w, b, map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add,
      WithLp.ofLp_add, Pi.add_apply, nullPlaneModelCLE_fst_last, Fin.snoc_last]
    ring
  have hresc : parabolicRescaleCurve η t₀ s (hypersurfaceHorizProj w 0) =
      (s ^ 2)⁻¹ * (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀)) := by
    rw [hw0]
    have hmul : s * (s⁻¹ * (ξ 0 - t₀)) = ξ 0 - t₀ := by field_simp [hs]
    have hadd : t₀ + s * (s⁻¹ * (ξ 0 - t₀)) = ξ 0 := by rw [hmul]; ring
    change (η (t₀ + s * (s⁻¹ * (ξ 0 - t₀))) - η t₀ - deriv η t₀ * (s * (s⁻¹ * (ξ 0 - t₀)))) /
      s ^ 2 = _
    rw [hadd, hmul, div_eq_inv_mul]
  have hphase_w : modelPhase (parabolicRescaleCurve η t₀ s) τ (hypersurfaceHorizProj w) =
      (s ^ 2)⁻¹ * (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀) +
        (1 / 2 : ℝ) * ∑ j : Fin m, τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2) := by
    rw [modelPhase_apply, hresc, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hwj j, inner_sub_right]; ring
  have hqsum : (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x₀⟫ ^ 2 -
      ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
      (1 / 2 : ℝ) * ∑ j : Fin m, τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2 =
      -(1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, modelTail ξ⟫ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmp : modelPhase η σ (hypersurfaceHorizProj ξ) =
      η (ξ 0) + ⟪n₁, modelTail ξ⟫ * ⟪n₂, modelTail ξ⟫ +
        (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, modelTail ξ⟫ ^ 2 := by
    have h1 := hquad (modelTail ξ)
    rw [modelPhase_apply]
    change η (ξ 0) + (1 / 2 : ℝ) * ∑ i : Fin (m + 2), σ i * (modelTail ξ i) ^ 2 = _
    linarith
  rw [hw_last, hphase_w, hmp, inner_sub_right, inner_sub_right]
  calc (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - g₀ * ξ 0 -
          ⟪n₂, x₀⟫ * ⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫ * ⟪n₂, modelTail ξ⟫ -
          ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
          η t₀ + g₀ * t₀ + ⟪n₁, x₀⟫ * ⟪n₂, x₀⟫ +
          (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x₀⟫ ^ 2) -
        (s ^ 2)⁻¹ * (η (ξ 0) - η t₀ - g₀ * (ξ 0 - t₀) +
          (1 / 2 : ℝ) * ∑ j : Fin m, τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2)
      = (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - η (ξ 0) -
          ⟪n₂, x₀⟫ * ⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫ * ⟪n₂, modelTail ξ⟫ +
          ⟪n₁, x₀⟫ * ⟪n₂, x₀⟫ +
          ((1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x₀⟫ ^ 2 -
            ∑ j : Fin m, τ j * ⟪e j, x₀⟫ * ⟪e j, modelTail ξ⟫ -
            (1 / 2 : ℝ) * ∑ j : Fin m, τ j * (⟪e j, modelTail ξ⟫ - ⟪e j, x₀⟫) ^ 2)) := by ring
    _ = (s ^ 2)⁻¹ * (ξ (Fin.last (m + 3)) - η (ξ 0) -
          ⟪n₂, x₀⟫ * ⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫ * ⟪n₂, modelTail ξ⟫ +
          ⟪n₁, x₀⟫ * ⟪n₂, x₀⟫ +
          (-(1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, modelTail ξ⟫ ^ 2)) := by rw [hqsum]
    _ = (s ^ 2)⁻¹ * ((ξ (Fin.last (m + 3)) -
          (η (ξ 0) + ⟪n₁, modelTail ξ⟫ * ⟪n₂, modelTail ξ⟫ +
            (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, modelTail ξ⟫ ^ 2)) +
          (⟪n₁, modelTail ξ⟫ - ⟪n₁, x₀⟫) * (⟪n₂, modelTail ξ⟫ - ⟪n₂, x₀⟫)) := by ring

end AffineFrequencyMaps

/-! ### Section 2: Shared Helpers for Narrow Regimes -/

section NarrowHelpers

/-- Trivial decoupling bound on the empty finset for any `p > 1` and non-negative `C`. -/
lemma decouplingBound_empty_of_one_lt {ι : Type*} {d : ℕ} {p C : ℝ} (hp1 : 1 < p) (hC : 0 ≤ C)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    HypersurfaceDecouplingBound (∅ : Finset ι) f p p C := by
  have hp_pos : 0 < p := by linarith
  refine hypersurfaceDecouplingBound_mono ?_ (hypersurfaceDecouplingBound_trivial ∅ f hp1.le)
  simp only [Finset.card_empty, Nat.cast_zero]
  have hne : 1 - 1 / p ≠ 0 := by
    have : 1 / p < 1 := (div_lt_one hp_pos).mpr hp1
    linarith
  rw [Real.zero_rpow hne]; exact hC

/-- Euclidean norm bound on `x - y ∈ ℝ^d` from coordinatewise `|x i - y i| ≤ s`. -/
lemma norm_sub_le_sqrt_mul {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (x y : EuclideanSpace ℝ (Fin d)) (h : ∀ i : Fin d, |x i - y i| ≤ s) :
    ‖x - y‖ ≤ Real.sqrt (d : ℝ) * s := by
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
        ≤ ∑ _ : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = (d : ℝ) * s ^ 2 := by simp
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

/-- Tail-norm bound for a point `ξ` in the frequency cube of cap `c` at side `A * K⁻¹`. -/
lemma norm_modelTail_sub_capTail_le {k : ℕ} {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    {c : EuclideanSpace ℝ (Fin (k + 1))} {ξ : EuclideanSpace ℝ (Fin (k + 2))}
    (hξ : hypersurfaceHorizProj ξ ∈ hypersurfaceCube c (A * K⁻¹)) :
    ‖modelTail ξ - capTail c‖ ≤ Real.sqrt (k : ℝ) * (A * K⁻¹ / 2) := by
  refine norm_sub_le_sqrt_mul (by positivity) (modelTail ξ) (capTail c) fun j ↦ ?_
  simpa using mem_hypersurfaceCube_iff.mp hξ j.succ

/-- Difference of narrow hyperplane relations for two caps `c₁, c₂`. -/
lemma narrow_diff_identity {k : ℕ} {η : ℝ → ℝ} {σ : Fin k → ℝ}
    {H : EuclideanSpace ℝ (Fin (k + 2))} {c₁ c₂ : EuclideanSpace ℝ (Fin (k + 1))}
    {B : ℝ}
    (h1 : |H 0 * deriv η (c₁ 0) + ⟪diagSignLM σ (modelTail H), capTail c₁⟫ -
      H (Fin.last (k + 1))| ≤ B)
    (h2 : |H 0 * deriv η (c₂ 0) + ⟪diagSignLM σ (modelTail H), capTail c₂⟫ -
      H (Fin.last (k + 1))| ≤ B) :
    |H 0 * (deriv η (c₁ 0) - deriv η (c₂ 0)) +
      ⟪diagSignLM σ (modelTail H), capTail c₁ - capTail c₂⟫| ≤ 2 * B := by
  rw [inner_sub_right]
  calc |H 0 * (deriv η (c₁ 0) - deriv η (c₂ 0)) +
          (⟪diagSignLM σ (modelTail H), capTail c₁⟫ -
            ⟪diagSignLM σ (modelTail H), capTail c₂⟫)|
      = |(H 0 * deriv η (c₁ 0) + ⟪diagSignLM σ (modelTail H), capTail c₁⟫ -
            H (Fin.last (k + 1))) -
          (H 0 * deriv η (c₂ 0) + ⟪diagSignLM σ (modelTail H), capTail c₂⟫ -
            H (Fin.last (k + 1)))| := by congr 1; ring
    _ ≤ |H 0 * deriv η (c₁ 0) + ⟪diagSignLM σ (modelTail H), capTail c₁⟫ -
            H (Fin.last (k + 1))| +
          |H 0 * deriv η (c₂ 0) + ⟪diagSignLM σ (modelTail H), capTail c₂⟫ -
            H (Fin.last (k + 1))| := abs_sub _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

/-- Lifts a vector `u ∈ ℝ^k` to the tail coordinates of `ℝ^{k + 2}` (zero at `0` and `last`). -/
noncomputable def liftTailVec {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 (Fin.snoc (Fin.cons 0 fun j : Fin k ↦ u j) 0)

/-- `liftTailVec` preserves the Euclidean norm. -/
@[simp]
lemma norm_liftTailVec {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ‖liftTailVec u‖ = ‖u‖ := by
  have hsq : ‖liftTailVec u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [liftTailVec, Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero, zero_add]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Inner product of `ξ ∈ ℝ^{k + 2}` with `liftTailVec u` equals `⟪u, modelTail ξ⟫`. -/
@[simp]
lemma inner_liftTailVec {k : ℕ} (ξ : EuclideanSpace ℝ (Fin (k + 2)))
    (u : EuclideanSpace ℝ (Fin k)) :
    ⟪ξ, liftTailVec u⟫ = ⟪u, modelTail ξ⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [liftTailVec, Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ,
    RCLike.inner_apply, conj_trivial, zero_mul, add_zero, zero_add, modelTail_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end NarrowHelpers

/-! ### Section 3: Case 1 (`‖modelTail H‖ ≤ K ^ (-γ)`) -/

section NarrowCaseOne

/-- Helper for Case 1: if `‖modelTail H‖ ≤ K^(-γ) < α₀` and `4 C₁ < K`, then `|H 0| ≥ α₀` and
tail proximity `|capTail c i - capTail c₀ i| ≤ s` forces `|c 0 - c₀ 0|` to be small. -/
private lemma narrow_case1_dt_bound {m : ℕ} {M c_eta K γ C₁ α₀ : ℝ}
    (hK_pos : 0 < K) (hc_eta : 0 < c_eta) (hα₀_pos : 0 < α₀)
    (hα₀_def : α₀ = 1 / (4 * (2 * M + 2 * Real.sqrt (m + 2 : ℝ) + 1)))
    (hα₀_le : α₀ ≤ 1 / 4) (hK_gt_C₁ : 4 * C₁ < K) (hKγ_lt_α₀ : K ^ (-γ) < α₀)
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta)
    {σ : Fin (m + 2) → ℝ} (hσ : IsSignTuple σ)
    {H : EuclideanSpace ℝ (Fin (m + 4))} (hH : ‖H‖ = 1) (hv_small : ‖modelTail H‖ ≤ K ^ (-γ))
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 3)))} (h𝓣 : IsPartialCubeTiling (m + 3) K⁻¹ 𝓣)
    (hnar1 : ∀ c ∈ 𝓣,
      |H 0 * deriv η (c 0) + ⟪diagSignLM σ (modelTail H), capTail c⟫ -
        H (Fin.last (m + 3))| ≤ C₁ * K⁻¹)
    {c c₀ : EuclideanSpace ℝ (Fin (m + 3))} (hc : c ∈ 𝓣) (hc₀ : c₀ ∈ 𝓣)
    {s : ℝ} (hs : 0 ≤ s) (htail : ∀ i : Fin (m + 2), |capTail c i - capTail c₀ i| ≤ s) :
    |c 0 - c₀ 0| ≤
      (2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s) / (α₀ * c_eta) := by
  have hH0_ge : α₀ ≤ |H 0| := by
    by_contra hlt
    push Not at hlt
    have hnorm := norm_sq_decomp_head_tail_last H
    rw [hH, one_pow] at hnorm
    have hH0_sq : (H 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlt.le.trans hα₀_le) 2
    have hv_sq : ‖modelTail H‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hv_small.trans hKγ_lt_α₀.le).trans hα₀_le) 2
    have hw_gt : (1 / 2 : ℝ) < |H (Fin.last (m + 3))| := by
      have hw_sq : (1 / 2 : ℝ) ^ 2 < |H (Fin.last (m + 3))| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (H (Fin.last (m + 3)))]
    have hd0 : |deriv η (c₀ 0)| ≤ 2 * M := by
      have h1 := abs_deriv_modelCurve_le hη (c₀ 0)
      have h2 := abs_le_two_of_mem_partialCubeTiling h𝓣 hc₀ 0
      nlinarith [hη.1]
    have htail_bd : |⟪diagSignLM σ (modelTail H), capTail c₀⟫| ≤
        α₀ * (2 * Real.sqrt (m + 2 : ℝ)) := by
      calc |⟪diagSignLM σ (modelTail H), capTail c₀⟫|
          ≤ ‖diagSignLM σ (modelTail H)‖ * ‖capTail c₀‖ := abs_real_inner_le_norm _ _
        _ = ‖modelTail H‖ * ‖capTail c₀‖ := by rw [norm_diagSignLM hσ]
        _ ≤ α₀ * (2 * Real.sqrt (m + 2 : ℝ)) :=
            mul_le_mul (hv_small.trans hKγ_lt_α₀.le)
              (by simpa using norm_capTail_le_of_mem_partialCubeTiling h𝓣 hc₀)
              (norm_nonneg _) hα₀_pos.le
    have hterm : |H 0 * deriv η (c₀ 0) + ⟪diagSignLM σ (modelTail H), capTail c₀⟫| < 1 / 4 := by
      calc |H 0 * deriv η (c₀ 0) + ⟪diagSignLM σ (modelTail H), capTail c₀⟫|
          ≤ |H 0 * deriv η (c₀ 0)| + |⟪diagSignLM σ (modelTail H), capTail c₀⟫| := abs_add_le _ _
        _ ≤ |H 0| * (2 * M) + α₀ * (2 * Real.sqrt (m + 2 : ℝ)) := by
            rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hd0 (abs_nonneg _)) htail_bd
        _ < α₀ * (2 * M + 2 * Real.sqrt (m + 2 : ℝ) + 1) := by
            have hM := hη.1; nlinarith [abs_nonneg (H 0)]
        _ = 1 / 4 := by
            have hden : 0 < 2 * M + 2 * Real.sqrt (m + 2 : ℝ) + 1 := by
              have hM := hη.1; positivity
            rw [hα₀_def, div_mul_eq_mul_div, one_mul,
              div_eq_div_iff (by positivity) (by norm_num)]
            ring
    have hC₁K : C₁ * K⁻¹ < 1 / 4 := by
      rw [mul_inv_lt_iff₀ hK_pos]; linarith only [hK_gt_C₁]
    have hrev : |H (Fin.last (m + 3))| -
        |H 0 * deriv η (c₀ 0) + ⟪diagSignLM σ (modelTail H), capTail c₀⟫| ≤
        |H 0 * deriv η (c₀ 0) + ⟪diagSignLM σ (modelTail H), capTail c₀⟫ -
          H (Fin.last (m + 3))| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith only [hw_gt, hterm, hC₁K, hrev, hnar1 c₀ hc₀]
  have hdiff := narrow_diff_identity (hnar1 c hc) (hnar1 c₀ hc₀)
  have hv_term : |⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| ≤
      Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s := by
    calc |⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫|
        ≤ ‖diagSignLM σ (modelTail H)‖ * ‖capTail c - capTail c₀‖ := abs_real_inner_le_norm _ _
      _ = ‖modelTail H‖ * ‖capTail c - capTail c₀‖ := by rw [norm_diagSignLM hσ]
      _ ≤ K ^ (-γ) * (Real.sqrt (m + 2 : ℝ) * s) :=
          mul_le_mul hv_small (by simpa using norm_sub_le_sqrt_mul hs _ _ htail)
            (norm_nonneg _) (by positivity)
      _ = Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s := by ring
  have hd_le : |H 0| * |deriv η (c 0) - deriv η (c₀ 0)| ≤
      2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s := by
    rw [← abs_mul]
    calc |H 0 * (deriv η (c 0) - deriv η (c₀ 0))|
        = |(H 0 * (deriv η (c 0) - deriv η (c₀ 0)) +
              ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫) -
            ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| := by congr 1; ring
      _ ≤ |H 0 * (deriv η (c 0) - deriv η (c₀ 0)) +
              ⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| +
            |⟪diagSignLM σ (modelTail H), capTail c - capTail c₀⟫| := abs_sub _ _
      _ ≤ 2 * (C₁ * K⁻¹) + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s := add_le_add hdiff hv_term
      _ = 2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s := by ring
  rw [le_div_iff₀ (mul_pos hα₀_pos hc_eta)]
  calc |c 0 - c₀ 0| * (α₀ * c_eta) = α₀ * (c_eta * |c 0 - c₀ 0|) := by ring
    _ ≤ |H 0| * |deriv η (c 0) - deriv η (c₀ 0)| :=
        mul_le_mul hH0_ge (modelCurve_deriv_bounds hη (c₀ 0) (c 0)).1
          (by positivity) (abs_nonneg _)
    _ ≤ 2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s := hd_le

/-- **Case 1 (`‖modelTail H‖ ≤ K ^ (-γ)`)**: backward cube refinement in the `m + 2` tail
coordinates via `quadSliceCLE` (`r_flat = 1`) and `ModelDecouplingProp (m + 1)`. -/
lemma narrow_case1_small_v {m : ℕ} (hIH : ModelDecouplingProp (m + 1))
    {ε M c_eta A C_ang : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc_eta : 0 < c_eta) (hA : 1 ≤ A)
    (hCang : 0 ≤ C_ang) :
    let γ : ℝ := min (1 / 16 : ℝ) (ε / (16 * (m + 4 : ℝ)))
    ∃ C_nar : ℝ, 0 < C_nar ∧
      ∀ {K : ℝ}, 2 ≤ K →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin (m + 2) → ℝ), IsSignTuple σ →
            ∀ (H : EuclideanSpace ℝ (Fin (m + 4))), ‖H‖ = 1 → ‖modelTail H‖ ≤ K ^ (-γ) →
              ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 3)))),
                IsPartialCubeTiling (m + 3) K⁻¹ 𝓣 →
                (∀ c ∈ 𝓣, |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) →
                ∀ (f : EuclideanSpace ℝ (Fin (m + 3)) →
                  𝓢(EuclideanSpace ℝ (Fin (m + 4)), ℂ)),
                  (∀ c ∈ 𝓣,
                    tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 4)) → ℂ)) ⊆
                      hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
                        (hypersurfaceCube c (A * K⁻¹))) →
                  HypersurfaceDecouplingBound 𝓣 f (critExp (m + 2)) (critExp (m + 2))
                    (C_nar * K ^ (((m + 2 : ℕ) + 1 : ℝ) *
                      ((1 : ℝ) / 2 - 1 / critExp (m + 2)) + ε / 2)) := by
  intro γ
  let p : ℝ := critExp (m + 2)
  have hp2 : 2 ≤ p := (critExp_gt_two (m + 2)).le
  have hp_pos : 0 < p := by linarith
  have hp_le_m1 : p ≤ critExp (m + 1) := critExp_anti (Nat.le_succ (m + 1))
  let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
  have hEp_nn : 0 ≤ E_p := by
    dsimp [E_p]; rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two hp2
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  let C₁ : ℝ := (1 + 2 * (M + 1) * ((m + 2 : ℕ) + 1 : ℝ)) * C_ang
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let α₀ : ℝ := 1 / (4 * (2 * M + 2 * Real.sqrt (m + 2 : ℝ) + 1))
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_le : α₀ ≤ 1 / 4 := by
    dsimp [α₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : 0 ≤ Real.sqrt (m + 2 : ℝ) := Real.sqrt_nonneg _
    linarith
  let K_min : ℝ := max 2 (max (4 * C₁ + 1) ((α₀⁻¹) ^ (γ⁻¹) + 1))
  let J : ℕ := ⌈γ⁻¹⌉₊ + 1
  let C_t : ℝ := A + (2 * C₁ + Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta)
  have hCt_nn : 0 ≤ C_t := by positivity
  let C_v : ℝ := 1 + (M / 2) * C_t ^ 2
  have hCv_ge1 : 1 ≤ C_v := by dsimp [C_v]; nlinarith [sq_nonneg C_t]
  obtain ⟨B, hB_pos, hB⟩ := decouple_affine_subspace_quad hIH 1 rfl (ε := ε / 2)
    (A := A + 1) (C_v := C_v) (half_pos hε) (by linarith) hCv_ge1
  let R_end : ℝ := max 4 ((2 * C₁ + 4 * Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta))
  have hRend_nn : 0 ≤ R_end := le_trans (by norm_num) (le_max_left _ _)
  let C_end : ℝ := (2 * R_end + 1) ^ (m + 3)
  let e_step : ℝ := ((m + 1 : ℕ) + 1 : ℝ) * E_p + ε / 2
  have hestep_nn : 0 ≤ e_step := by positivity
  let C_big : ℝ := B ^ J * (4 : ℝ) ^ e_step * C_end
  let C_nar : ℝ := max ((4 * max 2 K_min) ^ (m + 3)) C_big
  have hCnar_pos : 0 < C_nar := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_nar, hCnar_pos, fun {K} hK2 η hη σ hσ H hH hv_small 𝓣 h𝓣 hnar f hsupp ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  by_cases hKsmall : K ≤ K_min
  · exact hypersurfaceDecouplingBound_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (by simpa [p] using narrow_small_K hp2 hε hK2 hKsmall h𝓣 f)
  push Not at hKsmall
  have hK_gt_C₁ : 4 * C₁ < K := by
    have h1 : 4 * C₁ + 1 ≤ K_min :=
      (le_max_left (4 * C₁ + 1) _).trans (le_max_right (2 : ℝ) _)
    linarith only [h1, hKsmall]
  have hKγ_lt_α₀ : K ^ (-γ) < α₀ := by
    have hK_gt_pow : (α₀⁻¹) ^ (γ⁻¹) < K := by
      have h1 : (α₀⁻¹) ^ (γ⁻¹) + 1 ≤ K_min :=
        (le_max_right (4 * C₁ + 1) _).trans (le_max_right (2 : ℝ) _)
      linarith only [h1, hKsmall]
    have hpow : α₀⁻¹ < K ^ γ := by
      have h1 := Real.rpow_lt_rpow (by positivity) hK_gt_pow hγ_pos
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hK_pos.le]
    exact (inv_lt_comm₀ hα₀_pos (Real.rpow_pos_of_pos hK_pos γ)).mp hpow
  have hnar1 : ∀ c ∈ 𝓣,
      |H 0 * deriv η (c 0) + ⟪diagSignLM σ (modelTail H), capTail c⟫ -
        H (Fin.last (m + 3))| ≤ C₁ * K⁻¹ := fun c hc ↦ by
    simpa [C₁] using narrow_inner_bound hη hσ h𝓣 hc (hnar c hc)
  by_cases hemp : 𝓣 = ∅
  · rw [hemp]
    exact decouplingBound_empty_of_one_lt (by linarith) (by positivity) f
  obtain ⟨c_init, hc_init⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  have hdt_bound : ∀ {c c₀ : EuclideanSpace ℝ (Fin (m + 3))}, c ∈ 𝓣 → c₀ ∈ 𝓣 →
      ∀ {s : ℝ}, 0 ≤ s → (∀ i : Fin (m + 2), |capTail c i - capTail c₀ i| ≤ s) →
      |c 0 - c₀ 0| ≤
        (2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * s) / (α₀ * c_eta) := by
    intro c c₀ hc hc₀ s hs htail
    exact narrow_case1_dt_bound hK_pos hc_eta hα₀_pos rfl hα₀_le
      hK_gt_C₁ hKγ_lt_α₀ hη hσ hH hv_small h𝓣 hnar1 hc hc₀ hs htail
  -- Geometric scale sequence `r j = max K⁻¹ (4 * K ^ (-j * γ))`.
  let r : ℕ → ℝ := fun j ↦ max K⁻¹ (4 * K ^ (-(j : ℝ) * γ))
  have hr_ge : ∀ j, K⁻¹ ≤ r j := fun j ↦ le_max_left _ _
  have hr_pos : ∀ j, 0 < r j := fun j ↦ lt_of_lt_of_le (inv_pos.mpr hK_pos) (hr_ge j)
  have hr0 : r 0 = 4 := by
    simp only [r, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
    exact max_eq_right (by have : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)
  have hr_mono : ∀ j, r (j + 1) ≤ r j := fun j ↦ by
    apply max_le_max_left
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
  have hr_step_Kγ : ∀ j, K ^ (-γ) * r j ≤ r (j + 1) := fun j ↦ by
    have hKγ_le1 : K ^ (-γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rcases le_total K⁻¹ (4 * K ^ (-(j : ℝ) * γ)) with hle | hle
    · rw [show r j = 4 * K ^ (-(j : ℝ) * γ) from max_eq_right hle]
      have heq : K ^ (-γ) * (4 * K ^ (-(j : ℝ) * γ)) = 4 * K ^ (-((j + 1 : ℕ) : ℝ) * γ) := by
        rw [mul_comm (K ^ (-γ)), mul_assoc, ← Real.rpow_add hK_pos]
        congr 2; push_cast; ring
      rw [heq]; exact le_max_right _ _
    · rw [show r j = K⁻¹ from max_eq_left hle]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr hK_pos.le) hKγ_le1).trans (hr_ge (j + 1))
  have hrJ_le : r J ≤ 4 * K⁻¹ := by
    refine max_le (by linarith [inv_pos.mpr hK_pos]) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_neg_one K]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hceil : γ⁻¹ ≤ (J : ℝ) := by
      have h1 : γ⁻¹ ≤ (⌈γ⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [J]; push_cast; linarith
    have hmul : 1 ≤ (J : ℝ) * γ := by
      have := mul_le_mul_of_nonneg_right hceil hγ_pos.le
      rwa [inv_mul_cancel₀ hγ_pos.ne'] at this
    linarith
  -- Apply `backward_cube_refinement_decoupling` with `proj := capTail`.
  let C_step : ℕ → ℝ := fun j ↦ B * (r (j + 1) / r j) ^ (-e_step)
  have href := backward_cube_refinement_decoupling J r (fun j _ ↦ hr_pos j)
    (capTail (k := m + 2)) hp_pos 𝓣 f C_step
    (fun j _ ↦ by have := hr_pos j; have := hr_pos (j + 1); positivity)
    (C_end := C_end)
    -- End step at `j = J`:
    (fun S hS ⟨c₀, hc₀, hbox⟩ ↦ by
      have hbox_full : ∀ c ∈ S, ∀ i : Fin (m + 3), |c i - c₀ i| ≤ R_end * K⁻¹ := fun c hc i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hKγ_le1 : K ^ (-γ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have h1 := hdt_bound (hS hc) (hS hc₀) (hr_pos J).le (hbox c hc)
          have h2 : Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * r J ≤
              4 * Real.sqrt (m + 2 : ℝ) * K⁻¹ := by
            calc Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * r J
                ≤ Real.sqrt (m + 2 : ℝ) * 1 * (4 * K⁻¹) := by
                  gcongr
              _ = 4 * Real.sqrt (m + 2 : ℝ) * K⁻¹ := by ring
          have h3 : (2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * r J) / (α₀ * c_eta) ≤
              (2 * C₁ + 4 * Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta) * K⁻¹ := by
            rw [show (2 * C₁ + 4 * Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta) * K⁻¹ =
                ((2 * C₁ + 4 * Real.sqrt (m + 2 : ℝ)) * K⁻¹) / (α₀ * c_eta) by ring]
            refine div_le_div_of_nonneg_right ?_ (mul_pos hα₀_pos hc_eta).le
            linarith
          exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (inv_nonneg.mpr hK_pos.le)))
        · exact (hbox c hc j).trans (hrJ_le.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hK_pos.le)))
      have hbd := decouplingBound_of_box_radius h𝓣 hS (by positivity) (by linarith : 1 ≤ p)
        c₀ hbox_full f
      have heq : 2 * (R_end * K⁻¹) / K⁻¹ + 1 = 2 * R_end + 1 := by field_simp [hK_pos.ne']
      rwa [heq] at hbd)
    -- Inductive step `j → j + 1`:
    (fun j _ S hS c₀ hc₀ hbox ↦ by
      intro ρ π
      have hs_pos : 0 < r j := hr_pos j
      have hr1_pos : 0 < r (j + 1) := hr_pos (j + 1)
      have hρ_pos : 0 < ρ := div_pos hr1_pos hs_pos
      have hρ_le1 : ρ ≤ 1 := (div_le_one hs_pos).mpr (hr_mono j)
      let u_map : EuclideanSpace ℝ (Fin (m + 3)) → EuclideanSpace ℝ (Fin (m + 2)) :=
        fun c ↦ (r j)⁻¹ • (capTail c - capTail c₀)
      have himg : S.image π = (S.image u_map).image (snapGrid ρ) := by
        ext q; simp [π, u_map]
      have htil : IsPartialCubeTiling (m + 2) ρ (S.image π) := by
        rw [himg]
        refine isPartialCubeTiling_image_snapGrid hρ_pos hρ_le1 (S.image u_map) fun u hu i ↦ ?_
        obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hu
        change |(r j)⁻¹ * (capTail c i - capTail c₀ i)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_le_iff₀ hs_pos, mul_one]
        exact hbox c hcS i
      let T_cle := quadSliceCLE σ (capTail c₀) (deriv η (c₀ 0)) hs_pos.ne'
      let b_vec := (splitEuclideanCLE ((m + 1) + 2) 1).symm
        (WithLp.toLp 2 (Fin.snoc
          (fun i : Fin (m + 2) ↦ -(r j)⁻¹ * capTail c₀ i)
          (((r j) ^ 2)⁻¹ * (-η (c₀ 0) + deriv η (c₀ 0) * c₀ 0 +
            (1 / 2 : ℝ) * ∑ i : Fin (m + 2), σ i * (capTail c₀ i) ^ 2))),
         0)
      have hdec := hB hp2 hp_le_m1 hρ_pos hρ_le1 σ hσ T_cle b_vec (S.image π) htil
        (fun q ↦ ∑ c ∈ S.filter fun c ↦ π c = q, f c)
        (fun q _hq ξ hξ ↦ by
          obtain ⟨c, hc_filt, hξc⟩ :=
            Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub (S.filter fun c ↦ π c = q) f hξ)
          obtain ⟨hcS, hπc⟩ := Finset.mem_filter.mp hc_filt
          have hmem := mem_hypersurfaceVerticalNbhd_iff.mp (hsupp c (hS hcS) hξc)
          have hvert := quadSlice_vertical_sub η σ (c₀ 0) (capTail c₀) (deriv η (c₀ 0))
            hs_pos.ne' ξ
          have hK_le_ρs : K⁻¹ ≤ ρ * r j := by
            have : ρ * r j = r (j + 1) := div_mul_cancel₀ _ hs_pos.ne'
            rw [this]; exact hr_ge (j + 1)
          rw [mem_hypersurfaceVerticalNbhd_iff]
          constructor
          · rw [mem_hypersurfaceCube_iff]
            intro i
            rw [hvert.1 i]
            have hsnap := mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_snapGrid hρ_pos
              (u_map c)) i
            change |(r j)⁻¹ * (capTail c i - capTail c₀ i) - π c i| ≤ ρ / 2 at hsnap
            rw [hπc] at hsnap
            have hξi : |modelTail ξ i - capTail c i| ≤ A * K⁻¹ / 2 := by
              simpa using mem_hypersurfaceCube_iff.mp hmem.1 i.succ
            have h1 : |(r j)⁻¹ * (modelTail ξ i - capTail c i)| ≤ A * ρ / 2 := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
              calc (r j)⁻¹ * |modelTail ξ i - capTail c i|
                  ≤ (r j)⁻¹ * (A * K⁻¹ / 2) := by gcongr
                _ ≤ (r j)⁻¹ * (A * (ρ * r j) / 2) := by gcongr
                _ = A * ρ / 2 := by field_simp [hs_pos.ne']
            calc |(r j)⁻¹ * (modelTail ξ i - capTail c₀ i) - q i|
                = |(r j)⁻¹ * (modelTail ξ i - capTail c i) +
                    ((r j)⁻¹ * (capTail c i - capTail c₀ i) - q i)| := by congr 1; ring
              _ ≤ |(r j)⁻¹ * (modelTail ξ i - capTail c i)| +
                    |(r j)⁻¹ * (capTail c i - capTail c₀ i) - q i| := abs_add_le _ _
              _ ≤ A * ρ / 2 + ρ / 2 := add_le_add h1 hsnap
              _ = (A + 1) * ρ / 2 := by ring
          · rw [hvert.2, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs_pos))]
            have hξ0_c : |ξ 0 - c 0| ≤ A * r (j + 1) := by
              have h1 := mem_hypersurfaceCube_iff.mp hmem.1 0
              have h2 : A * K⁻¹ / 2 ≤ A * r (j + 1) := by
                have := hr_ge (j + 1); nlinarith
              exact h1.trans h2
            have hc0_diff : |c 0 - c₀ 0| ≤
                (2 * C₁ + Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta) * r (j + 1) := by
              have h1 := hdt_bound (hS hcS) (hS hc₀) hs_pos.le (hbox c hcS)
              have h2 : 2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * r j ≤
                  (2 * C₁ + Real.sqrt (m + 2 : ℝ)) * r (j + 1) := by
                have ha := hr_ge (j + 1)
                have hb := hr_step_Kγ j
                have hsq_nn : 0 ≤ Real.sqrt (m + 2 : ℝ) := Real.sqrt_nonneg _
                calc 2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * r j
                    ≤ 2 * C₁ * r (j + 1) + Real.sqrt (m + 2 : ℝ) * r (j + 1) := by
                      rw [mul_assoc (Real.sqrt _)]
                      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
                        (mul_le_mul_of_nonneg_left hb hsq_nn)
                  _ = (2 * C₁ + Real.sqrt (m + 2 : ℝ)) * r (j + 1) := by ring
              calc |c 0 - c₀ 0|
                  ≤ (2 * C₁ * K⁻¹ + Real.sqrt (m + 2 : ℝ) * K ^ (-γ) * r j) / (α₀ * c_eta) := h1
                _ ≤ ((2 * C₁ + Real.sqrt (m + 2 : ℝ)) * r (j + 1)) / (α₀ * c_eta) :=
                    div_le_div_of_nonneg_right h2 (mul_pos hα₀_pos hc_eta).le
                _ = (2 * C₁ + Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta) * r (j + 1) := by ring
            have hξ0_c₀ : |ξ 0 - c₀ 0| ≤ C_t * (ρ * r j) := by
              have hρs : ρ * r j = r (j + 1) := div_mul_cancel₀ _ hs_pos.ne'
              rw [hρs]
              calc |ξ 0 - c₀ 0| = |(ξ 0 - c 0) + (c 0 - c₀ 0)| := by congr 1; ring
                _ ≤ |ξ 0 - c 0| + |c 0 - c₀ 0| := abs_add_le _ _
                _ ≤ A * r (j + 1) +
                      (2 * C₁ + Real.sqrt (m + 2 : ℝ)) / (α₀ * c_eta) * r (j + 1) :=
                    add_le_add hξ0_c hc0_diff
                _ = C_t * r (j + 1) := by dsimp [C_t]; ring
            have htay : |η (ξ 0) - η (c₀ 0) - deriv η (c₀ 0) * (ξ 0 - c₀ 0)| ≤
                (M / 2) * (C_t * (ρ * r j)) ^ 2 := by
              refine (abs_modelCurve_taylor_error_le hη (c₀ 0) (ξ 0)).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ0_c₀ 2
            have hK_sq : K⁻¹ ^ 2 ≤ (ρ * r j) ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr hK_pos.le) hK_le_ρs 2
            calc ((r j) ^ 2)⁻¹ *
                  |(ξ (Fin.last (m + 3)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
                    (η (ξ 0) - η (c₀ 0) - deriv η (c₀ 0) * (ξ 0 - c₀ 0))|
                ≤ ((r j) ^ 2)⁻¹ * (K⁻¹ ^ 2 + (M / 2) * (C_t * (ρ * r j)) ^ 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact (abs_add_le _ _).trans (add_le_add hmem.2 htay)
              _ ≤ ((r j) ^ 2)⁻¹ * ((ρ * r j) ^ 2 + (M / 2) * (C_t * (ρ * r j)) ^ 2) := by gcongr
              _ = C_v * ρ ^ 2 := by dsimp [C_v]; field_simp [hs_pos.ne'])
      have hCeq : B * ρ ^ (-(ε / 2)) * ρ ^ (-(((m + 1 : ℕ) + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) =
          C_step j := by
        dsimp [C_step, e_step, E_p]
        rw [mul_assoc, ← Real.rpow_add hρ_pos]
        congr 2; ring
      rwa [hCeq] at hdec)
    𝓣 (Finset.Subset.refl _) ⟨c_init, hc_init, fun c hc i ↦ by
      rw [hr0]
      have h1 := abs_le_two_of_mem_partialCubeTiling h𝓣 hc i.succ
      have h2 := abs_le_two_of_mem_partialCubeTiling h𝓣 hc_init i.succ
      calc |capTail c i - capTail c_init i|
          ≤ |capTail c i| + |capTail c_init i| := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add h1 h2
        _ = 4 := by norm_num⟩
  -- Collapse the telescoping product and compare against `C_nar * K ^ ((m + 3) E_p + ε / 2)`.
  have hprod : ∏ j ∈ Finset.range J, C_step j = B ^ J * (r J / r 0) ^ (-e_step) :=
    prod_range_step_rpow B e_step r J (fun j _ ↦ hr_pos j)
  rw [hprod, hr0] at href
  refine hypersurfaceDecouplingBound_mono ?_ href
  have hrat : (4 * K)⁻¹ ≤ r J / 4 := by
    rw [mul_inv, mul_comm, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hr_ge J) (by norm_num)
  have hrpow_le : (r J / 4) ^ (-e_step) ≤ (4 : ℝ) ^ e_step * K ^ e_step := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hrat (neg_nonpos.mpr hestep_nn)
    refine h1.trans_eq ?_
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hK_pos.le]
  have hK_le : K ^ e_step ≤ K ^ (((m + 2 : ℕ) + 1 : ℝ) * E_p + ε / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    dsimp [e_step]; push_cast; nlinarith
  calc B ^ J * (r J / 4) ^ (-e_step) * C_end
      ≤ B ^ J * ((4 : ℝ) ^ e_step * K ^ e_step) * C_end := by gcongr
    _ = C_big * K ^ e_step := by dsimp [C_big]; ring
    _ ≤ C_nar * K ^ (((m + 2 : ℕ) + 1 : ℝ) * E_p + ε / 2) :=
        mul_le_mul (le_max_right _ _) hK_le (by positivity) hCnar_pos.le


end NarrowCaseOne

end MeasureTheory
