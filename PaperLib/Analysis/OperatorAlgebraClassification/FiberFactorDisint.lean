/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberFactorMain

/-!
# Spectral Disintegration of `globalCentralOp` and `ae_isFactor_fiberAlg`

This module proves that `globalCentralOp` disintegrates as multiplication by a bounded Borel
function `φ : CantorSpace → ℝ` via spectral layer-cake approximation and
`central_proj_eq_cantorProj`, deduces `sigma_ae_eq_phi_mul_kernel`, and concludes
`ae_isFactor_fiberAlg`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberFactorDisint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → CantorSpace → ℂ} {μ : Measure CantorSpace}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → CantorSpace → ℂ} {μ : Measure CantorSpace}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_indicator_fiberDensity (sk : CountableSkeleton H N)
    {F : Set CantorSpace} (hF : MeasurableSet F) (u v : H) :
    Integrable (fun x ↦ (Set.indicator F (fun _ ↦ (1 : ℝ)) x : ℂ) *
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x) (skMeasure sk) := by
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  refine (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv).bdd_mul (c := 1) ?_ ?_
  · exact (measurable_const.indicator hF).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ F <;> simp [hx]

private lemma inner_cantorProj_sum_eq (sk : CountableSkeleton H N) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (F : ι → Set CantorSpace) (hF : ∀ i, MeasurableSet (F i))
    (u v : H) :
    ⟪(∑ i : ι, (c i : ℂ) • cantorProj sk (hF i)) u, v⟫_ℂ =
      ∫ x, ((∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk := by
  rw [sum_apply, sum_inner]
  have hterm : ∀ i : ι,
      ⟪((c i : ℂ) • cantorProj sk (hF i)) u, v⟫_ℂ =
        ∫ x, ((c i : ℂ) * (Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x : ℂ)) *
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk := by
    intro i
    change ⟪(c i : ℂ) • cantorProj sk (hF i) u, v⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, inner_cantorProj_eq sk (hF i),
      ← integral_indicator (hF i), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ F i <;> simp [hx]
  simp_rw [hterm]
  rw [← integral_finset_sum' Finset.univ fun i _ ↦
    ((integrable_indicator_fiberDensity sk (hF i) u v).const_mul (c i : ℂ)).congr
      (Eventually.of_forall fun x ↦ by rw [mul_assoc])]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ F i <;> simp [hx]

private lemma norm_sq_cantorProj_sum_eq (sk : CountableSkeleton H N) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (F : ι → Set CantorSpace) (hF : ∀ i, MeasurableSet (F i)) (w : H) :
    ‖(∑ i : ι, (c i : ℂ) • cantorProj sk (hF i)) w‖ ^ 2 =
      ∫ x, (∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) ^ 2 *
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w x ∂skMeasure sk := by
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have hw := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm w
  let T := ∑ i : ι, (c i : ℂ) • cantorProj sk (hF i)
  have h1 : ((‖T w‖ ^ 2 : ℝ) : ℂ) = ⟪T w, T w⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  have h2 : ⟪T w, T w⟫_ℂ =
      ∑ i : ι, ∑ j : ι, ((c i * c j : ℝ) : ℂ) *
        ⟪cantorProj sk ((hF j).inter (hF i)) w, w⟫_ℂ := by
    dsimp only [T]
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪(c i : ℂ) • cantorProj sk (hF i) w,
      (c j : ℂ) • cantorProj sk (hF j) w⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hmul : ⟪cantorProj sk (hF i) w, cantorProj sk (hF j) w⟫_ℂ =
        ⟪cantorProj sk ((hF j).inter (hF i)) w, w⟫_ℂ := by
      calc ⟪cantorProj sk (hF i) w, cantorProj sk (hF j) w⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (cantorProj sk (hF j))
              (cantorProj sk (hF i) w), w⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪(star (cantorProj sk (hF j)) * cantorProj sk (hF i)) w, w⟫_ℂ := rfl
        _ = ⟪cantorProj sk ((hF j).inter (hF i)) w, w⟫_ℂ := by
            rw [cantorProj_star sk (hF j), cantorProj_mul sk (hF j) (hF i)]
    rw [hmul, Complex.ofReal_mul]
    ring
  have h3 : (∑ i : ι, ∑ j : ι, ((c i * c j : ℝ) : ℂ) *
        ⟪cantorProj sk ((hF j).inter (hF i)) w, w⟫_ℂ) =
      ∫ x, ((∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) ^ 2 *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w x : ℂ)
        ∂skMeasure sk := by
    have hterm : ∀ i j : ι,
        ((c i * c j : ℝ) : ℂ) * ⟪cantorProj sk ((hF j).inter (hF i)) w, w⟫_ℂ =
          ∫ x, ((c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) *
            (c j * Set.indicator (F j) (fun _ ↦ (1 : ℝ)) x) : ℂ) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w w x ∂skMeasure sk := by
      intro i j
      rw [inner_cantorProj_eq sk ((hF j).inter (hF i)),
        ← integral_indicator ((hF j).inter (hF i)), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hi : x ∈ F i <;> by_cases hj : x ∈ F j <;> simp [hi, hj]
    simp_rw [hterm]
    have hint_ij : ∀ i j : ι,
        Integrable (fun x ↦ ((c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) *
          (c j * Set.indicator (F j) (fun _ ↦ (1 : ℝ)) x) : ℂ) *
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w w x) (skMeasure sk) := by
      intro i j
      have hsub := integrable_indicator_fiberDensity sk ((hF j).inter (hF i)) w w
      refine (hsub.const_mul ((c i * c j : ℝ) : ℂ)).congr (Eventually.of_forall fun x ↦ ?_)
      by_cases hi : x ∈ F i <;> by_cases hj : x ∈ F j <;> simp [hi, hj]
    have hsum_j : ∀ i : ι,
        (∑ j : ι, ∫ x, ((c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) *
          (c j * Set.indicator (F j) (fun _ ↦ (1 : ℝ)) x) : ℂ) *
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w w x ∂skMeasure sk) =
          ∫ x, ∑ j : ι, ((c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) *
            (c j * Set.indicator (F j) (fun _ ↦ (1 : ℝ)) x) : ℂ) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w w x ∂skMeasure sk :=
      fun i ↦ (integral_finset_sum' Finset.univ fun j _ ↦ hint_ij i j).symm
    simp_rw [hsum_j]
    rw [← integral_finset_sum' Finset.univ fun i _ ↦
      integrable_finset_sum' Finset.univ fun j _ ↦ hint_ij i j]
    refine integral_congr_ae ?_
    have _ : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
    filter_upwards [fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hw] with x hx
    rw [← hx]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    push_cast
    rw [← sq]
  have h4 : (∫ x, ((∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) ^ 2 *
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w x : ℂ) ∂skMeasure sk) =
      ((∫ x, (∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) ^ 2 *
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (skMeasure sk) w x ∂skMeasure sk : ℝ) : ℂ) := by
    have hfun : (fun x ↦ ((∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) ^ 2 *
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w x : ℂ)) =
        fun x ↦ (((∑ i : ι, c i * Set.indicator (F i) (fun _ ↦ (1 : ℝ)) x) ^ 2 *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w x : ℝ) : ℂ) := by
      ext x; push_cast; rfl
    rw [hfun, integral_complex_ofReal]
  exact Complex.ofReal_inj.mp (h1.trans (h2.trans (h3.trans h4)))

private lemma layer_cake_central_approx (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) (r : ℕ) :
    ∃ (F : Fin (r + 1) → Set CantorSpace) (hF : ∀ k, MeasurableSet (F k)) (δ : ℝ),
      0 ≤ δ ∧ ((r + 1 : ℕ) : ℝ) * δ ≤ 1 ∧
      ‖globalCentralOp sk hE hσ hσ_mem -
        ∑ k : Fin (r + 1), (δ : ℂ) • cantorProj sk (hF k)‖ ≤ (r + 1 : ℝ)⁻¹ := by
  let P := globalCentralOp sk hE hσ hσ_mem
  have hP_mem := globalCentralOp_mem_N sk hE hσ hσ_mem
  let y : N := ⟨P, hP_mem⟩
  have hP_bd := globalCentralOp_nonneg_and_le_one sk hE hσ hσ_mem
  have hy0 : 0 ≤ y := Subtype.coe_le_coe.mp hP_bd.1
  have hy_cent : IsCentral y := fun a ↦
    Subtype.ext (globalCentralOp_comm_N sk hE hσ hσ_mem a.property)
  have hn_pos : 0 < r + 1 := Nat.succ_pos r
  obtain ⟨_, hlow, hup⟩ := layer_cake_bounds (.one N) hy0 (by simp) hn_pos
  let δ : ℝ := ‖y‖ / (r + 1 : ℕ)
  let q : Fin (r + 1) → N := fun k ↦ spectralProjGt y hy0 (((k : ℕ) + 1 : ℝ) * δ)
  have hq_cent : ∀ k, StarProjection.IsCentralStarProjection (q k) := fun k ↦
    isCentralStarProjection_spectralProjGt hy0 hy_cent _
  have hq_ex : ∀ k, ∃ (F : Set CantorSpace) (hF : MeasurableSet F),
      (q k : H →L[ℂ] H) = cantorProj sk hF := fun k ↦
    central_proj_eq_cantorProj sk (q k).val (q k).property
      (isStarProjection_coe (hq_cent k).isStarProjection)
      fun a ha ↦ (congrArg Subtype.val ((hq_cent k).mul_comm ⟨a, ha⟩)).symm
  choose F hF hq_eq using hq_ex
  let a : N := (δ : ℂ) • ∑ k : Fin (r + 1), q k
  have ha_coe : (a : H →L[ℂ] H) = ∑ k : Fin (r + 1), (δ : ℂ) • cantorProj sk (hF k) := by
    change (δ : ℂ) • (N.toStarSubalgebra.subtype (∑ k : Fin (r + 1), q k)) = _
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hq_eq k]; rfl
  have hy_norm : ‖y‖ ≤ 1 := norm_globalCentralOp_le sk hE hσ hσ_mem
  have hδ_nn : 0 ≤ δ := div_nonneg (norm_nonneg y) (Nat.cast_nonneg _)
  have hmul_le : ((r + 1 : ℕ) : ℝ) * δ ≤ 1 := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]
    exact hy_norm
  have hδ_le : δ ≤ (r + 1 : ℝ)⁻¹ := by
    dsimp only [δ]
    rw [div_eq_mul_inv]
    simpa [Nat.cast_add, Nat.cast_one] using mul_le_of_le_one_left (by positivity) hy_norm
  have h0_le : 0 ≤ y - a := sub_nonneg.mpr hlow
  have hle_δ : y - a ≤ (δ : ℂ) • (1 : N) := sub_le_iff_le_add.mpr hup
  have hnorm_ya : ‖y - a‖ ≤ δ := by
    have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_δ h0_le
    have h2 : ‖(δ : ℂ) • (1 : N)‖ ≤ δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
      by_cases hnt : Nontrivial N
      · simp
      · have hsub := not_nontrivial_iff_subsingleton.mp hnt
        rw [hsub.elim (1 : N) 0, norm_zero, mul_zero]
        exact hδ_nn
    exact h1.trans h2
  refine ⟨F, hF, δ, hδ_nn, hmul_le, ?_⟩
  rw [← ha_coe]
  exact hnorm_ya.trans hδ_le

lemma globalCentralOp_disintegrate (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    ∃ φ : CantorSpace → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ u v : H,
        ⟪globalCentralOp sk hE hσ hσ_mem u, v⟫_ℂ =
          ∫ x, (φ x : ℂ) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk) ∧
      (∀ (u v : H) (m : ℕ) (b : Fin m → Bool),
        ⟪cantorProj sk (isClopen_cantorCyl m b).2.measurableSet
            (globalCentralOp sk hE hσ hσ_mem u), v⟫_ℂ =
          ∫ x in cantorCyl m b, (φ x : ℂ) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk) := by
  classical
  let P := globalCentralOp sk hE hσ hσ_mem
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  choose F hF δ hδ_nn hmul_le hP_approx using fun r : ℕ ↦
    layer_cake_central_approx sk hE hσ hσ_mem r
  let S : ℕ → H →L[ℂ] H := fun r ↦
    ∑ k : Fin (r + 1), (δ r : ℂ) • cantorProj sk (hF r k)
  let ψ_all : ℕ → CantorSpace → ℝ := fun r x ↦
    ∑ k : Fin (r + 1), δ r * Set.indicator (F r k) (fun _ ↦ (1 : ℝ)) x
  have hψ_meas : ∀ r, Measurable (ψ_all r) := fun r ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator (hF r k))
  have hψ_bounds : ∀ r x, 0 ≤ ψ_all r x ∧ ψ_all r x ≤ 1 := fun r x ↦ by
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hδ_nn r) ?_, ?_⟩
    · by_cases hx : x ∈ F r k <;> simp [hx]
    · calc ∑ k : Fin (r + 1), δ r * Set.indicator (F r k) (fun _ ↦ (1 : ℝ)) x
          ≤ ∑ _k : Fin (r + 1), δ r * 1 := Finset.sum_le_sum fun k _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (hδ_nn r)
            by_cases hx : x ∈ F r k <;> simp [hx]
        _ = ((r + 1 : ℕ) : ℝ) * δ r := by simp
        _ ≤ 1 := hmul_le r
  let ψ : ℕ → CantorSpace → ℝ := fun k ↦ ψ_all (4 ^ k)
  let Tseq : ℕ → H →L[ℂ] H := fun k ↦ S (4 ^ k)
  have hT_approx : ∀ k : ℕ, ‖P - Tseq k‖ ≤ (4 : ℝ)⁻¹ ^ k := fun k ↦ by
    have h1 := hP_approx (4 ^ k)
    have h2 : (((4 ^ k : ℕ) : ℝ) + 1)⁻¹ ≤ (4 : ℝ)⁻¹ ^ k := by
      have hpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hle : (4 : ℝ) ^ k ≤ ((4 ^ k : ℕ) : ℝ) + 1 := by push_cast; linarith
      simpa only [inv_pow] using inv_anti₀ hpos hle
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1.trans h2
  have hL2 : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal ((ψ (k + 1) x - ψ k x) ^ 2) ∂μ ≤
        ENNReal.ofReal (4 * (16 : ℝ)⁻¹ ^ k) := fun k ↦ by
    let ι := Fin (4 ^ (k + 1) + 1) ⊕ Fin (4 ^ k + 1)
    let c : ι → ℝ := Sum.elim (fun _ ↦ δ (4 ^ (k + 1))) (fun _ ↦ -δ (4 ^ k))
    let G : ι → Set CantorSpace := Sum.elim (F (4 ^ (k + 1))) (F (4 ^ k))
    have hG : ∀ i, MeasurableSet (G i) := Sum.rec (hF (4 ^ (k + 1))) (hF (4 ^ k))
    have hTop_eq : (∑ i : ι, (c i : ℂ) • cantorProj sk (hG i)) = Tseq (k + 1) - Tseq k := by
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((-δ (4 ^ k) : ℝ) : ℂ) • cantorProj sk (hF (4 ^ k) j) = _
      rw [Complex.ofReal_neg, neg_smul]
    have hψ_eq : ∀ x,
        (∑ i : ι, c i * Set.indicator (G i) (fun _ ↦ (1 : ℝ)) x) = ψ (k + 1) x - ψ k x :=
      fun x ↦ by
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, G, Sum.elim_inr]
      ring
    have hj_term : ∀ j : ℕ,
        ∫⁻ x, ENNReal.ofReal ((ψ (k + 1) x - ψ k x) ^ 2)
            ∂cantorMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) j) =
          ENNReal.ofReal (‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖ ^ 2) := by
      intro j
      let w := domWeightVec (H := H) j
      let ν := cantorMeasure sk.z sk.hz_proj sk.hz_comm w
      have : IsFiniteMeasure ν := isFiniteMeasure_cantorMeasure sk.z sk.hz_proj sk.hz_comm w
      have hw := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm w
      have hg_meas : Measurable (fun x ↦ (ψ (k + 1) x - ψ k x) ^ 2) :=
        ((hψ_meas (4 ^ (k + 1))).sub (hψ_meas (4 ^ k))).pow_const 2
      have hg_bd : ∀ x, ‖(ψ (k + 1) x - ψ k x) ^ 2‖ ≤ 1 := fun x ↦ by
        have h1 := hψ_bounds (4 ^ (k + 1)) x
        have h2 := hψ_bounds (4 ^ k) x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |ψ (k + 1) x - ψ k x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (ψ (k + 1) x - ψ k x), sq_abs (ψ (k + 1) x - ψ k x)]
      have hg_int : Integrable (fun x ↦ (ψ (k + 1) x - ψ k x) ^ 2) ν :=
        Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bd)
      have hl_eq := ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [← hl_eq]
      congr 1
      have hrn := setIntegral_toReal_rnDeriv_mul hw (f := fun x ↦ (ψ (k + 1) x - ψ k x) ^ 2)
        MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at hrn
      have heq_dens :
          (∫ x, (ψ (k + 1) x - ψ k x) ^ 2 ∂ν) =
            ∫ x, (ψ (k + 1) x - ψ k x) ^ 2 *
              cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ w x ∂μ := by
        rw [← hrn]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [μ, ν]; rw [cantorRealDensity_def]
        exact mul_comm _ _
      rw [heq_dens]
      have hns := norm_sq_cantorProj_sum_eq sk c G hG w
      rw [hTop_eq] at hns
      simp_rw [hψ_eq] at hns
      exact hns.symm
    have hsum_eq :
        ∫⁻ x, ENNReal.ofReal ((ψ (k + 1) x - ψ k x) ^ 2) ∂μ =
          ∑' j : ℕ,
            ENNReal.ofReal (‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖ ^ 2) := by
      dsimp only [μ]; rw [skMeasure_def, domMeasure_def]
      rw [lintegral_sum_measure]
      exact tsum_congr hj_term
    rw [hsum_eq]
    have hT_diff : ‖Tseq (k + 1) - Tseq k‖ ≤ 2 * (4 : ℝ)⁻¹ ^ k := by
      have hsplit : Tseq (k + 1) - Tseq k = (P - Tseq k) - (P - Tseq (k + 1)) := by abel
      rw [hsplit]
      have hk1 : (4 : ℝ)⁻¹ ^ (k + 1) ≤ (4 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      calc ‖(P - Tseq k) - (P - Tseq (k + 1))‖
          ≤ ‖P - Tseq k‖ + ‖P - Tseq (k + 1)‖ := norm_sub_le _ _
        _ ≤ (4 : ℝ)⁻¹ ^ k + (4 : ℝ)⁻¹ ^ (k + 1) :=
            add_le_add (hT_approx k) (hT_approx (k + 1))
        _ ≤ 2 * (4 : ℝ)⁻¹ ^ k := by linarith
    have hterm_le : ∀ j : ℕ,
        ENNReal.ofReal (‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖ ^ 2) ≤
          ENNReal.ofReal ((4 * (16 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ ^ (j + 1)) := fun j ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hj_le : ‖domWeightVec (H := H) j‖ ≤ (2 : ℝ)⁻¹ ^ (j + 1) := by
        rw [domWeightVec_def]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hdiv : ‖TopologicalSpace.denseSeq H j‖ /
            (1 + ‖TopologicalSpace.denseSeq H j‖) ≤ 1 :=
          (div_le_one (by positivity :
            0 < 1 + ‖TopologicalSpace.denseSeq H j‖)).mpr (by linarith)
        calc ((2 : ℝ)⁻¹ ^ (j + 1) / (1 + ‖TopologicalSpace.denseSeq H j‖)) *
              ‖TopologicalSpace.denseSeq H j‖
            = (2 : ℝ)⁻¹ ^ (j + 1) * (‖TopologicalSpace.denseSeq H j‖ /
                (1 + ‖TopologicalSpace.denseSeq H j‖)) := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (2 : ℝ)⁻¹ ^ (j + 1) := mul_one _
      have h1 : ‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖ ≤
          (2 * (4 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ ^ (j + 1) := by
        calc ‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖
            ≤ ‖Tseq (k + 1) - Tseq k‖ * ‖domWeightVec (H := H) j‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * (4 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ ^ (j + 1) :=
              mul_le_mul hT_diff hj_le (norm_nonneg _) (by positivity)
      calc ‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖ ^ 2
          ≤ ((2 * (4 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ ^ (j + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * (((4 : ℝ)⁻¹ ^ 2) ^ k * ((2 : ℝ)⁻¹ ^ 2) ^ (j + 1)) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
              ← pow_mul ((2 : ℝ)⁻¹) (j + 1) 2, mul_comm (j + 1) 2, pow_mul]
            ring
        _ = (4 * (16 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ ^ (j + 1) := by norm_num; ring
    have hg_sum : Summable (fun j : ℕ ↦ (4 * (16 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ ^ (j + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)).mul_left _
    have htsum_val : (∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1)) ≤ 1 := by
      have hg : (∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1)) =
          (4 : ℝ)⁻¹ * ∑' j : ℕ, (4 : ℝ)⁻¹ ^ j := by
        simp_rw [pow_succ']
        exact tsum_mul_left
      rw [hg, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc (∑' j : ℕ,
            ENNReal.ofReal (‖(Tseq (k + 1) - Tseq k) (domWeightVec (H := H) j)‖ ^ 2))
        ≤ ∑' j : ℕ, ENNReal.ofReal ((4 * (16 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ ^ (j + 1)) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' j : ℕ, (4 * (16 : ℝ)⁻¹ ^ k) * (4 : ℝ)⁻¹ ^ (j + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hg_sum).symm
      _ = ENNReal.ofReal ((4 * (16 : ℝ)⁻¹ ^ k) * ∑' j : ℕ, (4 : ℝ)⁻¹ ^ (j + 1)) := by
          rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (4 * (16 : ℝ)⁻¹ ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_of_le_one_right (by positivity) htsum_val
  let E_bad : ℕ → Set CantorSpace := fun k ↦
    {x : CantorSpace | (2 : ℝ)⁻¹ ^ k ≤ |ψ (k + 1) x - ψ k x|}
  have hE_bad_meas : ∀ k, MeasurableSet (E_bad k) := fun k ↦
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hψ_meas (4 ^ (k + 1))).sub (hψ_meas (4 ^ k))))
  have hμ_bad : ∀ k, μ (E_bad k) ≤ ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ k) := fun k ↦ by
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
      (ENNReal.continuous_ofReal.measurable.comp
        (((hψ_meas (4 ^ (k + 1))).sub (hψ_meas (4 ^ k))).pow_const 2)).aemeasurable
      (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k))
    have hsub : E_bad k ⊆
        {x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) ≤
          ENNReal.ofReal ((ψ (k + 1) x - ψ k x) ^ 2)} :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
        have hsq : ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤ (ψ (k + 1) x - ψ k x) ^ 2 := by
          rw [← sq_abs (ψ (k + 1) x - ψ k x)]
          exact pow_le_pow_left₀ (by positivity) hx 2
        calc (4 : ℝ)⁻¹ ^ k = ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
              rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          _ ≤ (ψ (k + 1) x - ψ k x) ^ 2 := hsq
    have hmul1 : ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) * μ (E_bad k) ≤
        ENNReal.ofReal (4 * (16 : ℝ)⁻¹ ^ k) :=
      (mul_le_mul_right (measure_mono hsub) _).trans (hmark.trans (hL2 k))
    have hinv_eq : (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k))⁻¹ = ENNReal.ofReal ((4 : ℝ) ^ k) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ k)]
      simp [inv_pow]
    have hfin : ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc μ (E_bad k)
        = (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k))⁻¹ *
            (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) * μ (E_bad k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hfin, one_mul]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ k) * ENNReal.ofReal (4 * (16 : ℝ)⁻¹ ^ k) := by
          rw [← hinv_eq]
          gcongr
      _ = ENNReal.ofReal ((4 : ℝ) ^ k * (4 * (16 : ℝ)⁻¹ ^ k)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ k) := by
          congr 1
          calc (4 : ℝ) ^ k * (4 * (16 : ℝ)⁻¹ ^ k)
              = 4 * ((4 : ℝ) * (16 : ℝ)⁻¹) ^ k := by rw [mul_pow]; ring
            _ = 4 * (4 : ℝ)⁻¹ ^ k := by norm_num
  have hsum_bad : ∑' k, μ (E_bad k) ≠ ⊤ := by
    have hgeom : Summable (fun k : ℕ ↦ 4 * (4 : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    have hle : ∑' k, μ (E_bad k) ≤ ∑' k, ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ k) :=
      tsum_le_tsum hμ_bad
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_bc : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∉ E_bad k :=
    ae_eventually_notMem hsum_bad
  let φ : CantorSpace → ℝ := fun x ↦ liminf (fun k ↦ ψ k x) atTop
  have hφ_meas : Measurable φ :=
    Measurable.liminf fun k ↦ hψ_meas (4 ^ k)
  have hφ_bd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦ by
    have hbd_seq : ∀ k, 0 ≤ ψ k x ∧ ψ k x ≤ 1 := fun k ↦ hψ_bounds (4 ^ k) x
    have h0 : (0 : ℝ) ≤ φ x := by
      rw [← liminf_const (0 : ℝ) (f := (atTop : Filter ℕ))]
      exact liminf_le_liminf (Eventually.of_forall fun k ↦ (hbd_seq k).1)
        ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ le_rfl⟩⟩
        ⟨1, fun a ha ↦ by
          obtain ⟨N, hN⟩ := eventually_atTop.mp ha
          exact (hN N le_rfl).trans (hbd_seq N).2⟩
    have h1 : φ x ≤ 1 := by
      rw [← liminf_const (1 : ℝ) (f := (atTop : Filter ℕ))]
      exact liminf_le_liminf (Eventually.of_forall fun k ↦ (hbd_seq k).2)
        ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ (hbd_seq k).1⟩⟩
        ⟨1, fun a ha ↦ by
          obtain ⟨N, hN⟩ := eventually_atTop.mp ha
          exact hN N le_rfl⟩
    exact ⟨h0, h1⟩
  have hae_tend : ∀ᵐ x ∂μ, Tendsto (fun k ↦ ψ k x) atTop (𝓝 (φ x)) := by
    filter_upwards [hae_bc] with x hx
    obtain ⟨K, hK⟩ := eventually_atTop.mp hx
    have hcau : CauchySeq (fun k ↦ ψ k x) :=
      cauchySeq_of_le_geometric (2 : ℝ)⁻¹ ((2 : ℝ) ^ K) (by norm_num) fun k ↦ by
        rw [Real.dist_eq, abs_sub_comm]
        by_cases hk : K ≤ k
        · have hnot : x ∉ E_bad k := hK k hk
          dsimp only [E_bad] at hnot
          rw [Set.mem_ofPred_eq, not_le] at hnot
          calc |ψ (k + 1) x - ψ k x| ≤ (2 : ℝ)⁻¹ ^ k := hnot.le
            _ ≤ (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ k :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        · have hlt : k ≤ K := (Nat.not_le.mp hk).le
          have h01 := hψ_bounds (4 ^ k) x
          have h02 := hψ_bounds (4 ^ (k + 1)) x
          have habs : |ψ (k + 1) x - ψ k x| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith
          calc |ψ (k + 1) x - ψ k x| ≤ 1 := habs
            _ = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by
              rw [← mul_pow]; norm_num
            _ ≤ (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) (by positivity)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau
    have hlim_eq : φ x = l := hl.liminf_eq
    rwa [hlim_eq]
  refine ⟨φ, hφ_meas, hφ_bd, fun u v ↦ ?_, fun u v m b ↦ ?_⟩
  · have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
    have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
    have hfd := integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv
    have htL : Tendsto (fun k ↦ ⟪Tseq k u, v⟫_ℂ) atTop (𝓝 ⟪P u, v⟫_ℂ) := by
      have ht_op : Tendsto Tseq atTop (𝓝 P) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (4 : ℝ)⁻¹ < 1)
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [dist_comm, dist_eq_norm]
        have hpow : (4 : ℝ)⁻¹ ^ k ≤ (4 : ℝ)⁻¹ ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        exact (hT_approx k).trans_lt (hpow.trans_lt hK)
      exact ((((ContinuousLinearMap.apply ℂ H u).continuous.tendsto _).comp
        ht_op).inner tendsto_const_nhds)
    have htR : Tendsto (fun k ↦ ∫ x, (ψ k x : ℂ) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x ∂μ) atTop
        (𝓝 (∫ x, (φ x : ℂ) * fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (μ := μ)
        (bound := fun x ↦ ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x‖)
        (fun k ↦ ((Complex.continuous_ofReal.measurable.comp
          (hψ_meas (4 ^ k))).mul (measurable_fiberDensity _ _ _ _ _ _)).aestronglyMeasurable)
        hfd.norm
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hψ_bounds (4 ^ k) x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bounds (4 ^ k) x).2)
        ?_
      filter_upwards [hae_tend] with x hx
      exact (Complex.continuous_ofReal.tendsto _ |>.comp hx).mul tendsto_const_nhds
    have heq_seq : ∀ k, ⟪Tseq k u, v⟫_ℂ =
        ∫ x, (ψ k x : ℂ) * fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x ∂μ := fun k ↦
      inner_cantorProj_sum_eq sk (fun _ ↦ δ (4 ^ k)) (F (4 ^ k)) (hF (4 ^ k)) u v
    simp_rw [heq_seq] at htL
    exact tendsto_nhds_unique htL htR
  · let C := cantorCyl m b
    have hC : MeasurableSet C := (isClopen_cantorCyl m b).2.measurableSet
    have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
    have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
    have hfd := integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv
    have htL : Tendsto (fun k ↦ ⟪cantorProj sk hC (Tseq k u), v⟫_ℂ) atTop
        (𝓝 ⟪cantorProj sk hC (P u), v⟫_ℂ) := by
      have ht_op : Tendsto Tseq atTop (𝓝 P) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (4 : ℝ)⁻¹ < 1)
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [dist_comm, dist_eq_norm]
        have hpow : (4 : ℝ)⁻¹ ^ k ≤ (4 : ℝ)⁻¹ ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        exact (hT_approx k).trans_lt (hpow.trans_lt hK)
      exact (((cantorProj sk hC).continuous.tendsto _ |>.comp
        (((ContinuousLinearMap.apply ℂ H u).continuous.tendsto _).comp ht_op)).inner
        tendsto_const_nhds)
    have htR : Tendsto (fun k ↦ ∫ x in C, (ψ k x : ℂ) *
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x ∂μ) atTop
        (𝓝 (∫ x in C, (φ x : ℂ) *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (μ := μ.restrict C)
        (bound := fun x ↦ ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x‖)
        (fun k ↦ ((Complex.continuous_ofReal.measurable.comp
          (hψ_meas (4 ^ k))).mul (measurable_fiberDensity _ _ _ _ _ _)).aestronglyMeasurable)
        hfd.norm.integrableOn
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hψ_bounds (4 ^ k) x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bounds (4 ^ k) x).2)
        ?_
      filter_upwards [hae_tend.filter_mono ae_restrict_le] with x hx
      exact (Complex.continuous_ofReal.tendsto _ |>.comp hx).mul tendsto_const_nhds
    have heq_seq : ∀ k, ⟪cantorProj sk hC (Tseq k u), v⟫_ℂ =
        ∫ x in C, (ψ k x : ℂ) *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x ∂μ := fun k ↦ by
      have hmul_sum : cantorProj sk hC * Tseq k =
          ∑ i : Fin (4 ^ k + 1),
            (δ (4 ^ k) : ℂ) • cantorProj sk (hC.inter (hF (4 ^ k) i)) := by
        dsimp only [Tseq, S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm, cantorProj_mul sk hC (hF (4 ^ k) i)]
      change ⟪(cantorProj sk hC * Tseq k) u, v⟫_ℂ = _
      rw [hmul_sum, inner_cantorProj_sum_eq sk (fun _ ↦ δ (4 ^ k))
        (fun i ↦ C ∩ F (4 ^ k) i) (fun i ↦ hC.inter (hF (4 ^ k) i)) u v,
        ← integral_indicator hC]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxC : x ∈ C
      · simp only [Set.indicator_of_mem hxC]
        congr 1
        norm_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : x ∈ F (4 ^ k) i <;> simp [hxC, hxi]
      · simp only [Set.indicator_of_notMem hxC]
        have hzero : (∑ i : Fin (4 ^ k + 1), δ (4 ^ k) *
            Set.indicator (C ∩ F (4 ^ k) i) (fun _ ↦ (1 : ℝ)) x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hnot : x ∉ C ∩ F (4 ^ k) i := fun h ↦ hxC h.1
            simp [hnot]
        simp [hzero]
    simp_rw [heq_seq] at htL
    exact tendsto_nhds_unique htL htR

private lemma inner_v0_eq_integral_fiberKernel (sk : CountableSkeleton H N) (m n : ℕ) :
    ⟪sk.v₀ m, sk.v₀ n⟫_ℂ = ∫ x, fiberKernel sk x m n ∂skMeasure sk := by
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have hm := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m)
  have hn := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n)
  have h := setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm hm hn 0 Fin.elim0
  have huniv : cantorCyl 0 Fin.elim0 = Set.univ := cantorCyl_zero _
  rw [cylProj_zero, one_apply_eq_self, one_apply_eq_self, huniv, Measure.restrict_univ] at h
  exact h.symm

lemma sigma_ae_eq_phi_mul_kernel (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    ∃ φ : CantorSpace → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ m n : ℕ, (fun x ↦ Set.indicator E (fun y ↦ σ y m n) x) =ᵐ[skMeasure sk]
        fun x ↦ (φ x : ℂ) * fiberKernel sk x m n := by
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have _ : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  obtain ⟨φ, hφ_meas, hφ_bd, _, h_cyl⟩ :=
    globalCentralOp_disintegrate sk hE hσ hσ_mem
  refine ⟨φ, hφ_meas, hφ_bd, fun m₀ n₀ ↦ ?_⟩
  let P := globalCentralOp sk hE hσ hσ_mem
  have hint_L : Integrable (fun x ↦ Set.indicator E (fun y ↦ σ y m₀ n₀) x) μ := by
    have h := integrableOn_gramForm_sigma sk hE hσ hσ_mem
      (Finsupp.single m₀ 1) (Finsupp.single n₀ 1)
    have h1 : IntegrableOn (fun x ↦ σ x m₀ n₀) E μ := by
      simpa [gramForm_single] using h
    exact (integrable_indicator_iff hE).mpr h1
  have hint_R : Integrable (fun x ↦ (φ x : ℂ) * fiberKernel sk x m₀ n₀) μ := by
    have hk : Integrable (fun x ↦ fiberKernel sk x m₀ n₀) μ := by
      simpa [gramForm_single] using
        integrable_gramForm_fiberKernel sk (Finsupp.single m₀ 1) (Finsupp.single n₀ 1)
    refine hk.bdd_mul (c := 1)
      ((Complex.continuous_ofReal.measurable.comp hφ_meas).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hφ_bd x).1]
    exact (hφ_bd x).2
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq hint_L hint_R fun m b ↦ ?_
  let C := cantorCyl m b
  have hC : MeasurableSet C := (isClopen_cantorCyl m b).2.measurableSet
  let p := cantorProj sk hC
  have hp_mem : p ∈ N := cantorProj_mem sk hC
  have hp_norm : ‖p‖ ≤ 1 := norm_cantorProj_le sk hC
  obtain ⟨idx, -, hidx_tend⟩ := sk.ha₀_dense p hp_mem hp_norm
  have ht_L : Tendsto (fun t ↦ ⟪P (sk.v₀ m₀), sk.a₀ (idx t) (sk.v₀ n₀)⟫_ℂ) atTop
      (𝓝 ⟪p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ) := by
    have ht1 : Tendsto (fun t ↦ ⟪P (sk.v₀ m₀), sk.a₀ (idx t) (sk.v₀ n₀)⟫_ℂ) atTop
        (𝓝 ⟪P (sk.v₀ m₀), p (sk.v₀ n₀)⟫_ℂ) :=
      tendsto_const_nhds.inner (hidx_tend (sk.v₀ n₀))
    have heq :
        ⟪P (sk.v₀ m₀), p (sk.v₀ n₀)⟫_ℂ =
          ⟪p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ := by
      calc ⟪P (sk.v₀ m₀), p (sk.v₀ n₀)⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪(star p) (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ := rfl
        _ = ⟪p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ := by rw [cantorProj_star sk hC]
    rwa [heq] at ht1
  have hseq_eq : ∀ t, ⟪P (sk.v₀ m₀), sk.a₀ (idx t) (sk.v₀ n₀)⟫_ℂ =
      ∫ x in E, σ x m₀ (sk.actIdx (idx t) n₀) ∂μ := fun t ↦ by
    have h1 : ⟪P (sk.v₀ m₀), sk.a₀ (idx t) (sk.v₀ n₀)⟫_ℂ =
        ⟪P (sk.v₀ (sk.actIdx (sk.starIdx (idx t)) m₀)), sk.v₀ n₀⟫_ℂ := by
      calc ⟪P (sk.v₀ m₀), sk.a₀ (idx t) (sk.v₀ n₀)⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (sk.a₀ (idx t)) (P (sk.v₀ m₀)),
              sk.v₀ n₀⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪(star (sk.a₀ (idx t)) * P) (sk.v₀ m₀), sk.v₀ n₀⟫_ℂ := rfl
        _ = ⟪(P * sk.a₀ (sk.starIdx (idx t))) (sk.v₀ m₀), sk.v₀ n₀⟫_ℂ := by
            rw [← sk.hstarIdx (idx t),
              globalCentralOp_comm_N sk hE hσ hσ_mem (sk.ha₀_mem (sk.starIdx (idx t)))]
        _ = ⟪P (sk.v₀ (sk.actIdx (sk.starIdx (idx t)) m₀)), sk.v₀ n₀⟫_ℂ := by
            change ⟪P (sk.a₀ (sk.starIdx (idx t)) (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ = _
            rw [sk.hactIdx]
    rw [h1, inner_globalCentralOp_v0]
    refine setIntegral_congr_fun hE fun x hxE ↦ ?_
    exact (hσ_mem x hxE).2.2.1 (idx t) m₀ n₀
  have ht_int_R : Tendsto (fun t ↦ ∫ x in E, σ x m₀ (sk.actIdx (idx t) n₀) ∂μ) atTop
      (𝓝 (∫ x in E, Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀ ∂μ)) := by
    have hL2_tend :
        Tendsto (fun t ↦ ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2) atTop (𝓝 0) := by
      have hsub :
          Tendsto (fun t ↦ (sk.a₀ (idx t)) (sk.v₀ n₀) - p (sk.v₀ n₀))
            atTop (𝓝 0) := by
        simpa [sub_self] using (hidx_tend (sk.v₀ n₀)).sub_const (p (sk.v₀ n₀))
      have hnorm : Tendsto (fun t ↦ ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2)
          atTop (𝓝 (‖(0 : H)‖ ^ 2)) :=
        hsub.norm.pow 2
      simpa using hnorm
    have hker_int : ∀ a c : ℕ, Integrable (fun x ↦ fiberKernel sk x a c) μ := fun a c ↦ by
      simpa [gramForm_single] using
        integrable_gramForm_fiberKernel sk (Finsupp.single a 1) (Finsupp.single c 1)
    have hkerC_int : ∀ a c : ℕ,
        Integrable (fun x ↦ Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x a c) μ :=
      fun a c ↦ (hker_int a c).bdd_mul (c := 1)
        (measurable_const.indicator hC).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ C <;> simp [hx])
    have hv_re_int : Integrable (fun x ↦ (fiberKernel sk x m₀ m₀).re) μ := by
      have h := (hker_int m₀ m₀).re
      exact h
    have hL2_eq : ∀ t, ((‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2 : ℝ) : ℂ) =
        ∫ x, (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x n₀ n₀) ∂μ := fun t ↦ by
      let u := sk.a₀ (idx t) (sk.v₀ n₀)
      let v := p (sk.v₀ n₀)
      have hu_eq : u = sk.v₀ (sk.actIdx (idx t) n₀) := (sk.hactIdx (idx t) n₀).symm
      have hnorm : ((‖u - v‖ ^ 2 : ℝ) : ℂ) =
          ⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ + ⟪v, v⟫_ℂ := by
        have hsq : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = ⟪u - v, u - v⟫_ℂ := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - v)).symm
        rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right]
        ring
      have h1 : ⟪u, u⟫_ℂ =
          ∫ x, fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) ∂μ := by
        rw [hu_eq, inner_v0_eq_integral_fiberKernel]
      have h2 : ⟪u, v⟫_ℂ = ∫ x, Set.indicator C (fun _ ↦ (1 : ℂ)) x *
          fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ ∂μ := by
        rw [hu_eq]
        change ⟪sk.v₀ (sk.actIdx (idx t) n₀), cantorProj sk hC (sk.v₀ n₀)⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left,
          show ContinuousLinearMap.adjoint (cantorProj sk hC) = star (cantorProj sk hC) from rfl,
          cantorProj_star sk hC, inner_cantorProj_eq sk hC, ← integral_indicator hC]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ C <;> simp [hx, fiberKernel_def]
      have h3 : ⟪v, u⟫_ℂ = ∫ x, Set.indicator C (fun _ ↦ (1 : ℂ)) x *
          fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) ∂μ := by
        rw [hu_eq]
        change ⟪cantorProj sk hC (sk.v₀ n₀), sk.v₀ (sk.actIdx (idx t) n₀)⟫_ℂ = _
        rw [inner_cantorProj_eq sk hC, ← integral_indicator hC]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ C <;> simp [hx, fiberKernel_def]
      have h4 : ⟪v, v⟫_ℂ =
          ∫ x, Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀ ∂μ := by
        change ⟪cantorProj sk hC (sk.v₀ n₀), cantorProj sk hC (sk.v₀ n₀)⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left,
          show ContinuousLinearMap.adjoint (cantorProj sk hC) = star (cantorProj sk hC) from rfl,
          cantorProj_star sk hC]
        change ⟪(cantorProj sk hC * cantorProj sk hC) (sk.v₀ n₀), sk.v₀ n₀⟫_ℂ = _
        rw [cantorProj_mul sk hC hC,
          cantorProj_congr sk (hC.inter hC) hC (Set.inter_self C),
          inner_cantorProj_eq sk hC, ← integral_indicator hC]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ C <;> simp [hx, fiberKernel_def]
      change ((‖u - v‖ ^ 2 : ℝ) : ℂ) = _
      rw [hnorm, h1, h2, h3, h4]
      have hi1 := integral_sub (hker_int (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀))
        (hkerC_int (sk.actIdx (idx t) n₀) n₀)
      have hi2 := integral_sub ((hker_int (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀)).sub
        (hkerC_int (sk.actIdx (idx t) n₀) n₀)) (hkerC_int n₀ (sk.actIdx (idx t) n₀))
      have hi3 := integral_add
        (((hker_int (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀)).sub
          (hkerC_int (sk.actIdx (idx t) n₀) n₀)).sub (hkerC_int n₀ (sk.actIdx (idx t) n₀)))
        (hkerC_int n₀ n₀)
      simp only [Pi.sub_apply] at hi1 hi2 hi3
      exact (hi3.trans (by rw [hi2, hi1])).symm
    have hint_diff : ∀ t, IntegrableOn
        (fun x ↦ σ x m₀ (sk.actIdx (idx t) n₀) -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀) E μ := fun t ↦ by
      have hi1 : IntegrableOn (fun x ↦ σ x m₀ (sk.actIdx (idx t) n₀)) E μ := by
        simpa [gramForm_single] using integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (Finsupp.single m₀ 1) (Finsupp.single (sk.actIdx (idx t) n₀) 1)
      have hi2 : IntegrableOn (fun x ↦ σ x m₀ n₀) E μ := by
        simpa [gramForm_single] using integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (Finsupp.single m₀ 1) (Finsupp.single n₀ 1)
      have hi2C : IntegrableOn
          (fun x ↦ Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀) E μ :=
        hi2.bdd_mul (c := 1)
          (measurable_const.indicator hC).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ C <;> simp [hx])
      exact hi1.sub hi2C
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let M0 : ℝ := 1 + ∫ x, (fiberKernel sk x m₀ m₀).re ∂μ
    have hM0_pos : 0 < M0 := by
      have hnn : 0 ≤ ∫ x, (fiberKernel sk x m₀ m₀).re ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_goodFiber sk] with x hgood
        have h : (fiberKernel sk x m₀ m₀).re =
            ‖fiberSpanMap sk x (Finsupp.single m₀ 1)‖ ^ 2 := by
          simpa [gramForm_single] using
            (norm_sq_fiberSpanMap hgood (Finsupp.single m₀ 1)).symm
        rw [h]
        exact sq_nonneg _
      dsimp only [M0]; linarith
    let ε : ℝ := (δ / 2) / M0
    have hε_pos : 0 < ε := by positivity
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hL2_tend (ε * (δ / 2)) (by positivity)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hL2_small : ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2 < ε * (δ / 2) := by
      have h := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
      exact h
    have hintegrand_id : ∀ x, (hgood : GoodFiber sk x) →
        ((‖fiberOp sk x hgood (idx t) (fiberSpanVec sk x (Finsupp.single n₀ 1)) -
            Set.indicator C (fun _ ↦ (1 : ℂ)) x •
              fiberSpanVec sk x (Finsupp.single n₀ 1)‖ ^ 2 : ℝ) : ℂ) =
          fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
            Set.indicator C (fun _ ↦ (1 : ℂ)) x *
              fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
            Set.indicator C (fun _ ↦ (1 : ℂ)) x *
              fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
            Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀ := by
      intro x hgood
      let vn := fiberSpanVec sk x (Finsupp.single n₀ 1)
      let cC := Set.indicator C (fun _ ↦ (1 : ℂ)) x
      have hop : fiberOp sk x hgood (idx t) vn =
          fiberSpanVec sk x (Finsupp.single (sk.actIdx (idx t) n₀) 1) :=
        fiberOp_apply_single hgood (idx t) n₀
      have hsq :
          ((‖fiberOp sk x hgood (idx t) vn - cC • vn‖ ^ 2 : ℝ) : ℂ) =
            ⟪fiberOp sk x hgood (idx t) vn - cC • vn,
              fiberOp sk x hgood (idx t) vn - cC • vn⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
      change ((‖fiberOp sk x hgood (idx t) vn - cC • vn‖ ^ 2 : ℝ) : ℂ) = _
      rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right, hop,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_fiberSpanVec_eq_kernel hgood, inner_fiberSpanVec_eq_kernel hgood,
        inner_fiberSpanVec_eq_kernel hgood, inner_fiberSpanVec_eq_kernel hgood]
      by_cases hxC : x ∈ C <;> simp [cC, hxC]; ring
    have hpt_bd : ∀ᵐ x ∂μ.restrict E,
        ‖σ x m₀ (sk.actIdx (idx t) n₀) -
            Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀‖ ≤
          ε * (fiberKernel sk x m₀ m₀).re +
            ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
              Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re := by
      rw [ae_restrict_iff' hE]
      filter_upwards [ae_goodFiber sk] with x hgood hxE
      let Q := fiberCentralOp hgood (hσ_mem x hxE)
      let vm := fiberSpanVec sk x (Finsupp.single m₀ 1)
      let vn := fiberSpanVec sk x (Finsupp.single n₀ 1)
      let Δ := fiberOp sk x hgood (idx t) vn - Set.indicator C (fun _ ↦ (1 : ℂ)) x • vn
      have hdiff_eq : σ x m₀ (sk.actIdx (idx t) n₀) -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀ = ⟪Q vm, Δ⟫_ℂ := by
        have h1 : σ x m₀ (sk.actIdx (idx t) n₀) =
            ⟪Q vm, fiberOp sk x hgood (idx t) vn⟫_ℂ := by
          dsimp only [Q, vm, vn]
          rw [fiberOp_apply_single hgood (idx t) n₀,
            inner_fiberCentralOp_single hgood (hσ_mem x hxE)]
        have h2 : Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀ =
            ⟪Q vm, Set.indicator C (fun _ ↦ (1 : ℂ)) x • vn⟫_ℂ := by
          rw [inner_smul_right]
          by_cases hxC : x ∈ C
          · simp [hxC, Q, vm, vn, inner_fiberCentralOp_single hgood (hσ_mem x hxE)]
          · simp [hxC]
        rw [h1, h2, ← inner_sub_right]
      have hQ_le : ‖Q vm‖ ≤ ‖vm‖ := by
        calc ‖Q vm‖ ≤ ‖Q‖ * ‖vm‖ := Q.le_opNorm vm
          _ ≤ 1 * ‖vm‖ := mul_le_mul_of_nonneg_right
              (norm_fiberCentralOp_le hgood (hσ_mem x hxE)) (norm_nonneg _)
          _ = ‖vm‖ := one_mul _
      have hcs : ‖⟪Q vm, Δ⟫_ℂ‖ ≤ ‖vm‖ * ‖Δ‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hQ_le (norm_nonneg _))
      have ham : ‖vm‖ * ‖Δ‖ ≤ ε * ‖vm‖ ^ 2 + ε⁻¹ * ‖Δ‖ ^ 2 := by
        have hsq_nn : 0 ≤ (ε * ‖vm‖ - ‖Δ‖) ^ 2 := sq_nonneg _
        have h1 : 2 * (ε * ‖vm‖ * ‖Δ‖) ≤ (ε * ‖vm‖) ^ 2 + ‖Δ‖ ^ 2 := by
          nlinarith
        have h2 : ‖vm‖ * ‖Δ‖ ≤ (ε * ‖vm‖ ^ 2 + ε⁻¹ * ‖Δ‖ ^ 2) / 2 := by
          have h3 :
              ε⁻¹ * (2 * (ε * ‖vm‖ * ‖Δ‖)) ≤
                ε⁻¹ * ((ε * ‖vm‖) ^ 2 + ‖Δ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have hl : ε⁻¹ * (2 * (ε * ‖vm‖ * ‖Δ‖)) = 2 * (‖vm‖ * ‖Δ‖) := by
            field_simp [hε_pos.ne']
          have hr :
              ε⁻¹ * ((ε * ‖vm‖) ^ 2 + ‖Δ‖ ^ 2) =
                ε * ‖vm‖ ^ 2 + ε⁻¹ * ‖Δ‖ ^ 2 := by
            field_simp [hε_pos.ne']
          linarith
        have hpos_sum : 0 ≤ ε * ‖vm‖ ^ 2 + ε⁻¹ * ‖Δ‖ ^ 2 := by positivity
        linarith
      have hvm_sq : ‖vm‖ ^ 2 = (fiberKernel sk x m₀ m₀).re := by
        change ‖fiberSpanMap sk x (Finsupp.single m₀ 1)‖ ^ 2 = _
        simpa [gramForm_single] using norm_sq_fiberSpanMap hgood (Finsupp.single m₀ 1)
      have hΔ_sq : ‖Δ‖ ^ 2 =
          (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
            Set.indicator C (fun _ ↦ (1 : ℂ)) x *
              fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
            Set.indicator C (fun _ ↦ (1 : ℂ)) x *
              fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
            Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re := by
        have hid := congrArg Complex.re (hintegrand_id x hgood)
        simp only [Complex.ofReal_re] at hid
        exact hid
      rw [hdiff_eq, ← hvm_sq, ← hΔ_sq]
      exact hcs.trans ham
    have hre_Δ_int : Integrable (fun x ↦
        (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re) μ :=
      (((hker_int _ _).sub (hkerC_int _ _)).sub (hkerC_int _ _)).add (hkerC_int _ _) |>.re
    have hre_Δ_nn : 0 ≤ᵐ[μ] fun x ↦
        (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re := by
      filter_upwards [ae_goodFiber sk] with x hgood
      have hid := congrArg Complex.re (hintegrand_id x hgood)
      simp only [Complex.ofReal_re] at hid
      rw [← hid]
      exact sq_nonneg _
    have hre_vm_nn : 0 ≤ᵐ[μ] fun x ↦ (fiberKernel sk x m₀ m₀).re := by
      filter_upwards [ae_goodFiber sk] with x hgood
      have h : (fiberKernel sk x m₀ m₀).re =
          ‖fiberSpanMap sk x (Finsupp.single m₀ 1)‖ ^ 2 := by
        simpa [gramForm_single] using (norm_sq_fiberSpanMap hgood (Finsupp.single m₀ 1)).symm
      rw [h]
      exact sq_nonneg _
    have h_int_Δ_eq :
        ∫ x, (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
          Set.indicator C (fun _ ↦ (1 : ℂ)) x *
            fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
          Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re ∂μ =
          ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2 := by
      have hre := congrArg Complex.re (hL2_eq t)
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      exact integral_re ((((hker_int _ _).sub (hkerC_int _ _)).sub
        (hkerC_int _ _)).add (hkerC_int _ _))
    have hdist_calc :
        dist (∫ x in E, σ x m₀ (sk.actIdx (idx t) n₀) ∂μ)
          (∫ x in E, Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀ ∂μ) < δ := by
      rw [dist_eq_norm]
      have hi1 : IntegrableOn (fun x ↦ σ x m₀ (sk.actIdx (idx t) n₀)) E μ := by
        simpa [gramForm_single] using integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (Finsupp.single m₀ 1) (Finsupp.single (sk.actIdx (idx t) n₀) 1)
      have hi2 : IntegrableOn (fun x ↦ σ x m₀ n₀) E μ := by
        simpa [gramForm_single] using integrableOn_gramForm_sigma sk hE hσ hσ_mem
          (Finsupp.single m₀ 1) (Finsupp.single n₀ 1)
      have hi2C : IntegrableOn
          (fun x ↦ Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀) E μ :=
        hi2.bdd_mul (c := 1)
          (measurable_const.indicator hC).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ C <;> simp [hx])
      rw [← integral_sub hi1 hi2C]
      have hbound_int :
          ‖∫ x in E, (σ x m₀ (sk.actIdx (idx t) n₀) -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀) ∂μ‖ ≤
            ∫ x, (ε * (fiberKernel sk x m₀ m₀).re +
              ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
                Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                  fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
                Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                  fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
                Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                  fiberKernel sk x n₀ n₀).re) ∂μ := by
        have hrhs_int : Integrable (fun x ↦ ε * (fiberKernel sk x m₀ m₀).re +
            ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
              Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re) μ :=
          (hv_re_int.const_mul ε).add (hre_Δ_int.const_mul ε⁻¹)
        have hnn_all : 0 ≤ᵐ[μ] fun x ↦ ε * (fiberKernel sk x m₀ m₀).re +
            ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
              Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
              Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re := by
          filter_upwards [hre_vm_nn, hre_Δ_nn] with x h1 h2
          exact add_nonneg (mul_nonneg hε_pos.le h1) (mul_nonneg (by positivity) h2)
        calc ‖∫ x in E, (σ x m₀ (sk.actIdx (idx t) n₀) -
                Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀) ∂μ‖
            ≤ ∫ x in E, ‖σ x m₀ (sk.actIdx (idx t) n₀) -
                Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in E, (ε * (fiberKernel sk x m₀ m₀).re +
                ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
                  Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                    fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
                  Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                    fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
                  Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                    fiberKernel sk x n₀ n₀).re) ∂μ :=
              integral_mono_ae (hint_diff t).norm hrhs_int.integrableOn hpt_bd
          _ ≤ ∫ x, (ε * (fiberKernel sk x m₀ m₀).re +
                ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
                  Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                    fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
                  Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                    fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
                  Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                    fiberKernel sk x n₀ n₀).re) ∂μ :=
              setIntegral_le_integral hrhs_int hnn_all
      have hsplit_rhs :
          ∫ x, (ε * (fiberKernel sk x m₀ m₀).re +
              ε⁻¹ * (fiberKernel sk x (sk.actIdx (idx t) n₀) (sk.actIdx (idx t) n₀) -
                Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                  fiberKernel sk x (sk.actIdx (idx t) n₀) n₀ -
                Set.indicator C (fun _ ↦ (1 : ℂ)) x *
                  fiberKernel sk x n₀ (sk.actIdx (idx t) n₀) +
                Set.indicator C (fun _ ↦ (1 : ℂ)) x * fiberKernel sk x n₀ n₀).re) ∂μ =
            ε * ∫ x, (fiberKernel sk x m₀ m₀).re ∂μ +
              ε⁻¹ * ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2 := by
        rw [integral_add (hv_re_int.const_mul ε) (hre_Δ_int.const_mul ε⁻¹),
          integral_const_mul, integral_const_mul, h_int_Δ_eq]
      have hlt1 : ε * ∫ x, (fiberKernel sk x m₀ m₀).re ∂μ ≤ δ / 2 := by
        have hle : ∫ x, (fiberKernel sk x m₀ m₀).re ∂μ ≤ M0 := by
          dsimp only [M0]; linarith
        calc ε * ∫ x, (fiberKernel sk x m₀ m₀).re ∂μ
            ≤ ε * M0 := mul_le_mul_of_nonneg_left hle hε_pos.le
          _ = δ / 2 := by dsimp only [ε]; field_simp [hM0_pos.ne']
      have hlt2 : ε⁻¹ * ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2 < δ / 2 := by
        calc ε⁻¹ * ‖(sk.a₀ (idx t) - p) (sk.v₀ n₀)‖ ^ 2
            < ε⁻¹ * (ε * (δ / 2)) := mul_lt_mul_of_pos_left hL2_small (by positivity)
          _ = δ / 2 := by field_simp [hε_pos.ne']
      linarith
    exact hdist_calc
  simp_rw [hseq_eq] at ht_L
  have heq_main : ⟪p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ =
      ∫ x in E, Set.indicator C (fun _ ↦ (1 : ℂ)) x * σ x m₀ n₀ ∂μ :=
    tendsto_nhds_unique ht_L ht_int_R
  have hLHS : ∫ x in C, Set.indicator E (fun y ↦ σ y m₀ n₀) x ∂μ =
      ⟪p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ := by
    rw [heq_main, ← integral_indicator hE, ← integral_indicator hC]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxC : x ∈ C <;> by_cases hxE : x ∈ E <;> simp [hxC, hxE]
  have hRHS : ∫ x in C, (φ x : ℂ) * fiberKernel sk x m₀ n₀ ∂μ =
      ⟪p (P (sk.v₀ m₀)), sk.v₀ n₀⟫_ℂ := by
    change ∫ x in C, (φ x : ℂ) * fiberDensity sk.z sk.hz_proj sk.hz_comm
      μ (sk.v₀ m₀) (sk.v₀ n₀) x ∂μ = _
    exact (h_cyl (sk.v₀ m₀) (sk.v₀ n₀) m b).symm
  exact hLHS.trans hRHS.symm

theorem ae_isFactor_fiberAlg (sk : CountableSkeleton H N) :
    ∀ᵐ x ∂skMeasure sk, (fiberAlg (sk := sk) x).IsFactor := by
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have _ : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  let B := {p : CantorSpace × (ℕ → ℕ → ℂ) | IsFiberCentralMatrix sk p.1 p.2}
  obtain ⟨E, σ, hE, hσ, _, hdiff, hσ_mem_B⟩ :=
    measurable_selection_cantor_matrix μ (measurableSet_isFiberCentralMatrix sk)
  have hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x) := fun x hx ↦ hσ_mem_B x hx
  have hE_zero : μ E = 0 := by
    by_contra hne
    have hpos : 0 < μ E := pos_iff_ne_zero.mpr hne
    obtain ⟨φ, -, hφ_bd, hae⟩ := sigma_ae_eq_phi_mul_kernel sk hE hσ hσ_mem
    have hae_all : ∀ᵐ x ∂μ, GoodFiber sk x ∧
        ∀ m n : ℕ, Set.indicator E (fun y ↦ σ y m n) x =
          (φ x : ℂ) * fiberKernel sk x m n :=
      (ae_goodFiber sk).and (ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ hae m n)
    have hex : ∃ x ∈ E, GoodFiber sk x ∧
        ∀ m n : ℕ, σ x m n = (φ x : ℂ) * fiberKernel sk x m n := by
      by_contra hnot
      have hsub : E ⊆ {x | ¬ (GoodFiber sk x ∧
          ∀ m n : ℕ, Set.indicator E (fun y ↦ σ y m n) x =
            (φ x : ℂ) * fiberKernel sk x m n)} := fun x hxE hgood_eq ↦
        hnot ⟨x, hxE, hgood_eq.1, fun m n ↦ by simpa [hxE] using hgood_eq.2 m n⟩
      have hnull : μ E = 0 := measure_mono_null hsub hae_all
      exact hne hnull
    obtain ⟨x, hxE, hgood, hσ_eq⟩ := hex
    let Q := fiberCentralOp hgood (hσ_mem x hxE)
    have hQ_scalar :
        Q = (φ x : ℂ) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) := by
      refine fiberOp_ext_single fun m n ↦ ?_
      rw [inner_fiberCentralOp_single hgood (hσ_mem x hxE) m n, hσ_eq m n]
      change _ = ⟪(φ x : ℂ) • fiberSpanVec sk x (Finsupp.single m 1),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ
      rw [inner_smul_left, Complex.conj_ofReal, inner_fiberSpanVec_eq_kernel hgood]
    obtain ⟨m₀, hm₀⟩ := (hσ_mem x hxE).2.2.2.2.2.1
    have hprod_ne : (φ x : ℂ) * fiberKernel sk x m₀ m₀ ≠ 0 := by
      rwa [← hσ_eq m₀ m₀]
    have hφ_ne : φ x ≠ 0 := fun h0 ↦ by simp [h0] at hprod_ne
    have hker_ne : fiberKernel sk x m₀ m₀ ≠ 0 := fun h0 ↦ by simp [h0] at hprod_ne
    have hQ_idem : Q * Q = Q := fiberCentralOp_mul hgood (hσ_mem x hxE)
    rw [hQ_scalar] at hQ_idem
    let vm₀ := fiberSpanVec sk x (Finsupp.single m₀ 1)
    have hvm₀_ne : vm₀ ≠ 0 := fun h0 ↦ by
      have hi : ⟪vm₀, vm₀⟫_ℂ = 0 := by rw [h0, inner_zero_left]
      rw [inner_fiberSpanVec_eq_kernel hgood] at hi
      exact hker_ne hi
    have happly := congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦ T vm₀)
      hQ_idem
    change (φ x : ℂ) • ((φ x : ℂ) • vm₀) = (φ x : ℂ) • vm₀ at happly
    rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at happly
    rcases happly with hscalar | hvm_zero
    · have hφ_one : φ x = 1 := by
        have hsq : (φ x : ℂ) * (φ x : ℂ) - (φ x : ℂ) = 0 := hscalar
        have hreal : φ x * φ x - φ x = 0 := by exact_mod_cast hsq
        have hfact : φ x * (φ x - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h0 | h1
        · exact absurd h0 hφ_ne
        · linarith
      obtain ⟨m₁, hm₁⟩ := (hσ_mem x hxE).2.2.2.2.2.2
      exact hm₁ (by rw [hσ_eq m₁ m₁, hφ_one, Complex.ofReal_one, one_mul])
    · exact hvm₀_ne hvm_zero
  have hproj_null : μ (Prod.fst '' B) = 0 := by
    have htm : μ (toMeasurable μ (Prod.fst '' B)) = 0 := by
      have h1 : μ (toMeasurable μ (Prod.fst '' B)) ≤
          μ (toMeasurable μ (Prod.fst '' B) \ E) + μ E :=
        measure_mono (Set.subset_sdiff_union _ _) |>.trans (measure_union_le _ _)
      rw [hdiff, hE_zero, zero_add] at h1
      exact nonpos_iff_eq_zero.mp h1
    exact measure_mono_null (subset_toMeasurable μ (Prod.fst '' B)) htm
  have hae_not : ∀ᵐ x ∂μ, x ∉ Prod.fst '' B := by
    rw [ae_iff]
    convert hproj_null using 2
    ext x
    simp
  filter_upwards [ae_goodFiber sk, hae_not] with x hgood hx_not
  by_contra hnot
  obtain ⟨c, hc⟩ := exists_isFiberCentralMatrix_of_not_isFactor hgood hnot
  exact hx_not ⟨(x, c), hc, rfl⟩

end FiberFactorDisint

end VonNeumannAlgebra
