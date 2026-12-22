module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyDistortion

/-!
# Invariant Probability Measure and Ergodicity for Induced Rauzy–Veech Maps

Given an irreducible IET permutation pair `π` on a finite alphabet `𝒜` (`2 ≤ Fintype.card 𝒜`)
and a neat positive Rauzy–Veech loop `γ₀` (`fvPathPerm γ₀ π = π`, all entries of
`fvPathMat γ₀ π` strictly positive, `IsUnbordered γ₀`), this module constructs the canonical
absolutely continuous invariant probability measure `rvInvMeasure π γ₀` (`ν₀`) for the
first-return induced map `rvInducedMap π γ₀` on `Δ₀ = rvSimplexCyl π γ₀`, and proves:
- `Dynamics.exists_rvInvDensity`: existence of a strictly positive, bounded, Lipschitz fixed point
  of the Ruelle–Perron–Frobenius transfer operator via Cesàro averages and Arzelà–Ascoli.
- `Dynamics.measurePreserving_rvInducedMap_rvInvMeasure`: `MeasurePreserving F ν₀ ν₀`.
- `Dynamics.dist_le_of_mem_rvSimplexCyl_firstReturnList`: exponential projective diameter decay
  in the oscillation metric `rvOsc`.
- `Dynamics.ergodic_rvInducedMap_rvInvMeasure`: `Ergodic (rvInducedMap π γ₀) (rvInvMeasure π γ₀)`.
- `Dynamics.integrable_rvInducedRoof_rvInvMeasure`,
  `Dynamics.integrable_log_opNorm_rvInducedMat_rvInvMeasure`,
  `Dynamics.integrable_log_opNorm_rvInducedMatInv_rvInvMeasure`, and
  `Dynamics.integral_rvInducedRoof_rvInvMeasure_pos`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped Matrix ENNReal

namespace Dynamics

section TransferOperator

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Real-valued Ruelle–Perron–Frobenius transfer operator for the induced Rauzy–Veech map. -/
noncomputable def rvTransferOp (π : PermPair 𝒜) (γ₀ : List Bool)
    (f : (𝒜 → ℝ) → ℝ) (y : 𝒜 → ℝ) : ℝ :=
  ∑' η : FirstReturnWord π γ₀, rvJac π η.val y * f (rvProjAction (rvPathMatReal η.val π) y)

lemma rvTransferOp_def (π : PermPair 𝒜) (γ₀ : List Bool) (f : (𝒜 → ℝ) → ℝ) (y : 𝒜 → ℝ) :
    rvTransferOp π γ₀ f y =
      ∑' η : FirstReturnWord π γ₀, rvJac π η.val y * f (rvProjAction (rvPathMatReal η.val π) y) :=
  rfl

@[simp] lemma rvTransferOp_zero (π : PermPair 𝒜) (γ₀ : List Bool) (y : 𝒜 → ℝ) :
    rvTransferOp π γ₀ 0 y = 0 := by
  simp [rvTransferOp_def]

/-- `n`-th iterate of the transfer operator applied to the constant function `1`. -/
noncomputable def rvTransferOne (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ) (y : 𝒜 → ℝ) : ℝ :=
  ∑' ws : FirstReturnList π γ₀ n, rvJac π ws.val.flatten y

lemma rvTransferOne_def (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ) (y : 𝒜 → ℝ) :
    rvTransferOne π γ₀ n y = ∑' ws : FirstReturnList π γ₀ n, rvJac π ws.val.flatten y := rfl

/-- `N`-th Cesàro average of `rvTransferOne π γ₀ n` over `0 ≤ n ≤ N`. -/
noncomputable def rvCesaro (π : PermPair 𝒜) (γ₀ : List Bool) (N : ℕ) (y : 𝒜 → ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ n y

lemma rvCesaro_def (π : PermPair 𝒜) (γ₀ : List Bool) (N : ℕ) (y : 𝒜 → ℝ) :
    rvCesaro π γ₀ N y =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ n y := rfl

lemma rvTransferOne_bounds {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    (rvDistConst π γ₀)⁻¹ ≤ rvTransferOne π γ₀ n y ∧
      rvTransferOne π γ₀ n y ≤ rvDistConst π γ₀ := by
  have hs := summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb n hy
  exact ⟨hs.2.1, hs.2.2⟩

lemma rvTransferOne_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    rvTransferOne π γ₀ 0 y = 1 := by
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  rw [rvTransferOne_def]
  let ws₀ : FirstReturnList π γ₀ 0 := ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  rw [tsum_eq_single ws₀ fun ws hne ↦
    absurd (Subtype.ext (List.eq_nil_of_length_eq_zero ws.property.1)) hne]
  exact rvJac_nil hyS

lemma rvTransferOp_rvTransferOne {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    rvTransferOp π γ₀ (rvTransferOne π γ₀ n) y = rvTransferOne π γ₀ (n + 1) y := by
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  rw [rvTransferOp_def, rvTransferOne_def]
  have hterm : ∀ η : FirstReturnWord π γ₀,
      rvJac π η.val y * rvTransferOne π γ₀ n (rvProjAction (rvPathMatReal η.val π) y) =
        ∑' t : FirstReturnList π γ₀ n, rvJac π (t.val.flatten ++ η.val) y := by
    intro η
    rw [rvTransferOne_def, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    exact (rvJac_append hπ hm (rvPathPerm_flatten_firstReturnList t.property.2) hyS.1).symm
  simp_rw [hterm]
  have hsumm_next := (summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb (n + 1) hy).1
  let heq_equiv : FirstReturnWord π γ₀ × FirstReturnList π γ₀ n ≃
      FirstReturnList π γ₀ (n + 1) :=
    (Equiv.prodComm _ _).trans (firstReturnListSnocEquiv π γ₀ n)
  have hsumm_prod : Summable (fun p : FirstReturnWord π γ₀ × FirstReturnList π γ₀ n ↦
      rvJac π (p.2.val.flatten ++ p.1.val) y) := by
    refine (heq_equiv.summable_iff.mpr hsumm_next).congr fun p ↦ ?_
    simp [heq_equiv, firstReturnListSnocEquiv_val, List.flatten_append]
  rw [← hsumm_prod.tsum_prod, ← heq_equiv.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp [heq_equiv, firstReturnListSnocEquiv_val, List.flatten_append]

lemma rvTransferOne_lipschitz {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    |rvTransferOne π γ₀ n x - rvTransferOne π γ₀ n y| ≤
      rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖ := by
  have hsx := summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb n hx
  have hsy := summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb n hy
  rw [rvTransferOne_def, rvTransferOne_def, ← hsx.1.tsum_sub hsy.1]
  have hdom : Summable fun ws : FirstReturnList π γ₀ n ↦
      rvJacLipConst π γ₀ * rvJac π ws.val.flatten y * ‖x - y‖ := by
    have h1 := (hsy.1.mul_left (rvJacLipConst π γ₀)).mul_right ‖x - y‖
    simpa [mul_assoc] using h1
  have habs_summ : Summable fun ws : FirstReturnList π γ₀ n ↦
      |rvJac π ws.val.flatten x - rvJac π ws.val.flatten y| :=
    hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun ws ↦
      abs_rvJac_sub_le hπ hm hγ₀_pos ws.val.flatten hx hy
  have hnorm_summ : Summable fun ws : FirstReturnList π γ₀ n ↦
      ‖rvJac π ws.val.flatten x - rvJac π ws.val.flatten y‖ := by
    simpa only [Real.norm_eq_abs] using habs_summ
  have htri : |∑' ws : FirstReturnList π γ₀ n, (rvJac π ws.val.flatten x -
      rvJac π ws.val.flatten y)| ≤
      ∑' ws : FirstReturnList π γ₀ n, |rvJac π ws.val.flatten x - rvJac π ws.val.flatten y| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_summ).trans_eq (tsum_congr fun _ ↦ Real.norm_eq_abs _)
  calc |∑' ws : FirstReturnList π γ₀ n, (rvJac π ws.val.flatten x - rvJac π ws.val.flatten y)|
      ≤ ∑' ws : FirstReturnList π γ₀ n, |rvJac π ws.val.flatten x - rvJac π ws.val.flatten y| :=
          htri
    _ ≤ ∑' ws : FirstReturnList π γ₀ n,
          rvJacLipConst π γ₀ * rvJac π ws.val.flatten y * ‖x - y‖ :=
        habs_summ.tsum_le_tsum (fun ws ↦ abs_rvJac_sub_le hπ hm hγ₀_pos ws.val.flatten hx hy) hdom
    _ = rvJacLipConst π γ₀ *
          (∑' ws : FirstReturnList π γ₀ n, rvJac π ws.val.flatten y) * ‖x - y‖ := by
        rw [tsum_mul_right, tsum_mul_left]
    _ ≤ rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖ := by
        have hL_nn := (rvJacLipConst_pos hπ hm γ₀).le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsy.2.2 hL_nn) (norm_nonneg _)

lemma lintegral_rvTransferOne_eq_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (rvTransferOne π γ₀ n y) ∂(rvRefMeasure π γ₀) = 1 := by
  have hae := ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀
  have hcongr : ∫⁻ y, ENNReal.ofReal (rvTransferOne π γ₀ n y) ∂(rvRefMeasure π γ₀) =
      ∫⁻ y, ∑' ws : FirstReturnList π γ₀ n,
        ENNReal.ofReal (rvJac π ws.val.flatten y) ∂(rvRefMeasure π γ₀) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    have hs := (summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb n (subset_closure hy)).1
    exact ENNReal.ofReal_tsum_of_nonneg (fun ws ↦ rvJac_nonneg _ hy.1.1) hs
  rw [hcongr, lintegral_tsum (f := fun (ws : FirstReturnList π γ₀ n) y ↦
      ENNReal.ofReal (rvJac π ws.val.flatten y)) fun ws ↦
    (ENNReal.measurable_ofReal.comp (measurable_rvJac π _)).aemeasurable]
  simp_rw [← fun ws : FirstReturnList π γ₀ n ↦
    rvRefMeasure_rvSimplexCyl_append hπ hm
      (rvPathPerm_flatten_firstReturnList ws.property.2)
      (rvSimplexCyl_firstReturnList_subset hπ hm ws)]
  exact rvRefMeasure_rvSimplexCyl_firstReturnList_sum hπ hm hunb n

lemma rvTransferOp_summable_of_bounded {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {f : (𝒜 → ℝ) → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ z ∈ closure (rvSimplexCyl π γ₀), |f z| ≤ C)
    {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    Summable fun η : FirstReturnWord π γ₀ ↦
      rvJac π η.val y * f (rvProjAction (rvPathMatReal η.val π) y) := by
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  let heq : FirstReturnWord π γ₀ ≃ FirstReturnList π γ₀ 1 :=
    { toFun := fun η ↦ ⟨[η.val], rfl, fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact η.property⟩
      invFun := fun ws ↦
        match h : ws.val with
        | [η] => ⟨η, ws.property.2 η (by simp [h])⟩
        | [] => (by have hl := ws.property.1; simp [h] at hl : False).elim
        | _ :: _ :: _ => (by have hl := ws.property.1; simp [h] at hl : False).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun ws ↦ by
        rcases ws with ⟨l, hl, _⟩
        match l with
        | [_] => rfl
        | [] => simp at hl
        | _ :: _ :: _ => simp at hl }
  have hsumm1 : Summable fun η : FirstReturnWord π γ₀ ↦ rvJac π η.val y := by
    refine (heq.summable_iff.mpr
      (summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb 1 hy).1).congr fun η ↦ ?_
    simp [heq]
  refine (hsumm1.mul_right C).of_norm_bounded fun η ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rvJac_nonneg _ hyS.1)]
  exact mul_le_mul_of_nonneg_left
    (hf _ (rvProjAction_mapsTo_closure_rvSimplexCyl hπ hm hγ₀_pos η.property.1 η.property.2.1 hy))
    (rvJac_nonneg _ hyS.1)

lemma rvTransferOp_tsum_jac_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    ∑' η : FirstReturnWord π γ₀, rvJac π η.val y ≤ rvDistConst π γ₀ := by
  let heq : FirstReturnWord π γ₀ ≃ FirstReturnList π γ₀ 1 :=
    { toFun := fun η ↦ ⟨[η.val], rfl, fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact η.property⟩
      invFun := fun ws ↦
        match h : ws.val with
        | [η] => ⟨η, ws.property.2 η (by simp [h])⟩
        | [] => (by have hl := ws.property.1; simp [h] at hl : False).elim
        | _ :: _ :: _ => (by have hl := ws.property.1; simp [h] at hl : False).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun ws ↦ by
        rcases ws with ⟨l, hl, _⟩
        match l with
        | [_] => rfl
        | [] => simp at hl
        | _ :: _ :: _ => simp at hl }
  have h2 := (summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb 1 hy).2.2
  rw [← heq.tsum_eq] at h2
  simpa [heq] using h2

lemma rvCesaro_bounds {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (N : ℕ) {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    (rvDistConst π γ₀)⁻¹ ≤ rvCesaro π γ₀ N y ∧ rvCesaro π γ₀ N y ≤ rvDistConst π γ₀ := by
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [rvCesaro_def]
  constructor
  · rw [le_inv_mul_iff₀ hNpos]
    calc ((N + 1 : ℕ) : ℝ) * (rvDistConst π γ₀)⁻¹
        = ∑ _n ∈ Finset.range (N + 1), (rvDistConst π γ₀)⁻¹ := by simp [Finset.sum_const]
      _ ≤ ∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ n y :=
          Finset.sum_le_sum fun n _ ↦ (rvTransferOne_bounds hπ hm hγ₀_pos hunb n hy).1
  · rw [inv_mul_le_iff₀ hNpos]
    calc ∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ n y
        ≤ ∑ _n ∈ Finset.range (N + 1), rvDistConst π γ₀ :=
          Finset.sum_le_sum fun n _ ↦ (rvTransferOne_bounds hπ hm hγ₀_pos hunb n hy).2
      _ = ((N + 1 : ℕ) : ℝ) * rvDistConst π γ₀ := by simp [Finset.sum_const]

lemma rvCesaro_lipschitz {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (N : ℕ) {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    |rvCesaro π γ₀ N x - rvCesaro π γ₀ N y| ≤
      rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖ := by
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hEq : rvCesaro π γ₀ N x - rvCesaro π γ₀ N y =
      ((N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ n ∈ Finset.range (N + 1), (rvTransferOne π γ₀ n x - rvTransferOne π γ₀ n y) := by
    simp only [rvCesaro_def, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  calc ((N + 1 : ℕ) : ℝ)⁻¹ *
        |∑ n ∈ Finset.range (N + 1), (rvTransferOne π γ₀ n x - rvTransferOne π γ₀ n y)|
      ≤ ((N + 1 : ℕ) : ℝ)⁻¹ *
          ∑ n ∈ Finset.range (N + 1), |rvTransferOne π γ₀ n x - rvTransferOne π γ₀ n y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ *
          ∑ _n ∈ Finset.range (N + 1), rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ ↦ rvTransferOne_lipschitz hπ hm hγ₀_pos hunb n hx hy)
          (inv_nonneg.mpr hNpos.le)
    _ = rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hNpos.ne', one_mul]

lemma abs_rvTransferOp_rvCesaro_sub_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (N : ℕ) {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    |rvTransferOp π γ₀ (rvCesaro π γ₀ N) y - rvCesaro π γ₀ N y| ≤
      2 * rvDistConst π γ₀ / ((N + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  have hP_ces : rvTransferOp π γ₀ (rvCesaro π γ₀ N) y =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ (n + 1) y := by
    rw [rvTransferOp_def]
    have hterm : ∀ η : FirstReturnWord π γ₀,
        rvJac π η.val y * rvCesaro π γ₀ N (rvProjAction (rvPathMatReal η.val π) y) =
          ((N + 1 : ℕ) : ℝ)⁻¹ *
            ∑ n ∈ Finset.range (N + 1),
              rvJac π η.val y * rvTransferOne π γ₀ n (rvProjAction (rvPathMatReal η.val π) y) := by
      intro η
      rw [rvCesaro_def, ← mul_assoc, mul_comm (rvJac π η.val y), mul_assoc, Finset.mul_sum]
    simp_rw [hterm]
    rw [tsum_mul_left]
    congr 1
    have hsumm_n : ∀ n ∈ Finset.range (N + 1),
        Summable fun η : FirstReturnWord π γ₀ ↦
          rvJac π η.val y * rvTransferOne π γ₀ n (rvProjAction (rvPathMatReal η.val π) y) := by
      intro n _
      exact rvTransferOp_summable_of_bounded hπ hm hγ₀_pos hunb hD_pos.le
        (fun z hz ↦ by
          have hb := rvTransferOne_bounds hπ hm hγ₀_pos hunb n hz
          rw [abs_of_nonneg (le_trans (inv_nonneg.mpr hD_pos.le) hb.1)]
          exact hb.2)
        hy
    rw [Summable.tsum_finsetSum hsumm_n]
    refine Finset.sum_congr rfl fun n _ ↦ rvTransferOp_rvTransferOne hπ hm hγ₀_pos hunb n hy
  rw [hP_ces]
  have htel : (∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ (n + 1) y) -
      (∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ n y) =
      rvTransferOne π γ₀ (N + 1) y - rvTransferOne π γ₀ 0 y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub (fun n ↦ rvTransferOne π γ₀ n y) (N + 1)
  have hEq : ((N + 1 : ℕ) : ℝ)⁻¹ *
        (∑ n ∈ Finset.range (N + 1), rvTransferOne π γ₀ (n + 1) y) - rvCesaro π γ₀ N y =
      ((N + 1 : ℕ) : ℝ)⁻¹ * (rvTransferOne π γ₀ (N + 1) y - rvTransferOne π γ₀ 0 y) := by
    rw [rvCesaro_def, ← mul_sub, htel]
  rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr hNpos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
  have hb1 := rvTransferOne_bounds hπ hm hγ₀_pos hunb (N + 1) hy
  have hb0 := rvTransferOne_bounds hπ hm hγ₀_pos hunb 0 hy
  have h1_nn : 0 ≤ rvTransferOne π γ₀ (N + 1) y := le_trans (inv_nonneg.mpr hD_pos.le) hb1.1
  have h0_nn : 0 ≤ rvTransferOne π γ₀ 0 y := le_trans (inv_nonneg.mpr hD_pos.le) hb0.1
  rw [abs_le]
  constructor <;> linarith [hb1.2, hb0.2]

lemma lintegral_rvCesaro_eq_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) (N : ℕ) :
    ∫⁻ y, ENNReal.ofReal (rvCesaro π γ₀ N y) ∂(rvRefMeasure π γ₀) = 1 := by
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  have hae : ∀ᵐ y ∂(rvRefMeasure π γ₀), y ∈ closure (rvSimplexCyl π γ₀) := by
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with y hy using subset_closure hy
  have hcongr : ∫⁻ y, ENNReal.ofReal (rvCesaro π γ₀ N y) ∂(rvRefMeasure π γ₀) =
      ∫⁻ y, ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹) *
        ∑ n ∈ Finset.range (N + 1),
          ENNReal.ofReal (rvTransferOne π γ₀ n y) ∂(rvRefMeasure π γ₀) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [rvCesaro_def, ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦
        le_trans (inv_nonneg.mpr hD_pos.le) (rvTransferOne_bounds hπ hm hγ₀_pos hunb n hy).1]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hae_meas : ∀ n : ℕ,
      AEMeasurable (fun y ↦ ENNReal.ofReal (rvTransferOne π γ₀ n y)) (rvRefMeasure π γ₀) := by
    intro n
    have hcongr_n : (fun y ↦ ENNReal.ofReal (rvTransferOne π γ₀ n y)) =ᵐ[rvRefMeasure π γ₀]
        fun y ↦ ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y) := by
      filter_upwards [hae] with y hy
      have hs := (summable_rvJac_firstReturnList hπ hm hγ₀_pos hunb n hy).1
      have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
      exact ENNReal.ofReal_tsum_of_nonneg (fun ws ↦ rvJac_nonneg _ hyS.1) hs
    exact (Measurable.tsum fun ws ↦
      ENNReal.measurable_ofReal.comp (measurable_rvJac π _)).aemeasurable.congr hcongr_n.symm
  have hsum : ∀ s : Finset ℕ,
      ∫⁻ y, ∑ n ∈ s, ENNReal.ofReal (rvTransferOne π γ₀ n y) ∂(rvRefMeasure π γ₀) =
        ∑ n ∈ s, ∫⁻ y, ENNReal.ofReal (rvTransferOne π γ₀ n y) ∂(rvRefMeasure π γ₀) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left' (hae_meas a), ih]
  rw [hsum (Finset.range (N + 1))]
  simp_rw [lintegral_rvTransferOne_eq_one hπ hm hγ₀_pos hunb]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
    inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]

/-- Exact duality of the `ENNReal`-valued transfer operator with `rvInducedMap` under
`rvRefMeasure π γ₀`. -/
lemma lintegral_rvTransferOp_ennreal {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hunb : IsUnbordered γ₀)
    {f : (𝒜 → ℝ) → ℝ≥0∞} (hf : Measurable f) {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    ∫⁻ y in S,
      (∑' η : FirstReturnWord π γ₀,
        ENNReal.ofReal (rvJac π η.val y) * f (rvProjAction (rvPathMatReal η.val π) y))
      ∂(rvRefMeasure π γ₀) =
    ∫⁻ x in rvInducedMap π γ₀ ⁻¹' S, f x ∂(rvRefMeasure π γ₀) := by
  have hγ₀_ne : γ₀ ≠ [] := hunb.1
  have hF_meas : Measurable (rvInducedMap π γ₀) := measurable_rvInducedMap hπ hm hγ₀_ne
  rw [lintegral_tsum (f := fun (η : FirstReturnWord π γ₀) y ↦
        ENNReal.ofReal (rvJac π η.val y) * f (rvProjAction (rvPathMatReal η.val π) y)) fun η ↦
      ((ENNReal.measurable_ofReal.comp (measurable_rvJac π _)).mul
        (hf.comp (measurable_rvProjAction _))).aemeasurable]
  have hbranch : ∀ η : FirstReturnWord π γ₀,
      ∫⁻ y in S, ENNReal.ofReal (rvJac π η.val y) *
        f (rvProjAction (rvPathMatReal η.val π) y) ∂(rvRefMeasure π γ₀) =
      ∫⁻ x in rvSimplexCyl π (η.val ++ γ₀),
        (rvInducedMap π γ₀ ⁻¹' S).indicator f x ∂(rvRefMeasure π γ₀) := by
    intro η
    set T := rvProjAction (rvPathMatReal η.val π)
    have hsub : rvSimplexCyl π (η.val ++ γ₀) ⊆ rvSimplexCyl π γ₀ := by
      obtain ⟨σ, hσ⟩ := η.property.1
      intro x hx
      refine ⟨hx.1, ?_⟩
      rw [← hσ, List.append_assoc] at hx
      exact rvCylinder_append_subset hπ hm γ₀ _ hx.2
    have hmap := map_withDensity_rvJac_rvRefMeasure hπ hm η.property.2.1 hsub
    have hg_meas : Measurable ((rvInducedMap π γ₀ ⁻¹' S).indicator f) :=
      hf.indicator (hF_meas hS)
    have hJ_meas : Measurable (fun y ↦ ENNReal.ofReal (rvJac π η.val y)) :=
      ENNReal.measurable_ofReal.comp (measurable_rvJac π _)
    have hrhs : ∫⁻ x in rvSimplexCyl π (η.val ++ γ₀),
        (rvInducedMap π γ₀ ⁻¹' S).indicator f x ∂(rvRefMeasure π γ₀) =
        ∫⁻ y, ENNReal.ofReal (rvJac π η.val y) *
          (rvInducedMap π γ₀ ⁻¹' S).indicator f (T y) ∂(rvRefMeasure π γ₀) := by
      rw [← hmap, lintegral_map hg_meas (measurable_rvProjAction _)]
      exact lintegral_withDensity_eq_lintegral_mul _ hJ_meas
        (hg_meas.comp (measurable_rvProjAction _))
    rw [hrhs, ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with y hy
    have hFy : rvInducedMap π γ₀ (T y) = y :=
      (rvInducedMap_projAction hπ hm hγ₀_ne η.property hy).1
    by_cases hyS : y ∈ S
    · have hmem : T y ∈ rvInducedMap π γ₀ ⁻¹' S := by simp [hFy, hyS]
      simp [Set.indicator_of_mem hyS, Set.indicator_of_mem hmem]
    · have hnot : T y ∉ rvInducedMap π γ₀ ⁻¹' S := by simp [hFy, hyS]
      simp [Set.indicator_of_notMem hyS, Set.indicator_of_notMem hnot]
  simp_rw [hbranch]
  have hdisj : Pairwise fun η₁ η₂ : FirstReturnWord π γ₀ ↦
      Disjoint (rvSimplexCyl π (η₁.val ++ γ₀)) (rvSimplexCyl π (η₂.val ++ γ₀)) :=
    fun η₁ η₂ hne ↦ rvSimplexCyl_firstReturn_disjoint hπ hm hγ₀_ne η₁.property η₂.property
      (fun h ↦ hne (Subtype.ext h))
  rw [← lintegral_iUnion (fun η ↦ measurableSet_rvSimplexCyl hπ hm _) hdisj]
  have hnull : rvRefMeasure π γ₀
      (⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.val ++ γ₀))ᶜ = 0 := by
    rw [rvRefMeasure_def, smul_apply,
      Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
    have hset : (⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.val ++ γ₀))ᶜ ∩
        rvSimplexCyl π γ₀ =
        rvSimplexCyl π γ₀ \
          ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀) := by
      ext x; simp [and_comm]
    rw [hset, ae_exists_firstReturnWord_rvSimplexCyl hπ hm hunb, smul_zero]
  rw [← lintegral_indicator
      (MeasurableSet.iUnion fun η : FirstReturnWord π γ₀ ↦ measurableSet_rvSimplexCyl hπ hm _),
    lintegral_congr_ae (by
      filter_upwards [ae_iff.mpr hnull] with x hx
      exact Set.indicator_of_mem hx _),
    lintegral_indicator (hF_meas hS)]

lemma rvTransferOp_tendsto_of_uniform {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {g : ℕ → (𝒜 → ℝ) → ℝ} {ρ : (𝒜 → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k z, z ∈ closure (rvSimplexCyl π γ₀) → |g k z| ≤ C)
    (hρ : ∀ z, z ∈ closure (rvSimplexCyl π γ₀) → |ρ z| ≤ C)
    (hunif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ z ∈ closure (rvSimplexCyl π γ₀), |g k z - ρ z| < ε)
    {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    Tendsto (fun k ↦ rvTransferOp π γ₀ (g k) y) atTop (𝓝 (rvTransferOp π γ₀ ρ y)) := by
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  set D₀ : ℝ := rvDistConst π γ₀
  have hD_pos : 0 < D₀ := rvDistConst_pos hπ hm γ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hunif (ε / (D₀ + 1)) (by positivity)
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have hs1 := rvTransferOp_summable_of_bounded hπ hm hγ₀_pos hunb hC (hg k) hy
  have hs2 := rvTransferOp_summable_of_bounded hπ hm hγ₀_pos hunb hC hρ hy
  rw [Real.dist_eq, rvTransferOp_def, rvTransferOp_def, ← hs1.tsum_sub hs2]
  have heq_sub : ∀ η : FirstReturnWord π γ₀,
      rvJac π η.val y * g k (rvProjAction (rvPathMatReal η.val π) y) -
        rvJac π η.val y * ρ (rvProjAction (rvPathMatReal η.val π) y) =
      rvJac π η.val y * (g k (rvProjAction (rvPathMatReal η.val π) y) -
        ρ (rvProjAction (rvPathMatReal η.val π) y)) := fun η ↦ (mul_sub _ _ _).symm
  simp_rw [heq_sub]
  have hjac_summ : Summable fun η : FirstReturnWord π γ₀ ↦ rvJac π η.val y := by
    simpa using rvTransferOp_summable_of_bounded hπ hm hγ₀_pos hunb zero_le_one
      (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by norm_num) hy
  have hdom : Summable fun η : FirstReturnWord π γ₀ ↦ rvJac π η.val y * (ε / (D₀ + 1)) :=
    hjac_summ.mul_right _
  have habs_le : ∀ η : FirstReturnWord π γ₀,
      |rvJac π η.val y * (g k (rvProjAction (rvPathMatReal η.val π) y) -
          ρ (rvProjAction (rvPathMatReal η.val π) y))| ≤
        rvJac π η.val y * (ε / (D₀ + 1)) := by
    intro η
    have hTy := rvProjAction_mapsTo_closure_rvSimplexCyl hπ hm hγ₀_pos η.property.1 η.property.2.1
        hy
    rw [abs_mul, abs_of_nonneg (rvJac_nonneg _ hyS.1)]
    exact mul_le_mul_of_nonneg_left (hN₀ k hk _ hTy).le (rvJac_nonneg _ hyS.1)
  have habs_summ : Summable fun η : FirstReturnWord π γ₀ ↦
      |rvJac π η.val y * (g k (rvProjAction (rvPathMatReal η.val π) y) -
          ρ (rvProjAction (rvPathMatReal η.val π) y))| :=
    hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le
  have hnorm_summ : Summable fun η : FirstReturnWord π γ₀ ↦
      ‖rvJac π η.val y * (g k (rvProjAction (rvPathMatReal η.val π) y) -
          ρ (rvProjAction (rvPathMatReal η.val π) y))‖ := by
    simpa only [Real.norm_eq_abs] using habs_summ
  have htri : |∑' η : FirstReturnWord π γ₀, rvJac π η.val y *
          (g k (rvProjAction (rvPathMatReal η.val π) y) -
            ρ (rvProjAction (rvPathMatReal η.val π) y))| ≤
      ∑' η : FirstReturnWord π γ₀,
        |rvJac π η.val y * (g k (rvProjAction (rvPathMatReal η.val π) y) -
          ρ (rvProjAction (rvPathMatReal η.val π) y))| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_summ).trans_eq (tsum_congr fun _ ↦ Real.norm_eq_abs _)
  calc |∑' η : FirstReturnWord π γ₀, rvJac π η.val y *
          (g k (rvProjAction (rvPathMatReal η.val π) y) -
            ρ (rvProjAction (rvPathMatReal η.val π) y))|
      ≤ ∑' η : FirstReturnWord π γ₀,
          |rvJac π η.val y * (g k (rvProjAction (rvPathMatReal η.val π) y) -
            ρ (rvProjAction (rvPathMatReal η.val π) y))| := htri
    _ ≤ ∑' η : FirstReturnWord π γ₀, rvJac π η.val y * (ε / (D₀ + 1)) :=
        habs_summ.tsum_le_tsum habs_le hdom
    _ = (∑' η : FirstReturnWord π γ₀, rvJac π η.val y) * (ε / (D₀ + 1)) := tsum_mul_right
    _ ≤ D₀ * (ε / (D₀ + 1)) :=
        mul_le_mul_of_nonneg_right (rvTransferOp_tsum_jac_le hπ hm hγ₀_pos hunb hy) (by positivity)
    _ < (D₀ + 1) * (ε / (D₀ + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Existence of an Invariant Lipschitz Density** via Cesàro averages and Arzelà–Ascoli
on the compact closure `closure Δ₀`. -/
theorem exists_rvInvDensity {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∃ ρ : (𝒜 → ℝ) → ℝ,
      Measurable ρ ∧
      (∀ y ∈ closure (rvSimplexCyl π γ₀),
        (rvDistConst π γ₀)⁻¹ ≤ ρ y ∧ ρ y ≤ rvDistConst π γ₀) ∧
      (∀ y ∉ closure (rvSimplexCyl π γ₀), ρ y = 0) ∧
      (∀ x ∈ closure (rvSimplexCyl π γ₀), ∀ y ∈ closure (rvSimplexCyl π γ₀),
        |ρ x - ρ y| ≤ rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖) ∧
      (∀ y ∈ closure (rvSimplexCyl π γ₀), rvTransferOp π γ₀ ρ y = ρ y) ∧
      ∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀) = 1 := by
  classical
  set K : Set (𝒜 → ℝ) := closure (rvSimplexCyl π γ₀)
  have hK_comp : IsCompact K := isCompact_closure_rvSimplexCyl hπ hm hγ₀_pos
  have hK_closed : IsClosed K := isClosed_closure
  set D₀ : ℝ := rvDistConst π γ₀
  set L : ℝ := rvJacLipConst π γ₀ * D₀
  have hD_pos : 0 < D₀ := rvDistConst_pos hπ hm γ₀
  have hL_nn : 0 ≤ L := mul_nonneg (rvJacLipConst_pos hπ hm γ₀).le hD_pos.le
  let bcf (N : ℕ) : BoundedContinuousFunction ↥K ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ rvCesaro π γ₀ N x.val, continuous_iff_continuousAt.mpr fun x ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ by
          refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
          rw [Real.dist_eq]
          have hdist : ‖y.val - x.val‖ < ε / (L + 1) := by
            rwa [Subtype.dist_eq, dist_eq_norm] at hy
          calc |rvCesaro π γ₀ N y.val - rvCesaro π γ₀ N x.val|
              ≤ L * ‖y.val - x.val‖ := rvCesaro_lipschitz hπ hm hγ₀_pos hunb N y.property x.property
            _ ≤ (L + 1) * ‖y.val - x.val‖ := by nlinarith [norm_nonneg (y.val - x.val)]
            _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
            _ = ε := mul_div_cancel₀ ε (by positivity)⟩
      D₀ fun x y ↦ by
        have hbx := rvCesaro_bounds hπ hm hγ₀_pos hunb N x.property
        have hby := rvCesaro_bounds hπ hm hγ₀_pos hunb N y.property
        have hx0 : 0 ≤ rvCesaro π γ₀ N x.val := le_trans (inv_nonneg.mpr hD_pos.le) hbx.1
        have hy0 : 0 ≤ rvCesaro π γ₀ N y.val := le_trans (inv_nonneg.mpr hD_pos.le) hby.1
        change |rvCesaro π γ₀ N x.val - rvCesaro π γ₀ N y.val| ≤ D₀
        rw [abs_le]
        constructor <;> linarith [hbx.2, hby.2]
  have hcomp_K : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have hEqui : Equicontinuous (fun (f : Set.range bcf) ↦ (f.val : ↥K → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy f ↦ ?_⟩
    obtain ⟨N, hN⟩ := f.property
    rw [← hN, Real.dist_eq]
    have hdist : ‖x.val - y.val‖ < ε / (L + 1) := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hy
      exact hy
    calc |rvCesaro π γ₀ N x.val - rvCesaro π γ₀ N y.val|
        ≤ L * ‖x.val - y.val‖ := rvCesaro_lipschitz hπ hm hγ₀_pos hunb N x.property y.property
      _ ≤ (L + 1) * ‖x.val - y.val‖ := by nlinarith [norm_nonneg (x.val - y.val)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hAA : IsCompact (closure (Set.range bcf)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc D₀⁻¹ D₀) isCompact_Icc (Set.range bcf)
      (fun f x hf ↦ by
        obtain ⟨N, rfl⟩ := hf
        exact rvCesaro_bounds hπ hm hγ₀_pos hunb N x.property)
      hEqui
  obtain ⟨ρK, _, φ, hφ_mono, hφ_tend⟩ :=
    hAA.tendsto_subseq fun N ↦ subset_closure (Set.mem_range_self N)
  let ρ : (𝒜 → ℝ) → ℝ := fun y ↦ if hy : y ∈ K then ρK ⟨y, hy⟩ else 0
  have hρ_on : ∀ y (hy : y ∈ K), ρ y = ρK ⟨y, hy⟩ := fun y hy ↦ dite_eq_left hy
  have hρ_off : ∀ y ∉ K, ρ y = 0 := fun y hy ↦ dite_eq_right hy
  have hρ_meas : Measurable ρ := by
    have hcont : ContinuousOn ρ K := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : K.domRestrict ρ = ρK := by ext ⟨y, hy⟩; exact dite_eq_left hy
      rw [hEq]; exact ρK.continuous
    have hEq_pw : ρ = K.piecewise ρ (fun _ ↦ 0) := by
      ext y; by_cases hy : y ∈ K
      · simp [Set.piecewise_eq_of_mem _ _ _ hy]
      · simp [Set.piecewise_eq_of_notMem _ _ _ hy, hρ_off y hy]
    rw [hEq_pw]
    exact hcont.measurable_piecewise continuous_const.continuousOn hK_closed.measurableSet
  have hunif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ z ∈ K, |rvCesaro π γ₀ (φ k) z - ρ z| < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
    refine ⟨N₀, fun k hk z hz ↦ ?_⟩
    rw [hρ_on z hz]
    have hle : dist (bcf (φ k) ⟨z, hz⟩) (ρK ⟨z, hz⟩) ≤ dist (bcf (φ k)) ρK :=
      BoundedContinuousFunction.dist_coe_le_dist (f := bcf (φ k)) (g := ρK) ⟨z, hz⟩
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle (hN₀ k hk)
  have hpt : ∀ y (hy : y ∈ K), Tendsto (fun k ↦ rvCesaro π γ₀ (φ k) y) atTop (𝓝 (ρ y)) := by
    intro y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hunif ε hε
    exact ⟨N₀, fun k hk ↦ by rw [Real.dist_eq]; exact hN₀ k hk y hy⟩
  have hρ_bounds : ∀ y ∈ K, D₀⁻¹ ≤ ρ y ∧ ρ y ≤ D₀ := fun y hy ↦
    ⟨ge_of_tendsto (hpt y hy)
        (Eventually.of_forall fun k ↦ (rvCesaro_bounds hπ hm hγ₀_pos hunb (φ k) hy).1),
      le_of_tendsto (hpt y hy)
        (Eventually.of_forall fun k ↦ (rvCesaro_bounds hπ hm hγ₀_pos hunb (φ k) hy).2)⟩
  have hρ_lip : ∀ x ∈ K, ∀ y ∈ K, |ρ x - ρ y| ≤ L * ‖x - y‖ := fun x hx y hy ↦
    le_of_tendsto ((hpt x hx).sub (hpt y hy)).abs
      (Eventually.of_forall fun k ↦ rvCesaro_lipschitz hπ hm hγ₀_pos hunb (φ k) hx hy)
  have hρ_fix : ∀ y ∈ K, rvTransferOp π γ₀ ρ y = ρ y := by
    intro y hy
    have hP_tend : Tendsto (fun k ↦ rvTransferOp π γ₀ (rvCesaro π γ₀ (φ k)) y) atTop
        (𝓝 (rvTransferOp π γ₀ ρ y)) :=
      rvTransferOp_tendsto_of_uniform hπ hm hγ₀_pos hunb hD_pos.le
        (fun k z hz ↦ by
          have hb := rvCesaro_bounds hπ hm hγ₀_pos hunb (φ k) hz
          rw [abs_of_nonneg (le_trans (inv_nonneg.mpr hD_pos.le) hb.1)]; exact hb.2)
        (fun z hz ↦ by
          have hb := hρ_bounds z hz
          rw [abs_of_nonneg (le_trans (inv_nonneg.mpr hD_pos.le) hb.1)]; exact hb.2)
        hunif hy
    have hdiff_zero : Tendsto
        (fun k ↦ rvTransferOp π γ₀ (rvCesaro π γ₀ (φ k)) y - rvCesaro π γ₀ (φ k) y)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ 2 * D₀ / ((φ k + 1 : ℕ) : ℝ)) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs]; exact abs_rvTransferOp_rvCesaro_sub_le hπ hm hγ₀_pos hunb (φ k) hy
      · have hφ_top : Tendsto (fun k ↦ ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        simpa using (tendsto_const_nhds (x := 2 * D₀)).div_atTop hφ_top
    exact sub_eq_zero.mp (tendsto_nhds_unique (hP_tend.sub (hpt y hy)) hdiff_zero)
  have hρ_int : ∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀) = 1 := by
    have hprob : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
      isProbabilityMeasure_rvRefMeasure hπ hm γ₀
    have hae : ∀ᵐ y ∂(rvRefMeasure π γ₀), y ∈ K := by
      filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with y hy using subset_closure hy
    have hbound : ∀ k : ℕ,
        ∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀) ≤
          1 + ENNReal.ofReal (dist (bcf (φ k)) ρK) ∧
        1 ≤ ∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀) +
          ENNReal.ofReal (dist (bcf (φ k)) ρK) := by
      intro k
      set ε := dist (bcf (φ k)) ρK
      have hε_nn : 0 ≤ ε := dist_nonneg
      constructor
      · calc ∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀)
            ≤ ∫⁻ y, (ENNReal.ofReal (rvCesaro π γ₀ (φ k) y) + ENNReal.ofReal ε)
                ∂(rvRefMeasure π γ₀) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hae] with y hy
              have hd : |rvCesaro π γ₀ (φ k) y - ρ y| ≤ ε := by
                rw [hρ_on y hy]
                have hle := BoundedContinuousFunction.dist_coe_le_dist
                  (f := bcf (φ k)) (g := ρK) ⟨y, hy⟩
                rwa [Real.dist_eq] at hle
              have hle : ρ y ≤ rvCesaro π γ₀ (φ k) y + ε := by linarith [(abs_le.mp hd).1]
              calc ENNReal.ofReal (ρ y)
                  ≤ ENNReal.ofReal (rvCesaro π γ₀ (φ k) y + ε) := ENNReal.ofReal_le_ofReal hle
                _ = ENNReal.ofReal (rvCesaro π γ₀ (φ k) y) + ENNReal.ofReal ε :=
                    ENNReal.ofReal_add (le_trans (inv_nonneg.mpr hD_pos.le)
                      (rvCesaro_bounds hπ hm hγ₀_pos hunb (φ k) hy).1) hε_nn
          _ = (∫⁻ y, ENNReal.ofReal (rvCesaro π γ₀ (φ k) y) ∂(rvRefMeasure π γ₀)) +
                ENNReal.ofReal ε := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                hprob.measure_univ, mul_one]
          _ = 1 + ENNReal.ofReal ε := by rw [lintegral_rvCesaro_eq_one hπ hm hγ₀_pos hunb]
      · calc 1 = ∫⁻ y, ENNReal.ofReal (rvCesaro π γ₀ (φ k) y) ∂(rvRefMeasure π γ₀) :=
              (lintegral_rvCesaro_eq_one hπ hm hγ₀_pos hunb (φ k)).symm
          _ ≤ ∫⁻ y, (ENNReal.ofReal (ρ y) + ENNReal.ofReal ε) ∂(rvRefMeasure π γ₀) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hae] with y hy
              have hd : |rvCesaro π γ₀ (φ k) y - ρ y| ≤ ε := by
                rw [hρ_on y hy]
                have hle := BoundedContinuousFunction.dist_coe_le_dist
                  (f := bcf (φ k)) (g := ρK) ⟨y, hy⟩
                rwa [Real.dist_eq] at hle
              have hle : rvCesaro π γ₀ (φ k) y ≤ ρ y + ε := by linarith [(abs_le.mp hd).2]
              calc ENNReal.ofReal (rvCesaro π γ₀ (φ k) y)
                  ≤ ENNReal.ofReal (ρ y + ε) := ENNReal.ofReal_le_ofReal hle
                _ = ENNReal.ofReal (ρ y) + ENNReal.ofReal ε :=
                    ENNReal.ofReal_add
                      (le_trans (inv_nonneg.mpr hD_pos.le) (hρ_bounds y hy).1) hε_nn
          _ = (∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀)) + ENNReal.ofReal ε := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                hprob.measure_univ, mul_one]
    have hε_tend : Tendsto (fun k ↦ ENNReal.ofReal (dist (bcf (φ k)) ρK)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_dist_tendsto_zero.mp hφ_tend)
    apply le_antisymm
    · exact ge_of_tendsto (by simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add hε_tend)
        (Eventually.of_forall fun k ↦ (hbound k).1)
    · exact ge_of_tendsto
        (by simpa using (tendsto_const_nhds
          (x := ∫⁻ y, ENNReal.ofReal (ρ y) ∂(rvRefMeasure π γ₀))).add hε_tend)
        (Eventually.of_forall fun k ↦ (hbound k).2)
  exact ⟨ρ, hρ_meas, hρ_bounds, hρ_off, hρ_lip, hρ_fix, hρ_int⟩

/-- Canonical invariant Lipschitz density `ρ_*` for `rvInducedMap π γ₀` on `closure Δ₀`. -/
noncomputable def rvInvDensity (π : PermPair 𝒜) (γ₀ : List Bool) : (𝒜 → ℝ) → ℝ :=
  let := Classical.propDecidable
  if h : IsIrreduciblePermPair π ∧ 2 ≤ Fintype.card 𝒜 ∧
      (∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) ∧ IsUnbordered γ₀ then
    Classical.choose (exists_rvInvDensity h.1 h.2.1 h.2.2.1 h.2.2.2)
  else fun _ ↦ 0

/-- Canonical `rvInducedMap π γ₀`-invariant probability measure `ν₀ = ρ_* μ₀` on `Δ₀`. -/
noncomputable def rvInvMeasure (π : PermPair 𝒜) (γ₀ : List Bool) : Measure (𝒜 → ℝ) :=
  (rvRefMeasure π γ₀).withDensity fun y ↦ ENNReal.ofReal (rvInvDensity π γ₀ y)

lemma rvInvMeasure_def (π : PermPair 𝒜) (γ₀ : List Bool) :
    rvInvMeasure π γ₀ =
      (rvRefMeasure π γ₀).withDensity fun y ↦ ENNReal.ofReal (rvInvDensity π γ₀ y) := rfl

lemma rvInvDensity_spec {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Measurable (rvInvDensity π γ₀) ∧
    (∀ y ∈ closure (rvSimplexCyl π γ₀),
      (rvDistConst π γ₀)⁻¹ ≤ rvInvDensity π γ₀ y ∧
        rvInvDensity π γ₀ y ≤ rvDistConst π γ₀) ∧
    (∀ y ∉ closure (rvSimplexCyl π γ₀), rvInvDensity π γ₀ y = 0) ∧
    (∀ x ∈ closure (rvSimplexCyl π γ₀), ∀ y ∈ closure (rvSimplexCyl π γ₀),
      |rvInvDensity π γ₀ x - rvInvDensity π γ₀ y| ≤
        rvJacLipConst π γ₀ * rvDistConst π γ₀ * ‖x - y‖) ∧
    (∀ y ∈ closure (rvSimplexCyl π γ₀),
      rvTransferOp π γ₀ (rvInvDensity π γ₀) y = rvInvDensity π γ₀ y) ∧
    ∫⁻ y, ENNReal.ofReal (rvInvDensity π γ₀ y) ∂(rvRefMeasure π γ₀) = 1 := by
  classical
  have h : IsIrreduciblePermPair π ∧ 2 ≤ Fintype.card 𝒜 ∧
      (∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) ∧ IsUnbordered γ₀ :=
    ⟨hπ, hm, hγ₀_pos, hunb⟩
  have heq : rvInvDensity π γ₀ =
      Classical.choose (exists_rvInvDensity h.1 h.2.1 h.2.2.1 h.2.2.2) := by
    simp [rvInvDensity, h]
  rw [heq]
  exact Classical.choose_spec (exists_rvInvDensity h.1 h.2.1 h.2.2.1 h.2.2.2)

lemma isProbabilityMeasure_rvInvMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    IsProbabilityMeasure (rvInvMeasure π γ₀) := by
  refine ⟨?_⟩
  rw [rvInvMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (rvInvDensity_spec hπ hm hγ₀_pos hunb).2.2.2.2.2

lemma rvInvMeasure_le_smul_rvRefMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    rvInvMeasure π γ₀ ≤ ENNReal.ofReal (rvDistConst π γ₀) • rvRefMeasure π γ₀ := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [rvInvMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  calc ∫⁻ y in s, ENNReal.ofReal (rvInvDensity π γ₀ y) ∂(rvRefMeasure π γ₀)
      ≤ ∫⁻ _y in s, ENNReal.ofReal (rvDistConst π γ₀) ∂(rvRefMeasure π γ₀) := by
        refine setLIntegral_mono measurable_const fun y _ ↦ ENNReal.ofReal_le_ofReal ?_
        by_cases hy : y ∈ closure (rvSimplexCyl π γ₀)
        · exact (hspec.2.1 y hy).2
        · rw [hspec.2.2.1 y hy]; exact hD_pos.le
    _ = ENNReal.ofReal (rvDistConst π γ₀) * rvRefMeasure π γ₀ s := by rw [setLIntegral_const]

lemma smul_rvRefMeasure_le_rvInvMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ENNReal.ofReal (rvDistConst π γ₀)⁻¹ • rvRefMeasure π γ₀ ≤ rvInvMeasure π γ₀ := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hae : ∀ᵐ y ∂(rvRefMeasure π γ₀), y ∈ closure (rvSimplexCyl π γ₀) := by
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with y hy using subset_closure hy
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [rvInvMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (rvDistConst π γ₀)⁻¹ * rvRefMeasure π γ₀ s
      = ∫⁻ _y in s, ENNReal.ofReal (rvDistConst π γ₀)⁻¹ ∂(rvRefMeasure π γ₀) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ y in s, ENNReal.ofReal (rvInvDensity π γ₀ y) ∂(rvRefMeasure π γ₀) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hae] with y hy
        exact ENNReal.ofReal_le_ofReal (hspec.2.1 y hy).1

/-- **Measure Preservation** of the induced first-return Rauzy–Veech map `rvInducedMap π γ₀`
with respect to `rvInvMeasure π γ₀`. -/
theorem measurePreserving_rvInducedMap_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    MeasurePreserving (rvInducedMap π γ₀) (rvInvMeasure π γ₀) (rvInvMeasure π γ₀) := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  have hF_meas : Measurable (rvInducedMap π γ₀) := measurable_rvInducedMap hπ hm hunb.1
  refine ⟨hF_meas, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hF_meas hS, rvInvMeasure_def,
    withDensity_apply _ (hF_meas hS), withDensity_apply _ hS]
  have hdual := lintegral_rvTransferOp_ennreal hπ hm hunb
    (f := fun y ↦ ENNReal.ofReal (rvInvDensity π γ₀ y))
    (ENNReal.measurable_ofReal.comp hspec.1) hS
  rw [← hdual]
  refine setLIntegral_congr_fun_ae hS ?_
  have hae : ∀ᵐ y ∂(rvRefMeasure π γ₀), y ∈ closure (rvSimplexCyl π γ₀) := by
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with y hy using subset_closure hy
  filter_upwards [hae] with y hy _
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  have hsumm := rvTransferOp_summable_of_bounded hπ hm hγ₀_pos hunb hD_pos.le
    (fun z hz ↦ by
      rw [abs_of_nonneg (le_trans (inv_nonneg.mpr hD_pos.le) (hspec.2.1 z hz).1)]
      exact (hspec.2.1 z hz).2)
    hy
  have hnn : ∀ η : FirstReturnWord π γ₀,
      0 ≤ rvJac π η.val y * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.val π) y) := by
    intro η
    have hTy := rvProjAction_mapsTo_closure_rvSimplexCyl hπ hm hγ₀_pos η.property.1 η.property.2.1
        hy
    exact mul_nonneg (rvJac_nonneg _ hyS.1)
      (le_trans (inv_nonneg.mpr hD_pos.le) (hspec.2.1 _ hTy).1)
  have hmul : ∀ η : FirstReturnWord π γ₀,
      ENNReal.ofReal (rvJac π η.val y) *
          ENNReal.ofReal (rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.val π) y)) =
        ENNReal.ofReal
          (rvJac π η.val y * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.val π) y)) := fun η ↦
    (ENNReal.ofReal_mul (rvJac_nonneg _ hyS.1)).symm
  simp_rw [hmul]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, ← rvTransferOp_def, hspec.2.2.2.2.1 y hy]

end TransferOperator

section Ergodicity

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- **Ergodicity of the Induced Rauzy–Veech Map** `(rvInducedMap π γ₀, rvInvMeasure π γ₀)`. -/
theorem ergodic_rvInducedMap_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Ergodic (rvInducedMap π γ₀) (rvInvMeasure π γ₀) := by
  classical
  set F := rvInducedMap π γ₀
  set μ₀ := rvRefMeasure π γ₀
  set ν₀ := rvInvMeasure π γ₀
  have hmp : MeasurePreserving F ν₀ ν₀ :=
    measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb
  have hprob_ν : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have hprob_μ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hν_le : ν₀ ≤ ENNReal.ofReal (rvDistConst π γ₀) • μ₀ :=
    rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb
  have hμ_le : ENNReal.ofReal (rvDistConst π γ₀)⁻¹ • μ₀ ≤ ν₀ :=
    smul_rvRefMeasure_le_rvInvMeasure hπ hm hγ₀_pos hunb
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  have hae_Δ := ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀
  have hpre : PreErgodic F ν₀ := by
    refine PreErgodic.of_preimage_eq_of_measurable hmp.measurable hmp.quasiMeasurePreserving
      fun A hA hFA ↦ ?_
    suffices h0 : ν₀ A = 0 ∨ ν₀ Aᶜ = 0 by
      rw [Filter.eventuallyEmptyOrUniv_iff']
      rcases h0 with hA0 | hAc0
      · exact Or.inl (ae_eq_empty.mpr hA0)
      · exact Or.inr (ae_eq_univ.mpr hAc0)
    have hΔ₀_ne : (rvSimplexCyl π γ₀).Nonempty := by
      have hpos : 0 < rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀) := by
        rw [rvSimplexMeasure_rvSimplexCyl hπ hm γ₀]
        exact ENNReal.ofReal_pos.mpr (rvCylWeight_pos hπ hm γ₀)
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨y₀, hy₀⟩ := hΔ₀_ne
    set c : ℝ≥0∞ := (ENNReal.ofReal (rvDistConst π γ₀)⁻¹) ^ 5
    have hc_ne : c ≠ 0 :=
      pow_ne_zero 5 (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD_pos)).ne'
    have hF_iter : ∀ n : ℕ, F^[n] ⁻¹' A = A := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hFA]
    have hcyl_lb : ∀ (n : ℕ) (ws : FirstReturnList π γ₀ n),
        c * ν₀ Aᶜ * ν₀ (rvSimplexCyl π (ws.val.flatten ++ γ₀)) ≤
          ν₀ (Aᶜ ∩ rvSimplexCyl π (ws.val.flatten ++ γ₀)) := by
      intro n ws
      set ω := ws.val.flatten
      set C := rvSimplexCyl π (ω ++ γ₀)
      have hperm := rvPathPerm_flatten_firstReturnList ws.property.2
      have hsub := rvSimplexCyl_firstReturnList_subset hπ hm ws
      have hT_map := map_withDensity_rvJac_rvRefMeasure hπ hm hperm hsub
      have hpre_Ac : rvProjAction (rvPathMatReal ω π) ⁻¹' Aᶜ ∩ rvSimplexCyl π γ₀ =
          Aᶜ ∩ rvSimplexCyl π γ₀ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
        refine and_congr_left fun hy ↦ ?_
        have hFy : F^[n] (rvProjAction (rvPathMatReal ω π) y) = y :=
          rvInducedMap_iterate_projAction hπ hm hunb.1 n ws hy
        refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← hF_iter n, Set.mem_preimage, hFy] at h; exact h
        · rw [← hF_iter n, Set.mem_preimage, hFy]; exact h
      have hμ_AcC : μ₀ (Aᶜ ∩ C) = ∫⁻ y in Aᶜ, ENNReal.ofReal (rvJac π ω y) ∂μ₀ := by
        have h1 := congrArg (fun ν : Measure (𝒜 → ℝ) ↦ ν Aᶜ) hT_map
        simp only [Measure.map_apply (measurable_rvProjAction _) hA.compl,
          Measure.restrict_apply hA.compl, withDensity_apply _
            ((measurable_rvProjAction _) hA.compl)] at h1
        rw [← h1]
        refine setLIntegral_congr ?_
        filter_upwards [hae_Δ] with y hy
        exact ⟨fun h ↦ (hpre_Ac.subset ⟨h, hy⟩).1,
          fun h ↦ (hpre_Ac.superset ⟨h, hy⟩).1⟩
      have hJ_lo : ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
          ENNReal.ofReal (rvJac π ω y₀) * μ₀ Aᶜ ≤ μ₀ (Aᶜ ∩ C) := by
        rw [hμ_AcC, ← setLIntegral_const (s := Aᶜ)]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hae_Δ] with y hy
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le)]
        exact ENNReal.ofReal_le_ofReal
          (dist_inv_mul_rvJac_le hπ hm hγ₀_pos ω (subset_closure hy) (subset_closure hy₀))
      have hJ_hi : μ₀ C ≤ ENNReal.ofReal (rvDistConst π γ₀) * ENNReal.ofReal (rvJac π ω y₀) := by
        rw [rvRefMeasure_rvSimplexCyl_append hπ hm hperm hsub]
        calc ∫⁻ y, ENNReal.ofReal (rvJac π ω y) ∂μ₀
            ≤ ∫⁻ _y, ENNReal.ofReal (rvDistConst π γ₀ * rvJac π ω y₀) ∂μ₀ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hae_Δ] with y hy
              exact ENNReal.ofReal_le_ofReal
                (rvJac_le_dist_mul hπ hm hγ₀_pos ω (subset_closure hy) (subset_closure hy₀))
          _ = ENNReal.ofReal (rvDistConst π γ₀) * ENNReal.ofReal (rvJac π ω y₀) := by
              rw [lintegral_const, hprob_μ.measure_univ, mul_one, ENNReal.ofReal_mul hD_pos.le]
      set d_inv : ℝ≥0∞ := ENNReal.ofReal (rvDistConst π γ₀)⁻¹
      have hd_cancel : d_inv * ENNReal.ofReal (rvDistConst π γ₀) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le), inv_mul_cancel₀ hD_pos.ne',
          ENNReal.ofReal_one]
      have hμ_ge_ν : ∀ S : Set (𝒜 → ℝ), d_inv * ν₀ S ≤ μ₀ S := fun S ↦ by
        calc d_inv * ν₀ S
            ≤ d_inv * (ENNReal.ofReal (rvDistConst π γ₀) * μ₀ S) :=
              mul_le_mul' le_rfl (by simpa [smul_apply, smul_eq_mul] using hν_le S)
          _ = μ₀ S := by rw [← mul_assoc, hd_cancel, one_mul]
      have hJ_ge : d_inv * μ₀ C ≤ ENNReal.ofReal (rvJac π ω y₀) := by
        calc d_inv * μ₀ C
            ≤ d_inv * (ENNReal.ofReal (rvDistConst π γ₀) * ENNReal.ofReal (rvJac π ω y₀)) :=
              mul_le_mul' le_rfl hJ_hi
          _ = ENNReal.ofReal (rvJac π ω y₀) := by rw [← mul_assoc, hd_cancel, one_mul]
      have hν_AcC : d_inv * μ₀ (Aᶜ ∩ C) ≤ ν₀ (Aᶜ ∩ C) := by
        simpa [smul_apply, smul_eq_mul] using hμ_le (Aᶜ ∩ C)
      calc c * ν₀ Aᶜ * ν₀ C
          = d_inv * (d_inv * (d_inv * (d_inv * ν₀ C)) * (d_inv * ν₀ Aᶜ)) := by
            simp only [c, d_inv]; ring
        _ ≤ d_inv * (d_inv * (d_inv * μ₀ C) * μ₀ Aᶜ) :=
            mul_le_mul' le_rfl (mul_le_mul'
              (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hμ_ge_ν C))) (hμ_ge_ν Aᶜ))
        _ ≤ d_inv * (d_inv * ENNReal.ofReal (rvJac π ω y₀) * μ₀ Aᶜ) :=
            mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hJ_ge) le_rfl)
        _ ≤ d_inv * μ₀ (Aᶜ ∩ C) := mul_le_mul' le_rfl hJ_lo
        _ ≤ ν₀ (Aᶜ ∩ C) := hν_AcC
    have hprod_zero : c * ν₀ Aᶜ * ν₀ A = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hε_ne : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hε.ne'
      obtain ⟨U, hAU, hU_open, _, hUsdiff⟩ :=
        hA.exists_isOpen_sdiff_lt (measure_ne_top ν₀ A) hε_ne
      let Good : Set (𝒜 → ℝ) :=
        ⋂ n : ℕ, ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.val.flatten ++ γ₀)
      have hGood_compl : ν₀ Goodᶜ = 0 := by
        have hμ_compl : μ₀ Goodᶜ = 0 := by
          rw [Set.compl_iInter]
          refine measure_iUnion_null fun n ↦ ?_
          dsimp only [μ₀]
          rw [rvRefMeasure_def, smul_apply,
            Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
          have hset : (⋃ ws : FirstReturnList π γ₀ n,
                rvSimplexCyl π (ws.val.flatten ++ γ₀))ᶜ ∩ rvSimplexCyl π γ₀ =
              rvSimplexCyl π γ₀ \
                ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.val.flatten ++ γ₀) := by
            rw [Set.sdiff_eq, Set.inter_comm]
          rw [hset, rvSimplexMeasure_firstReturnList_sdiff hπ hm hunb n, smul_zero]
        have hle := hν_le Goodᶜ
        rw [smul_apply, hμ_compl, smul_zero] at hle
        exact nonpos_iff_eq_zero.mp hle
      let W (n : ℕ) : Set (𝒜 → ℝ) :=
        ⋃ ws ∈ {ws : FirstReturnList π γ₀ n | rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U},
          rvSimplexCyl π (ws.val.flatten ++ γ₀)
      have hW_lb : ∀ n : ℕ, c * ν₀ Aᶜ * ν₀ (W n) ≤ ν₀ (U \ A) := by
        intro n
        have hW_sub : W n ⊆ U := by
          intro x hx
          obtain ⟨ws, hws, hxws⟩ := Set.mem_iUnion₂.mp hx
          exact hws hxws
        have hdisj : Pairwise fun ws₁ ws₂ :
            {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U} ↦
            Disjoint (rvSimplexCyl π (ws₁.val.val.flatten ++ γ₀))
              (rvSimplexCyl π (ws₂.val.val.flatten ++ γ₀)) := fun ws₁ ws₂ hne ↦
          rvSimplexCyl_firstReturnList_disjoint hπ hm hunb.1 n (fun h ↦ hne (Subtype.ext h))
        have hW_eq : W n = ⋃ ws :
            {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U},
            rvSimplexCyl π (ws.val.val.flatten ++ γ₀) := by ext x; simp [W]
        have hAcW_eq : Aᶜ ∩ W n = ⋃ ws :
            {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U},
            Aᶜ ∩ rvSimplexCyl π (ws.val.val.flatten ++ γ₀) := by rw [hW_eq, Set.inter_iUnion]
        have hdisj_Ac : Pairwise fun ws₁ ws₂ :
            {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U} ↦
            Disjoint (Aᶜ ∩ rvSimplexCyl π (ws₁.val.val.flatten ++ γ₀))
              (Aᶜ ∩ rvSimplexCyl π (ws₂.val.val.flatten ++ γ₀)) := fun ws₁ ws₂ hne ↦
          (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
        calc c * ν₀ Aᶜ * ν₀ (W n)
            = c * ν₀ Aᶜ * ∑' ws :
                {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U},
                ν₀ (rvSimplexCyl π (ws.val.val.flatten ++ γ₀)) := by
              rw [hW_eq, measure_iUnion hdisj fun ws ↦ measurableSet_rvSimplexCyl hπ hm _]
          _ = ∑' ws :
                {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U},
                c * ν₀ Aᶜ * ν₀ (rvSimplexCyl π (ws.val.val.flatten ++ γ₀)) :=
              ENNReal.tsum_mul_left.symm
          _ ≤ ∑' ws :
                {ws : FirstReturnList π γ₀ n // rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U},
                ν₀ (Aᶜ ∩ rvSimplexCyl π (ws.val.val.flatten ++ γ₀)) :=
              tsum_le_tsum fun ws ↦ hcyl_lb n ws.val
          _ = ν₀ (Aᶜ ∩ W n) := by
              rw [hAcW_eq, measure_iUnion hdisj_Ac fun ws ↦
                hA.compl.inter (measurableSet_rvSimplexCyl hπ hm _)]
          _ ≤ ν₀ (U \ A) := measure_mono fun x ⟨hxAc, hxW⟩ ↦ ⟨hW_sub hxW, hxAc⟩
      have hW_mono : Monotone fun n ↦ W n ∩ Good := by
        intro n₁ n₂ hle
        suffices hstep : ∀ k : ℕ, W k ∩ Good ⊆ W (k + 1) ∩ Good from
          monotone_nat_of_le_succ hstep hle
        intro k x ⟨hxW, hxG⟩
        refine ⟨?_, hxG⟩
        obtain ⟨ws, hwsU, hxws⟩ := Set.mem_iUnion₂.mp hxW
        obtain ⟨ws', hxws'⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hxG (k + 1))
        obtain ⟨⟨t, η⟩, hsnoc⟩ := (firstReturnListSnocEquiv π γ₀ k).surjective ws'
        have hws'_sub : rvSimplexCyl π (ws'.val.flatten ++ γ₀) ⊆
            rvSimplexCyl π (t.val.flatten ++ γ₀) := by
          have hfl : ws'.val.flatten ++ γ₀ = t.val.flatten ++ (η.val ++ γ₀) := by
            rw [← hsnoc]
            simp [firstReturnListSnocEquiv_val, List.flatten_append, List.append_assoc]
          rw [hfl]
          have hperm_t := rvPathPerm_flatten_firstReturnList t.property.2
          rw [rvSimplexCyl_append_eq_projAction hπ hm hperm_t,
            rvSimplexCyl_append_eq_projAction hπ hm hperm_t]
          refine Set.image_mono ?_
          obtain ⟨σ, hσ⟩ := η.property.1
          intro z hz
          refine ⟨hz.1, ?_⟩
          rw [← hσ, List.append_assoc] at hz
          exact rvCylinder_append_subset hπ hm γ₀ _ hz.2
        have ht_eq : t = ws := by
          by_contra hne
          exact Set.disjoint_left.mp
            (rvSimplexCyl_firstReturnList_disjoint hπ hm hunb.1 k hne)
            (hws'_sub hxws') hxws
        subst ht_eq
        exact Set.mem_iUnion₂.mpr ⟨ws', hws'_sub.trans hwsU, hxws'⟩
      have hA_cov : A ∩ Good ⊆ ⋃ n : ℕ, W n ∩ Good := by
        intro x ⟨hxA, hxG⟩
        obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x (hAU hxA)
        have hM₀_ge : (2 : ℝ) ≤ (fvMaxCS π γ₀ : ℝ) := by
          obtain ⟨β₀⟩ := ‹Nonempty 𝒜›
          have hcol : Fintype.card 𝒜 ≤ fvColSum π γ₀ β₀ := by
            have hc := rvColSum_cast π γ₀ β₀
            have hge : (Fintype.card 𝒜 : ℤ) ≤ ∑ α : 𝒜, fvPathMat γ₀ π α β₀ := by
              calc (Fintype.card 𝒜 : ℤ) = ∑ _α : 𝒜, (1 : ℤ) := by simp
                _ ≤ ∑ α : 𝒜, fvPathMat γ₀ π α β₀ :=
                    Finset.sum_le_sum fun α _ ↦ Int.add_one_le_iff.mpr (hγ₀_pos α β₀)
            omega
          exact_mod_cast (hm.trans hcol).trans (fvColSum_le_fvMaxCS π γ₀ β₀)
        have hq_nn : 0 ≤ 1 - (fvMaxCS π γ₀ : ℝ)⁻¹ := by
          rw [sub_nonneg, inv_le_one_iff₀]; right; linarith
        have hq_lt : 1 - (fvMaxCS π γ₀ : ℝ)⁻¹ < 1 := by
          linarith [inv_pos.mpr (by linarith : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ))]
        have htend : Tendsto
            (fun n : ℕ ↦ (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) ^ n * (fvMaxCS π γ₀ : ℝ) ^ 2)
            atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const
            ((fvMaxCS π γ₀ : ℝ) ^ 2)
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hr_pos)).exists
        obtain ⟨ws, hxws⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hxG n)
        have hsubU : rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ U := fun z hz ↦
          hball (lt_of_le_of_lt
            (dist_le_of_mem_rvSimplexCyl_firstReturnList hπ hm hγ₀_loop hγ₀_pos n ws hz hxws) hn)
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨ws, hsubU, hxws⟩, hxG⟩
      have hνA_le : ν₀ A ≤ ⨆ n : ℕ, ν₀ (W n) := by
        have hAG : ν₀ A = ν₀ (A ∩ Good) := by
          have hsub : A ⊆ (A ∩ Good) ∪ Goodᶜ := fun x hx ↦ by
            by_cases hxG : x ∈ Good <;> simp [hx, hxG]
          exact le_antisymm ((measure_mono hsub).trans
            ((measure_union_le _ _).trans (by rw [hGood_compl, add_zero])))
            (measure_mono Set.inter_subset_left)
        rw [hAG]
        calc ν₀ (A ∩ Good)
            ≤ ν₀ (⋃ n : ℕ, W n ∩ Good) := measure_mono hA_cov
          _ = ⨆ n : ℕ, ν₀ (W n ∩ Good) := hW_mono.measure_iUnion
          _ ≤ ⨆ n : ℕ, ν₀ (W n) := iSup_mono fun n ↦ measure_mono Set.inter_subset_left
      calc c * ν₀ Aᶜ * ν₀ A
          ≤ c * ν₀ Aᶜ * (⨆ n : ℕ, ν₀ (W n)) := mul_le_mul' le_rfl hνA_le
        _ = ⨆ n : ℕ, c * ν₀ Aᶜ * ν₀ (W n) := by rw [ENNReal.mul_iSup]
        _ ≤ ν₀ (U \ A) := iSup_le hW_lb
        _ ≤ ε := hUsdiff.le
    rcases mul_eq_zero.mp hprod_zero with h1 | hA0
    · rcases mul_eq_zero.mp h1 with hc0 | hAc0
      · exact absurd hc0 hc_ne
      · exact Or.inr hAc0
    · exact Or.inl hA0
  exact ⟨hmp, hpre⟩

end Ergodicity

section IntegrabilityAndPositiveRoof

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Integrability of `rvInducedRoof π γ₀` under the invariant probability measure
`rvInvMeasure π γ₀`. -/
theorem integrable_rvInducedRoof_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Integrable (rvInducedRoof π γ₀) (rvInvMeasure π γ₀) :=
  ((integrable_rvInducedRoof_rvRefMeasure hπ hm hunb).smul_measure
      ENNReal.ofReal_ne_top).mono_measure
    (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)

/-- Log-integrability of the induced cocycle operator norm under `rvInvMeasure π γ₀`. -/
theorem integrable_log_opNorm_rvInducedMat_rvInvMeasure [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Integrable
      (fun x ↦ Real.log (max 1
        ‖(Matrix.toLin' (rvPathMatReal (rvInducedWord π γ₀ x) π)).toContinuousLinearMap‖))
      (rvInvMeasure π γ₀) :=
  ((integrable_log_opNorm_rvInducedMat hπ hm hunb).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)

/-- Log-integrability of the inverse induced cocycle operator norm under `rvInvMeasure π γ₀`. -/
theorem integrable_log_opNorm_rvInducedMatInv_rvInvMeasure [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Integrable
      (fun x ↦ Real.log (max 1
        ‖(Matrix.toLin'
          (rvPathMatRealInv (rvInducedWord π γ₀ x) π)).toContinuousLinearMap‖))
      (rvInvMeasure π γ₀) :=
  ((integrable_log_opNorm_rvInducedMatInv hπ hm hunb).smul_measure
      ENNReal.ofReal_ne_top).mono_measure
    (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)

/-- Strict positivity of the expected induced Teichmüller roof time `∫ t_F dν₀ > 0`. -/
theorem integral_rvInducedRoof_rvInvMeasure_pos {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    0 < ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀) := by
  set ν₀ := rvInvMeasure π γ₀
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have hint := integrable_rvInducedRoof_rvInvMeasure hπ hm hγ₀_pos hunb
  have hν_le := rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb
  have hμ_le := smul_rvRefMeasure_le_rvInvMeasure hπ hm hγ₀_pos hunb
  have hfr_self : IsFirstReturnWord π γ₀ γ₀ := isFirstReturnWord_self hunb hγ₀_loop
  set C₀ := rvSimplexCyl π (γ₀ ++ γ₀)
  have hC₀_meas : MeasurableSet C₀ := measurableSet_rvSimplexCyl hπ hm (γ₀ ++ γ₀)
  have hae_nn : 0 ≤ᵐ[ν₀] rvInducedRoof π γ₀ := by
    have hae_μ := ae_exists_firstReturnWord_rvRefMeasure hπ hm hunb
    have hae_ν : ∀ᵐ x ∂ν₀,
        ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀) := by
      rw [ae_iff] at hae_μ ⊢
      have hle := hν_le {a | ¬∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧
        a ∈ rvSimplexCyl π (η ++ γ₀)}
      rw [smul_apply, hae_μ, smul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    filter_upwards [hae_ν] with x ⟨η, hη, hxη⟩
    rw [rvSimplexCyl_append_eq_projAction hπ hm hη.2.1] at hxη
    obtain ⟨y, hy, rfl⟩ := hxη
    rw [rvInducedRoof_projAction hπ hm hunb.1 hη hy]
    exact Real.log_nonneg (one_le_ietTotalLength_mulVec_rvPathMatReal hπ hm η hy.1)
  have hC₀_lb : ∀ x ∈ C₀, Real.log 2 ≤ rvInducedRoof π γ₀ x := by
    intro x hx
    rw [show C₀ = rvSimplexCyl π (γ₀ ++ γ₀) from rfl,
      rvSimplexCyl_append_eq_projAction hπ hm hγ₀_loop] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [rvInducedRoof_projAction hπ hm hunb.1 hfr_self hy]
    refine Real.log_le_log two_pos ?_
    rw [ietTotalLength_mulVec_rvPathMatReal]
    calc (2 : ℝ) = ∑ j : 𝒜, (2 : ℝ) * y j := by
          rw [← Finset.mul_sum, ← ietTotalLength_apply, hy.1.2, mul_one]
      _ ≤ ∑ j : 𝒜, (fvColSum π γ₀ j : ℝ) * y j := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hy.1.1 j).le
          have hcol : Fintype.card 𝒜 ≤ fvColSum π γ₀ j := by
            have hc := rvColSum_cast π γ₀ j
            have hge : (Fintype.card 𝒜 : ℤ) ≤ ∑ α : 𝒜, fvPathMat γ₀ π α j := by
              calc (Fintype.card 𝒜 : ℤ) = ∑ _α : 𝒜, (1 : ℤ) := by simp
                _ ≤ ∑ α : 𝒜, fvPathMat γ₀ π α j :=
                    Finset.sum_le_sum fun α _ ↦ Int.add_one_le_iff.mpr (hγ₀_pos α j)
            omega
          exact_mod_cast hm.trans hcol
  have hC₀_pos : 0 < ν₀.real C₀ := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top ν₀ C₀)
    have hD_pos := rvDistConst_pos hπ hm γ₀
    have h1 := hμ_le C₀
    rw [smul_apply, smul_eq_mul, rvRefMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply hC₀_meas] at h1
    have hsub : C₀ ⊆ rvSimplexCyl π γ₀ := fun x hx ↦
      ⟨hx.1, rvCylinder_append_subset hπ hm γ₀ γ₀ hx.2⟩
    rw [Set.inter_eq_self_of_subset_left hsub,
      rvSimplexMeasure_rvSimplexCyl hπ hm (γ₀ ++ γ₀),
      rvSimplexMeasure_rvSimplexCyl hπ hm γ₀] at h1
    have hpos_lhs : 0 < ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
        ((ENNReal.ofReal (rvCylWeight π γ₀))⁻¹ * ENNReal.ofReal (rvCylWeight π (γ₀ ++ γ₀))) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD_pos)).ne'
        (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.ofReal_pos.mpr (rvCylWeight_pos hπ hm (γ₀ ++ γ₀))).ne').ne'
    exact (lt_of_lt_of_le hpos_lhs h1).ne'
  have hstep : Real.log 2 * ν₀.real C₀ ≤ ∫ x, rvInducedRoof π γ₀ x ∂ν₀ := by
    calc Real.log 2 * ν₀.real C₀
        = ∫ x, C₀.indicator (fun _ ↦ Real.log 2) x ∂ν₀ := by
          rw [integral_indicator_const _ hC₀_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, rvInducedRoof π γ₀ x ∂ν₀ := by
          refine integral_mono_ae ((integrable_const _).indicator hC₀_meas) hint ?_
          filter_upwards [hae_nn] with x hx
          by_cases hxC : x ∈ C₀
          · rw [Set.indicator_of_mem hxC]; exact hC₀_lb x hxC
          · rw [Set.indicator_of_notMem hxC]; exact hx
  exact lt_of_lt_of_le (mul_pos (Real.log_pos one_lt_two) hC₀_pos) hstep

end IntegrabilityAndPositiveRoof

end Dynamics
