module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyTail

/-!
# Bounded Distortion and First-Return Cylinders for Induced Rauzy–Veech Maps

Given an irreducible IET permutation pair `π` on a finite alphabet `𝒜` (`2 ≤ Fintype.card 𝒜`)
and a neat positive Rauzy–Veech loop `γ₀`, this module establishes:
- Compactness and uniform coordinate lower bounds on `closure (rvSimplexCyl π γ₀)`.
- Universal bounded distortion (`rvJac_le_dist_mul`) and purely algebraic relative Lipschitz
  regularity (`abs_rvJac_sub_le`) for all projective Rauzy–Veech Jacobians `rvJac π ω`.
- `n`-fold first-return word lists (`FirstReturnWord`, `FirstReturnList`), pairwise disjointness,
  full-measure exhaustion, pushforward measure identity (`map_withDensity_rvJac_rvRefMeasure`),
  and uniform summability bounds (`summable_rvJac_firstReturnList`).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped Matrix ENNReal

namespace Dynamics

section ClosureAndJacobian

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Projective Jacobian `|B_ω y|^{-d}` of the projective Rauzy–Veech branch `T_{B_ω}` at `y`. -/
noncomputable def rvJac (π : PermPair 𝒜) (ω : List Bool) (y : 𝒜 → ℝ) : ℝ :=
  ((ietTotalLength (rvPathMatReal ω π *ᵥ y)) ^ Fintype.card 𝒜)⁻¹

lemma rvJac_def (π : PermPair 𝒜) (ω : List Bool) (y : 𝒜 → ℝ) :
    rvJac π ω y = ((ietTotalLength (rvPathMatReal ω π *ᵥ y)) ^ Fintype.card 𝒜)⁻¹ := rfl

/-- Universal bounded-distortion constant `D₀ = (fvMaxCS π γ₀)^d` on `closure Δ₀`. -/
noncomputable def rvDistConst (π : PermPair 𝒜) (γ₀ : List Bool) : ℝ :=
  (fvMaxCS π γ₀ : ℝ) ^ Fintype.card 𝒜

lemma rvDistConst_def (π : PermPair 𝒜) (γ₀ : List Bool) :
    rvDistConst π γ₀ = (fvMaxCS π γ₀ : ℝ) ^ Fintype.card 𝒜 := rfl

/-- Universal Jacobian Lipschitz constant `L_J = d * (fvMaxCS π γ₀)^{d + 1}`. -/
noncomputable def rvJacLipConst (π : PermPair 𝒜) (γ₀ : List Bool) : ℝ :=
  (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 + 1)

lemma rvJacLipConst_def (π : PermPair 𝒜) (γ₀ : List Bool) :
    rvJacLipConst π γ₀ =
      (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 + 1) := rfl

lemma rvPathMatReal_nil [DecidableEq 𝒜] (π : PermPair 𝒜) :
    rvPathMatReal ([] : List Bool) π = 1 := by
  rw [rvPathMatReal_def, fvPathMat_nil]
  ext i j
  simp [Matrix.one_apply]

lemma rvDistConst_ge_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    1 ≤ rvDistConst π γ₀ := by
  rw [rvDistConst_def]
  exact one_le_pow₀ (Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ₀))

lemma rvDistConst_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    0 < rvDistConst π γ₀ :=
  lt_of_lt_of_le one_pos (rvDistConst_ge_one hπ hm γ₀)

lemma rvJacLipConst_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    0 < rvJacLipConst π γ₀ := by
  rw [rvJacLipConst_def]
  have hd : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  positivity

omit [Nonempty 𝒜] in
lemma continuous_ietTotalLength : Continuous (ietTotalLength : (𝒜 → ℝ) → ℝ) := by
  have hEq : (ietTotalLength : (𝒜 → ℝ) → ℝ) = fun x ↦ ∑ α : 𝒜, x α := by
    ext x; exact ietTotalLength_apply x
  rw [hEq]
  fun_prop

omit [Nonempty 𝒜] in
lemma continuous_mulVec_real (A : Matrix 𝒜 𝒜 ℝ) :
    Continuous fun x : 𝒜 → ℝ ↦ A *ᵥ x := by
  refine continuous_pi fun i ↦ ?_
  have hEq : (fun x : 𝒜 → ℝ ↦ (A *ᵥ x) i) = fun x ↦ ∑ j : 𝒜, A i j * x j := rfl
  rw [hEq]
  fun_prop

lemma measurable_rvJac (π : PermPair 𝒜) (ω : List Bool) :
    Measurable (rvJac π ω) := by
  have hEq : rvJac π ω = fun y ↦
      ((ietTotalLength (rvPathMatReal ω π *ᵥ y)) ^ Fintype.card 𝒜)⁻¹ := rfl
  rw [hEq]
  exact (((continuous_ietTotalLength.comp (continuous_mulVec_real _)).measurable).pow_const _).inv

omit [Nonempty 𝒜] in
lemma measurable_rvProjAction (A : Matrix 𝒜 𝒜 ℝ) :
    Measurable (rvProjAction A) := by
  have hlin := continuous_mulVec_real A
  have htot := continuous_ietTotalLength.comp hlin
  have hfun : rvProjAction A = fun x ↦ (ietTotalLength (A *ᵥ x))⁻¹ • (A *ᵥ x) := by
    ext x α; rfl
  rw [hfun]
  exact (htot.measurable.inv).smul hlin.measurable

lemma continuousAt_rvProjAction [DecidableEq 𝒜] {A : Matrix 𝒜 𝒜 ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    (hdet : A.det ≠ 0) {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    ContinuousAt (rvProjAction A) x := by
  have hlin := continuous_mulVec_real A
  have htot := continuous_ietTotalLength.comp hlin
  have hpos : ietTotalLength (A *ᵥ x) ≠ 0 :=
    (ietTotalLength_pos_of_pos (isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet hx)).ne'
  have hfun : rvProjAction A = fun y ↦ (ietTotalLength (A *ᵥ y))⁻¹ • (A *ᵥ y) := by
    ext y α; rfl
  rw [hfun]
  exact (htot.continuousAt.inv₀ hpos).smul hlin.continuousAt

lemma rvJac_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool) {y : 𝒜 → ℝ} (hy : IsPosLengthVec y) :
    0 < rvJac π ω y := by
  classical
  rw [rvJac_def]
  have hdet : (rvPathMatReal ω π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω]; exact one_ne_zero
  have hpos := ietTotalLength_pos_of_pos
    (isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hy)
  positivity

lemma rvJac_nonneg {π : PermPair 𝒜} (ω : List Bool) {y : 𝒜 → ℝ} (hy : IsPosLengthVec y) :
    0 ≤ rvJac π ω y := by
  rw [rvJac_def]
  have htot : 0 ≤ ietTotalLength (rvPathMatReal ω π *ᵥ y) := by
    rw [ietTotalLength_mulVec_rvPathMatReal]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy j).le
  positivity

@[simp] lemma rvJac_nil {π : PermPair 𝒜} {y : 𝒜 → ℝ} (hy : y ∈ rvSimplex 𝒜) :
    rvJac π [] y = 1 := by
  classical
  rw [rvJac_def, rvPathMatReal_nil, Matrix.one_mulVec, hy.2, one_pow, inv_one]

lemma rvJac_append {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ω₁ ω₂ : List Bool} (hperm : fvPathPerm ω₁ π = π)
    {y : 𝒜 → ℝ} (hy : IsPosLengthVec y) :
    rvJac π (ω₁ ++ ω₂) y =
      rvJac π ω₂ y * rvJac π ω₁ (rvProjAction (rvPathMatReal ω₂ π) y) := by
  classical
  have hdet₂ : (rvPathMatReal ω₂ π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω₂]; exact one_ne_zero
  have hBy : IsPosLengthVec (rvPathMatReal ω₂ π *ᵥ y) :=
    isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω₂ π) hdet₂ hy
  have htot₂ : 0 < ietTotalLength (rvPathMatReal ω₂ π *ᵥ y) := ietTotalLength_pos_of_pos hBy
  have hmat : rvPathMatReal (ω₁ ++ ω₂) π = rvPathMatReal ω₁ π * rvPathMatReal ω₂ π := by
    rw [rvPathMatReal_append, hperm]
  have hmul :
      ietTotalLength (rvPathMatReal (ω₁ ++ ω₂) π *ᵥ y) =
        ietTotalLength (rvPathMatReal ω₂ π *ᵥ y) *
          ietTotalLength (rvPathMatReal ω₁ π *ᵥ rvProjAction (rvPathMatReal ω₂ π) y) := by
    rw [hmat, ← Matrix.mulVec_mulVec, rvProjAction_def, rvProj_def, Matrix.mulVec_smul,
      ietTotalLength_smul, ← mul_assoc, mul_inv_cancel₀ htot₂.ne', one_mul]
  rw [rvJac_def, rvJac_def, rvJac_def, hmul, mul_pow, mul_inv]

lemma rvSimplexCyl_coord_ge {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    {x : 𝒜 → ℝ} (hx : x ∈ rvSimplexCyl π γ₀) (α : 𝒜) :
    (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ x α := by
  obtain ⟨hxS, hxC⟩ := hx
  rw [rvCylinder_def] at hxC
  obtain ⟨y, hy_pos, hxy⟩ := hxC
  have hxy' : rvPathMatReal γ₀ π *ᵥ y = x := hxy
  have htot_eq : ietTotalLength (rvPathMatReal γ₀ π *ᵥ y) = 1 := by
    rw [hxy', hxS.2]
  have htot_le : ietTotalLength (rvPathMatReal γ₀ π *ᵥ y) ≤
      (fvMaxCS π γ₀ : ℝ) * ietTotalLength y := by
    rw [ietTotalLength_mulVec_rvPathMatReal, ietTotalLength_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (fvColSum_le_fvMaxCS π γ₀ j)) (hy_pos j).le
  have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) := by
    by_contra hle
    push Not at hle
    have hM0 : (fvMaxCS π γ₀ : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hM0, zero_mul] at htot_le
    linarith
  have hy_ge : (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ ietTotalLength y := by
    rw [inv_le_iff_one_le_mul₀ hM_pos]
    linarith
  have hx_ge : ietTotalLength y ≤ x α := by
    rw [← hxy', Matrix.mulVec, dotProduct, ietTotalLength_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : (1 : ℝ) ≤ rvPathMatReal γ₀ π α j := by
      rw [rvPathMatReal_def, Matrix.map_apply]
      exact_mod_cast Int.add_one_le_iff.mpr (hγ₀_pos α j)
    nlinarith [hy_pos j]
  exact hy_ge.trans hx_ge

lemma mem_closure_rvSimplexCyl_coord_ge {π : PermPair 𝒜} {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    {x : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀)) (α : 𝒜) :
    (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ x α := by
  have hcl : IsClosed {z : 𝒜 → ℝ | (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ z α} :=
    isClosed_le continuous_const (continuous_apply α)
  exact closure_minimal (fun z hz ↦ rvSimplexCyl_coord_ge hγ₀_pos hz α) hcl hx

lemma mem_closure_rvSimplexCyl_totalLength {π : PermPair 𝒜} {γ₀ : List Bool}
    {x : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀)) :
    ietTotalLength x = 1 := by
  have hcl : IsClosed {z : 𝒜 → ℝ | ietTotalLength z = 1} :=
    isClosed_eq continuous_ietTotalLength continuous_const
  exact closure_minimal (fun z (hz : z ∈ rvSimplexCyl π γ₀) ↦ hz.1.2) hcl hx

lemma closure_rvSimplexCyl_subset_rvSimplex {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) :
    closure (rvSimplexCyl π γ₀) ⊆ rvSimplex 𝒜 := by
  intro x hx
  have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) :=
    Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  refine ⟨fun α ↦ lt_of_lt_of_le (inv_pos.mpr hM_pos)
    (mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hx α),
    mem_closure_rvSimplexCyl_totalLength hx⟩

omit [Nonempty 𝒜] in
lemma rvSimplex_coord_le_one {x : 𝒜 → ℝ} (hx : x ∈ rvSimplex 𝒜) (α : 𝒜) : x α ≤ 1 := by
  have hle : x α ≤ ∑ β : 𝒜, x β :=
    Finset.single_le_sum (fun β _ ↦ (hx.1 β).le) (Finset.mem_univ α)
  rw [← ietTotalLength_apply, hx.2] at hle
  exact hle

lemma isCompact_closure_rvSimplexCyl {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) :
    IsCompact (closure (rvSimplexCyl π γ₀)) := by
  have hbox : IsCompact (Set.univ.pi fun _ : 𝒜 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_closure fun x hx ↦ ?_
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  intro α _
  exact ⟨(hxS.1 α).le, rvSimplex_coord_le_one hxS α⟩

lemma rvProjAction_mapsTo_closure_rvSimplexCyl {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ η : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hpre : γ₀ <+: η) (hperm : fvPathPerm η π = π) :
    MapsTo (rvProjAction (rvPathMatReal η π))
      (closure (rvSimplexCyl π γ₀)) (closure (rvSimplexCyl π γ₀)) := by
  classical
  intro x hx
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  have hdet : (rvPathMatReal η π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm η]; exact one_ne_zero
  have hcont : ContinuousAt (rvProjAction (rvPathMatReal η π)) x :=
    continuousAt_rvProjAction (rvPathMatReal_entry_nonneg η π) hdet hxS.1
  have himg : rvProjAction (rvPathMatReal η π) '' rvSimplexCyl π γ₀ ⊆ rvSimplexCyl π γ₀ := by
    rw [← rvSimplexCyl_append_eq_projAction hπ hm hperm]
    obtain ⟨σ, rfl⟩ := hpre
    intro z hz
    refine ⟨hz.1, ?_⟩
    rw [List.append_assoc] at hz
    exact rvCylinder_append_subset hπ hm γ₀ (σ ++ γ₀) hz.2
  have hmem : rvProjAction (rvPathMatReal η π) x ∈
      closure (rvProjAction (rvPathMatReal η π) '' rvSimplexCyl π γ₀) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨z, hzt, hzΔ⟩ := mem_closure_iff_nhds.mp hx _ (hcont ht)
    exact ⟨rvProjAction (rvPathMatReal η π) z, hzt, Set.mem_image_of_mem _ hzΔ⟩
  exact closure_mono himg hmem

lemma ietTotalLength_mulVec_le_dist_mul {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (ω : List Bool)
    {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    ietTotalLength (rvPathMatReal ω π *ᵥ x) ≤
      (fvMaxCS π γ₀ : ℝ) * ietTotalLength (rvPathMatReal ω π *ᵥ y) := by
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) :=
    Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  rw [ietTotalLength_mulVec_rvPathMatReal, ietTotalLength_mulVec_rvPathMatReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hxj_le : x j ≤ 1 := rvSimplex_coord_le_one hxS j
  have hyj_ge : (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ y j :=
    mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hy j
  have h1 : 1 ≤ y j * (fvMaxCS π γ₀ : ℝ) := (inv_le_iff_one_le_mul₀ hM_pos).mp hyj_ge
  have hc_nn : (0 : ℝ) ≤ (fvColSum π ω j : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Universal Bounded Distortion** for projective Rauzy–Veech Jacobians on `closure Δ₀`:
for every word `ω` and all `x, y ∈ closure Δ₀`, `rvJac π ω x ≤ D₀ * rvJac π ω y`. -/
lemma rvJac_le_dist_mul {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (ω : List Bool)
    {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    rvJac π ω x ≤ rvDistConst π γ₀ * rvJac π ω y := by
  classical
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  have hdet : (rvPathMatReal ω π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω]; exact one_ne_zero
  have hLx_pos : 0 < ietTotalLength (rvPathMatReal ω π *ᵥ x) :=
    ietTotalLength_pos_of_pos
      (isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hxS.1)
  have hLy_pos : 0 < ietTotalLength (rvPathMatReal ω π *ᵥ y) :=
    ietTotalLength_pos_of_pos
      (isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hyS.1)
  have hLy_le : ietTotalLength (rvPathMatReal ω π *ᵥ y) ≤
      (fvMaxCS π γ₀ : ℝ) * ietTotalLength (rvPathMatReal ω π *ᵥ x) :=
    ietTotalLength_mulVec_le_dist_mul hπ hm hγ₀_pos ω hy hx
  have hpow : (ietTotalLength (rvPathMatReal ω π *ᵥ y)) ^ Fintype.card 𝒜 ≤
      rvDistConst π γ₀ * (ietTotalLength (rvPathMatReal ω π *ᵥ x)) ^ Fintype.card 𝒜 := by
    rw [rvDistConst_def, ← mul_pow]
    exact pow_le_pow_left₀ hLy_pos.le hLy_le _
  rw [rvJac_def, rvJac_def]
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  have hLx_pow : 0 < (ietTotalLength (rvPathMatReal ω π *ᵥ x)) ^ Fintype.card 𝒜 :=
    pow_pos hLx_pos _
  have hLy_pow : 0 < (ietTotalLength (rvPathMatReal ω π *ᵥ y)) ^ Fintype.card 𝒜 :=
    pow_pos hLy_pos _
  rw [inv_le_comm₀ hLx_pow (mul_pos hD_pos (inv_pos.mpr hLy_pow)),
    mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hD_pos]
  linarith

lemma dist_inv_mul_rvJac_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (ω : List Bool)
    {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    (rvDistConst π γ₀)⁻¹ * rvJac π ω y ≤ rvJac π ω x := by
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  rw [inv_mul_le_iff₀ hD_pos]
  exact rvJac_le_dist_mul hπ hm hγ₀_pos ω hy hx

/-- **Universal Relative Lipschitz Bound** for `rvJac π ω` on `closure Δ₀` (purely algebraic
via `geom_sum₂_mul`). -/
lemma abs_rvJac_sub_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (ω : List Bool)
    {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    |rvJac π ω x - rvJac π ω y| ≤ rvJacLipConst π γ₀ * rvJac π ω y * ‖x - y‖ := by
  classical
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  have hdet : (rvPathMatReal ω π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω]; exact one_ne_zero
  set Lx := ietTotalLength (rvPathMatReal ω π *ᵥ x)
  set Ly := ietTotalLength (rvPathMatReal ω π *ᵥ y)
  have hLx_pos : 0 < Lx := ietTotalLength_pos_of_pos
    (isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hxS.1)
  have hLy_pos : 0 < Ly := ietTotalLength_pos_of_pos
    (isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hyS.1)
  set M : ℝ := (fvMaxCS π γ₀ : ℝ)
  have hM_ge : 1 ≤ M := Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ₀)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge
  have hsum_col : (∑ j : 𝒜, (fvColSum π ω j : ℝ)) ≤ M * Ly := by
    rw [show Ly = ∑ j : 𝒜, (fvColSum π ω j : ℝ) * y j from
      ietTotalLength_mulVec_rvPathMatReal π ω y, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hyj := mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hy j
    have h1 : 1 ≤ y j * M := (inv_le_iff_one_le_mul₀ hM_pos).mp hyj
    have hc : (0 : ℝ) ≤ (fvColSum π ω j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hL_diff : |Lx - Ly| ≤ M * Ly * ‖x - y‖ := by
    have hEq : Lx - Ly = ∑ j : 𝒜, (fvColSum π ω j : ℝ) * (x j - y j) := by
      simp only [Lx, Ly, ietTotalLength_mulVec_rvPathMatReal, ← Finset.sum_sub_distrib, mul_sub]
    rw [hEq]
    calc |∑ j : 𝒜, (fvColSum π ω j : ℝ) * (x j - y j)|
        ≤ ∑ j : 𝒜, |(fvColSum π ω j : ℝ) * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : 𝒜, (fvColSum π ω j : ℝ) * ‖(x - y) j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Pi.sub_apply, Real.norm_eq_abs]
      _ ≤ ∑ j : 𝒜, (fvColSum π ω j : ℝ) * ‖x - y‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (Nat.cast_nonneg _)
      _ = (∑ j : 𝒜, (fvColSum π ω j : ℝ)) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * Ly * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum_col (norm_nonneg _)
  set a := Lx⁻¹
  set b := Ly⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hLx_pos
  have hb_pos : 0 < b := inv_pos.mpr hLy_pos
  have ha_le : a ≤ M * b := by
    have hLy_le : Ly ≤ M * Lx := ietTotalLength_mulVec_le_dist_mul hπ hm hγ₀_pos ω hy hx
    have h1 : Ly * Lx⁻¹ ≤ M := by
      rw [← div_eq_mul_inv, div_le_iff₀ hLx_pos]; exact hLy_le
    calc a = Ly⁻¹ * (Ly * Lx⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLy_pos.ne', one_mul]
      _ ≤ Ly⁻¹ * M := mul_le_mul_of_nonneg_left h1 hb_pos.le
      _ = M * b := mul_comm _ _
  have hab_diff : |a - b| ≤ M * a * ‖x - y‖ := by
    have hEq : a - b = (Ly - Lx) / (Lx * Ly) := by
      have hLne : Lx * Ly ≠ 0 := (mul_pos hLx_pos hLy_pos).ne'
      rw [eq_div_iff hLne, sub_mul]
      have h1 : a * (Lx * Ly) = Ly := by
        rw [← mul_assoc, inv_mul_cancel₀ hLx_pos.ne', one_mul]
      have h2 : b * (Lx * Ly) = Lx := by
        rw [mul_comm Lx Ly, ← mul_assoc, inv_mul_cancel₀ hLy_pos.ne', one_mul]
      rw [h1, h2]
    rw [hEq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hLx_pos hLy_pos),
      div_le_iff₀ (mul_pos hLx_pos hLy_pos)]
    have hEqR : M * a * ‖x - y‖ * (Lx * Ly) = M * Ly * ‖x - y‖ := by
      have h1 : a * Lx = 1 := inv_mul_cancel₀ hLx_pos.ne'
      calc M * a * ‖x - y‖ * (Lx * Ly) = M * (a * Lx) * Ly * ‖x - y‖ := by ring
        _ = M * Ly * ‖x - y‖ := by rw [h1, mul_one]
    rw [hEqR]
    exact hL_diff
  set d := Fintype.card 𝒜
  have hpow_eq : rvJac π ω x - rvJac π ω y = a ^ d - b ^ d := by
    simp only [rvJac_def, a, b, inv_pow, Lx, Ly, d]
  rw [hpow_eq, ← geom_sum₂_mul a b d, abs_mul]
  have hsum_le : |∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)| ≤
      (d : ℝ) * M ^ (d - 1) * b ^ (d - 1) := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    rw [abs_of_nonneg hnn]
    calc ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)
        ≤ ∑ _i ∈ Finset.range d, M ^ (d - 1) * b ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < d := Finset.mem_range.mp hi
          have hi_le : i ≤ d - 1 := Nat.le_sub_one_of_lt hi_lt
          calc a ^ i * b ^ (d - 1 - i)
              ≤ (M * b) ^ i * b ^ (d - 1 - i) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_pos.le ha_le i) (by positivity)
            _ = M ^ i * (b ^ i * b ^ (d - 1 - i)) := by rw [mul_pow, mul_assoc]
            _ = M ^ i * b ^ (d - 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
            _ ≤ M ^ (d - 1) * b ^ (d - 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge hi_le) (by positivity)
      _ = (d : ℝ) * M ^ (d - 1) * b ^ (d - 1) := by
          simp [Finset.sum_const, mul_assoc]
  have hd_pos : 1 ≤ d := Fintype.card_pos
  calc |∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)| * |a - b|
      ≤ ((d : ℝ) * M ^ (d - 1) * b ^ (d - 1)) * (M * a * ‖x - y‖) :=
        mul_le_mul hsum_le hab_diff (abs_nonneg _) (by positivity)
    _ ≤ ((d : ℝ) * M ^ (d - 1) * b ^ (d - 1)) * (M * (M * b) * ‖x - y‖) := by gcongr
    _ = (d : ℝ) * M ^ (d + 1) * b ^ d * ‖x - y‖ := by
        have hMd : M ^ (d - 1) * M * M = M ^ (d + 1) := by
          calc M ^ (d - 1) * M * M = M ^ (d - 1 + 1 + 1) := by simp [pow_add, pow_one, mul_assoc]
            _ = M ^ (d + 1) := by congr 1; omega
        have hbd : b ^ (d - 1) * b = b ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel hd_pos]
        calc (d : ℝ) * M ^ (d - 1) * b ^ (d - 1) * (M * (M * b) * ‖x - y‖)
            = (d : ℝ) * (M ^ (d - 1) * M * M) * (b ^ (d - 1) * b) * ‖x - y‖ := by ring
          _ = (d : ℝ) * M ^ (d + 1) * b ^ d * ‖x - y‖ := by rw [hMd, hbd]
    _ = rvJacLipConst π γ₀ * rvJac π ω y * ‖x - y‖ := by
        rw [rvJacLipConst_def, rvJac_def, inv_pow]

end ClosureAndJacobian

section FirstReturnLists

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Type of first-return words to `(π, γ₀)`. -/
abbrev FirstReturnWord (π : PermPair 𝒜) (γ₀ : List Bool) : Type :=
  {η : List Bool // IsFirstReturnWord π γ₀ η}

/-- Type of `n`-tuples of first-return words to `(π, γ₀)`. -/
abbrev FirstReturnList (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ) : Type :=
  {ws : List (List Bool) // ws.length = n ∧ ∀ η ∈ ws, IsFirstReturnWord π γ₀ η}

/-- Equivalence `FirstReturnWord π γ₀ × FirstReturnList π γ₀ n ≃ FirstReturnList π γ₀ (n + 1)`
splitting off the first return word on the left (`cons`). -/
def firstReturnListConsEquiv (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ) :
    FirstReturnWord π γ₀ × FirstReturnList π γ₀ n ≃ FirstReturnList π γ₀ (n + 1) where
  toFun p :=
    ⟨p.1.val :: p.2.val, by simp [p.2.property.1], fun η hη ↦ by
      rcases List.mem_cons.mp hη with rfl | hmem
      · exact p.1.property
      · exact p.2.property.2 η hmem⟩
  invFun ws :=
    match h : ws.val with
    | [] => absurd (by simpa [h] using ws.property.1) (Nat.zero_ne_add_one n)
    | η :: t =>
      (⟨η, ws.property.2 η (by simp [h])⟩,
        ⟨t, by
            have hl := ws.property.1
            rw [h, List.length_cons] at hl
            exact Nat.succ.inj hl,
          fun w hw ↦ ws.property.2 w (by simp [h, hw])⟩)
  left_inv _ := rfl
  right_inv ws := by
    rcases ws with ⟨l, hlen, hmem⟩
    cases l with
    | nil => simp at hlen
    | cons _ _ => rfl

@[simp] lemma firstReturnListConsEquiv_val (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ)
    (p : FirstReturnWord π γ₀ × FirstReturnList π γ₀ n) :
    (firstReturnListConsEquiv π γ₀ n p).val = p.1.val :: p.2.val := rfl

/-- Equivalence `FirstReturnList π γ₀ n × FirstReturnWord π γ₀ ≃ FirstReturnList π γ₀ (n + 1)`
appending a first return word on the right (`snoc`). -/
def firstReturnListSnocEquiv (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ) :
    FirstReturnList π γ₀ n × FirstReturnWord π γ₀ ≃ FirstReturnList π γ₀ (n + 1) where
  toFun p :=
    ⟨p.1.val ++ [p.2.val], by simp [p.1.property.1], fun η hη ↦ by
      rcases List.mem_append.mp hη with hmem | hmem
      · exact p.1.property.2 η hmem
      · rw [List.mem_singleton.mp hmem]; exact p.2.property⟩
  invFun ws :=
    if hne : ws.val = [] then
      absurd (by simpa [hne] using ws.property.1) (Nat.zero_ne_add_one n)
    else
      (⟨ws.val.dropLast, by
          rw [List.length_dropLast, ws.property.1, Nat.add_sub_cancel],
          fun w hw ↦ ws.property.2 w (List.dropLast_subset ws.val hw)⟩,
        ⟨ws.val.getLast hne, ws.property.2 _ (List.getLast_mem hne)⟩)
  left_inv p := by
    rcases p with ⟨⟨t, hlen, hmem⟩, ⟨η, hη⟩⟩
    have hne : t ++ [η] ≠ [] := List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil η [])
    ext <;> simp [hne, List.dropLast_append_of_ne_nil]
  right_inv ws := by
    rcases ws with ⟨l, hlen, hmem⟩
    have hne : l ≠ [] := fun h ↦ by simp [h] at hlen
    ext
    simp [hne, List.dropLast_append_getLast]

@[simp] lemma firstReturnListSnocEquiv_val (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ)
    (p : FirstReturnList π γ₀ n × FirstReturnWord π γ₀) :
    (firstReturnListSnocEquiv π γ₀ n p).val = p.1.val ++ [p.2.val] := rfl

lemma ae_mem_rvSimplexCyl_rvRefMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    ∀ᵐ y ∂(rvRefMeasure π γ₀), y ∈ rvSimplexCyl π γ₀ := by
  rw [ae_iff, rvRefMeasure_def, smul_apply,
    Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
  have hempty : {a | a ∉ rvSimplexCyl π γ₀} ∩ rvSimplexCyl π γ₀ = ∅ := by
    ext x; simp
  rw [hempty, measure_empty, smul_zero]

lemma rvPathPerm_flatten_firstReturnList {π : PermPair 𝒜} {γ₀ : List Bool}
    {ws : List (List Bool)} (hws : ∀ η ∈ ws, IsFirstReturnWord π γ₀ η) :
    fvPathPerm ws.flatten π = π := by
  induction ws with
  | nil => rfl
  | cons η t ih =>
    rw [List.flatten_cons, fvPathPerm_append,
      (hws η (List.mem_cons_self ..)).2.1]
    exact ih fun w hw ↦ hws w (List.mem_cons_of_mem η hw)

lemma rvSimplexCyl_firstReturnList_subset {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    {n : ℕ} (ws : FirstReturnList π γ₀ n) :
    rvSimplexCyl π (ws.val.flatten ++ γ₀) ⊆ rvSimplexCyl π γ₀ := by
  rcases ws with ⟨l, _, hmem⟩
  cases l with
  | nil => simp
  | cons η t =>
    have hη := hmem η (List.mem_cons_self ..)
    obtain ⟨σ, hσ⟩ := hη.1
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hfl : (η :: t).flatten ++ γ₀ = γ₀ ++ (σ ++ (t.flatten ++ γ₀)) := by
      rw [List.flatten_cons, ← hσ, List.append_assoc, List.append_assoc]
    rw [hfl] at hx
    exact rvCylinder_append_subset hπ hm γ₀ _ hx.2

lemma rvSimplexCyl_firstReturnList_disjoint {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) (n : ℕ) :
    Pairwise fun ws₁ ws₂ : FirstReturnList π γ₀ n ↦
      Disjoint (rvSimplexCyl π (ws₁.val.flatten ++ γ₀))
        (rvSimplexCyl π (ws₂.val.flatten ++ γ₀)) := by
  induction n with
  | zero =>
    intro ws₁ ws₂ hne
    exfalso; apply hne; ext
    rw [List.eq_nil_of_length_eq_zero ws₁.property.1, List.eq_nil_of_length_eq_zero ws₂.property.1]
  | succ n ih =>
    intro ws₁ ws₂ hne
    rcases ws₁ with ⟨l₁, hl₁, hm₁⟩
    rcases ws₂ with ⟨l₂, hl₂, hm₂⟩
    cases l₁ with
    | nil => simp at hl₁
    | cons η₁ t₁ =>
      cases l₂ with
      | nil => simp at hl₂
      | cons η₂ t₂ =>
        have hη₁ : IsFirstReturnWord π γ₀ η₁ := hm₁ η₁ (List.mem_cons_self ..)
        have hη₂ : IsFirstReturnWord π γ₀ η₂ := hm₂ η₂ (List.mem_cons_self ..)
        let ht₁ : FirstReturnList π γ₀ n :=
          ⟨t₁, Nat.succ.inj (by simpa using hl₁), fun w hw ↦ hm₁ w (List.mem_cons_of_mem η₁ hw)⟩
        let ht₂ : FirstReturnList π γ₀ n :=
          ⟨t₂, Nat.succ.inj (by simpa using hl₂), fun w hw ↦ hm₂ w (List.mem_cons_of_mem η₂ hw)⟩
        by_cases hη : η₁ = η₂
        · subst hη
          have ht_ne : ht₁ ≠ ht₂ := fun heq ↦
            hne (Subtype.ext (congrArg (η₁ :: ·) (congrArg Subtype.val heq)))
          have hdisj := ih ht_ne
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          rw [List.flatten_cons, List.append_assoc,
            rvSimplexCyl_append_eq_projAction hπ hm hη₁.2.1] at hx₁ hx₂
          obtain ⟨y₁, hy₁, rfl⟩ := hx₁
          obtain ⟨y₂, hy₂, heq⟩ := hx₂
          have hF₁ := (rvInducedMap_projAction hπ hm hγ₀_ne hη₁
            (rvSimplexCyl_firstReturnList_subset hπ hm ht₁ hy₁)).1
          have hF₂ := (rvInducedMap_projAction hπ hm hγ₀_ne hη₁
            (rvSimplexCyl_firstReturnList_subset hπ hm ht₂ hy₂)).1
          have hy_eq : y₁ = y₂ := by rw [← hF₁, ← hF₂, heq]
          exact Set.disjoint_left.mp hdisj hy₁ (hy_eq ▸ hy₂)
        · refine (rvSimplexCyl_firstReturn_disjoint hπ hm hγ₀_ne hη₁ hη₂ hη).mono ?_ ?_
          · intro x hx
            rw [List.flatten_cons, List.append_assoc,
              rvSimplexCyl_append_eq_projAction hπ hm hη₁.2.1] at hx
            obtain ⟨y, hy, rfl⟩ := hx
            rw [rvSimplexCyl_append_eq_projAction hπ hm hη₁.2.1]
            exact ⟨y, rvSimplexCyl_firstReturnList_subset hπ hm ht₁ hy, rfl⟩
          · intro x hx
            rw [List.flatten_cons, List.append_assoc,
              rvSimplexCyl_append_eq_projAction hπ hm hη₂.2.1] at hx
            obtain ⟨y, hy, rfl⟩ := hx
            rw [rvSimplexCyl_append_eq_projAction hπ hm hη₂.2.1]
            exact ⟨y, rvSimplexCyl_firstReturnList_subset hπ hm ht₂ hy, rfl⟩

lemma rvSimplexMeasure_firstReturnList_sdiff {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) (n : ℕ) :
    rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀ \
      ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.val.flatten ++ γ₀)) = 0 := by
  classical
  induction n with
  | zero =>
    have hsub : rvSimplexCyl π γ₀ \
        ⋃ ws : FirstReturnList π γ₀ 0, rvSimplexCyl π (ws.val.flatten ++ γ₀) = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      intro hx
      exact ⟨⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, by simpa using hx⟩
    rw [hsub, measure_empty]
  | succ n ih =>
    let U₁ : Set (𝒜 → ℝ) :=
      ⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.val ++ γ₀)
    let U_n : Set (𝒜 → ℝ) :=
      ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.val.flatten ++ γ₀)
    let U_succ : Set (𝒜 → ℝ) :=
      ⋃ ws : FirstReturnList π γ₀ (n + 1), rvSimplexCyl π (ws.val.flatten ++ γ₀)
    have hU₁ : rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀ \ U₁) = 0 := by
      have h := ae_exists_firstReturnWord_rvSimplexCyl hπ hm hunb
      have heq : (⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η},
          rvSimplexCyl π (η ++ γ₀)) = U₁ := by
        ext x; simp [U₁]
      rwa [heq] at h
    have hstep : ∀ η : FirstReturnWord π γ₀,
        rvSimplexMeasure 𝒜 (rvSimplexCyl π (η.val ++ γ₀) \ U_succ) = 0 := by
      intro η
      have hsub : rvSimplexCyl π (η.val ++ γ₀) \ U_succ ⊆
          rvProjAction (rvPathMatReal η.val π) '' (rvSimplexCyl π γ₀ \ U_n) := by
        intro x ⟨hxη, hxnot⟩
        rw [rvSimplexCyl_append_eq_projAction hπ hm η.property.2.1] at hxη
        obtain ⟨y, hy, rfl⟩ := hxη
        refine ⟨y, ⟨hy, fun hyU ↦ hxnot ?_⟩, rfl⟩
        obtain ⟨ws, hws⟩ := Set.mem_iUnion.mp hyU
        refine Set.mem_iUnion.mpr ⟨firstReturnListConsEquiv π γ₀ n (η, ws), ?_⟩
        have hfl : (firstReturnListConsEquiv π γ₀ n (η, ws)).val.flatten ++ γ₀ =
            η.val ++ (ws.val.flatten ++ γ₀) := by
          simp [firstReturnListConsEquiv_val, List.append_assoc]
        rw [hfl, rvSimplexCyl_append_eq_projAction hπ hm η.property.2.1]
        exact ⟨y, hws, rfl⟩
      have hmeas_diff : MeasurableSet (rvSimplexCyl π γ₀ \ U_n) :=
        (measurableSet_rvSimplexCyl hπ hm γ₀).diff
          (MeasurableSet.iUnion fun ws ↦ measurableSet_rvSimplexCyl hπ hm _)
      have hdet : |(rvPathMatReal η.val π).det| = 1 := by
        rw [det_rvPathMatReal hπ hm η.val, abs_one]
      have himg := (rvSimplexMeasure_projAction_image (rvPathMatReal_entry_nonneg η.val π) hdet
        hmeas_diff (Set.sdiff_subset.trans fun _ hx ↦ hx.1)).2
      have hzero : rvSimplexMeasure 𝒜
          (rvProjAction (rvPathMatReal η.val π) '' (rvSimplexCyl π γ₀ \ U_n)) = 0 := by
        rw [himg, Measure.restrict_eq_zero.mpr ih, lintegral_zero_measure]
      exact measure_mono_null hsub hzero
    have hcov : rvSimplexCyl π γ₀ \ U_succ ⊆
        (rvSimplexCyl π γ₀ \ U₁) ∪
          ⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.val ++ γ₀) \ U_succ := by
      intro x ⟨hx, hnot⟩
      by_cases hx₁ : x ∈ U₁
      · right
        obtain ⟨η, hη⟩ := Set.mem_iUnion.mp hx₁
        exact Set.mem_iUnion.mpr ⟨η, hη, hnot⟩
      · exact Or.inl ⟨hx, hx₁⟩
    exact measure_mono_null hcov (measure_union_null hU₁ (measure_iUnion_null hstep))

lemma rvInducedMap_iterate_projAction {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ []) :
    ∀ (n : ℕ) (ws : FirstReturnList π γ₀ n) {y : 𝒜 → ℝ}, y ∈ rvSimplexCyl π γ₀ →
      (rvInducedMap π γ₀)^[n] (rvProjAction (rvPathMatReal ws.val.flatten π) y) = y := by
  classical
  intro n
  induction n with
  | zero =>
    intro ws y hy
    have hnil : ws.val = [] := List.eq_nil_of_length_eq_zero ws.property.1
    rw [hnil, List.flatten_nil, rvPathMatReal_nil, Function.iterate_zero_apply,
      rvProjAction_def, Matrix.one_mulVec]
    exact rvProj_eq_self hy.1
  | succ n ih =>
    intro ws y hy
    rcases ws with ⟨l, hl, hmem⟩
    cases l with
    | nil => simp at hl
    | cons η t =>
      have hη : IsFirstReturnWord π γ₀ η := hmem η (List.mem_cons_self ..)
      let ht : FirstReturnList π γ₀ n :=
        ⟨t, Nat.succ.inj (by simpa using hl), fun w hw ↦ hmem w (List.mem_cons_of_mem η hw)⟩
      have hperm_t := rvPathPerm_flatten_firstReturnList ht.property.2
      have hmat : rvPathMatReal (η :: t).flatten π =
          rvPathMatReal η π * rvPathMatReal t.flatten π := by
        rw [List.flatten_cons, rvPathMatReal_append, hη.2.1]
      have hdet_t : (rvPathMatReal t.flatten π).det ≠ 0 := by
        rw [det_rvPathMatReal hπ hm t.flatten]; exact one_ne_zero
      have hproj : rvProjAction (rvPathMatReal (η :: t).flatten π) y =
          rvProjAction (rvPathMatReal η π) (rvProjAction (rvPathMatReal t.flatten π) y) := by
        rw [hmat]
        exact rvProjAction_mul (rvPathMatReal_entry_nonneg t.flatten π) hdet_t hy.1.1
      have hTy_mem : rvProjAction (rvPathMatReal t.flatten π) y ∈ rvSimplexCyl π γ₀ := by
        have hm1 : rvProjAction (rvPathMatReal t.flatten π) y ∈
            rvSimplexCyl π (t.flatten ++ γ₀) := by
          rw [rvSimplexCyl_append_eq_projAction hπ hm hperm_t]
          exact ⟨y, hy, rfl⟩
        exact rvSimplexCyl_firstReturnList_subset hπ hm ht hm1
      rw [hproj, Function.iterate_succ_apply,
        (rvInducedMap_projAction hπ hm hγ₀_ne hη hTy_mem).1]
      exact ih ht hy

/-- Exact pushforward identity: pushing forward `rvJac π ω · μ₀` by `T_{B_ω}` equals
`μ₀.restrict (rvSimplexCyl π (ω ++ γ₀))`. -/
lemma map_withDensity_rvJac_rvRefMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ ω : List Bool}
    (hperm : fvPathPerm ω π = π) (hsub : rvSimplexCyl π (ω ++ γ₀) ⊆ rvSimplexCyl π γ₀) :
    ((rvRefMeasure π γ₀).withDensity fun y ↦ ENNReal.ofReal (rvJac π ω y)).map
      (rvProjAction (rvPathMatReal ω π)) =
      (rvRefMeasure π γ₀).restrict (rvSimplexCyl π (ω ++ γ₀)) := by
  classical
  set T := rvProjAction (rvPathMatReal ω π)
  have hT_meas : Measurable T := measurable_rvProjAction _
  have hdet : |(rvPathMatReal ω π).det| = 1 := by
    rw [det_rvPathMatReal hπ hm ω, abs_one]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hT_meas hE, withDensity_apply _ (hT_meas hE),
    Measure.restrict_apply hE, rvRefMeasure_def]
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_apply, smul_eq_mul,
    Measure.restrict_restrict (hT_meas hE),
    Measure.restrict_apply (hE.inter (measurableSet_rvSimplexCyl hπ hm (ω ++ γ₀)))]
  have hS_meas : MeasurableSet (T ⁻¹' E ∩ rvSimplexCyl π γ₀) :=
    (hT_meas hE).inter (measurableSet_rvSimplexCyl hπ hm γ₀)
  have hS_sub : T ⁻¹' E ∩ rvSimplexCyl π γ₀ ⊆ rvSimplex 𝒜 := fun _ hx ↦ hx.2.1
  have himg := (rvSimplexMeasure_projAction_image (rvPathMatReal_entry_nonneg ω π) hdet
    hS_meas hS_sub).2
  have hT_img : T '' (T ⁻¹' E ∩ rvSimplexCyl π γ₀) = E ∩ rvSimplexCyl π (ω ++ γ₀) := by
    rw [Set.image_preimage_inter, ← rvSimplexCyl_append_eq_projAction hπ hm hperm]
  have hcap : E ∩ rvSimplexCyl π (ω ++ γ₀) ∩ rvSimplexCyl π γ₀ =
      E ∩ rvSimplexCyl π (ω ++ γ₀) := by
    ext x; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub h.2⟩⟩
  rw [hcap, ← hT_img, himg]
  rfl

lemma rvRefMeasure_rvSimplexCyl_append {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ ω : List Bool}
    (hperm : fvPathPerm ω π = π) (hsub : rvSimplexCyl π (ω ++ γ₀) ⊆ rvSimplexCyl π γ₀) :
    rvRefMeasure π γ₀ (rvSimplexCyl π (ω ++ γ₀)) =
      ∫⁻ y, ENNReal.ofReal (rvJac π ω y) ∂(rvRefMeasure π γ₀) := by
  have hmap := map_withDensity_rvJac_rvRefMeasure hπ hm hperm hsub
  have h1 := congrArg (fun ν : Measure (𝒜 → ℝ) ↦ ν Set.univ) hmap
  simp only [Measure.map_apply (measurable_rvProjAction _) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_apply_univ] at h1
  exact h1.symm

lemma rvRefMeasure_rvSimplexCyl_firstReturnList_sum {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) (n : ℕ) :
    ∑' ws : FirstReturnList π γ₀ n,
      rvRefMeasure π γ₀ (rvSimplexCyl π (ws.val.flatten ++ γ₀)) = 1 := by
  have hprob : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
    isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hdisj := rvSimplexCyl_firstReturnList_disjoint hπ hm hunb.1 n
  have hmeas : ∀ ws : FirstReturnList π γ₀ n,
      MeasurableSet (rvSimplexCyl π (ws.val.flatten ++ γ₀)) := fun ws ↦
    measurableSet_rvSimplexCyl hπ hm _
  rw [← measure_iUnion hdisj hmeas]
  set U := ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.val.flatten ++ γ₀)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hmeas
  have hnull : rvRefMeasure π γ₀ Uᶜ = 0 := by
    rw [rvRefMeasure_def, smul_apply,
      Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
    have hset : Uᶜ ∩ rvSimplexCyl π γ₀ = rvSimplexCyl π γ₀ \ U := by
      ext x; simp [and_comm]
    rw [hset, rvSimplexMeasure_firstReturnList_sdiff hπ hm hunb n, smul_zero]
  have htot := measure_add_measure_compl (μ := rvRefMeasure π γ₀) hU_meas
  rw [hnull, add_zero, hprob.measure_univ] at htot
  exact htot

lemma summable_rvJac_firstReturnList {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) {y : 𝒜 → ℝ} (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    Summable (fun ws : FirstReturnList π γ₀ n ↦ rvJac π ws.val.flatten y) ∧
    (rvDistConst π γ₀)⁻¹ ≤ ∑' ws : FirstReturnList π γ₀ n, rvJac π ws.val.flatten y ∧
    ∑' ws : FirstReturnList π γ₀ n, rvJac π ws.val.flatten y ≤ rvDistConst π γ₀ := by
  have hprob : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
    isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  have hhyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  have hae := ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀
  have hcomp : ∀ ws : FirstReturnList π γ₀ n,
      ENNReal.ofReal ((rvDistConst π γ₀)⁻¹ * rvJac π ws.val.flatten y) ≤
        rvRefMeasure π γ₀ (rvSimplexCyl π (ws.val.flatten ++ γ₀)) ∧
      rvRefMeasure π γ₀ (rvSimplexCyl π (ws.val.flatten ++ γ₀)) ≤
        ENNReal.ofReal (rvDistConst π γ₀ * rvJac π ws.val.flatten y) := by
    intro ws
    have hperm := rvPathPerm_flatten_firstReturnList ws.property.2
    have hsub := rvSimplexCyl_firstReturnList_subset hπ hm ws
    rw [rvRefMeasure_rvSimplexCyl_append hπ hm hperm hsub]
    constructor
    · calc ENNReal.ofReal ((rvDistConst π γ₀)⁻¹ * rvJac π ws.val.flatten y)
          = ∫⁻ _x, ENNReal.ofReal ((rvDistConst π γ₀)⁻¹ * rvJac π ws.val.flatten y)
              ∂(rvRefMeasure π γ₀) := by rw [lintegral_const, hprob.measure_univ, mul_one]
        _ ≤ ∫⁻ x, ENNReal.ofReal (rvJac π ws.val.flatten x) ∂(rvRefMeasure π γ₀) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with x hx
            exact ENNReal.ofReal_le_ofReal
              (dist_inv_mul_rvJac_le hπ hm hγ₀_pos _ (subset_closure hx) hy)
    · calc ∫⁻ x, ENNReal.ofReal (rvJac π ws.val.flatten x) ∂(rvRefMeasure π γ₀)
          ≤ ∫⁻ _x, ENNReal.ofReal (rvDistConst π γ₀ * rvJac π ws.val.flatten y)
              ∂(rvRefMeasure π γ₀) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with x hx
            exact ENNReal.ofReal_le_ofReal
              (rvJac_le_dist_mul hπ hm hγ₀_pos _ (subset_closure hx) hy)
        _ = ENNReal.ofReal (rvDistConst π γ₀ * rvJac π ws.val.flatten y) := by
            rw [lintegral_const, hprob.measure_univ, mul_one]
  have hsum_one := rvRefMeasure_rvSimplexCyl_firstReturnList_sum hπ hm hunb n
  have htsum_le : (∑' ws : FirstReturnList π γ₀ n,
      ENNReal.ofReal (rvJac π ws.val.flatten y)) ≤ ENNReal.ofReal (rvDistConst π γ₀) := by
    have h1 : ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
        (∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y)) ≤ 1 := by
      rw [← ENNReal.tsum_mul_left, ← hsum_one]
      refine tsum_le_tsum fun ws ↦ ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le)]
      exact (hcomp ws).1
    calc ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y)
        = ENNReal.ofReal (rvDistConst π γ₀) *
            (ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
              ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hD_pos.le, mul_inv_cancel₀ hD_pos.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (rvDistConst π γ₀) * 1 := mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal (rvDistConst π γ₀) := mul_one _
  have htsum_ge : ENNReal.ofReal (rvDistConst π γ₀)⁻¹ ≤
      ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y) := by
    have h1 : 1 ≤ ENNReal.ofReal (rvDistConst π γ₀) *
        ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y) := by
      rw [← ENNReal.tsum_mul_left, ← hsum_one]
      refine tsum_le_tsum fun ws ↦ ?_
      rw [← ENNReal.ofReal_mul hD_pos.le]
      exact (hcomp ws).2
    calc ENNReal.ofReal (rvDistConst π γ₀)⁻¹
        = ENNReal.ofReal (rvDistConst π γ₀)⁻¹ * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (rvDistConst π γ₀)⁻¹ *
            (ENNReal.ofReal (rvDistConst π γ₀) *
              ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y)) :=
          mul_le_mul' le_rfl h1
      _ = ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hD_pos.le),
            inv_mul_cancel₀ hD_pos.ne', ENNReal.ofReal_one, one_mul]
  have hnn : ∀ ws : FirstReturnList π γ₀ n, 0 ≤ rvJac π ws.val.flatten y := fun ws ↦
    rvJac_nonneg _ hhyS.1
  have hsumm : Summable (fun ws : FirstReturnList π γ₀ n ↦ rvJac π ws.val.flatten y) := by
    refine summable_of_sum_le hnn (c := rvDistConst π γ₀) fun s ↦ ?_
    have hfin : ENNReal.ofReal (∑ ws ∈ s, rvJac π ws.val.flatten y) ≤
        ENNReal.ofReal (rvDistConst π γ₀) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun ws _ ↦ hnn ws]
      exact (sum_le_tsum s).trans htsum_le
    exact (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp hfin
  have hofReal : ENNReal.ofReal (∑' ws : FirstReturnList π γ₀ n, rvJac π ws.val.flatten y) =
      ∑' ws : FirstReturnList π γ₀ n, ENNReal.ofReal (rvJac π ws.val.flatten y) :=
    ENNReal.ofReal_tsum_of_nonneg hnn hsumm
  refine ⟨hsumm, ?_, ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn), hofReal]
    exact htsum_ge
  · rw [← ENNReal.ofReal_le_ofReal_iff hD_pos.le, hofReal]
    exact htsum_le

end FirstReturnLists

section ProjectiveContraction

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Maximum coordinate ratio `max_α (x α / y α)`. -/
noncomputable def rvRatioMax (x y : 𝒜 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun α ↦ x α / y α

/-- Minimum coordinate ratio `min_α (x α / y α)`. -/
noncomputable def rvRatioMin (x y : 𝒜 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun α ↦ x α / y α

/-- Elementary projective oscillation `rvOsc x y = (max_α x_α / y_α) / (min_α x_α / y_α) - 1`. -/
noncomputable def rvOsc (x y : 𝒜 → ℝ) : ℝ :=
  rvRatioMax x y / rvRatioMin x y - 1

lemma rvRatioMax_def (x y : 𝒜 → ℝ) :
    rvRatioMax x y = Finset.univ.sup' Finset.univ_nonempty fun α ↦ x α / y α := rfl

lemma rvRatioMin_def (x y : 𝒜 → ℝ) :
    rvRatioMin x y = Finset.univ.inf' Finset.univ_nonempty fun α ↦ x α / y α := rfl

lemma rvOsc_def (x y : 𝒜 → ℝ) :
    rvOsc x y = rvRatioMax x y / rvRatioMin x y - 1 := rfl

lemma rvRatioMin_pos {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    0 < rvRatioMin x y := by
  rw [rvRatioMin_def, Finset.lt_inf'_iff]
  exact fun α _ ↦ div_pos (hx α) (hy α)

lemma rvRatioMin_le_one {x y : 𝒜 → ℝ} (hx : x ∈ rvSimplex 𝒜) (hy : y ∈ rvSimplex 𝒜) :
    rvRatioMin x y ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hlt : ∀ α : 𝒜, y α < x α := fun α ↦ by
    have h1 : 1 < x α / y α := lt_of_lt_of_le hgt
      (Finset.inf'_le (f := fun β ↦ x β / y β) (Finset.mem_univ α))
    exact (one_lt_div (hy.1 α)).mp h1
  have hsum : ∑ α : 𝒜, y α < ∑ α : 𝒜, x α :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ ↦ hlt α
  rw [← ietTotalLength_apply, ← ietTotalLength_apply, hx.2, hy.2] at hsum
  exact lt_irrefl 1 hsum

lemma one_le_rvRatioMax {x y : 𝒜 → ℝ} (hx : x ∈ rvSimplex 𝒜) (hy : y ∈ rvSimplex 𝒜) :
    1 ≤ rvRatioMax x y := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ α : 𝒜, x α < y α := fun α ↦ by
    have h2 : x α / y α < 1 := lt_of_le_of_lt
      (Finset.le_sup' (f := fun β ↦ x β / y β) (Finset.mem_univ α)) hlt
    exact (div_lt_one (hy.1 α)).mp h2
  have hsum : ∑ α : 𝒜, x α < ∑ α : 𝒜, y α :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ ↦ h1 α
  rw [← ietTotalLength_apply, ← ietTotalLength_apply, hx.2, hy.2] at hsum
  exact lt_irrefl 1 hsum

lemma norm_sub_le_rvOsc {x y : 𝒜 → ℝ} (hx : x ∈ rvSimplex 𝒜) (hy : y ∈ rvSimplex 𝒜) :
    ‖x - y‖ ≤ rvOsc x y := by
  have hm_pos : 0 < rvRatioMin x y := rvRatioMin_pos hx.1 hy.1
  have hm_le : rvRatioMin x y ≤ 1 := rvRatioMin_le_one hx hy
  have hM_ge : 1 ≤ rvRatioMax x y := one_le_rvRatioMax hx hy
  have hosc_nn : 0 ≤ rvOsc x y := by
    rw [rvOsc_def, sub_nonneg, one_le_div hm_pos]
    exact hm_le.trans hM_ge
  refine (pi_norm_le_iff_of_nonneg hosc_nn).mpr fun α ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hy_le : y α ≤ 1 := rvSimplex_coord_le_one hy α
  have hα_le : x α ≤ rvRatioMax x y * y α :=
    (div_le_iff₀ (hy.1 α)).mp (Finset.le_sup' (f := fun β ↦ x β / y β) (Finset.mem_univ α))
  have hα_ge : rvRatioMin x y * y α ≤ x α :=
    (le_div_iff₀ (hy.1 α)).mp (Finset.inf'_le (f := fun β ↦ x β / y β) (Finset.mem_univ α))
  rw [rvOsc_def]
  constructor
  · have h1 : y α - x α ≤ 1 - rvRatioMin x y := by nlinarith [hy.1 α]
    have h2 : 1 - rvRatioMin x y ≤ rvRatioMax x y / rvRatioMin x y - 1 := by
      have h4 : 1 - rvRatioMin x y ≤ (rvRatioMax x y - rvRatioMin x y) / rvRatioMin x y :=
        (le_div_iff₀ hm_pos).mpr (by nlinarith)
      have h5 : (rvRatioMax x y - rvRatioMin x y) / rvRatioMin x y =
          rvRatioMax x y / rvRatioMin x y - 1 := by
        rw [sub_div, div_self hm_pos.ne']
      linarith
    linarith
  · have h1 : x α - y α ≤ rvRatioMax x y - 1 := by nlinarith [hy.1 α]
    have h2 : rvRatioMax x y ≤ rvRatioMax x y / rvRatioMin x y :=
      (le_div_iff₀ hm_pos).mpr (by nlinarith)
    linarith

lemma rvOsc_projAction_le [DecidableEq 𝒜] {B : Matrix 𝒜 𝒜 ℝ} (hnn : ∀ i j, 0 ≤ B i j)
    (hdet : B.det ≠ 0) {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    rvOsc (rvProjAction B x) (rvProjAction B y) ≤ rvOsc x y := by
  have hBx := isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet hx
  have hBy := isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet hy
  have hLx_pos := ietTotalLength_pos_of_pos hBx
  have hLy_pos := ietTotalLength_pos_of_pos hBy
  set m := rvRatioMin x y
  set M := rvRatioMax x y
  set lam := ietTotalLength (B *ᵥ y) / ietTotalLength (B *ᵥ x)
  have hm_pos : 0 < m := rvRatioMin_pos hx hy
  have hlam_pos : 0 < lam := div_pos hLy_pos hLx_pos
  have hbound : ∀ i : 𝒜,
      m * lam ≤ rvProjAction B x i / rvProjAction B y i ∧
      rvProjAction B x i / rvProjAction B y i ≤ M * lam := by
    intro i
    have hratio : rvProjAction B x i / rvProjAction B y i =
        ((B *ᵥ x) i / (B *ᵥ y) i) * lam := by
      simp only [rvProjAction_def, rvProj_def, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [hLx_pos.ne', hLy_pos.ne', (hBy i).ne']
    rw [hratio]
    have hlo : m * (B *ᵥ y) i ≤ (B *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmj : m * y j ≤ x j :=
        (le_div_iff₀ (hy j)).mp (Finset.inf'_le (f := fun β ↦ x β / y β) (Finset.mem_univ j))
      nlinarith [hnn i j]
    have hhi : (B *ᵥ x) i ≤ M * (B *ᵥ y) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hMj : x j ≤ M * y j :=
        (div_le_iff₀ (hy j)).mp (Finset.le_sup' (f := fun β ↦ x β / y β) (Finset.mem_univ j))
      nlinarith [hnn i j]
    constructor
    · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hBy i)).mpr hlo) hlam_pos.le
    · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hBy i)).mpr hhi) hlam_pos.le
  have hM_pos : 0 < M := by
    obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
    exact lt_of_lt_of_le hm_pos
      ((Finset.inf'_le (f := fun β ↦ x β / y β) (Finset.mem_univ α₀)).trans
        (Finset.le_sup' (f := fun β ↦ x β / y β) (Finset.mem_univ α₀)))
  have hM' : rvRatioMax (rvProjAction B x) (rvProjAction B y) ≤ M * lam :=
    Finset.sup'_le _ _ fun i _ ↦ (hbound i).2
  have hm' : m * lam ≤ rvRatioMin (rvProjAction B x) (rvProjAction B y) :=
    Finset.le_inf' _ _ fun i _ ↦ (hbound i).1
  rw [rvOsc_def, rvOsc_def]
  have hdiv : rvRatioMax (rvProjAction B x) (rvProjAction B y) /
      rvRatioMin (rvProjAction B x) (rvProjAction B y) ≤ M / m := by
    calc rvRatioMax (rvProjAction B x) (rvProjAction B y) /
          rvRatioMin (rvProjAction B x) (rvProjAction B y)
        ≤ (M * lam) / (m * lam) :=
          div_le_div₀ (mul_nonneg hM_pos.le hlam_pos.le) hM' (mul_pos hm_pos hlam_pos) hm'
      _ = M / m := mul_div_mul_right M m hlam_pos.ne'
  linarith

/-- **Strict Projective Contraction** of `T_{B_{γ₀}}` in the oscillation metric `rvOsc`. -/
lemma rvOsc_projAction_pos_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    {x y : 𝒜 → ℝ} (hx : x ∈ rvSimplex 𝒜) (hy : y ∈ rvSimplex 𝒜) :
    rvOsc (rvProjAction (rvPathMatReal γ₀ π) x) (rvProjAction (rvPathMatReal γ₀ π) y) ≤
      (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) * rvOsc x y := by
  classical
  set A := rvPathMatReal γ₀ π
  have hnn : ∀ i j, 0 ≤ A i j := rvPathMatReal_entry_nonneg γ₀ π
  have hdet : A.det ≠ 0 := by rw [det_rvPathMatReal hπ hm γ₀]; exact one_ne_zero
  have hAx := isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet hx.1
  have hAy := isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn hdet hy.1
  have hLx_pos := ietTotalLength_pos_of_pos hAx
  have hLy_pos := ietTotalLength_pos_of_pos hAy
  set m := rvRatioMin x y
  set M := rvRatioMax x y
  set M₀ : ℝ := (fvMaxCS π γ₀ : ℝ)
  have hM₀_ge : 2 ≤ M₀ := by
    obtain ⟨β₀⟩ := ‹Nonempty 𝒜›
    have hcol : Fintype.card 𝒜 ≤ fvColSum π γ₀ β₀ := by
      have hc := rvColSum_cast π γ₀ β₀
      have hge : (Fintype.card 𝒜 : ℤ) ≤ ∑ α : 𝒜, fvPathMat γ₀ π α β₀ := by
        calc (Fintype.card 𝒜 : ℤ) = ∑ _α : 𝒜, (1 : ℤ) := by simp
          _ ≤ ∑ α : 𝒜, fvPathMat γ₀ π α β₀ :=
              Finset.sum_le_sum fun α _ ↦ Int.add_one_le_iff.mpr (hγ₀_pos α β₀)
      omega
    change (2 : ℝ) ≤ (fvMaxCS π γ₀ : ℝ)
    exact_mod_cast (hm.trans hcol).trans (fvColSum_le_fvMaxCS π γ₀ β₀)
  have hM₀_pos : 0 < M₀ := by linarith
  have hm_pos : 0 < m := rvRatioMin_pos hx.1 hy.1
  have hm_le : m ≤ 1 := rvRatioMin_le_one hx hy
  have hM_ge : 1 ≤ M := one_le_rvRatioMax hx hy
  set lam := ietTotalLength (A *ᵥ y) / ietTotalLength (A *ᵥ x)
  have hlam_pos : 0 < lam := div_pos hLy_pos hLx_pos
  set m₁ := m + (1 - m) / M₀
  set M₁ := M - (M - 1) / M₀
  have hm₁_ge : m ≤ m₁ := by
    simp only [m₁]; linarith [div_nonneg (sub_nonneg.mpr hm_le) hM₀_pos.le]
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hm_pos hm₁_ge
  have hbound : ∀ i : 𝒜,
      m₁ * lam ≤ rvProjAction A x i / rvProjAction A y i ∧
      rvProjAction A x i / rvProjAction A y i ≤ M₁ * lam := by
    intro i
    have hratio : rvProjAction A x i / rvProjAction A y i =
        ((A *ᵥ x) i / (A *ᵥ y) i) * lam := by
      simp only [rvProjAction_def, rvProj_def, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [hLx_pos.ne', hLy_pos.ne', (hAy i).ne']
    rw [hratio]
    have hAy_le : (A *ᵥ y) i ≤ M₀ := by
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ j : 𝒜, A i j * y j
          ≤ ∑ j : 𝒜, M₀ * y j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (rvPathMatReal_le_rvMaxColSum π γ₀ i j) (hy.1 j).le
        _ = M₀ * ietTotalLength y := by rw [← Finset.mul_sum, ← ietTotalLength_apply]
        _ = M₀ := by rw [hy.2, mul_one]
    have hA_ge_one : ∀ j : 𝒜, (1 : ℝ) ≤ A i j := fun j ↦ by
      rw [show A i j = (fvPathMat γ₀ π i j : ℝ) from rfl]
      exact_mod_cast Int.add_one_le_iff.mpr (hγ₀_pos i j)
    have hlo_diff : 1 - m ≤ (A *ᵥ x) i - m * (A *ᵥ y) i := by
      have hEq : (A *ᵥ x) i - m * (A *ᵥ y) i = ∑ j : 𝒜, A i j * (x j - m * y j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hEq]
      calc 1 - m = ietTotalLength x - m * ietTotalLength y := by rw [hx.2, hy.2, mul_one]
        _ = ∑ j : 𝒜, (x j - m * y j) := by
            simp only [ietTotalLength_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ ∑ j : 𝒜, A i j * (x j - m * y j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hmj : m * y j ≤ x j :=
              (le_div_iff₀ (hy.1 j)).mp
                (Finset.inf'_le (f := fun β ↦ x β / y β) (Finset.mem_univ j))
            nlinarith [hA_ge_one j]
    have hhi_diff : M - 1 ≤ M * (A *ᵥ y) i - (A *ᵥ x) i := by
      have hEq : M * (A *ᵥ y) i - (A *ᵥ x) i = ∑ j : 𝒜, A i j * (M * y j - x j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hEq]
      calc M - 1 = M * ietTotalLength y - ietTotalLength x := by rw [hx.2, hy.2, mul_one]
        _ = ∑ j : 𝒜, (M * y j - x j) := by
            simp only [ietTotalLength_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ ∑ j : 𝒜, A i j * (M * y j - x j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hMj : x j ≤ M * y j :=
              (div_le_iff₀ (hy.1 j)).mp
                (Finset.le_sup' (f := fun β ↦ x β / y β) (Finset.mem_univ j))
            nlinarith [hA_ge_one j]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hlam_pos.le
      have hdiv1 : (1 - m) / M₀ ≤ (1 - m) / (A *ᵥ y) i :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hm_le) (hAy i) hAy_le
      have hdiv2 : (1 - m) / (A *ᵥ y) i ≤ (A *ᵥ x) i / (A *ᵥ y) i - m := by
        rw [div_le_iff₀ (hAy i), sub_mul, div_mul_cancel₀ _ (hAy i).ne']
        exact hlo_diff
      linarith
    · refine mul_le_mul_of_nonneg_right ?_ hlam_pos.le
      have hdiv1 : (M - 1) / M₀ ≤ (M - 1) / (A *ᵥ y) i :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hM_ge) (hAy i) hAy_le
      have hdiv2 : (M - 1) / (A *ᵥ y) i ≤ M - (A *ᵥ x) i / (A *ᵥ y) i := by
        rw [div_le_iff₀ (hAy i), sub_mul, div_mul_cancel₀ _ (hAy i).ne']
        exact hhi_diff
      linarith
  have hM' : rvRatioMax (rvProjAction A x) (rvProjAction A y) ≤ M₁ * lam :=
    Finset.sup'_le _ _ fun i _ ↦ (hbound i).2
  have hm' : m₁ * lam ≤ rvRatioMin (rvProjAction A x) (rvProjAction A y) :=
    Finset.le_inf' _ _ fun i _ ↦ (hbound i).1
  have hdiff_eq : M₁ - m₁ = (1 - M₀⁻¹) * (M - m) := by
    simp only [M₁, m₁]; field_simp [hM₀_pos.ne']; ring
  have hM₁_ge : m₁ ≤ M₁ := by
    have hnn : 0 ≤ (1 - M₀⁻¹) * (M - m) :=
      mul_nonneg (by rw [sub_nonneg, inv_le_one_iff₀]; right; linarith) (by linarith)
    linarith
  rw [rvOsc_def, rvOsc_def]
  calc rvRatioMax (rvProjAction A x) (rvProjAction A y) /
        rvRatioMin (rvProjAction A x) (rvProjAction A y) - 1
      ≤ (M₁ * lam) / (m₁ * lam) - 1 := by
        have h1 : rvRatioMax (rvProjAction A x) (rvProjAction A y) /
            rvRatioMin (rvProjAction A x) (rvProjAction A y) ≤ (M₁ * lam) / (m₁ * lam) :=
          div_le_div₀ (mul_nonneg (lt_of_lt_of_le hm₁_pos hM₁_ge).le hlam_pos.le)
            hM' (mul_pos hm₁_pos hlam_pos) hm'
        linarith
    _ = (M₁ - m₁) / m₁ := by
        rw [mul_div_mul_right M₁ m₁ hlam_pos.ne']; field_simp [hm₁_pos.ne']
    _ ≤ (M₁ - m₁) / m := div_le_div_of_nonneg_left (by linarith) hm_pos hm₁_ge
    _ = (1 - M₀⁻¹) * (M / m - 1) := by rw [hdiff_eq]; field_simp [hm_pos.ne']

/-- Exponential diameter decay of `n`-th level first-return cylinders `Δ(ws.flatten ++ γ₀)`. -/
lemma dist_le_of_mem_rvSimplexCyl_firstReturnList {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (n : ℕ) (ws : FirstReturnList π γ₀ n) {u v : 𝒜 → ℝ}
    (hu : u ∈ rvSimplexCyl π (ws.val.flatten ++ γ₀))
    (hv : v ∈ rvSimplexCyl π (ws.val.flatten ++ γ₀)) :
    dist u v ≤ (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) ^ n * (fvMaxCS π γ₀ : ℝ) ^ 2 := by
  classical
  have hperm := rvPathPerm_flatten_firstReturnList ws.property.2
  rw [rvSimplexCyl_append_eq_projAction hπ hm hperm] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  have hosc_init : rvOsc x y ≤ (fvMaxCS π γ₀ : ℝ) ^ 2 := by
    have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) :=
      Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
    have hratio : ∀ α : 𝒜, (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ x α / y α ∧
        x α / y α ≤ (fvMaxCS π γ₀ : ℝ) := fun α ↦ by
      have hx_ge := rvSimplexCyl_coord_ge hγ₀_pos hx α
      have hy_ge := rvSimplexCyl_coord_ge hγ₀_pos hy α
      have hx_le : x α ≤ 1 := rvSimplex_coord_le_one hx.1 α
      have hy_le : y α ≤ 1 := rvSimplex_coord_le_one hy.1 α
      constructor
      · rw [le_div_iff₀ (hy.1.1 α)]
        calc (fvMaxCS π γ₀ : ℝ)⁻¹ * y α ≤ (fvMaxCS π γ₀ : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hy_le (inv_nonneg.mpr hM_pos.le)
          _ ≤ x α := by linarith
      · rw [div_le_iff₀ (hy.1.1 α)]
        have h1 : 1 ≤ y α * (fvMaxCS π γ₀ : ℝ) :=
          (inv_le_iff_one_le_mul₀ hM_pos).mp hy_ge
        linarith
    have hM_le : rvRatioMax x y ≤ (fvMaxCS π γ₀ : ℝ) :=
      Finset.sup'_le _ _ fun α _ ↦ (hratio α).2
    have hm_ge : (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ rvRatioMin x y :=
      Finset.le_inf' _ _ fun α _ ↦ (hratio α).1
    rw [rvOsc_def]
    have hdiv : rvRatioMax x y / rvRatioMin x y ≤ (fvMaxCS π γ₀ : ℝ) ^ 2 := by
      calc rvRatioMax x y / rvRatioMin x y
          ≤ (fvMaxCS π γ₀ : ℝ) / (fvMaxCS π γ₀ : ℝ)⁻¹ :=
            div_le_div₀ hM_pos.le hM_le (inv_pos.mpr hM_pos) hm_ge
        _ = (fvMaxCS π γ₀ : ℝ) ^ 2 := by rw [div_inv_eq_mul, sq]
    linarith
  have hcontract : ∀ (k : ℕ) (ws' : FirstReturnList π γ₀ k) {a b : 𝒜 → ℝ},
      a ∈ rvSimplex 𝒜 → b ∈ rvSimplex 𝒜 →
      rvOsc (rvProjAction (rvPathMatReal ws'.val.flatten π) a)
        (rvProjAction (rvPathMatReal ws'.val.flatten π) b) ≤
        (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) ^ k * rvOsc a b := by
    intro k
    induction k with
    | zero =>
      intro ws' a b ha hb
      have hnil : ws'.val = [] := List.eq_nil_of_length_eq_zero ws'.property.1
      rw [hnil, List.flatten_nil, rvPathMatReal_nil, pow_zero, one_mul,
        rvProjAction_def, rvProjAction_def, Matrix.one_mulVec, Matrix.one_mulVec,
        rvProj_eq_self ha, rvProj_eq_self hb]
    | succ k ih =>
      intro ws' a b ha hb
      rcases ws' with ⟨l, hl, hmem⟩
      cases l with
      | nil => simp at hl
      | cons η t =>
        have hη : IsFirstReturnWord π γ₀ η := hmem η (List.mem_cons_self ..)
        let ht : FirstReturnList π γ₀ k :=
          ⟨t, Nat.succ.inj (by simpa using hl), fun w hw ↦ hmem w (List.mem_cons_of_mem η hw)⟩
        obtain ⟨σ, hσ⟩ := hη.1
        have hdet_t : (rvPathMatReal t.flatten π).det ≠ 0 := by
          rw [det_rvPathMatReal hπ hm t.flatten]; exact one_ne_zero
        have hdet_σ : (rvPathMatReal σ π).det ≠ 0 := by
          rw [det_rvPathMatReal hπ hm σ]; exact one_ne_zero
        have hmat : rvPathMatReal (η :: t).flatten π =
            rvPathMatReal γ₀ π * (rvPathMatReal σ π * rvPathMatReal t.flatten π) := by
          rw [List.flatten_cons, rvPathMatReal_append, hη.2.1, ← hσ,
            rvPathMatReal_append, hγ₀_loop, Matrix.mul_assoc]
        have hdet_σt : (rvPathMatReal σ π * rvPathMatReal t.flatten π).det ≠ 0 := by
          rw [Matrix.det_mul]; exact mul_ne_zero hdet_σ hdet_t
        have hnn_σt : ∀ i j, 0 ≤ (rvPathMatReal σ π * rvPathMatReal t.flatten π) i j :=
          fun i j ↦ Finset.sum_nonneg fun r _ ↦
            mul_nonneg (rvPathMatReal_entry_nonneg σ π i r)
              (rvPathMatReal_entry_nonneg t.flatten π r j)
        have hS_t : ∀ z ∈ rvSimplex 𝒜,
            rvProjAction (rvPathMatReal t.flatten π) z ∈ rvSimplex 𝒜 := fun z hz ↦
          rvProj_mem_rvSimplex (isPosLengthVec_mulVec_of_nonneg_det_ne_zero
            (rvPathMatReal_entry_nonneg t.flatten π) hdet_t hz.1)
        have hS_σt : ∀ z ∈ rvSimplex 𝒜,
            rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) z ∈ rvSimplex 𝒜 :=
          fun z hz ↦ rvProj_mem_rvSimplex
            (isPosLengthVec_mulVec_of_nonneg_det_ne_zero hnn_σt hdet_σt hz.1)
        have h1 : rvProjAction (rvPathMatReal (η :: t).flatten π) a =
            rvProjAction (rvPathMatReal γ₀ π)
              (rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) a) := by
          rw [hmat]; exact rvProjAction_mul hnn_σt hdet_σt ha.1
        have h2 : rvProjAction (rvPathMatReal (η :: t).flatten π) b =
            rvProjAction (rvPathMatReal γ₀ π)
              (rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) b) := by
          rw [hmat]; exact rvProjAction_mul hnn_σt hdet_σt hb.1
        have hM₀_ge : (1 : ℝ) ≤ (fvMaxCS π γ₀ : ℝ) :=
          Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ₀)
        have hc_nn : 0 ≤ 1 - (fvMaxCS π γ₀ : ℝ)⁻¹ := by
          rw [sub_nonneg, inv_le_one_iff₀]; right; exact hM₀_ge
        rw [h1, h2]
        calc rvOsc (rvProjAction (rvPathMatReal γ₀ π)
                (rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) a))
              (rvProjAction (rvPathMatReal γ₀ π)
                (rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) b))
            ≤ (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) *
                rvOsc (rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) a)
                  (rvProjAction (rvPathMatReal σ π * rvPathMatReal t.flatten π) b) :=
              rvOsc_projAction_pos_le hπ hm hγ₀_pos (hS_σt a ha) (hS_σt b hb)
          _ ≤ (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) *
                rvOsc (rvProjAction (rvPathMatReal t.flatten π) a)
                  (rvProjAction (rvPathMatReal t.flatten π) b) := by
              refine mul_le_mul_of_nonneg_left ?_ hc_nn
              rw [rvProjAction_mul (rvPathMatReal_entry_nonneg t.flatten π) hdet_t ha.1,
                rvProjAction_mul (rvPathMatReal_entry_nonneg t.flatten π) hdet_t hb.1]
              exact rvOsc_projAction_le (rvPathMatReal_entry_nonneg σ π) hdet_σ
                (hS_t a ha).1 (hS_t b hb).1
          _ ≤ (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) *
                ((1 - (fvMaxCS π γ₀ : ℝ)⁻¹) ^ k * rvOsc a b) :=
              mul_le_mul_of_nonneg_left (ih ht ha hb) hc_nn
          _ = (1 - (fvMaxCS π γ₀ : ℝ)⁻¹) ^ (k + 1) * rvOsc a b := by
              rw [pow_succ', mul_assoc]
  have hdet_w : (rvPathMatReal ws.val.flatten π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ws.val.flatten]; exact one_ne_zero
  have hTx : rvProjAction (rvPathMatReal ws.val.flatten π) x ∈ rvSimplex 𝒜 :=
    rvProj_mem_rvSimplex (isPosLengthVec_mulVec_of_nonneg_det_ne_zero
      (rvPathMatReal_entry_nonneg ws.val.flatten π) hdet_w hx.1.1)
  have hTy : rvProjAction (rvPathMatReal ws.val.flatten π) y ∈ rvSimplex 𝒜 :=
    rvProj_mem_rvSimplex (isPosLengthVec_mulVec_of_nonneg_det_ne_zero
      (rvPathMatReal_entry_nonneg ws.val.flatten π) hdet_w hy.1.1)
  have hc_nn : 0 ≤ 1 - (fvMaxCS π γ₀ : ℝ)⁻¹ := by
    rw [sub_nonneg, inv_le_one_iff₀]; right
    exact Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ₀)
  rw [dist_eq_norm]
  exact (norm_sub_le_rvOsc hTx hTy).trans
    ((hcontract n ws hx.1 hy.1).trans
      (mul_le_mul_of_nonneg_left hosc_init (pow_nonneg hc_nn n)))

end ProjectiveContraction

end Dynamics
