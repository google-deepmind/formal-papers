module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.MargulisLemma

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.Index

/-!
# Bieberbach Virtual Abelianity and Simultaneous Block Form for Parabolic Subgroups

This module proves Bieberbach's virtual abelianity theorem and simultaneous block decomposition
for discrete subgroups of the Euclidean isometry subgroup `lorentzEuclideanSubgroup` inside
`O⁺(WithLp 2 (E × ℝ))` (in particular, parabolic stabilizers `parabolicSubgroup Γ sphereInfinity`):

1. **Euclidean isometry subgroup** (`lorentzEuclideanSubgroup`):
   - Unique rotation/translation projections `eucRot`, `eucTrans`, group homomorphism `eucRotHom`.
   - Boost rescaling `lorentzBoost_conj_similarity_one` and explicit operator norm bounds
     (`opNorm_lorentzSimilarity_one_zero_sub_one`, `opNorm_lorentzSimilarity_one_sub_zero_le`).
   - `parabolicSubgroup_sphereInfinity_le_euclidean`.
2. **Orthogonal Lemmas**:
   - `LinearIsometryEquiv.apply_eq_self_of_one_sub_pow_eq_zero` (orthogonal nilpotence).
   - `LinearIsometryEquiv.eq_one_of_forall_pow_sub_one_le_half` (normed averaging).
3. **Bieberbach Virtual Abelianity & Simultaneous Block Form**:
   - `bieberbachAbelianSubgroup`, **`bieberbach_virtual_abelian`** (normal, abelian, finite index).
   - **`exists_bieberbach_block_form`**: horocycle conjugation puts `bieberbachAbelianSubgroup`
     into block form acting trivially on `V₀` with discrete full-rank `ℤ`-lattice translations
     spanning `W ≤ V₀`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Euclidean Isometry Subgroup inside `O⁺(WithLp 2 (E × ℝ))` -/

section EuclideanSubgroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subgroup of Euclidean isometries `lorentzSimilarity 1 _ A b` inside
`O⁺(WithLp 2 (E × ℝ))`. -/
def lorentzEuclideanSubgroup : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))) where
  carrier := {g | ∃ (A : E ≃ₗᵢ[ℝ] E) (b : E), g = lorentzSimilarity 1 one_pos A b}
  one_mem' := ⟨LinearIsometryEquiv.refl ℝ E, 0, lorentzSimilarity_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, b₁, rfl⟩ ⟨A₂, b₂, rfl⟩
    refine ⟨A₁ * A₂, A₁ b₂ + b₁, ?_⟩
    rw [lorentzSimilarity_mul]; simp only [mul_one, one_smul]; rfl
  inv_mem' := by
    rintro _ ⟨A, b, rfl⟩
    refine ⟨A.symm, -(A.symm b), ?_⟩
    rw [lorentzSimilarity_inv]; simp only [inv_one, one_smul]

theorem mem_lorentzEuclideanSubgroup_iff {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} :
    g ∈ lorentzEuclideanSubgroup ↔
      ∃ (A : E ≃ₗᵢ[ℝ] E) (b : E), g = lorentzSimilarity 1 one_pos A b := Iff.rfl

theorem lorentzSimilarity_one_eq_iff {A₁ A₂ : E ≃ₗᵢ[ℝ] E} {b₁ b₂ : E} :
    lorentzSimilarity 1 one_pos A₁ b₁ = lorentzSimilarity 1 one_pos A₂ b₂ ↔
      A₁ = A₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hb : b₁ = b₂ := by
    have h0 := congrArg (· • (sphereZero (E := E))) h
    simp only [lorentzSimilarity_smul_sphereZero] at h0
    exact stereoToSphere_injective h0
  subst hb
  refine ⟨LinearIsometryEquiv.ext fun z ↦ ?_, rfl⟩
  have hz := congrArg (· • stereoToSphere z) h
  simp only [lorentzSimilarity_smul_stereoToSphere, one_smul] at hz
  exact add_right_cancel (stereoToSphere_injective hz)

/-- Rotation component `A : E ≃ₗᵢ[ℝ] E` of an element of `lorentzEuclideanSubgroup`. -/
def eucRot (g : lorentzEuclideanSubgroup (E := E)) : E ≃ₗᵢ[ℝ] E :=
  Classical.choose g.property

/-- Translation component `b : E` of an element of `lorentzEuclideanSubgroup`. -/
def eucTrans (g : lorentzEuclideanSubgroup (E := E)) : E :=
  Classical.choose (Classical.choose_spec g.property)

theorem coe_eq_lorentzSimilarity_euc (g : lorentzEuclideanSubgroup (E := E)) :
    (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) =
      lorentzSimilarity 1 one_pos (eucRot g) (eucTrans g) :=
  Classical.choose_spec (Classical.choose_spec g.property)

theorem eucRot_lorentzSimilarity (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    eucRot ⟨lorentzSimilarity 1 one_pos A b, ⟨A, b, rfl⟩⟩ = A :=
  (lorentzSimilarity_one_eq_iff.mp (coe_eq_lorentzSimilarity_euc _).symm).1

theorem eucTrans_lorentzSimilarity (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    eucTrans ⟨lorentzSimilarity 1 one_pos A b, ⟨A, b, rfl⟩⟩ = b :=
  (lorentzSimilarity_one_eq_iff.mp (coe_eq_lorentzSimilarity_euc _).symm).2

@[simp] theorem eucRot_one : eucRot (1 : lorentzEuclideanSubgroup (E := E)) = 1 := by
  have h := coe_eq_lorentzSimilarity_euc (1 : lorentzEuclideanSubgroup (E := E))
  have h1 : (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) =
      lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) 0 := lorentzSimilarity_one.symm
  exact (lorentzSimilarity_one_eq_iff.mp (h.symm.trans h1)).1

@[simp] theorem eucTrans_one : eucTrans (1 : lorentzEuclideanSubgroup (E := E)) = 0 := by
  have h := coe_eq_lorentzSimilarity_euc (1 : lorentzEuclideanSubgroup (E := E))
  have h1 : (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) =
      lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) 0 := lorentzSimilarity_one.symm
  exact (lorentzSimilarity_one_eq_iff.mp (h.symm.trans h1)).2

theorem eucRot_mul (g₁ g₂ : lorentzEuclideanSubgroup (E := E)) :
    eucRot (g₁ * g₂) = eucRot g₁ * eucRot g₂ := by
  have h : lorentzSimilarity 1 one_pos (eucRot (g₁ * g₂)) (eucTrans (g₁ * g₂)) =
      lorentzSimilarity 1 one_pos (eucRot g₁ * eucRot g₂)
        (eucRot g₁ (eucTrans g₂) + eucTrans g₁) := by
    rw [← coe_eq_lorentzSimilarity_euc (g₁ * g₂), Subgroup.coe_mul,
      coe_eq_lorentzSimilarity_euc g₁, coe_eq_lorentzSimilarity_euc g₂, lorentzSimilarity_mul]
    simp only [mul_one, one_smul]; rfl
  exact (lorentzSimilarity_one_eq_iff.mp h).1

theorem eucTrans_mul (g₁ g₂ : lorentzEuclideanSubgroup (E := E)) :
    eucTrans (g₁ * g₂) = eucRot g₁ (eucTrans g₂) + eucTrans g₁ := by
  have h : lorentzSimilarity 1 one_pos (eucRot (g₁ * g₂)) (eucTrans (g₁ * g₂)) =
      lorentzSimilarity 1 one_pos (eucRot g₁ * eucRot g₂)
        (eucRot g₁ (eucTrans g₂) + eucTrans g₁) := by
    rw [← coe_eq_lorentzSimilarity_euc (g₁ * g₂), Subgroup.coe_mul,
      coe_eq_lorentzSimilarity_euc g₁, coe_eq_lorentzSimilarity_euc g₂, lorentzSimilarity_mul]
    simp only [mul_one, one_smul]; rfl
  exact (lorentzSimilarity_one_eq_iff.mp h).2

theorem eucRot_inv (g : lorentzEuclideanSubgroup (E := E)) :
    eucRot g⁻¹ = (eucRot g)⁻¹ := by
  have h : lorentzSimilarity 1 one_pos (eucRot g⁻¹) (eucTrans g⁻¹) =
      lorentzSimilarity 1 one_pos (eucRot g).symm (-(eucRot g).symm (eucTrans g)) := by
    rw [← coe_eq_lorentzSimilarity_euc g⁻¹, Subgroup.coe_inv, coe_eq_lorentzSimilarity_euc g,
      lorentzSimilarity_inv]
    simp
  exact (lorentzSimilarity_one_eq_iff.mp h).1

theorem eucTrans_inv (g : lorentzEuclideanSubgroup (E := E)) :
    eucTrans g⁻¹ = -((eucRot g).symm (eucTrans g)) := by
  have h : lorentzSimilarity 1 one_pos (eucRot g⁻¹) (eucTrans g⁻¹) =
      lorentzSimilarity 1 one_pos (eucRot g).symm (-(eucRot g).symm (eucTrans g)) := by
    rw [← coe_eq_lorentzSimilarity_euc g⁻¹, Subgroup.coe_inv, coe_eq_lorentzSimilarity_euc g,
      lorentzSimilarity_inv]
    simp
  exact (lorentzSimilarity_one_eq_iff.mp h).2

/-- Rotation projection as a group homomorphism `lorentzEuclideanSubgroup →* (E ≃ₗᵢ[ℝ] E)`. -/
def eucRotHom : lorentzEuclideanSubgroup (E := E) →* (E ≃ₗᵢ[ℝ] E) where
  toFun := eucRot
  map_one' := eucRot_one
  map_mul' := eucRot_mul

/-- Conjugating a Euclidean isometry by a boost `lorentzBoost t` rescales its translation by
`Real.exp t` while keeping the rotation unchanged. -/
theorem lorentzBoost_conj_similarity_one (t : ℝ) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    lorentzBoost t * lorentzSimilarity 1 one_pos A b * lorentzBoost (-t) =
      lorentzSimilarity 1 one_pos A (Real.exp t • b) := by
  rw [lorentzBoost_eq_similarity, lorentzBoost_eq_similarity, lorentzSimilarity_mul,
    lorentzSimilarity_mul]
  have hexp : Real.exp t * 1 * Real.exp (-t) = 1 := by
    rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [hexp, LinearIsometryEquiv.refl_trans, LinearIsometryEquiv.trans_refl,
    LinearIsometryEquiv.coe_refl, id_eq, map_zero, smul_zero, add_zero, zero_add]

theorem opNorm_lorentzSimilarity_one_zero_sub_one (A : E ≃ₗᵢ[ℝ] E) :
    ‖(lorentzSimilarity 1 one_pos A 0).toCLM -
      ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤
      ‖A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hdiff : ((lorentzSimilarity 1 one_pos A 0).toCLM -
      ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))) v =
      (0, WithLp.toLp 2 (A v.2.fst - v.2.fst, 0)) := by
    change lorentzSimilarity 1 one_pos A 0 v - v = _
    rw [lorentzSimilarity_one_zero, lorentzOfLinearIsometryEquiv_apply]
    refine Prod.ext (sub_self _) ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · change A v.2.fst - v.2.fst = A v.2.fst - v.2.fst; rfl
    · change v.2.snd - v.2.snd = 0; exact sub_self _
  rw [hdiff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq (norm_nonneg _)]
  have h1 : ‖A v.2.fst - v.2.fst‖ ≤
      ‖A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ *
        ‖v.2.fst‖ :=
    (A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm _
  have h2 : ‖v.2.fst‖ ≤ ‖v‖ := by
    have hfst : ‖v.2.fst‖ ≤ ‖v.2‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      calc ‖v.2.fst‖ = Real.sqrt (‖v.2.fst‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖v.2.fst‖ ^ 2 + ‖v.2.snd‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v.2.snd])
    exact hfst.trans (by rw [Prod.norm_def]; exact le_max_right _ _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

theorem opNorm_lorentzSimilarity_one_sub_zero_le (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    ‖(lorentzSimilarity 1 one_pos A b).toCLM - (lorentzSimilarity 1 one_pos A 0).toCLM‖ ≤
      3 * ‖b‖ + ‖b‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have ht_le : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
  have hx_le : ‖v.2.fst‖ ≤ ‖v‖ := by
    have h1 : ‖v.2.fst‖ ≤ ‖v.2‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      calc ‖v.2.fst‖ = Real.sqrt (‖v.2.fst‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖v.2.fst‖ ^ 2 + ‖v.2.snd‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v.2.snd])
    exact h1.trans (by rw [Prod.norm_def]; exact le_max_right _ _)
  have hz_le : |v.2.snd| ≤ ‖v‖ := by
    have h1 : |v.2.snd| ≤ ‖v.2‖ := by
      rw [← Real.norm_eq_abs, WithLp.prod_norm_eq_of_L2]
      calc ‖v.2.snd‖ = Real.sqrt (‖v.2.snd‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖v.2.fst‖ ^ 2 + ‖v.2.snd‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v.2.fst])
    exact h1.trans (by rw [Prod.norm_def]; exact le_max_right _ _)
  let δ : ℝ := ⟪A v.2.fst, b⟫_ℝ + ‖b‖ ^ 2 * (v.1 - v.2.snd) / 2
  have hdiff : ((lorentzSimilarity 1 one_pos A b).toCLM -
      (lorentzSimilarity 1 one_pos A 0).toCLM) v =
      (δ, WithLp.toLp 2 ((v.1 - v.2.snd) • b, δ)) := by
    change lorentzSimilarity 1 one_pos A b v - lorentzSimilarity 1 one_pos A 0 v = _
    rw [lorentzSimilarity_apply_eq, lorentzSimilarity_apply_eq]
    refine Prod.ext ?_ ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · simp only [Prod.fst_sub, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
        add_zero, one_mul, inv_one, δ]
      ring
    · simp only [Prod.snd_sub, WithLp.ofLp_sub, Prod.fst_sub, inv_one, one_mul, smul_zero,
        add_zero]
      abel
    · simp only [Prod.snd_sub, WithLp.ofLp_sub, Prod.snd_sub, inner_zero_right, mul_zero,
        norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, one_mul, inv_one, δ]
      ring
  have htz : |v.1 - v.2.snd| ≤ 2 * ‖v‖ := by
    calc |v.1 - v.2.snd| ≤ |v.1| + |v.2.snd| := abs_sub _ _
      _ ≤ ‖v‖ + ‖v‖ := add_le_add ht_le hz_le
      _ = 2 * ‖v‖ := by ring
  have hδ : |δ| ≤ (‖b‖ + ‖b‖ ^ 2) * ‖v‖ := by
    have hinner : |⟪A v.2.fst, b⟫_ℝ| ≤ ‖v‖ * ‖b‖ := by
      calc |⟪A v.2.fst, b⟫_ℝ| ≤ ‖A v.2.fst‖ * ‖b‖ := abs_real_inner_le_norm _ _
        _ = ‖v.2.fst‖ * ‖b‖ := by rw [A.norm_map]
        _ ≤ ‖v‖ * ‖b‖ := mul_le_mul_of_nonneg_right hx_le (norm_nonneg _)
    calc |δ| ≤ |⟪A v.2.fst, b⟫_ℝ| + |‖b‖ ^ 2 * (v.1 - v.2.snd) / 2| := abs_add_le _ _
      _ = |⟪A v.2.fst, b⟫_ℝ| + ‖b‖ ^ 2 * |v.1 - v.2.snd| / 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖b‖), show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ ‖v‖ * ‖b‖ + ‖b‖ ^ 2 * (2 * ‖v‖) / 2 := by gcongr
      _ = (‖b‖ + ‖b‖ ^ 2) * ‖v‖ := by ring
  have hvec : ‖(v.1 - v.2.snd) • b‖ ≤ 2 * ‖b‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |v.1 - v.2.snd| * ‖b‖ ≤ (2 * ‖v‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right htz (norm_nonneg _)
      _ = 2 * ‖b‖ * ‖v‖ := by ring
  rw [hdiff, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs]; exact hδ.trans (by nlinarith [norm_nonneg b, norm_nonneg v])
  · rw [WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
    have hsq_le : ‖(v.1 - v.2.snd) • b‖ ^ 2 + |δ| ^ 2 ≤ ((3 * ‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2 := by
      have hsq1 : ‖(v.1 - v.2.snd) • b‖ ^ 2 ≤ ((2 * ‖b‖) * ‖v‖) ^ 2 :=
        sq_le_sq' (by nlinarith [norm_nonneg ((v.1 - v.2.snd) • b), norm_nonneg b, norm_nonneg v])
          hvec
      have hsq2 : |δ| ^ 2 ≤ ((‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2 :=
        sq_le_sq' (by nlinarith [abs_nonneg δ, norm_nonneg b, norm_nonneg v]) hδ
      have hdiff_nn : 0 ≤ ((3 * ‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2 -
          (((2 * ‖b‖) * ‖v‖) ^ 2 + ((‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2) := by
        have hfac : ((3 * ‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2 -
            (((2 * ‖b‖) * ‖v‖) ^ 2 + ((‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2) =
            (4 * ‖b‖ ^ 2 + 4 * ‖b‖ ^ 3) * ‖v‖ ^ 2 := by ring
        rw [hfac]; positivity
      linarith
    calc Real.sqrt (‖(v.1 - v.2.snd) • b‖ ^ 2 + |δ| ^ 2)
        ≤ Real.sqrt (((3 * ‖b‖ + ‖b‖ ^ 2) * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (3 * ‖b‖ + ‖b‖ ^ 2) * ‖v‖ := Real.sqrt_sq (by positivity)

/-- **Orthogonal Nilpotence Lemma**: if `A : E ≃ₗᵢ[ℝ] E` and `(1 - A) ^ k v = 0`, then `A v = v`.
-/
theorem apply_eq_self_of_one_sub_pow_eq_zero (A : E ≃ₗᵢ[ℝ] E) :
    ∀ (k : ℕ) (v : E), ((LinearMap.id (R := ℝ) (M := E) - A.toLinearMap) ^ k) v = 0 →
      A v = v := by
  intro k
  induction k with
  | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa [pow_zero] using hv
      rw [hv0, map_zero]
  | succ r ih =>
      intro v hv
      let D : E →ₗ[ℝ] E := LinearMap.id (R := ℝ) (M := E) - A.toLinearMap
      let w : E := D v
      have hw : (D ^ r) w = 0 := by
        simpa only [D, pow_succ, mul_apply_eq_comp, w] using hv
      have hAw : A w = w := ih w hw
      have hAinv : A.symm w = w := (congrArg A.symm hAw).symm.trans (A.symm_apply_apply w)
      have hsq : ‖w‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, show ⟪w, w⟫_ℝ = ⟪w, v - A v⟫_ℝ from rfl,
          inner_sub_right]
        have hinner : ⟪w, A v⟫_ℝ = ⟪w, v⟫_ℝ := by
          rw [← A.symm.inner_map_map w (A v), A.symm_apply_apply, hAinv]
        rw [hinner, sub_self]
      have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact (sub_eq_zero.mp hw0).symm

end EuclideanSubgroup

/-! ### 2. Bieberbach Virtual Abelianity and Simultaneous Block Form -/

section Bieberbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every element of `parabolicSubgroup Γ sphereInfinity` lies in `lorentzEuclideanSubgroup`
when `sphereInfinity` is a parabolic fixed point of discrete torsion-free `Γ`. -/
theorem parabolicSubgroup_sphereInfinity_le_euclidean
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) (hinf : IsParabolicFixedPoint Γ (sphereInfinity (E := E))) :
    parabolicSubgroup Γ (sphereInfinity (E := E)) ≤ lorentzEuclideanSubgroup := by
  intro γ hγ
  by_cases h1 : γ = 1
  · subst h1; exact lorentzEuclideanSubgroup.one_mem
  · have hp : IsParabolic γ := hinf.isParabolic_of_mem_parabolicSubgroup hΓ hγ h1
    obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hγ.2
    have hc1 : c = 1 := by
      have h0 : |Real.log c| = 0 := by
        rw [← translationLength_lorentzSimilarity c hc A b, ← hsim, hp.2]
      rw [← Real.exp_log hc, abs_eq_zero.mp h0, Real.exp_zero]
    subst hc1
    exact ⟨A, b, hsim⟩

/-- **Normed Averaging Lemma**: if `C : E ≃ₗᵢ[ℝ] E` satisfies `∀ m : ℕ, ‖C ^ m - 1‖ ≤ 1 / 2`,
then `C = 1`. -/
theorem eq_one_of_forall_pow_sub_one_le_half (C : E ≃ₗᵢ[ℝ] E)
    (hC : ∀ m : ℕ,
      ‖(C ^ m).toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
        1 / 2) : C = 1 := by
  apply LinearIsometryEquiv.ext; intro w
  suffices hzero : ‖C w - w‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_nonneg (norm_nonneg w) hε.le]
  let P : E →ₗ[ℝ] E :=
    ((N : ℝ)⁻¹) • ∑ m ∈ Finset.range N, (C ^ m).toLinearMap
  have hP_lower : ∀ v : E, (1 / 2) * ‖v‖ ≤ ‖P v‖ := fun v ↦ by
    have hdiff : P v - v = ((N : ℝ)⁻¹) • ∑ m ∈ Finset.range N, ((C ^ m) v - v) := by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ N v, smul_smul, inv_mul_cancel₀ hNne, one_smul]
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]; rfl
    have hnorm_diff : ‖P v - v‖ ≤ (1 / 2) * ‖v‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hN_pos))]
      calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, ((C ^ m) v - v)‖
          ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ‖(C ^ m) v - v‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _m ∈ Finset.range N, ((1 / 2 : ℝ) * ‖v‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
            exact ((C ^ m).toContinuousLinearEquiv.toContinuousLinearMap -
              ContinuousLinearMap.id ℝ E).le_opNorm v |>.trans
              (mul_le_mul_of_nonneg_right (hC m) (norm_nonneg v))
        _ = (1 / 2) * ‖v‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr hN_pos.ne']
    have htri : ‖v‖ ≤ ‖P v‖ + ‖P v - v‖ := by
      calc ‖v‖ = ‖P v - (P v - v)‖ := by abel_nf
        _ ≤ ‖P v‖ + ‖P v - v‖ := norm_sub_le _ _
    linarith
  have hP_inj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hP_lower v
    rw [hv, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hP_inj) w
  have hv_le : ‖v‖ ≤ 2 * ‖w‖ := by
    have h1 := hP_lower v
    rw [hv] at h1
    linarith
  have htele : C w - w = ((N : ℝ)⁻¹) • ((C ^ N) v - v) := by
    rw [← hv]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    have hstep : ∀ m : ℕ, C ((C ^ m).toLinearMap v) - (C ^ m).toLinearMap v =
        (C ^ (m + 1)) v - (C ^ m) v := fun m ↦ by
      rw [pow_succ']; rfl
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun m ↦ (C ^ m) v) N, pow_zero]
    rfl
  calc ‖C w - w‖
      = (N : ℝ)⁻¹ * ‖(C ^ N) v - v‖ := by
        rw [htele, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hN_pos))]
    _ ≤ (N : ℝ)⁻¹ * ((1 / 2) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((C ^ N).toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E).le_opNorm v |>.trans
          (mul_le_mul_of_nonneg_right (hC N) (norm_nonneg v))
    _ ≤ (N : ℝ)⁻¹ * ‖w‖ := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ε := by
        rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
        have := (div_lt_iff₀ hε).mp hN
        linarith

omit [FiniteDimensional ℝ E] in
private lemma opNorm_eucRot_conj_sub_one (R A : E ≃ₗᵢ[ℝ] E) :
    ‖(R * A * R⁻¹).toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ =
      ‖A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ := by
  have hnorm_apply : ∀ (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E),
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp T‖ = ‖T‖ := fun U T ↦ by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ by
        change ‖U (T v)‖ ≤ ‖T‖ * ‖v‖; rw [U.norm_map]; exact T.le_opNorm v)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        have h1 := (U.toContinuousLinearEquiv.toContinuousLinearMap.comp T).le_opNorm v
        change ‖U (T v)‖ ≤ _ at h1; rwa [U.norm_map] at h1)
  have hnorm_right : ∀ (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E),
      ‖T.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖T‖ := fun U T ↦ by
    have hle1 : ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact (U.norm_map v).le
    have hle2 : ‖U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact (U.symm.norm_map v).le
    refine le_antisymm
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg T])) ?_
    have heq : (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap = T :=
      ContinuousLinearMap.ext fun v ↦ by
        change T (U (U.symm v)) = T v; rw [U.apply_symm_apply]
    calc ‖T‖ = ‖(T.comp U.toContinuousLinearEquiv.toContinuousLinearMap).comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ := by rw [heq]
      _ ≤ ‖T.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖ *
          ‖U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := by nlinarith [norm_nonneg (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)]
  have hfac : (R * A * R⁻¹).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E =
      R.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).comp
          R⁻¹.toContinuousLinearEquiv.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun v ↦ by
      change R (A (R.symm v)) - v = R (A (R.symm v) - R.symm v)
      rw [map_sub, R.apply_symm_apply]
  rw [hfac, hnorm_apply, hnorm_right]

omit [FiniteDimensional ℝ E] in
private lemma opNorm_eucRot_commutator_le {A B : E ≃ₗᵢ[ℝ] E} :
    ‖(A * B * A⁻¹ * B⁻¹).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ ≤
      2 * ‖A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ *
        ‖B.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ := by
  let I : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let a := A.toContinuousLinearEquiv.toContinuousLinearMap - I
  let b := B.toContinuousLinearEquiv.toContinuousLinearMap - I
  have hid : (A * B * A⁻¹ * B⁻¹).toContinuousLinearEquiv.toContinuousLinearMap - I =
      ((a.comp b) - (b.comp a)).comp
        (A⁻¹.toContinuousLinearEquiv.toContinuousLinearMap.comp
          B⁻¹.toContinuousLinearEquiv.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun v ↦ by
      change A (B (A.symm (B.symm v))) - v =
        (A (B (A.symm (B.symm v)) - A.symm (B.symm v)) -
          (B (A.symm (B.symm v)) - A.symm (B.symm v))) -
        (B (A (A.symm (B.symm v)) - A.symm (B.symm v)) -
          (A (A.symm (B.symm v)) - A.symm (B.symm v)))
      simp only [map_sub, A.apply_symm_apply, B.apply_symm_apply]
      abel
  have hle_inv : ‖A⁻¹.toContinuousLinearEquiv.toContinuousLinearMap.comp
      B⁻¹.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      change ‖A.symm (B.symm v)‖ ≤ ‖v‖
      rw [A.symm.norm_map, B.symm.norm_map]
  calc ‖(A * B * A⁻¹ * B⁻¹).toContinuousLinearEquiv.toContinuousLinearMap - I‖
      = ‖((a.comp b) - (b.comp a)).comp
          (A⁻¹.toContinuousLinearEquiv.toContinuousLinearMap.comp
            B⁻¹.toContinuousLinearEquiv.toContinuousLinearMap)‖ := by rw [hid]
    _ ≤ ‖a.comp b - b.comp a‖ *
          ‖A⁻¹.toContinuousLinearEquiv.toContinuousLinearMap.comp
            B⁻¹.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖a.comp b‖ + ‖b.comp a‖) * 1 :=
        mul_le_mul (norm_sub_le _ _) hle_inv (norm_nonneg _) (by positivity)
    _ ≤ (‖a‖ * ‖b‖ + ‖b‖ * ‖a‖) * 1 := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = 2 * ‖a‖ * ‖b‖ := by ring

private def iterComm {G : Type*} [Group G] (g₁ g₂ : G) : ℕ → G
  | 0 => g₁
  | n + 1 => iterComm g₁ g₂ n * g₂ * (iterComm g₁ g₂ n)⁻¹ * g₂⁻¹

private lemma iterComm_conj {G : Type*} [Group G] (h g₁ g₂ : G) (n : ℕ) :
    iterComm (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) n = h * iterComm g₁ g₂ n * h⁻¹ := by
  induction n with
  | zero => rfl
  | succ r ih => simp only [iterComm, ih]; group

private lemma iterComm_shift {G : Type*} [Group G] (g₁ g₂ : G) (n : ℕ) :
    iterComm g₁ g₂ (n + 1) = iterComm (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) g₂ n := by
  induction n with
  | zero => rfl
  | succ r ih =>
      change iterComm g₁ g₂ (r + 1) * g₂ * (iterComm g₁ g₂ (r + 1))⁻¹ * g₂⁻¹ = _
      rw [ih]; rfl

private lemma iterComm_mem {G : Type*} [Group G] (H : Subgroup G) {g₁ g₂ : G}
    (h₁ : g₁ ∈ H) (h₂ : g₂ ∈ H) (n : ℕ) : iterComm g₁ g₂ n ∈ H := by
  induction n with
  | zero => exact h₁
  | succ r ih => exact H.mul_mem (H.mul_mem (H.mul_mem ih h₂) (H.inv_mem ih)) (H.inv_mem h₂)

/-- Bieberbach small-rotation subgroup `P₀ ≤ P`: generated by elements `γ ∈ P` whose rotation
satisfies `‖eucRot γ - 1‖ < 1 / 32`. -/
def bieberbachAbelianSubgroup
    (P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (hP : P ≤ lorentzEuclideanSubgroup) :
    Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
  Subgroup.closure {γ : OrthochronousLorentz (WithLp 2 (E × ℝ)) |
    ∃ hγ : γ ∈ P,
      ‖(eucRot ⟨γ, hP hγ⟩).toContinuousLinearEquiv.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 32}

omit [FiniteDimensional ℝ E] in
theorem bieberbachAbelianSubgroup_le
    (P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (hP : P ≤ lorentzEuclideanSubgroup) :
    bieberbachAbelianSubgroup P hP ≤ P :=
  (Subgroup.closure_le P).mpr fun _ ⟨hγ, _⟩ ↦ hγ

private lemma bieberbach_rot_comm_and_iter_one
    {P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology P]
    (hP : P ≤ lorentzEuclideanSubgroup)
    {g₁ g₂ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg₁ : g₁ ∈ P) (hg₂ : g₂ ∈ P)
    (hrg₁ : ‖(eucRot ⟨g₁, hP hg₁⟩).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ < 1 / 32)
    (hrg₂ : ‖(eucRot ⟨g₂, hP hg₂⟩).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ < 1 / 32) :
    eucRot ⟨g₁, hP hg₁⟩ * eucRot ⟨g₂, hP hg₂⟩ = eucRot ⟨g₂, hP hg₂⟩ * eucRot ⟨g₁, hP hg₁⟩ ∧
      ∃ k : ℕ, iterComm g₁ g₂ k = 1 := by
  let A₁ := eucRot ⟨g₁, hP hg₁⟩
  let b₁ := eucTrans ⟨g₁, hP hg₁⟩
  let A₂ := eucRot ⟨g₂, hP hg₂⟩
  let b₂ := eucTrans ⟨g₂, hP hg₂⟩
  let M : ℝ := max ‖b₁‖ ‖b₂‖ + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := Real.log (1 / (128 * M))
  have hexp_t : Real.exp t = 1 / (128 * M) := Real.exp_log (by positivity)
  let boost := lorentzBoost (E := E) t
  let _ : DiscreteTopology (conjSubgroup boost P) := discreteTopology_conj boost P
  let u₁ := boost * g₁ * boost⁻¹
  let u₂ := boost * g₂ * boost⁻¹
  have hu₁_mem : u₁ ∈ conjSubgroup boost P :=
    mem_conjSubgroup_iff.mpr (by simpa [u₁, mul_assoc] using hg₁)
  have hu₂_mem : u₂ ∈ conjSubgroup boost P :=
    mem_conjSubgroup_iff.mpr (by simpa [u₂, mul_assoc] using hg₂)
  have hu₁_eq : u₁ = lorentzSimilarity 1 one_pos A₁ (Real.exp t • b₁) := by
    have h1 : g₁ = lorentzSimilarity 1 one_pos A₁ b₁ := coe_eq_lorentzSimilarity_euc ⟨g₁, hP hg₁⟩
    change lorentzBoost t * g₁ * (lorentzBoost t)⁻¹ = _
    rw [lorentzBoost_inv, h1, lorentzBoost_conj_similarity_one]
  have hu₂_eq : u₂ = lorentzSimilarity 1 one_pos A₂ (Real.exp t • b₂) := by
    have h2 : g₂ = lorentzSimilarity 1 one_pos A₂ b₂ := coe_eq_lorentzSimilarity_euc ⟨g₂, hP hg₂⟩
    change lorentzBoost t * g₂ * (lorentzBoost t)⁻¹ = _
    rw [lorentzBoost_inv, h2, lorentzBoost_conj_similarity_one]
  have hsmall : ∀ (A : E ≃ₗᵢ[ℝ] E) (b : E), ‖b‖ ≤ M →
      ‖A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < 1 / 32 →
      ‖(lorentzSimilarity 1 one_pos A (Real.exp t • b)).toCLM -
        ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤ 1 / 16 := fun A b hb hrA ↦ by
    have hsb : ‖Real.exp t • b‖ ≤ 1 / 128 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), hexp_t]
      calc (1 / (128 * M)) * ‖b‖ ≤ (1 / (128 * M)) * M := by gcongr
        _ = 1 / 128 := by field_simp [hM_pos.ne']
    have h1 := opNorm_lorentzSimilarity_one_sub_zero_le A (Real.exp t • b)
    have h2 := opNorm_lorentzSimilarity_one_zero_sub_one A
    have htri : ‖(lorentzSimilarity 1 one_pos A (Real.exp t • b)).toCLM -
          ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤
        ‖(lorentzSimilarity 1 one_pos A (Real.exp t • b)).toCLM -
          (lorentzSimilarity 1 one_pos A 0).toCLM‖ +
        ‖(lorentzSimilarity 1 one_pos A 0).toCLM -
          ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        ((lorentzSimilarity 1 one_pos A (Real.exp t • b)).toCLM -
          (lorentzSimilarity 1 one_pos A 0).toCLM)
        ((lorentzSimilarity 1 one_pos A 0).toCLM -
          ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ)))
    nlinarith [norm_nonneg (Real.exp t • b)]
  have hu₁_norm : ‖u₁.toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤ 1 / 16 := by
    rw [hu₁_eq]; exact hsmall A₁ b₁ (by linarith [le_max_left ‖b₁‖ ‖b₂‖]) hrg₁
  have hu₂_norm : ‖u₂.toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤ 1 / 16 := by
    rw [hu₂_eq]; exact hsmall A₂ b₂ (by linarith [le_max_right ‖b₁‖ ‖b₂‖]) hrg₂
  let c := iterComm u₁ u₂
  have hc_mem : ∀ k, c k ∈ conjSubgroup boost P := iterComm_mem _ hu₁_mem hu₂_mem
  have hc_norm : ∀ k, ‖(c k).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤
      (1 / 4 : ℝ) ^ k * (1 / 16) := fun k ↦ by
    induction k with
    | zero => simpa [c, iterComm] using hu₁_norm
    | succ j ih =>
        have hpow1 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hle16 :
            ‖(c j).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ ≤ 1 / 16 :=
          ih.trans (by nlinarith)
        calc ‖(c (j + 1)).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖
            ≤ (1 / 4) * ‖(c j).toCLM - ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ))‖ :=
              zassenhaus_commutator_norm_le hle16 hu₂_norm
          _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ j * (1 / 16)) := by gcongr
          _ = (1 / 4 : ℝ) ^ (j + 1) * (1 / 16) := by rw [pow_succ']; ring
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    rw [(OrthochronousLorentz.isInducing_toCLM (V := WithLp 2 (E × ℝ))).tendsto_nhds_iff,
      show (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))).toCLM =
        ContinuousLinearMap.id ℝ (ℝ × WithLp 2 (E × ℝ)) from rfl,
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) hc_norm ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).mul (tendsto_const_nhds (x := (1 / 16 : ℝ)))
  have hex_one : ∃ k : ℕ, c k = 1 := by
    have hopen : IsOpen ({(1 : conjSubgroup boost P)} : Set (conjSubgroup boost P)) :=
      isOpen_discrete _
    obtain ⟨U, hU_open, hU_inter⟩ := isOpen_induced_iff.mp hopen
    have h1U : (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) ∈ U := by
      have : (1 : conjSubgroup boost P) ∈ Subtype.val ⁻¹' U := by rw [hU_inter]; rfl
      exact this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_tend.eventually (hU_open.mem_nhds h1U))
    refine ⟨N, ?_⟩
    have hsub : (⟨c N, hc_mem N⟩ : conjSubgroup boost P) ∈ ({1} : Set (conjSubgroup boost P)) := by
      rw [← hU_inter]; exact hN N le_rfl
    exact congrArg Subtype.val hsub
  obtain ⟨k, hk_eq⟩ := hex_one
  have hck_orig : iterComm g₁ g₂ k = 1 := by
    have h1 : boost * iterComm g₁ g₂ k * boost⁻¹ = 1 := by
      rw [← iterComm_conj boost g₁ g₂ k]; exact hk_eq
    have h2 := congrArg (fun u ↦ boost⁻¹ * u * boost) h1
    simpa [mul_assoc] using h2
  -- Prove rotations commute via `LinearIsometryEquiv.eq_one_of_forall_pow_sub_one_le_half`
  let R := iterComm A₁ A₂
  have hR_norm : ∀ n,
      ‖(R n).toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ <
        1 / 32 := fun n ↦ by
    induction n with
    | zero => exact hrg₁
    | succ j ih =>
        have h1 := opNorm_eucRot_commutator_le (A := R j) (B := A₂)
        change ‖(R j * A₂ * (R j)⁻¹ * A₂⁻¹).toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E‖ < 1 / 32
        refine h1.trans_lt ?_
        nlinarith [norm_nonneg ((R j).toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E), norm_nonneg
            (A₂.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)]
  have hR_eq : ∀ n : ℕ, eucRot ⟨iterComm g₁ g₂ n, hP (iterComm_mem P hg₁ hg₂ n)⟩ = R n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ j ih =>
        let prev : lorentzEuclideanSubgroup (E := E) :=
          ⟨iterComm g₁ g₂ j, hP (iterComm_mem P hg₁ hg₂ j)⟩
        let gg₂ : lorentzEuclideanSubgroup (E := E) := ⟨g₂, hP hg₂⟩
        have hsub_eq : (⟨iterComm g₁ g₂ (j + 1), hP (iterComm_mem P hg₁ hg₂ (j + 1))⟩ :
            lorentzEuclideanSubgroup (E := E)) = prev * gg₂ * prev⁻¹ * gg₂⁻¹ := Subtype.ext rfl
        rw [hsub_eq, eucRot_mul, eucRot_mul, eucRot_mul, eucRot_inv, eucRot_inv, ih]; rfl
  have hRk : R k = 1 := by
    have h1 := hR_eq k
    have h2 : (⟨iterComm g₁ g₂ k, hP (iterComm_mem P hg₁ hg₂ k)⟩ :
        lorentzEuclideanSubgroup (E := E)) = 1 := Subtype.ext hck_orig
    rw [h2, eucRot_one] at h1
    exact h1.symm
  let j₀ : ℕ := sInf {n : ℕ | R n = 1}
  have hj₀ : R j₀ = 1 := Nat.sInf_mem (s := {n : ℕ | R n = 1}) ⟨k, hRk⟩
  have hR1 : R 1 = 1 := by
    by_cases hj1 : j₀ ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with h0 | h1
      · have hA1 : A₁ = 1 := by simpa [R, iterComm, h0] using hj₀
        simp [R, iterComm, hA1]
      · rwa [← h1]
    · exfalso
      have hj2 : 2 ≤ j₀ := by omega
      let C := R (j₀ - 1)
      let D := R (j₀ - 2)
      have hC_ne : C ≠ 1 := fun h1 ↦ by
        have hle : j₀ ≤ j₀ - 1 := Nat.sInf_le h1
        omega
      have hC_def : C = D * A₂ * D⁻¹ * A₂⁻¹ := by
        have heq : j₀ - 2 + 1 = j₀ - 1 := by omega
        change R (j₀ - 1) = _
        rw [← heq]; rfl
      have hC_comm : C * A₂ = A₂ * C := by
        have h1 : C * A₂ * C⁻¹ * A₂⁻¹ = 1 := by
          have heq : j₀ - 1 + 1 = j₀ := by omega
          rw [← heq] at hj₀; exact hj₀
        calc C * A₂ = (C * A₂ * C⁻¹ * A₂⁻¹) * (A₂ * C) := by group
          _ = A₂ * C := by rw [h1, one_mul]
      have hC_pow : ∀ m : ℕ, C ^ m = D * A₂ ^ m * D⁻¹ * (A₂ ^ m)⁻¹ := fun m ↦ by
        induction m with
        | zero => simp
        | succ r ih =>
            have hca : Commute (D * A₂ * D⁻¹) A₂ := by
              have h1 : D * A₂ * D⁻¹ = C * A₂ := by rw [hC_def]; group
              change (D * A₂ * D⁻¹) * A₂ = A₂ * (D * A₂ * D⁻¹)
              rw [h1, ← mul_assoc, hC_comm, mul_assoc]
            have hconj_comm : (A₂ ^ r)⁻¹ * (D * A₂ * D⁻¹) =
                (D * A₂ * D⁻¹) * (A₂ ^ r)⁻¹ := (Commute.inv_right (Commute.pow_right hca r)).symm
            calc C ^ (r + 1) = C ^ r * C := pow_succ C r
              _ = (D * A₂ ^ r * D⁻¹ * (A₂ ^ r)⁻¹) * (D * A₂ * D⁻¹ * A₂⁻¹) := by
                  rw [ih, hC_def]
              _ = (D * A₂ ^ r * D⁻¹) * ((A₂ ^ r)⁻¹ * (D * A₂ * D⁻¹)) * A₂⁻¹ := by group
              _ = (D * A₂ ^ r * D⁻¹) * ((D * A₂ * D⁻¹) * (A₂ ^ r)⁻¹) * A₂⁻¹ := by
                  rw [hconj_comm]
              _ = D * A₂ ^ (r + 1) * D⁻¹ * (A₂ ^ (r + 1))⁻¹ := by
                  have hinv : (A₂ ^ r)⁻¹ * A₂⁻¹ = (A₂ ^ (r + 1))⁻¹ := by
                    rw [← mul_inv_rev, ← pow_succ']
                  calc (D * A₂ ^ r * D⁻¹) * ((D * A₂ * D⁻¹) * (A₂ ^ r)⁻¹) * A₂⁻¹
                      = D * (A₂ ^ r * A₂) * D⁻¹ * ((A₂ ^ r)⁻¹ * A₂⁻¹) := by group
                    _ = D * A₂ ^ (r + 1) * D⁻¹ * (A₂ ^ (r + 1))⁻¹ := by
                        rw [← pow_succ, hinv]
      have hC_half : ∀ m : ℕ,
          ‖(C ^ m).toContinuousLinearEquiv.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := fun m ↦ by
        rw [hC_pow m]
        have h1 := opNorm_eucRot_commutator_le (A := D) (B := A₂ ^ m)
        have hB_le : ‖(A₂ ^ m).toContinuousLinearEquiv.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ ≤ 2 := by
          have hle1 : ‖(A₂ ^ m).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              rw [one_mul]; exact ((A₂ ^ m).norm_map v).le
          have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [one_mul]; rfl
          linarith [norm_sub_le (A₂ ^ m).toContinuousLinearEquiv.toContinuousLinearMap
            (ContinuousLinearMap.id ℝ E)]
        have hD := hR_norm (j₀ - 2)
        nlinarith [norm_nonneg (D.toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E), norm_nonneg
            ((A₂ ^ m).toContinuousLinearEquiv.toContinuousLinearMap -
              ContinuousLinearMap.id ℝ E)]
      exact hC_ne (eq_one_of_forall_pow_sub_one_le_half C hC_half)
  have hA_comm : A₁ * A₂ = A₂ * A₁ := by
    have h1 : A₁ * A₂ * A₁⁻¹ * A₂⁻¹ = 1 := hR1
    calc A₁ * A₂ = (A₁ * A₂ * A₁⁻¹ * A₂⁻¹) * (A₂ * A₁) := by group
      _ = A₂ * A₁ := by rw [h1, one_mul]
  exact ⟨hA_comm, k, hck_orig⟩

private lemma bieberbach_generators_commute
    {P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology P]
    (hP : P ≤ lorentzEuclideanSubgroup)
    {γ₁ γ₂ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (h₁ : γ₁ ∈ P) (h₂ : γ₂ ∈ P)
    (hr₁ : ‖(eucRot ⟨γ₁, hP h₁⟩).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ < 1 / 32)
    (hr₂ : ‖(eucRot ⟨γ₂, hP h₂⟩).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ E‖ < 1 / 32) :
    γ₁ * γ₂ = γ₂ * γ₁ := by
  obtain ⟨hA_comm, k₁, hk₁⟩ := bieberbach_rot_comm_and_iter_one hP h₁ h₂ hr₁ hr₂
  obtain ⟨_, k₂, hk₂⟩ := bieberbach_rot_comm_and_iter_one hP h₂ h₁ hr₂ hr₁
  let g₁ : lorentzEuclideanSubgroup (E := E) := ⟨γ₁, hP h₁⟩
  let g₂ : lorentzEuclideanSubgroup (E := E) := ⟨γ₂, hP h₂⟩
  let A₁ := eucRot g₁
  let A₂ := eucRot g₂
  let b₁ := eucTrans g₁
  let b₂ := eucTrans g₂
  let v : E := (A₁ b₂ - b₂) - (A₂ b₁ - b₁)
  have hcomm_sim : ∀ (x y : lorentzEuclideanSubgroup (E := E)),
      eucRot x * eucRot y = eucRot y * eucRot x →
      (x * y * x⁻¹ * y⁻¹ : OrthochronousLorentz (WithLp 2 (E × ℝ))) =
        lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E)
          ((eucRot x (eucTrans y) - eucTrans y) - (eucRot y (eucTrans x) - eucTrans x)) := by
    intro x y hxy
    have hrot1 : eucRot (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [eucRot_mul, eucRot_mul, eucRot_mul, eucRot_inv, eucRot_inv, hxy]; group
    have htr : eucTrans (x * y * x⁻¹ * y⁻¹) =
        (eucRot x (eucTrans y) - eucTrans y) - (eucRot y (eucTrans x) - eucTrans x) := by
      have hxy_inv : eucRot x (eucRot y ((eucRot x).symm (eucTrans x))) =
          eucRot y (eucTrans x) := by
        have h1 : (eucRot x * eucRot y) ((eucRot x).symm (eucTrans x)) =
            (eucRot y * eucRot x) ((eucRot x).symm (eucTrans x)) := by rw [hxy]
        simpa [LinearIsometryEquiv.coe_mul] using h1
      have hxy_inv2 : eucRot x (eucRot y ((eucRot x).symm ((eucRot y).symm (eucTrans y)))) =
          eucTrans y := by
        have h1 : (eucRot x * eucRot y) ((eucRot x).symm ((eucRot y).symm (eucTrans y))) =
            (eucRot y * eucRot x) ((eucRot x).symm ((eucRot y).symm (eucTrans y))) := by rw [hxy]
        simpa [LinearIsometryEquiv.coe_mul] using h1
      simp only [eucTrans_mul, eucRot_mul, eucRot_inv, eucTrans_inv, map_neg,
        LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv, Function.comp_apply,
        hxy_inv, hxy_inv2]
      abel
    have h1 := coe_eq_lorentzSimilarity_euc (x * y * x⁻¹ * y⁻¹)
    rw [hrot1, htr] at h1
    exact h1
  have hiter_trans : ∀ (y : lorentzEuclideanSubgroup (E := E)) (u : E) (n : ℕ),
      iterComm (lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) u) y.val n =
      lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E)
        (((LinearMap.id (R := ℝ) (M := E) - (eucRot y).toLinearMap) ^ n) u) := by
    intro y u n
    induction n with
    | zero => simp [iterComm]
    | succ r ih =>
        simp only [iterComm, ih]
        rw [coe_eq_lorentzSimilarity_euc y, lorentzSimilarity_inv, lorentzSimilarity_inv,
          lorentzSimilarity_mul, lorentzSimilarity_mul, lorentzSimilarity_mul]
        simp only [one_mul, inv_one, one_smul, LinearIsometryEquiv.trans_refl,
          LinearIsometryEquiv.coe_refl, id_eq, map_neg, pow_succ', mul_apply_eq_comp,
          LinearMap.sub_apply, LinearMap.id_apply]
        have hrot_id :
            (eucRot y).symm.trans ((LinearIsometryEquiv.refl ℝ E).symm.trans (eucRot y)) =
            LinearIsometryEquiv.refl ℝ E := by
          ext z; exact (eucRot y).apply_symm_apply z
        have hrefl_symm : ∀ z : E, (LinearIsometryEquiv.refl ℝ E).symm z = z := fun _ ↦ rfl
        rw [hrot_id]; congr 1
        simp only [LinearIsometryEquiv.trans_apply, hrefl_symm,
          LinearIsometryEquiv.apply_symm_apply]
        change _ = (((LinearMap.id (R := ℝ) (M := E) - (eucRot y).toLinearMap) ^ r) u) -
          (eucRot y) (((LinearMap.id (R := ℝ) (M := E) - (eucRot y).toLinearMap) ^ r) u)
        abel
  have hA2v : A₂ v = v := by
    by_cases hk0 : k₁ = 0
    · have hg1_one : g₁ = 1 := Subtype.ext (show γ₁ = 1 by simpa [iterComm, hk0] using hk₁)
      have hA1 : A₁ = 1 := by simp [A₁, hg1_one]
      have hb1 : b₁ = 0 := by simp [b₁, hg1_one]
      simp [v, hA1, hb1]
    · have hrec : iterComm γ₁ γ₂ k₁ =
          lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E)
            (((LinearMap.id (R := ℝ) (M := E) - A₂.toLinearMap) ^ (k₁ - 1)) v) := by
        rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), iterComm_shift,
          show γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹ =
            lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) v from
              hcomm_sim g₁ g₂ hA_comm]
        exact hiter_trans g₂ v (k₁ - 1)
      rw [hk₁, show (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) =
        lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) 0 from
          lorentzSimilarity_one.symm] at hrec
      exact apply_eq_self_of_one_sub_pow_eq_zero A₂ (k₁ - 1) v
        (lorentzSimilarity_one_eq_iff.mp hrec).2.symm
  have hA1v : A₁ v = v := by
    by_cases hk0 : k₂ = 0
    · have hg2_one : g₂ = 1 := Subtype.ext (show γ₂ = 1 by simpa [iterComm, hk0] using hk₂)
      have hA2 : A₂ = 1 := by simp [A₂, hg2_one]
      have hb2 : b₂ = 0 := by simp [b₂, hg2_one]
      simp [v, hA2, hb2]
    · have hrec : iterComm γ₂ γ₁ k₂ =
          lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E)
            (((LinearMap.id (R := ℝ) (M := E) - A₁.toLinearMap) ^ (k₂ - 1)) (-v)) := by
        have hneg : (A₂ b₁ - b₁) - (A₁ b₂ - b₂) = -v := by simp only [v]; abel
        rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), iterComm_shift,
          show γ₂ * γ₁ * γ₂⁻¹ * γ₁⁻¹ =
            lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) (-v) by
              rw [← hneg]; exact hcomm_sim g₂ g₁ hA_comm.symm]
        exact hiter_trans g₁ (-v) (k₂ - 1)
      rw [hk₂, show (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) =
        lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E) 0 from
          lorentzSimilarity_one.symm] at hrec
      have h1 := apply_eq_self_of_one_sub_pow_eq_zero A₁ (k₂ - 1) (-v)
        (lorentzSimilarity_one_eq_iff.mp hrec).2.symm
      simpa only [map_neg, neg_inj] using h1
  have hv0 : v = 0 := by
    have hA1inv : A₁.symm v = v := (congrArg A₁.symm hA1v).symm.trans (A₁.symm_apply_apply v)
    have hA2inv : A₂.symm v = v := (congrArg A₂.symm hA2v).symm.trans (A₂.symm_apply_apply v)
    have hsq : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, show ⟪v, v⟫_ℝ = ⟪v, (A₁ b₂ - b₂) - (A₂ b₁ - b₁)⟫_ℝ from rfl,
        inner_sub_right, inner_sub_right, inner_sub_right]
      have h1 : ⟪v, A₁ b₂⟫_ℝ = ⟪v, b₂⟫_ℝ := by
        rw [← A₁.symm.inner_map_map v (A₁ b₂), A₁.symm_apply_apply, hA1inv]
      have h2 : ⟪v, A₂ b₁⟫_ℝ = ⟪v, b₁⟫_ℝ := by
        rw [← A₂.symm.inner_map_map v (A₂ b₁), A₂.symm_apply_apply, hA2inv]
      rw [h1, h2]; ring
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcomm1 : γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹ = 1 := by
    change (g₁ * g₂ * g₁⁻¹ * g₂⁻¹ : OrthochronousLorentz (WithLp 2 (E × ℝ))) = 1
    rw [hcomm_sim g₁ g₂ hA_comm, show (A₁ b₂ - b₂) - (A₂ b₁ - b₁) = v from rfl, hv0,
      lorentzSimilarity_one]
  calc γ₁ * γ₂ = (γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹) * (γ₂ * γ₁) := by group
    _ = γ₂ * γ₁ := by rw [hcomm1, one_mul]

/-- **Bieberbach Virtual Abelianity**: for any discrete subgroup `P ≤ lorentzEuclideanSubgroup`,
the small-rotation subgroup `P₀ = bieberbachAbelianSubgroup P hP` is:
1. normal in `P`,
2. abelian, and
3. of finite index in `P`. -/
theorem bieberbach_virtual_abelian
    {P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology P]
    (hP : P ≤ lorentzEuclideanSubgroup) :
    (∀ p ∈ P, ∀ g ∈ bieberbachAbelianSubgroup P hP,
      p * g * p⁻¹ ∈ bieberbachAbelianSubgroup P hP) ∧
    (∀ g₁ ∈ bieberbachAbelianSubgroup P hP, ∀ g₂ ∈ bieberbachAbelianSubgroup P hP,
      g₁ * g₂ = g₂ * g₁) ∧
    ((bieberbachAbelianSubgroup P hP).subgroupOf P).FiniteIndex := by
  have hnorm : ∀ p ∈ P, ∀ g ∈ bieberbachAbelianSubgroup P hP,
      p * g * p⁻¹ ∈ bieberbachAbelianSubgroup P hP := by
    intro p hp g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ p * g * p⁻¹ ∈ bieberbachAbelianSubgroup P hP) ?_ ?_ ?_ ?_ hg
    · rintro γ ⟨hγ, hrγ⟩
      refine Subgroup.subset_closure ⟨P.mul_mem (P.mul_mem hp hγ) (P.inv_mem hp), ?_⟩
      have heq : (⟨p * γ * p⁻¹, hP (P.mul_mem (P.mul_mem hp hγ) (P.inv_mem hp))⟩ :
          lorentzEuclideanSubgroup (E := E)) =
          ⟨p, hP hp⟩ * ⟨γ, hP hγ⟩ * (⟨p, hP hp⟩ : lorentzEuclideanSubgroup (E := E))⁻¹ :=
        Subtype.ext rfl
      rw [heq, eucRot_mul, eucRot_mul, eucRot_inv, opNorm_eucRot_conj_sub_one]
      exact hrγ
    · simp
    · intro x y _ _ ihx ihy
      rw [show p * (x * y) * p⁻¹ = (p * x * p⁻¹) * (p * y * p⁻¹) by group]
      exact (bieberbachAbelianSubgroup P hP).mul_mem ihx ihy
    · intro x _ ihx
      rw [show p * x⁻¹ * p⁻¹ = (p * x * p⁻¹)⁻¹ by group]
      exact (bieberbachAbelianSubgroup P hP).inv_mem ihx
  have hcomm : ∀ g₁ ∈ bieberbachAbelianSubgroup P hP, ∀ g₂ ∈ bieberbachAbelianSubgroup P hP,
      g₁ * g₂ = g₂ * g₁ := by
    intro g₁ hg₁
    refine Subgroup.closure_induction
      (p := fun g₁ _ ↦ ∀ g₂ ∈ bieberbachAbelianSubgroup P hP, g₁ * g₂ = g₂ * g₁)
      ?_ ?_ ?_ ?_ hg₁
    · rintro x ⟨hx, hrx⟩ g₂ hg₂
      refine Subgroup.closure_induction (p := fun g₂ _ ↦ x * g₂ = g₂ * x) ?_ ?_ ?_ ?_ hg₂
      · rintro y ⟨hy, hry⟩; exact bieberbach_generators_commute hP hx hy hrx hry
      · simp
      · intro a b _ _ iha ihb; rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
      · intro a _ iha
        have h1 := congrArg (fun u ↦ a⁻¹ * u * a⁻¹) iha.symm
        simpa [mul_assoc] using h1
    · intro g₂ _; simp
    · intro a b _ _ iha ihb g₂ hg₂
      rw [mul_assoc, ihb g₂ hg₂, ← mul_assoc, iha g₂ hg₂, mul_assoc]
    · intro a _ iha g₂ hg₂
      have h1 := congrArg (fun u ↦ a⁻¹ * u * a⁻¹) (iha g₂ hg₂).symm
      simpa [mul_assoc] using h1
  have hfin : ((bieberbachAbelianSubgroup P hP).subgroupOf P).FiniteIndex := by
    let OSet : Set (E →L[ℝ] E) := Set.range fun A : E ≃ₗᵢ[ℝ] E ↦
      A.toContinuousLinearEquiv.toContinuousLinearMap
    have hO_sub : OSet ⊆ Metric.closedBall (0 : E →L[ℝ] E) 1 := by
      rintro _ ⟨A, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact (A.norm_map v).le
    obtain ⟨F, hF_cov⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).elim_finite_subcover
      (fun T : E →L[ℝ] E ↦ Metric.ball T (1 / 64))
      (fun _ ↦ Metric.isOpen_ball)
      (fun T _ ↦ Set.mem_iUnion.mpr ⟨T, Metric.mem_ball_self (by norm_num)⟩)
    let P₀_sub := (bieberbachAbelianSubgroup P hP).subgroupOf P
    let rotCLM : P ⧸ P₀_sub → (E →L[ℝ] E) := fun q ↦
      let A := eucRot ⟨(Quotient.out q).val, hP (Quotient.out q).property⟩
      A.toContinuousLinearEquiv.toContinuousLinearMap
    have hball_of : ∀ q : P ⧸ P₀_sub, ∃ c ∈ F, rotCLM q ∈ Metric.ball c (1 / 64) := fun q ↦ by
      have hmem := hO_sub ⟨eucRot ⟨(Quotient.out q).val, hP (Quotient.out q).property⟩, rfl⟩
      simpa only [Set.mem_iUnion, exists_prop] using hF_cov hmem
    choose f hf_mem hf_ball using hball_of
    have hfin_quot : Finite (P ⧸ P₀_sub) := by
      refine Finite.of_injective (fun q ↦ (⟨f q, hf_mem q⟩ : F)) ?_
      intro q₁ q₂ hfeq
      let p₁ := Quotient.out q₁
      let p₂ := Quotient.out q₂
      have hdist : ‖rotCLM q₁ - rotCLM q₂‖ < 1 / 32 := by
        have h1 : dist (rotCLM q₁) (f q₁) < 1 / 64 := Metric.mem_ball.mp (hf_ball q₁)
        have h2 : dist (rotCLM q₂) (f q₂) < 1 / 64 := Metric.mem_ball.mp (hf_ball q₂)
        have hfe : f q₁ = f q₂ := congrArg Subtype.val hfeq
        rw [← dist_eq_norm]
        calc dist (rotCLM q₁) (rotCLM q₂)
            ≤ dist (rotCLM q₁) (f q₁) + dist (f q₂) (rotCLM q₂) := by
              rw [← hfe]; exact dist_triangle _ _ _
          _ = dist (rotCLM q₁) (f q₁) + dist (rotCLM q₂) (f q₂) := by rw [dist_comm (f q₂)]
          _ < 1 / 64 + 1 / 64 := add_lt_add h1 h2
          _ = 1 / 32 := by norm_num
      have hmem_S : p₂.val⁻¹ * p₁.val ∈ bieberbachAbelianSubgroup P hP := by
        refine Subgroup.subset_closure ⟨P.mul_mem (P.inv_mem p₂.property) p₁.property, ?_⟩
        let A₁ := eucRot ⟨p₁.val, hP p₁.property⟩
        let A₂ := eucRot ⟨p₂.val, hP p₂.property⟩
        have hrot_eq : eucRot ⟨p₂.val⁻¹ * p₁.val, hP (P.mul_mem
            (P.inv_mem p₂.property) p₁.property)⟩ =
            A₂⁻¹ * A₁ := by
          have heq : (⟨p₂.val⁻¹ * p₁.val, hP (P.mul_mem (P.inv_mem p₂.property) p₁.property)⟩ :
              lorentzEuclideanSubgroup (E := E)) =
              (⟨p₂.val, hP p₂.property⟩ : lorentzEuclideanSubgroup (E :=
                  E))⁻¹ * ⟨p₁.val, hP p₁.property⟩ :=
            Subtype.ext rfl
          rw [heq, eucRot_mul, eucRot_inv]
        rw [hrot_eq]
        have hfac : (A₂⁻¹ * A₁).toContinuousLinearEquiv.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E =
            A₂⁻¹.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (A₁.toContinuousLinearEquiv.toContinuousLinearMap -
                A₂.toContinuousLinearEquiv.toContinuousLinearMap) :=
          ContinuousLinearMap.ext fun v ↦ by
            change A₂.symm (A₁ v) - v = A₂.symm (A₁ v - A₂ v)
            rw [map_sub, A₂.symm_apply_apply]
        have hle : ‖(A₂⁻¹ * A₁).toContinuousLinearEquiv.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ ≤
            ‖A₁.toContinuousLinearEquiv.toContinuousLinearMap -
              A₂.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
          rw [hfac]
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
            change ‖A₂.symm (A₁ v - A₂ v)‖ ≤ _
            rw [A₂.symm.norm_map]
            exact (A₁.toContinuousLinearEquiv.toContinuousLinearMap -
              A₂.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm v
        exact hle.trans_lt hdist
      have hrel : p₂⁻¹ * p₁ ∈ P₀_sub := hmem_S
      have hq : (p₁ : P ⧸ P₀_sub) = (p₂ : P ⧸ P₀_sub) := by
        rw [QuotientGroup.eq]
        have hinv := P₀_sub.inv_mem hrel
        simpa [mul_inv_rev] using hinv
      simpa [p₁, p₂] using hq
    exact Subgroup.finiteIndex_of_finite_quotient
  exact ⟨hnorm, hcomm, hfin⟩

private lemma exists_list_iInf_ker_eq {ι : Type*} (f : ι → (E →ₗ[ℝ] E)) :
    ∃ L : List ι, ⨅ i ∈ L, LinearMap.ker (f i) = ⨅ i : ι, LinearMap.ker (f i) := by
  let S : Set ℕ := {d | ∃ L : List ι,
    Module.finrank ℝ (⨅ i ∈ L, LinearMap.ker (f i) : Submodule ℝ E) = d}
  have hS_ne : S.Nonempty := ⟨Module.finrank ℝ (⊤ : Submodule ℝ E), [], by
    have htop : (⨅ i ∈ ([] : List ι), LinearMap.ker (f i)) = ⊤ := by simp
    rw [htop]⟩
  obtain ⟨L, hL_rank⟩ := Nat.sInf_mem hS_ne
  refine ⟨L, le_antisymm ?_ (le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le _ i)⟩
  refine le_iInf fun i ↦ ?_
  let K := ⨅ j ∈ L, LinearMap.ker (f j)
  let K' := ⨅ j ∈ i :: L, LinearMap.ker (f j)
  have hle : K' ≤ K :=
    le_iInf fun j ↦ le_iInf fun hj ↦ iInf₂_le j (List.mem_cons_of_mem i hj)
  have hrank_eq : Module.finrank ℝ K' = Module.finrank ℝ K :=
    le_antisymm (Submodule.finrank_mono hle) (hL_rank.symm ▸ Nat.sInf_le ⟨i :: L, rfl⟩)
  change K ≤ LinearMap.ker (f i)
  rw [← Submodule.eq_of_le_of_finrank_eq hle hrank_eq]
  exact iInf₂_le i (List.mem_cons_self ..)

/-- **Simultaneous Block Form of Bieberbach Subgroup**: for any discrete torsion-free subgroup
`P ≤ lorentzEuclideanSubgroup`, setting `P₀ := bieberbachAbelianSubgroup P hP`, there exists
`w₁ : E` such that, conjugating by `lorentzUpperHorocycle (-w₁)` to `P₀'`, every element of `P₀'`
fixes the common subspace `V₀` pointwise and has translation vector in `V₀`, and the translation
map `P₀' → V₀` is an injective additive homomorphism onto a discrete `ℤ`-lattice of rank
`k = Module.finrank ℝ W ≤ Module.finrank ℝ E` spanning a subspace `W ≤ V₀`. -/
theorem exists_bieberbach_block_form
    {P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology P]
    (hP_tf : IsTorsionFree P) (hP : P ≤ lorentzEuclideanSubgroup) :
    let P₀ := bieberbachAbelianSubgroup P hP
    ∃ (w₁ : E) (V₀ : Submodule ℝ E) (W : Submodule ℝ E) (k : ℕ)
      (g : Fin k → OrthochronousLorentz (WithLp 2 (E × ℝ)))
      (bW : Module.Basis (Fin k) ℝ W),
      let P₀' := conjSubgroup (lorentzUpperHorocycle (-w₁)) P₀
      ∃ hP₀'_le : P₀' ≤ lorentzEuclideanSubgroup,
      W ≤ V₀ ∧
      k = Module.finrank ℝ W ∧
      (∀ γ (hγ : γ ∈ P₀'), ∀ v ∈ V₀, eucRot ⟨γ, hP₀'_le hγ⟩ v = v) ∧
      (∀ γ (hγ : γ ∈ P₀'), eucTrans ⟨γ, hP₀'_le hγ⟩ ∈ W) ∧
      (∀ i : Fin k, ∃ hi : g i ∈ P₀', eucTrans ⟨g i, hP₀'_le hi⟩ = (bW i : E)) ∧
      (∀ i j : Fin k, g i * g j = g j * g i) ∧
      (∀ γ ∈ P₀', ∃ c : Fin k → ℤ, γ = (List.ofFn fun i : Fin k ↦ g i ^ c i).prod) ∧
      (∀ c : Fin k → ℤ, (List.ofFn fun i : Fin k ↦ g i ^ c i).prod = 1 → c = 0) := by
  intro P₀
  have hP₀_le : P₀ ≤ lorentzEuclideanSubgroup :=
    (bieberbachAbelianSubgroup_le P hP).trans hP
  obtain ⟨_, hP₀_comm, _⟩ := bieberbach_virtual_abelian hP
  let rotOf : P₀ → (E ≃ₗᵢ[ℝ] E) := fun γ ↦ eucRot ⟨γ.val, hP₀_le γ.property⟩
  let transOf : P₀ → E := fun γ ↦ eucTrans ⟨γ.val, hP₀_le γ.property⟩
  let V₀ : Submodule ℝ E := ⨅ γ : P₀, LinearMap.ker ((rotOf γ).toLinearMap - LinearMap.id)
  have hV₀_fix : ∀ (γ : P₀) (v : E), v ∈ V₀ → rotOf γ v = v := fun γ v hv ↦ by
    have h1 : v ∈ LinearMap.ker ((rotOf γ).toLinearMap - LinearMap.id) :=
      (Submodule.mem_iInf _).mp hv γ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at h1
    exact sub_eq_zero.mp h1
  obtain ⟨Llist, hL_eq⟩ := exists_list_iInf_ker_eq
    (fun γ : P₀ ↦ (rotOf γ).toLinearMap - LinearMap.id)
  let γOf : Fin Llist.length → P₀ := fun i ↦ Llist.get i
  let T : E →ₗ[ℝ] E :=
    ∑ i : Fin Llist.length, ((rotOf (γOf i)).symm.toLinearMap - LinearMap.id).comp
      ((rotOf (γOf i)).toLinearMap - LinearMap.id)
  have hT_inner : ∀ u v : E,
      ⟪u, T v⟫_ℝ = ∑ i : Fin Llist.length, ⟪rotOf (γOf i) u - u, rotOf (γOf i) v - v⟫_ℝ :=
    fun u v ↦ by
      simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪u, (rotOf (γOf i)).symm (rotOf (γOf i) v - v) - (rotOf (γOf i) v - v)⟫_ℝ = _
      rw [inner_sub_right, inner_sub_left,
        ← (rotOf (γOf i)).inner_map_map u ((rotOf (γOf i)).symm _),
        LinearIsometryEquiv.apply_symm_apply]
  have hT_ker : LinearMap.ker T = V₀ := by
    ext v
    rw [LinearMap.mem_ker, show V₀ = ⨅ γ : P₀, LinearMap.ker ((rotOf γ).toLinearMap - LinearMap.id)
      from rfl, ← hL_eq]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hsum : ∑ i : Fin Llist.length, ‖rotOf (γOf i) v - v‖ ^ 2 = 0 := by
        have h1 := hT_inner v v
        rw [hv, inner_zero_right] at h1
        simpa only [real_inner_self_eq_norm_sq] using h1.symm
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
      refine (Submodule.mem_iInf _).mpr fun γ ↦ (Submodule.mem_iInf _).mpr fun hγL ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hγL
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
    · have h0 : ∀ u : E, ⟪u, T v⟫_ℝ = 0 := fun u ↦ by
        rw [hT_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hker : v ∈ LinearMap.ker ((rotOf (γOf i)).toLinearMap - LinearMap.id) :=
          (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv (γOf i)) (List.get_mem Llist i)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at hker
        change ⟪rotOf (γOf i) u - u, rotOf (γOf i) v - v⟫_ℝ = 0
        rw [show rotOf (γOf i) v - v = 0 from hker, inner_zero_right]
      have hsq := h0 (T v)
      rw [real_inner_self_eq_norm_sq] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hT_range : LinearMap.range T ≤ V₀ᗮ := by
    rintro _ ⟨v, rfl⟩ u hu
    rw [hT_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hV₀_fix (γOf i) u hu, sub_self, inner_zero_left]
  let rhs : E :=
    ∑ i : Fin Llist.length,
      ((rotOf (γOf i)).symm.toLinearMap - LinearMap.id (R := ℝ) (M := E)) (-transOf (γOf i))
  have hrhs_mem : rhs ∈ V₀ᗮ := by
    intro u hu
    simp only [rhs, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ⟪u, (rotOf (γOf i)).symm (-transOf (γOf i)) - (-transOf (γOf i))⟫_ℝ = 0
    rw [inner_sub_right, ← (rotOf (γOf i)).inner_map_map u ((rotOf (γOf i)).symm _),
      LinearIsometryEquiv.apply_symm_apply, hV₀_fix (γOf i) u hu, sub_self]
  let T_orth : V₀ᗮ →ₗ[ℝ] V₀ᗮ :=
    LinearMap.codRestrict V₀ᗮ (T.comp V₀ᗮ.subtype) fun v ↦ hT_range ⟨v.val, rfl⟩
  have hT_orth_inj : Function.Injective T_orth := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hTv : T v.val = 0 := congrArg Subtype.val hv
    have hv0 : v.val ∈ V₀ := hT_ker.le (LinearMap.mem_ker.mpr hTv)
    have h0 : ⟪v.val, v.val⟫_ℝ = 0 := v.property v.val hv0
    rw [real_inner_self_eq_norm_sq] at h0
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  obtain ⟨w₁_sub, hw₁_eq⟩ := (LinearMap.injective_iff_surjective.mp hT_orth_inj) ⟨rhs, hrhs_mem⟩
  let w₁ : E := w₁_sub.val
  have hTw₁ : T w₁ = rhs := congrArg Subtype.val hw₁_eq
  have htrans_mem_V₀ : ∀ δ : P₀, rotOf δ w₁ + transOf δ - w₁ ∈ V₀ := fun δ ↦ by
    rw [← hT_ker, LinearMap.mem_ker]
    have hcomm_rot : ∀ γ : P₀, rotOf γ * rotOf δ = rotOf δ * rotOf γ := fun γ ↦ by
      have h1 : (⟨γ.val, hP₀_le γ.property⟩ : lorentzEuclideanSubgroup (E :=
          E)) * ⟨δ.val, hP₀_le δ.property⟩ =
          ⟨δ.val, hP₀_le δ.property⟩ * ⟨γ.val, hP₀_le γ.property⟩ :=
              Subtype.ext (hP₀_comm γ.val γ.property δ.val δ.property)
      simpa only [eucRot_mul, rotOf] using congrArg eucRot h1
    have hcomm_tr : ∀ γ : P₀,
        rotOf γ (transOf δ) - transOf δ = rotOf δ (transOf γ) - transOf γ := fun γ ↦ by
      have h1 : (⟨γ.val, hP₀_le γ.property⟩ : lorentzEuclideanSubgroup (E :=
          E)) * ⟨δ.val, hP₀_le δ.property⟩ =
          ⟨δ.val, hP₀_le δ.property⟩ * ⟨γ.val, hP₀_le γ.property⟩ :=
              Subtype.ext (hP₀_comm γ.val γ.property δ.val δ.property)
      have h2 := congrArg eucTrans h1
      simp only [eucTrans_mul] at h2
      rw [sub_eq_sub_iff_add_eq_add]; exact h2
    have hT_comm : T (rotOf δ w₁ - w₁) =
        ((rotOf δ).toLinearMap - LinearMap.id (R := ℝ) (M := E)) (T w₁) := by
      simp only [T, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc1 : ∀ u : E, rotOf (γOf i) (rotOf δ u) = rotOf δ (rotOf (γOf i) u) := fun u ↦
        congrArg (fun f : E ≃ₗᵢ[ℝ] E ↦ f u) (hcomm_rot (γOf i))
      have hc2 : ∀ u : E, (rotOf (γOf i)).symm (rotOf δ u) =
          rotOf δ ((rotOf (γOf i)).symm u) := fun u ↦ by
        apply (rotOf (γOf i)).injective
        rw [LinearIsometryEquiv.apply_symm_apply, hc1, LinearIsometryEquiv.apply_symm_apply]
      change (rotOf (γOf i)).symm (rotOf (γOf i) (rotOf δ w₁ - w₁) - (rotOf δ w₁ - w₁)) -
          (rotOf (γOf i) (rotOf δ w₁ - w₁) - (rotOf δ w₁ - w₁)) =
        rotOf δ ((rotOf (γOf i)).symm (rotOf (γOf i) w₁ - w₁) - (rotOf (γOf i) w₁ - w₁)) -
          ((rotOf (γOf i)).symm (rotOf (γOf i) w₁ - w₁) - (rotOf (γOf i) w₁ - w₁))
      simp only [map_sub, hc1, hc2]; abel
    have hsplit : rotOf δ w₁ + transOf δ - w₁ = (rotOf δ w₁ - w₁) + transOf δ := by abel
    rw [hsplit, map_add, hT_comm, hTw₁]
    simp only [rhs, T, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc2 : ∀ u : E, rotOf δ ((rotOf (γOf i)).symm u) =
        (rotOf (γOf i)).symm (rotOf δ u) := fun u ↦ by
      apply (rotOf (γOf i)).injective
      have h1 : rotOf (γOf i) (rotOf δ ((rotOf (γOf i)).symm u)) =
          rotOf δ (rotOf (γOf i) ((rotOf (γOf i)).symm u)) :=
        congrArg (fun f : E ≃ₗᵢ[ℝ] E ↦ f ((rotOf (γOf i)).symm u)) (hcomm_rot (γOf i))
      rw [h1, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    change (rotOf δ ((rotOf (γOf i)).symm (-transOf (γOf i)) - -transOf (γOf i)) -
          ((rotOf (γOf i)).symm (-transOf (γOf i)) - -transOf (γOf i))) +
        ((rotOf (γOf i)).symm (rotOf (γOf i) (transOf δ) - transOf δ) -
          (rotOf (γOf i) (transOf δ) - transOf δ)) = 0
    rw [hcomm_tr (γOf i)]; simp only [map_sub, map_neg, hc2]; abel
  let h := lorentzUpperHorocycle (-w₁)
  let P₀' := conjSubgroup h P₀
  have hP₀'_le : P₀' ≤ lorentzEuclideanSubgroup := by
    intro γ hγ
    rw [mem_conjSubgroup_iff] at hγ
    have hh : h ∈ lorentzEuclideanSubgroup := ⟨LinearIsometryEquiv.refl ℝ E, -w₁, rfl⟩
    have h2 := lorentzEuclideanSubgroup.mul_mem
      (lorentzEuclideanSubgroup.mul_mem hh (hP₀_le hγ)) (lorentzEuclideanSubgroup.inv_mem hh)
    have heq : h * (h⁻¹ * γ * h) * h⁻¹ = γ := by group
    rwa [heq] at h2
  have hP₀'_rot_trans : ∀ γ : P₀',
      eucRot ⟨γ.val, hP₀'_le γ.property⟩ =
          rotOf ⟨h⁻¹ * γ.val * h, mem_conjSubgroup_iff.mp γ.property⟩ ∧
      eucTrans ⟨γ.val, hP₀'_le γ.property⟩ =
        rotOf ⟨h⁻¹ * γ.val * h, mem_conjSubgroup_iff.mp γ.property⟩ w₁ +
          transOf ⟨h⁻¹ * γ.val * h, mem_conjSubgroup_iff.mp γ.property⟩ - w₁ := by
    intro γ
    let δ : P₀ := ⟨h⁻¹ * γ.val * h, mem_conjSubgroup_iff.mp γ.property⟩
    have hγ_eq : γ.val = h * δ.val * h⁻¹ := by dsimp only [δ]; group
    have h1 : lorentzSimilarity 1 one_pos (eucRot ⟨γ.val, hP₀'_le γ.property⟩)
          (eucTrans ⟨γ.val, hP₀'_le γ.property⟩) =
        lorentzSimilarity 1 one_pos (rotOf δ) (rotOf δ w₁ + transOf δ - w₁) := by
      rw [← coe_eq_lorentzSimilarity_euc ⟨γ.val, hP₀'_le γ.property⟩, hγ_eq,
        show δ.val = lorentzSimilarity 1 one_pos (rotOf δ) (transOf δ) from
          coe_eq_lorentzSimilarity_euc ⟨δ.val, hP₀_le δ.property⟩]
      change lorentzUpperHorocycle (-w₁) * lorentzSimilarity 1 one_pos (rotOf δ) (transOf δ) *
          (lorentzUpperHorocycle (-w₁))⁻¹ = _
      rw [lorentzUpperHorocycle_inv, neg_neg, lorentzUpperHorocycle_eq_similarity,
        lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_mul, lorentzSimilarity_mul]
      simp only [one_mul, LinearIsometryEquiv.refl_trans, LinearIsometryEquiv.trans_refl,
        LinearIsometryEquiv.coe_refl, id_eq, one_smul, sub_eq_add_neg]
      congr 1; abel
    exact lorentzSimilarity_one_eq_iff.mp h1
  have hP₀'_V₀_fix : ∀ (γ : P₀') (v : E), v ∈ V₀ → eucRot ⟨γ.val, hP₀'_le γ.property⟩ v = v :=
    fun γ v hv ↦ (hP₀'_rot_trans γ).1 ▸ hV₀_fix _ v hv
  have hP₀'_trans_V₀ : ∀ (γ : P₀'), eucTrans ⟨γ.val, hP₀'_le γ.property⟩ ∈ V₀ :=
    fun γ ↦ (hP₀'_rot_trans γ).2 ▸ htrans_mem_V₀ _
  let τ : P₀' → E := fun γ ↦ eucTrans ⟨γ.val, hP₀'_le γ.property⟩
  have hτ_mul : ∀ γ₁ γ₂ : P₀', τ (γ₁ * γ₂) = τ γ₁ + τ γ₂ := fun γ₁ γ₂ ↦ by
    have heq : (⟨(γ₁ * γ₂).val, hP₀'_le (γ₁ * γ₂).property⟩ : lorentzEuclideanSubgroup (E := E)) =
        ⟨γ₁.val, hP₀'_le γ₁.property⟩ * ⟨γ₂.val, hP₀'_le γ₂.property⟩ := Subtype.ext rfl
    change eucTrans ⟨(γ₁ * γ₂).val, hP₀'_le (γ₁ * γ₂).property⟩ = _
    rw [heq, eucTrans_mul, hP₀'_V₀_fix γ₁ _ (hP₀'_trans_V₀ γ₂), add_comm]
  have hτ_one : τ 1 = 0 := by
    have heq : (⟨(1 : P₀').val, hP₀'_le (1 : P₀').property⟩ : lorentzEuclideanSubgroup (E :=
        E)) = 1 :=
      Subtype.ext rfl
    change eucTrans ⟨(1 : P₀').val, hP₀'_le (1 : P₀').property⟩ = 0
    rw [heq, eucTrans_one]
  have hτ_inv : ∀ γ : P₀', τ γ⁻¹ = -τ γ := fun γ ↦ by
    have h1 := hτ_mul γ γ⁻¹; rw [mul_inv_cancel, hτ_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hτ_zpow : ∀ (γ : P₀') (n : ℤ), τ (γ ^ n) = n • τ γ := fun γ n ↦ by
    refine Int.induction_on n (by simp [hτ_one]) (fun r ih ↦ ?_) (fun r ih ↦ ?_)
    · rw [zpow_add, zpow_one, hτ_mul, ih, add_zsmul, one_zsmul]
    · rw [zpow_sub, zpow_one, hτ_mul, hτ_inv, ih, sub_zsmul, one_zsmul]
  let _ : DiscreteTopology P₀ := by
    let incl : P₀ → P := fun x ↦ ⟨x.val, bieberbachAbelianSubgroup_le P hP x.property⟩
    exact (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding incl).discreteTopology
  let _ : DiscreteTopology P₀' := discreteTopology_conj h P₀
  have hP₀'_tf : IsTorsionFree P₀' :=
    isTorsionFree_conj h fun γ hγ hne m hm ↦
      hP_tf γ (bieberbachAbelianSubgroup_le P hP hγ) hne m hm
  have hτ_inj : Function.Injective τ := by
    intro γ₁ γ₂ hτeq
    have h0 : τ (γ₁ * γ₂⁻¹) = 0 := by rw [hτ_mul, hτ_inv, hτeq, add_neg_cancel]
    by_contra hne
    have hne' : (γ₁ * γ₂⁻¹ : P₀').val ≠ 1 := fun h1 ↦ hne (mul_inv_eq_one.mp (Subtype.ext h1))
    let o := cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))
    refine hP₀'_tf.smul_hyperboloid_ne (γ₁ * γ₂⁻¹).property hne' o ?_
    rw [coe_eq_lorentzSimilarity_euc ⟨(γ₁ * γ₂⁻¹).val, hP₀'_le (γ₁ * γ₂⁻¹).property⟩,
      show eucTrans ⟨(γ₁ * γ₂⁻¹).val, hP₀'_le (γ₁ * γ₂⁻¹).property⟩ = 0 from h0,
      ← cayleyToHyperboloid_similarity]
    congr 1; apply UpperHalfSpace.ext; apply (WithLp.ext_iff 2).mpr
    simp [UpperHalfSpace.coe_similarity_apply]
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range τ)
  have hW_le : W ≤ V₀ := Submodule.span_le.mpr (by rintro _ ⟨γ, rfl⟩; exact hP₀'_trans_V₀ γ)
  let L_add : AddSubgroup W :=
    { carrier := {w : W | ∃ γ : P₀', τ γ = w.val}
      zero_mem' := ⟨1, hτ_one⟩
      add_mem' := by rintro _ _ ⟨γ₁, h1⟩ ⟨γ₂, h2⟩; exact ⟨γ₁ * γ₂, by rw [hτ_mul, h1, h2]; rfl⟩
      neg_mem' := by rintro _ ⟨γ, h1⟩; exact ⟨γ⁻¹, by rw [hτ_inv, h1]; rfl⟩ }
  let L : Submodule ℤ W := AddSubgroup.toIntSubmodule L_add
  let _ : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have hfin_ball : (Metric.closedBall (0 : E) 1 ∩ Set.range τ).Finite := by
      let K : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
        (lorentzUpperHorocycle '' Metric.closedBall (0 : E) 1) *
          (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
      have hK_comp : IsCompact K :=
        ((isCompact_closedBall (0 : E) 1).image continuous_lorentzUpperHorocycle).mul
          isCompact_lorentzBaseStabilizer
      have hfin_K : (K ∩ (P₀' : Set _)).Finite := finite_inter_of_isCompact_discrete P₀' hK_comp
      let proj : OrthochronousLorentz (WithLp 2 (E × ℝ)) → E := fun γ ↦
        @dite E (γ ∈ lorentzEuclideanSubgroup) (Classical.propDecidable _)
          (fun hγ ↦ eucTrans ⟨γ, hγ⟩) (fun _ ↦ 0)
      have hsub : (Metric.closedBall (0 : E) 1 ∩ Set.range τ) ⊆ proj '' (K ∩ (P₀' : Set _)) := by
        rintro _ ⟨hball, ⟨γ, rfl⟩⟩
        refine ⟨γ.val, ⟨?_, γ.property⟩, by simp only [proj, dite_eq_left, τ, hP₀'_le γ.property]⟩
        have hdecomp : γ.val = lorentzUpperHorocycle (τ γ) *
            lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId
              (eucRot ⟨γ.val, hP₀'_le γ.property⟩)) := by
          calc γ.val = lorentzSimilarity 1 one_pos (eucRot ⟨γ.val, hP₀'_le γ.property⟩) (τ γ) :=
                coe_eq_lorentzSimilarity_euc ⟨γ.val, hP₀'_le γ.property⟩
            _ = lorentzUpperHorocycle (τ γ) *
                lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId
                  (eucRot ⟨γ.val, hP₀'_le γ.property⟩)) := by
                rw [← lorentzSimilarity_one_zero, lorentzUpperHorocycle_eq_similarity,
                  lorentzSimilarity_mul]
                simp
        rw [hdecomp]
        exact Set.mul_mem_mul ⟨τ γ, hball, rfl⟩ (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)
      exact (hfin_K.image proj).subset hsub
    let S₀ : Set E := (Metric.closedBall (0 : E) 1 ∩ Set.range τ) \ {0}
    have hne_fin : S₀.Finite := hfin_ball.sdiff
    let r : ℝ := @dite ℝ S₀.Nonempty (Classical.propDecidable _)
      (fun hne ↦ (hne_fin.toFinset.inf' (hne_fin.toFinset_nonempty.mpr hne) norm) / 2)
      (fun _ ↦ 1 / 2)
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with hne
      · apply half_pos
        rw [Finset.lt_inf'_iff]
        intro v hv
        rw [Set.Finite.mem_toFinset] at hv
        exact norm_pos_iff.mpr hv.2
      · norm_num
    have hball_eq : ({(0 : L)} : Set L) =
        (Subtype.val : L → W) ⁻¹' Metric.ball (0 : W) (min r 1) := by
      ext ⟨⟨w, hwW⟩, hwL⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      change (⟨⟨w, hwW⟩, hwL⟩ : L) = 0 ↔ ‖w‖ < min r 1
      refine ⟨fun h0 ↦ ?_, fun hlt ↦ ?_⟩
      · have hw0 : w = 0 := congrArg (fun u : L ↦ (u.val : E)) h0
        simp [hw0, hr_pos]
      · by_contra hne0
        have hw_ne : w ≠ 0 := fun h0 ↦ hne0 (Subtype.ext (Subtype.ext h0))
        obtain ⟨γ, hγw⟩ := hwL
        have hball_w : w ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hlt.trans_le (min_le_right _ _)).le
        have hmem : w ∈ S₀ := ⟨⟨hball_w, ⟨γ, hγw⟩⟩, hw_ne⟩
        have hne_set : S₀.Nonempty := ⟨w, hmem⟩
        have hinf_le : 2 * r ≤ ‖w‖ := by
          have hr_eq : r = (hne_fin.toFinset.inf'
              (hne_fin.toFinset_nonempty.mpr hne_set) norm) / 2 := dite_eq_left hne_set
          rw [hr_eq]; ring_nf
          exact Finset.inf'_le norm (hne_fin.mem_toFinset.mpr hmem)
        linarith [hlt.trans_le (min_le_left _ _)]
    rw [hball_eq]
    exact Metric.isOpen_ball.preimage continuous_subtypeVal
  let _ : IsZLattice ℝ L := by
    refine ⟨Submodule.eq_top_iff'.mpr fun ⟨w, hwW⟩ ↦ ?_⟩
    have hmap : Submodule.span ℝ (Set.range τ) ≤
        Submodule.map W.subtype (Submodule.span ℝ (L : Set W)) := by
      rw [Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      exact ⟨⟨τ γ, Submodule.subset_span ⟨γ, rfl⟩⟩, Submodule.subset_span ⟨γ, rfl⟩, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := hmap hwW
    rwa [show (⟨w, hwW⟩ : W) = u from Subtype.ext hu_eq.symm]
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let k := Module.finrank ℝ W
  have hrank : Module.finrank ℤ L = k := ZLattice.rank ℝ L
  let bL : Module.Basis (Fin k) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
      (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrank, Fintype.card_fin]))
  let bW : Module.Basis (Fin k) ℝ W := bL.ofZLatticeBasis ℝ L
  have hchoose_g : ∀ i : Fin k, ∃ γ : P₀', τ γ = (bW i : E) := fun i ↦ by
    have h1 : (bW i : W) = (bL i : W) := Module.Basis.ofZLatticeBasis_apply ℝ L bL i
    rw [h1]; exact (bL i).property
  choose gSub hgSub using hchoose_g
  have hP₀'_comm : ∀ a b : P₀', a * b = b * a := fun a b ↦ by
    apply Subtype.ext
    have h1 := hP₀_comm _ (mem_conjSubgroup_iff.mp a.property) _
        (mem_conjSubgroup_iff.mp b.property)
    have h2 := congrArg (fun u ↦ h * u * h⁻¹) h1
    simpa [mul_assoc] using h2
  let _ : CommMonoid P₀' := { (inferInstance : Monoid P₀') with mul_comm := hP₀'_comm }
  have hlist_coe : ∀ (c : Fin k → ℤ),
      (List.ofFn fun i : Fin k ↦ (gSub i).val ^ c i).prod =
        (∏ i : Fin k, gSub i ^ c i : P₀').val := fun c ↦ by
    have hmap : (List.ofFn fun i : Fin k ↦ (gSub i).val ^ c i) =
        (List.ofFn fun i : Fin k ↦ (gSub i ^ c i : P₀')).map P₀'.subtype := by
      rw [List.map_ofFn]; rfl
    rw [hmap, ← map_list_prod P₀'.subtype, Fin.prod_univ_def, List.ofFn_eq_map]; rfl
  have hτ_prod : ∀ (c : Fin k → ℤ) (s : Finset (Fin k)),
      τ (∏ i ∈ s, gSub i ^ c i) = ∑ i ∈ s, c i • τ (gSub i) := fun c s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [hτ_one]
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, hτ_mul, hτ_zpow, ih]
  let coeLE : L →+ E := (W.subtype.toAddMonoidHom).comp L.subtype.toAddMonoidHom
  refine ⟨w₁, V₀, W, k, fun i ↦ (gSub i).val, bW, hP₀'_le, hW_le, rfl,
    fun γ hγ v hv ↦ hP₀'_V₀_fix ⟨γ, hγ⟩ v hv,
    fun γ hγ ↦ Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩,
    fun i ↦ ⟨(gSub i).property, hgSub i⟩,
    fun i j ↦ congrArg Subtype.val (hP₀'_comm (gSub i) (gSub j)), ?_, ?_⟩
  · intro γ hγ
    let wL : L := ⟨⟨τ ⟨γ, hγ⟩, Submodule.subset_span ⟨⟨γ, hγ⟩, rfl⟩⟩, ⟨⟨γ, hγ⟩, rfl⟩⟩
    refine ⟨fun i ↦ bL.repr wL i, ?_⟩
    rw [hlist_coe]
    change (⟨γ, hγ⟩ : P₀').val = (∏ i : Fin k, gSub i ^ bL.repr wL i : P₀').val
    refine congrArg Subtype.val (hτ_inj ?_)
    rw [hτ_prod]
    have hval := congrArg coeLE (bL.sum_repr wL)
    rw [map_sum] at hval
    change _ = τ ⟨γ, hγ⟩ at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul]; congr 1
    exact ((hgSub i).trans
      (congrArg Subtype.val (Module.Basis.ofZLatticeBasis_apply ℝ L bL i))).symm
  · intro c hprod1
    have hprod_eq : (∏ i : Fin k, gSub i ^ c i : P₀') = 1 :=
      Subtype.ext (by rw [← hlist_coe]; exact hprod1)
    have hsum0 : ∑ i : Fin k, c i • (bL i : L) = 0 := by
      apply Subtype.ext; apply Subtype.ext
      change coeLE (∑ i : Fin k, c i • bL i) = 0
      rw [map_sum]
      have h1 := congrArg τ hprod_eq
      rw [hτ_prod, hτ_one] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul]; congr 1
      exact ((congrArg Subtype.val (Module.Basis.ofZLatticeBasis_apply ℝ L bL i)).symm.trans
        (hgSub i).symm)
    ext i
    exact Fintype.linearIndependent_iff.mp bL.linearIndependent c hsum0 i

end Bieberbach

end TauCeti
end
