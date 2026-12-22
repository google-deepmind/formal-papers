module

public import PaperLib.Probability.Malliavin.QuantumBernoulli.Operators

/-!
# Equal-Time Canonical Anti-Commutation Relations, Shift Involutions, and Number Projections

This module establishes the algebraic relations satisfied by the quantum Bernoulli annihilation,
creation, shift, and number operators (`ProbabilityTheory.bernoulliAnnihil`,
`ProbabilityTheory.bernoulliCreate`, `ProbabilityTheory.bernoulliShift`,
`ProbabilityTheory.bernoulliNumber`) on `Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. We prove
different-time commutativity, equal-time nilpotency and canonical anti-commutation relations (CAR),
non-commutativity of creation and annihilation at equal times, self-adjointness and unitarity of
the spin-flip shift involutions `S_k = ∂_k^* + ∂_k` together with their symmetric-difference action
on the Walsh–Bernoulli chaos basis, and the complementary orthogonal projection properties of the
equal-time number operators `N_k = ∂_k^* ∂_k`.

## Main declarations

* `ProbabilityTheory.bernoulliAnnihil_mul_comm`, `ProbabilityTheory.bernoulliCreate_mul_comm`,
  `ProbabilityTheory.bernoulliCreate_mul_bernoulliAnnihil_comm`,
  `ProbabilityTheory.bernoulliCreate_mul_bernoulliAnnihil_ne_comm`: different-time commutativity
  and equal-time non-commutativity of quantum Bernoulli noises.
* `ProbabilityTheory.bernoulliAnnihil_mul_self`, `ProbabilityTheory.bernoulliCreate_mul_self`,
  `ProbabilityTheory.bernoulliAnnihil_mul_bernoulliCreate_add`: equal-time canonical
  anti-commutation relations `∂_k^2 = (∂_k^*)^2 = 0` and `∂_k ∂_k^* + ∂_k^* ∂_k = 1`.
* `ProbabilityTheory.adjoint_bernoulliShift`, `ProbabilityTheory.bernoulliShift_mul_self`,
  `ProbabilityTheory.bernoulliShift_mem_unitary`, `ProbabilityTheory.norm_bernoulliShift`,
  `ProbabilityTheory.bernoulliShift_bernoulliChaosLp`,
  `ProbabilityTheory.bernoulliShift_mul_comm`: self-adjoint unitary shift involutions and their
  symmetric-difference action `S_k Z_σ = Z_{σ ∆ {k}}`.
* `ProbabilityTheory.isStarProjection_bernoulliNumber`,
  `ProbabilityTheory.one_sub_bernoulliNumber_eq`,
  `ProbabilityTheory.isStarProjection_one_sub_bernoulliNumber`,
  `ProbabilityTheory.bernoulliNumber_bernoulliChaosLp`,
  `ProbabilityTheory.bernoulliNumber_mul_comm`: complementary orthogonal number projections.

## References

* Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises
  approach*, arXiv:2211.07948 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal symmDiff

namespace ProbabilityTheory

variable (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)

private lemma continuousLinearMap_ext_bernoulliChaosLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] F}
    (h : ∀ σ : Finset ℕ, A (bernoulliChaosLp p hp σ) = B (bernoulliChaosLp p hp σ)) : A = B :=
  (continuousLinearMap_eq_iff_bernoulliChaosLp p hp).mpr h

/-! ### Equal-time canonical anti-commutation relations -/

/-- Annihilation operators commute across all discrete times: `∂_k ∂_l = ∂_l ∂_k`. -/
theorem bernoulliAnnihil_mul_comm (k l : ℕ) :
    bernoulliAnnihil p hp k * bernoulliAnnihil p hp l =
      bernoulliAnnihil p hp l * bernoulliAnnihil p hp k := by
  classical
  by_cases hkl : k = l
  · subst hkl; rfl
  · refine continuousLinearMap_ext_bernoulliChaosLp p hp fun σ ↦ ?_
    have hsdiff_comm : (σ \ {l}) \ {k} = (σ \ {k}) \ {l} := by ext x; simp; tauto
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    by_cases hk : k ∈ σ <;> by_cases hl : l ∈ σ <;> simp [hk, hl, hkl, Ne.symm hkl, hsdiff_comm]

/-- Creation operators commute across all discrete times: `∂_k^* ∂_l^* = ∂_l^* ∂_k^*`. -/
theorem bernoulliCreate_mul_comm (k l : ℕ) :
    bernoulliCreate p hp k * bernoulliCreate p hp l =
      bernoulliCreate p hp l * bernoulliCreate p hp k := by
  rw [← star_bernoulliAnnihil p hp k, ← star_bernoulliAnnihil p hp l, ← star_mul, ← star_mul,
    bernoulliAnnihil_mul_comm]

/-- Creation and annihilation operators commute at distinct times `k ≠ l`:
`∂_k^* ∂_l = ∂_l ∂_k^*`. -/
theorem bernoulliCreate_mul_bernoulliAnnihil_comm {k l : ℕ} (hkl : k ≠ l) :
    bernoulliCreate p hp k * bernoulliAnnihil p hp l =
      bernoulliAnnihil p hp l * bernoulliCreate p hp k := by
  classical
  refine continuousLinearMap_ext_bernoulliChaosLp p hp fun σ ↦ ?_
  have hset : insert k (σ \ {l}) = insert k σ \ {l} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, hx ▸ hkl⟩) fun ⟨hx, hxl⟩ ↦ ⟨Or.inr hx, hxl⟩,
      fun ⟨h, hxl⟩ ↦ h.elim Or.inl fun hx ↦ Or.inr ⟨hx, hxl⟩⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hk : k ∈ σ <;> by_cases hl : l ∈ σ <;> simp [hk, hl, hkl, Ne.symm hkl, hset]

/-- Equal-time nilpotency `∂_k * ∂_k = 0` of the quantum Bernoulli annihilation operator. -/
@[simp] theorem bernoulliAnnihil_mul_self (k : ℕ) :
    bernoulliAnnihil p hp k * bernoulliAnnihil p hp k = 0 := by
  refine continuousLinearMap_ext_bernoulliChaosLp p hp fun σ ↦ ?_
  rw [mul_apply_eq_comp]; by_cases hk : k ∈ σ <;> simp [hk]

@[simp] theorem bernoulliAnnihil_sq (k : ℕ) : bernoulliAnnihil p hp k ^ 2 = 0 := by
  rw [sq, bernoulliAnnihil_mul_self]

@[simp] theorem bernoulliAnnihil_bernoulliAnnihil_apply (k : ℕ)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliAnnihil p hp k (bernoulliAnnihil p hp k f) = 0 := by
  have h := DFunLike.congr_fun (bernoulliAnnihil_mul_self p hp k) f
  rwa [mul_apply_eq_comp, zero_apply] at h

/-- Equal-time nilpotency `∂_k^* * ∂_k^* = 0` of the quantum Bernoulli creation operator. -/
@[simp] theorem bernoulliCreate_mul_self (k : ℕ) :
    bernoulliCreate p hp k * bernoulliCreate p hp k = 0 := by
  rw [← star_bernoulliAnnihil, ← star_mul, bernoulliAnnihil_mul_self, star_zero]

@[simp] theorem bernoulliCreate_sq (k : ℕ) : bernoulliCreate p hp k ^ 2 = 0 := by
  rw [sq, bernoulliCreate_mul_self]

@[simp] theorem bernoulliCreate_bernoulliCreate_apply (k : ℕ)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliCreate p hp k (bernoulliCreate p hp k f) = 0 := by
  have h := DFunLike.congr_fun (bernoulliCreate_mul_self p hp k) f
  rwa [mul_apply_eq_comp, zero_apply] at h

/-- Equal-time canonical anti-commutation relation `∂_k ∂_k^* + ∂_k^* ∂_k = 1`. -/
theorem bernoulliAnnihil_mul_bernoulliCreate_add (k : ℕ) :
    bernoulliAnnihil p hp k * bernoulliCreate p hp k +
        bernoulliCreate p hp k * bernoulliAnnihil p hp k = 1 := by
  classical
  refine continuousLinearMap_ext_bernoulliChaosLp p hp fun σ ↦ ?_
  rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self]
  by_cases hk : k ∈ σ
  · simp [hk]
  · have hsub : insert k σ \ {k} = σ := by
      rw [← Finset.union_singleton]
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_singleton_right.mpr hk)
    simp [hk, hsub]

/-- Sharpness of `k ≠ l` in `bernoulliCreate_mul_bernoulliAnnihil_comm`: at equal times,
`∂_k^* ∂_k` and `∂_k ∂_k^*` do not commute. -/
theorem bernoulliCreate_mul_bernoulliAnnihil_ne_comm (k : ℕ) :
    bernoulliCreate p hp k * bernoulliAnnihil p hp k ≠
      bernoulliAnnihil p hp k * bernoulliCreate p hp k := by
  intro hEq
  have hval := DFunLike.congr_fun hEq (bernoulliChaosLp p hp ∅)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, bernoulliAnnihil_bernoulliChaosLp,
    bernoulliCreate_bernoulliChaosLp] at hval
  simp only [Finset.notMem_empty, ↓reduceIte, zero_smul, map_zero, one_smul, Finset.empty_union,
    bernoulliAnnihil_bernoulliChaosLp, Finset.mem_singleton, Finset.sdiff_self] at hval
  exact bernoulliChaosLp_ne_zero p hp ∅ hval.symm

/-! ### Self-adjoint unitary shift involutions -/

/-- Each Bernoulli shift operator `S_k = ∂_k^* + ∂_k` is self-adjoint. -/
@[simp] theorem adjoint_bernoulliShift (k : ℕ) :
    (bernoulliShift p hp k).adjoint = bernoulliShift p hp k := by
  rw [bernoulliShift_def, map_add, adjoint_bernoulliCreate, adjoint_bernoulliAnnihil, add_comm]

@[simp] theorem star_bernoulliShift (k : ℕ) :
    star (bernoulliShift p hp k) = bernoulliShift p hp k := adjoint_bernoulliShift p hp k

/-- Each Bernoulli shift operator `S_k` is self-adjoint in `IsSelfAdjoint` form. -/
theorem isSelfAdjoint_bernoulliShift (k : ℕ) : IsSelfAdjoint (bernoulliShift p hp k) :=
  star_bernoulliShift p hp k

/-- Each Bernoulli shift operator `S_k` is an involution: `S_k * S_k = 1`. -/
@[simp] theorem bernoulliShift_mul_self (k : ℕ) :
    bernoulliShift p hp k * bernoulliShift p hp k = 1 := by
  calc
    bernoulliShift p hp k * bernoulliShift p hp k
      = bernoulliCreate p hp k * bernoulliCreate p hp k +
          (bernoulliAnnihil p hp k * bernoulliCreate p hp k +
            bernoulliCreate p hp k * bernoulliAnnihil p hp k) +
          bernoulliAnnihil p hp k * bernoulliAnnihil p hp k := by
        rw [bernoulliShift_def]; noncomm_ring
    _ = 1 := by simp [bernoulliAnnihil_mul_bernoulliCreate_add]

@[simp] theorem bernoulliShift_sq (k : ℕ) : bernoulliShift p hp k ^ 2 = 1 := by
  rw [sq, bernoulliShift_mul_self]

@[simp] theorem bernoulliShift_bernoulliShift_apply (k : ℕ)
    (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    bernoulliShift p hp k (bernoulliShift p hp k f) = f := by
  have h := DFunLike.congr_fun (bernoulliShift_mul_self p hp k) f
  rwa [mul_apply_eq_comp, one_apply_eq_self] at h

/-- Each Bernoulli shift operator `S_k` is unitary in the `C^*`-algebra of bounded operators on
`Lp ℂ 2 (bernoulliNoiseMeasure p hp)`. -/
theorem bernoulliShift_mem_unitary (k : ℕ) :
    bernoulliShift p hp k ∈
      unitary (Lp ℂ 2 (bernoulliNoiseMeasure p hp) →L[ℂ] Lp ℂ 2 (bernoulliNoiseMeasure p hp)) := by
  rw [Unitary.mem_iff]; simp

@[simp] theorem norm_bernoulliShift_apply (k : ℕ) (f : Lp ℂ 2 (bernoulliNoiseMeasure p hp)) :
    ‖bernoulliShift p hp k f‖ = ‖f‖ := by
  have hsq : ‖bernoulliShift p hp k f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, adjoint_bernoulliShift,
      ContinuousLinearMap.comp_apply, bernoulliShift_bernoulliShift_apply,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  nlinarith [norm_nonneg (bernoulliShift p hp k f), norm_nonneg f]

/-- Each Bernoulli shift operator `S_k` has unit operator norm. -/
@[simp] theorem norm_bernoulliShift (k : ℕ) : ‖bernoulliShift p hp k‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp) ?_
  simpa using ContinuousLinearMap.le_opNorm (bernoulliShift p hp k) (bernoulliChaosLp p hp ∅)

/-- Indicator-sum formula for the action of `bernoulliShift p hp k` on
`bernoulliChaosLp p hp σ`. -/
theorem bernoulliShift_bernoulliChaosLp_eq_add (k : ℕ) (σ : Finset ℕ) :
    bernoulliShift p hp k (bernoulliChaosLp p hp σ) =
      (if k ∈ σ then (0 : ℂ) else 1) • bernoulliChaosLp p hp (σ ∪ {k}) +
        (if k ∈ σ then (1 : ℂ) else 0) • bernoulliChaosLp p hp (σ \ {k}) := by
  rw [bernoulliShift_def, add_apply, bernoulliCreate_bernoulliChaosLp,
    bernoulliAnnihil_bernoulliChaosLp]

/-- On the chaos basis, `bernoulliShift p hp k` acts by symmetric difference with `{k}`:
`S_k Z_σ = Z_{σ ∆ {k}}`. -/
@[simp, grind =]
theorem bernoulliShift_bernoulliChaosLp (k : ℕ) (σ : Finset ℕ) :
    bernoulliShift p hp k (bernoulliChaosLp p hp σ) =
      bernoulliChaosLp p hp (symmDiff σ {k}) := by
  classical
  rw [bernoulliShift_bernoulliChaosLp_eq_add]
  by_cases hk : k ∈ σ
  · have hsymm : symmDiff σ {k} = σ \ {k} := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim id fun ⟨rfl, hnot⟩ ↦ (hnot hk).elim, Or.inl⟩
    simp [hk, hsymm]
  · have hsymm : symmDiff σ {k} = insert k σ := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inr hx.1) (fun hx ↦ Or.inl hx.1),
        fun h ↦ h.elim (fun hx ↦ Or.inr ⟨hx, hx ▸ hk⟩)
          (fun hx ↦ Or.inl ⟨hx, fun hEq ↦ hk (hEq ▸ hx)⟩)⟩
    simp [hk, hsymm]

/-- Bernoulli shift operators commute across all discrete times `k, l : ℕ`:
`S_k S_l = S_l S_k`. -/
theorem bernoulliShift_mul_comm (k l : ℕ) :
    bernoulliShift p hp k * bernoulliShift p hp l =
      bernoulliShift p hp l * bernoulliShift p hp k := by
  refine continuousLinearMap_ext_bernoulliChaosLp p hp fun σ ↦ ?_
  simp only [mul_apply_eq_comp, bernoulliShift_bernoulliChaosLp, symmDiff_right_comm]

/-! ### Complementary orthogonal number projections -/

@[simp] theorem adjoint_bernoulliNumber (k : ℕ) :
    (bernoulliNumber p hp k).adjoint = bernoulliNumber p hp k := by
  rw [bernoulliNumber_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    adjoint_bernoulliAnnihil, adjoint_bernoulliCreate, ← ContinuousLinearMap.mul_def]

@[simp] theorem star_bernoulliNumber (k : ℕ) :
    star (bernoulliNumber p hp k) = bernoulliNumber p hp k := adjoint_bernoulliNumber p hp k

@[simp] theorem bernoulliNumber_mul_self (k : ℕ) :
    bernoulliNumber p hp k * bernoulliNumber p hp k = bernoulliNumber p hp k := by
  have hcar : bernoulliAnnihil p hp k * bernoulliCreate p hp k =
      1 - bernoulliCreate p hp k * bernoulliAnnihil p hp k :=
    eq_sub_of_add_eq (bernoulliAnnihil_mul_bernoulliCreate_add p hp k)
  calc
    bernoulliNumber p hp k * bernoulliNumber p hp k
      = bernoulliCreate p hp k * (bernoulliAnnihil p hp k * bernoulliCreate p hp k) *
          bernoulliAnnihil p hp k := by simp only [bernoulliNumber_def, mul_assoc]
    _ = bernoulliCreate p hp k * (1 - bernoulliCreate p hp k * bernoulliAnnihil p hp k) *
          bernoulliAnnihil p hp k := by rw [hcar]
    _ = bernoulliCreate p hp k * bernoulliAnnihil p hp k -
          (bernoulliCreate p hp k * bernoulliCreate p hp k) *
            (bernoulliAnnihil p hp k * bernoulliAnnihil p hp k) := by noncomm_ring
    _ = bernoulliNumber p hp k := by simp [bernoulliNumber_def]

@[simp] theorem bernoulliNumber_sq (k : ℕ) :
    bernoulliNumber p hp k ^ 2 = bernoulliNumber p hp k := by rw [sq, bernoulliNumber_mul_self]

/-- Each equal-time number operator `N_k = ∂_k^* ∂_k` is a self-adjoint idempotent projection. -/
theorem isStarProjection_bernoulliNumber (k : ℕ) : IsStarProjection (bernoulliNumber p hp k) :=
  ⟨bernoulliNumber_mul_self p hp k, star_bernoulliNumber p hp k⟩

/-- The complementary projection `1 - N_k` equals `∂_k ∂_k^*`. -/
theorem one_sub_bernoulliNumber_eq (k : ℕ) :
    1 - bernoulliNumber p hp k = bernoulliAnnihil p hp k * bernoulliCreate p hp k := by
  rw [bernoulliNumber_def]
  exact (eq_sub_of_add_eq (bernoulliAnnihil_mul_bernoulliCreate_add p hp k)).symm

/-- The complementary operator `1 - N_k` is also a self-adjoint idempotent projection. -/
theorem isStarProjection_one_sub_bernoulliNumber (k : ℕ) :
    IsStarProjection (1 - bernoulliNumber p hp k) :=
  (isStarProjection_bernoulliNumber p hp k).one_sub

/-- Mutual orthogonality `N_k (1 - N_k) = 0` of the complementary number projections. -/
@[simp] theorem bernoulliNumber_mul_one_sub (k : ℕ) :
    bernoulliNumber p hp k * (1 - bernoulliNumber p hp k) = 0 :=
  (isStarProjection_bernoulliNumber p hp k).mul_one_sub_self

/-- Mutual orthogonality `(1 - N_k) N_k = 0` of the complementary number projections. -/
@[simp] theorem one_sub_mul_bernoulliNumber (k : ℕ) :
    (1 - bernoulliNumber p hp k) * bernoulliNumber p hp k = 0 :=
  (isStarProjection_bernoulliNumber p hp k).one_sub_mul_self

/-- Action of `bernoulliNumber p hp k` on the chaos basis vector `bernoulliChaosLp p hp σ`. -/
@[simp, grind =]
theorem bernoulliNumber_bernoulliChaosLp (k : ℕ) (σ : Finset ℕ) :
    bernoulliNumber p hp k (bernoulliChaosLp p hp σ) =
      (if k ∈ σ then (1 : ℂ) else 0) • bernoulliChaosLp p hp σ := by
  rw [bernoulliNumber_def, mul_apply_eq_comp, bernoulliAnnihil_bernoulliChaosLp,
    map_smul, bernoulliCreate_bernoulliChaosLp]
  by_cases hk : k ∈ σ <;> simp [hk]

/-- Action of `1 - bernoulliNumber p hp k` on the chaos basis vector `bernoulliChaosLp p hp σ`. -/
theorem one_sub_bernoulliNumber_bernoulliChaosLp (k : ℕ) (σ : Finset ℕ) :
    (1 - bernoulliNumber p hp k) (bernoulliChaosLp p hp σ) =
      (if k ∈ σ then (0 : ℂ) else 1) • bernoulliChaosLp p hp σ := by
  rw [sub_apply, one_apply_eq_self, bernoulliNumber_bernoulliChaosLp]
  by_cases hk : k ∈ σ <;> simp [hk]

/-- Equal-time number operators commute across all discrete times `k, l : ℕ`:
`N_k N_l = N_l N_k`. -/
theorem bernoulliNumber_mul_comm (k l : ℕ) :
    bernoulliNumber p hp k * bernoulliNumber p hp l =
      bernoulliNumber p hp l * bernoulliNumber p hp k := by
  refine continuousLinearMap_ext_bernoulliChaosLp p hp fun σ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hk : k ∈ σ <;> by_cases hl : l ∈ σ <;> simp [hk, hl]

end ProbabilityTheory

end
