module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Weak Trace Class Operators, Singular-Value Counting, and Truncated Energy

Reusable theory of the weak trace class $\mathcal{S}_{1,\infty}$, singular-value counting
functions, and truncated singular-value energies on `TauCeti`'s zero-indexed approximation
numbers `ContinuousLinearMap.singularValue`.

## Main declarations

- Counting function: `singularValueCount`, `singularValueCount_le_iff`,
  `lt_singularValueCount_iff`, `singularValueCount_add_le`, `singularValueCount_sum_le`,
  `singularValueCount_le_finrank_range_add`,
  `singularValueCount_mul_ofReal_sq_le_hilbertSchmidtEnergy`,
  `singularValueCount_toNat_mul_sq_le_sq_hilbertSchmidtNorm`.
- Weak trace class: `weakTraceENorm`, `weakTraceNorm`, `IsWeakTraceClass`,
  `weakTraceENorm_eq_iSup_mul_singularValueCount`, `weakTraceENorm_sum_le`,
  `weakTraceNorm_sum_le`, `weakTraceENorm_le_nuclearENorm`, `lowerSemicontinuous_weakTraceENorm`,
  `exists_isWeakTraceClass_nonzero_of_nontrivial`, `not_isWeakTraceClass_id_lp`,
  `exists_isWeakTraceClass_not_traceClass_lp`.
- Truncated energy: `truncatedEnergy`,
  `integral_singularValueCount_sqrt_eq_toReal_truncatedEnergy`,
  `truncatedEnergy_le_two_mul_weakTraceENorm`, `toReal_truncatedEnergy_le_two_mul_weakTraceNorm`,
  `trace_self_comp_adjoint_comp_eq`, `toReal_truncatedEnergy_le_variational`,
  `exists_projection_toReal_truncatedEnergy_eq_variational`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

private theorem enat_toENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Singular-value counting function -/

section SingularValueCount

variable {𝕜 E F G H E' F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

private theorem singularValue_comp_lie_right (T : E →L[𝕜] F) (e : E' ≃ₗᵢ[𝕜] E) (n : ℕ) :
    (T ∘L e.toLinearIsometry.toContinuousLinearMap).singularValue n = T.singularValue n := by
  have h := singularValue_comp_linearIsometryEquiv T e (LinearIsometryEquiv.refl 𝕜 F) n
  rwa [show (LinearIsometryEquiv.refl 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e.toLinearIsometry.toContinuousLinearMap =
      T ∘L e.toLinearIsometry.toContinuousLinearMap by ext x; simp] at h

private theorem singularValue_lie_comp_left (T : E →L[𝕜] F) (f : F ≃ₗᵢ[𝕜] F') (n : ℕ) :
    (f.toLinearIsometry.toContinuousLinearMap ∘L T).singularValue n = T.singularValue n := by
  have h := singularValue_comp_linearIsometryEquiv T (LinearIsometryEquiv.refl 𝕜 E) f n
  rwa [show f.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      (LinearIsometryEquiv.refl 𝕜 E).toLinearIsometry.toContinuousLinearMap =
      f.toLinearIsometry.toContinuousLinearMap ∘L T by ext x; simp] at h

private theorem rank_le_finrank_domain [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    (T : E →ₗ[𝕜] F).rank ≤ Module.finrank 𝕜 E := by
  have hle := lift_rank_range_le (T : E →ₗ[𝕜] F)
  rwa [← Module.finrank_eq_rank 𝕜 E, Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] at hle

/-- The singular-value counting function `N(t; T)` of a bounded linear map `T`, defined as the
extended cardinality of `{n : ℕ | t < (T.singularValue n : ℝ)}`. -/
noncomputable def singularValueCount (T : E →L[𝕜] F) (t : ℝ) : ℕ∞ :=
  Set.encard {n : ℕ | t < (T.singularValue n : ℝ)}

theorem singularValueCount_def (T : E →L[𝕜] F) (t : ℝ) :
    T.singularValueCount t = Set.encard {n : ℕ | t < (T.singularValue n : ℝ)} := by
  rw [singularValueCount]

/-- `N(t; T) ≤ k` if and only if the `k`-th zero-indexed approximation number is at most `t`. -/
theorem singularValueCount_le_iff {T : E →L[𝕜] F} {t : ℝ} {k : ℕ} :
    T.singularValueCount t ≤ k ↔ (T.singularValue k : ℝ) ≤ t := by
  constructor
  · intro h; by_contra hlt; push Not at hlt
    have hsub : (Finset.range (k + 1) : Set ℕ) ⊆ {n : ℕ | t < (T.singularValue n : ℝ)} :=
      fun n hn ↦ hlt.trans_le (NNReal.coe_le_coe.mpr
        (T.antitone_singularValue (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))))
    have hcard : ((k + 1 : ℕ) : ℕ∞) ≤ T.singularValueCount t := by
      rw [singularValueCount_def, ← Finset.card_range (k + 1), ← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hsub
    exact (Nat.lt_succ_self k).not_ge (Nat.cast_le.mp (hcard.trans h))
  · intro h
    have hsub : {n : ℕ | t < (T.singularValue n : ℝ)} ⊆ (Finset.range k : Set ℕ) := fun n hn ↦
      Finset.mem_range.mpr (lt_of_not_ge fun hkn ↦
        hn.not_ge ((NNReal.coe_le_coe.mpr (T.antitone_singularValue hkn)).trans h))
    rw [singularValueCount_def, ← Finset.card_range k, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard hsub

theorem lt_singularValueCount_iff {T : E →L[𝕜] F} {t : ℝ} {k : ℕ} :
    (k : ℕ∞) < T.singularValueCount t ↔ t < (T.singularValue k : ℝ) := by
  rw [← not_le, singularValueCount_le_iff, not_le]

theorem singularValueCount_eq_zero_iff {T : E →L[𝕜] F} {t : ℝ} :
    T.singularValueCount t = 0 ↔ ‖T‖ ≤ t := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, singularValueCount_le_iff, singularValue_zero,
    coe_nnNorm]

theorem singularValueCount_eq_zero_of_norm_le {T : E →L[𝕜] F} {t : ℝ} (h : ‖T‖ ≤ t) :
    T.singularValueCount t = 0 := singularValueCount_eq_zero_iff.mpr h

@[simp] theorem singularValueCount_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    (0 : E →L[𝕜] F).singularValueCount t = 0 := singularValueCount_eq_zero_of_norm_le (by simpa)

theorem singularValueCount_antitone (T : E →L[𝕜] F) : Antitone T.singularValueCount :=
  fun _ _ h ↦ Set.encard_le_encard fun _ hn ↦ h.trans_lt hn

theorem singularValueCount_smul {c : 𝕜} (hc : c ≠ 0) (T : E →L[𝕜] F) (t : ℝ) :
    (c • T).singularValueCount t = T.singularValueCount (t / ‖c‖) := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  simp only [singularValueCount_def, singularValue_smul, NNReal.coe_mul, coe_nnNorm]
  congr 1; ext n; simp [div_lt_iff₀ hpos, mul_comm]

theorem singularValueCount_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) (t : ℝ) :
    (A ∘L T ∘L B).singularValueCount (‖A‖ * t * ‖B‖) ≤ T.singularValueCount t := by
  refine Set.encard_le_encard fun n hn ↦ ?_
  have hle : ((A ∘L T ∘L B).singularValue n : ℝ) ≤ ‖A‖ * (T.singularValue n : ℝ) * ‖B‖ := by
    exact_mod_cast singularValue_comp_comp_le A T B n
  exact lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_right (hn.trans_le hle) (norm_nonneg B)) (norm_nonneg A)

@[simp] theorem singularValueCount_comp_linearIsometryEquiv (T : E →L[𝕜] F) (e : E' ≃ₗᵢ[𝕜] E)
    (t : ℝ) : (T ∘L e.toLinearIsometry.toContinuousLinearMap).singularValueCount t =
      T.singularValueCount t := by simp only [singularValueCount_def, singularValue_comp_lie_right]

@[simp] theorem singularValueCount_linearIsometryEquiv_comp (T : E →L[𝕜] F) (f : F ≃ₗᵢ[𝕜] F')
    (t : ℝ) : (f.toLinearIsometry.toContinuousLinearMap ∘L T).singularValueCount t =
      T.singularValueCount t := by simp only [singularValueCount_def, singularValue_lie_comp_left]

/-- **Subadditivity:** `N(t₁ + t₂; S + T) ≤ N(t₁; S) + N(t₂; T)`. -/
theorem singularValueCount_add_le (S T : E →L[𝕜] F) (t₁ t₂ : ℝ) :
    (S + T).singularValueCount (t₁ + t₂) ≤ S.singularValueCount t₁ + T.singularValueCount t₂ := by
  rcases eq_or_ne (S.singularValueCount t₁) ⊤ with hS | hS; · simp [hS]
  rcases eq_or_ne (T.singularValueCount t₂) ⊤ with hT | hT; · simp [hT]
  lift S.singularValueCount t₁ to ℕ using hS with m hm
  lift T.singularValueCount t₂ to ℕ using hT with n hn
  rw [← Nat.cast_add, singularValueCount_le_iff]
  have hadd : ((S + T).singularValue (m + n) : ℝ) ≤
      (S.singularValue m : ℝ) + (T.singularValue n : ℝ) := by
    exact_mod_cast singularValue_add_index_le S T m n
  exact hadd.trans (add_le_add (singularValueCount_le_iff.mp hm.symm.le)
    (singularValueCount_le_iff.mp hn.symm.le))

/-- **Finite-sum subadditivity:** `N(∑ j ∈ s, t j; ∑ j ∈ s, X j) ≤ ∑ j ∈ s, N(t j; X j)`. -/
theorem singularValueCount_sum_le {ι : Type*} (s : Finset ι) (X : ι → E →L[𝕜] F) (t : ι → ℝ) :
    (∑ j ∈ s, X j).singularValueCount (∑ j ∈ s, t j) ≤
      ∑ j ∈ s, (X j).singularValueCount (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (singularValueCount_add_le (X a) (∑ j ∈ s, X j) (t a) (∑ j ∈ s, t j)).trans
      (add_le_add_right ih _)

theorem singularValueCount_le_add_of_rank_le (T R : E →L[𝕜] F) {r : ℕ} (hR : R.rank ≤ r) (t : ℝ) :
    T.singularValueCount t ≤ (r : ℕ∞) + (T - R).singularValueCount t := by
  have hR0 : R.singularValueCount 0 ≤ r := by
    rw [singularValueCount_le_iff, singularValue_eq_zero_of_rank_le hR]; simp
  have hsum := singularValueCount_add_le R (T - R) 0 t
  rw [add_sub_cancel, zero_add] at hsum; exact hsum.trans (add_le_add_left hR0 _)

/-- **Rank perturbation:** `N(t; T) ≤ finrank 𝕜 (range R) + N(t; T - R)`. -/
theorem singularValueCount_le_finrank_range_add (T R : E →L[𝕜] F)
    [FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F))] (t : ℝ) :
    T.singularValueCount t ≤
      (Module.finrank 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) : ℕ∞) +
        (T - R).singularValueCount t :=
  T.singularValueCount_le_add_of_rank_le R (by rw [LinearMap.rank, Module.finrank_eq_rank]) t

/-- **Chebyshev bound:** for `0 ≤ t`, `N(t; T) * t² ≤ ∑' n, aₙ(T)²`. -/
theorem singularValueCount_mul_ofReal_sq_le_tsum_singularValue_sq (T : E →L[𝕜] F) {t : ℝ}
    (ht : 0 ≤ t) :
    (T.singularValueCount t : ℝ≥0∞) * ENNReal.ofReal (t ^ 2) ≤
      ∑' n, (T.singularValue n : ℝ≥0∞) ^ 2 := by
  have hbound : ∀ k : ℕ, (k : ℕ∞) ≤ T.singularValueCount t →
      (k : ℝ≥0∞) * ENNReal.ofReal (t ^ 2) ≤ ∑' n, (T.singularValue n : ℝ≥0∞) ^ 2 := fun k hk ↦
    calc (k : ℝ≥0∞) * ENNReal.ofReal (t ^ 2)
          = ∑ _n ∈ Finset.range k, ENNReal.ofReal (t ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range k, (T.singularValue n : ℝ≥0∞) ^ 2 := Finset.sum_le_sum fun n hn ↦ by
            have htlt : t < (T.singularValue n : ℝ) := lt_singularValueCount_iff.mp
              ((Nat.cast_lt.mpr (Finset.mem_range.mp hn)).trans_le hk)
            rw [ENNReal.ofReal_pow ht]; gcongr
            rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal htlt.le
      _ ≤ ∑' n, (T.singularValue n : ℝ≥0∞) ^ 2 := sum_le_tsum _
  rcases eq_or_ne (T.singularValueCount t) ⊤ with htop | hfin
  · rw [htop, ENat.toENNReal_top]
    rcases eq_or_lt_of_le ht with rfl | hpos; · simp
    have hdiv : ENNReal.ofReal (t ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hpos)).ne'
    rw [ENNReal.top_mul hdiv, top_le_iff]; by_contra hne
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hne hdiv)
    exact hm.not_ge ((ENNReal.le_div_iff_mul_le (Or.inl hdiv)
      (Or.inl ENNReal.ofReal_ne_top)).mpr (hbound m (htop ▸ le_top)))
  · lift T.singularValueCount t to ℕ using hfin with k hk; simpa using hbound k le_rfl

end SingularValueCount

section SingularValueCountHilbert

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

@[simp] theorem singularValueCount_adjoint [CompleteSpace F] (T : E →L[𝕜] F) (t : ℝ) :
    (T†).singularValueCount t = T.singularValueCount t := by simp [singularValueCount_def]

omit [CompleteSpace E] in
/-- **Hilbert–Schmidt Chebyshev bound (`ℝ≥0∞` form):** `N(t; T) * t² ≤ E_b(T)`. -/
theorem singularValueCount_mul_ofReal_sq_le_hilbertSchmidtEnergy (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) {t : ℝ} (ht : 0 ≤ t) :
    (T.singularValueCount t : ℝ≥0∞) * ENNReal.ofReal (t ^ 2) ≤ T.hilbertSchmidtEnergy b := by
  rw [← T.tsum_singularValue_sq_eq_hilbertSchmidtEnergy b]
  exact T.singularValueCount_mul_ofReal_sq_le_tsum_singularValue_sq ht

omit [CompleteSpace E] in
theorem singularValueCount_ne_top_of_hilbertSchmidtEnergy_ne_top (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (hT : T.hilbertSchmidtEnergy b ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    T.singularValueCount t ≠ ⊤ := fun htop ↦ by
  have hle := T.singularValueCount_mul_ofReal_sq_le_hilbertSchmidtEnergy b ht.le
  rw [htop, ENat.toENNReal_top,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne', top_le_iff] at hle
  exact hT hle

/-- **Hilbert–Schmidt Chebyshev bound (`ℝ` form):** `N(t; T) * t² ≤ ‖T‖_HS²` for `0 < t`. -/
theorem singularValueCount_toNat_mul_sq_le_sq_hilbertSchmidtNorm [CompleteSpace F]
    (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) (hT : T.hilbertSchmidtEnergy b ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((T.singularValueCount t).toNat : ℝ) * t ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
  have hfin := T.singularValueCount_ne_top_of_hilbertSchmidtEnergy_ne_top b hT ht
  have htoReal := ENNReal.toReal_mono hT
    (T.singularValueCount_mul_ofReal_sq_le_hilbertSchmidtEnergy b ht.le)
  rw [← T.sq_hilbertSchmidtNorm b, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg t)] at htoReal
  lift T.singularValueCount t to ℕ using hfin with k hk; simpa using htoReal

end SingularValueCountHilbert

/-! ### Weak trace class quasi-gauge -/

section WeakTraceClass

variable {𝕜 E F G H E' F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Extended weak trace class quasi-gauge `‖T‖_{1,∞} = sup_{n ≥ 0} (n + 1) aₙ(T)` in `ℝ≥0∞`. -/
noncomputable def weakTraceENorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞)

theorem weakTraceENorm_def (T : E →L[𝕜] F) :
    T.weakTraceENorm = ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) := by
  rw [weakTraceENorm]

/-- Real-valued weak trace class quasi-norm `‖T‖_{1,∞} = (T.weakTraceENorm).toReal`
(meaningful when `T.IsWeakTraceClass`; equals `0` if `T.weakTraceENorm = ⊤`). -/
noncomputable def weakTraceNorm (T : E →L[𝕜] F) : ℝ := T.weakTraceENorm.toReal

theorem weakTraceNorm_def (T : E →L[𝕜] F) : T.weakTraceNorm = T.weakTraceENorm.toReal := by
  rw [weakTraceNorm]

/-- Predicate asserting that `T` lies in the weak trace class $\mathcal{S}_{1,\infty}$. -/
def IsWeakTraceClass (T : E →L[𝕜] F) : Prop := T.weakTraceENorm ≠ ⊤

@[simp] theorem isWeakTraceClass_iff (T : E →L[𝕜] F) :
    T.IsWeakTraceClass ↔ T.weakTraceENorm ≠ ⊤ := Iff.rfl

theorem mul_singularValue_le_weakTraceENorm (T : E →L[𝕜] F) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) ≤ T.weakTraceENorm :=
  le_iSup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞)) n

theorem weakTraceENorm_le_iff {T : E →L[𝕜] F} {C : ℝ≥0∞} :
    T.weakTraceENorm ≤ C ↔ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) ≤ C :=
  iSup_le_iff

@[simp] theorem weakTraceENorm_zero : (0 : E →L[𝕜] F).weakTraceENorm = 0 := by
  simp [weakTraceENorm_def]

@[simp] theorem weakTraceNorm_zero : (0 : E →L[𝕜] F).weakTraceNorm = 0 := by
  simp [weakTraceNorm_def]

theorem isWeakTraceClass_zero : (0 : E →L[𝕜] F).IsWeakTraceClass := by
  simp [isWeakTraceClass_iff]

theorem weakTraceNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ T.weakTraceNorm := ENNReal.toReal_nonneg

theorem enorm_le_weakTraceENorm (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.weakTraceENorm := by
  simpa [eNorm_eq_nnNorm] using T.mul_singularValue_le_weakTraceENorm 0

theorem norm_le_weakTraceENorm (T : E →L[𝕜] F) : ENNReal.ofReal ‖T‖ ≤ T.weakTraceENorm := by
  simpa [ofReal_norm] using T.enorm_le_weakTraceENorm

theorem norm_le_weakTraceNorm {T : E →L[𝕜] F} (hT : T.IsWeakTraceClass) :
    ‖T‖ ≤ T.weakTraceNorm := by
  simpa [weakTraceNorm_def, ENNReal.toReal_ofReal (norm_nonneg T)] using
    ENNReal.toReal_mono hT T.norm_le_weakTraceENorm

@[simp] theorem weakTraceENorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).weakTraceENorm = ‖c‖ₑ * T.weakTraceENorm := by
  simp only [weakTraceENorm_def, singularValue_smul, ENNReal.coe_mul, eNorm_eq_nnNorm,
    ENNReal.mul_iSup]; congr 1; ext n; ring

@[simp] theorem weakTraceNorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).weakTraceNorm = ‖c‖ * T.weakTraceNorm := by
  simp [weakTraceNorm_def, ENNReal.toReal_mul, toReal_eNorm]

theorem weakTraceENorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).weakTraceENorm ≤ ‖A‖ₑ * T.weakTraceENorm * ‖B‖ₑ :=
  weakTraceENorm_le_iff.mpr fun n ↦ calc
    ((n + 1 : ℕ) : ℝ≥0∞) * ((A ∘L T ∘L B).singularValue n : ℝ≥0∞)
        ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (‖A‖ₑ * (T.singularValue n : ℝ≥0∞) * ‖B‖ₑ) := by
          gcongr; simpa [eNorm_eq_nnNorm, ENNReal.coe_mul] using
            ENNReal.coe_le_coe.mpr (singularValue_comp_comp_le A T B n)
    _ = ‖A‖ₑ * (((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞)) * ‖B‖ₑ := by ring
    _ ≤ ‖A‖ₑ * T.weakTraceENorm * ‖B‖ₑ := by gcongr; exact T.mul_singularValue_le_weakTraceENorm n

theorem weakTraceNorm_comp_comp_le (A : G →L[𝕜] H) {T : F →L[𝕜] G} (hT : T.IsWeakTraceClass)
    (B : E →L[𝕜] F) : (A ∘L T ∘L B).weakTraceNorm ≤ ‖A‖ * T.weakTraceNorm * ‖B‖ := by
  have hne : ‖A‖ₑ * T.weakTraceENorm * ‖B‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top
  simpa [weakTraceNorm_def, ENNReal.toReal_mul, toReal_eNorm] using
    ENNReal.toReal_mono hne (weakTraceENorm_comp_comp_le A T B)

theorem IsWeakTraceClass.smul {T : E →L[𝕜] F} (hT : T.IsWeakTraceClass) (c : 𝕜) :
    (c • T).IsWeakTraceClass := by
  rw [isWeakTraceClass_iff, weakTraceENorm_smul]; exact ENNReal.mul_ne_top eNorm_ne_top hT

theorem IsWeakTraceClass.comp_comp (A : G →L[𝕜] H) {T : F →L[𝕜] G} (hT : T.IsWeakTraceClass)
    (B : E →L[𝕜] F) : (A ∘L T ∘L B).IsWeakTraceClass :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top)
    (weakTraceENorm_comp_comp_le A T B)

@[simp] theorem weakTraceENorm_comp_linearIsometryEquiv (T : E →L[𝕜] F) (e : E' ≃ₗᵢ[𝕜] E) :
    (T ∘L e.toLinearIsometry.toContinuousLinearMap).weakTraceENorm = T.weakTraceENorm := by
  simp only [weakTraceENorm_def, singularValue_comp_lie_right]

@[simp] theorem weakTraceENorm_linearIsometryEquiv_comp (T : E →L[𝕜] F) (f : F ≃ₗᵢ[𝕜] F') :
    (f.toLinearIsometry.toContinuousLinearMap ∘L T).weakTraceENorm = T.weakTraceENorm := by
  simp only [weakTraceENorm_def, singularValue_lie_comp_left]

/-- `‖T‖_{1,∞} ≤ ‖T‖₁`. -/
theorem weakTraceENorm_le_nuclearENorm (T : E →L[𝕜] F) : T.weakTraceENorm ≤ T.nuclearENorm :=
  weakTraceENorm_le_iff.mpr fun n ↦ calc
    ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞)
        = ((((n + 1 : ℕ) : ℝ≥0) * T.singularValue n : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.coe_mul]
    _ ≤ (T.kyFanGauge (n + 1) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.mpr (by simpa using T.mul_singularValue_le_kyFanGauge_succ n)
    _ ≤ T.nuclearENorm := T.kyFanGauge_le_nuclearENorm (n + 1)

theorem lowerSemicontinuous_weakTraceENorm :
    LowerSemicontinuous (weakTraceENorm : (E →L[𝕜] F) → ℝ≥0∞) := by
  have heq : (weakTraceENorm : (E →L[𝕜] F) → ℝ≥0∞) =
      fun T ↦ ⨆ n : ℕ, ((((n + 1 : ℕ) : ℝ≥0) * T.singularValue n : ℝ≥0) : ℝ≥0∞) := by
    ext T; simp [weakTraceENorm_def, ENNReal.coe_mul]
  rw [heq]; exact lowerSemicontinuous_iSup fun n ↦
    (ENNReal.continuous_coe.comp
      (continuous_const.mul (continuous_singularValue n))).lowerSemicontinuous

theorem weakTraceENorm_le_of_rank_le (T : E →L[𝕜] F) {r : ℕ} (hT : T.rank ≤ r) :
    T.weakTraceENorm ≤ (r : ℝ≥0∞) * ‖T‖ₑ := by
  refine weakTraceENorm_le_iff.mpr fun n ↦ ?_
  rcases lt_or_ge n r with hnr | hrn
  · have hsucc : n + 1 ≤ r := hnr
    rw [eNorm_eq_nnNorm]; gcongr; exact T.singularValue_le_nnnorm n
  · rw [singularValue_eq_zero_of_rank_le (hT.trans (Nat.cast_le.mpr hrn))]; simp

theorem weakTraceENorm_le_finrank_mul_norm [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.weakTraceENorm ≤ (Module.finrank 𝕜 E : ℝ≥0∞) * ‖T‖ₑ :=
  T.weakTraceENorm_le_of_rank_le T.rank_le_finrank_domain

theorem isWeakTraceClass_of_finiteDimensional [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.IsWeakTraceClass :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) eNorm_ne_top)
    T.weakTraceENorm_le_finrank_mul_norm

theorem weakTraceENorm_eq_enorm_of_rank_le_one {T : E →L[𝕜] F} (hT : T.rank ≤ 1) :
    T.weakTraceENorm = ‖T‖ₑ :=
  le_antisymm (by simpa using T.weakTraceENorm_le_of_rank_le (r := 1) (by simpa using hT))
    T.enorm_le_weakTraceENorm

@[simp] theorem weakTraceENorm_smulRight (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).weakTraceENorm = ‖f‖ₑ * ‖y‖ₑ := by
  have hr : (f.smulRight y).rank ≤ 1 :=
    (Submodule.rank_mono (by
      rintro z ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))).trans
      (by simpa using rank_span_le ({y} : Set F))
  rw [weakTraceENorm_eq_enorm_of_rank_le_one hr]; simp [eNorm_eq_nnNorm, nnNorm_smulRight_apply]

theorem isWeakTraceClass_smulRight (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).IsWeakTraceClass := by
  rw [isWeakTraceClass_iff, weakTraceENorm_smulRight]
  exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top

private theorem nnnorm_eq_zero_of_weakTraceENorm_eq_zero {T : E →L[𝕜] F}
    (hT : T.weakTraceENorm = 0) : ‖T‖₊ = 0 :=
  ENNReal.coe_eq_zero.mp (by
    simpa [eNorm_eq_nnNorm] using (le_antisymm (hT ▸ T.enorm_le_weakTraceENorm) zero_le : ‖T‖ₑ = 0))

/-- **Counting-function upper bound:** for every `t : ℝ≥0`, `t * N(t; T) ≤ ‖T‖_{1,∞}`. -/
theorem mul_singularValueCount_le_weakTraceENorm (T : E →L[𝕜] F) (t : ℝ≥0) :
    (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ≤ T.weakTraceENorm := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne (T.singularValueCount (t : ℝ)) ⊤ with htop | hfin
  · rw [htop, ENat.toENNReal_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht0), top_le_iff,
      eq_top_iff, ← ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht0), ← ENNReal.iSup_natCast,
      ENNReal.mul_iSup]
    refine iSup_le fun n ↦ ?_
    have hle : (t : ℝ≥0∞) ≤ (T.singularValue n : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
      (NNReal.coe_le_coe.mp (lt_singularValueCount_iff.mp (htop ▸ ENat.natCast_lt_top n)).le)
    calc (t : ℝ≥0∞) * (n : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (t : ℝ≥0∞) := by
            rw [mul_comm]; gcongr; exact_mod_cast Nat.le_succ n
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) := by gcongr
      _ ≤ T.weakTraceENorm := T.mul_singularValue_le_weakTraceENorm n
  · lift T.singularValueCount (t : ℝ) to ℕ using hfin with k hk
    cases k with
    | zero => simp
    | succ m =>
      have hle : (t : ℝ≥0∞) ≤ (T.singularValue m : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
        (NNReal.coe_le_coe.mp
          (lt_singularValueCount_iff.mp (by rw [← hk]; exact_mod_cast Nat.lt_succ_self m)).le)
      calc (t : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞) = ((m + 1 : ℕ) : ℝ≥0∞) * (t : ℝ≥0∞) := mul_comm _ _
        _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (T.singularValue m : ℝ≥0∞) := by gcongr
        _ ≤ T.weakTraceENorm := T.mul_singularValue_le_weakTraceENorm m

/-- **Counting-function equivalence:** `‖T‖_{1,∞} = sup_{t > 0} t * N(t; T)` in `ℝ≥0∞`. -/
theorem weakTraceENorm_eq_iSup_mul_singularValueCount (T : E →L[𝕜] F) :
    T.weakTraceENorm =
      ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup₂_le fun t _ ↦ T.mul_singularValueCount_le_weakTraceENorm t)
  refine weakTraceENorm_le_iff.mpr fun n ↦ ?_
  rcases eq_or_ne (T.singularValue n) 0 with h0 | _; · simp [h0]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hn0 : (((n + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hntop : (((n + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  have ha' : a < (T.singularValue n : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := by rwa [mul_comm] at ha
  obtain ⟨t, hlt₁, hlt₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    ((ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hntop)).mpr ha')
  have htpos : 0 < t := ENNReal.coe_pos.mp ((zero_le : 0 ≤ a / ((n + 1 : ℕ) : ℝ≥0∞)).trans_lt hlt₁)
  have hcnt : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (T.singularValueCount (t : ℝ) : ℝ≥0∞) := by
    exact_mod_cast Order.add_one_le_of_lt (lt_singularValueCount_iff.mpr
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt₂)))
  calc a ≤ (t : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) :=
          ((ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hntop)).mp hlt₁).le
    _ ≤ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) := by gcongr
    _ ≤ ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) :=
      le_iSup₂_of_le t htpos le_rfl

/-- **Weak-sum quasinorm inequality (`ℝ≥0∞` form):**
`‖∑ j ∈ s, X j‖_{1,∞} ≤ (∑ j ∈ s, ‖X j‖_{1,∞}^{1/2})²`. -/
theorem weakTraceENorm_sum_le {ι : Type*} (s : Finset ι) (X : ι → E →L[𝕜] F) :
    (∑ j ∈ s, X j).weakTraceENorm ≤
      (∑ j ∈ s, (X j).weakTraceENorm ^ ((1 : ℝ) / 2)) ^ 2 := by
  classical
  by_cases htop : ∃ j ∈ s, (X j).weakTraceENorm = ⊤
  · obtain ⟨j, hj, hjt⟩ := htop
    have hsum : ∑ i ∈ s, (X i).weakTraceENorm ^ ((1 : ℝ) / 2) = ⊤ := top_unique
      ((by rw [hjt, ENNReal.top_rpow_of_pos (by norm_num)] :
          (X j).weakTraceENorm ^ ((1 : ℝ) / 2) = ⊤) ▸
        Finset.single_le_sum (f := fun i ↦ (X i).weakTraceENorm ^ ((1 : ℝ) / 2))
          (fun _ _ ↦ zero_le) hj)
    rw [hsum, ENNReal.top_pow two_ne_zero]; exact le_top
  push Not at htop
  let a : ι → ℝ≥0 := fun j ↦ ((X j).weakTraceENorm ^ ((1 : ℝ) / 2)).toNNReal
  have ha_coe : ∀ j ∈ s, (a j : ℝ≥0∞) = (X j).weakTraceENorm ^ ((1 : ℝ) / 2) := fun j hj ↦
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (htop j hj))
  have ha_sq : ∀ j ∈ s, ((a j : ℝ≥0∞) ^ 2) = (X j).weakTraceENorm := fun j hj ↦ by
    rw [ha_coe j hj, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  let A : ℝ≥0 := ∑ j ∈ s, a j
  rw [show ∑ j ∈ s, (X j).weakTraceENorm ^ ((1 : ℝ) / 2) = (A : ℝ≥0∞) by
    rw [ENNReal.ofNNReal_finsetSum]; exact (Finset.sum_congr rfl ha_coe).symm]
  rcases eq_or_ne A 0 with hA0 | hAne
  · have hsum0 : ‖∑ j ∈ s, X j‖₊ = 0 := le_antisymm ((nnNorm_sum_le s X).trans_eq
      (Finset.sum_eq_zero fun j hj ↦ nnnorm_eq_zero_of_weakTraceENorm_eq_zero <| by
        have haj : a j = 0 := le_antisymm
          ((Finset.single_le_sum (f := a) (fun _ _ ↦ zero_le) hj).trans_eq hA0) zero_le
        rw [← ha_sq j hj, haj]; simp)) zero_le
    refine weakTraceENorm_le_iff.mpr fun n ↦ ?_
    rw [le_antisymm (((∑ j ∈ s, X j).singularValue_le_nnnorm n).trans_eq hsum0) zero_le]; simp
  · rw [weakTraceENorm_eq_iSup_mul_singularValueCount]
    refine iSup₂_le fun t _ ↦ ?_
    let tj : ι → ℝ≥0 := fun j ↦ t * a j / A
    have hsum_t : ∑ j ∈ s, (tj j : ℝ) = (t : ℝ) := by
      simp only [tj, NNReal.coe_div, NNReal.coe_mul, ← Finset.sum_div, ← Finset.mul_sum]
      rw [show ∑ j ∈ s, (a j : ℝ) = (A : ℝ) by simp [A],
        mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hAne)).ne']
    have hcnt : ((∑ j ∈ s, X j).singularValueCount (t : ℝ) : ℝ≥0∞) ≤
        ∑ j ∈ s, ((X j).singularValueCount (tj j : ℝ) : ℝ≥0∞) := by
      have h := singularValueCount_sum_le s X (fun j ↦ (tj j : ℝ))
      rw [hsum_t, ← enat_toENNReal_sum] at *; exact_mod_cast h
    have hterm_le : ∀ j ∈ s, (t : ℝ≥0∞) * ((X j).singularValueCount (tj j : ℝ) : ℝ≥0∞) ≤
        (a j : ℝ≥0∞) * (A : ℝ≥0∞) := fun j hj ↦ by
      rcases eq_or_ne (a j) 0 with haj | hajne
      · have hw0 : (X j).weakTraceENorm = 0 := by rw [← ha_sq j hj, haj]; simp
        have he0 : ‖X j‖ = 0 := by
          rw [← coe_nnNorm, nnnorm_eq_zero_of_weakTraceENorm_eq_zero hw0]; rfl
        simp [singularValueCount_eq_zero_of_norm_le (by simp [tj, haj, he0] : ‖X j‖ ≤ (tj j : ℝ))]
      · have hmul := (X j).mul_singularValueCount_le_weakTraceENorm (tj j)
        rw [← ha_sq j hj, show (tj j : ℝ≥0∞) = (t : ℝ≥0∞) * (a j : ℝ≥0∞) / (A : ℝ≥0∞) by
          simp [tj, ENNReal.coe_div hAne, ENNReal.coe_mul], div_eq_mul_inv, mul_right_comm,
          ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hAne)
            ENNReal.coe_ne_top] at hmul
        refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hajne)
          ENNReal.coe_ne_top).mp ?_
        calc (a j : ℝ≥0∞) * ((t : ℝ≥0∞) * ((X j).singularValueCount (tj j : ℝ) : ℝ≥0∞))
              = (t : ℝ≥0∞) * (a j : ℝ≥0∞) *
                  ((X j).singularValueCount (tj j : ℝ) : ℝ≥0∞) := by ring
          _ ≤ (a j : ℝ≥0∞) ^ 2 * (A : ℝ≥0∞) := hmul
          _ = (a j : ℝ≥0∞) * ((a j : ℝ≥0∞) * (A : ℝ≥0∞)) := by ring
    calc (t : ℝ≥0∞) * ((∑ j ∈ s, X j).singularValueCount (t : ℝ) : ℝ≥0∞)
          ≤ (t : ℝ≥0∞) * ∑ j ∈ s, ((X j).singularValueCount (tj j : ℝ) : ℝ≥0∞) := by gcongr
      _ = ∑ j ∈ s, (t : ℝ≥0∞) * ((X j).singularValueCount (tj j : ℝ) : ℝ≥0∞) := Finset.mul_sum ..
      _ ≤ ∑ j ∈ s, (a j : ℝ≥0∞) * (A : ℝ≥0∞) := Finset.sum_le_sum hterm_le
      _ = (A : ℝ≥0∞) ^ 2 := by rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sq]

theorem weakTraceENorm_add_le (S T : E →L[𝕜] F) :
    (S + T).weakTraceENorm ≤
      (S.weakTraceENorm ^ ((1 : ℝ) / 2) + T.weakTraceENorm ^ ((1 : ℝ) / 2)) ^ 2 := by
  simpa [Fin.sum_univ_two] using weakTraceENorm_sum_le (Finset.univ : Finset (Fin 2)) ![S, T]

theorem IsWeakTraceClass.sum {ι : Type*} {s : Finset ι} {X : ι → E →L[𝕜] F}
    (hX : ∀ j ∈ s, (X j).IsWeakTraceClass) : (∑ j ∈ s, X j).IsWeakTraceClass :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.sum_ne_top.mpr fun j hj ↦
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hX j hj))) (weakTraceENorm_sum_le s X)

theorem IsWeakTraceClass.add {S T : E →L[𝕜] F} (hS : S.IsWeakTraceClass)
    (hT : T.IsWeakTraceClass) : (S + T).IsWeakTraceClass :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS,
     ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT⟩)) (weakTraceENorm_add_le S T)

/-- **Weak-sum quasinorm (`ℝ`):** `‖∑ j ∈ s, X j‖_{1,∞} ≤ (∑ j ∈ s, √‖X j‖_{1,∞})²`. -/
theorem weakTraceNorm_sum_le {ι : Type*} (s : Finset ι) (X : ι → E →L[𝕜] F)
    (hX : ∀ j ∈ s, (X j).IsWeakTraceClass) :
    (∑ j ∈ s, X j).weakTraceNorm ≤ (∑ j ∈ s, Real.sqrt (X j).weakTraceNorm) ^ 2 := by
  have hfin : (∑ j ∈ s, (X j).weakTraceENorm ^ ((1 : ℝ) / 2)) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.sum_ne_top.mpr fun j hj ↦
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hX j hj))
  have h := ENNReal.toReal_mono hfin (weakTraceENorm_sum_le s X)
  rw [ENNReal.toReal_pow, ENNReal.toReal_sum (fun j hj ↦
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hX j hj))] at h
  simpa [weakTraceNorm_def, Real.sqrt_eq_rpow, ENNReal.toReal_rpow] using h

end WeakTraceClass

section WeakTraceClassExtra

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

@[simp] theorem weakTraceENorm_eq_zero_iff (T : E →L[𝕜] F) : T.weakTraceENorm = 0 ↔ T = 0 :=
  ⟨fun h ↦ T.opENorm_eq_zero_iff.mp (le_antisymm (h ▸ T.enorm_le_weakTraceENorm) bot_le),
   fun h ↦ by simp [h]⟩

/-- The identity on an infinite-dimensional normed space has infinite weak trace quasi-gauge. -/
theorem weakTraceENorm_id_eq_top (hF : ¬ FiniteDimensional 𝕜 F) :
    (ContinuousLinearMap.id 𝕜 F).weakTraceENorm = ⊤ := by
  refine eq_top_iff.mpr ?_; rw [← ENNReal.iSup_natCast]; refine iSup_le fun n ↦ ?_
  have hrank : (n : Cardinal) < Module.rank 𝕜 F :=
    Cardinal.natCast_lt_aleph0.trans_le (not_lt.mp fun h ↦ hF (Module.rank_lt_aleph0_iff.mp h))
  have hle := (ContinuousLinearMap.id 𝕜 F).mul_singularValue_le_weakTraceENorm n
  rw [show (ContinuousLinearMap.id 𝕜 F).singularValue n = 1 by simp [singularValue_id, hrank],
    ENNReal.coe_one, mul_one] at hle
  exact (Nat.cast_le.mpr (Nat.le_succ n)).trans hle

end WeakTraceClassExtra

section WeakTraceClassHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp] theorem weakTraceENorm_adjoint (T : E →L[𝕜] F) : (T†).weakTraceENorm = T.weakTraceENorm :=
  by simp [weakTraceENorm_def]

@[simp] theorem weakTraceNorm_adjoint (T : E →L[𝕜] F) : (T†).weakTraceNorm = T.weakTraceNorm := by
  simp [weakTraceNorm_def]

theorem isWeakTraceClass_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsWeakTraceClass ↔ T.IsWeakTraceClass := by simp [isWeakTraceClass_iff]

end WeakTraceClassHilbert

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- **Positive witness on any nontrivial inner product space:** there exists a nonzero rank-one
weak trace class operator with `weakTraceENorm = 1`. -/
theorem exists_isWeakTraceClass_nonzero_of_nontrivial {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nontrivial H] :
    ∃ T : H →L[𝕜] H, T ≠ 0 ∧ T.IsWeakTraceClass ∧ T.weakTraceENorm = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u : H := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let T : H →L[𝕜] H := (innerSL 𝕜 u).smulRight u
  have hW : T.weakTraceENorm = 1 := by
    rw [weakTraceENorm_smulRight, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm, hu]; simp
  exact ⟨T, fun h0 ↦ by simp [h0] at hW, by simp [hW], hW⟩

private theorem harmonicInvNNSeq_antitone : Antitone (fun j : ℕ ↦ ((j : ℝ≥0) + 1)⁻¹) :=
  fun _ _ h ↦ inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1)

/-- **Negative witness on `ℓ²(ℕ, ℂ)`:** the identity operator on `ℓ²(ℕ, ℂ)` has infinite weak
trace quasi-gauge and is not weak trace class. -/
theorem not_isWeakTraceClass_id_lp :
    (ContinuousLinearMap.id ℂ ℓ^2(ℕ, ℂ)).weakTraceENorm = ⊤ ∧
      ¬ (ContinuousLinearMap.id ℂ ℓ^2(ℕ, ℂ)).IsWeakTraceClass := by
  have hinf : ¬ FiniteDimensional ℂ ℓ^2(ℕ, ℂ) := fun hfin ↦ by
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)) :=
      lp.linearIndependent_single_one (p := 2) (𝕜 := ℂ)
    have hle : Cardinal.aleph0 ≤ Module.rank ℂ ℓ^2(ℕ, ℂ) := by
      simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
    exact hle.not_gt (Module.rank_lt_aleph0_iff.mpr hfin)
  have htop := weakTraceENorm_id_eq_top (𝕜 := ℂ) (F := ℓ^2(ℕ, ℂ)) hinf
  exact ⟨htop, by simp [htop]⟩

/-- **Separation witness on `ℓ²(ℕ, ℂ)`:** the harmonic diagonal operator `diag(1 / (n + 1))`
belongs to the weak trace class with `weakTraceENorm = 1`, yet has `nuclearENorm = ⊤`. -/
theorem exists_isWeakTraceClass_not_traceClass_lp :
    ∃ D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      D.IsWeakTraceClass ∧ D.weakTraceENorm = 1 ∧ D.nuclearENorm = ⊤ := by
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
    lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ harmonicInvNNSeq_antitone)
  have hsing (n : ℕ) : D.singularValue n = ((n : ℝ≥0) + 1)⁻¹ :=
    lp.singularValue_diagonalCLM_ofAntitone harmonicInvNNSeq_antitone n
  have hw : D.weakTraceENorm = 1 := by
    rw [weakTraceENorm_def]
    have hterm (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞) * (D.singularValue n : ℝ≥0∞) = 1 := by
      rw [hsing n, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, Nat.cast_add, Nat.cast_one,
        mul_inv_cancel₀ (by positivity), ENNReal.coe_one]
    simp_rw [hterm]; exact ciSup_const
  have hnuc : D.nuclearENorm = ⊤ := by
    by_contra hne
    have hs' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      (NNReal.summable_coe.mpr (D.nuclearENorm_ne_top_iff_summable.mp hne)).congr fun n ↦ by
        rw [hsing n]; push_cast; rw [one_div]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hs')
  exact ⟨D, by simp [hw], hw, hnuc⟩

end Witnesses

/-! ### Truncated singular-value energy -/

section TruncatedEnergy

variable {𝕜 E F E' F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **Truncated singular-value energy:** `Λ_τ(T) = ∑' n, min (aₙ(T)²) (τ²)` in `ℝ≥0∞`. -/
noncomputable def truncatedEnergy (T : E →L[𝕜] F) (τ : ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ℕ, min ((T.singularValue n : ℝ≥0∞) ^ 2) ((τ : ℝ≥0∞) ^ 2)

theorem truncatedEnergy_def (T : E →L[𝕜] F) (τ : ℝ≥0) :
    T.truncatedEnergy τ = ∑' n : ℕ, min ((T.singularValue n : ℝ≥0∞) ^ 2) ((τ : ℝ≥0∞) ^ 2) := by
  rw [truncatedEnergy]

@[simp] theorem truncatedEnergy_zero_op (τ : ℝ≥0) : (0 : E →L[𝕜] F).truncatedEnergy τ = 0 := by
  simp [truncatedEnergy_def]

@[simp] theorem truncatedEnergy_zero_radius (T : E →L[𝕜] F) : T.truncatedEnergy 0 = 0 := by
  simp [truncatedEnergy_def]

theorem truncatedEnergy_eq_sum_of_rank_le (T : E →L[𝕜] F) (τ : ℝ≥0) {k : ℕ} (hT : T.rank ≤ k) :
    T.truncatedEnergy τ =
      ∑ n ∈ Finset.range k, min ((T.singularValue n : ℝ≥0∞) ^ 2) ((τ : ℝ≥0∞) ^ 2) := by
  rw [truncatedEnergy_def]; exact tsum_eq_sum fun n hn ↦ by
    simp [singularValue_eq_zero_of_rank_le (hT.trans (Nat.cast_le.mpr (by simpa using hn)))]

theorem truncatedEnergy_ne_top_of_finiteDimensional [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F)
    (τ : ℝ≥0) : T.truncatedEnergy τ ≠ ⊤ := by
  rw [T.truncatedEnergy_eq_sum_of_rank_le τ T.rank_le_finrank_domain]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (min_le_right _ _)

@[simp] theorem truncatedEnergy_comp_linearIsometryEquiv (T : E →L[𝕜] F) (e : E' ≃ₗᵢ[𝕜] E)
    (τ : ℝ≥0) : (T ∘L e.toLinearIsometry.toContinuousLinearMap).truncatedEnergy τ =
      T.truncatedEnergy τ := by simp only [truncatedEnergy_def, singularValue_comp_lie_right]

@[simp] theorem truncatedEnergy_linearIsometryEquiv_comp (T : E →L[𝕜] F) (f : F ≃ₗᵢ[𝕜] F')
    (τ : ℝ≥0) : (f.toLinearIsometry.toContinuousLinearMap ∘L T).truncatedEnergy τ =
      T.truncatedEnergy τ := by simp only [truncatedEnergy_def, singularValue_lie_comp_left]

private theorem integral_indicator_Iio_Ioc (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∫ t in Set.Ioc (0 : ℝ) r, (Set.Iio s).indicator (fun _ ↦ (1 : ℝ)) t = min s r := by
  rw [MeasureTheory.integral_indicator measurableSet_Iio]
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply measurableSet_Iio]
  rcases le_or_gt s r with hsr | hrs
  · have hinter : Set.Iio s ∩ Set.Ioc (0 : ℝ) r = Set.Ioo (0 : ℝ) s := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hsr⟩⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hs, min_eq_left hsr]
  · have hinter : Set.Iio s ∩ Set.Ioc (0 : ℝ) r = Set.Ioc (0 : ℝ) r := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, and_iff_right_iff_imp]
      exact fun ⟨_, h2⟩ ↦ h2.trans_lt hrs
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr, min_eq_right hrs.le]

private theorem sum_range_min_sq_eq_integral (T : E →L[𝕜] F) (τ : ℝ≥0) (M : ℕ) :
    ∑ n ∈ Finset.range M, min ((T.singularValue n : ℝ) ^ 2) ((τ : ℝ) ^ 2) =
      ∫ t in Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2), ∑ n ∈ Finset.range M,
        (Set.Iio ((T.singularValue n : ℝ) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [integral_finsetSum _ fun _ _ ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iio]
  exact Finset.sum_congr rfl fun _ _ ↦
    (integral_indicator_Iio_Ioc _ _ (sq_nonneg _) (sq_nonneg _)).symm

private theorem sum_range_indicator_eq_card (T : E →L[𝕜] F) (M : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range M,
      (Set.Iio ((T.singularValue n : ℝ) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) t) =
      (((Finset.range M).filter fun n ↦ t < (T.singularValue n : ℝ) ^ 2).card : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Set.indicator]

/-- **Layer-cake integral formula for truncated energy (finite-dimensional domain):**
`∫ t in (0, τ²], N(√t; T) = Λ_τ(T)`. -/
theorem integral_singularValueCount_sqrt_eq_toReal_truncatedEnergy
    [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) (τ : ℝ≥0) :
    ∫ t in Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2),
        ((T.singularValueCount (Real.sqrt t)).toNat : ℝ) =
      (T.truncatedEnergy τ).toReal := by
  classical
  set k := Module.finrank 𝕜 E; have hrank : T.rank ≤ k := T.rank_le_finrank_domain
  have hcongr : Set.EqOn
      (fun t ↦ ((T.singularValueCount (Real.sqrt t)).toNat : ℝ))
      (fun t ↦ ∑ n ∈ Finset.range k,
        (Set.Iio ((T.singularValue n : ℝ) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) t)
      (Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2)) := by
    intro t ht
    have hset : {n : ℕ | Real.sqrt t < (T.singularValue n : ℝ)} =
        (((Finset.range k).filter fun n ↦ t < (T.singularValue n : ℝ) ^ 2) : Set ℕ) := by
      ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun hlt ↦ ⟨lt_of_not_ge fun hkn ↦ ?_,
        (Real.sqrt_lt ht.1.le (NNReal.coe_nonneg _)).mp hlt⟩,
        fun ⟨_, hlt⟩ ↦ (Real.sqrt_lt ht.1.le (NNReal.coe_nonneg _)).mpr hlt⟩
      rw [singularValue_eq_zero_of_rank_le (hrank.trans (Nat.cast_le.mpr hkn)),
        NNReal.coe_zero] at hlt
      exact (Real.sqrt_nonneg t).not_gt hlt
    dsimp only
    rw [sum_range_indicator_eq_card, singularValueCount_def, hset,
      Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← sum_range_min_sq_eq_integral T τ k, T.truncatedEnergy_eq_sum_of_rank_le τ hrank,
    ENNReal.toReal_sum (fun _ _ ↦ ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (min_le_right _ _))]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_min, ENNReal.coe_toReal,
      NNReal.coe_min, NNReal.coe_pow, NNReal.coe_pow]

/-- **Weak-norm domination of truncated energy (`ℝ≥0∞` form):**
`Λ_τ(T) ≤ 2 * τ * ‖T‖_{1,∞}` for every bounded operator `T` and cutoff `τ : ℝ≥0`. -/
theorem truncatedEnergy_le_two_mul_weakTraceENorm (T : E →L[𝕜] F) (τ : ℝ≥0) :
    T.truncatedEnergy τ ≤ 2 * (τ : ℝ≥0∞) * T.weakTraceENorm := by
  classical
  rcases eq_or_ne τ 0 with rfl | hτ0; · simp
  rcases eq_or_ne T.weakTraceENorm ⊤ with htop | hfin
  · rw [htop, mul_assoc, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hτ0),
      ENNReal.mul_top two_ne_zero]; exact le_top
  lift T.weakTraceENorm to ℝ≥0 using hfin with w hw
  rw [truncatedEnergy_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  have hcast :
      (∑ n ∈ Finset.range M, min ((T.singularValue n : ℝ≥0∞) ^ 2) ((τ : ℝ≥0∞) ^ 2)) =
        ENNReal.ofReal
          (∑ n ∈ Finset.range M, min ((T.singularValue n : ℝ) ^ 2) ((τ : ℝ) ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_min (sq_nonneg _) (sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_min, ← ENNReal.ofReal_coe_nnreal]
      simp [NNReal.coe_min]
  have hrhs : (2 : ℝ≥0∞) * (τ : ℝ≥0∞) * (w : ℝ≥0∞) = ENNReal.ofReal (2 * (τ : ℝ) * (w : ℝ)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rw [hcast, hrhs]; refine ENNReal.ofReal_le_ofReal ?_; rw [sum_range_min_sq_eq_integral T τ M]
  have hf_int : IntegrableOn (fun t ↦ ∑ n ∈ Finset.range M,
      (Set.Iio ((T.singularValue n : ℝ) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) t)
      (Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2)) volume :=
    integrable_finsetSum (Finset.range M) fun _ _ ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iio
  have hg_int : IntegrableOn (fun t : ℝ ↦ (w : ℝ) * t ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg (τ : ℝ))).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul (w : ℝ)
  have hmono : ∀ t ∈ Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2), (∑ n ∈ Finset.range M,
      (Set.Iio ((T.singularValue n : ℝ) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) t) ≤
        (w : ℝ) * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
    rw [sum_range_indicator_eq_card]
    set s := (Finset.range M).filter fun n ↦ t < (T.singularValue n : ℝ) ^ 2
    set rt : ℝ≥0 := ⟨Real.sqrt t, Real.sqrt_nonneg t⟩
    have hsub : (s : Set ℕ) ⊆ {n : ℕ | (rt : ℝ) < (T.singularValue n : ℝ)} := fun n hn ↦
      (Real.sqrt_lt ht.1.le (NNReal.coe_nonneg _)).mpr (Finset.mem_filter.mp hn).2
    have hcnt : (s.card : ℝ≥0∞) ≤ (T.singularValueCount (rt : ℝ) : ℝ≥0∞) := by
      exact_mod_cast (by simpa [singularValueCount_def] using Set.encard_le_encard hsub :
        (s.card : ℕ∞) ≤ T.singularValueCount (rt : ℝ))
    have hbound : (rt : ℝ≥0∞) * (s.card : ℝ≥0∞) ≤ (w : ℝ≥0∞) :=
      ((mul_le_mul_right hcnt _).trans (T.mul_singularValueCount_le_weakTraceENorm rt)).trans_eq
        hw.symm
    have hbound_real : Real.sqrt t * (s.card : ℝ) ≤ (w : ℝ) := by
      have h := ENNReal.toReal_mono ENNReal.coe_ne_top hbound
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast, ENNReal.coe_toReal] at h
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr ht.1), mul_comm]; exact hbound_real
  have hg_val : ∫ t in Set.Ioc (0 : ℝ) ((τ : ℝ) ^ 2), (w : ℝ) * t ^ (-(1 / 2 : ℝ)) =
      2 * (τ : ℝ) * (w : ℝ) := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (sq_nonneg (τ : ℝ)),
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (NNReal.coe_nonneg τ)]; ring
  exact (MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Ioc hmono).trans_eq hg_val

/-- **Weak-norm domination of truncated energy (`ℝ` form):** for a weak trace class operator `T`,
`(Λ_τ(T)).toReal ≤ 2 * τ * ‖T‖_{1,∞}`. -/
theorem toReal_truncatedEnergy_le_two_mul_weakTraceNorm {T : E →L[𝕜] F} (hT : T.IsWeakTraceClass)
    (τ : ℝ≥0) : (T.truncatedEnergy τ).toReal ≤ 2 * (τ : ℝ) * T.weakTraceNorm := by
  have hne : (2 : ℝ≥0∞) * (τ : ℝ≥0∞) * T.weakTraceENorm ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hT
  simpa [weakTraceNorm_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono hne (T.truncatedEnergy_le_two_mul_weakTraceENorm τ)

end TruncatedEnergy

section TruncatedEnergyHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp] theorem truncatedEnergy_adjoint (T : E →L[𝕜] F) (τ : ℝ≥0) :
    (T†).truncatedEnergy τ = T.truncatedEnergy τ := by simp [truncatedEnergy_def]

end TruncatedEnergyHilbert

/-! ### Finite-dimensional variational formula for truncated energy -/

section TruncatedEnergyVariational

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [FiniteDimensional 𝕜 F]

/-- Trace cyclicity between codomain and domain forms of the truncated-energy variational
functional: `tr_F (T T† Q) = tr_E (T† Q T)`. -/
theorem trace_self_comp_adjoint_comp_eq (T : E →L[𝕜] F) (Q : F →L[𝕜] F) :
    LinearMap.trace 𝕜 F ((T ∘L T† ∘L Q).toLinearMap) =
      LinearMap.trace 𝕜 E ((T† ∘L Q ∘L T).toLinearMap) := by
  have h1 : (T ∘L T† ∘L Q).toLinearMap = T.toLinearMap ∘ₗ (T† ∘L Q).toLinearMap := rfl
  have h2 : (T† ∘L Q ∘L T).toLinearMap = (T† ∘L Q).toLinearMap ∘ₗ T.toLinearMap := by ext x; simp
  rw [h1, h2, LinearMap.trace_comp_comm']

omit [CompleteSpace E] [CompleteSpace F] in
private theorem toReal_truncatedEnergy_eq_sum_eigenvalues (T : E →L[𝕜] F) (τ : ℝ≥0) :
    (T.truncatedEnergy τ).toReal =
      ∑ i : Fin (Module.finrank 𝕜 F),
        min (((T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvalues rfl i : ℝ))
          ((τ : ℝ) ^ 2) := by
  set A : E →ₗ[𝕜] F := (T : E →ₗ[𝕜] F)
  have hrank : T.rank ≤ Module.finrank 𝕜 F := by
    have hle : Module.rank 𝕜 (LinearMap.range A) ≤ Module.rank 𝕜 F := Submodule.rank_le _
    rwa [← Module.finrank_eq_rank 𝕜 F] at hle
  rw [T.truncatedEnergy_eq_sum_of_rank_le τ hrank,
    ENNReal.toReal_sum (fun _ _ ↦ ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (min_le_right _ _)), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_min, ENNReal.coe_toReal,
      NNReal.coe_min, NNReal.coe_pow, NNReal.coe_pow,
      T.singularValue_eq_linearMap_singularValues i,
      A.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl i.isLt]

private theorem variational_eq_sum_eigenbasis (T : E →L[𝕜] F) (τ : ℝ≥0) (P : F →L[𝕜] F) :
    (τ : ℝ) ^ 2 * RCLike.re (LinearMap.trace 𝕜 F P.toLinearMap) +
        RCLike.re (LinearMap.trace 𝕜 F ((T ∘L T† ∘L (1 - P)).toLinearMap)) =
      ∑ i : Fin (Module.finrank 𝕜 F),
        let e := (T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvectorBasis rfl
        ((τ : ℝ) ^ 2 * RCLike.re ⟪e i, P (e i)⟫_𝕜 +
          ((T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvalues rfl i) *
            (1 - RCLike.re ⟪e i, P (e i)⟫_𝕜)) := by
  set A : E →ₗ[𝕜] F := (T : E →ₗ[𝕜] F)
  set hG := A.isSymmetric_self_comp_adjoint
  set e := hG.eigenvectorBasis (n := Module.finrank 𝕜 F) rfl
  set μ := hG.eigenvalues (n := Module.finrank 𝕜 F) rfl
  have htr1 : RCLike.re (LinearMap.trace 𝕜 F P.toLinearMap) = ∑ i, RCLike.re ⟪e i, P (e i)⟫_𝕜 := by
    rw [LinearMap.trace_eq_sum_inner P.toLinearMap e, map_sum]; rfl
  have htr2 : RCLike.re (LinearMap.trace 𝕜 F ((T ∘L T† ∘L (1 - P)).toLinearMap)) =
      ∑ i, μ i * (1 - RCLike.re ⟪e i, P (e i)⟫_𝕜) := by
    rw [LinearMap.trace_eq_sum_inner _ e, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGram : ((T ∘L T† ∘L (1 - P)).toLinearMap) (e i) =
        (A ∘ₗ LinearMap.adjoint A) ((1 - P) (e i)) := by
      simp [A, ContinuousLinearMap.adjoint_toLinearMap]
    rw [hGram, ← hG (e i) ((1 - P) (e i)), hG.apply_eigenvectorBasis rfl i, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    congr 1
    change RCLike.re ⟪e i, (1 - P) (e i)⟫_𝕜 = 1 - RCLike.re ⟪e i, P (e i)⟫_𝕜
    simp [sub_apply, inner_sub_right]
  rw [htr1, htr2, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **Variational lower bound for truncated energy:** for every operator `P` on the codomain
satisfying `0 ≤ P` and `P ≤ 1` (equivalently `P.IsPositive` and `(1 - P).IsPositive`),
`(Λ_τ(T)).toReal ≤ τ² re(tr P) + re(tr(T T† (1 - P)))`. -/
theorem toReal_truncatedEnergy_le_variational (T : E →L[𝕜] F) (τ : ℝ≥0)
    {P : F →L[𝕜] F} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    (T.truncatedEnergy τ).toReal ≤
      (τ : ℝ) ^ 2 * RCLike.re (LinearMap.trace 𝕜 F P.toLinearMap) +
        RCLike.re (LinearMap.trace 𝕜 F ((T ∘L T† ∘L (1 - P)).toLinearMap)) := by
  rw [toReal_truncatedEnergy_eq_sum_eigenvalues T τ, variational_eq_sum_eigenbasis T τ P]
  set e := (T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvectorBasis
    (n := Module.finrank 𝕜 F) rfl
  set μ := (T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvalues (n := Module.finrank 𝕜 F) rfl
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinner : ⟪e i, e i⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
  set p := RCLike.re ⟪e i, P (e i)⟫_𝕜
  have hp0 : 0 ≤ p := (nonneg_iff_isPositive.mp hP0).re_inner_nonneg_right (e i)
  have hp1 : 0 ≤ 1 - p := by
    simpa [p, sub_apply, inner_sub_right, hinner] using (le_def.mp hP1).re_inner_nonneg_right (e i)
  calc min (μ i) ((τ : ℝ) ^ 2)
        = min (μ i) ((τ : ℝ) ^ 2) * p + min (μ i) ((τ : ℝ) ^ 2) * (1 - p) := by ring
    _ ≤ (τ : ℝ) ^ 2 * p + μ i * (1 - p) :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) hp0)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hp1)

/-- **Variational attainment by an orthogonal spectral projection:** there exists an orthogonal
projection `P` on the codomain (`IsSelfAdjoint P`, `P ∘L P = P`, `0 ≤ P`, `P ≤ 1`) attaining
`(Λ_τ(T)).toReal = τ² re(tr P) + re(tr(T T† (1 - P)))`. -/
theorem exists_projection_toReal_truncatedEnergy_eq_variational (T : E →L[𝕜] F) (τ : ℝ≥0) :
    ∃ P : F →L[𝕜] F,
      IsSelfAdjoint P ∧ P ∘L P = P ∧ 0 ≤ P ∧ P ≤ 1 ∧
        (T.truncatedEnergy τ).toReal =
          (τ : ℝ) ^ 2 * RCLike.re (LinearMap.trace 𝕜 F P.toLinearMap) +
            RCLike.re (LinearMap.trace 𝕜 F ((T ∘L T† ∘L (1 - P)).toLinearMap)) := by
  set e := (T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvectorBasis
    (n := Module.finrank 𝕜 F) rfl
  set μ := (T : E →ₗ[𝕜] F).isSymmetric_self_comp_adjoint.eigenvalues (n := Module.finrank 𝕜 F) rfl
  let U : Submodule 𝕜 F := Submodule.span 𝕜 (e '' {i | (τ : ℝ) ^ 2 < μ i})
  let P : F →L[𝕜] F := U.starProjection
  have hP0 : 0 ≤ P := by
    rw [← Submodule.starProjection_bot, Submodule.starProjection_le_starProjection_iff]
    exact bot_le
  have hP1 : P ≤ 1 := by
    rw [← Submodule.starProjection_top', Submodule.starProjection_le_starProjection_iff]
    exact le_top
  refine ⟨P, isSelfAdjoint_starProjection U, Submodule.isIdempotentElem_starProjection (K := U),
    hP0, hP1, ?_⟩
  rw [toReal_truncatedEnergy_eq_sum_eigenvalues T τ, variational_eq_sum_eigenbasis T τ P]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change min (μ i) ((τ : ℝ) ^ 2) =
    (τ : ℝ) ^ 2 * RCLike.re ⟪e i, P (e i)⟫_𝕜 + μ i * (1 - RCLike.re ⟪e i, P (e i)⟫_𝕜)
  by_cases hi : (τ : ℝ) ^ 2 < μ i
  · have hPe : P (e i) = e i :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, hi, rfl⟩)
    simp [hPe, min_eq_right hi.le]
  · have hmem_orth : e i ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨j, hj, rfl⟩; exact e.orthonormal.2 fun h ↦ hi (h ▸ hj)
    have hPe : P (e i) = 0 := LinearMap.mem_ker.mp
      (by simpa [P, Submodule.ker_starProjection] using hmem_orth)
    simp [hPe, min_eq_left (le_of_not_gt hi)]

end TruncatedEnergyVariational

end ContinuousLinearMap
