module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.BooleanFunction.SharpThreshold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transitive Families, Graph Properties, and Friedgut–Bourgain Threshold Corollaries

Under standard Lean axioms, junta rigidity, Russo's integral identity, sharp-threshold width
bounds, the $p = 1/2$
Boolean sensitivity bridge, automorphism groups, transitive set families, orbit-stabilizer
disjoint translates, independence of disjoint juntas, and graph properties on
`BooleanFunction.GraphEdge`, together with consequences under standard Lean axioms of
`BooleanFunction.friedgut_pBiased_junta` and `@[megatheorem_corollary]` consequences of
`BooleanFunction.friedgut_bourgain_sharp_threshold`.

## Main declarations

- `BooleanFunction.familyDependsOnlyOn_iff_forall_pBiasedCoordInf_eq_zero`,
  `BooleanFunction.pBiasedTotalInf_le_card_of_familyDependsOnlyOn`,
  `BooleanFunction.pBiasedTotalInf_eq_zero_iff`,
  `BooleanFunction.pBiasedMeasure_sub_eq_integral_pBiasedTotalInf`,
  `BooleanFunction.thresholdProb_sub_le_of_le_pBiasedTotalInf`,
  `BooleanFunction.thresholdProb_div_le_exp_of_le_mul_pBiasedTotalInf`,
  `BooleanFunction.familyOfBoolFun`,
  `BooleanFunction.pBiasedTotalInf_half_familyOfBoolFun_eq_avg_sensitivity`,
  `BooleanFunction.pBiasedTotalInf_half_familyOfBoolFun_le_booleanSensitivity`
- `BooleanFunction.familyAutGroup`, `BooleanFunction.pBiasedMeasure_map_perm`,
  `BooleanFunction.pBiasedCoordInf_eq_of_mem_familyAutGroup`, `BooleanFunction.IsTransitiveFamily`,
  `BooleanFunction.pBiasedCoordInf_eq_div_card_of_isTransitiveFamily`,
  `BooleanFunction.exists_mem_familyAutGroup_disjoint_map`,
  `BooleanFunction.pBiasedMeasure_inter_of_disjoint_juntas`,
  `BooleanFunction.pBiasedMeasure_symmDiff_of_disjoint_juntas`, `BooleanFunction.graphEdgePerm`,
  `BooleanFunction.IsGraphProperty`, `BooleanFunction.isTransitiveFamily_of_isGraphProperty`,
  `BooleanFunction.isGraphProperty_cliqueFamily`
- `BooleanFunction.friedgut_transitive_measure_dichotomy`,
  `BooleanFunction.friedgut_transitive_totalInf_gt`,
  `BooleanFunction.friedgut_transitive_additive_sharp_threshold`,
  `BooleanFunction.friedgut_graphProperty_totalInf_gt`,
  `BooleanFunction.friedgut_graphProperty_additive_sharp_threshold`,
  `BooleanFunction.friedgut_sharp_width_of_no_monotone_junta`,
  `BooleanFunction.friedgut_uniform_junta`, `BooleanFunction.friedgut_uniform_junta_monotone`,
  `BooleanFunction.friedgut_junta_of_booleanSensitivity`,
  `BooleanFunction.friedgut_coarse_ratio_exists_witness_of_lt`,
  `BooleanFunction.friedgut_sharp_threshold_ratio_bound_of_lt`,
  `BooleanFunction.lt_mul_pBiasedTotalInf_of_no_small_booster`,
  `BooleanFunction.friedgut_bourgain_joint_measure_lower_bound`,
  `BooleanFunction.friedgut_bourgain_graphProperty`
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### standard Lean axioms Junta Rigidity, Russo Integral, and Width Bounds -/

section JuntaRigidityAndRusso
variable {X : Type*} [Fintype X]

private lemma pBiasedCoordInf_eq_zero_of_notMem (p : ℝ) {J : Finset X} {𝒢 : Set (Finset X)}
    (h𝒢 : FamilyDependsOnlyOn J 𝒢) {x : X} (hx : x ∉ J) : pBiasedCoordInf p x 𝒢 = 0 := by
  classical
  rw [pBiasedCoordInf_def,
    show {A : Finset X | (insert x A ∈ 𝒢) ≠ (A.erase x ∈ 𝒢)} = ∅ by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ne_eq, not_not]
      exact propext (h𝒢 fun y hy ↦ by
        have hne : y ≠ x := fun hEq ↦ hx (hEq ▸ hy); simp [hne]),
    pBiasedMeasure_empty]

private lemma insert_mem_iff_of_pBiasedCoordInf_eq_zero [DecidableEq X]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {x : X} {𝒢 : Set (Finset X)}
    (hInf : pBiasedCoordInf p x 𝒢 = 0) (A : Finset X) : insert x A ∈ 𝒢 ↔ A ∈ 𝒢 := by
  by_cases hx : x ∈ A
  · rw [Finset.insert_eq_of_mem hx]
  · by_contra hDiff
    have hMem : A ∈ {B : Finset X | (insert x B ∈ 𝒢) ≠ (B.erase x ∈ 𝒢)} := by
      simpa [Set.mem_ofPred_eq, Finset.erase_eq_of_notMem hx] using hDiff
    have hPos : 0 < pBiasedCoordInf p x 𝒢 := by
      rw [pBiasedCoordInf_def]
      exact (pBiasedWeight_pos hp A).trans_le <| (pBiasedMeasure_singleton p A).symm.trans_le
        (pBiasedMeasure_mono ⟨hp.1.le, hp.2.le⟩ (Set.singleton_subset_iff.mpr hMem))
    linarith

/-- For $p \in (0, 1)$, $\mathcal{G}$ depends only on $J$ iff every $x \notin J$ has zero
$p$-biased coordinate influence. -/
theorem familyDependsOnlyOn_iff_forall_pBiasedCoordInf_eq_zero
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (J : Finset X) (𝒢 : Set (Finset X)) :
    FamilyDependsOnlyOn J 𝒢 ↔ ∀ x ∉ J, pBiasedCoordInf p x 𝒢 = 0 := by
  refine ⟨fun h𝒢 x hx ↦ pBiasedCoordInf_eq_zero_of_notMem p h𝒢 hx, fun hZero ↦ ?_⟩
  classical
  have hUnion : ∀ S : Finset X, Disjoint S J → ∀ A : Finset X, A ∪ S ∈ 𝒢 ↔ A ∈ 𝒢 := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _ A; simp
    | @insert x s _ ih =>
      intro hDisj A
      have hxJ : x ∉ J := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self x s)
      have hsJ : Disjoint s J := Finset.disjoint_left.mpr fun y hy ↦
        Finset.disjoint_left.mp hDisj (Finset.mem_insert_of_mem hy)
      rw [Finset.union_insert]
      exact (insert_mem_iff_of_pBiasedCoordInf_eq_zero hp (hZero x hxJ) (A ∪ s)).trans (ih hsJ A)
  rw [familyDependsOnlyOn_iff_inter]; intro A
  have hEq : (A ∩ J) ∪ (A \ J) = A := by ext x; by_cases hx : x ∈ J <;> simp
  simpa [hEq] using hUnion (A \ J) Finset.sdiff_disjoint (A ∩ J)

/-- Every $J$-junta has $p$-biased total influence at most $|J|$ for all $p \in [0, 1]$. -/
theorem pBiasedTotalInf_le_card_of_familyDependsOnlyOn
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {J : Finset X} {𝒢 : Set (Finset X)}
    (h𝒢 : FamilyDependsOnlyOn J 𝒢) : pBiasedTotalInf p 𝒢 ≤ (J.card : ℝ) := by
  classical
  rw [pBiasedTotalInf_def]
  calc ∑ x : X, pBiasedCoordInf p x 𝒢
      ≤ ∑ x : X, if x ∈ J then (1 : ℝ) else 0 := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ J
        · simp only [hx, ↓reduceIte]; exact pBiasedCoordInf_le_one hp x 𝒢
        · simp only [hx, ↓reduceIte, pBiasedCoordInf_eq_zero_of_notMem p h𝒢 hx, le_rfl]
    _ = (J.card : ℝ) := by simp

/-- For $p \in (0, 1)$, $I_p(\mathcal{F}) = 0$ iff $\mathcal{F} = \emptyset$ or
$\mathcal{F} = \mathrm{Set.univ}$. -/
theorem pBiasedTotalInf_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ℱ : Set (Finset X)) :
    pBiasedTotalInf p ℱ = 0 ↔ ℱ = ∅ ∨ ℱ = Set.univ := by
  rw [pBiasedTotalInf_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ pBiasedCoordInf_nonneg ⟨hp.1.le, hp.2.le⟩ x ℱ),
    show (∀ x ∈ (Finset.univ : Finset X), pBiasedCoordInf p x ℱ = 0) ↔
        FamilyDependsOnlyOn (∅ : Finset X) ℱ by
      rw [familyDependsOnlyOn_iff_forall_pBiasedCoordInf_eq_zero hp ∅ ℱ]; simp]
  refine ⟨fun hDep ↦ ?_, fun hC ↦ ?_⟩
  · by_cases hE : (∅ : Finset X) ∈ ℱ
    · exact Or.inr (Set.eq_univ_of_forall fun A ↦ (hDep (A := A) (B := ∅) (by simp)).mpr hE)
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun A hA ↦
        hE ((hDep (A := A) (B := ∅) (by simp)).mp hA))
  · rcases hC with rfl | rfl
    · exact familyDependsOnlyOn_empty ∅
    · exact familyDependsOnlyOn_univ ∅

/-- Continuity of the $p$-biased total influence $p \mapsto I_p(\mathcal{F})$ on $\mathbb{R}$. -/
lemma continuous_pBiasedTotalInf (ℱ : Set (Finset X)) :
    Continuous (fun p ↦ pBiasedTotalInf p ℱ) := by
  classical
  rw [show (fun p ↦ pBiasedTotalInf p ℱ) = fun p ↦ ∑ x : X, pBiasedCoordInf p x ℱ from
    funext fun p ↦ pBiasedTotalInf_def p ℱ]
  refine continuous_finsetSum Finset.univ fun x _ ↦ ?_
  rw [show (fun p ↦ pBiasedCoordInf p x ℱ) =
      fun p ↦ pBiasedMeasure p {A : Finset X | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)} from
    funext fun p ↦ pBiasedCoordInf_def p x ℱ]
  exact continuous_pBiasedMeasure _

/-- **Integral form of Russo's formula**: for every upper set $\mathcal{F}$ and $a, b \in
\mathbb{R}$, $\mu_b(\mathcal{F}) - \mu_a(\mathcal{F}) = \int_a^b I_p(\mathcal{F})\,dp$. -/
theorem pBiasedMeasure_sub_eq_integral_pBiasedTotalInf {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    (a b : ℝ) : pBiasedMeasure b ℱ - pBiasedMeasure a ℱ = ∫ p in a..b, pBiasedTotalInf p ℱ :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hasDerivAt_pBiasedMeasure hℱ p)
    ((continuous_pBiasedTotalInf ℱ).intervalIntegrable a b)).symm

/-- **Additive threshold-width upper bound**: a uniform lower bound $I_p(\mathcal{F}) \ge M > 0$ on
$(p_{\alpha_1}(\mathcal{F}), p_{\alpha_2}(\mathcal{F}))$ implies
$p_{\alpha_2}(\mathcal{F}) - p_{\alpha_1}(\mathcal{F}) \le (\alpha_2 - \alpha_1) / M$. -/
theorem thresholdProb_sub_le_of_le_pBiasedTotalInf {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) {α₁ α₂ M : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hα₂ : α₂ < 1) (hM : 0 < M)
    (hInf : ∀ p ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ),
      M ≤ pBiasedTotalInf p ℱ) :
    thresholdProb α₂ ℱ - thresholdProb α₁ ℱ ≤ (α₂ - α₁) / M := by
  obtain ⟨p, hpIoo, _, _, _, hSlope⟩ := exists_pBiasedTotalInf_eq_slope hℱ hα₁ hα hα₂
  rw [le_div_iff₀ hM, mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr (hpIoo.1.trans hpIoo.2))).mp (hSlope ▸ hInf p hpIoo)

/-- **Multiplicative threshold-width upper bound**: a uniform lower bound
$p \cdot I_p(\mathcal{F}) \ge M > 0$ on $(p_{\alpha_1}(\mathcal{F}), p_{\alpha_2}(\mathcal{F}))$
implies $p_{\alpha_2}(\mathcal{F}) / p_{\alpha_1}(\mathcal{F}) \le
\exp((\alpha_2 - \alpha_1) / M)$. -/
theorem thresholdProb_div_le_exp_of_le_mul_pBiasedTotalInf {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) {α₁ α₂ M : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hα₂ : α₂ < 1) (hM : 0 < M)
    (hInf : ∀ p ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ),
      M ≤ p * pBiasedTotalInf p ℱ) :
    thresholdProb α₂ ℱ / thresholdProb α₁ ℱ ≤ Real.exp ((α₂ - α₁) / M) := by
  obtain ⟨p, hpIoo, _, _, _, hSlope⟩ := exists_mul_pBiasedTotalInf_eq_log_slope hℱ hα₁ hα hα₂
  have hRatioGt : 1 < thresholdProb α₂ ℱ / thresholdProb α₁ ℱ :=
    (one_lt_div (thresholdProb_mem_Ioo hℱ ⟨hα₁, hα.trans hα₂⟩).1).mpr (hpIoo.1.trans hpIoo.2)
  have hLogLe : Real.log (thresholdProb α₂ ℱ / thresholdProb α₁ ℱ) ≤ (α₂ - α₁) / M := by
    rw [le_div_iff₀ hM, mul_comm]
    exact (le_div_iff₀ (Real.log_pos hRatioGt)).mp (hSlope ▸ hInf p hpIoo)
  simpa [Real.exp_log (zero_lt_one.trans hRatioGt)] using Real.exp_le_exp.mpr hLogLe
end JuntaRigidityAndRusso

/-! ### standard Lean axioms Sensitivity Bridge at $p = 1/2$ -/

section SensitivityBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set family associated with a Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$
via the indicator map $A \mapsto (i \mapsto \mathrm{decide}(i \in A))$. -/
def familyOfBoolFun (f : (ι → Bool) → Bool) : Set (Finset ι) :=
  {A | f ((boolSupportOrderIso ι).symm A) = true}

/-- Definitional unfolding of `BooleanFunction.familyOfBoolFun`. -/
lemma familyOfBoolFun_def (f : (ι → Bool) → Bool) :
    familyOfBoolFun f = {A | f (fun i ↦ decide (i ∈ A)) = true} := rfl

/-- Membership characterization for `BooleanFunction.familyOfBoolFun`. -/
@[simp, grind =] lemma mem_familyOfBoolFun_iff {f : (ι → Bool) → Bool} {A : Finset ι} :
    A ∈ familyOfBoolFun f ↔ f (fun i ↦ decide (i ∈ A)) = true := Iff.rfl

private lemma boolSupport_flipCoord_eq_insert {i : ι} {z : ι → Bool} (hzi : z i = false) :
    boolSupport (flipCoord i z) = insert i (boolSupport z) := by
  ext j; simp only [mem_boolSupport_iff, flipCoord_apply, Finset.mem_insert]
  by_cases hij : j = i <;> simp [hij, hzi]

private lemma boolSupport_flipCoord_eq_erase {i : ι} {z : ι → Bool} (hzi : z i = true) :
    boolSupport (flipCoord i z) = (boolSupport z).erase i := by
  ext j; simp only [mem_boolSupport_iff, flipCoord_apply, Finset.mem_erase]
  by_cases hij : j = i <;> simp [hij, hzi]

/-- **Average-sensitivity bridge at $p = 1/2$**: the uniform total influence of
`BooleanFunction.familyOfBoolFun` equals $2^{-|\iota|} \sum_{z : \iota \to \mathrm{Bool}}
s(f, z)$. -/
theorem pBiasedTotalInf_half_familyOfBoolFun_eq_avg_sensitivity (f : (ι → Bool) → Bool) :
    pBiasedTotalInf (1 / 2 : ℝ) (familyOfBoolFun f) =
      (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ z : ι → Bool, (pointwiseSensitivity f z : ℝ) := by
  classical
  have hCoord : ∀ i : ι, pBiasedCoordInf (1 / 2 : ℝ) i (familyOfBoolFun f) =
      (2 : ℝ)⁻¹ ^ Fintype.card ι *
        ∑ z : ι → Bool, if i ∈ sensitiveCoords f z then (1 : ℝ) else 0 := fun i ↦ by
    rw [pBiasedCoordInf_def, pBiasedMeasure_half, div_eq_inv_mul, ← inv_pow,
      Finset.card_filter, Nat.cast_sum]
    congr 1; refine Fintype.sum_equiv (boolSupportOrderIso ι).symm.toEquiv _ _ fun A ↦ ?_
    set z : ι → Bool := (boolSupportOrderIso ι).symm A
    have hA : A = boolSupport z := ((boolSupportOrderIso ι).apply_symm_apply A).symm
    have hPivot : ((insert i A ∈ familyOfBoolFun f) ≠ (A.erase i ∈ familyOfBoolFun f)) ↔
        i ∈ sensitiveCoords f z := by
      rw [hA, mem_sensitiveCoords_iff]
      cases hzi : z i
      · rw [← boolSupport_flipCoord_eq_insert hzi,
          Finset.erase_eq_of_notMem (show i ∉ boolSupport z by simp [hzi])]
        simp only [familyOfBoolFun, Set.mem_ofPred_eq, ← boolSupportOrderIso_apply,
          OrderIso.symm_apply_apply, ne_eq, eq_iff_iff]
        cases f (flipCoord i z) <;> cases f z <;> decide
      · rw [Finset.insert_eq_of_mem (show i ∈ boolSupport z by simp [hzi]),
          ← boolSupport_flipCoord_eq_erase hzi]
        simp only [familyOfBoolFun, Set.mem_ofPred_eq, ← boolSupportOrderIso_apply,
          OrderIso.symm_apply_apply, ne_eq, eq_iff_iff]
        cases f z <;> cases f (flipCoord i z) <;> decide
    change ((if (insert i A ∈ familyOfBoolFun f) ≠ (A.erase i ∈ familyOfBoolFun f)
        then (1 : ℕ) else 0 : ℕ) : ℝ) = if i ∈ sensitiveCoords f z then (1 : ℝ) else 0
    split_ifs with h1 h2 h2
    · exact Nat.cast_one
    · exact absurd (hPivot.mp h1) h2
    · exact absurd (hPivot.mpr h2) h1
    · exact Nat.cast_zero
  rw [pBiasedTotalInf_def]
  calc ∑ i : ι, pBiasedCoordInf (1 / 2 : ℝ) i (familyOfBoolFun f)
      = (2 : ℝ)⁻¹ ^ Fintype.card ι *
          ∑ i : ι, ∑ z : ι → Bool, if i ∈ sensitiveCoords f z then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hCoord i
    _ = (2 : ℝ)⁻¹ ^ Fintype.card ι *
          ∑ z : ι → Bool, ∑ i : ι, if i ∈ sensitiveCoords f z then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
    _ = (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ z : ι → Bool, (pointwiseSensitivity f z : ℝ) := by
        congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          pointwiseSensitivity_def]

/-- The uniform total influence of `BooleanFunction.familyOfBoolFun` is bounded above by the global
Boolean sensitivity `BooleanFunction.booleanSensitivity`. -/
theorem pBiasedTotalInf_half_familyOfBoolFun_le_booleanSensitivity (f : (ι → Bool) → Bool) :
    pBiasedTotalInf (1 / 2 : ℝ) (familyOfBoolFun f) ≤ (booleanSensitivity f : ℝ) := by
  rw [pBiasedTotalInf_half_familyOfBoolFun_eq_avg_sensitivity]
  have hSum : ∑ z : ι → Bool, (pointwiseSensitivity f z : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι * (booleanSensitivity f : ℝ) := by
    calc ∑ z : ι → Bool, (pointwiseSensitivity f z : ℝ)
        ≤ ∑ _z : ι → Bool, (booleanSensitivity f : ℝ) := Finset.sum_le_sum fun z _ ↦
          Nat.cast_le.mpr (pointwiseSensitivity_le_booleanSensitivity f z)
      _ = (2 : ℝ) ^ Fintype.card ι * (booleanSensitivity f : ℝ) := by simp
  calc (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ z : ι → Bool, (pointwiseSensitivity f z : ℝ)
      ≤ (2 : ℝ)⁻¹ ^ Fintype.card ι * ((2 : ℝ) ^ Fintype.card ι * (booleanSensitivity f : ℝ)) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = ((2 : ℝ)⁻¹ * 2) ^ Fintype.card ι * (booleanSensitivity f : ℝ) := by
        rw [← mul_assoc, ← mul_pow]
    _ = (booleanSensitivity f : ℝ) := by norm_num
end SensitivityBridge

/-! ### standard Lean axioms Automorphism Group, Transitive Families, and Disjoint Juntas -/

section AutomorphismAndTransitivity

/-- Automorphism subgroup of a set family $\mathcal{F} \subseteq \mathcal{P}(X)$. -/
def familyAutGroup {X : Type*} (ℱ : Set (Finset X)) : Subgroup (Equiv.Perm X) where
  carrier := {σ | ∀ A : Finset X, A.map σ.toEmbedding ∈ ℱ ↔ A ∈ ℱ}
  mul_mem' {σ τ} hσ hτ A := by
    rw [show A.map (σ * τ).toEmbedding = (A.map τ.toEmbedding).map σ.toEmbedding by
      rw [Finset.map_map]; rfl]
    exact (hσ _).trans (hτ A)
  one_mem' A := by
    rw [show A.map (1 : Equiv.Perm X).toEmbedding = A by ext x; simp [Equiv.Perm.one_def]]
  inv_mem' {σ} hσ A := by
    have h := hσ (A.map σ⁻¹.toEmbedding)
    rw [Finset.map_map,
      show σ⁻¹.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl X from
        Function.Embedding.ext fun x ↦ by simp, Finset.map_refl] at h
    exact h.symm

/-- Carrier characterization of `BooleanFunction.familyAutGroup`. -/
lemma familyAutGroup_def {X : Type*} (ℱ : Set (Finset X)) :
    (familyAutGroup ℱ : Set (Equiv.Perm X)) =
      {σ | ∀ A : Finset X, A.map σ.toEmbedding ∈ ℱ ↔ A ∈ ℱ} := rfl

/-- Membership characterization for `BooleanFunction.familyAutGroup`. -/
@[simp, grind =] lemma mem_familyAutGroup_iff {X : Type*} {ℱ : Set (Finset X)} {σ : Equiv.Perm X} :
    σ ∈ familyAutGroup ℱ ↔ ∀ A : Finset X, A.map σ.toEmbedding ∈ ℱ ↔ A ∈ ℱ := Iff.rfl

/-- Permutation invariance of the $p$-biased product measure $\mu_p$. -/
theorem pBiasedMeasure_map_perm {X : Type*} [Fintype X] (p : ℝ) (σ : Equiv.Perm X)
    (ℱ : Set (Finset X)) :
    pBiasedMeasure p {A : Finset X | A.map σ.toEmbedding ∈ ℱ} = pBiasedMeasure p ℱ := by
  classical
  let e : Finset X ≃ Finset X :=
    ⟨fun A ↦ A.map σ.toEmbedding, fun A ↦ A.map σ⁻¹.toEmbedding,
     fun A ↦ by ext x; simp [Equiv.Perm.inv_def], fun A ↦ by ext x; simp [Equiv.Perm.inv_def]⟩
  rw [pBiasedMeasure_def, pBiasedMeasure_def]
  exact Fintype.sum_equiv e _ _ fun A ↦ by simp [e, pBiasedWeight_def]

/-- Coordinate influence is constant along orbits of `BooleanFunction.familyAutGroup`. -/
theorem pBiasedCoordInf_eq_of_mem_familyAutGroup {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} {σ : Equiv.Perm X} (hσ : σ ∈ familyAutGroup ℱ) (p : ℝ) (x : X) :
    pBiasedCoordInf p (σ x) ℱ = pBiasedCoordInf p x ℱ := by
  classical
  rw [pBiasedCoordInf_def, ← pBiasedMeasure_map_perm p σ, pBiasedCoordInf_def]; congr 1; ext A
  have hIns : insert (σ x) (A.map σ.toEmbedding) = (insert x A).map σ.toEmbedding := by
    ext y; simp only [Finset.mem_insert, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro (rfl | ⟨a, ha, rfl⟩); exacts [⟨x, Or.inl rfl, rfl⟩, ⟨a, Or.inr ha, rfl⟩],
      by rintro ⟨a, rfl | ha, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨a, ha, rfl⟩]⟩
  have hEr : (A.map σ.toEmbedding).erase (σ x) = (A.erase x).map σ.toEmbedding := by
    ext y; simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun hEq ↦ hne (congrArg σ hEq), ha⟩, rfl⟩,
      by rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun hEq ↦ hne (σ.injective hEq), a, ha, rfl⟩⟩
  simp only [Set.mem_ofPred_eq, hIns, hEr, hσ (insert x A), hσ (A.erase x)]

/-- Conditioned $p$-biased measure is invariant under `BooleanFunction.familyAutGroup`. -/
lemma pBiasedCondMeasure_map_of_mem_familyAutGroup {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} {σ : Equiv.Perm X} (hσ : σ ∈ familyAutGroup ℱ) (p : ℝ) (B : Finset X) :
    pBiasedCondMeasure p ℱ (B.map σ.toEmbedding) = pBiasedCondMeasure p ℱ B := by
  classical
  rw [pBiasedCondMeasure_def, ← pBiasedMeasure_map_perm p σ, pBiasedCondMeasure_def]
  congr 1; ext A; simp only [Set.mem_ofPred_eq, ← Finset.map_union, hσ (A ∪ B)]

/-- A set family $\mathcal{F} \subseteq \mathcal{P}(X)$ is *transitive* if its automorphism group
acts transitively on $X$. -/
def IsTransitiveFamily {X : Type*} (ℱ : Set (Finset X)) : Prop :=
  ∀ x y : X, ∃ σ ∈ familyAutGroup ℱ, σ x = y

/-- Definitional characterization of `BooleanFunction.IsTransitiveFamily`. -/
lemma isTransitiveFamily_def {X : Type*} (ℱ : Set (Finset X)) :
    IsTransitiveFamily ℱ ↔ ∀ x y : X, ∃ σ ∈ familyAutGroup ℱ, σ x = y := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsTransitiveFamily`. -/
@[simp, grind =] lemma isTransitiveFamily_iff {X : Type*} (ℱ : Set (Finset X)) :
    IsTransitiveFamily ℱ ↔ ∀ x y : X, ∃ σ ∈ familyAutGroup ℱ, σ x = y := Iff.rfl

/-- Positive non-vacuity witness on `Fin 2`: a nontrivial transitive upper set. -/
lemma exists_isTransitiveFamily_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧ IsTransitiveFamily ℱ := by
  refine ⟨principalUpper (Finset.univ : Finset (Fin 2)),
    isNontrivialUpperSet_principalUpper Finset.univ_nonempty, fun x y ↦
      ⟨Equiv.swap x y, fun A ↦ ?_, Equiv.swap_apply_left x y⟩⟩
  simp only [mem_principalUpper_iff, Finset.univ_subset_iff]
  exact ⟨fun h ↦ Finset.eq_univ_of_card A (by simpa [Finset.card_map] using congrArg Finset.card h),
    fun h ↦ by rw [h]; exact Finset.eq_univ_of_card _ (by simp)⟩

/-- Negative separation witness on `Fin 2`: a nontrivial upper set that is not transitive. -/
lemma exists_not_isTransitiveFamily_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsNontrivialUpperSet ℱ ∧ ¬ IsTransitiveFamily ℱ := by
  refine ⟨principalUpper ({(0 : Fin 2)} : Finset (Fin 2)),
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0), fun hTrans ↦ ?_⟩
  obtain ⟨σ, hσ, hσ0⟩ := hTrans 0 1
  have hMem := (hσ {(0 : Fin 2)}).mpr (mem_principalUpper_iff.mpr subset_rfl)
  simp only [mem_principalUpper_iff, Finset.map_singleton, Equiv.coe_toEmbedding, hσ0,
    Finset.singleton_subset_iff, Finset.mem_singleton] at hMem
  exact absurd hMem (by decide)

/-- Every coordinate of a transitive family has equal $p$-biased influence
$I_p(\mathcal{F}) / |X|$. -/
theorem pBiasedCoordInf_eq_div_card_of_isTransitiveFamily {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hTrans : IsTransitiveFamily ℱ) (p : ℝ) (x : X) :
    pBiasedCoordInf p x ℱ = pBiasedTotalInf p ℱ / (Fintype.card X : ℝ) := by
  have hAll : ∀ y : X, pBiasedCoordInf p y ℱ = pBiasedCoordInf p x ℱ := fun y ↦ by
    obtain ⟨σ, hσ, rfl⟩ := hTrans x y; exact pBiasedCoordInf_eq_of_mem_familyAutGroup hσ p x
  have hTot : pBiasedTotalInf p ℱ = (Fintype.card X : ℝ) * pBiasedCoordInf p x ℱ := by
    rw [pBiasedTotalInf_def, Finset.sum_congr rfl (fun y _ ↦ hAll y), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hTot, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)).ne']

/-- **Orbit-stabilizer disjoint-translate lemma**: if $\mathcal{F}$ is transitive on $X$ and
$|J|^2 < |X|$, then some $\sigma \in \mathrm{Aut}(\mathcal{F})$ maps $J$ disjointly from $J$. -/
theorem exists_mem_familyAutGroup_disjoint_map {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hTrans : IsTransitiveFamily ℱ) {J : Finset X}
    (hCard : J.card ^ 2 < Fintype.card X) :
    ∃ σ ∈ familyAutGroup ℱ, Disjoint J (J.map σ.toEmbedding) := by
  classical
  let G := familyAutGroup ℱ
  let fiber : X → X → Finset G := fun x y ↦ Finset.univ.filter (fun σ : G ↦ σ.val x = y)
  have hFiberCard : ∀ x y : X, (fiber x y).card * Fintype.card X = Fintype.card G := fun x y ↦ by
    have hEq : ∀ y' : X, (fiber x y').card = (fiber x y).card := fun y' ↦ by
      obtain ⟨τ, hτ, hτy⟩ := hTrans y' y
      refine Finset.card_bij (fun σ _ ↦ ⟨τ, hτ⟩ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
      · intro σ hσ; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        change τ (σ.val x) = y; rw [hσ, hτy]
      · intro σ hσ; refine ⟨⟨τ, hτ⟩⁻¹ * σ, ?_, by simp⟩
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        change τ⁻¹ (σ.val x) = y'; rw [hσ, ← hτy]; exact τ.symm_apply_apply y'
    have hPart : (Finset.univ : Finset G) = Finset.univ.biUnion (fun y' : X ↦ fiber x y') := by
      ext σ; simp [fiber]
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset X) : Set X) (fun y' ↦ fiber x y') :=
      fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.symm.trans h₂)
    calc (fiber x y).card * Fintype.card X
        = ∑ y' : X, (fiber x y').card := by
          rw [Finset.sum_congr rfl fun y' _ ↦ hEq y', Finset.sum_const, Finset.card_univ,
            smul_eq_mul, mul_comm]
      _ = Fintype.card G := by rw [← Finset.card_biUnion hDisj, ← hPart, Finset.card_univ]
  let bad : Finset G := Finset.univ.filter (fun σ : G ↦ ¬ Disjoint J (J.map σ.val.toEmbedding))
  have hSub : bad ⊆ (J ×ˢ J).biUnion (fun q ↦ fiber q.1 q.2) := fun σ hσ ↦ by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff,
      Finset.mem_map, Equiv.coe_toEmbedding] at hσ
    obtain ⟨y, hyJ, x, hxJ, hxy⟩ := hσ
    exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxJ, hyJ⟩, by simp [fiber, hxy]⟩
  have hBadMul : bad.card * Fintype.card X ≤ J.card ^ 2 * Fintype.card G := by
    calc bad.card * Fintype.card X
        ≤ (∑ q ∈ J ×ˢ J, (fiber q.1 q.2).card) * Fintype.card X :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hSub).trans Finset.card_biUnion_le)
      _ = ∑ q ∈ J ×ˢ J, Fintype.card G := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ hFiberCard q.1 q.2
      _ = J.card ^ 2 * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_product, sq, smul_eq_mul]
  have hBadLt : bad.card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right
      ((hBadMul.trans_lt (Nat.mul_lt_mul_of_pos_right hCard
        (Fintype.card_pos_iff.mpr ⟨1⟩))).trans_eq (mul_comm _ _))
  obtain ⟨σ, hσNot⟩ : ∃ σ : G, σ ∉ bad := by
    by_contra hAll; push Not at hAll; exact (Finset.eq_univ_iff_forall.mpr hAll ▸ hBadLt).false
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hσNot
  exact ⟨σ.val, σ.property, hσNot⟩

section DisjointJuntas
variable {X : Type*}
private def localCoordWeight [DecidableEq X] (p : ℝ) (S A : Finset X) : ℝ :=
  ∏ x ∈ S, if x ∈ A then p else 1 - p

private lemma localCoordWeight_congr_inter [DecidableEq X] {p : ℝ} {S A B : Finset X}
    (h : A ∩ S = B ∩ S) : localCoordWeight p S A = localCoordWeight p S B :=
  Finset.prod_congr rfl fun x hx ↦ by
    simp [show x ∈ A ↔ x ∈ B by simpa [Finset.mem_inter, hx] using Finset.ext_iff.mp h x]

private lemma union_inter_of_disjoint [DecidableEq X] {S₁ S₂ A₁ A₂ : Finset X}
    (hDisj : Disjoint S₁ S₂) (h1 : A₁ ⊆ S₁) (h2 : A₂ ⊆ S₂) :
    (A₁ ∪ A₂) ∩ S₁ = A₁ ∧ (A₁ ∪ A₂) ∩ S₂ = A₂ := by
  constructor <;> ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
  · exact ⟨fun ⟨hx, hx1⟩ ↦ hx.resolve_right fun h ↦ Finset.disjoint_left.mp hDisj hx1 (h2 h),
      fun hx ↦ ⟨Or.inl hx, h1 hx⟩⟩
  · exact ⟨fun ⟨hx, hx2⟩ ↦ hx.resolve_left fun h ↦ Finset.disjoint_left.mp hDisj (h1 h) hx2,
      fun hx ↦ ⟨Or.inr hx, h2 hx⟩⟩

private lemma localCoordWeight_union_disjoint [DecidableEq X] (p : ℝ) {S₁ S₂ A₁ A₂ : Finset X}
    (hDisj : Disjoint S₁ S₂) (h1 : A₁ ⊆ S₁) (h2 : A₂ ⊆ S₂) :
    localCoordWeight p (S₁ ∪ S₂) (A₁ ∪ A₂) =
      localCoordWeight p S₁ A₁ * localCoordWeight p S₂ A₂ := by
  have hU := union_inter_of_disjoint hDisj h1 h2
  rw [show localCoordWeight p (S₁ ∪ S₂) (A₁ ∪ A₂) =
        localCoordWeight p S₁ (A₁ ∪ A₂) * localCoordWeight p S₂ (A₁ ∪ A₂) by
      simp only [localCoordWeight]; exact Finset.prod_union hDisj,
    localCoordWeight_congr_inter (S := S₁) (hU.1.trans (Finset.inter_eq_left.mpr h1).symm),
    localCoordWeight_congr_inter (S := S₂) (hU.2.trans (Finset.inter_eq_left.mpr h2).symm)]

private lemma sum_union_powerset [DecidableEq X] {S₁ S₂ : Finset X} (hDisj : Disjoint S₁ S₂)
    (g : Finset X → ℝ) :
    ∑ A ∈ (S₁ ∪ S₂).powerset, g A = ∑ A₁ ∈ S₁.powerset, ∑ A₂ ∈ S₂.powerset, g (A₁ ∪ A₂) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_nbij (fun q ↦ q.1 ∪ q.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq; simp only [Finset.mem_product, Finset.mem_powerset] at hq ⊢
    exact Finset.union_subset_union hq.1 hq.2
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hq₁ hq₂
    have hA := union_inter_of_disjoint hDisj hq₁.1 hq₁.2
    have hB := union_inter_of_disjoint hDisj hq₂.1 hq₂.2
    ext x
    · have h := congrArg (· ∩ S₁) hEq; rw [hA.1, hB.1] at h; exact Finset.ext_iff.mp h x
    · have h := congrArg (· ∩ S₂) hEq; rw [hA.2, hB.2] at h; exact Finset.ext_iff.mp h x
  · intro A hA; simp only [Finset.mem_coe, Finset.mem_powerset] at hA
    refine ⟨(A ∩ S₁, A ∩ S₂), by simp, ?_⟩
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun h ↦ by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx,
      fun hx ↦ (Finset.mem_union.mp (hA hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

private lemma sum_localCoordWeight_powerset [DecidableEq X] (p : ℝ) (S : Finset X) :
    ∑ A ∈ S.powerset, localCoordWeight p S A = 1 := by
  have h := Finset.prod_add (fun _ : X ↦ p) (fun _ : X ↦ 1 - p) S
  rw [show (∏ _x ∈ S, (p + (1 - p))) = 1 by simp] at h; rw [h]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAS := Finset.mem_powerset.mp hA
  rw [localCoordWeight, Finset.prod_ite,
    show S.filter (· ∈ A) = A by ext x; simpa using fun hx ↦ hAS hx,
    show S.filter (· ∉ A) = S \ A by ext x; simp]

variable [Fintype X]
private lemma localCoordWeight_univ_eq_pBiasedWeight [DecidableEq X] (p : ℝ) (A : Finset X) :
    localCoordWeight p Finset.univ A = pBiasedWeight p A := by
  rw [localCoordWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show (Finset.univ : Finset X).filter (· ∈ A) = A by ext x; simp,
    show (Finset.univ : Finset X).filter (· ∉ A) = Finset.univ \ A by ext x; simp,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, pBiasedWeight_def]

private lemma pBiasedMeasure_eq_sum_junta [DecidableEq X] (p : ℝ) {J : Finset X}
    {𝒢 : Set (Finset X)} [DecidablePred (· ∈ 𝒢)] (h𝒢 : FamilyDependsOnlyOn J 𝒢) :
    pBiasedMeasure p 𝒢 = ∑ A₁ ∈ J.powerset, if A₁ ∈ 𝒢 then localCoordWeight p J A₁ else 0 := by
  rw [pBiasedMeasure_def, ← Finset.powerset_univ, ← Finset.union_compl J,
    sum_union_powerset disjoint_compl_right]
  have hInner : ∀ A₁ ∈ J.powerset,
      (∑ A₂ ∈ Jᶜ.powerset, if A₁ ∪ A₂ ∈ 𝒢 then pBiasedWeight p (A₁ ∪ A₂) else 0) =
      (if A₁ ∈ 𝒢 then localCoordWeight p J A₁ else 0) *
        ∑ A₂ ∈ Jᶜ.powerset, localCoordWeight p Jᶜ A₂ := fun A₁ hA₁ ↦ by
    have hSub1 := Finset.mem_powerset.mp hA₁; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
    have hSub2 := Finset.mem_powerset.mp hA₂
    have hMem : A₁ ∪ A₂ ∈ 𝒢 ↔ A₁ ∈ 𝒢 := h𝒢 fun x hxJ ↦ by
      simp [show x ∉ A₂ from fun h ↦ (Finset.mem_compl.mp (hSub2 h)) hxJ]
    have hW : pBiasedWeight p (A₁ ∪ A₂) = localCoordWeight p J A₁ * localCoordWeight p Jᶜ A₂ := by
      rw [← localCoordWeight_univ_eq_pBiasedWeight, ← Finset.union_compl J]
      exact localCoordWeight_union_disjoint p disjoint_compl_right hSub1 hSub2
    by_cases hG : A₁ ∈ 𝒢 <;> simp [hMem, hG, hW]
  rw [Finset.sum_congr rfl hInner, ← Finset.sum_mul, sum_localCoordWeight_powerset, mul_one]

/-- **Independence of disjoint juntas under $\mu_p$**: if $\mathcal{G}_1$ and $\mathcal{G}_2$
depend only on disjoint coordinate sets $J_1, J_2 \subseteq X$, then
$\mu_p(\mathcal{G}_1 \cap \mathcal{G}_2) = \mu_p(\mathcal{G}_1)\,\mu_p(\mathcal{G}_2)$. -/
theorem pBiasedMeasure_inter_of_disjoint_juntas (p : ℝ) {J₁ J₂ : Finset X}
    (hDisj : Disjoint J₁ J₂) {𝒢₁ 𝒢₂ : Set (Finset X)}
    (h₁ : FamilyDependsOnlyOn J₁ 𝒢₁) (h₂ : FamilyDependsOnlyOn J₂ 𝒢₂) :
    pBiasedMeasure p (𝒢₁ ∩ 𝒢₂) = pBiasedMeasure p 𝒢₁ * pBiasedMeasure p 𝒢₂ := by
  classical
  have hUnion : FamilyDependsOnlyOn (J₁ ∪ J₂) (𝒢₁ ∩ 𝒢₂) := fun A B hEq ↦ by
    simp only [Set.mem_inter_iff, h₁ fun x hx ↦ hEq x (Finset.mem_union_left J₂ hx),
      h₂ fun x hx ↦ hEq x (Finset.mem_union_right J₁ hx)]
  rw [pBiasedMeasure_eq_sum_junta p hUnion, pBiasedMeasure_eq_sum_junta p h₁,
    pBiasedMeasure_eq_sum_junta p h₂, sum_union_powerset hDisj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun A₁ hA₁ ↦ Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
  have hSub1 := Finset.mem_powerset.mp hA₁; have hSub2 := Finset.mem_powerset.mp hA₂
  have hM1 : A₁ ∪ A₂ ∈ 𝒢₁ ↔ A₁ ∈ 𝒢₁ := h₁ fun x hx1 ↦ by
    simp [show x ∉ A₂ from fun h ↦ Finset.disjoint_left.mp hDisj hx1 (hSub2 h)]
  have hM2 : A₁ ∪ A₂ ∈ 𝒢₂ ↔ A₂ ∈ 𝒢₂ := h₂ fun x hx2 ↦ by
    simp [show x ∉ A₁ from fun h ↦ Finset.disjoint_left.mp hDisj (hSub1 h) hx2]
  have hW := localCoordWeight_union_disjoint p hDisj hSub1 hSub2
  by_cases hG1 : A₁ ∈ 𝒢₁ <;> by_cases hG2 : A₂ ∈ 𝒢₂ <;> simp [hM1, hM2, hG1, hG2, hW]

/-- Symmetric-difference measure identity:
$\mu_p(\mathcal{G}_1 \triangle \mathcal{G}_2) =
\mu_p(\mathcal{G}_1) + \mu_p(\mathcal{G}_2) - 2\,\mu_p(\mathcal{G}_1 \cap \mathcal{G}_2)$. -/
lemma pBiasedMeasure_symmDiff_eq (p : ℝ) (𝒢₁ 𝒢₂ : Set (Finset X)) :
    pBiasedMeasure p (symmDiff 𝒢₁ 𝒢₂) =
      pBiasedMeasure p 𝒢₁ + pBiasedMeasure p 𝒢₂ - 2 * pBiasedMeasure p (𝒢₁ ∩ 𝒢₂) := by
  classical
  have hAdd : pBiasedMeasure p (symmDiff 𝒢₁ 𝒢₂) + 2 * pBiasedMeasure p (𝒢₁ ∩ 𝒢₂) =
      pBiasedMeasure p 𝒢₁ + pBiasedMeasure p 𝒢₂ := by
    simp only [pBiasedMeasure_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases h1 : A ∈ 𝒢₁ <;> by_cases h2 : A ∈ 𝒢₂ <;> simp [Set.mem_symmDiff, h1, h2]
    ring
  linarith

/-- Symmetric-difference measure of independent disjoint juntas:
$\mu_p(\mathcal{G}_1 \triangle \mathcal{G}_2) =
\mu_p(\mathcal{G}_1) + \mu_p(\mathcal{G}_2) - 2\,\mu_p(\mathcal{G}_1)\,\mu_p(\mathcal{G}_2)$. -/
theorem pBiasedMeasure_symmDiff_of_disjoint_juntas (p : ℝ) {J₁ J₂ : Finset X}
    (hDisj : Disjoint J₁ J₂) {𝒢₁ 𝒢₂ : Set (Finset X)}
    (h₁ : FamilyDependsOnlyOn J₁ 𝒢₁) (h₂ : FamilyDependsOnlyOn J₂ 𝒢₂) :
    pBiasedMeasure p (symmDiff 𝒢₁ 𝒢₂) =
      pBiasedMeasure p 𝒢₁ + pBiasedMeasure p 𝒢₂ -
        2 * pBiasedMeasure p 𝒢₁ * pBiasedMeasure p 𝒢₂ := by
  rw [pBiasedMeasure_symmDiff_eq, pBiasedMeasure_inter_of_disjoint_juntas p hDisj h₁ h₂]; ring

private lemma pBiasedMeasure_symmDiff_triangle {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ℱ 𝒢 ℋ : Set (Finset X)) :
    pBiasedMeasure p (symmDiff ℱ ℋ) ≤
      pBiasedMeasure p (symmDiff ℱ 𝒢) + pBiasedMeasure p (symmDiff 𝒢 ℋ) :=
  (pBiasedMeasure_mono hp fun A hA ↦ by
    simp only [Set.mem_symmDiff, Set.mem_union] at hA ⊢; by_cases hG : A ∈ 𝒢 <;> tauto).trans
    (pBiasedMeasure_union_le hp _ _)

private lemma abs_sub_pBiasedMeasure_le_symmDiff {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ℱ 𝒢 : Set (Finset X)) :
    |pBiasedMeasure p ℱ - pBiasedMeasure p 𝒢| ≤ pBiasedMeasure p (symmDiff ℱ 𝒢) := by
  have h1 : pBiasedMeasure p ℱ - pBiasedMeasure p 𝒢 ≤ pBiasedMeasure p (symmDiff ℱ 𝒢) := by
    have hSub : ℱ ⊆ 𝒢 ∪ symmDiff ℱ 𝒢 := fun A hA ↦ by
      by_cases hG : A ∈ 𝒢; exacts [Or.inl hG, Or.inr (Or.inl ⟨hA, hG⟩)]
    linarith [pBiasedMeasure_mono hp hSub, pBiasedMeasure_union_le hp 𝒢 (symmDiff ℱ 𝒢)]
  have h2 : pBiasedMeasure p 𝒢 - pBiasedMeasure p ℱ ≤ pBiasedMeasure p (symmDiff ℱ 𝒢) := by
    have hSub : 𝒢 ⊆ ℱ ∪ symmDiff ℱ 𝒢 := fun A hA ↦ by
      by_cases hF : A ∈ ℱ; exacts [Or.inl hF, Or.inr (Or.inr ⟨hA, hF⟩)]
    linarith [pBiasedMeasure_mono hp hSub, pBiasedMeasure_union_le hp ℱ (symmDiff ℱ 𝒢)]
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩
end DisjointJuntas
end AutomorphismAndTransitivity

/-! ### standard Lean axioms Graph Properties on `GraphEdge V` -/

section GraphProperties

/-- Group homomorphism $\mathrm{Perm}(V) \to \mathrm{Perm}(\mathrm{GraphEdge}\,V)$ induced by
vertex relabelling. -/
def graphEdgePerm (V : Type*) : Equiv.Perm V →* Equiv.Perm (GraphEdge V) where
  toFun σ :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map σ e, fun hD ↦ he <| by
        induction e using Sym2.ind with | _ u v => simpa [Sym2.mk_isDiag_iff] using hD⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map (σ⁻¹ : Equiv.Perm V) e, fun hD ↦ he <| by
        induction e using Sym2.ind with | _ u v => simpa [Sym2.mk_isDiag_iff] using hD⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ u v => simp)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ u v => simp) }
  map_one' := by ext ⟨e, he⟩; simp
  map_mul' σ τ := by ext ⟨e, he⟩; simp [Sym2.map_map]

/-- Underlying `Sym2 V` action of `BooleanFunction.graphEdgePerm`. -/
@[simp, grind =] lemma graphEdgePerm_apply {V : Type*} (σ : Equiv.Perm V) (e : GraphEdge V) :
    ((graphEdgePerm V σ e : GraphEdge V) : Sym2 V) = Sym2.map σ e.val := rfl

/-- A set family $\mathcal{F} \subseteq \mathcal{P}(\mathrm{GraphEdge}\,V)$ is a *graph property*
if it is invariant under all vertex relabellings $\sigma \in \mathrm{Perm}(V)$. -/
def IsGraphProperty {V : Type*} (ℱ : Set (Finset (GraphEdge V))) : Prop :=
  ∀ σ : Equiv.Perm V, graphEdgePerm V σ ∈ familyAutGroup ℱ

/-- Definitional characterization of `BooleanFunction.IsGraphProperty`. -/
lemma isGraphProperty_def {V : Type*} (ℱ : Set (Finset (GraphEdge V))) :
    IsGraphProperty ℱ ↔ ∀ σ : Equiv.Perm V, graphEdgePerm V σ ∈ familyAutGroup ℱ := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsGraphProperty`. -/
@[simp, grind =] lemma isGraphProperty_iff {V : Type*} (ℱ : Set (Finset (GraphEdge V))) :
    IsGraphProperty ℱ ↔ ∀ σ : Equiv.Perm V, graphEdgePerm V σ ∈ familyAutGroup ℱ := Iff.rfl

/-- Every graph property is a transitive family on `BooleanFunction.GraphEdge`. -/
theorem isTransitiveFamily_of_isGraphProperty {V : Type*}
    {ℱ : Set (Finset (GraphEdge V))} (hGraph : IsGraphProperty ℱ) : IsTransitiveFamily ℱ := by
  classical
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have hne₁ : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using he₁
  have hne₂ : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using he₂
  let τ₁ : Equiv.Perm V := Equiv.swap u₁ u₂
  have hw : τ₁ v₁ ≠ u₂ := fun hEq ↦ hne₁ (τ₁.injective (by simp [τ₁, hEq]))
  let σ : Equiv.Perm V := Equiv.swap (τ₁ v₁) v₂ * τ₁
  refine ⟨graphEdgePerm V σ, hGraph σ, Subtype.ext ?_⟩
  change s(σ u₁, σ v₁) = s(u₂, v₂)
  have hσu : σ u₁ = u₂ := by
    change Equiv.swap (τ₁ v₁) v₂ (τ₁ u₁) = u₂
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw.symm hne₂]
  rw [hσu, show σ v₁ = v₂ from Equiv.swap_apply_left (τ₁ v₁) v₂]

/-- For every vertex type $V$ and $r \in \mathbb{N}$, `BooleanFunction.cliqueFamily` is a graph
property. -/
theorem isGraphProperty_cliqueFamily (V : Type*) [DecidableEq V] (r : ℕ) :
    IsGraphProperty (cliqueFamily V r) := by
  have hMapEdges : ∀ (σ : Equiv.Perm V) (S : Finset V),
      (cliqueEdges S).map (graphEdgePerm V σ).toEmbedding = cliqueEdges (S.map σ.toEmbedding) := by
    intro σ S; ext e; simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_cliqueEdges_iff]
    refine ⟨?_, fun hMem ↦ ⟨graphEdgePerm V σ⁻¹ e, ?_, by simp⟩⟩
    · rintro ⟨e', he', rfl⟩ v hv; rw [graphEdgePerm_apply, Sym2.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv; exact ⟨u, he' u hu, rfl⟩
    · intro u hu; rw [graphEdgePerm_apply, Sym2.mem_map] at hu
      obtain ⟨w, hw, rfl⟩ := hu; obtain ⟨v, hvS, hvEq⟩ := hMem w hw
      exact (show σ⁻¹ w = v by simp [← hvEq]) ▸ hvS
  have hFwd : ∀ (σ : Equiv.Perm V) (E : Finset (GraphEdge V)),
      E ∈ cliqueFamily V r → E.map (graphEdgePerm V σ).toEmbedding ∈ cliqueFamily V r := by
    intro σ E ⟨S, hCard, hSub⟩
    exact ⟨S.map σ.toEmbedding, by simp [hCard], hMapEdges σ S ▸ Finset.map_subset_map.mpr hSub⟩
  intro σ E; refine ⟨fun hMap ↦ ?_, hFwd σ E⟩
  have hBack := hFwd σ⁻¹ (E.map (graphEdgePerm V σ).toEmbedding) hMap
  rwa [Finset.map_map,
    show (graphEdgePerm V σ).toEmbedding.trans (graphEdgePerm V σ⁻¹).toEmbedding =
        Function.Embedding.refl (GraphEdge V) from Function.Embedding.ext fun e ↦ by simp,
    Finset.map_refl] at hBack

/-- Positive non-vacuity witness on `Fin 3`: `cliqueFamily (Fin 3) 2` is a nontrivial upper-set
graph property. -/
lemma exists_isGraphProperty_fin_three :
    ∃ ℱ : Set (Finset (GraphEdge (Fin 3))), IsNontrivialUpperSet ℱ ∧ IsGraphProperty ℱ :=
  ⟨cliqueFamily (Fin 3) 2, isNontrivialUpperSet_cliqueFamily (by norm_num) (by simp),
    isGraphProperty_cliqueFamily (Fin 3) 2⟩

/-- Negative separation witness on `Fin 3`: a single-edge dictator is a nontrivial upper set that
is not a graph property. -/
lemma exists_not_isGraphProperty_fin_three :
    ∃ ℱ : Set (Finset (GraphEdge (Fin 3))), IsNontrivialUpperSet ℱ ∧ ¬ IsGraphProperty ℱ := by
  let e₀ : GraphEdge (Fin 3) := ⟨s((0 : Fin 3), 1), by decide⟩
  refine ⟨principalUpper ({e₀} : Finset (GraphEdge (Fin 3))),
    isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty e₀), fun hGraph ↦ ?_⟩
  have hMem := (hGraph (Equiv.swap 1 2) {e₀}).mpr (mem_principalUpper_iff.mpr subset_rfl)
  simp only [mem_principalUpper_iff, Finset.map_singleton, Equiv.coe_toEmbedding,
    Finset.singleton_subset_iff, Finset.mem_singleton] at hMem
  have hVal : s((0 : Fin 3), 1) = s((Equiv.swap (1 : Fin 3) 2) 0, (Equiv.swap (1 : Fin 3) 2) 1) :=
    congrArg Subtype.val hMem
  simp [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
    show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide] at hVal

private lemma card_graphEdge_ge {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (hCard : max N 3 ≤ Fintype.card V) : N ≤ Fintype.card (GraphEdge V) := by
  have hEq : Fintype.card (GraphEdge V) = (Fintype.card V).choose 2 := by
    rw [← Finset.card_univ, ← show cliqueEdges (Finset.univ : Finset V) = Finset.univ by
      ext e; simp, card_cliqueEdges, Finset.card_univ]
  have hV3 : 3 ≤ Fintype.card V := (le_max_right N 3).trans hCard
  have hVN : N ≤ Fintype.card V := (le_max_left N 3).trans hCard
  rw [hEq, Nat.choose_two_right]
  have hMul : 2 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  exact hVN.trans (by omega)
end GraphProperties

/-! ### Corollaries: Transitive Sharp Thresholds and Extensions -/

/-- **Friedgut's transitive measure dichotomy**: for $C, \eta > 0$, every transitive family on a
sufficiently large ground set with $I_p(\mathcal{F}) \le C$ at $p \in (0, 1)$ satisfies
$\mu_p(\mathcal{F}) < \eta$ or $\mu_p(\mathcal{F}) > 1 - \eta$. -/
theorem friedgut_transitive_measure_dichotomy.{u} {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
      ∀ (ℱ : Set (Finset X)), IsTransitiveFamily ℱ → N ≤ Fintype.card X →
        pBiasedTotalInf p ℱ ≤ C →
        pBiasedMeasure p ℱ < η ∨ 1 - η < pBiasedMeasure p ℱ := by
  obtain ⟨K, hK⟩ := friedgut_pBiased_junta.{u} hC (show 0 < η / 4 by linarith)
  refine ⟨K ^ 2 + 1, fun {X} _ {p} hp0 hp1 ℱ hTrans hCard hInf ↦ ?_⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  obtain ⟨J, 𝒢, hJK, hDep, hErr⟩ := hK hp0 hp1 ℱ hInf
  obtain ⟨σ, hσ, hDisj⟩ := exists_mem_familyAutGroup_disjoint_map hTrans (J := J)
    (by have := Nat.pow_le_pow_left hJK 2; omega)
  let 𝒢' : Set (Finset X) := {A | A.map σ⁻¹.toEmbedding ∈ 𝒢}
  have hDep' : FamilyDependsOnlyOn (J.map σ.toEmbedding) 𝒢' := fun A B hEq ↦ hDep fun x hxJ ↦ by
    have hσx := hEq (σ x) (Finset.mem_map.mpr ⟨x, hxJ, rfl⟩)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hEqA⟩
      exact ⟨σ x, hσx.mp (((σ.apply_symm_apply a).symm.trans (congrArg σ hEqA)) ▸ ha),
        σ.symm_apply_apply x⟩
    · rintro ⟨b, hb, hEqB⟩
      exact ⟨σ x, hσx.mpr (((σ.apply_symm_apply b).symm.trans (congrArg σ hEqB)) ▸ hb),
        σ.symm_apply_apply x⟩
  have hSymmEq : symmDiff ℱ 𝒢' = {A : Finset X | A.map σ⁻¹.toEmbedding ∈ symmDiff ℱ 𝒢} := by
    ext A; have hσInv : σ⁻¹ ∈ familyAutGroup ℱ := (familyAutGroup ℱ).inv_mem hσ
    simp only [𝒢', Set.mem_symmDiff, Set.mem_ofPred_eq, hσInv A]
  have hErr' : pBiasedMeasure p (symmDiff ℱ 𝒢') ≤ η / 4 := by
    rw [hSymmEq, pBiasedMeasure_map_perm]; exact hErr
  have hGG' : pBiasedMeasure p (symmDiff 𝒢 𝒢') ≤ 2 * (η / 4) := by
    have hTri := pBiasedMeasure_symmDiff_triangle hpIcc 𝒢 ℱ 𝒢'
    rw [symmDiff_comm 𝒢 ℱ] at hTri; linarith
  have hIndep := pBiasedMeasure_symmDiff_of_disjoint_juntas p hDisj hDep hDep'
  rw [show pBiasedMeasure p 𝒢' = pBiasedMeasure p 𝒢 from pBiasedMeasure_map_perm p σ⁻¹ 𝒢] at hIndep
  have hProd : pBiasedMeasure p 𝒢 * (1 - pBiasedMeasure p 𝒢) ≤ η / 4 := by linarith
  have hAbs := (abs_sub_pBiasedMeasure_le_symmDiff hpIcc ℱ 𝒢).trans hErr
  have hDiff1 : pBiasedMeasure p ℱ - pBiasedMeasure p 𝒢 ≤ η / 4 := (le_abs_self _).trans hAbs
  have hDiff2 : pBiasedMeasure p 𝒢 - pBiasedMeasure p ℱ ≤ η / 4 := by
    linarith [neg_le_abs (pBiasedMeasure p ℱ - pBiasedMeasure p 𝒢)]
  by_cases hHalf : pBiasedMeasure p 𝒢 ≤ 1 / 2
  · left; have : pBiasedMeasure p 𝒢 ≤ 2 * (η / 4) := by nlinarith
    linarith
  · right; push Not at hHalf; have : 1 - pBiasedMeasure p 𝒢 ≤ 2 * (η / 4) := by nlinarith
    linarith

/-- **Diverging total influence for transitive families**: for $C, \tau > 0$, every transitive
family on a sufficiently large ground set with $\tau \le \mu_p(\mathcal{F}) \le 1 - \tau$ has
$I_p(\mathcal{F}) > C$. -/
theorem friedgut_transitive_totalInf_gt.{u} {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
      ∀ (ℱ : Set (Finset X)), IsTransitiveFamily ℱ → N ≤ Fintype.card X →
        τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ → C < pBiasedTotalInf p ℱ := by
  obtain ⟨N, hN⟩ := friedgut_transitive_measure_dichotomy.{u} hC hτ
  refine ⟨N, fun hp0 hp1 ℱ hTrans hCard hLow hHigh ↦ ?_⟩
  by_contra hLe; push Not at hLe
  rcases hN hp0 hp1 ℱ hTrans hCard hLe with hLt | hGt <;> linarith

/-- **Friedgut's additive sharp-threshold theorem for transitive monotone families**: for
$\tau \in (0, 1/2)$ and $\gamma > 0$, every nontrivial transitive upper set on a sufficiently large
ground set has $p_{1-\tau}(\mathcal{F}) - p_\tau(\mathcal{F}) < \gamma$. -/
theorem friedgut_transitive_additive_sharp_threshold.{u} {τ γ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)),
      IsNontrivialUpperSet ℱ → IsTransitiveFamily ℱ → N ≤ Fintype.card X →
      thresholdProb (1 - τ) ℱ - thresholdProb τ ℱ < γ := by
  obtain ⟨N, hN⟩ := friedgut_transitive_totalInf_gt.{u}
    (show 0 < (1 - 2 * τ) / γ from div_pos (by linarith) hγ) hτ0
  refine ⟨N, fun ℱ hℱ hTrans hCard ↦ ?_⟩
  obtain ⟨p, hpIoo, hp01, hμ1, hμ2, hSlope⟩ :=
    exists_pBiasedTotalInf_eq_slope hℱ (α₁ := τ) (α₂ := 1 - τ) hτ0 (by linarith) (by linarith)
  have hInfGt := hN hp01.1 hp01.2 ℱ hTrans hCard hμ1.le hμ2.le
  rw [hSlope, show (1 - τ) - τ = 1 - 2 * τ by ring] at hInfGt
  have hMul := (div_lt_div_iff₀ hγ (sub_pos.mpr (hpIoo.1.trans hpIoo.2))).mp hInfGt
  nlinarith

/-- **Diverging total influence for graph properties**: for $C, \tau > 0$, every graph property on
a sufficiently large finite vertex set $V$ with $\tau \le \mu_p(\mathcal{F}) \le 1 - \tau$ has
$I_p(\mathcal{F}) > C$. -/
theorem friedgut_graphProperty_totalInf_gt.{u} {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {p : ℝ}, 0 < p → p < 1 →
      ∀ (ℱ : Set (Finset (GraphEdge V))), IsGraphProperty ℱ → N ≤ Fintype.card V →
        τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ → C < pBiasedTotalInf p ℱ := by
  obtain ⟨N₀, hN₀⟩ := friedgut_transitive_totalInf_gt.{u} hC hτ
  exact ⟨max N₀ 3, fun hp0 hp1 ℱ hGraph hCard hLow hHigh ↦
    hN₀ hp0 hp1 ℱ (isTransitiveFamily_of_isGraphProperty hGraph) (card_graphEdge_ge hCard)
      hLow hHigh⟩

/-- **Friedgut's additive sharp-threshold theorem for monotone graph properties**: for
$\tau \in (0, 1/2)$ and $\gamma > 0$, every nontrivial monotone graph property on a sufficiently
large finite vertex set $V$ has $p_{1-\tau}(\mathcal{F}) - p_\tau(\mathcal{F}) < \gamma$. -/
theorem friedgut_graphProperty_additive_sharp_threshold.{u} {τ γ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (ℱ : Set (Finset (GraphEdge V))),
      IsNontrivialUpperSet ℱ → IsGraphProperty ℱ → N ≤ Fintype.card V →
      thresholdProb (1 - τ) ℱ - thresholdProb τ ℱ < γ := by
  obtain ⟨N₀, hN₀⟩ := friedgut_transitive_additive_sharp_threshold.{u} hτ0 hτ1 hγ
  exact ⟨max N₀ 3, fun ℱ hℱ hGraph hCard ↦
    hN₀ ℱ hℱ (isTransitiveFamily_of_isGraphProperty hGraph) (card_graphEdge_ge hCard)⟩

/-- **Sharp additive threshold from absence of monotone juntas**: contrapositive of
`BooleanFunction.friedgut_coarse_width_exists_monotone_junta`. -/
theorem friedgut_sharp_width_of_no_monotone_junta.{u} {τ γ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      (∀ p ∈ Set.Ioo (thresholdProb τ ℱ) (thresholdProb (1 - τ) ℱ),
        ∀ (J : Finset X) (𝒢 : Set (Finset X)), J.card ≤ K → IsUpperSet 𝒢 →
          FamilyDependsOnlyOn J 𝒢 → ε < pBiasedMeasure p (symmDiff ℱ 𝒢)) →
      thresholdProb (1 - τ) ℱ - thresholdProb τ ℱ < γ := by
  obtain ⟨K, hK⟩ := friedgut_coarse_width_exists_monotone_junta.{u} hτ0 hτ1 hγ hε
  refine ⟨K, fun ℱ hℱ hNo ↦ ?_⟩; by_contra hGe; push Not at hGe
  obtain ⟨p, hpIoo, J, 𝒢, hJ, hUp, hDep, hErr⟩ := hK ℱ hℱ hGe
  exact (hNo p hpIoo J 𝒢 hJ hUp hDep).not_ge hErr

/-- **Friedgut's uniform ($p = 1/2$) junta theorem**: specialization of
`BooleanFunction.friedgut_pBiased_junta` to $p = 1/2$. -/
theorem friedgut_uniform_junta.{u} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)),
      pBiasedTotalInf (1 / 2 : ℝ) ℱ ≤ C →
      ∃ (J : Finset X) (𝒢 : Set (Finset X)), J.card ≤ K ∧ FamilyDependsOnlyOn J 𝒢 ∧
        pBiasedMeasure (1 / 2 : ℝ) (symmDiff ℱ 𝒢) ≤ ε := by
  obtain ⟨K, hK⟩ := friedgut_pBiased_junta.{u} hC hε
  exact ⟨K, fun ℱ hInf ↦ hK (by norm_num) (by norm_num) ℱ hInf⟩

/-- **Monotone uniform ($p = 1/2$) junta theorem**: specialization of
`BooleanFunction.friedgut_pBiased_junta_monotone` to $p = 1/2$. -/
theorem friedgut_uniform_junta_monotone.{u} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)),
      IsUpperSet ℱ → pBiasedTotalInf (1 / 2 : ℝ) ℱ ≤ C →
      ∃ (J : Finset X) (𝒢 : Set (Finset X)), J.card ≤ K ∧ IsUpperSet 𝒢 ∧
        FamilyDependsOnlyOn J 𝒢 ∧ pBiasedMeasure (1 / 2 : ℝ) (symmDiff ℱ 𝒢) ≤ ε := by
  obtain ⟨K, hK⟩ := friedgut_pBiased_junta_monotone.{u} hC hε
  exact ⟨K, fun ℱ hUp hInf ↦ hK (by norm_num) (by norm_num) ℱ hUp hInf⟩

/-- **Bounded Boolean sensitivity implies uniform junta approximation**: every Boolean function $f$
with `BooleanFunction.booleanSensitivity` at most $s$ is $\varepsilon$-approximated under
$\mu_{1/2}$ by a bounded-size $J$-junta. -/
theorem friedgut_junta_of_booleanSensitivity.{u} (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      booleanSensitivity f ≤ s →
      ∃ (J : Finset ι) (𝒢 : Set (Finset ι)), J.card ≤ K ∧ FamilyDependsOnlyOn J 𝒢 ∧
        pBiasedMeasure (1 / 2 : ℝ) (symmDiff (familyOfBoolFun f) 𝒢) ≤ ε := by
  obtain ⟨K, hK⟩ := friedgut_uniform_junta.{u} (show (0 : ℝ) < (s : ℝ) + 1 by positivity) hε
  exact ⟨K, fun f hs ↦ hK (familyOfBoolFun f) <| by
    linarith [pBiasedTotalInf_half_familyOfBoolFun_le_booleanSensitivity f,
      show (booleanSensitivity f : ℝ) ≤ (s : ℝ) from Nat.cast_le.mpr hs]⟩

/-- **Asymmetric multiplicatively coarse threshold implies small booster witness**: for
$0 < \alpha_1 < \alpha_2 < 1$ and $\lambda > 1$, $p_{\alpha_2}(\mathcal{F}) \ge
\lambda\,p_{\alpha_1}(\mathcal{F})$ forces a bounded nonempty booster witness at some
$p \in (p_{\alpha_1}(\mathcal{F}), p_{\alpha_2}(\mathcal{F}))$. -/
theorem friedgut_coarse_ratio_exists_witness_of_lt.{u} {α₁ α₂ lam : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hα₂ : α₂ < 1) (hlam : 1 < lam) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        lam * thresholdProb α₁ ℱ ≤ thresholdProb α₂ ℱ →
        ∃ p ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ),
          p * pBiasedTotalInf p ℱ ≤ (α₂ - α₁) / Real.log lam ∧
          ∃ B : Finset X, B.Nonempty ∧ B.card ≤ k ∧
            pBiasedMeasure p ℱ + δ ≤ pBiasedCondMeasure p ℱ B := by
  let τ : ℝ := min α₁ (1 - α₂)
  have hτ0 : 0 < τ := lt_min hα₁ (sub_pos.mpr hα₂)
  have hτ1 : τ ≤ 1 / 2 := by
    by_contra hGt; push Not at hGt
    linarith [lt_of_lt_of_le hGt (min_le_left α₁ (1 - α₂)),
      lt_of_lt_of_le hGt (min_le_right α₁ (1 - α₂))]
  have hLogPos : 0 < Real.log lam := Real.log_pos hlam
  obtain ⟨k, δ, hδ, hk⟩ :=
    friedgut_bourgain_sharp_threshold.{u} (div_pos (sub_pos.mpr hα) hLogPos) hτ0 hτ1
  refine ⟨k, δ, hδ, fun ℱ hℱ hRatio ↦ ?_⟩
  obtain ⟨p, hpIoo, hp01, hμ1, hμ2, hSlope⟩ :=
    exists_mul_pBiasedTotalInf_eq_log_slope hℱ hα₁ hα hα₂
  have hLogGe : Real.log lam ≤ Real.log (thresholdProb α₂ ℱ / thresholdProb α₁ ℱ) :=
    Real.log_le_log (by linarith)
      ((le_div_iff₀ (thresholdProb_mem_Ioo hℱ ⟨hα₁, hα.trans hα₂⟩).1).mpr hRatio)
  have hInf : p * pBiasedTotalInf p ℱ ≤ (α₂ - α₁) / Real.log lam := by
    rw [hSlope]; exact div_le_div_of_nonneg_left (sub_nonneg.mpr hα.le) hLogPos hLogGe
  obtain ⟨B, hBne, hBcard, hBoost⟩ := hk hp01.1 hp01.2 ℱ hℱ.isUpperSet
    ((min_le_left α₁ (1 - α₂)).trans hμ1.le) (by linarith [min_le_right α₁ (1 - α₂)]) hInf
  exact ⟨p, hpIoo, hInf, B, hBne, hBcard, hBoost⟩

/-- **Asymmetric sharp-threshold ratio criterion**: for $0 < \alpha_1 < \alpha_2 < 1$ and
$\lambda > 1$, absence of bounded boosters across $(p_{\alpha_1}(\mathcal{F}),
p_{\alpha_2}(\mathcal{F}))$ forces $p_{\alpha_2}(\mathcal{F}) <
\lambda\,p_{\alpha_1}(\mathcal{F})$. -/
theorem friedgut_sharp_threshold_ratio_bound_of_lt.{u} {α₁ α₂ lam : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hα₂ : α₂ < 1) (hlam : 1 < lam) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        (∀ p ∈ Set.Ioo (thresholdProb α₁ ℱ) (thresholdProb α₂ ℱ),
          ∀ B : Finset X, B.Nonempty → B.card ≤ k →
            pBiasedCondMeasure p ℱ B < pBiasedMeasure p ℱ + δ) →
        thresholdProb α₂ ℱ < lam * thresholdProb α₁ ℱ := by
  obtain ⟨k, δ, hδ, hk⟩ := friedgut_coarse_ratio_exists_witness_of_lt.{u} hα₁ hα hα₂ hlam
  refine ⟨k, δ, hδ, fun ℱ hℱ hNo ↦ ?_⟩; by_contra hGe; push Not at hGe
  obtain ⟨p, hpIoo, _, B, hBne, hBcard, hBoost⟩ := hk ℱ hℱ hGe
  exact (hNo p hpIoo B hBne hBcard).not_ge hBoost

/-- **Weighted total-influence lower bound from absence of small boosters**: contrapositive of
`BooleanFunction.friedgut_bourgain_sharp_threshold`. -/
theorem lt_mul_pBiasedTotalInf_of_no_small_booster.{u} {C τ : ℝ}
    (hC : 0 < C) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
        ∀ (ℱ : Set (Finset X)), IsUpperSet ℱ →
          τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ →
          (∀ B : Finset X, B.Nonempty → B.card ≤ k →
            pBiasedCondMeasure p ℱ B < pBiasedMeasure p ℱ + δ) →
          C < p * pBiasedTotalInf p ℱ := by
  obtain ⟨k, δ, hδ, hk⟩ := friedgut_bourgain_sharp_threshold.{u} hC hτ0 hτ1
  refine ⟨k, δ, hδ, fun hp0 hp1 ℱ hUp hLow hHigh hNo ↦ ?_⟩; by_contra hLe; push Not at hLe
  obtain ⟨B, hBne, hBcard, hBoost⟩ := hk hp0 hp1 ℱ hUp hLow hHigh hLe
  exact (hNo B hBne hBcard).not_ge hBoost

/-- **Friedgut–Bourgain joint-event lower bound**: under the hypotheses of
`BooleanFunction.friedgut_bourgain_sharp_threshold`, the witness $B$ satisfies
$(\mu_p(\mathcal{F}) + \delta)\,p^{|B|} \le \mu_p(\{A \in \mathcal{F} \mid B \subseteq A\})$. -/
theorem friedgut_bourgain_joint_measure_lower_bound.{u} {C τ : ℝ}
    (hC : 0 < C) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
        ∀ (ℱ : Set (Finset X)), IsUpperSet ℱ →
          τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ →
          p * pBiasedTotalInf p ℱ ≤ C →
          ∃ B : Finset X, B.Nonempty ∧ B.card ≤ k ∧
            (pBiasedMeasure p ℱ + δ) * p ^ B.card ≤ pBiasedMeasure p {A | A ∈ ℱ ∧ B ⊆ A} := by
  obtain ⟨k, δ, hδ, hk⟩ := friedgut_bourgain_sharp_threshold.{u} hC hτ0 hτ1
  refine ⟨k, δ, hδ, fun {X} _ {p} hp0 hp1 ℱ hUp hLow hHigh hInf ↦ ?_⟩
  obtain ⟨B, hBne, hBcard, hBoost⟩ := hk hp0 hp1 ℱ hUp hLow hHigh hInf
  exact ⟨B, hBne, hBcard, by
    rw [← pBiasedCondMeasure_mul_pow]
    exact mul_le_mul_of_nonneg_right hBoost (pow_nonneg hp0.le B.card)⟩

/-- **Equivariant Friedgut–Bourgain theorem for graph properties**: a monotone graph property with
$p \cdot I_p(\mathcal{F}) \le C$ and $\tau \le \mu_p(\mathcal{F}) \le 1 - \tau$ admits a nonempty
bounded-size edge set $B$ whose every vertex-relabelling copy boosts $\mu_p(\mathcal{F} \mid -)$
by at least $\delta$. -/
theorem friedgut_bourgain_graphProperty.{u} {C τ : ℝ}
    (hC : 0 < C) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {p : ℝ}, 0 < p → p < 1 →
        ∀ (ℱ : Set (Finset (GraphEdge V))), IsUpperSet ℱ → IsGraphProperty ℱ →
          τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ →
          p * pBiasedTotalInf p ℱ ≤ C →
          ∃ B : Finset (GraphEdge V), B.Nonempty ∧ B.card ≤ k ∧
            ∀ σ : Equiv.Perm V,
              pBiasedMeasure p ℱ + δ ≤
                pBiasedCondMeasure p ℱ (B.map (graphEdgePerm V σ).toEmbedding) := by
  obtain ⟨k, δ, hδ, hk⟩ := friedgut_bourgain_sharp_threshold.{u} hC hτ0 hτ1
  refine ⟨k, δ, hδ, fun {V} _ _ {p} hp0 hp1 ℱ hUp hGraph hLow hHigh hInf ↦ ?_⟩
  obtain ⟨B, hBne, hBcard, hBoost⟩ := hk hp0 hp1 ℱ hUp hLow hHigh hInf
  exact ⟨B, hBne, hBcard, fun σ ↦ by rwa [pBiasedCondMeasure_map_of_mem_familyAutGroup (hGraph σ)]⟩

end BooleanFunction
