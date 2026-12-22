module

public import PaperLib.Probability.Martingale.Superhedging.Operators
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Continuity from Below `(L)`, Integrability Linearity, and Trajectorial Supermartingales

This module establishes the four-way equivalence for conditional continuity from below
(`PropertyL`), non-triviality of null-set complements under `PropertyL0`, absorption of earlier
conditional integrals, linearity of `overlineSigma` and `underlineSigma` on integrable functions,
and the theory of trajectorial supermartingales, submartingales, and martingales: the conditional
tower inequality `σ̄_j(σ̄_k f) ≤ σ̄_j f` (`j ≤ k`) and its dual `σ̲_j f ≤ σ̲_j(σ̲_k f)`, criteria
turning `(σ̄_j f)_{j ≥ 0}` into a martingale under conditional or global integrability, elementary
portfolio and coordinate martingales under `AssumptionLAE`, and stability of real-valued
supermartingales under nonnegative non-anticipative transforms and stopping times.

## Main declarations

* `PaperLib.ProbabilityTheory.Superhedging.propertyL_tfae`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineI0_indicator_compl_eq_one_of_propertyL0`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineSigma_overlineSigma_of_le_of_propertyL`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineSigma_upperAdd_eq_of_integrable_at`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineSigma_smul_eq_of_integrable_at`: four-way
  equivalence of
  `(L_{(S, j)})`, complement indicator outer integral, absorption of earlier conditional integrals,
  and linearity on integrable claims.
* `PaperLib.ProbabilityTheory.Superhedging.IsSupermartingale`,
  `PaperLib.ProbabilityTheory.Superhedging.IsSubmartingale`,
  `PaperLib.ProbabilityTheory.Superhedging.IsMartingale`,
  `PaperLib.ProbabilityTheory.Superhedging.isMartingale_of_isSupermartingale_of_isSubmartingale`:
  trajectorial supermartingales, submartingales, and martingales.
* `PaperLib.ProbabilityTheory.Superhedging.overlineSigma_overlineSigma_le`,
  `PaperLib.ProbabilityTheory.Superhedging.le_underlineSigma_underlineSigma`: conditional tower
  inequalities
  for `σ̄` and `σ̲`.
* `PaperLib.ProbabilityTheory.Superhedging.isMartingale_overlineSigma_of_condIntegrable`,
  `PaperLib.ProbabilityTheory.Superhedging.isMartingale_overlineSigma_of_integrable`: martingale
  theorems
  for `(σ̄_j f)_{j ≥ 0}`.
* `PaperLib.ProbabilityTheory.Superhedging.isMartingale_portfolioVal_of_assumptionLAE`,
  `PaperLib.ProbabilityTheory.Superhedging.isMartingale_coord_of_assumptionLAE`,
  `PaperLib.ProbabilityTheory.Superhedging.isSupermartingale_overlineSigma`,
  `PaperLib.ProbabilityTheory.Superhedging.isSubmartingale_underlineSigma`,
  `PaperLib.ProbabilityTheory.Superhedging.martingaleTransform`,
  `PaperLib.ProbabilityTheory.Superhedging.isSupermartingale_transform`,
  `PaperLib.ProbabilityTheory.Superhedging.isSubmartingale_transform`,
  `PaperLib.ProbabilityTheory.Superhedging.stoppedSeq`,
  `PaperLib.ProbabilityTheory.Superhedging.isSupermartingale_stopped`: canonical examples and
  closure
  properties of trajectorial supermartingales.

## References

* C. Bender, S. E. Ferrando, K. Gajewski, A. L. Gonzalez, *Superhedging Supermartingales*,
  arXiv:2312.14445 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal BigOperators Topology
open Filter Set

namespace PaperLib.ProbabilityTheory.Superhedging

/-! ### Equivalents of Property `(L)`, constancy absorption, and linearity -/

lemma overlineSigma_zero_eq_zero_of_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hL : PropertyL 𝒮 S j) :
    overlineSigma 𝒮 j (fun _ ↦ 0) S = 0 := by
  refine le_antisymm (overlineSigma_zero_le 𝒮 j S) ?_
  rw [overlineSigma_def]; refine le_sInf ?_
  rintro c ⟨V0, H0, n0, V, H, hcp, hnp, hcov, rfl⟩
  have hdom : ∀ T ∈ condSpace 𝒮 S j,
      (portfolioVal (-V0) (fun i U ↦ -H0 i U) j n0 T : EReal) ≤
        nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T) := by
    intro T hT
    rw [portfolioVal_neg, EReal.coe_neg, ← nonneg_iff_of_upperSub, upperSub_def, neg_neg,
      upperAdd_comm]
    exact hcov T hT
  have hv := hL (-V0) (fun i U ↦ -H0 i U) n0 V H hcp.neg hnp hdom
  rwa [EReal.coe_neg, ← nonneg_iff_of_upperSub, upperSub_def, neg_neg, upperAdd_comm] at hv

lemma propertyL_of_overlineSigma_zero_eq_zero {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (h0 : overlineSigma 𝒮 j (fun _ ↦ 0) S = 0) :
    PropertyL 𝒮 S j := by
  intro V0 H0 nf V H hcp hnp hdom
  have hcov : ∀ T ∈ condSpace 𝒮 S j,
      (0 : EReal) ≤ upperAdd (portfolioVal (-V0) (fun i U ↦ -H0 i U) j nf T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) := by
    intro T hT
    have hd := hdom T hT
    rw [← nonneg_iff_of_upperSub, upperSub_def, upperAdd_comm] at hd
    rwa [portfolioVal_neg, EReal.coe_neg]
  have hle : overlineSigma 𝒮 j (fun _ ↦ 0) S ≤
      upperAdd ((-V0 : ℝ) : EReal) (nonnegSeries (fun m ↦ (V m : EReal))) :=
    by
      rw [overlineSigma_def]
      exact sInf_le ⟨-V0, fun i U ↦ -H0 i U, nf, V, H, hcp.neg, hnp, hcov, rfl⟩
  rw [h0] at hle
  rwa [← nonneg_iff_of_upperSub, upperSub_def, upperAdd_comm, ← EReal.coe_neg]

lemma overlineSigma_zero_eq_zero_iff_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} :
    overlineSigma 𝒮 j (fun _ ↦ 0) S = 0 ↔ PropertyL 𝒮 S j :=
  ⟨propertyL_of_overlineSigma_zero_eq_zero, overlineSigma_zero_eq_zero_of_propertyL⟩

lemma underlineSigma_le_overlineSigma_of_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hL : PropertyL 𝒮 S j) (f : (ℕ → ℝ) → EReal) :
    underlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j f S := by
  have h0 : (0 : EReal) ≤
      upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j (fun T ↦ -f T) S) := by
    calc
      (0 : EReal) = overlineSigma 𝒮 j (fun _ ↦ 0) S :=
        (overlineSigma_zero_eq_zero_of_propertyL hL).symm
      _ ≤ overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (-f T)) S :=
        overlineSigma_mono_on_condSpace fun T _ ↦ by
          rw [← upperSub_def]; exact nonneg_iff_of_upperSub.mpr le_rfl
      _ ≤ upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j (fun T ↦ -f T) S) :=
        overlineSigma_upperAdd_le 𝒮 j _ _ S
  rw [underlineSigma_def, ← nonneg_iff_of_upperSub, upperSub_def, neg_neg]
  exact h0

lemma overlineSigma_portfolioVal_eq_of_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j nf : ℕ}
    (hL : PropertyL 𝒮 S j) (V : ℝ) {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsCondPortfolio 𝒮 S j H) :
    overlineSigma 𝒮 j (fun T ↦ (portfolioVal V H j nf T : EReal)) S = (V : EReal) := by
  refine le_antisymm (overlineSigma_le_of_portfolioVal hH fun _ _ ↦ le_rfl) ?_
  rw [overlineSigma_def]; refine le_sInf ?_
  rintro c ⟨V0, H0, n0, Vm, Hm, hcp0, hnp, hcov, rfl⟩
  let n_max := max (max j nf) (max j n0)
  let H' : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < max j nf then H i U else 0
  let H0' : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < max j n0 then H0 i U else 0
  have hdom : ∀ T ∈ condSpace 𝒮 S j,
      (portfolioVal (V - V0) (fun i U ↦ H' i U - H0' i U) j n_max T : EReal) ≤
        nonnegSeries (fun m ↦ liminfPortfolio (Vm m) (Hm m) j T) := by
    intro T hT
    rw [portfolioVal_sub, portfolioVal_truncate_max V H (le_max_left _ _),
      portfolioVal_truncate_max V0 H0 (le_max_right _ _)]
    have hc := hcov T hT
    induction hser : nonnegSeries (fun m ↦ liminfPortfolio (Vm m) (Hm m) j T) with
    | bot => exact absurd (hser ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
    | top => exact le_top
    | coe x =>
      rw [hser, upperAdd_coe, EReal.coe_le_coe_iff] at hc
      rw [EReal.coe_le_coe_iff]; linarith
  have hv := hL (V - V0) (fun i U ↦ H' i U - H0' i U) n_max Vm Hm
    ((hH.truncate _).sub (hcp0.truncate _)) hnp hdom
  induction hser : nonnegSeries (fun m ↦ (Vm m : EReal)) with
  | bot => exact absurd (hser ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
  | top => simp
  | coe x =>
    rw [hser, EReal.coe_le_coe_iff] at hv
    rw [upperAdd_coe, EReal.coe_le_coe_iff]; linarith

lemma underlineSigma_portfolioVal_eq_of_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j nf : ℕ}
    (hL : PropertyL 𝒮 S j) (V : ℝ) {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsCondPortfolio 𝒮 S j H) :
    underlineSigma 𝒮 j (fun T ↦ (portfolioVal V H j nf T : EReal)) S = (V : EReal) := by
  rw [underlineSigma_def]
  have hfun : (fun T ↦ -((portfolioVal V H j nf T : EReal))) =
      fun T ↦ (portfolioVal (-V) (fun i U ↦ -H i U) j nf T : EReal) := by
    ext T; rw [portfolioVal_neg, EReal.coe_neg]
  rw [hfun, overlineSigma_portfolioVal_eq_of_propertyL hL (-V) hH.neg, EReal.coe_neg, neg_neg]

/-- Four-way equivalence of conditional continuity from below `PropertyL 𝒮 S j`:
(1) `σ̄_j 0(S) = 0`; (2) `σ̲_j f(S) ≤ σ̄_j f(S)` for all `f`; (3) `PropertyL 𝒮 S j`;
(4) `σ̲_j f(S) = V = σ̄_j f(S)` for every elementary portfolio `f = Π_{j, n_f}^{V, H}`. -/
theorem propertyL_tfae (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    List.TFAE [
      overlineSigma 𝒮 j (fun _ ↦ 0) S = 0,
      ∀ f : (ℕ → ℝ) → EReal, underlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j f S,
      PropertyL 𝒮 S j,
      ∀ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (nf : ℕ), IsCondPortfolio 𝒮 S j H →
        underlineSigma 𝒮 j (fun T ↦ (portfolioVal V H j nf T : EReal)) S = (V : EReal) ∧
        overlineSigma 𝒮 j (fun T ↦ (portfolioVal V H j nf T : EReal)) S = (V : EReal) ] := by
  tfae_have 1 → 2 := fun h1 f ↦
    underlineSigma_le_overlineSigma_of_propertyL (propertyL_of_overlineSigma_zero_eq_zero h1) f
  tfae_have 2 → 1 := fun h2 ↦
    le_antisymm (overlineSigma_zero_le 𝒮 j S)
      ((zero_le_underlineSigma_zero 𝒮 j S).trans (h2 (fun _ ↦ 0)))
  tfae_have 1 → 3 := propertyL_of_overlineSigma_zero_eq_zero
  tfae_have 3 → 4 := fun h3 V H nf hH ↦
    ⟨underlineSigma_portfolioVal_eq_of_propertyL h3 V hH,
      overlineSigma_portfolioVal_eq_of_propertyL h3 V hH⟩
  tfae_have 4 → 1 := fun h4 ↦ by
    simpa using (h4 0 (fun _ _ ↦ 0) j (isCondPortfolio_zero 𝒮 S j)).2
  tfae_finish

lemma overlineSigma_eq_bot_of_not_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hnL : ¬ PropertyL 𝒮 S j) {f : (ℕ → ℝ) → EReal} {B : ℝ}
    (hf : ∀ T ∈ condSpace 𝒮 S j, f T ≤ (B : EReal)) :
    overlineSigma 𝒮 j f S = ⊥ := by
  have h0_lt : overlineSigma 𝒮 j (fun _ ↦ 0) S < 0 :=
    lt_of_le_of_ne (overlineSigma_zero_le 𝒮 j S)
      (mt overlineSigma_zero_eq_zero_iff_propertyL.mp hnL)
  have h0_bot : overlineSigma 𝒮 j (fun _ ↦ 0) S = ⊥ := by
    induction hval : overlineSigma 𝒮 j (fun _ ↦ 0) S with
    | bot => rfl
    | top => exact absurd (hval ▸ h0_lt) (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < 0 := EReal.coe_neg'.mp (hval ▸ h0_lt)
      have h2 := overlineSigma_smul_of_pos 𝒮 j (show (0 : ℝ) < 2 by norm_num)
        (fun _ ↦ (0 : EReal)) S
      simp only [mul_zero, hval, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at h2
      linarith
  rw [eq_bot_iff]
  calc
    overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j (fun _ ↦ (B : EReal)) S :=
      overlineSigma_mono_on_condSpace hf
    _ = overlineSigma 𝒮 j (fun _ ↦ upperAdd (B : EReal) 0) S := by simp
    _ ≤ upperAdd (overlineSigma 𝒮 j (fun _ ↦ (B : EReal)) S) (overlineSigma 𝒮 j (fun _ ↦ 0) S) :=
      overlineSigma_upperAdd_le 𝒮 j _ _ S
    _ ≤ upperAdd (B : EReal) (overlineSigma 𝒮 j (fun _ ↦ 0) S) :=
      upperAdd_le_upperAdd (overlineSigma_le_of_const_on_condSpace fun _ _ ↦ rfl) le_rfl
    _ = ⊥ := by rw [h0_bot]; simp

lemma holdsAE_propertyL_of_assumptionLAE {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮) (j : ℕ) :
    HoldsAE 𝒮 (fun S ↦ PropertyL 𝒮 S j) := by
  refine isNullSet_subset ?_ hLAE.2
  rintro S ⟨⟨hS, hnL⟩, _⟩
  exact ⟨hS, j, hnL⟩

lemma holdsAE_underlineSigma_le_overlineSigma {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    (j : ℕ) (f : (ℕ → ℝ) → EReal) :
    HoldsAE 𝒮 (fun S ↦ underlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j f S) :=
  holdsAE_mono (fun _ _ hL ↦ underlineSigma_le_overlineSigma_of_propertyL hL f)
    (holdsAE_propertyL_of_assumptionLAE hLAE j)

/-- Under global continuity from below `PropertyL0 𝒮`, the complement `𝒮.carrier \ M` of any
`Ī`-null set `M` satisfies `Ī(1_{𝒮 \ M}) = 1`. -/
theorem overlineI0_indicator_compl_eq_one_of_propertyL0 {𝒮 : TrajectorySpace}
    (hL0 : PropertyL0 𝒮) {M : Set (ℕ → ℝ)} (hM : IsNullSet 𝒮 M) :
    overlineI0 𝒮 (indicatorEReal (𝒮.carrier \ M)) = 1 := by
  have h1_carrier : overlineI0 𝒮 (indicatorEReal 𝒮.carrier) = 1 := by
    refine le_antisymm (overlineI0_indicator_carrier_le_one 𝒮) ?_
    calc
      (1 : EReal) = overlineSigma0 𝒮 (fun _ ↦ 1) := by
        rw [overlineSigma0_def]
        simpa using (overlineSigma_portfolioVal_eq_of_propertyL hL0 1
          (isCondPortfolio_zero 𝒮 _ 0) (nf := 0)).symm
      _ ≤ overlineSigma0 𝒮 (indicatorEReal 𝒮.carrier) :=
        overlineSigma_mono_on_condSpace fun T hT ↦ by
          have hmem : T ∈ 𝒮 := by simpa using hT
          simp [hmem]
      _ ≤ overlineI0 𝒮 (indicatorEReal 𝒮.carrier) := overlineSigma_le_overlineI 𝒮 0 _ _
  refine le_antisymm ?_ ?_
  · exact (overlineI_mono (fun T _ ↦ indicatorEReal_mono sdiff_subset T) _).trans
      (overlineI0_indicator_carrier_le_one 𝒮)
  · have hM0 : overlineI0 𝒮 (indicatorEReal M) = 0 := by
      rwa [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def] at hM
    calc
      (1 : EReal) = overlineI0 𝒮 (indicatorEReal 𝒮.carrier) := h1_carrier.symm
      _ ≤ overlineI0 𝒮 (fun T ↦ upperAdd (indicatorEReal (𝒮.carrier \ M) T)
            (indicatorEReal M T)) := by
        refine overlineI_mono_on_condSpace fun T hT ↦ ?_
        have hmem : T ∈ 𝒮.carrier := by simpa using hT
        by_cases hm : T ∈ M <;> simp [hmem, hm]
      _ ≤ upperAdd (overlineI0 𝒮 (indicatorEReal (𝒮.carrier \ M)))
            (overlineI0 𝒮 (indicatorEReal M)) :=
        overlineI_upperAdd_le 𝒮 0 (fun T _ ↦ indicatorEReal_nonneg _ T)
          (fun T _ ↦ indicatorEReal_nonneg _ T)
      _ = overlineI0 𝒮 (indicatorEReal (𝒮.carrier \ M)) := by rw [hM0, upperAdd_zero]

lemma not_isNullSet_carrier_of_propertyL0 {𝒮 : TrajectorySpace} (hL0 : PropertyL0 𝒮) :
    ¬ IsNullSet 𝒮 𝒮.carrier := by
  intro hnull
  have h1 := overlineI0_indicator_compl_eq_one_of_propertyL0 hL0 (isNullSet_empty 𝒮)
  rw [sdiff_empty] at h1
  rw [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def] at hnull
  rw [hnull] at h1
  exact zero_ne_one h1

/-- If `f` is constant on `condSpace 𝒮 S j` and `j ≤ k`, then
`σ̄_k f(S) ≤ f(S) ≤ σ̲_k f(S)`. -/
theorem overlineSigma_le_and_le_underlineSigma_of_const {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    {j k : ℕ} (hjk : j ≤ k) {f : (ℕ → ℝ) → EReal}
    (hconst : ∀ T ∈ condSpace 𝒮 S j, f T = f S) :
    overlineSigma 𝒮 k f S ≤ f S ∧ f S ≤ underlineSigma 𝒮 k f S := by
  have hck : ∀ T ∈ condSpace 𝒮 S k, f T = f S := fun T hT ↦ hconst T (condSpace_mono hjk hT)
  exact ⟨overlineSigma_le_of_const_on_condSpace hck, le_underlineSigma_of_const_on_condSpace hck⟩

/-- Under `PropertyL 𝒮 S k` (`j ≤ k`), if `f` is constant on `condSpace 𝒮 S j`, then
`σ̲_k f(S) = f(S) = σ̄_k f(S)`. -/
theorem overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL {𝒮 : TrajectorySpace}
    {S : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) (hLk : PropertyL 𝒮 S k) {f : (ℕ → ℝ) → EReal}
    (hconst : ∀ T ∈ condSpace 𝒮 S j, f T = f S) :
    underlineSigma 𝒮 k f S = f S ∧ overlineSigma 𝒮 k f S = f S := by
  rcases overlineSigma_le_and_le_underlineSigma_of_const hjk hconst with ⟨hle1, hle2⟩
  have hle3 := underlineSigma_le_overlineSigma_of_propertyL hLk f
  exact ⟨le_antisymm (hle3.trans hle1) hle2, le_antisymm hle1 (hle2.trans hle3)⟩

/-- Absorption of earlier conditional integrals (`j ≤ k`) under `PropertyL 𝒮 S k`. -/
theorem overlineSigma_overlineSigma_of_le_of_propertyL {𝒮 : TrajectorySpace} {S : ℕ → ℝ}
    {j k : ℕ} (hjk : j ≤ k) (hLk : PropertyL 𝒮 S k) (f : (ℕ → ℝ) → EReal) :
    overlineSigma 𝒮 k (overlineSigma 𝒮 j f) S = overlineSigma 𝒮 j f S ∧
    underlineSigma 𝒮 k (overlineSigma 𝒮 j f) S = overlineSigma 𝒮 j f S ∧
    overlineSigma 𝒮 k (underlineSigma 𝒮 j f) S = underlineSigma 𝒮 j f S ∧
    underlineSigma 𝒮 k (underlineSigma 𝒮 j f) S = underlineSigma 𝒮 j f S := by
  obtain ⟨hu1, ho1⟩ := overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL hjk hLk
    (fun T hT ↦ overlineSigma_eq_of_mem_condSpace hT)
  obtain ⟨hu2, ho2⟩ := overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL hjk hLk
    (fun T hT ↦ underlineSigma_eq_of_mem_condSpace hT)
  exact ⟨ho1, hu1, ho2, hu2⟩

/-- Additivity and finiteness of `overlineSigma` and `underlineSigma` at node `(S, j)` when
`PropertyL 𝒮 S j` holds and `σ̄_j f(S) - σ̲_j f(S) = 0 = σ̄_j g(S) - σ̲_j g(S)`. -/
theorem overlineSigma_upperAdd_eq_of_integrable_at {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hL : PropertyL 𝒮 S j) {f g : (ℕ → ℝ) → EReal}
    (hf : upperSub (overlineSigma 𝒮 j f S) (underlineSigma 𝒮 j f S) = 0)
    (hg : upperSub (overlineSigma 𝒮 j g S) (underlineSigma 𝒮 j g S) = 0) :
    overlineSigma 𝒮 j f S ≠ ⊤ ∧ overlineSigma 𝒮 j f S ≠ ⊥ ∧
    overlineSigma 𝒮 j g S ≠ ⊤ ∧ overlineSigma 𝒮 j g S ≠ ⊥ ∧
    overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S =
      upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) ∧
    underlineSigma 𝒮 j (fun T ↦ f T + g T) S =
      upperAdd (underlineSigma 𝒮 j f S) (underlineSigma 𝒮 j g S) := by
  rcases upperSub_eq_zero_iff.mp hf with ⟨hfeq, hft, hfb⟩
  rcases upperSub_eq_zero_iff.mp hg with ⟨hgeq, hgt, hgb⟩
  refine ⟨hft, hfb, hgt, hgb, ?_, ?_⟩
  · refine le_antisymm (overlineSigma_upperAdd_le 𝒮 j f g S) ?_
    calc
      upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) =
          underlineSigma 𝒮 j f S + underlineSigma 𝒮 j g S := by
        rw [← hfeq, ← hgeq, upperAdd_eq_add_of_ne_bot hfb hgb]
      _ ≤ underlineSigma 𝒮 j (fun T ↦ f T + g T) S := le_underlineSigma_add 𝒮 j f g S
      _ ≤ underlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S :=
        underlineSigma_mono_of_condAE_le (holdsCondAE_of_forall fun T _ ↦ add_le_upperAdd _ _)
      _ ≤ overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S :=
        underlineSigma_le_overlineSigma_of_propertyL hL _
  · refine le_antisymm ?_ ?_
    · calc
        underlineSigma 𝒮 j (fun T ↦ f T + g T) S ≤
            overlineSigma 𝒮 j (fun T ↦ f T + g T) S :=
          underlineSigma_le_overlineSigma_of_propertyL hL _
        _ ≤ overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S :=
          overlineSigma_mono_on_condSpace fun T _ ↦ add_le_upperAdd _ _
        _ ≤ upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) :=
          overlineSigma_upperAdd_le 𝒮 j f g S
        _ = upperAdd (underlineSigma 𝒮 j f S) (underlineSigma 𝒮 j g S) := by rw [hfeq, hgeq]
    · rw [← hfeq, ← hgeq, upperAdd_eq_add_of_ne_bot hfb hgb, hfeq, hgeq]
      exact le_underlineSigma_add 𝒮 j f g S

/-- Real scalar homogeneity of `overlineSigma` and `underlineSigma` at node `(S, j)` when
`PropertyL 𝒮 S j` holds and `σ̄_j f(S) - σ̲_j f(S) = 0`. -/
theorem overlineSigma_smul_eq_of_integrable_at {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hL : PropertyL 𝒮 S j) {f : (ℕ → ℝ) → EReal}
    (hf : upperSub (overlineSigma 𝒮 j f S) (underlineSigma 𝒮 j f S) = 0) (c : ℝ) :
    overlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S = (c : EReal) * overlineSigma 𝒮 j f S ∧
    underlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S = (c : EReal) * underlineSigma 𝒮 j f S := by
  rcases upperSub_eq_zero_iff.mp hf with ⟨hfeq, _, _⟩
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.mpr hc
    have hfun1 : (fun T ↦ (c : EReal) * f T) = fun T ↦ ((-c : ℝ) : EReal) * (-f T) := by
      ext T; rw [EReal.coe_neg, neg_mul_neg]
    have ho : overlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S =
        (c : EReal) * overlineSigma 𝒮 j f S := by
      rw [hfun1, overlineSigma_smul_of_pos 𝒮 j hpos, overlineSigma_neg, EReal.coe_neg, neg_mul_neg,
        hfeq]
    have hu : underlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S =
        (c : EReal) * underlineSigma 𝒮 j f S := by
      rw [underlineSigma_def]
      have hfun2 : (fun T ↦ -((c : EReal) * f T)) = fun T ↦ ((-c : ℝ) : EReal) * f T := by
        ext T; rw [EReal.coe_neg, neg_mul]
      rw [hfun2, overlineSigma_smul_of_pos 𝒮 j hpos, EReal.coe_neg, neg_mul, neg_neg, hfeq]
    exact ⟨ho, hu⟩
  · simp [overlineSigma_zero_eq_zero_of_propertyL hL, underlineSigma_def]
  · refine ⟨overlineSigma_smul_of_pos 𝒮 j hc f S, ?_⟩
    rw [underlineSigma_def]
    have hfun : (fun T ↦ -((c : EReal) * f T)) = fun T ↦ (c : EReal) * (-f T) := by
      ext T; rw [mul_neg]
    rw [hfun, overlineSigma_smul_of_pos 𝒮 j hc, overlineSigma_neg, mul_neg, neg_neg]

/-! ### Supermartingale, submartingale, and martingale definitions -/

/-- A sequence `(f_j)_{j ≥ 0}` of `EReal`-valued functions is a trajectorial supermartingale on `𝒮`
if it is non-anticipative and `σ̄_j f_{j + 1} ≤ f_j` a.e. for every `j`. -/
@[expose] def IsSupermartingale (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → EReal) : Prop :=
  IsNonAnticipativeSeq 𝒮 f ∧ ∀ j, HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j (f (j + 1)) S ≤ f j S)

lemma isSupermartingale_def (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → EReal) :
    IsSupermartingale 𝒮 f ↔
      IsNonAnticipativeSeq 𝒮 f ∧
        ∀ j, HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j (f (j + 1)) S ≤ f j S) := Iff.rfl

/-- A sequence `(f_j)_{j ≥ 0}` of `EReal`-valued functions is a trajectorial submartingale on `𝒮`
if it is non-anticipative and `f_j ≤ σ̲_j f_{j + 1}` a.e. for every `j`. -/
@[expose] def IsSubmartingale (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → EReal) : Prop :=
  IsNonAnticipativeSeq 𝒮 f ∧ ∀ j, HoldsAE 𝒮 (fun S ↦ f j S ≤ underlineSigma 𝒮 j (f (j + 1)) S)

lemma isSubmartingale_def (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → EReal) :
    IsSubmartingale 𝒮 f ↔
      IsNonAnticipativeSeq 𝒮 f ∧
        ∀ j, HoldsAE 𝒮 (fun S ↦ f j S ≤ underlineSigma 𝒮 j (f (j + 1)) S) := Iff.rfl

/-- A sequence `(f_j)_{j ≥ 0}` of `EReal`-valued functions is a trajectorial martingale on `𝒮`
if it is non-anticipative and `σ̲_j f_{j + 1} = f_j ∧ σ̄_j f_{j + 1} = f_j` a.e. for every `j`. -/
@[expose] def IsMartingale (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → EReal) : Prop :=
  IsNonAnticipativeSeq 𝒮 f ∧
    ∀ j, HoldsAE 𝒮 (fun S ↦ underlineSigma 𝒮 j (f (j + 1)) S = f j S ∧
      overlineSigma 𝒮 j (f (j + 1)) S = f j S)

lemma isMartingale_def (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → EReal) :
    IsMartingale 𝒮 f ↔
      IsNonAnticipativeSeq 𝒮 f ∧
        ∀ j, HoldsAE 𝒮 (fun S ↦ underlineSigma 𝒮 j (f (j + 1)) S = f j S ∧
          overlineSigma 𝒮 j (f (j + 1)) S = f j S) := Iff.rfl

lemma IsMartingale.isSupermartingale {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → EReal}
    (hf : IsMartingale 𝒮 f) :
    IsSupermartingale 𝒮 f :=
  ⟨hf.1, fun j ↦ holdsAE_mono (fun _ _ h ↦ h.2.le) (hf.2 j)⟩

lemma IsMartingale.isSubmartingale {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → EReal}
    (hf : IsMartingale 𝒮 f) :
    IsSubmartingale 𝒮 f :=
  ⟨hf.1, fun j ↦ holdsAE_mono (fun _ _ h ↦ h.1.symm.le) (hf.2 j)⟩

lemma IsMartingale.isCondIntegrable_succ {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → EReal}
    (hf : IsMartingale 𝒮 f) (j : ℕ) :
    IsCondIntegrable 𝒮 j (f (j + 1)) :=
  holdsAE_mono (fun _ _ h ↦ h.1.trans h.2.symm) (hf.2 j)

lemma isSubmartingale_iff_neg_isSupermartingale {𝒮 : TrajectorySpace}
    {f : ℕ → (ℕ → ℝ) → EReal} :
    IsSubmartingale 𝒮 f ↔ IsSupermartingale 𝒮 (fun j S ↦ -f j S) := by
  constructor
  · rintro ⟨hna, hsub⟩
    refine ⟨fun i S hS T hT ↦ congr_arg Neg.neg (hna i S hS T hT), fun j ↦ ?_⟩
    refine holdsAE_mono (fun S _ hle ↦ ?_) (hsub j)
    rw [overlineSigma_neg]
    exact EReal.neg_le_neg_iff.mpr hle
  · rintro ⟨hna, hsup⟩
    refine ⟨fun i S hS T hT ↦ neg_inj.mp (hna i S hS T hT), fun j ↦ ?_⟩
    refine holdsAE_mono (fun S _ hle ↦ ?_) (hsup j)
    rw [overlineSigma_neg, EReal.neg_le_neg_iff] at hle
    exact hle

/-- Under `AssumptionLAE 𝒮`, any sequence that is both a supermartingale and a submartingale is a
martingale. -/
theorem isMartingale_of_isSupermartingale_of_isSubmartingale {𝒮 : TrajectorySpace}
    (hLAE : AssumptionLAE 𝒮) {f : ℕ → (ℕ → ℝ) → EReal}
    (hsup : IsSupermartingale 𝒮 f) (hsub : IsSubmartingale 𝒮 f) :
    IsMartingale 𝒮 f := by
  refine ⟨hsup.1, fun j ↦ ?_⟩
  have h12 := holdsAE_and (hsup.2 j) (hsub.2 j)
  have h123 := holdsAE_and h12 (holdsAE_underlineSigma_le_overlineSigma hLAE j (f (j + 1)))
  refine holdsAE_mono (fun S _ ⟨⟨h_up, h_lo⟩, h_le⟩ ↦ ?_) h123
  exact ⟨le_antisymm (h_le.trans h_up) h_lo, le_antisymm h_up (h_lo.trans h_le)⟩

/-! ### Conditional tower inequality and martingale corollaries -/

/-- Conditional tower inequality for `overlineSigma`: for `j ≤ k`,
`σ̄_j (σ̄_k f)(S) ≤ σ̄_j f(S)`. -/
theorem overlineSigma_overlineSigma_le {𝒮 : TrajectorySpace} {j k : ℕ} (hjk : j ≤ k)
    (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j (overlineSigma 𝒮 k f) S ≤ overlineSigma 𝒮 j f S := by
  rw [overlineSigma_def (j := j) (f := f)]
  refine le_sInf ?_
  rintro c ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, rfl⟩
  let n0' := max k (max j n0)
  let H0_tr : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < max j n0 then H0 i U else 0
  have hnp_trunc : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m)
      (fun i U ↦ if i < k then H m i U else 0) :=
    fun m ↦ (hnp m).truncate hjk
  have hpoint : ∀ T ∈ condSpace 𝒮 S j,
      overlineSigma 𝒮 k f T ≤
        upperAdd (portfolioVal V0 H0_tr j k T : EReal)
          (nonnegSeries (fun m ↦
            liminfPortfolio (V m) (fun i U ↦ if i < k then H m i U else 0) j T)) := by
    intro T hT
    have hcp0_k : IsCondPortfolio 𝒮 T k H0_tr := (hcp0.truncate _).mono hjk hT
    have hnp_k : ∀ m, IsNonnegCondPortfolio 𝒮 T k (portfolioVal (V m) (H m) j k T) (H m) :=
      fun m ↦ (hnp m).shift hjk hT
    have hcov_k : ∀ U ∈ condSpace 𝒮 T k,
        f U ≤ upperAdd
          (portfolioVal (portfolioVal V0 H0_tr j k T) H0_tr k n0' U : EReal)
          (nonnegSeries (fun m ↦
            liminfPortfolio (portfolioVal (V m) (H m) j k T) (H m) k U)) := by
      intro U hU
      have hU_S : U ∈ condSpace 𝒮 S j :=
        (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT) hU
      refine (hcov U hU_S).trans_eq ?_
      have hv0_eq : portfolioVal V0 H0_tr j k T = portfolioVal V0 H0_tr j k U :=
        portfolioVal_congr_on_condSpace (hcp0.truncate _) V0 hT hU_S (fun i hi ↦ (hU.2 i hi).symm)
      rw [hv0_eq, ← portfolioVal_split V0 H0_tr hjk (le_max_left k (max j n0)) U,
        portfolioVal_truncate_max V0 H0 (le_max_right k (max j n0)) U]
      congr 2; ext m
      have hvm_eq : portfolioVal (V m) (H m) j k U = portfolioVal (V m) (H m) j k T :=
        portfolioVal_congr_on_condSpace (hnp m).1 (V m) hU_S hT hU.2
      rw [liminfPortfolio_shift (V m) (H m) hjk U, hvm_eq]
    have hsig_k : overlineSigma 𝒮 k f T ≤
        upperAdd (portfolioVal V0 H0_tr j k T : EReal)
          (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j k T : EReal))) :=
      by
        rw [overlineSigma_def]
        exact sInf_le ⟨portfolioVal V0 H0_tr j k T, H0_tr, n0',
          fun m ↦ portfolioVal (V m) (H m) j k T, H, hcp0_k, hnp_k, hcov_k, rfl⟩
    refine hsig_k.trans_eq ?_
    congr 2; ext m
    exact (liminfPortfolio_eq_of_truncate (V m) (H m) hjk T).symm
  rw [overlineSigma_def]
  exact sInf_le ⟨V0, H0_tr, k, V, fun m i U ↦ if i < k then H m i U else 0,
    hcp0.truncate _, hnp_trunc, hpoint, rfl⟩

/-- Dual conditional tower inequality for `underlineSigma`: for `j ≤ k`,
`σ̲_j f(S) ≤ σ̲_j (σ̲_k f)(S)`. -/
theorem le_underlineSigma_underlineSigma {𝒮 : TrajectorySpace} {j k : ℕ} (hjk : j ≤ k)
    (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    underlineSigma 𝒮 j f S ≤ underlineSigma 𝒮 j (underlineSigma 𝒮 k f) S := by
  rw [underlineSigma_def, underlineSigma_def]
  have hfun : (fun T ↦ -underlineSigma 𝒮 k f T) = overlineSigma 𝒮 k (fun U ↦ -f U) := by
    ext T; rw [underlineSigma_def, neg_neg]
  rw [hfun, EReal.neg_le_neg_iff]
  exact overlineSigma_overlineSigma_le hjk (fun U ↦ -f U) S

lemma tower_sandwich_ae {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮) {j k : ℕ} (hjk : j ≤ k)
    (f : (ℕ → ℝ) → EReal) :
    HoldsAE 𝒮 (fun S ↦
      underlineSigma 𝒮 j f S ≤ underlineSigma 𝒮 j (underlineSigma 𝒮 k f) S ∧
      underlineSigma 𝒮 j (underlineSigma 𝒮 k f) S ≤ underlineSigma 𝒮 j (overlineSigma 𝒮 k f) S ∧
      underlineSigma 𝒮 j (overlineSigma 𝒮 k f) S ≤ overlineSigma 𝒮 j (overlineSigma 𝒮 k f) S ∧
      overlineSigma 𝒮 j (overlineSigma 𝒮 k f) S ≤ overlineSigma 𝒮 j f S) := by
  have h1 := holdsAE_underlineSigma_le_overlineSigma hLAE k f
  have h2 := underlineSigma_mono_of_ae_le j h1
  have h3 := holdsAE_underlineSigma_le_overlineSigma hLAE j (overlineSigma 𝒮 k f)
  refine holdsAE_mono (fun S _ ⟨h_mid1, h_mid2⟩ ↦ ?_) (holdsAE_and h2 h3)
  exact ⟨le_underlineSigma_underlineSigma hjk f S, h_mid1, h_mid2,
    overlineSigma_overlineSigma_le hjk f S⟩

/-- For any function `f`, the sequence `(σ̄_j f)_{j ≥ 0}` is a trajectorial supermartingale. -/
theorem isSupermartingale_overlineSigma (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    IsSupermartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) :=
  ⟨fun j ↦ hasMaturity_overlineSigma 𝒮 j f,
    fun j ↦ holdsAE_of_forall fun S _ ↦ overlineSigma_overlineSigma_le (Nat.le_succ j) f S⟩

/-- For any function `f`, the sequence `(σ̲_j f)_{j ≥ 0}` is a trajectorial submartingale. -/
theorem isSubmartingale_underlineSigma (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    IsSubmartingale 𝒮 (fun j S ↦ underlineSigma 𝒮 j f S) :=
  ⟨fun j ↦ hasMaturity_underlineSigma 𝒮 j f,
    fun j ↦ holdsAE_of_forall fun S _ ↦ le_underlineSigma_underlineSigma (Nat.le_succ j) f S⟩

/-- Under `AssumptionLAE 𝒮`, if `f` is conditionally integrable at every `j ≥ 0`, then
`(σ̄_j f)_{j ≥ 0}` is a trajectorial martingale. -/
theorem isMartingale_overlineSigma_of_condIntegrable {𝒮 : TrajectorySpace}
    (hLAE : AssumptionLAE 𝒮) {f : (ℕ → ℝ) → EReal}
    (hint : ∀ j, IsCondIntegrable 𝒮 j f) :
    IsMartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) := by
  refine ⟨fun j ↦ hasMaturity_overlineSigma 𝒮 j f, fun j ↦ ?_⟩
  have hsand := tower_sandwich_ae hLAE (Nat.le_succ j) f
  refine holdsAE_mono (fun S _ ⟨⟨h1, h2, h3, h4⟩, hint_j⟩ ↦ ?_) (holdsAE_and hsand (hint j))
  have hlow : overlineSigma 𝒮 j f S ≤ underlineSigma 𝒮 j (overlineSigma 𝒮 (j + 1) f) S :=
    hint_j ▸ h1.trans h2
  exact ⟨le_antisymm (h3.trans h4) hlow, le_antisymm h4 (hlow.trans h3)⟩

private lemma exists_of_holdsAE {𝒮 : TrajectorySpace} (hL0 : PropertyL0 𝒮)
    {P : (ℕ → ℝ) → Prop} (hP : HoldsAE 𝒮 P) :
    ∃ S ∈ 𝒮, P S := by
  by_contra hnone; push Not at hnone
  refine not_isNullSet_carrier_of_propertyL0 hL0 (isNullSet_subset ?_ hP)
  rintro T ⟨hT, _⟩
  exact ⟨hT, hnone T hT⟩

/-- Under `AssumptionLAE 𝒮`, if `f` is globally integrable with finite value (`σ̄_0 f - σ̲_0 f = 0`)
and `Ī_0 = σ̄_0` on nonnegative functions of finite maturity, then `(σ̄_j f)_{j ≥ 0}` is a
trajectorial martingale. -/
theorem isMartingale_overlineSigma_of_integrable {𝒮 : TrajectorySpace}
    (hLAE : AssumptionLAE 𝒮) {f : (ℕ → ℝ) → EReal}
    (hint0 : upperSub (overlineSigma0 𝒮 f) (underlineSigma0 𝒮 f) = 0)
    (hI_eq_sig : ∀ g : (ℕ → ℝ) → EReal, (∀ S ∈ 𝒮, 0 ≤ g S) → IsFiniteMaturity 𝒮 g →
      overlineI0 𝒮 g = overlineSigma0 𝒮 g) :
    IsMartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) := by
  by_cases hne : 𝒮.carrier.Nonempty
  · refine isMartingale_overlineSigma_of_condIntegrable hLAE fun k ↦ ?_
    rcases upperSub_eq_zero_iff.mp hint0 with ⟨heq0, hft0, hfb0⟩
    rcases exists_of_holdsAE hLAE.1 (tower_sandwich_ae hLAE (Nat.zero_le k) f)
      with ⟨S₁, hS₁, h1, h2, h3, h4⟩
    rw [underlineSigma_zero_eq hS₁, underlineSigma_zero_eq hS₁] at h1
    rw [underlineSigma_zero_eq hS₁, underlineSigma_zero_eq hS₁] at h2
    rw [underlineSigma_zero_eq hS₁, overlineSigma_zero_eq hS₁] at h3
    rw [overlineSigma_zero_eq hS₁, overlineSigma_zero_eq hS₁] at h4
    have huu : underlineSigma0 𝒮 (underlineSigma 𝒮 k f) = overlineSigma0 𝒮 f :=
      le_antisymm ((h2.trans h3).trans h4) (heq0 ▸ h1)
    have huo : underlineSigma0 𝒮 (overlineSigma 𝒮 k f) = overlineSigma0 𝒮 f :=
      le_antisymm (h3.trans h4) (huu ▸ h2)
    have hoo : overlineSigma0 𝒮 (overlineSigma 𝒮 k f) = overlineSigma0 𝒮 f :=
      le_antisymm h4 (huo ▸ h3)
    rcases exists_of_holdsAE hLAE.1
      (tower_sandwich_ae hLAE (Nat.zero_le k) (fun T ↦ -f T)) with ⟨S₂, hS₂, hn1, hn2, hn3, hn4⟩
    rw [underlineSigma_zero_eq hS₂, underlineSigma_zero_eq hS₂] at hn1
    rw [underlineSigma_zero_eq hS₂, underlineSigma_zero_eq hS₂] at hn2
    rw [underlineSigma_zero_eq hS₂, overlineSigma_zero_eq hS₂] at hn3
    rw [overlineSigma_zero_eq hS₂, overlineSigma_zero_eq hS₂] at hn4
    have hneg_o : overlineSigma0 𝒮 (fun T ↦ -f T) = -underlineSigma0 𝒮 f := by
      rw [underlineSigma0_def, underlineSigma_def, overlineSigma0_def, neg_neg]
    have hneg_u : underlineSigma0 𝒮 (fun T ↦ -f T) = -overlineSigma0 𝒮 f := by
      rw [underlineSigma0_def, underlineSigma_def, overlineSigma0_def]; simp
    have h_neg_eq : underlineSigma0 𝒮 (fun T ↦ -f T) = overlineSigma0 𝒮 (fun T ↦ -f T) := by
      rw [hneg_u, hneg_o, heq0]
    have h_neg_huo : underlineSigma0 𝒮 (overlineSigma 𝒮 k (fun T ↦ -f T)) =
        overlineSigma0 𝒮 (fun T ↦ -f T) :=
      le_antisymm (hn3.trans hn4) (h_neg_eq ▸ hn1.trans hn2)
    have h_neg_hoo : overlineSigma0 𝒮 (overlineSigma 𝒮 k (fun T ↦ -f T)) =
        overlineSigma0 𝒮 (fun T ↦ -f T) :=
      le_antisymm hn4 (h_neg_huo ▸ hn3)
    have hf1_int : upperSub (overlineSigma0 𝒮 (overlineSigma 𝒮 k f))
        (underlineSigma0 𝒮 (overlineSigma 𝒮 k f)) = 0 := by
      rw [hoo, huo]; exact upperSub_self_of_ne_top_of_ne_bot hft0 hfb0
    have hf2_fun : (fun T ↦ -underlineSigma 𝒮 k f T) = overlineSigma 𝒮 k (fun T ↦ -f T) := by
      ext T; rw [underlineSigma_def, neg_neg]
    have hf2_int : upperSub (overlineSigma0 𝒮 (fun T ↦ -underlineSigma 𝒮 k f T))
        (underlineSigma0 𝒮 (fun T ↦ -underlineSigma 𝒮 k f T)) = 0 := by
      rw [hf2_fun, h_neg_hoo, h_neg_huo, hneg_o, ← heq0]
      exact upperSub_self_of_ne_top_of_ne_bot (by simpa using hfb0) (by simpa using hft0)
    have hlin := overlineSigma_upperAdd_eq_of_integrable_at hLAE.1 hf1_int hf2_int
    have hdiff0 : overlineSigma0 𝒮 (fun T ↦ upperSub (overlineSigma 𝒮 k f T)
        (underlineSigma 𝒮 k f T)) = 0 := by
      simp_rw [upperSub_def]
      change overlineSigma 𝒮 0 (fun T ↦ upperAdd (overlineSigma 𝒮 k f T)
        (-underlineSigma 𝒮 k f T)) _ = 0
      rw [hlin.2.2.2.2.1]
      change upperAdd (overlineSigma0 𝒮 (overlineSigma 𝒮 k f))
        (overlineSigma0 𝒮 (fun T ↦ -underlineSigma 𝒮 k f T)) = 0
      rw [hoo, hf2_fun, h_neg_hoo, hneg_o, ← heq0, ← upperSub_def]
      exact upperSub_self_of_ne_top_of_ne_bot hft0 hfb0
    let gpos : (ℕ → ℝ) → EReal := fun T ↦
      posPart (upperSub (overlineSigma 𝒮 k f T) (underlineSigma 𝒮 k f T))
    have hgpos_nonneg : ∀ T ∈ 𝒮, 0 ≤ gpos T := fun T _ ↦ posPart_nonneg _
    have hgpos_mat : IsFiniteMaturity 𝒮 gpos :=
      ⟨k, fun _ _ _ hT ↦ by
        dsimp only [gpos]
        rw [overlineSigma_eq_of_mem_condSpace hT, underlineSigma_eq_of_mem_condSpace hT]⟩
    have hae_ge : HoldsAE 𝒮 (fun T ↦
        0 ≤ upperSub (overlineSigma 𝒮 k f T) (underlineSigma 𝒮 k f T)) :=
      holdsAE_mono (fun _ _ hle ↦ nonneg_iff_of_upperSub.mpr hle)
        (holdsAE_underlineSigma_le_overlineSigma hLAE k f)
    have hsig_gpos : overlineSigma0 𝒮 gpos = 0 := by
      refine le_antisymm ?_ ?_
      · have hae_eq : HoldsAE 𝒮 (fun T ↦
            gpos T ≤ upperSub (overlineSigma 𝒮 k f T) (underlineSigma 𝒮 k f T)) :=
          holdsAE_mono (fun _ _ hge ↦ (posPart_of_nonneg hge).le) hae_ge
        rcases exists_of_holdsAE hLAE.1 (overlineSigma_mono_of_ae_le 0 hae_eq)
          with ⟨S₃, hS₃, hle3⟩
        rwa [overlineSigma_zero_eq hS₃, overlineSigma_zero_eq hS₃, hdiff0] at hle3
      · rw [overlineSigma0_def, ← overlineSigma_zero_eq_zero_of_propertyL hLAE.1]
        exact overlineSigma_mono_on_condSpace fun _ _ ↦ posPart_nonneg _
    have hI0_gpos : overlineI0 𝒮 gpos = 0 := (hI_eq_sig gpos hgpos_nonneg hgpos_mat).trans hsig_gpos
    have hnull_gpos : IsNullFn 𝒮 gpos := by
      rw [isNullFn_def, norm0_def, condNorm_eq_overlineI_of_nonneg fun _ _ ↦ posPart_nonneg _]
      exact hI0_gpos
    rw [isNullFn_iff_ae_eq_zero] at hnull_gpos
    have hae_both := holdsAE_and hnull_gpos (holdsAE_underlineSigma_le_overlineSigma hLAE k f)
    refine holdsAE_mono (fun T _ ⟨hgp0, hle⟩ ↦ ?_) hae_both
    have hsub_le : upperSub (overlineSigma 𝒮 k f T) (underlineSigma 𝒮 k f T) ≤ 0 :=
      posPart_eq_zero_iff.mp hgp0
    have hsub_ge : 0 ≤ upperSub (overlineSigma 𝒮 k f T) (underlineSigma 𝒮 k f T) :=
      nonneg_iff_of_upperSub.mpr hle
    exact (upperSub_eq_zero_iff.mp (le_antisymm hsub_le hsub_ge)).1.symm
  · rw [not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ S, S ∉ 𝒮 := fun S hS ↦ by
      rw [← mem_carrier_iff, hne] at hS; exact notMem_empty S hS
    exact ⟨fun _ S hS ↦ absurd hS (hnot S),
      fun _ ↦ holdsAE_of_forall fun S hS ↦ absurd hS (hnot S)⟩

/-! ### Canonical examples and martingale transforms -/

/-- Under `AssumptionLAE 𝒮`, for any `V : ℝ` and non-anticipative portfolio `H`, the portfolio
wealth process `M_j(S) = Π_{0, j}^{V, H}(S)` is a trajectorial martingale. -/
theorem isMartingale_portfolioVal_of_assumptionLAE {𝒮 : TrajectorySpace}
    (hLAE : AssumptionLAE 𝒮) (V : ℝ) {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H) :
    IsMartingale 𝒮 (fun j S ↦ (portfolioVal V H 0 j S : EReal)) := by
  refine ⟨fun j S hS T hT ↦ congr_arg Real.toEReal (hasMaturity_portfolioVal V hH j S hS T hT),
    fun j ↦ ?_⟩
  refine holdsAE_mono (fun S hS hL ↦ ?_) (holdsAE_propertyL_of_assumptionLAE hLAE j)
  have hcongr : ∀ T ∈ condSpace 𝒮 S j,
      (portfolioVal V H 0 (j + 1) T : EReal) =
        (portfolioVal (portfolioVal V H 0 j S) H j (j + 1) T : EReal) := by
    intro T hT; congr 1
    rw [portfolioVal_split V H (Nat.zero_le j) (Nat.le_succ j) T,
      hasMaturity_portfolioVal V hH j S hS T hT]
  have ho : overlineSigma 𝒮 j (fun T ↦ (portfolioVal V H 0 (j + 1) T : EReal)) S =
      (portfolioVal V H 0 j S : EReal) := by
    refine (le_antisymm
      (overlineSigma_mono_on_condSpace fun T hT ↦ (hcongr T hT).le)
      (overlineSigma_mono_on_condSpace fun T hT ↦ (hcongr T hT).ge)).trans ?_
    exact overlineSigma_portfolioVal_eq_of_propertyL hL _ (hH.isCondPortfolio S j)
  have hu : underlineSigma 𝒮 j (fun T ↦ (portfolioVal V H 0 (j + 1) T : EReal)) S =
      (portfolioVal V H 0 j S : EReal) := by
    refine (le_antisymm
      (underlineSigma_mono_of_condAE_le (holdsCondAE_of_forall fun T hT ↦ (hcongr T hT).le))
      (underlineSigma_mono_of_condAE_le (holdsCondAE_of_forall fun T hT ↦ (hcongr T hT).ge))).trans
      ?_
    exact underlineSigma_portfolioVal_eq_of_propertyL hL _ (hH.isCondPortfolio S j)
  exact ⟨hu, ho⟩

/-- Under `AssumptionLAE 𝒮`, the canonical coordinate process `T_j(S) = S j` is a trajectorial
martingale. -/
theorem isMartingale_coord_of_assumptionLAE {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮) :
    IsMartingale 𝒮 (fun j S ↦ (S j : EReal)) := by
  have hm := isMartingale_portfolioVal_of_assumptionLAE hLAE 𝒮.s0
    (H := fun _ _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
  have hval : ∀ j, ∀ S ∈ 𝒮, portfolioVal 𝒮.s0 (fun _ _ ↦ 1) 0 j S = S j := by
    intro j S hS; rw [← 𝒮.eval_zero hS]; exact portfolioVal_const_one (Nat.zero_le j) S
  refine ⟨fun j S hS T hT ↦ congr_arg Real.toEReal (hasMaturity_coord 𝒮 j S hS T hT), fun j ↦ ?_⟩
  refine holdsAE_mono (fun S hS ⟨hu, ho⟩ ↦ ?_) (hm.2 j)
  have hcongr_o : overlineSigma 𝒮 j (fun T ↦ (T (j + 1) : EReal)) S =
      overlineSigma 𝒮 j (fun T ↦ (portfolioVal 𝒮.s0 (fun _ _ ↦ 1) 0 (j + 1) T : EReal)) S :=
    le_antisymm
      (overlineSigma_mono_on_condSpace fun T hT ↦ by rw [hval (j + 1) T hT.1])
      (overlineSigma_mono_on_condSpace fun T hT ↦ by rw [hval (j + 1) T hT.1])
  have hcongr_u : underlineSigma 𝒮 j (fun T ↦ (T (j + 1) : EReal)) S =
      underlineSigma 𝒮 j (fun T ↦ (portfolioVal 𝒮.s0 (fun _ _ ↦ 1) 0 (j + 1) T : EReal)) S :=
    le_antisymm
      (underlineSigma_mono_of_condAE_le
        (holdsCondAE_of_forall fun T hT ↦ by rw [hval (j + 1) T hT.1]))
      (underlineSigma_mono_of_condAE_le
        (holdsCondAE_of_forall fun T hT ↦ by rw [hval (j + 1) T hT.1]))
  dsimp only at hu ho ⊢
  rw [hcongr_u, hcongr_o, hu, ho, hval j S hS]
  exact ⟨rfl, rfl⟩

/-- Discrete martingale transform
`g_j(S) = f_0(S) + ∑_{i = 0}^{j - 1} D_i(S) (f_{i + 1}(S) - f_i(S))` of a real-valued sequence `f`
by a predictable multiplier `D`. -/
def martingaleTransform (f D : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (S : ℕ → ℝ) : ℝ :=
  f 0 S + ∑ i ∈ Finset.range j, D i S * (f (i + 1) S - f i S)

lemma martingaleTransform_def (f D : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (S : ℕ → ℝ) :
    martingaleTransform f D j S =
      f 0 S + ∑ i ∈ Finset.range j, D i S * (f (i + 1) S - f i S) := by rfl

@[simp, grind =]
lemma martingaleTransform_zero (f D : ℕ → (ℕ → ℝ) → ℝ) (S : ℕ → ℝ) :
    martingaleTransform f D 0 S = f 0 S := by simp [martingaleTransform]

lemma martingaleTransform_succ (f D : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (S : ℕ → ℝ) :
    martingaleTransform f D (j + 1) S =
      martingaleTransform f D j S + D j S * (f (j + 1) S - f j S) := by
  rw [martingaleTransform, martingaleTransform, Finset.sum_range_succ, add_assoc]

lemma martingaleTransform_neg (f D : ℕ → (ℕ → ℝ) → ℝ) (j : ℕ) (S : ℕ → ℝ) :
    martingaleTransform (fun i T ↦ -f i T) D j S = -martingaleTransform f D j S := by
  simp only [martingaleTransform]
  have hsum : ∑ i ∈ Finset.range j, D i S * (-f (i + 1) S - -f i S) =
      -∑ i ∈ Finset.range j, D i S * (f (i + 1) S - f i S) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

lemma isNonAnticipativeSeq_martingaleTransform {𝒮 : TrajectorySpace} {f D : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f) (hD : IsNonAnticipativeSeq 𝒮 D) :
    IsNonAnticipativeSeq 𝒮 (martingaleTransform f D) := by
  intro j S hS T hT
  simp only [martingaleTransform]
  rw [hf 0 S hS T (condSpace_mono (Nat.zero_le j) hT)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rw [hD i S hS T (condSpace_mono (Nat.le_of_lt (Finset.mem_range.mp hi)) hT),
    hf (i + 1) S hS T (condSpace_mono hij hT),
    hf i S hS T (condSpace_mono (Nat.le_of_lt (Finset.mem_range.mp hi)) hT)]

/-- Supermartingale transform stability: if `(f_j)` is a real-valued supermartingale and `(D_j)` is
a non-anticipative sequence of nonnegative functions, then `(martingaleTransform f D j)` is a
supermartingale. -/
theorem isSupermartingale_transform {𝒮 : TrajectorySpace} {f D : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)))
    (hD : IsNonAnticipativeSeq 𝒮 D) (hD_nonneg : ∀ j, ∀ S ∈ 𝒮, 0 ≤ D j S) :
    IsSupermartingale 𝒮 (fun j S ↦ (martingaleTransform f D j S : EReal)) := by
  have hf_real : IsNonAnticipativeSeq 𝒮 f :=
    fun j S hS T hT ↦ EReal.coe_eq_coe_iff.mp (hf.1 j S hS T hT)
  have hg_na : IsNonAnticipativeSeq 𝒮 (martingaleTransform f D) :=
    isNonAnticipativeSeq_martingaleTransform hf_real hD
  refine ⟨fun j S hS T hT ↦ congr_arg Real.toEReal (hg_na j S hS T hT), fun j ↦ ?_⟩
  refine holdsAE_mono (fun S hS hle_f ↦ ?_) (hf.2 j)
  have h1 : overlineSigma 𝒮 j (fun T ↦ (martingaleTransform f D (j + 1) T : EReal)) S ≤
      upperAdd (overlineSigma 𝒮 j (fun T ↦ (martingaleTransform f D j T : EReal)) S)
        (overlineSigma 𝒮 j (fun T ↦ ((D j T * (f (j + 1) T - f j T) : ℝ) : EReal)) S) := by
    have hfun : (fun T ↦ (martingaleTransform f D (j + 1) T : EReal)) =
        fun T ↦ upperAdd (martingaleTransform f D j T : EReal)
          ((D j T * (f (j + 1) T - f j T) : ℝ) : EReal) := by
      ext T; rw [martingaleTransform_succ, upperAdd_coe]
    rw [hfun]
    exact overlineSigma_upperAdd_le 𝒮 j _ _ S
  have h2 : overlineSigma 𝒮 j (fun T ↦ (martingaleTransform f D j T : EReal)) S ≤
      (martingaleTransform f D j S : EReal) :=
    overlineSigma_le_of_const_on_condSpace fun T hT ↦
      congr_arg Real.toEReal (hg_na j S hS T hT)
  have h3 : overlineSigma 𝒮 j (fun T ↦ ((D j T * (f (j + 1) T - f j T) : ℝ) : EReal)) S ≤
      (D j S : EReal) * overlineSigma 𝒮 j (fun T ↦ ((f (j + 1) T - f j T : ℝ) : EReal)) S := by
    simpa [EReal.coe_mul] using
      overlineSigma_mul_const_le (f := fun T ↦ ((f (j + 1) T - f j T : ℝ) : EReal))
        (g := fun T ↦ (D j T : EReal))
        (fun T hT ↦ congr_arg Real.toEReal (hD j S hS T hT))
        (EReal.coe_nonneg.mpr (hD_nonneg j S hS)) (EReal.coe_ne_top _)
  have h4 : overlineSigma 𝒮 j (fun T ↦ ((f (j + 1) T - f j T : ℝ) : EReal)) S ≤
      upperAdd (overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S)
        (overlineSigma 𝒮 j (fun T ↦ ((-f j T : ℝ) : EReal)) S) := by
    have hfun : (fun T ↦ ((f (j + 1) T - f j T : ℝ) : EReal)) =
        fun T ↦ upperAdd (f (j + 1) T : EReal) ((-f j T : ℝ) : EReal) := by
      ext T; rw [upperAdd_coe, sub_eq_add_neg]
    rw [hfun]
    exact overlineSigma_upperAdd_le 𝒮 j _ _ S
  have h5 : overlineSigma 𝒮 j (fun T ↦ ((-f j T : ℝ) : EReal)) S ≤ ((-f j S : ℝ) : EReal) :=
    overlineSigma_le_of_const_on_condSpace fun T hT ↦
      congr_arg (fun x : ℝ ↦ ((-x : ℝ) : EReal)) (hf_real j S hS T hT)
  have hdiff_nonpos : overlineSigma 𝒮 j (fun T ↦ ((f (j + 1) T - f j T : ℝ) : EReal)) S ≤ 0 := by
    refine h4.trans ((upperAdd_le_upperAdd hle_f h5).trans ?_)
    dsimp only; rw [upperAdd_coe, add_neg_cancel, EReal.coe_zero]
  have hterm_nonpos :
      overlineSigma 𝒮 j (fun T ↦ ((D j T * (f (j + 1) T - f j T) : ℝ) : EReal)) S ≤ 0 :=
    h3.trans (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (hD_nonneg j S hS)) hdiff_nonpos)
  exact h1.trans ((upperAdd_le_upperAdd h2 hterm_nonpos).trans_eq (upperAdd_zero _))

/-- Submartingale transform stability: if `(f_j)` is a real-valued submartingale and `(D_j)` is
a non-anticipative sequence of nonnegative functions, then `(martingaleTransform f D j)` is a
submartingale. -/
theorem isSubmartingale_transform {𝒮 : TrajectorySpace} {f D : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsSubmartingale 𝒮 (fun j S ↦ (f j S : EReal)))
    (hD : IsNonAnticipativeSeq 𝒮 D) (hD_nonneg : ∀ j, ∀ S ∈ 𝒮, 0 ≤ D j S) :
    IsSubmartingale 𝒮 (fun j S ↦ (martingaleTransform f D j S : EReal)) := by
  rw [isSubmartingale_iff_neg_isSupermartingale] at hf ⊢
  have hneg : IsSupermartingale 𝒮 (fun j S ↦ ((-f j S : ℝ) : EReal)) := by
    simpa [EReal.coe_neg] using hf
  have htr := isSupermartingale_transform hneg hD hD_nonneg
  simpa [martingaleTransform_neg, EReal.coe_neg] using htr

/-- Stopped sequence `f_j^τ(S) = f_{min(τ(S), j)}(S)` along an `ℕ∞`-valued stopping time `τ`. -/
noncomputable def stoppedSeq {α : Type*} (f : ℕ → (ℕ → ℝ) → α) (τ : (ℕ → ℝ) → ℕ∞)
    (j : ℕ) (S : ℕ → ℝ) : α :=
  f (min (τ S) (j : ℕ∞)).toNat S

lemma stoppedSeq_def {α : Type*} (f : ℕ → (ℕ → ℝ) → α) (τ : (ℕ → ℝ) → ℕ∞)
    (j : ℕ) (S : ℕ → ℝ) :
    stoppedSeq f τ j S = f (min (τ S) (j : ℕ∞)).toNat S := by rfl

lemma stoppedSeq_eq_martingaleTransform (f : ℕ → (ℕ → ℝ) → ℝ) (τ : (ℕ → ℝ) → ℕ∞)
    (j : ℕ) (S : ℕ → ℝ) :
    stoppedSeq f τ j S =
      martingaleTransform f (stPortfolio τ (fun _ _ ↦ 1) (fun _ _ ↦ 0)) j S := by
  induction j with
  | zero => simp [stoppedSeq]
  | succ k ih =>
    rw [martingaleTransform_succ, ← ih]
    by_cases hlt : (k : ℕ∞) < τ S
    · have hle : ((k + 1 : ℕ) : ℕ∞) ≤ τ S := by
        induction hτ : τ S with
        | top => exact le_top
        | coe m =>
          rw [hτ, ENat.natCast_lt_natCast] at hlt
          exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hlt)
      have hm1 : (min (τ S) (k : ℕ∞)).toNat = k := by
        rw [min_eq_right hlt.le]; rfl
      have hm2 : (min (τ S) ((k + 1 : ℕ) : ℕ∞)).toNat = k + 1 := by
        rw [min_eq_right hle]; rfl
      rw [stPortfolio_of_lt hlt, stoppedSeq, stoppedSeq, hm1, hm2]
      ring
    · have hge : τ S ≤ (k : ℕ∞) := le_of_not_gt hlt
      have hge1 : τ S ≤ ((k + 1 : ℕ) : ℕ∞) :=
        hge.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ k))
      rw [stPortfolio_of_le hge, stoppedSeq, stoppedSeq, min_eq_left hge, min_eq_left hge1]
      ring

/-- Stopping an extended-real supermartingale along a trajectory-based stopping time yields a
supermartingale. -/
theorem isSupermartingale_stopped {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → EReal}
    (hf : IsSupermartingale 𝒮 f) {τ : (ℕ → ℝ) → ℕ∞} (hτ : IsStoppingTime 𝒮 τ) :
    IsSupermartingale 𝒮 (stoppedSeq f τ) := by
  refine ⟨fun j S hS T hT ↦ ?_, fun j ↦ ?_⟩
  · simp only [stoppedSeq_def]
    by_cases hlt : (j : ℕ∞) < τ S
    · have hltT : (j : ℕ∞) < τ T :=
        (hτ.lt_iff_lt_of_eq_upto hS hT.1 fun k hk ↦ (hT.2 k hk).symm).mp hlt
      rw [min_eq_right hlt.le, min_eq_right hltT.le, ENat.toNat_natCast]
      exact hf.1 j S hS T hT
    · have hle : τ S ≤ (j : ℕ∞) := le_of_not_gt hlt
      have heq : τ S = τ T := hτ.eq_of_eq_upto hS hT.1 (fun k hk ↦ (hT.2 k hk).symm) hle
      have hne : τ S ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top j))
      have hkj : (τ S).toNat ≤ j := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle
      rw [← heq, min_eq_left hle]
      exact hf.1 (τ S).toNat S hS T (condSpace_mono hkj hT)
  · refine holdsAE_mono (fun S hS hstep ↦ ?_) (hf.2 j)
    by_cases hlt : (j : ℕ∞) < τ S
    · have hS_eq : stoppedSeq f τ j S = f j S := by
        rw [stoppedSeq_def, min_eq_right hlt.le, ENat.toNat_natCast]
      rw [hS_eq]
      refine (overlineSigma_mono_on_condSpace fun T hT ↦ le_of_eq ?_).trans hstep
      have hltT : (j : ℕ∞) < τ T :=
        (hτ.lt_iff_lt_of_eq_upto hS hT.1 fun k hk ↦ (hT.2 k hk).symm).mp hlt
      have hle1 : ((j + 1 : ℕ) : ℕ∞) ≤ τ T := by
        cases hτT : τ T with
        | top => exact le_top
        | coe m =>
          rw [hτT, ENat.natCast_lt_natCast] at hltT
          exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hltT)
      rw [stoppedSeq_def, min_eq_right hle1, ENat.toNat_natCast]
    · have hle : τ S ≤ (j : ℕ∞) := le_of_not_gt hlt
      have hne : τ S ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (ENat.natCast_lt_top j))
      have hkj : (τ S).toNat ≤ j := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle
      have hle1 : τ S ≤ ((j + 1 : ℕ) : ℕ∞) :=
        hle.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ j))
      have hconst : ∀ T ∈ condSpace 𝒮 S j,
          stoppedSeq f τ (j + 1) T = stoppedSeq f τ j S := fun T hT ↦ by
        have heq : τ S = τ T := hτ.eq_of_eq_upto hS hT.1 (fun k hk ↦ (hT.2 k hk).symm) hle
        rw [stoppedSeq_def, stoppedSeq_def, ← heq, min_eq_left hle1, min_eq_left hle]
        exact hf.1 (τ S).toNat S hS T (condSpace_mono hkj hT)
      have hS1 : stoppedSeq f τ (j + 1) S = stoppedSeq f τ j S :=
        hconst S (self_mem_condSpace hS j)
      rw [← hS1]
      exact overlineSigma_le_of_const_on_condSpace fun T hT ↦ (hconst T hT).trans hS1.symm

end PaperLib.ProbabilityTheory.Superhedging
