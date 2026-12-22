/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GradientPath

/-!
# Algebraic Gradient Flows and Path-Sum Representations

Forman's algebraic gradient-flow operators on abstract simplicial complexes
`K : AbstractSimplicialComplex ι`, developed unconditionally under standard Lean axioms:

1. **Gradient lift, unpaired boundary, and alternating step operators**:
   `gradientLift`, `unpairedBoundary`, `downUpStep`, and `upDownStep`, together with single-cell
   evaluation formulas and nilpotency (`downUpStep_pow_eq_zero`, `upDownStep_pow_eq_zero`).
2. **Nilpotent inverse flows and path-sum representations**:
   `downUpFlow`, `upDownFlow`, `downUpCoeff`, `upDownCoeff`, and `morseBoundaryCoeff`, together
   with inverse-step identities, path-weight expansions (`downUpCoeff_eq_sum_downUpPath`,
   `upDownCoeff_eq_sum_upDownPath`, `morseBoundaryCoeff_eq_sum_morseBoundaryPath`), the algebraic
   relation `upDownFlow_eq_id_add_comp_downUpFlow`, and unpaired cell reductions.

## Main definitions

- `AbstractSimplicialComplex.gradientLift`, `AbstractSimplicialComplex.unpairedBoundary`:
  Forman's discrete gradient lift `V_q` and unpaired boundary operator `U_q` on ordered simplicial
  chains.
- `AbstractSimplicialComplex.downUpStep`, `AbstractSimplicialComplex.upDownStep`:
  the alternating step operators `U_q ∘ₗ V_q` and `V_q ∘ₗ U_q`.
- `AbstractSimplicialComplex.downUpFlow`, `AbstractSimplicialComplex.upDownFlow`:
  finite Neumann-series inverse flows to `id - downUpStep` and `id - upDownStep`.
- `AbstractSimplicialComplex.downUpCoeff`, `AbstractSimplicialComplex.upDownCoeff`,
  `AbstractSimplicialComplex.morseBoundaryCoeff`:
  single-cell flow matrix entries and discrete Morse boundary coefficients.

## Main results

- `AbstractSimplicialComplex.downUpStep_pow_eq_zero`,
  `AbstractSimplicialComplex.upDownStep_pow_eq_zero`:
  nilpotency of the alternating step operators on finite complexes.
- `AbstractSimplicialComplex.downUpFlow_id_sub_step`,
  `AbstractSimplicialComplex.id_sub_step_comp_downUpFlow`,
  `AbstractSimplicialComplex.upDownFlow_id_sub_step`,
  `AbstractSimplicialComplex.id_sub_step_comp_upDownFlow`:
  two-sided inverse identities for `id - downUpStep` and `id - upDownStep`.
- `AbstractSimplicialComplex.downUpCoeff_eq_sum_downUpPath`,
  `AbstractSimplicialComplex.upDownCoeff_eq_sum_upDownPath`,
  `AbstractSimplicialComplex.morseBoundaryCoeff_eq_sum_morseBoundaryPath`:
  path-sum representations over `DownUpPath`, `UpDownPath`, and `MorseBoundaryPath`.
- `AbstractSimplicialComplex.upDownFlow_eq_id_add_comp_downUpFlow`,
  `AbstractSimplicialComplex.downUpFlow_eq_self_of_support_not_lower`,
  `AbstractSimplicialComplex.upDownCoeff_eq_ite_of_not_upper`:
  intertwining relation between up-down and down-up flows and unpaired cell reductions.

## References

- R. Forman, *Morse theory for cell complexes*, Adv. Math. **134** (1998), 90–145,
  `doi:10.1006/aima.1997.1650`.
- M. Jöllenbeck and V. Welker, *Minimal resolutions via algebraic discrete Morse theory*,
  Mem. Amer. Math. Soc. **197** (2009), no. 923, `doi:10.1090/memo/0923`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2007,
  `doi:10.1007/978-3-540-71962-5`.
* Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions*,
  arXiv:2508.15736 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Partner lookups and algebraic helpers -/

section Flows

variable {ι : Type u}

private noncomputable def upperPartner (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (α : K.RealizationCell q) :
    Option (K.RealizationCell (q + 1)) := by
  classical
  exact if h : ∃ u ∈ V.pairs, u.lower = α.val then
    let u := Classical.choose h
    some ⟨u.upper, by rw [u.card_eq, (Classical.choose_spec h).2, α.property]⟩
  else none

private lemma upperPartner_eq_some_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {α : K.RealizationCell q}
    {β : K.RealizationCell (q + 1)} :
    upperPartner K V q α = some β ↔ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val := by
  classical
  unfold upperPartner
  split_ifs with h
  · constructor
    · intro hs
      have hspec := Classical.choose_spec h
      refine ⟨Classical.choose h, hspec.1, hspec.2, ?_⟩
      have hval := congrArg (fun x ↦ x.val.val) (Option.some.inj hs)
      simpa using hval
    · rintro ⟨u, hu, hlow, hup⟩
      have hspec := Classical.choose_spec h
      have hu_eq : Classical.choose h = u :=
        V.isMatching.eq_of_lower_eq hspec.1 hu (hspec.2.trans hlow.symm)
      have hval : (Classical.choose h).upper = β.val :=
        (congrArg PrimitiveVectorField.upper hu_eq).trans hup
      exact congrArg Option.some (RealizationCell.ext (congrArg Subtype.val hval))
  · constructor
    · intro hs; cases hs
    · rintro ⟨u, hu, hlow, _⟩; exact (h ⟨u, hu, hlow⟩).elim

private lemma upperPartner_eq_none_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {α : K.RealizationCell q} :
    upperPartner K V q α = none ↔ ∀ u ∈ V.pairs, u.lower ≠ α.val := by
  classical
  unfold upperPartner
  split_ifs with h
  · constructor
    · intro hn; cases hn
    · intro hall; obtain ⟨u, hu, hlow⟩ := h; exact (hall u hu hlow).elim
  · exact ⟨fun _ u hu hlow ↦ h ⟨u, hu, hlow⟩, fun _ ↦ rfl⟩

private noncomputable def lowerPartner (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (β : K.RealizationCell (q + 1)) :
    Option (K.RealizationCell q) := by
  classical
  exact if h : ∃ u ∈ V.pairs, u.upper = β.val then
    let u := Classical.choose h
    some ⟨u.lower, by
      have h1 := u.card_eq
      have h2 : u.upper.val.card = β.val.val.card :=
        congrArg (fun x : TauCeti.SetLike.Face K ↦ x.val.card) (Classical.choose_spec h).2
      rw [h2, β.property] at h1
      omega⟩
  else none

private lemma lowerPartner_eq_some_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {β : K.RealizationCell (q + 1)}
    {α : K.RealizationCell q} :
    lowerPartner K V q β = some α ↔ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val := by
  classical
  unfold lowerPartner
  split_ifs with h
  · constructor
    · intro hs
      have hspec := Classical.choose_spec h
      refine ⟨Classical.choose h, hspec.1, ?_, hspec.2⟩
      have hval := congrArg (fun x ↦ x.val.val) (Option.some.inj hs)
      simpa using hval
    · rintro ⟨u, hu, hlow, hup⟩
      have hspec := Classical.choose_spec h
      have hu_eq : Classical.choose h = u :=
        V.isMatching.eq_of_upper_eq hspec.1 hu (hspec.2.trans hup.symm)
      have hval : (Classical.choose h).lower = α.val :=
        (congrArg PrimitiveVectorField.lower hu_eq).trans hlow
      exact congrArg Option.some (RealizationCell.ext (congrArg Subtype.val hval))
  · constructor
    · intro hs; cases hs
    · rintro ⟨u, hu, _, hup⟩; exact (h ⟨u, hu, hup⟩).elim

private lemma lowerPartner_eq_none_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {β : K.RealizationCell (q + 1)} :
    lowerPartner K V q β = none ↔ ∀ u ∈ V.pairs, u.upper ≠ β.val := by
  classical
  unfold lowerPartner
  split_ifs with h
  · constructor
    · intro hn; cases hn
    · intro hall; obtain ⟨u, hu, hup⟩ := h; exact (hall u hu hup).elim
  · exact ⟨fun _ u hu hup ↦ h ⟨u, hu, hup⟩, fun _ ↦ rfl⟩

private lemma finsupp_eq_sum_smul_single {α : Type*} [Fintype α]
    {R : Type v} [Semiring R] (x : α →₀ R) :
    x = ∑ a : α, x a • Finsupp.single a 1 := by
  conv_lhs => rw [← Finsupp.univ_sum_single x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma sum_pow_eq_sum_pow_of_le {R : Type v} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (T : Module.End R M) {N K : ℕ} (hT : T ^ N = 0) (hle : N ≤ K) :
    ∑ n ∈ Finset.range (N + 1), T ^ n = ∑ n ∈ Finset.range (K + 1), T ^ n := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k hk hk' ↦ ?_
  rw [Finset.mem_range] at hk hk'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : N ≤ k)
  rw [pow_add, hT, mul_zero]

private lemma linearMap_id_sub_comp_sum_pow {R : Type v} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (T : Module.End R M) {N : ℕ} (hT : T ^ N = 0) :
    (LinearMap.id - T).comp (∑ n ∈ Finset.range (N + 1), T ^ n) = LinearMap.id := by
  rw [LinearMap.sub_comp, LinearMap.id_comp, ← Module.End.mul_eq_comp, Finset.mul_sum]
  simp_rw [← pow_succ']
  have h1 : ∑ n ∈ Finset.range (N + 1), T ^ n =
      (1 : Module.End R M) + ∑ n ∈ Finset.range N, T ^ (n + 1) := by
    rw [Finset.sum_range_succ' (fun n ↦ T ^ n), pow_zero, add_comm]
  have h2 : ∑ n ∈ Finset.range (N + 1), T ^ (n + 1) =
      ∑ n ∈ Finset.range N, T ^ (n + 1) := by
    rw [Finset.sum_range_succ, pow_succ, hT, zero_mul, add_zero]
  rw [h1, h2, add_sub_cancel_right]
  rfl

private lemma sum_pow_comp_linearMap_id_sub {R : Type v} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (T : Module.End R M) {N : ℕ} (hT : T ^ N = 0) :
    (∑ n ∈ Finset.range (N + 1), T ^ n).comp (LinearMap.id - T) = LinearMap.id := by
  rw [LinearMap.comp_sub, LinearMap.comp_id, ← Module.End.mul_eq_comp, Finset.sum_mul]
  simp_rw [← pow_succ]
  have h1 : ∑ n ∈ Finset.range (N + 1), T ^ n =
      (1 : Module.End R M) + ∑ n ∈ Finset.range N, T ^ (n + 1) := by
    rw [Finset.sum_range_succ' (fun n ↦ T ^ n), pow_zero, add_comm]
  have h2 : ∑ n ∈ Finset.range (N + 1), T ^ (n + 1) =
      ∑ n ∈ Finset.range N, T ^ (n + 1) := by
    rw [Finset.sum_range_succ, pow_succ, hT, zero_mul, add_zero]
  rw [h1, h2, add_sub_cancel_right]
  rfl

/-! ### 2. Gradient lift, unpaired boundary, and alternating step operators -/

variable [LinearOrder ι]

/-- Forman's discrete gradient lift operator `V_q : C_q(K; R) →ₗ[R] C_{q + 1}(K; R)`, sending
a lower-paired cell `α` with `(α, β) ∈ V` to `-⟨β, α⟩ β` and all other `q`-cells to `0`. -/
def gradientLift (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R (q + 1) :=
  Finsupp.linearCombination R fun α ↦
    match upperPartner K V q α with
    | none => 0
    | some β => (- K.incidenceSign R β α) • Finsupp.single β 1

/-- Evaluation of `gradientLift` on a single cell `α` with upper pair `β`. -/
theorem gradientLift_single_of_pair (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {α : K.RealizationCell q}
    {β : K.RealizationCell (q + 1)} (hpair : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val) :
    K.gradientLift R V q (Finsupp.single α 1) =
      (- K.incidenceSign R β α) • Finsupp.single β 1 := by
  rw [gradientLift, Finsupp.linearCombination_single, one_smul,
    upperPartner_eq_some_iff.mpr hpair]

/-- Vanishing of `gradientLift` on a cell with no upward pair. -/
@[simp]
theorem gradientLift_single_of_not_lower (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {α : K.RealizationCell q}
    (hnot : ∀ u ∈ V.pairs, u.lower ≠ α.val) :
    K.gradientLift R V q (Finsupp.single α 1) = 0 := by
  rw [gradientLift, Finsupp.linearCombination_single, one_smul,
    upperPartner_eq_none_iff.mpr hnot]

/-- Component evaluation of `gradientLift` on a single cell `α` at `β`. -/
theorem gradientLift_single_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} (α : K.RealizationCell q)
    (β : K.RealizationCell (q + 1)) :
    (K.gradientLift R V q (Finsupp.single α 1)) β =
      by
        classical
        exact if ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val then
          - K.incidenceSign R β α else 0 := by
  classical
  cases h : upperPartner K V q α with
  | none =>
    have hnot := upperPartner_eq_none_iff.mp h
    rw [gradientLift_single_of_not_lower K R V hnot, zero_apply,
      ite_eq_right_iff.mpr (fun ⟨u, hu, hl, _⟩ ↦ (hnot u hu hl).elim)]
  | some β' =>
    have hp := upperPartner_eq_some_iff.mp h
    rw [gradientLift_single_of_pair K R V hp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hβ : β' = β
    · subst hβ
      rw [Finsupp.single_eq_same, mul_one, ite_eq_left_iff.mpr (fun hn ↦ (hn hp).elim)]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hβ), mul_zero, ite_eq_right_iff.mpr ?_]
      rintro ⟨u, hu, hl, hu'⟩
      obtain ⟨u₀, hu₀, hl₀, hu₀'⟩ := hp
      have heq := V.isMatching.eq_of_lower_eq hu₀ hu (hl₀.trans hl.symm)
      exact False.elim (hβ (RealizationCell.ext (by
        rw [← congrArg Subtype.val hu₀', ← congrArg Subtype.val hu', heq])))

/-- Definitional unfolding of `AbstractSimplicialComplex.gradientLift`. -/
theorem gradientLift_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    K.gradientLift R V q = Finsupp.linearCombination R (fun α ↦
      by
        classical
        exact if h : ∃ u ∈ V.pairs, u.lower = α.val then
          let u := Classical.choose h
          have hcard : u.upper.val.card = q + 2 := by
            rw [u.card_eq, (Classical.choose_spec h).2, α.property]
          (- K.incidenceSign R ⟨u.upper, hcard⟩ α) •
            Finsupp.single (⟨u.upper, hcard⟩ : K.RealizationCell (q + 1)) 1
        else 0) := by
  refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
  classical
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · let u := Classical.choose h
    have hu := Classical.choose_spec h
    have hcard : u.upper.val.card = q + 2 := by rw [u.card_eq, hu.2, α.property]
    exact gradientLift_single_of_pair K R V (β := ⟨u.upper, hcard⟩) ⟨u, hu.1, hu.2, rfl⟩
  · exact gradientLift_single_of_not_lower K R V (fun u hu hl ↦ h ⟨u, hu, hl⟩)

/-- The unpaired boundary operator `U_q : C_{q + 1}(K; R) →ₗ[R] C_q(K; R)`, subtracting any
paired lower face contribution `⟨σ, α⟩ α` from `boundaryCell R σ`. -/
def unpairedBoundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R (q + 1) →ₗ[R] TauCeti.OrderedSimplicialChain K R q :=
  Finsupp.linearCombination R fun β ↦
    match lowerPartner K V q β with
    | none => TauCeti.OrderedSimplicialChain.boundaryCell R β
    | some α =>
        TauCeti.OrderedSimplicialChain.boundaryCell R β -
          K.incidenceSign R β α • Finsupp.single α 1

/-- Component evaluation of `unpairedBoundary` on a single cell `β` at `α`. -/
@[simp]
theorem unpairedBoundary_single_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} (β : K.RealizationCell (q + 1))
    (α : K.RealizationCell q) :
    (K.unpairedBoundary R V q (Finsupp.single β 1)) α =
      by
        classical
        exact if ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val then 0
          else K.incidenceSign R β α := by
  classical
  rw [unpairedBoundary, Finsupp.linearCombination_single, one_smul]
  cases h : lowerPartner K V q β with
  | none =>
    have hnot := lowerPartner_eq_none_iff.mp h
    rw [← incidenceSign_def, ite_eq_right_iff.mpr (fun ⟨u, hu, _, hup⟩ ↦ (hnot u hu hup).elim)]
  | some α₀ =>
    have hp := lowerPartner_eq_some_iff.mp h
    rw [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← incidenceSign_def]
    by_cases hα : α = α₀
    · subst hα
      rw [Finsupp.single_eq_same, mul_one, sub_self, ite_eq_left_iff.mpr (fun hn ↦ (hn hp).elim)]
    · rw [Finsupp.single_eq_of_ne hα, mul_zero, sub_zero, ite_eq_right_iff.mpr ?_]
      rintro ⟨u, hu, hl, hu'⟩
      obtain ⟨u₀, hu₀, hl₀, hu₀'⟩ := hp
      have heq := V.isMatching.eq_of_upper_eq hu hu₀ (hu'.trans hu₀'.symm)
      exact False.elim (hα (RealizationCell.ext (by
        rw [← congrArg Subtype.val hl, ← congrArg Subtype.val hl₀, heq])))

/-- On a `(q + 1)`-cell `β` with no lower partner in `V`, `unpairedBoundary` agrees with the
simplicial boundary `boundaryCell`. -/
@[simp]
theorem unpairedBoundary_single_of_not_upper (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {β : K.RealizationCell (q + 1)}
    (hnot : ∀ u ∈ V.pairs, u.upper ≠ β.val) :
    K.unpairedBoundary R V q (Finsupp.single β 1) =
      TauCeti.OrderedSimplicialChain.boundaryCell R β := by
  rw [unpairedBoundary, Finsupp.linearCombination_single, one_smul,
    lowerPartner_eq_none_iff.mpr hnot]

/-- Definitional unfolding of `AbstractSimplicialComplex.unpairedBoundary`. -/
theorem unpairedBoundary_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    K.unpairedBoundary R V q = Finsupp.linearCombination R (fun β ↦
      by
        classical
        exact if h : ∃ u ∈ V.pairs, u.upper = β.val then
          let u := Classical.choose h
          have hcard : u.lower.val.card = q + 1 := by
            have h1 := u.card_eq
            have h2 : u.upper.val.card = β.val.val.card :=
              congrArg (fun x : TauCeti.SetLike.Face K ↦ x.val.card) (Classical.choose_spec h).2
            rw [h2, β.property] at h1
            omega
          let α : K.RealizationCell q := ⟨u.lower, hcard⟩
          TauCeti.OrderedSimplicialChain.boundaryCell R β -
            K.incidenceSign R β α • Finsupp.single α 1
        else TauCeti.OrderedSimplicialChain.boundaryCell R β) := by
  refine Finsupp.lhom_ext' fun β ↦ LinearMap.ext_ring ?_
  classical
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · let u := Classical.choose h
    have hu := Classical.choose_spec h
    have hcard : u.lower.val.card = q + 1 := by
      have h1 := u.card_eq
      have h2 : u.upper.val.card = β.val.val.card :=
        congrArg (fun x : TauCeti.SetLike.Face K ↦ x.val.card) hu.2
      rw [h2, β.property] at h1
      omega
    let α : K.RealizationCell q := ⟨u.lower, hcard⟩
    have hlow : lowerPartner K V q β = some α :=
      lowerPartner_eq_some_iff.mpr ⟨u, hu.1, rfl, hu.2⟩
    rw [unpairedBoundary, Finsupp.linearCombination_single, one_smul, hlow]
  · exact unpairedBoundary_single_of_not_upper K R V fun u hu hup ↦ h ⟨u, hu, hup⟩

/-- One alternating down-up gradient step `U_q ∘ₗ V_q` on `q`-chains. -/
def downUpStep (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q :=
  (K.unpairedBoundary R V q).comp (K.gradientLift R V q)

/-- Definitional unfolding of `AbstractSimplicialComplex.downUpStep`. -/
theorem downUpStep_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    K.downUpStep R V q = (K.unpairedBoundary R V q).comp (K.gradientLift R V q) := by
  rfl

/-- Evaluation of `downUpStep` on a single paired `q`-cell `γ`. -/
theorem downUpStep_single_apply_of_pair (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {γ δ : K.RealizationCell q}
    {β : K.RealizationCell (q + 1)} (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val) :
    (K.downUpStep R V q (Finsupp.single γ 1)) δ =
      by
        classical
        exact if δ = γ then 0 else - K.incidenceSign R β γ * K.incidenceSign R β δ := by
  classical
  rw [downUpStep_def, LinearMap.coe_comp, Function.comp_apply,
    gradientLift_single_of_pair K R V hpair, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, unpairedBoundary_single_apply]
  by_cases hδ : δ = γ
  · subst hδ
    rw [ite_eq_left hpair, mul_zero, ite_eq_left rfl]
  · have hnot : ¬ ∃ u ∈ V.pairs, u.lower = δ.val ∧ u.upper = β.val := by
      rintro ⟨u, hu, hl, hup⟩
      obtain ⟨u₀, hu₀, hl₀, hup₀⟩ := hpair
      have heq := V.isMatching.eq_of_upper_eq hu hu₀ (hup.trans hup₀.symm)
      exact hδ (RealizationCell.ext (by
        rw [← congrArg Subtype.val hl, ← congrArg Subtype.val hl₀, heq]))
    rw [ite_eq_right hnot, ite_eq_right hδ, neg_mul]

/-- Vanishing of `downUpStep` on a `q`-cell with no upward pair. -/
@[simp]
theorem downUpStep_single_of_not_lower (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {γ : K.RealizationCell q}
    (hnot : ∀ u ∈ V.pairs, u.lower ≠ γ.val) :
    K.downUpStep R V q (Finsupp.single γ 1) = 0 := by
  rw [downUpStep_def, LinearMap.coe_comp, Function.comp_apply,
    gradientLift_single_of_not_lower K R V hnot, map_zero]

/-- One alternating up-down gradient step `V_q ∘ₗ U_q` on `(q + 1)`-chains. -/
def upDownStep (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R (q + 1) →ₗ[R]
      TauCeti.OrderedSimplicialChain K R (q + 1) :=
  (K.gradientLift R V q).comp (K.unpairedBoundary R V q)

/-- Definitional unfolding of `AbstractSimplicialComplex.upDownStep`. -/
theorem upDownStep_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    K.upDownStep R V q = (K.gradientLift R V q).comp (K.unpairedBoundary R V q) := by
  rfl

/-- Component evaluation of `upDownStep` on a `(q + 1)`-cell `τ` at `υ`. -/
theorem upDownStep_single_apply (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) {q : ℕ}
    (τ υ : K.RealizationCell (q + 1)) :
    (K.upDownStep R V q (Finsupp.single τ 1)) υ =
      by
        classical
        let _ := Fintype.ofFinite (K.RealizationCell q)
        exact ∑ α : K.RealizationCell q,
          if ¬ (∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val) ∧
              ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val then
            - K.incidenceSign R τ α * K.incidenceSign R υ α
          else 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell q)
  rw [upDownStep_def, LinearMap.coe_comp, Function.comp_apply,
    finsupp_eq_sum_smul_single (K.unpairedBoundary R V q (Finsupp.single τ 1)),
    map_sum, sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    unpairedBoundary_single_apply, gradientLift_single_apply]
  by_cases ha : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val
  · by_cases hb : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val
    · simp only [ha, ↓reduceIte, zero_mul, not_true_eq_false, false_and]
    · simp only [ha, hb, ↓reduceIte, zero_mul, not_true_eq_false, false_and]
  · by_cases hb : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val
    · simp only [ha, hb, ↓reduceIte, not_false_eq_true, and_self, mul_neg, neg_mul]
    · simp only [hb, ↓reduceIte, mul_zero, and_false]

/-! ### 3. Down-up nilpotency, inverse flow, and path-sum formula -/

private lemma downUpStep_pow_single_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q n : ℕ) (α β : K.RealizationCell q) :
    ((K.downUpStep R V q ^ n) (Finsupp.single α 1)) β =
      by
        classical
        let _ := Fintype.ofFinite {p : K.DownUpPath V q α β // p.length = n}
        exact ∑ p : {p : K.DownUpPath V q α β // p.length = n}, p.val.weight R := by
  classical
  induction n generalizing β with
  | zero =>
    -- Step 1: at length `0`, only the trivial path `nil` contributes `1` when `α = β`.
    rw [pow_zero, one_apply_eq_self, Finsupp.single_apply]
    by_cases hαβ : α = β
    · subst hαβ
      rw [ite_eq_left rfl]
      let _ := Fintype.ofFinite {p : K.DownUpPath V q α α // p.length = 0}
      rw [Finset.sum_eq_single ⟨.nil, DownUpPath.length_nil α⟩]
      · exact (DownUpPath.weight_nil R α).symm
      · rintro ⟨p, hp⟩ _ hne
        cases p with
        | nil => exact (hne rfl).elim
        | cons p' _ _ _ _ => simp at hp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right (Ne.symm hαβ)]
      let _ := Fintype.ofFinite {p : K.DownUpPath V q α β // p.length = 0}
      refine (Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ ?_).symm
      cases p with
      | nil => exact (hαβ rfl).elim
      | cons p' _ _ _ _ => simp at hp
  | succ n ih =>
    -- Step 2: expand `(downUpStep ^ (n + 1))` by basis decomposition and induction hypothesis.
    rw [pow_succ', mul_apply_eq_comp]
    let _ := Fintype.ofFinite (K.RealizationCell q)
    let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
    rw [finsupp_eq_sum_smul_single ((K.downUpStep R V q ^ n) (Finsupp.single α 1)),
      map_sum, sum_apply]
    simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    -- Step 3: biject `(n + 1)`-step paths with `n`-step prefix paths plus one valid down-up step.
    let _ := Fintype.ofFinite {p : K.DownUpPath V q α β // p.length = n + 1}
    let _ := fun γ : K.RealizationCell q ↦
      Fintype.ofFinite {p : K.DownUpPath V q α γ // p.length = n}
    let stepEquiv :
        {p : K.DownUpPath V q α β // p.length = n + 1} ≃
          Σ γ : K.RealizationCell q,
            {p : K.DownUpPath V q α γ // p.length = n} ×
              {β' : K.RealizationCell (q + 1) //
                upperPartner K V q γ = some β' ∧ β.val.val ⊆ β'.val.val ∧ β ≠ γ} :=
      { toFun := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp at hp
          | cons p' β' hpair hface hne =>
            exact ⟨_, ⟨p', by simpa using hp⟩,
              ⟨β', upperPartner_eq_some_iff.mpr hpair, hface, hne⟩⟩
        invFun := fun ⟨_, ⟨p', hp'⟩, ⟨β', hup, hface, hne⟩⟩ ↦
          ⟨p'.cons β' (upperPartner_eq_some_iff.mp hup) hface hne, by simp [hp']⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp at hp
          | cons => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl }
    symm
    rw [Fintype.sum_equiv stepEquiv (fun p ↦ p.val.weight R)
      (fun x ↦ x.2.1.val.weight R *
        (- K.incidenceSign R x.2.2.val x.1 * K.incidenceSign R x.2.2.val β))
      (fun ⟨p, hp⟩ ↦ by
        cases p with
        | nil => simp at hp
        | cons => exact DownUpPath.weight_cons R _ _ _ _ _),
      Fintype.sum_sigma]
    -- Step 4: match each `(γ, p', β')` summand against `downUpStep` evaluation.
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    dsimp only
    rw [Fintype.sum_prod_type]
    by_cases hnone : upperPartner K V q γ = none
    · rw [downUpStep_single_of_not_lower K R V (upperPartner_eq_none_iff.mp hnone),
        zero_apply, mul_zero]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : none = some x.val := hnone.symm.trans x.property.1
      cases hx
    · obtain ⟨β', hup⟩ := Option.ne_none_iff_exists'.mp hnone
      have hp := upperPartner_eq_some_iff.mp hup
      rw [downUpStep_single_apply_of_pair K R V hp]
      by_cases hβγ : β = γ
      · rw [ite_eq_left hβγ, mul_zero]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
        exact (x.property.2.2 hβγ).elim
      · rw [ite_eq_right hβγ]
        by_cases hsub : β.val.val ⊆ β'.val.val
        · simp_rw [Fintype.sum_eq_single (⟨β', hup, hsub, hβγ⟩ :
              {β'' : K.RealizationCell (q + 1) //
                upperPartner K V q γ = some β'' ∧ β.val.val ⊆ β''.val.val ∧ β ≠ γ})
            (fun y hy ↦
              (hy (Subtype.ext (Option.some.inj (hup.symm.trans y.property.1)).symm)).elim)]
          rw [← Finset.sum_mul]
        · rw [K.incidenceSign_eq_zero_of_not_subset R β' β hsub, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
          have heq : β' = x.val := Option.some.inj (hup.symm.trans x.property.1)
          exact (hsub (heq ▸ x.property.2.1)).elim

/-- `downUpStep` is nilpotent of index at most `Nat.card (K.RealizationCell q)`. -/
theorem downUpStep_pow_eq_zero (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    K.downUpStep R V q ^ Nat.card (K.RealizationCell q) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
  ext β
  rw [LinearMap.zero_comp, LinearMap.zero_apply, zero_apply,
    LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, downUpStep_pow_single_apply]
  let _ := Fintype.ofFinite {p : K.DownUpPath V q α β // p.length = Nat.card (K.RealizationCell q)}
  refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ ?_
  exfalso
  have hlt := p.length_lt_card
  omega

/-- The alternating down-up gradient flow operator `F_q = ∑_{n ≤ |C_q|} (downUpStep_q)^n`. -/
def downUpFlow (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q :=
  let _ := Fintype.ofFinite (K.RealizationCell q)
  ∑ n ∈ Finset.range (Fintype.card (K.RealizationCell q) + 1), K.downUpStep R V q ^ n

/-- Definitional unfolding of `AbstractSimplicialComplex.downUpFlow`. -/
theorem downUpFlow_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    K.downUpFlow R V q =
      ∑ n ∈ Finset.range (Nat.card (K.RealizationCell q) + 1), K.downUpStep R V q ^ n := by
  unfold downUpFlow
  rw [@Nat.card_eq_fintype_card _ (Fintype.ofFinite (K.RealizationCell q))]

private lemma downUpFlow_eq_sum_face_card (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    K.downUpFlow R V q =
      ∑ n ∈ Finset.range (Nat.card (TauCeti.SetLike.Face K) + 1), K.downUpStep R V q ^ n := by
  have hle : Nat.card (K.RealizationCell q) ≤ Nat.card (TauCeti.SetLike.Face K) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  rw [downUpFlow_def]
  exact sum_pow_eq_sum_pow_of_le (K.downUpStep R V q) (K.downUpStep_pow_eq_zero R V q) hle

/-- Right inverse identity `(id - downUpStep) ∘ downUpFlow = id`. -/
theorem downUpFlow_id_sub_step (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    (LinearMap.id - K.downUpStep R V q).comp (K.downUpFlow R V q) = LinearMap.id := by
  rw [downUpFlow_def]
  exact linearMap_id_sub_comp_sum_pow (K.downUpStep R V q) (K.downUpStep_pow_eq_zero R V q)

/-- Left inverse identity `downUpFlow ∘ (id - downUpStep) = id`. -/
theorem id_sub_step_comp_downUpFlow (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.downUpFlow R V q).comp (LinearMap.id - K.downUpStep R V q) = LinearMap.id := by
  rw [downUpFlow_def]
  exact sum_pow_comp_linearMap_id_sub (K.downUpStep R V q) (K.downUpStep_pow_eq_zero R V q)

/-- Recurrence identity `downUpFlow = id + downUpFlow ∘ downUpStep`. -/
theorem downUpFlow_eq_id_add_comp_step (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    K.downUpFlow R V q = LinearMap.id + (K.downUpFlow R V q).comp (K.downUpStep R V q) := by
  refine (sub_eq_iff_eq_add (a := K.downUpFlow R V q)).mp ?_
  conv_lhs => arg 1; rw [← LinearMap.comp_id (K.downUpFlow R V q)]
  rw [← LinearMap.comp_sub, K.id_sub_step_comp_downUpFlow R V q]

/-- On any `q`-cell `α` with no upward gradient pair, `downUpFlow` acts as the identity. -/
theorem downUpFlow_single_eq_self_of_not_lower (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} {α : K.RealizationCell q} (hnot : ∀ u ∈ V.pairs, u.lower ≠ α.val) :
    K.downUpFlow R V q (Finsupp.single α 1) = Finsupp.single α 1 := by
  rw [downUpFlow_def, LinearMap.sum_apply, Finset.sum_range_succ', pow_zero, one_apply_eq_self]
  have hzero : ∑ x ∈ Finset.range (Nat.card (K.RealizationCell q)),
      ((K.downUpStep R V q ^ (x + 1)) (Finsupp.single α 1)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [pow_succ, mul_apply_eq_comp, downUpStep_single_of_not_lower K R V hnot, map_zero]
  rw [hzero, zero_add]

/-- On any chain `x` whose supported `q`-cells have no upward gradient pair in `V`, `downUpFlow`
acts as the identity. -/
theorem downUpFlow_eq_self_of_support_not_lower (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} {x : TauCeti.OrderedSimplicialChain K R q}
    (hnot : ∀ α ∈ x.support, ∀ u ∈ V.pairs, u.lower ≠ α.val) :
    K.downUpFlow R V q x = x := by
  classical
  conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hs : Finsupp.single α (x α) = x α • Finsupp.single α 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, K.downUpFlow_single_eq_self_of_not_lower R V (hnot α hα)]

/-- Forman's down-up flow coefficient `(F_q (single α 1)) β`. -/
def downUpCoeff (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) {q : ℕ}
    (α β : K.RealizationCell q) : R :=
  (K.downUpFlow R V q (Finsupp.single α 1)) β

/-- Definitional unfolding of `AbstractSimplicialComplex.downUpCoeff`. -/
theorem downUpCoeff_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) {q : ℕ}
    (α β : K.RealizationCell q) :
    K.downUpCoeff R V α β = (K.downUpFlow R V q (Finsupp.single α 1)) β := by
  rfl

/-- Whenever a `q`-cell `α` has no upper partner in `V`, `downUpCoeff R V α β` equals `1` if
`α = β` and `0` otherwise. -/
theorem downUpCoeff_eq_ite_of_not_lower (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} {α β : K.RealizationCell q} (hnot : ∀ u ∈ V.pairs, u.lower ≠ α.val) :
    K.downUpCoeff R V α β = if α = β then 1 else 0 := by
  classical
  rw [downUpCoeff_def, K.downUpFlow_single_eq_self_of_not_lower R V hnot, Finsupp.single_apply]
  simp only [eq_comm]

/-- **Path-sum formula for `downUpCoeff`**: `(F_q (single α 1)) β` equals the sum of Forman weights
over all `DownUpPath`s from `α` to `β`. -/
theorem downUpCoeff_eq_sum_downUpPath (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (α β : K.RealizationCell q) :
    K.downUpCoeff R V α β =
      by
        classical
        let _ := Fintype.ofFinite (K.DownUpPath V q α β)
        exact ∑ p : K.DownUpPath V q α β, p.weight R := by
  classical
  let _ := Fintype.ofFinite (K.DownUpPath V q α β)
  rw [downUpCoeff_def, downUpFlow_def, LinearMap.sum_apply, sum_apply]
  simp_rw [downUpStep_pow_single_apply]
  let _ := fun n : ℕ ↦ Fintype.ofFinite {p : K.DownUpPath V q α β // p.length = n}
  let fiberEquiv :
      (Σ n : Finset.range (Nat.card (K.RealizationCell q) + 1),
        {p : K.DownUpPath V q α β // p.length = n.val}) ≃ K.DownUpPath V q α β :=
    { toFun := fun x ↦ x.2.val
      invFun := fun p ↦ ⟨⟨p.length, Finset.mem_range.mpr (Nat.lt_succ_of_lt p.length_lt_card)⟩,
        ⟨p, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨p, rfl⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv fiberEquiv _ (fun p ↦ p.weight R) (fun _ ↦ rfl), Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (Finset.range (Nat.card (K.RealizationCell q) + 1))]
  rfl

/-! ### 4. Up-down nilpotency, inverse flow, and Morse boundary coefficients -/

private lemma upDownStep_pow_single_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q n : ℕ) (σ τ : K.RealizationCell (q + 1)) :
    ((K.upDownStep R V q ^ n) (Finsupp.single σ 1)) τ =
      by
        classical
        let _ := Fintype.ofFinite {p : K.UpDownPath V q σ τ // p.length = n}
        exact ∑ p : {p : K.UpDownPath V q σ τ // p.length = n}, p.val.weight R := by
  classical
  induction n generalizing τ with
  | zero =>
    -- Step 1: at length `0`, only the trivial path `nil` contributes `1` when `σ = τ`.
    rw [pow_zero, one_apply_eq_self, Finsupp.single_apply]
    by_cases hστ : σ = τ
    · subst hστ
      rw [ite_eq_left rfl]
      let _ := Fintype.ofFinite {p : K.UpDownPath V q σ σ // p.length = 0}
      rw [Finset.sum_eq_single ⟨.nil, UpDownPath.length_nil σ⟩]
      · exact (UpDownPath.weight_nil R σ).symm
      · rintro ⟨p, hp⟩ _ hne
        cases p with
        | nil => exact (hne rfl).elim
        | cons p' _ _ _ _ => simp at hp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right (Ne.symm hστ)]
      let _ := Fintype.ofFinite {p : K.UpDownPath V q σ τ // p.length = 0}
      refine (Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ ?_).symm
      cases p with
      | nil => exact (hστ rfl).elim
      | cons p' _ _ _ _ => simp at hp
  | succ n ih =>
    -- Step 2: expand `(upDownStep ^ (n + 1))` by basis decomposition and induction hypothesis.
    rw [pow_succ', mul_apply_eq_comp]
    let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
    let _ := Fintype.ofFinite (K.RealizationCell q)
    rw [finsupp_eq_sum_smul_single ((K.upDownStep R V q ^ n) (Finsupp.single σ 1)),
      map_sum, sum_apply]
    simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ih, upDownStep_single_apply,
      Finset.mul_sum]
    -- Step 3: biject `(n + 1)`-step paths with `n`-step prefix paths plus one valid up-down step.
    let _ := Fintype.ofFinite {p : K.UpDownPath V q σ τ // p.length = n + 1}
    let _ := fun υ : K.RealizationCell (q + 1) ↦
      Fintype.ofFinite {p : K.UpDownPath V q σ υ // p.length = n}
    let stepEquiv :
        {p : K.UpDownPath V q σ τ // p.length = n + 1} ≃
          Σ (υ : K.RealizationCell (q + 1))
            (_ : {p : K.UpDownPath V q σ υ // p.length = n})
            (α : K.RealizationCell q),
            PLift (α.val.val ⊆ υ.val.val ∧
              (¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) ∧
              (∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)) :=
      { toFun := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp at hp
          | cons p' α hface hunpaired hpair =>
            exact ⟨_, ⟨p', by simpa using hp⟩, α, ⟨hface, hunpaired, hpair⟩⟩
        invFun := fun ⟨_, ⟨p', hp'⟩, α, ⟨hface, hunpaired, hpair⟩⟩ ↦
          ⟨p'.cons α hface hunpaired hpair, by simp [hp']⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp at hp
          | cons => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _, ⟨_, _, _⟩⟩ ↦ rfl }
    symm
    rw [Fintype.sum_equiv stepEquiv (fun p ↦ p.val.weight R)
      (fun x ↦ x.2.1.val.weight R * (- K.incidenceSign R x.1 x.2.2.1 * K.incidenceSign R τ x.2.2.1))
      (fun ⟨p, hp⟩ ↦ by
        cases p with
        | nil => simp at hp
        | cons => exact UpDownPath.weight_cons R _ _ _ _ _),
      Fintype.sum_sigma]
    -- Step 4: match each `(υ, p', α)` summand against the `upDownStep` indicator conditions.
    refine Finset.sum_congr rfl fun υ _ ↦ ?_
    rw [Fintype.sum_sigma]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hcond : (¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) ∧
        (∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)
    · rw [ite_eq_left hcond]
      by_cases hsub : α.val.val ⊆ υ.val.val
      · have : Unique (PLift (α.val.val ⊆ υ.val.val ∧
            (¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) ∧
            ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)) :=
          ⟨⟨⟨hsub, hcond.1, hcond.2⟩⟩, fun _ ↦ rfl⟩
        simp
      · rw [K.incidenceSign_eq_zero_of_not_subset R υ α hsub, neg_zero, zero_mul, mul_zero]
        have : IsEmpty (PLift (α.val.val ⊆ υ.val.val ∧
            (¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) ∧
            ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)) :=
          ⟨fun h ↦ hsub h.down.1⟩
        simp
    · rw [ite_eq_right hcond, mul_zero]
      have : IsEmpty (PLift (α.val.val ⊆ υ.val.val ∧
          (¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) ∧
          ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)) :=
        ⟨fun h ↦ hcond ⟨h.down.2.1, h.down.2.2⟩⟩
      simp

/-- `upDownStep` is nilpotent of index at most `Nat.card (K.RealizationCell (q + 1))`. -/
theorem upDownStep_pow_eq_zero (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    K.upDownStep R V q ^ Nat.card (K.RealizationCell (q + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  ext τ
  rw [LinearMap.zero_comp, LinearMap.zero_apply, zero_apply,
    LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, upDownStep_pow_single_apply]
  let _ := Fintype.ofFinite
    {p : K.UpDownPath V q σ τ // p.length = Nat.card (K.RealizationCell (q + 1))}
  refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ ?_
  exfalso
  have hlt := p.length_lt_card
  omega

/-- The alternating up-down gradient flow operator
`G_q = ∑_{n ≤ |C_{q + 1}|} (upDownStep_q)^n`. -/
def upDownFlow (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R (q + 1) →ₗ[R]
      TauCeti.OrderedSimplicialChain K R (q + 1) :=
  let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
  ∑ n ∈ Finset.range (Fintype.card (K.RealizationCell (q + 1)) + 1), K.upDownStep R V q ^ n

/-- Definitional unfolding of `AbstractSimplicialComplex.upDownFlow`. -/
theorem upDownFlow_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    K.upDownFlow R V q =
      ∑ n ∈ Finset.range (Nat.card (K.RealizationCell (q + 1)) + 1), K.upDownStep R V q ^ n := by
  unfold upDownFlow
  rw [@Nat.card_eq_fintype_card _ (Fintype.ofFinite (K.RealizationCell (q + 1)))]

/-- Right inverse identity `(id - upDownStep) ∘ upDownFlow = id`. -/
theorem upDownFlow_id_sub_step (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    (LinearMap.id - K.upDownStep R V q).comp (K.upDownFlow R V q) = LinearMap.id := by
  rw [upDownFlow_def]
  exact linearMap_id_sub_comp_sum_pow (K.upDownStep R V q) (K.upDownStep_pow_eq_zero R V q)

/-- Left inverse identity `upDownFlow ∘ (id - upDownStep) = id`. -/
theorem id_sub_step_comp_upDownFlow (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.upDownFlow R V q).comp (LinearMap.id - K.upDownStep R V q) = LinearMap.id := by
  rw [upDownFlow_def]
  exact sum_pow_comp_linearMap_id_sub (K.upDownStep R V q) (K.upDownStep_pow_eq_zero R V q)

/-- Forman's up-down flow coefficient `(G_q (single σ 1)) τ`. -/
def upDownCoeff (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) {q : ℕ}
    (σ τ : K.RealizationCell (q + 1)) : R :=
  (K.upDownFlow R V q (Finsupp.single σ 1)) τ

/-- Definitional unfolding of `AbstractSimplicialComplex.upDownCoeff`. -/
theorem upDownCoeff_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) {q : ℕ}
    (σ τ : K.RealizationCell (q + 1)) :
    K.upDownCoeff R V σ τ = (K.upDownFlow R V q (Finsupp.single σ 1)) τ := by
  rfl

/-- **Path-sum formula for `upDownCoeff`**: `(G_q (single σ 1)) τ` equals the sum of Forman
weights over all `UpDownPath`s from `σ` to `τ`. -/
theorem upDownCoeff_eq_sum_upDownPath (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (σ τ : K.RealizationCell (q + 1)) :
    K.upDownCoeff R V σ τ =
      by
        classical
        let _ := Fintype.ofFinite (K.UpDownPath V q σ τ)
        exact ∑ p : K.UpDownPath V q σ τ, p.weight R := by
  classical
  let _ := Fintype.ofFinite (K.UpDownPath V q σ τ)
  rw [upDownCoeff_def, upDownFlow_def, LinearMap.sum_apply, sum_apply]
  simp_rw [upDownStep_pow_single_apply]
  let _ := fun n : ℕ ↦ Fintype.ofFinite {p : K.UpDownPath V q σ τ // p.length = n}
  let fiberEquiv :
      (Σ n : Finset.range (Nat.card (K.RealizationCell (q + 1)) + 1),
        {p : K.UpDownPath V q σ τ // p.length = n.val}) ≃ K.UpDownPath V q σ τ :=
    { toFun := fun x ↦ x.2.val
      invFun := fun p ↦ ⟨⟨p.length, Finset.mem_range.mpr (Nat.lt_succ_of_lt p.length_lt_card)⟩,
        ⟨p, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨p, rfl⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv fiberEquiv _ (fun p ↦ p.weight R) (fun _ ↦ rfl), Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (Finset.range (Nat.card (K.RealizationCell (q + 1)) + 1))]
  rfl

private lemma upDownStep_pow_succ_eq (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q n : ℕ) :
    K.upDownStep R V q ^ (n + 1) =
      (K.gradientLift R V q).comp ((K.downUpStep R V q ^ n).comp (K.unpairedBoundary R V q)) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, upDownStep_def]
    ext x τ
    simp
  | succ n ih =>
    rw [pow_succ', ih, pow_succ']
    rfl

/-- Algebraic relation between the up-down and down-up flows:
`upDownFlow_q = id + gradientLift_q ∘ₗ downUpFlow_q ∘ₗ unpairedBoundary_q`. -/
theorem upDownFlow_eq_id_add_comp_downUpFlow (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    K.upDownFlow R V q = LinearMap.id +
      (K.gradientLift R V q).comp ((K.downUpFlow R V q).comp (K.unpairedBoundary R V q)) := by
  have hup_range : K.upDownFlow R V q =
      ∑ n ∈ Finset.range (Nat.card (TauCeti.SetLike.Face K) + 2), K.upDownStep R V q ^ n := by
    have hle : Nat.card (K.RealizationCell (q + 1)) ≤ Nat.card (TauCeti.SetLike.Face K) + 1 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective).trans (Nat.le_succ _)
    rw [upDownFlow_def]
    exact sum_pow_eq_sum_pow_of_le (K.upDownStep R V q) (K.upDownStep_pow_eq_zero R V q) hle
  rw [hup_range, Finset.sum_range_succ' (fun n ↦ K.upDownStep R V q ^ n), pow_zero]
  conv_lhs => rw [add_comm]
  change (1 : Module.End R (TauCeti.OrderedSimplicialChain K R (q + 1))) + _ =
    LinearMap.id + _
  congr 1
  simp_rw [upDownStep_pow_succ_eq]
  ext x τ
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    sum_apply, map_sum, downUpFlow_eq_sum_face_card]

/-- Component expression of `upDownCoeff` in terms of `downUpFlow`. -/
theorem upDownCoeff_eq_downUpFlow (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (σ τ : K.RealizationCell (q + 1)) :
    K.upDownCoeff R V σ τ =
      (if σ = τ then (1 : R) else 0) +
        ((K.gradientLift R V q).comp ((K.downUpFlow R V q).comp (K.unpairedBoundary R V q))
          (Finsupp.single σ 1)) τ := by
  classical
  rw [upDownCoeff_def, upDownFlow_eq_id_add_comp_downUpFlow, LinearMap.add_apply,
    add_apply, LinearMap.id_apply, Finsupp.single_apply]
  simp only [eq_comm]

/-- Whenever a `(q + 1)`-cell `τ` has no lower partner in `V`, `upDownCoeff R V σ τ` equals `1` if
`σ = τ` and `0` otherwise. -/
theorem upDownCoeff_eq_ite_of_not_upper (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} {σ τ : K.RealizationCell (q + 1)} (hnot : ∀ u ∈ V.pairs, u.upper ≠ τ.val) :
    K.upDownCoeff R V σ τ = if σ = τ then 1 else 0 := by
  classical
  rw [upDownCoeff_eq_downUpFlow]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  have hzero : (K.gradientLift R V q (K.downUpFlow R V q
      (K.unpairedBoundary R V q (Finsupp.single σ 1)))) τ = 0 := by
    let y := K.downUpFlow R V q (K.unpairedBoundary R V q (Finsupp.single σ 1))
    change (K.gradientLift R V q y) τ = 0
    let _ := Fintype.ofFinite (K.RealizationCell q)
    rw [finsupp_eq_sum_smul_single y, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradientLift_single_apply,
      ite_eq_right (fun ⟨u, hu, _, hup⟩ ↦ hnot u hu hup), mul_zero]
  rw [hzero, add_zero]

/-- Forman's discrete Morse boundary coefficient between a `(q + 1)`-cell `σ` and a `q`-cell `α`. -/
def morseBoundaryCoeff (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ)
    (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) : R :=
  (K.downUpFlow R V q (TauCeti.OrderedSimplicialChain.boundaryCell R σ)) α

/-- Definitional unfolding of `AbstractSimplicialComplex.morseBoundaryCoeff`. -/
theorem morseBoundaryCoeff_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ)
    (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.morseBoundaryCoeff R V q σ α =
      (K.downUpFlow R V q (TauCeti.OrderedSimplicialChain.boundaryCell R σ)) α := by
  rfl

/-- Characterization of `morseBoundaryCoeff` via `downUpFlow` applied to `boundaryCell`. -/
theorem morseBoundaryCoeff_eq_downUpFlow (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.morseBoundaryCoeff R V q σ α =
      (K.downUpFlow R V q (TauCeti.OrderedSimplicialChain.boundaryCell R σ)) α := by
  rfl

/-- **Path-sum formula for `morseBoundaryCoeff`**: the discrete Morse incidence coefficient from
`σ` to `α` equals the sum of Forman weights over all `MorseBoundaryPath`s from `σ` to `α`. -/
theorem morseBoundaryCoeff_eq_sum_morseBoundaryPath (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.morseBoundaryCoeff R V q σ α =
      by
        classical
        let _ := Fintype.ofFinite (K.MorseBoundaryPath V q σ α)
        exact ∑ m : K.MorseBoundaryPath V q σ α, m.weight R := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell q)
  let _ := Fintype.ofFinite (K.MorseBoundaryPath V q σ α)
  let _ := Fintype.ofFinite {γ : K.RealizationCell q // γ.val.val ⊆ σ.val.val}
  let _ := fun γ : K.RealizationCell q ↦ Fintype.ofFinite (K.DownUpPath V q γ α)
  have hb : TauCeti.OrderedSimplicialChain.boundaryCell R σ =
      ∑ γ : K.RealizationCell q, K.incidenceSign R σ γ • Finsupp.single γ 1 := by
    simpa only [incidenceSign_def] using
      finsupp_eq_sum_smul_single (TauCeti.OrderedSimplicialChain.boundaryCell R σ)
  rw [morseBoundaryCoeff_def, hb, map_sum, sum_apply]
  simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← downUpCoeff_def,
    downUpCoeff_eq_sum_downUpPath, Finset.mul_sum]
  let mbEquiv :
      K.MorseBoundaryPath V q σ α ≃
        Σ γ : {γ : K.RealizationCell q // γ.val.val ⊆ σ.val.val}, K.DownUpPath V q γ.val α :=
    { toFun := fun m ↦ ⟨⟨m.startFace, m.subset⟩, m.path⟩
      invFun := fun ⟨⟨γ, hγ⟩, p⟩ ↦ ⟨γ, hγ, p⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv mbEquiv (fun m ↦ m.weight R)
    (fun x ↦ K.incidenceSign R σ x.1.val * x.2.weight R)
    (fun m ↦ MorseBoundaryPath.weight_def R m), Fintype.sum_sigma]
  dsimp only
  let f : K.RealizationCell q → R := fun γ ↦
    let _ := Fintype.ofFinite (K.DownUpPath V q γ α)
    ∑ p : K.DownUpPath V q γ α, K.incidenceSign R σ γ * p.weight R
  rw [← Finset.sum_subtype (Finset.univ.filter fun γ : K.RealizationCell q ↦ γ.val.val ⊆ σ.val.val)
      (fun _ ↦ by simp) f,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : γ.val.val ⊆ σ.val.val
  · rw [ite_eq_left hγ]
  · rw [ite_eq_right hγ, K.incidenceSign_eq_zero_of_not_subset R σ γ hγ]
    simp

end Flows

end AbstractSimplicialComplex
