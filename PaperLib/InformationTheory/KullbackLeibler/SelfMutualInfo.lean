module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo

/-!
# Self-Information, Infinite Deterministic Mutual Information, and Discrete Bridges

This module extends the extended-nonnegative (`ℝ≥0∞`) mutual-information and conditional
mutual-information API (`PaperLib.InformationTheory.KullbackLeibler.MutualInformation` and
`PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo`) with:

1. **Almost-everywhere congruence and constant vanishing**: `InformationTheory.mutualInfoRV_congr`
   and `InformationTheory.condMutualInfoRV_congr`, together with
   `InformationTheory.mutualInfoRV_eq_zero_of_ae_const_left`,
   `InformationTheory.mutualInfoRV_eq_zero_of_ae_const_right`, and
   `InformationTheory.mutualInfoRV_self_eq_zero_of_ae_const`.
2. **Infinite mutual information for non-atomic laws**: whenever a finite measure $\mu$ on a
   diagonal-measurable space `[MeasurableEq α]` has a measurable subset of nonzero measure carrying
   no point masses (in particular whenever $\mu \ne 0$ and `NullSingletonClass μ`), the diagonal
   coupling $(x \mapsto (x, x))_\# \mu$ fails absolute continuity against $\mu \otimes \mu$,
   yielding $I(\mu_{\mathrm{diag}}) = \infty$. By data processing, any deterministic measurable
   function $Y =_{\mathrm{a.e.}} f(X)$ whose marginal law has no point masses (or has a non-atomic
   component) satisfies $I_P(X; Y) = \infty$, giving the $\{0, \infty\}$ dichotomy
   `InformationTheory.mutualInfoRV_comp_eq_zero_or_top`.
3. **Finite-alphabet conditional mutual information bridge**:
   `InformationTheory.condMutualInfoRV_eq_ofReal_condMutualInfoRVReal` and
   `InformationTheory.toReal_condMutualInfoRV_eq_condMutualInfoRVReal`, identifying the
   disintegrated kernel definition `InformationTheory.condMutualInfoRV` with the discrete
   Shannon-entropy expression `InformationTheory.condMutualInfoRVReal`.
4. **Non-vacuity witnesses**: standard Gaussian (`gaussianReal 0 1`), Dirac (`Measure.dirac 0`),
   and discrete XOR witnesses (`InformationTheory.exists_real_mutualInfoRV_self_zero_and_top`).

## Main declarations

* `InformationTheory.mutualInfoRV_congr`, `InformationTheory.condMutualInfoRV_congr`
* `InformationTheory.mutualInfoRV_eq_zero_of_ae_const_left`,
  `InformationTheory.mutualInfoRV_eq_zero_of_ae_const_right`,
  `InformationTheory.mutualInfoRV_self_eq_zero_of_ae_const`
* `InformationTheory.mutualInfo_map_diag_eq_top_of_diffuse_subset`,
  `InformationTheory.mutualInfo_map_diag_eq_top`, `InformationTheory.mutualInfoRV_self_eq_top`,
  `InformationTheory.mutualInfoRV_comp_eq_top`, `InformationTheory.mutualInfoRV_comp_eq_zero_or_top`
* `InformationTheory.condMutualInfoRV_eq_ofReal_condMutualInfoRVReal`,
  `InformationTheory.toReal_condMutualInfoRV_eq_condMutualInfoRVReal`
* `InformationTheory.exists_real_mutualInfoRV_self_zero_and_top`

## References

* Jan Østergaard, Sangeeth Geetha Jayaprakash, Rodrigo Ordoñez, *Rate-Distortion under Neural
  Tracking of Speech: A Directed Redundancy Approach*, arXiv:2501.16762 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section CongruenceAndConstant

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Mutual information of random variables is invariant under `P`-almost-everywhere equality. -/
theorem mutualInfoRV_congr {X X' : Ω → α} {Y Y' : Ω → β} {P : Measure Ω}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    mutualInfoRV X Y P = mutualInfoRV X' Y' P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, Measure.map_congr (hX.prodMk hY)]

/-- Conditional mutual information is invariant under `P`-almost-everywhere equality of all three
arguments. -/
theorem condMutualInfoRV_congr [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X X' : Ω → α} {Y Y' : Ω → β} {U U' : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') (hU : U =ᵐ[P] U') :
    condMutualInfoRV X Y U P = condMutualInfoRV X' Y' U' P := by
  have hcongr : ∀ (ρ₁ ρ₂ : Measure (γ × α × β)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      ρ₁ = ρ₂ →
      (∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst) =
        ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
    rintro ρ _ h₁ h₂ rfl
    rfl
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  exact hcongr _ _ (Measure.map_congr (hU.prodMk (hX.prodMk hY)))

/-- If `X` is `P`-almost everywhere constant, then `mutualInfoRV X Y P = 0` for any
`AEMeasurable` `Y` under a probability measure `P`. -/
theorem mutualInfoRV_eq_zero_of_ae_const_left {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) {c : α} (hX : X =ᵐ[P] fun _ ↦ c) :
    mutualInfoRV X Y P = 0 := by
  rw [mutualInfoRV_congr hX .rfl,
    mutualInfoRV_eq_zero_iff_indepFun aemeasurable_const hY]
  exact indepFun_const_left c Y

/-- If `Y` is `P`-almost everywhere constant, then `mutualInfoRV X Y P = 0` for any
`AEMeasurable` `X` under a probability measure `P`. -/
theorem mutualInfoRV_eq_zero_of_ae_const_right {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) {c : β} (hY : Y =ᵐ[P] fun _ ↦ c) :
    mutualInfoRV X Y P = 0 := by
  rw [mutualInfoRV_congr .rfl hY,
    mutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const]
  exact indepFun_const_right X c

/-- If `X` is `P`-almost everywhere constant under a probability measure `P`, then its self-mutual
information vanishes. -/
theorem mutualInfoRV_self_eq_zero_of_ae_const {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] {c : α} (hX : X =ᵐ[P] fun _ ↦ c) :
    mutualInfoRV X X P = 0 :=
  mutualInfoRV_eq_zero_of_ae_const_right aemeasurable_const hX |> fun h ↦ by
    rwa [← mutualInfoRV_congr hX .rfl] at h

end CongruenceAndConstant

section InfiniteSelfMutualInfo

/-- **Infinite diagonal mutual information on a diffuse subset**: if `μ` is a finite measure on a
diagonal-measurable space `[MeasurableEq α]` and `s` is a measurable set with `μ s ≠ 0` carrying
no point masses (`∀ x ∈ s, μ {x} = 0`), then the diagonal coupling `(x ↦ (x, x))_# μ` is not
absolutely continuous with respect to `μ.prod μ`, and therefore `mutualInfo (μ.map fun x ↦ (x, x)) =
⊤`. -/
theorem mutualInfo_map_diag_eq_top_of_diffuse_subset
    {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ 0)
    (hnull : ∀ x ∈ s, μ {x} = 0) :
    mutualInfo (μ.map fun x ↦ (x, x)) = ⊤ := by
  let diag : α → α × α := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let ρ : Measure (α × α) := μ.map diag
  have hfst : ρ.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag]
    exact Measure.map_id
  have hsnd : ρ.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag]
    exact Measure.map_id
  let Δ : Set (α × α) := (s ×ˢ s) ∩ Set.diagonal α
  have hΔ : MeasurableSet Δ := (hs.prod hs).inter measurableSet_diagonal
  have hprod0 : (μ.prod μ) Δ = 0 := by
    rw [Measure.prod_apply hΔ]
    have hfun : ∀ x, μ (Prod.mk x ⁻¹' Δ) = 0 := by
      intro x
      by_cases hx : x ∈ s
      · have hpre : Prod.mk x ⁻¹' Δ = {x} := by
          ext y
          simp only [Δ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_diagonal_iff,
            Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.2.symm, fun h ↦ by subst h; exact ⟨⟨hx, hx⟩, rfl⟩⟩
        rw [hpre, hnull x hx]
      · have hpre : Prod.mk x ⁻¹' Δ = ∅ := by
          ext y
          simp only [Δ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_diagonal_iff,
            Set.mem_empty_iff_false, iff_false]
          intro h
          exact hx h.1.1
        rw [hpre, measure_empty]
    simp_rw [hfun]
    exact lintegral_zero
  have hρ_ne : ρ Δ ≠ 0 := by
    have hpre : diag ⁻¹' Δ = s := by
      ext x
      simp [Δ, diag]
    rwa [Measure.map_apply hdiag hΔ, hpre]
  have hnot_ac : ¬ ρ ≪ ρ.fst.prod ρ.snd := by
    intro hac
    exact hρ_ne (hac (by rwa [hfst, hsnd]))
  rw [mutualInfo_def]
  exact klDiv_of_not_ac hnot_ac

/-- For any nonzero finite atomless measure `μ` (`NullSingletonClass μ`) on `[MeasurableEq α]`, the
mutual information of the diagonal pushforward `(x ↦ (x, x))_# μ` is `⊤`. -/
theorem mutualInfo_map_diag_eq_top
    {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : μ ≠ 0) :
    mutualInfo (μ.map fun x ↦ (x, x)) = ⊤ :=
  mutualInfo_map_diag_eq_top_of_diffuse_subset μ MeasurableSet.univ
    (mt Measure.measure_univ_eq_zero.mp hμ) fun x _ ↦ measure_singleton x

/-- If `X : Ω → α` is `AEMeasurable` under a nonzero finite measure `P` on `[MeasurableEq α]` and
its pushforward law `P.map X` is atomless (`NullSingletonClass (P.map X)`), then
`mutualInfoRV X X P = ⊤`. -/
theorem mutualInfoRV_self_eq_top
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableEq α]
    {X : Ω → α} {P : Measure Ω} [IsFiniteMeasure P] (hP : P ≠ 0)
    (hX : AEMeasurable X P) [NullSingletonClass (P.map X)] :
    mutualInfoRV X X P = ⊤ := by
  have hmap : P.map (fun ω ↦ (X ω, X ω)) = (P.map X).map (fun x ↦ (x, x)) := by
    let diag : α → α × α := fun x ↦ (x, x)
    have hdiag : Measurable diag := measurable_id.prodMk measurable_id
    change P.map (diag ∘ X) = (P.map X).map diag
    exact (AEMeasurable.map_map_of_aemeasurable hdiag.aemeasurable hX).symm
  have hPX_ne : P.map X ≠ 0 := by
    intro h0
    have huniv : P.map X Set.univ = 0 := by simp [h0]
    rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ] at huniv
    exact hP (Measure.measure_univ_eq_zero.mp huniv)
  rw [mutualInfoRV_def, hmap]
  exact mutualInfo_map_diag_eq_top (P.map X) hPX_ne

/-- **Infinite mutual information for non-atomic deterministic targets**: if `Y` agrees
`P`-almost everywhere with a measurable function `f ∘ X` and `P.map Y` is atomless
(`NullSingletonClass (P.map Y)`), then `mutualInfoRV X Y P = ⊤`. -/
theorem mutualInfoRV_comp_eq_top
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) [NullSingletonClass (P.map Y)]
    {f : α → β} (hf : Measurable f) (hYX : Y =ᵐ[P] f ∘ X) :
    mutualInfoRV X Y P = ⊤ := by
  have hY : AEMeasurable Y P := (hf.comp_aemeasurable hX).congr hYX.symm
  have hself : mutualInfoRV Y Y P = ⊤ :=
    mutualInfoRV_self_eq_top (IsProbabilityMeasure.ne_zero P) hY
  have hdpe : mutualInfoRV Y Y P ≤ mutualInfoRV X Y P := by
    rw [mutualInfoRV_congr hYX .rfl]
    exact mutualInfoRV_comp_le hX hY hf measurable_id
  rw [hself] at hdpe
  exact top_le_iff.mp hdpe

/-- **Zero-or-infinite dichotomy for deterministic targets**: if `Y` agrees `P`-almost everywhere
with `f ∘ X` and `Y` is either `P`-almost everywhere constant or has atomless law `P.map Y`, then
`mutualInfoRV X Y P = 0 ∨ mutualInfoRV X Y P = ⊤`. -/
theorem mutualInfoRV_comp_eq_zero_or_top
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {f : α → β} (hf : Measurable f) (hYX : Y =ᵐ[P] f ∘ X)
    (h : (∃ c : β, Y =ᵐ[P] fun _ ↦ c) ∨ NullSingletonClass (P.map Y)) :
    mutualInfoRV X Y P = 0 ∨ mutualInfoRV X Y P = ⊤ := by
  rcases h with ⟨c, hc⟩ | _
  · exact Or.inl (mutualInfoRV_eq_zero_of_ae_const_right hX hc)
  · exact Or.inr (mutualInfoRV_comp_eq_top hX hf hYX)

end InfiniteSelfMutualInfo

section DiscreteBridge

/-- **Finite-alphabet conditional mutual information bridge**: when `α`, `β`, and `γ` are finite
standard Borel spaces (with `α` and `β` nonempty), the disintegrated kernel conditional mutual
information `condMutualInfoRV X Y U P` equals `ENNReal.ofReal (condMutualInfoRVReal X Y U P)`. -/
theorem condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [Fintype γ] [MeasurableSpace γ] [StandardBorelSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P = ENNReal.ofReal (condMutualInfoRVReal X Y U P) := by
  have hchain_enn := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX hY hU
  have hfin_lhs : mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_fintype _ _ P
  have hfin_sum : mutualInfoRV X U P + condMutualInfoRV X Y U P ≠ ⊤ := by
    rwa [← hchain_enn]
  have hfin_xu : mutualInfoRV X U P ≠ ⊤ := (ENNReal.add_ne_top.mp hfin_sum).1
  have hfin_cond : condMutualInfoRV X Y U P ≠ ⊤ := (ENNReal.add_ne_top.mp hfin_sum).2
  have hchain_real :
      (mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P).toReal =
        (mutualInfoRV X U P).toReal + (condMutualInfoRV X Y U P).toReal := by
    rw [hchain_enn, ENNReal.toReal_add hfin_xu hfin_cond]
  let he : (α × (γ × β)) ≃ᵐ ((α × β) × γ) :=
    { toEquiv :=
        { toFun := fun p ↦ ((p.1, p.2.2), p.2.1)
          invFun := fun q ↦ (q.1.1, (q.2, q.1.2))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hjoint_ent :
      shannonEntropyRVReal (fun ω ↦ (X ω, (U ω, Y ω))) P =
        shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), U ω)) P := by
    change shannonEntropyRVReal (he.symm ∘ fun ω ↦ ((X ω, Y ω), U ω)) P = _
    exact shannonEntropyRVReal_comp_equiv he.symm ((hX.prodMk hY).prodMk hU)
  have hUY_ent :
      shannonEntropyRVReal (fun ω ↦ (U ω, Y ω)) P =
        shannonEntropyRVReal (fun ω ↦ (Y ω, U ω)) P := by
    change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, U ω)) P = _
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hY.prodMk hU)
  have hlhs_ent :
      (mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P).toReal =
        shannonEntropyRVReal X P + shannonEntropyRVReal (fun ω ↦ (Y ω, U ω)) P -
          shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), U ω)) P := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint hX (hU.prodMk hY), hUY_ent, hjoint_ent]
  have hxu_ent :
      (mutualInfoRV X U P).toReal =
        shannonEntropyRVReal X P + shannonEntropyRVReal U P -
          shannonEntropyRVReal (fun ω ↦ (X ω, U ω)) P :=
    toReal_mutualInfoRV_eq_add_sub_joint hX hU
  have hcond_toReal : (condMutualInfoRV X Y U P).toReal = condMutualInfoRVReal X Y U P := by
    rw [condMutualInfoRVReal_eq_joint hX hY hU]
    linarith
  rw [← hcond_toReal, ENNReal.ofReal_toReal hfin_cond]

/-- On finite standard Borel spaces, `(condMutualInfoRV X Y U P).toReal` equals
`condMutualInfoRVReal X Y U P`. -/
theorem toReal_condMutualInfoRV_eq_condMutualInfoRVReal
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [Fintype γ] [MeasurableSpace γ] [StandardBorelSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    (condMutualInfoRV X Y U P).toReal = condMutualInfoRVReal X Y U P := by
  rw [condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hX hY hU,
    ENNReal.toReal_ofReal (condMutualInfoRVReal_nonneg hX hY hU)]

end DiscreteBridge

section Witnesses

/-- **Non-vacuity witness for the deterministic mutual-information dichotomy and discrete
bridge**:
1. Under the standard Gaussian `gaussianReal 0 1` on `ℝ`,
   `mutualInfoRV id id (gaussianReal 0 1) = ⊤`.
2. Under the Dirac measure `Measure.dirac (0 : ℝ)` on `ℝ`,
   `mutualInfoRV id id (Measure.dirac 0) = 0`.
3. Under the two-coin XOR channel on `Bool × Bool`, `condMutualInfoRVReal` agrees with
   `condMutualInfoRV` and equals `Real.log 2 > 0`. -/
theorem exists_real_mutualInfoRV_self_zero_and_top :
    mutualInfoRV id id (gaussianReal (0 : ℝ) 1) = ⊤ ∧
    mutualInfoRV id id (Measure.dirac (0 : ℝ)) = 0 ∧
    condMutualInfoRVReal Prod.fst Prod.snd (fun p : Bool × Bool ↦ xor p.1 p.2)
      (uniformBoolMeasure.prod uniformBoolMeasure) = Real.log 2 := by
  have : NullSingletonClass ((gaussianReal (0 : ℝ) 1).map id) := by
    rw [Measure.map_id]
    exact nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨mutualInfoRV_self_eq_top (IsProbabilityMeasure.ne_zero _) aemeasurable_id,
    mutualInfoRV_self_eq_zero_of_ae_const (c := (0 : ℝ)) (ae_iff.mpr (by simp)), ?_⟩
  have hbridge := toReal_condMutualInfoRV_eq_condMutualInfoRVReal
    (X := Prod.fst) (Y := Prod.snd) (U := fun p : Bool × Bool ↦ xor p.1 p.2)
    (P := uniformBoolMeasure.prod uniformBoolMeasure)
    measurable_fst.aemeasurable measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
  rw [← hbridge, condMutualInfoRV_xor_bool, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]

end Witnesses

end InformationTheory

end
