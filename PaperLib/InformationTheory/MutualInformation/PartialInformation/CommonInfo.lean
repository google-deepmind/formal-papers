module

public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deterministic Refinement, Gács–Körner Common Information, and Set-Intersection Redundancy

Deterministic refinement preorder on discrete finite-valued random variables, data-processing
monotonicity, Gács–Körner common information, preorder and deterministic set-intersection
redundant information, Williams–Beer redundancy axioms, Gács–Körner tightness, and strict
target-asymmetry witnesses, proved under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.detRefines`: deterministic refinement preorder $X \sqsubset_P Y$.
- `PaperLib.InformationTheory.preorderSetIntersectionRedSet`,
  `PaperLib.InformationTheory.preorderSetIntersectionRed`: preorder set-intersection redundancy.
- `PaperLib.InformationTheory.setIntersectionRedSet`,
  `PaperLib.InformationTheory.setIntersectionRed`: deterministic set-intersection redundancy.
- `PaperLib.InformationTheory.gacsKornerCommonInfoSet`,
  `PaperLib.InformationTheory.gacsKornerCommonInfo`: Gács–Körner common information.
- `PaperLib.InformationTheory.IsGacsKornerTight`: Gács–Körner tightness of a variable family.

## Main results

- `PaperLib.InformationTheory.detRefines_refl`, `PaperLib.InformationTheory.detRefines_trans`,
  `PaperLib.InformationTheory.detRefines_const_left`,
  `PaperLib.InformationTheory.detRefines_comp_self`,
  `PaperLib.InformationTheory.detRefines_eval_pi`,
  `PaperLib.InformationTheory.detRefines_comp_equiv_left`,
  `PaperLib.InformationTheory.detRefines_comp_equiv_right`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_le_of_detRefines`: preorder laws and
  data-processing monotonicity under deterministic refinement.
- `PaperLib.InformationTheory.preorderSetIntersectionRed_union_eq`,
  `PaperLib.InformationTheory.bddAbove_setIntersectionRedSet`,
  `PaperLib.InformationTheory.nonempty_setIntersectionRedSet`,
  `PaperLib.InformationTheory.setIntersectionRed_nonneg`,
  `PaperLib.InformationTheory.setIntersectionRed_le_shannonEntropyRVReal`,
  `PaperLib.InformationTheory.setIntersectionRed_le_mutualInfoRV`,
  `PaperLib.InformationTheory.bddAbove_gacsKornerCommonInfoSet`,
  `PaperLib.InformationTheory.nonempty_gacsKornerCommonInfoSet`,
  `PaperLib.InformationTheory.gacsKornerCommonInfo_nonneg`,
  `PaperLib.InformationTheory.gacsKornerCommonInfo_le_shannonEntropyRVReal`,
  `PaperLib.InformationTheory.mem_setIntersectionRedSet_of_detRefines`,
  `PaperLib.InformationTheory.le_setIntersectionRed_of_detRefines`,
  `PaperLib.InformationTheory.mem_gacsKornerCommonInfoSet_of_detRefines`,
  `PaperLib.InformationTheory.le_gacsKornerCommonInfo_of_detRefines`: bounds and feasibility
  lemmas for set-intersection redundancy and Gács–Körner common information.
- `PaperLib.InformationTheory.setIntersectionRed_comp_equiv`,
  `PaperLib.InformationTheory.gacsKornerCommonInfo_comp_equiv`,
  `PaperLib.InformationTheory.setIntersectionRed_singleton`,
  `PaperLib.InformationTheory.setIntersectionRed_mono_surjective`,
  `PaperLib.InformationTheory.setIntersectionRed_mono_castSucc`,
  `PaperLib.InformationTheory.setIntersectionRed_eq_gacsKornerCommonInfo`,
  `PaperLib.InformationTheory.gacsKornerCommonInfo_le_setIntersectionRed_erase`,
  `PaperLib.InformationTheory.setIntersectionRed_erase_eq_of_isGacsKornerTight`: Williams–Beer
  axioms, target-inclusion identity, and Gács–Körner tightness consequences.
- `PaperLib.InformationTheory.exists_bool_gacsKornerCommonInfo_zero_and_pos`,
  `PaperLib.InformationTheory.exists_bool_setIntersectionRed_target_asymm`: binary benchmarks and
  strict target-asymmetry witness.

## References

- T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, doi:10.1002/047174882x, ISBN 978-0-471-24195-9,
  Zbl 1140.94001.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), 2nd ed., Cambridge University Press, ISBN 978-0-521-19681-9, Zbl 1256.94002.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory* (2010),
  arXiv:1001.3404, doi:10.48550/arxiv.1001.3404.
- P. L. Williams and R. D. Beer, *Nonnegative Decomposition of Multivariate Information* (2010),
  arXiv:1004.2515, doi:10.48550/arxiv.1004.2515.
- S. Salamatian, A. Cohen, and M. Médard, *Maximum Entropy Functions: Approximate Gacs-Korner for
  Distributed Compression* (2016), arXiv:1604.03877, doi:10.48550/arxiv.1604.03877.
* Aobo Lyu, Bing Yuan, Ou Deng, Mingzhe Yang, Jiang Zhang, *System Information Decomposition*,
  arXiv:2306.08288 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section MeasureHelpers

private lemma snd_real_singleton_eq {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (y : Y) :
    ρ.snd.real {y} = ∑ x : X, ρ.real {(x, y)} := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set Y) =
      ((Finset.univ ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
      ext ⟨x', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
    Finset.sum_product_right, Finset.sum_singleton]; rfl

private lemma singleton_real_eq_zero_of_snd {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ : Measure (X × Y)} [IsFiniteMeasure ρ] {y : Y} (hy : ρ.snd.real {y} = 0) (x : X) :
    ρ.real {(x, y)} = 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  have hle : ρ.real {(x, y)} ≤ ρ.snd.real {y} := by
    rw [snd_real_singleton_eq ρ y]
    exact Finset.single_le_sum (f := fun x' ↦ ρ.real {(x', y)})
      (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ x)
  exact le_antisymm (hle.trans_eq hy) measureReal_nonneg

private lemma fst_real_singleton_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (x : X) :
    ρ.fst.real {x} = ∑ y : Y, ρ.real {(x, y)} := by
  rw [← Measure.snd_map_swap, snd_real_singleton_eq]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
    show Prod.swap ⁻¹' ({(y, x)} : Set (Y × X)) = {(x, y)} by ext ⟨a, b⟩; simp [and_comm],
    Measure.real]

private lemma prod_real_singleton_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (x : X) (y : Y) :
    (μ.prod ν).real {(x, y)} = μ.real {x} * ν.real {y} := by
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    Measure.real, Measure.real]

private lemma measure_eq_of_singleton_real {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ x : X, μ.real {x} = ν.real {x}) : μ = ν := by
  have hpmf : μ.toPMF = ν.toPMF := PMF.ext fun x ↦ by
    rw [Measure.toPMF_apply, Measure.toPMF_apply,
      ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)]
    exact h x
  rw [← μ.toPMF_toMeasure, hpmf, ν.toPMF_toMeasure]

end MeasureHelpers

section DeterministicRefinement

variable {Ω α β γ α' β' : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]

/-- Deterministic refinement $X \sqsubset_P Y$: $H_{P,\mathbb{R}}(X \mid Y) = 0$. -/
@[expose] def detRefines (P : Measure Ω) (X : Ω → α) (Y : Ω → β) : Prop :=
  condEntropyRVReal X Y P = 0

/-- Definitional unfolding of `detRefines`. -/
lemma detRefines_def (P : Measure Ω) (X : Ω → α) (Y : Ω → β) :
    detRefines P X Y = (condEntropyRVReal X Y P = 0) := rfl

/-- Characterization of deterministic refinement via vanishing conditional entropy. -/
@[grind =]
lemma detRefines_iff (P : Measure Ω) (X : Ω → α) (Y : Ω → β) :
    detRefines P X Y ↔ condEntropyRVReal X Y P = 0 := Iff.rfl

/-- Deterministic refinement is reflexive on a.e.-measurable random variables. -/
@[simp]
theorem detRefines_refl [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) : detRefines P X X :=
  condEntropyRVReal_comp_self (g := id) measurable_id hX

/-- Deterministic refinement is transitive on a.e.-measurable random variables. -/
theorem detRefines_trans [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hAB : detRefines P A B) (hBC : detRefines P B C) : detRefines P A C := by
  rw [detRefines_iff] at hAB hBC ⊢
  have hswapL : condEntropyRVReal (fun ω ↦ (B ω, A ω)) C P =
      condEntropyRVReal (fun ω ↦ (A ω, B ω)) C P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (A ω, B ω)) C P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hA.prodMk hB) hC
  have hswapR : condEntropyRVReal A (fun ω ↦ (C ω, B ω)) P =
      condEntropyRVReal A (fun ω ↦ (B ω, C ω)) P := by
    change condEntropyRVReal A (MeasurableEquiv.prodComm ∘ fun ω ↦ (B ω, C ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hA (hB.prodMk hC)
  have h1 := condEntropyRVReal_prod_left hB hA hC
  have h2 := condEntropyRVReal_prod_left hA hB hC
  have h3 := condEntropyRVReal_prod_right_le hA hC hB
  have h4 : 0 ≤ condEntropyRVReal A C P := condEntropyRVReal_nonneg A C P
  have h5 : 0 ≤ condEntropyRVReal B (fun ω ↦ (A ω, C ω)) P := condEntropyRVReal_nonneg _ _ P
  linarith

/-- Every constant random variable deterministically refines any a.e.-measurable variable. -/
@[simp]
theorem detRefines_const_left [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : α)
    {Y : Ω → β} (hY : AEMeasurable Y P) : detRefines P (fun _ : Ω ↦ c) Y :=
  condEntropyRVReal_const_left c hY

/-- Any measurable function of $Y$ deterministically refines $Y$. -/
@[simp]
theorem detRefines_comp_self [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : β → α}
    {Y : Ω → β} (hg : Measurable g) (hY : AEMeasurable Y P) : detRefines P (g ∘ Y) Y :=
  condEntropyRVReal_comp_self hg hY

/-- Each coordinate projection of an indexed family of random variables deterministically refines
the joint family. -/
@[simp]
theorem detRefines_eval_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → Type*}
    [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)] [∀ i, MeasurableSingletonClass (δ i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Π i : ι, Ω → δ i}
    (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    detRefines P (X i) (fun ω j ↦ X j ω) := by
  rw [detRefines_iff]
  convert condEntropyRVReal_comp_self (g := Function.eval i) (measurable_pi_apply i)
    (AEMeasurable.of_eval hX)
  rfl

/-- Deterministic refinement is invariant under measurable equivalences on the left. -/
theorem detRefines_comp_equiv_left [Fintype α'] [MeasurableSpace α']
    [MeasurableSingletonClass β] [MeasurableSingletonClass α']
    (e : α ≃ᵐ α') {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    detRefines P (e ∘ X) Y ↔ detRefines P X Y := by
  rw [detRefines_iff, detRefines_iff, condEntropyRVReal_comp_equiv_left e hX hY]

/-- Deterministic refinement is invariant under measurable equivalences on the right. -/
theorem detRefines_comp_equiv_right [Fintype β'] [MeasurableSpace β']
    [MeasurableSingletonClass α] [MeasurableSingletonClass β']
    (e : β ≃ᵐ β') {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    detRefines P X (e ∘ Y) ↔ detRefines P X Y := by
  rw [detRefines_iff, detRefines_iff, condEntropyRVReal_comp_equiv_right e hX hY]

/-- When $Q \sqsubset_P Y$, mutual information equals Shannon entropy:
$I_{P,\mathbb{R}}(Q; Y) = H_{P,\mathbb{R}}(Q)$. -/
theorem toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → α} {Y : Ω → β}
    (hQ : Measurable Q) (hY : Measurable Y) (hQY : detRefines P Q Y) :
    (mutualInfoRV Q Y P).toReal = shannonEntropyRVReal Q P := by
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQ.aemeasurable hY.aemeasurable,
    (detRefines_iff P Q Y).1 hQY, sub_zero]

/-- **Data-processing monotonicity under deterministic refinement**: if $A \sqsubset_P B$, then
$I_{P,\mathbb{R}}(A; Z) \le I_{P,\mathbb{R}}(B; Z)$. -/
theorem toReal_mutualInfoRV_le_of_detRefines [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {Z : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hAB : detRefines P A B) :
    (mutualInfoRV A Z P).toReal ≤ (mutualInfoRV B Z P).toReal := by
  classical
  let _ : Fintype γ := Fintype.ofFinite γ
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hdet := (condEntropyRVReal_eq_zero_iff_measureReal hA hB).1 ((detRefines_iff P A B).1 hAB)
  let f : β → α := fun b ↦ if hb : P.real (B ⁻¹' {b}) ≠ 0 then (hdet b hb).choose else A ω₀
  let μ : Measure (α × β) := P.map fun ω ↦ (A ω, B ω)
  let ν : Measure ((α × β) × γ) := P.map fun ω ↦ ((A ω, B ω), Z ω)
  have hμ_sing : ∀ (a : α) (b : β),
      μ.real {(a, b)} = P.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) := fun a b ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hA.prodMk hB) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
  have hμ_snd : ∀ b : β, μ.snd.real {b} = P.real (B ⁻¹' {b}) := fun b ↦ by
    rw [Measure.snd_map_prodMk₀ hA hB, Measure.real,
      Measure.map_apply_of_aemeasurable hB (measurableSet_singleton b), Measure.real]
  have hμ_off : ∀ (a : α) (b : β), a ≠ f b → μ.real {(a, b)} = 0 := fun a b hab ↦ by
    by_cases hb : P.real (B ⁻¹' {b}) = 0
    · exact singleton_real_eq_zero_of_snd ((hμ_snd b).trans hb) a
    · have hfb : f b = (hdet b hb).choose := dite_eq_left hb
      have hchoose : μ.real {(f b, b)} = μ.snd.real {b} := by
        rw [hμ_sing, hμ_snd, hfb]; exact (hdet b hb).choose_spec
      have hsum : μ.snd.real {b} = ∑ x : α, μ.real {(x, b)} := snd_real_singleton_eq μ b
      have hsingle : μ.real {(f b, b)} ≤ ∑ x ∈ Finset.univ.erase a, μ.real {(x, b)} :=
        Finset.single_le_sum (f := fun x ↦ μ.real {(x, b)}) (fun _ _ ↦ measureReal_nonneg)
          (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ (f b)⟩)
      have hle : μ.real {(a, b)} + μ.real {(f b, b)} ≤ ∑ x : α, μ.real {(x, b)} := by
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ μ.real {(x, b)}) (Finset.mem_univ a)]
        linarith
      linarith [measureReal_nonneg (μ := μ) (s := {(a, b)})]
  have hν_off : ∀ (a : α) (b : β) (z : γ), a ≠ f b → ν.real {((a, b), z)} = 0 :=
    fun a b z hab ↦ by
      have hfst : ν.fst = μ := Measure.fst_map_prodMk₀ (hA.prodMk hB) hZ
      have hle : ν.real {((a, b), z)} ≤ μ.real {(a, b)} := by
        rw [← hfst, fst_real_singleton_eq ν (a, b)]
        exact Finset.single_le_sum (f := fun z' ↦ ν.real {((a, b), z')})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ z)
      exact le_antisymm (hle.trans_eq (hμ_off a b hab)) measureReal_nonneg
  have hmap_eq : P.map (fun ω ↦ (A ω, Z ω)) = P.map (fun ω ↦ ((f ∘ B) ω, Z ω)) := by
    refine measure_eq_of_singleton_real _ _ fun ⟨a, z⟩ ↦ ?_
    let gA : (α × β) × γ → α × γ := fun p ↦ (p.1.1, p.2)
    let gB : (α × β) × γ → α × γ := fun p ↦ (f p.1.2, p.2)
    have hPA : P.map (fun ω ↦ (A ω, Z ω)) = ν.map gA := by
      rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
        ((hA.prodMk hB).prodMk hZ)]; rfl
    have hPB : P.map (fun ω ↦ ((f ∘ B) ω, Z ω)) = ν.map gB := by
      rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
        ((hA.prodMk hB).prodMk hZ)]; rfl
    rw [hPA, hPB, Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, z)),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, z)),
      show gA ⁻¹' ({(a, z)} : Set (α × γ)) =
        (((Finset.univ.filter fun x : α ↦ x = a) ×ˢ Finset.univ) ×ˢ ({z} : Finset γ) :
          Finset ((α × β) × γ)) by ext ⟨⟨x, b⟩, w⟩; simp [gA, eq_comm],
      show gB ⁻¹' ({(a, z)} : Set (α × γ)) =
        ((Finset.univ ×ˢ (Finset.univ.filter fun b : β ↦ f b = a)) ×ˢ ({z} : Finset γ) :
          Finset ((α × β) × γ)) by ext ⟨⟨x, b⟩, w⟩; simp [gB, eq_comm],
      ← sum_measure_singleton, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _]
    simp only [Finset.sum_product_right, Finset.sum_singleton, Finset.sum_filter,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hfb
    · subst hfb
      exact (Finset.sum_eq_single (f b) (fun x _ hx ↦ hν_off x b z hx)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).symm
    · exact hν_off a b z (Ne.symm hfb)
  have hle : mutualInfoRV A Z P ≤ mutualInfoRV B Z P := by
    rw [mutualInfoRV_def, hmap_eq, ← mutualInfoRV_def]
    exact mutualInfoRV_comp_le hB hZ Measurable.of_discrete measurable_id
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype B Z P) hle

end DeterministicRefinement

section PreorderRedundancy

/-- Feasible mutual-information value set for preorder set-intersection redundancy. -/
@[expose] def preorderSetIntersectionRedSet {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ∀ {k₁ k₂ : ℕ}, (Ω → Fin (k₁ + 1)) → (Ω → Fin (k₂ + 1)) → Prop)
    {kX : ι → ℕ} (X : ∀ i : ι, Ω → Fin (kX i + 1))
    {kY : ℕ} (Y : Ω → Fin (kY + 1)) : Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (Q : Ω → Fin (k + 1)),
    Measurable Q ∧ (∀ i : ι, R Q (X i)) ∧ r = (mutualInfoRV Q Y P).toReal}

/-- Definitional unfolding of `preorderSetIntersectionRedSet`. -/
lemma preorderSetIntersectionRedSet_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ∀ {k₁ k₂ : ℕ}, (Ω → Fin (k₁ + 1)) → (Ω → Fin (k₂ + 1)) → Prop)
    {kX : ι → ℕ} (X : ∀ i : ι, Ω → Fin (kX i + 1))
    {kY : ℕ} (Y : Ω → Fin (kY + 1)) :
    preorderSetIntersectionRedSet P R X Y =
      {r : ℝ | ∃ (k : ℕ) (Q : Ω → Fin (k + 1)),
        Measurable Q ∧ (∀ i : ι, R Q (X i)) ∧ r = (mutualInfoRV Q Y P).toReal} := rfl

/-- Preorder set-intersection redundant information $I_\cap^{\sqsubset}(X \to Y; P)$. -/
@[expose] def preorderSetIntersectionRed {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ∀ {k₁ k₂ : ℕ}, (Ω → Fin (k₁ + 1)) → (Ω → Fin (k₂ + 1)) → Prop)
    {kX : ι → ℕ} (X : ∀ i : ι, Ω → Fin (kX i + 1))
    {kY : ℕ} (Y : Ω → Fin (kY + 1)) : ℝ :=
  sSup (preorderSetIntersectionRedSet P R X Y)

/-- Definitional unfolding of `preorderSetIntersectionRed`. -/
lemma preorderSetIntersectionRed_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ∀ {k₁ k₂ : ℕ}, (Ω → Fin (k₁ + 1)) → (Ω → Fin (k₂ + 1)) → Prop)
    {kX : ι → ℕ} (X : ∀ i : ι, Ω → Fin (kX i + 1))
    {kY : ℕ} (Y : Ω → Fin (kY + 1)) :
    preorderSetIntersectionRed P R X Y = sSup (preorderSetIntersectionRedSet P R X Y) := rfl

/-- **Union-target invariance** for preorder set-intersection redundancy: when $Y$ is included
among the sources and target $U$ agrees with $Y$ in mutual information on all feasible $Q$,
replacing target $U$ by target $Y$ leaves $I_\cap^{\sqsubset}((Y, X) \to -; P)$ unchanged. -/
theorem preorderSetIntersectionRed_union_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (R : ∀ {k₁ k₂ : ℕ}, (Ω → Fin (k₁ + 1)) → (Ω → Fin (k₂ + 1)) → Prop)
    {kX : ι → ℕ} (X : ∀ i : ι, Ω → Fin (kX i + 1))
    {kY : ℕ} (Y : Ω → Fin (kY + 1)) {kU : ℕ} (U : Ω → Fin (kU + 1))
    (hUY : ∀ {k : ℕ} (Q : Ω → Fin (k + 1)), Measurable Q →
      (∀ i : ι, R Q (X i)) → R Q Y →
      (mutualInfoRV Q U P).toReal ≤ (mutualInfoRV Q Y P).toReal)
    (hYU : ∀ {k : ℕ} (Q : Ω → Fin (k + 1)), Measurable Q →
      (∀ i : ι, R Q (X i)) → R Q Y →
      (mutualInfoRV Q Y P).toReal ≤ (mutualInfoRV Q U P).toReal) :
    preorderSetIntersectionRed P R
      (fun j : Option ι ↦ match j with | none => Y | some i => X i :
        ∀ j : Option ι, Ω → Fin (Option.elim j kY kX + 1)) U =
    preorderSetIntersectionRed P R
      (fun j : Option ι ↦ match j with | none => Y | some i => X i :
        ∀ j : Option ι, Ω → Fin (Option.elim j kY kX + 1)) Y := by
  let YX : ∀ j : Option ι, Ω → Fin (Option.elim j kY kX + 1) :=
    fun j ↦ match j with | none => Y | some i => X i
  have hset : preorderSetIntersectionRedSet P R YX U = preorderSetIntersectionRedSet P R YX Y := by
    ext r
    simp only [preorderSetIntersectionRedSet_def, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ exists_congr fun Q ↦ and_congr_right fun hQ ↦ ?_
    refine and_congr_right fun hYX ↦ ?_
    have hRY : R Q Y := hYX none
    have hRX : ∀ i : ι, R Q (X i) := fun i ↦ hYX (some i)
    have heq : (mutualInfoRV Q U P).toReal = (mutualInfoRV Q Y P).toReal :=
      le_antisymm (hUY Q hQ hRX hRY) (hYU Q hQ hRX hRY)
    rw [heq]
  rw [preorderSetIntersectionRed_def, preorderSetIntersectionRed_def, hset]

end PreorderRedundancy

section SetIntersectionAndCommonInfo

variable {Ω ι ι' : Type*} [MeasurableSpace Ω]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
  {α' : ι' → Type*} [∀ i', Fintype (α' i')] [∀ i', MeasurableSpace (α' i')]
  {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- Feasible mutual-information value set for deterministic set-intersection redundancy. -/
@[expose] def setIntersectionRedSet (P : Measure Ω) (X : Π i : ι, Ω → α i) (Y : Ω → β) :
    Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (Q : Ω → Fin (k + 1)),
    Measurable Q ∧ (∀ i : ι, detRefines P Q (X i)) ∧ r = (mutualInfoRV Q Y P).toReal}

/-- Definitional unfolding of `setIntersectionRedSet`. -/
lemma setIntersectionRedSet_def (P : Measure Ω) (X : Π i : ι, Ω → α i) (Y : Ω → β) :
    setIntersectionRedSet P X Y =
      {r : ℝ | ∃ (k : ℕ) (Q : Ω → Fin (k + 1)),
        Measurable Q ∧ (∀ i : ι, detRefines P Q (X i)) ∧ r = (mutualInfoRV Q Y P).toReal} := rfl

/-- Deterministic set-intersection redundant information $I_\cap(X \to Y; P)$. -/
@[expose] def setIntersectionRed (P : Measure Ω) (X : Π i : ι, Ω → α i) (Y : Ω → β) : ℝ :=
  sSup (setIntersectionRedSet P X Y)

/-- Definitional unfolding of `setIntersectionRed`. -/
lemma setIntersectionRed_def (P : Measure Ω) (X : Π i : ι, Ω → α i) (Y : Ω → β) :
    setIntersectionRed P X Y = sSup (setIntersectionRedSet P X Y) := rfl

/-- Feasible Shannon-entropy value set for Gács–Körner common information. -/
@[expose] def gacsKornerCommonInfoSet (P : Measure Ω) (X : Π i : ι, Ω → α i) : Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (Q : Ω → Fin (k + 1)),
    Measurable Q ∧ (∀ i : ι, detRefines P Q (X i)) ∧ r = shannonEntropyRVReal Q P}

/-- Definitional unfolding of `gacsKornerCommonInfoSet`. -/
lemma gacsKornerCommonInfoSet_def (P : Measure Ω) (X : Π i : ι, Ω → α i) :
    gacsKornerCommonInfoSet P X =
      {r : ℝ | ∃ (k : ℕ) (Q : Ω → Fin (k + 1)),
        Measurable Q ∧ (∀ i : ι, detRefines P Q (X i)) ∧ r = shannonEntropyRVReal Q P} := rfl

/-- Gács–Körner common information $C_{\mathrm{GK}}(X; P)$. -/
@[expose] def gacsKornerCommonInfo (P : Measure Ω) (X : Π i : ι, Ω → α i) : ℝ :=
  sSup (gacsKornerCommonInfoSet P X)

/-- Definitional unfolding of `gacsKornerCommonInfo`. -/
lemma gacsKornerCommonInfo_def (P : Measure Ω) (X : Π i : ι, Ω → α i) :
    gacsKornerCommonInfo P X = sSup (gacsKornerCommonInfoSet P X) := rfl

private lemma toReal_mutualInfoRV_le_shannonEntropyRVReal_right [Finite γ] [Fintype β]
    [MeasurableSingletonClass γ] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → γ} {Y : Ω → β}
    (hQ : AEMeasurable Q P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Q Y P).toReal ≤ shannonEntropyRVReal Y P := by
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [mutualInfoRV_comm hQ hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hQ]
  linarith [condEntropyRVReal_nonneg Y Q P]

private lemma shannonEntropyRVReal_nonneg_of_prob [Fintype γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {Q : Ω → γ} (hQ : AEMeasurable Q P) :
    0 ≤ shannonEntropyRVReal Q P :=
  ENNReal.toReal_nonneg.trans
    (toReal_mutualInfoRV_le_shannonEntropyRVReal_right
      (Q := fun _ : Ω ↦ (0 : Fin 1)) aemeasurable_const hQ)

/-- `setIntersectionRedSet P X Y` is bounded above by $H_{P,\mathbb{R}}(Y)$. -/
theorem bddAbove_setIntersectionRedSet
    [Finite β] [MeasurableSingletonClass β] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Π i : ι, Ω → α i) {Y : Ω → β} (hY : Measurable Y) :
    BddAbove (setIntersectionRedSet P X Y) := by
  let _ : Fintype β := Fintype.ofFinite β
  exact ⟨shannonEntropyRVReal Y P, fun _ ⟨_, _, hQ, _, hr⟩ ↦
    hr ▸ toReal_mutualInfoRV_le_shannonEntropyRVReal_right hQ.aemeasurable hY.aemeasurable⟩

/-- `setIntersectionRedSet P X Y` is nonempty, witnessed by constant random variables. -/
theorem nonempty_setIntersectionRedSet [∀ i, MeasurableSingletonClass (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} (hX : ∀ i, Measurable (X i)) (Y : Ω → β) :
    (setIntersectionRedSet P X Y).Nonempty :=
  ⟨(mutualInfoRV (fun _ : Ω ↦ (0 : Fin 1)) Y P).toReal, 0, fun _ ↦ 0, measurable_const,
    fun i ↦ detRefines_const_left 0 (hX i).aemeasurable, rfl⟩

/-- Deterministic set-intersection redundancy is nonnegative. -/
theorem setIntersectionRed_nonneg
    (P : Measure Ω) (X : Π i : ι, Ω → α i) (Y : Ω → β) :
    0 ≤ setIntersectionRed P X Y := by
  rw [setIntersectionRed_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

/-- Deterministic set-intersection redundancy is bounded above by $H_{P,\mathbb{R}}(Y)$. -/
theorem setIntersectionRed_le_shannonEntropyRVReal
    [Fintype β] [MeasurableSingletonClass β] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Π i : ι, Ω → α i) {Y : Ω → β} (hY : Measurable Y) :
    setIntersectionRed P X Y ≤ shannonEntropyRVReal Y P := by
  rw [setIntersectionRed_def]
  exact Real.sSup_le
    (fun _ ⟨_, _, hQ, _, hr⟩ ↦
      hr ▸ toReal_mutualInfoRV_le_shannonEntropyRVReal_right hQ.aemeasurable hY.aemeasurable)
    (shannonEntropyRVReal_nonneg_of_prob P hY.aemeasurable)

/-- Deterministic set-intersection redundancy is bounded above by $I_{P,\mathbb{R}}(X_i; Y)$ for
every source index $i \in \iota$. -/
theorem setIntersectionRed_le_mutualInfoRV [∀ i, MeasurableSingletonClass (α i)]
    [Finite β] [MeasurableSingletonClass β] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Π i : ι, Ω → α i) {Y : Ω → β} (i : ι)
    (hX : Measurable (X i)) (hY : Measurable Y) :
    setIntersectionRed P X Y ≤ (mutualInfoRV (X i) Y P).toReal := by
  rw [setIntersectionRed_def]
  exact Real.sSup_le
    (fun _ ⟨_, Q, hQ, hQX, hr⟩ ↦
      hr ▸ toReal_mutualInfoRV_le_of_detRefines hQ.aemeasurable hX.aemeasurable hY.aemeasurable
        (hQX i))
    ENNReal.toReal_nonneg

/-- `gacsKornerCommonInfoSet P X` is bounded above whenever $\iota$ is nonempty. -/
theorem bddAbove_gacsKornerCommonInfoSet [∀ i, MeasurableSingletonClass (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty ι]
    {X : Π i : ι, Ω → α i} (hX : ∀ i, Measurable (X i)) :
    BddAbove (gacsKornerCommonInfoSet P X) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨shannonEntropyRVReal (X i) P, fun _ ⟨_, Q, hQ, hQX, hr⟩ ↦ ?_⟩
  rw [hr, ← toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hQ (hX i) (hQX i)]
  exact toReal_mutualInfoRV_le_shannonEntropyRVReal_right hQ.aemeasurable (hX i).aemeasurable

/-- `gacsKornerCommonInfoSet P X` is nonempty, witnessed by constant random variables. -/
theorem nonempty_gacsKornerCommonInfoSet [∀ i, MeasurableSingletonClass (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} (hX : ∀ i, Measurable (X i)) :
    (gacsKornerCommonInfoSet P X).Nonempty :=
  ⟨shannonEntropyRVReal (fun _ : Ω ↦ (0 : Fin 1)) P, 0, fun _ ↦ 0, measurable_const,
    fun i ↦ detRefines_const_left 0 (hX i).aemeasurable, rfl⟩

/-- Gács–Körner common information is nonnegative. -/
theorem gacsKornerCommonInfo_nonneg
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Π i : ι, Ω → α i) :
    0 ≤ gacsKornerCommonInfo P X := by
  rw [gacsKornerCommonInfo_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hQ, _, hr⟩ ↦
    hr ▸ shannonEntropyRVReal_nonneg_of_prob P hQ.aemeasurable

/-- Gács–Körner common information is bounded above by $H_{P,\mathbb{R}}(X_i)$ for every
$i \in \iota$. -/
theorem gacsKornerCommonInfo_le_shannonEntropyRVReal [∀ i, MeasurableSingletonClass (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Π i : ι, Ω → α i) (i : ι) (hX : Measurable (X i)) :
    gacsKornerCommonInfo P X ≤ shannonEntropyRVReal (X i) P := by
  rw [gacsKornerCommonInfo_def]
  refine Real.sSup_le (fun _ ⟨_, Q, hQ, hQX, hr⟩ ↦ ?_)
    (shannonEntropyRVReal_nonneg_of_prob P hX.aemeasurable)
  rw [hr, ← toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hQ hX (hQX i)]
  exact toReal_mutualInfoRV_le_shannonEntropyRVReal_right hQ.aemeasurable hX.aemeasurable

private def finEquivOfIsProbabilityMeasure [Fintype γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Ω → γ) :
    γ ≃ᵐ Fin ((Fintype.card γ - 1) + 1) :=
  have hpos : 0 < Fintype.card γ := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact Fintype.card_pos_iff.2 ⟨Q ω₀⟩
  let e : γ ≃ Fin ((Fintype.card γ - 1) + 1) :=
    (Fintype.equivFin γ).trans (finCongr (Nat.sub_add_cancel hpos).symm)
  ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩

/-- Any finite-valued random variable $Q$ refining all $X_i$ contributes
$I_{P,\mathbb{R}}(Q; Y)$ to `setIntersectionRedSet P X Y`. -/
theorem mem_setIntersectionRedSet_of_detRefines [∀ i, MeasurableSingletonClass (α i)]
    [Fintype γ] [MeasurableSingletonClass γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} {Y : Ω → β} {Q : Ω → γ}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) (hQ : Measurable Q)
    (hQX : ∀ i : ι, detRefines P Q (X i)) :
    (mutualInfoRV Q Y P).toReal ∈ setIntersectionRedSet P X Y := by
  let e := finEquivOfIsProbabilityMeasure P Q
  refine ⟨Fintype.card γ - 1, e ∘ Q, e.measurable.comp hQ,
    fun i ↦ (detRefines_comp_equiv_left e hQ.aemeasurable (hX i).aemeasurable).2 (hQX i), ?_⟩
  have hle₁ : mutualInfoRV (e ∘ Q) Y P ≤ mutualInfoRV Q Y P :=
    mutualInfoRV_comp_le hQ.aemeasurable hY.aemeasurable e.measurable measurable_id
  have hle₂ : mutualInfoRV Q Y P ≤ mutualInfoRV (e ∘ Q) Y P := by
    have hcomp : e.symm ∘ (e ∘ Q) = Q := by funext ω; simp
    conv_lhs => rw [← hcomp]
    exact mutualInfoRV_comp_le (e.measurable.comp hQ).aemeasurable hY.aemeasurable
      e.symm.measurable measurable_id
  exact congrArg ENNReal.toReal (le_antisymm hle₁ hle₂).symm

/-- Lower bound on `setIntersectionRed P X Y` from any finite-valued $Q$ refining all $X_i$. -/
theorem le_setIntersectionRed_of_detRefines [∀ i, MeasurableSingletonClass (α i)]
    [Finite β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} {Y : Ω → β} {Q : Ω → γ}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) (hQ : Measurable Q)
    (hQX : ∀ i : ι, detRefines P Q (X i)) :
    (mutualInfoRV Q Y P).toReal ≤ setIntersectionRed P X Y :=
  le_csSup (bddAbove_setIntersectionRedSet P X hY)
    (mem_setIntersectionRedSet_of_detRefines P hX hY hQ hQX)

/-- Any finite-valued random variable $Q$ refining all $X_i$ contributes
$H_{P,\mathbb{R}}(Q)$ to `gacsKornerCommonInfoSet P X`. -/
theorem mem_gacsKornerCommonInfoSet_of_detRefines [∀ i, MeasurableSingletonClass (α i)]
    [Fintype γ] [MeasurableSingletonClass γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} {Q : Ω → γ}
    (hX : ∀ i, Measurable (X i)) (hQ : Measurable Q)
    (hQX : ∀ i : ι, detRefines P Q (X i)) :
    shannonEntropyRVReal Q P ∈ gacsKornerCommonInfoSet P X := by
  let e := finEquivOfIsProbabilityMeasure P Q
  exact ⟨Fintype.card γ - 1, e ∘ Q, e.measurable.comp hQ,
    fun i ↦ (detRefines_comp_equiv_left e hQ.aemeasurable (hX i).aemeasurable).2 (hQX i),
    (shannonEntropyRVReal_comp_equiv e hQ.aemeasurable).symm⟩

/-- Lower bound on `gacsKornerCommonInfo P X` from any finite-valued $Q$ refining all $X_i$. -/
theorem le_gacsKornerCommonInfo_of_detRefines [∀ i, MeasurableSingletonClass (α i)]
    [Fintype γ] [MeasurableSingletonClass γ] (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty ι]
    {X : Π i : ι, Ω → α i} {Q : Ω → γ}
    (hX : ∀ i, Measurable (X i)) (hQ : Measurable Q)
    (hQX : ∀ i : ι, detRefines P Q (X i)) :
    shannonEntropyRVReal Q P ≤ gacsKornerCommonInfo P X :=
  le_csSup (bddAbove_gacsKornerCommonInfoSet P hX)
    (mem_gacsKornerCommonInfoSet_of_detRefines P hX hQ hQX)

/-- **Source permutation invariance** of deterministic set-intersection redundancy. -/
theorem setIntersectionRed_comp_equiv
    (P : Measure Ω) (X : Π i : ι, Ω → α i) (Y : Ω → β) (σ : ι' ≃ ι) :
    setIntersectionRed P (fun i' ↦ X (σ i')) Y = setIntersectionRed P X Y := by
  have hset : setIntersectionRedSet P (fun i' ↦ X (σ i')) Y = setIntersectionRedSet P X Y := by
    ext r
    simp only [setIntersectionRedSet_def, Set.mem_ofPred_eq]
    exact exists_congr fun k ↦ exists_congr fun Q ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ Equiv.forall_congr σ fun _ ↦ Iff.rfl
  rw [setIntersectionRed_def, setIntersectionRed_def, hset]

/-- **Source permutation invariance** of Gács–Körner common information. -/
theorem gacsKornerCommonInfo_comp_equiv
    (P : Measure Ω) (X : Π i : ι, Ω → α i) (σ : ι' ≃ ι) :
    gacsKornerCommonInfo P (fun i' ↦ X (σ i')) = gacsKornerCommonInfo P X := by
  have hset : gacsKornerCommonInfoSet P (fun i' ↦ X (σ i')) = gacsKornerCommonInfoSet P X := by
    ext r
    simp only [gacsKornerCommonInfoSet_def, Set.mem_ofPred_eq]
    exact exists_congr fun k ↦ exists_congr fun Q ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ Equiv.forall_congr σ fun _ ↦ Iff.rfl
  rw [gacsKornerCommonInfo_def, gacsKornerCommonInfo_def, hset]

/-- **Self-redundancy** on a singleton source family:
$I_\cap((X_0) \to Y; P) = I_{P,\mathbb{R}}(X_0; Y)$. -/
theorem setIntersectionRed_singleton [Finite β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSingletonClass γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Fin 1 → Ω → γ} {Y : Ω → β}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) :
    setIntersectionRed P X Y = (mutualInfoRV (X 0) Y P).toReal := by
  refine le_antisymm (setIntersectionRed_le_mutualInfoRV P X 0 (hX 0) hY) ?_
  exact le_setIntersectionRed_of_detRefines P hX hY (hX 0) fun i ↦ by
    fin_cases i; exact detRefines_refl (hX 0).aemeasurable

/-- **Monotonicity under surjective reindexing** of source families. -/
theorem setIntersectionRed_mono_surjective [∀ i', MeasurableSingletonClass (α' i')]
    [Finite β] [MeasurableSingletonClass β] (P : Measure Ω) [IsProbabilityMeasure P]
    {X' : Π i' : ι', Ω → α' i'} {Y : Ω → β}
    (hX' : ∀ i', Measurable (X' i')) (hY : Measurable Y)
    {f : ι → ι'} (hf : Function.Surjective f) :
    setIntersectionRed P X' Y ≤ setIntersectionRed P (fun i ↦ X' (f i)) Y := by
  have hbdd : BddAbove (setIntersectionRedSet P (fun i ↦ X' (f i)) Y) := by
    obtain ⟨M, hM⟩ := bddAbove_setIntersectionRedSet P X' hY
    refine ⟨M, fun r ⟨k, Q, hQ, hQX, hr⟩ ↦ hM ⟨k, Q, hQ, fun i' ↦ ?_, hr⟩⟩
    obtain ⟨i, rfl⟩ := hf i'
    exact hQX i
  have hsub : setIntersectionRedSet P X' Y ⊆
      setIntersectionRedSet P (fun i ↦ X' (f i)) Y := by
    rintro r ⟨k, Q, hQ, hQX', hr⟩
    exact ⟨k, Q, hQ, fun i ↦ hQX' (f i), hr⟩
  rw [setIntersectionRed_def, setIntersectionRed_def]
  exact csSup_le_csSup hbdd (nonempty_setIntersectionRedSet P hX' Y) hsub

/-- **Monotonicity under dropping a source variable**: restricting `Fin (n + 1)` to `Fin n`
via `Fin.castSucc` cannot decrease set-intersection redundancy. -/
theorem setIntersectionRed_mono_castSucc [Finite β] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {δ : Fin (n + 1) → Type*} [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)]
    [∀ i, MeasurableSingletonClass (δ i)]
    {X : Π i : Fin (n + 1), Ω → δ i} {Y : Ω → β}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) :
    setIntersectionRed P X Y ≤ setIntersectionRed P (fun j : Fin n ↦ X j.castSucc) Y := by
  have hsub : setIntersectionRedSet P X Y ⊆
      setIntersectionRedSet P (fun j : Fin n ↦ X j.castSucc) Y := by
    rintro r ⟨k, Q, hQ, hQX, hr⟩
    exact ⟨k, Q, hQ, fun j ↦ hQX j.castSucc, hr⟩
  rw [setIntersectionRed_def, setIntersectionRed_def]
  exact csSup_le_csSup (bddAbove_setIntersectionRedSet P (fun j : Fin n ↦ X j.castSucc) hY)
    (nonempty_setIntersectionRedSet P hX Y) hsub

/-- **Target-inclusive system identity**: when the target $X_i$ is one of the sources,
$I_\cap(X \to X_i; P) = C_{\mathrm{GK}}(X; P)$. -/
theorem setIntersectionRed_eq_gacsKornerCommonInfo [∀ i, MeasurableSingletonClass (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} (hX : ∀ i, Measurable (X i)) (i : ι) :
    setIntersectionRed P X (X i) = gacsKornerCommonInfo P X := by
  have hset : setIntersectionRedSet P X (X i) = gacsKornerCommonInfoSet P X := by
    ext r
    simp only [setIntersectionRedSet_def, gacsKornerCommonInfoSet_def, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ exists_congr fun Q ↦ and_congr_right fun hQ ↦ ?_
    refine and_congr_right fun hQX ↦ ?_
    rw [toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines hQ (hX i) (hQX i)]
  rw [setIntersectionRed_def, gacsKornerCommonInfo_def, hset]

/-- **Lower bound on target-excluded redundancy**: omitting $X_i$ from the source constraints
cannot decrease redundancy toward $X_i$, so
$C_{\mathrm{GK}}(X; P) \le I_\cap((X_j)_{j \ne i} \to X_i; P)$. -/
theorem gacsKornerCommonInfo_le_setIntersectionRed_erase [∀ i, MeasurableSingletonClass (α i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Π i : ι, Ω → α i} (hX : ∀ i, Measurable (X i)) (i : ι) :
    gacsKornerCommonInfo P X ≤ setIntersectionRed P (fun j : {j : ι // j ≠ i} ↦ X j.val) (X i) := by
  rw [← setIntersectionRed_eq_gacsKornerCommonInfo P hX i]
  have hsub : setIntersectionRedSet P X (X i) ⊆
      setIntersectionRedSet P (fun j : {j : ι // j ≠ i} ↦ X j.val) (X i) := by
    rintro r ⟨k, Q, hQ, hQX, hr⟩
    exact ⟨k, Q, hQ, fun j ↦ hQX j.val, hr⟩
  rw [setIntersectionRed_def, setIntersectionRed_def]
  exact csSup_le_csSup
    (bddAbove_setIntersectionRedSet P (fun j : {j : ι // j ≠ i} ↦ X j.val) (hX i))
    (nonempty_setIntersectionRedSet P hX (X i)) hsub

/-- **Gács–Körner tightness**: omitting any source variable $X_i$ from the refinement constraints
leaves the redundancy toward $X_i$ equal to $C_{\mathrm{GK}}(X; P)$. -/
@[expose] def IsGacsKornerTight
    (P : Measure Ω) (X : Π i : ι, Ω → α i) : Prop :=
  ∀ i : ι, setIntersectionRed P (fun j : {j : ι // j ≠ i} ↦ X j.val) (X i) =
    gacsKornerCommonInfo P X

/-- Definitional unfolding of `IsGacsKornerTight`. -/
lemma isGacsKornerTight_def
    (P : Measure Ω) (X : Π i : ι, Ω → α i) :
    IsGacsKornerTight P X =
      (∀ i : ι, setIntersectionRed P (fun j : {j : ι // j ≠ i} ↦ X j.val) (X i) =
        gacsKornerCommonInfo P X) := by rfl

/-- Characterization of Gács–Körner tightness. -/
@[grind =]
lemma isGacsKornerTight_iff
    (P : Measure Ω) (X : Π i : ι, Ω → α i) :
    IsGacsKornerTight P X ↔
      ∀ i : ι, setIntersectionRed P (fun j : {j : ι // j ≠ i} ↦ X j.val) (X i) =
        gacsKornerCommonInfo P X := by rfl

/-- Under Gács–Körner tightness, target-excluded redundancy equals $C_{\mathrm{GK}}(X; P)$. -/
theorem setIntersectionRed_erase_eq_of_isGacsKornerTight
    {P : Measure Ω} {X : Π i : ι, Ω → α i} (hTight : IsGacsKornerTight P X) (i : ι) :
    setIntersectionRed P (fun j : {j : ι // j ≠ i} ↦ X j.val) (X i) =
      gacsKornerCommonInfo P X :=
  hTight i

end SetIntersectionAndCommonInfo

section Witnesses

private lemma apply_eq_of_detRefines_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hAB : detRefines P A B)
    {ω₁ ω₂ : Ω} (hP₁ : 0 < P.real {ω₁}) (hP₂ : 0 < P.real {ω₂})
    (hB_eq : B ω₁ = B ω₂) : A ω₁ = A ω₂ := by
  classical
  let b : β := B ω₁
  let μ : Measure (α × β) := P.map fun ω ↦ (A ω, B ω)
  have hμ_sing : ∀ x : α, μ.real {(x, b)} = P.real (A ⁻¹' {x} ∩ B ⁻¹' {b}) := fun x ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hA.prodMk hB) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]
  have hμ_snd : μ.snd.real {b} = P.real (B ⁻¹' {b}) := by
    rw [Measure.snd_map_prodMk₀ hA hB, Measure.real,
      Measure.map_apply_of_aemeasurable hB (measurableSet_singleton b), Measure.real]
  have hB_pos : P.real (B ⁻¹' {b}) ≠ 0 := by
    have hsub : ({ω₁} : Set Ω) ⊆ B ⁻¹' {b} := fun ω hω ↦ by
      rw [Set.mem_singleton_iff.1 hω, Set.mem_preimage, Set.mem_singleton_iff]
    exact (hP₁.trans_le (measureReal_mono hsub)).ne'
  obtain ⟨a, ha⟩ :=
    (condEntropyRVReal_eq_zero_iff_measureReal hA hB).1 ((detRefines_iff P A B).1 hAB) b hB_pos
  have ha_eq : ∀ ω : Ω, 0 < P.real {ω} → B ω = b → A ω = a := fun ω hPω hBω ↦ by
    by_contra hne
    have hsub : ({ω} : Set Ω) ⊆ A ⁻¹' {A ω} ∩ B ⁻¹' {b} := fun z hz ↦ by
      rw [Set.mem_singleton_iff.1 hz]; exact ⟨rfl, hBω⟩
    have hpos : 0 < μ.real {(A ω, b)} := by
      rw [hμ_sing]; exact hPω.trans_le (measureReal_mono hsub)
    have hsum : μ.snd.real {b} = ∑ x : α, μ.real {(x, b)} := snd_real_singleton_eq μ b
    have hsingle : μ.real {(a, b)} ≤ ∑ x ∈ Finset.univ.erase (A ω), μ.real {(x, b)} :=
      Finset.single_le_sum (f := fun x ↦ μ.real {(x, b)}) (fun _ _ ↦ measureReal_nonneg)
        (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ a⟩)
    have hle : μ.real {(A ω, b)} + μ.real {(a, b)} ≤ ∑ x : α, μ.real {(x, b)} := by
      rw [← Finset.add_sum_erase Finset.univ (fun x ↦ μ.real {(x, b)}) (Finset.mem_univ (A ω))]
      linarith
    have ha' : μ.real {(a, b)} = μ.snd.real {b} := by rw [hμ_sing, hμ_snd, ha]
    linarith
  exact (ha_eq ω₁ hP₁ rfl).trans (ha_eq ω₂ hP₂ hB_eq.symm).symm

private lemma toReal_mutualInfoRV_const_left {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : α) {Y : Ω → β} (hY : Measurable Y) :
    (mutualInfoRV (fun _ : Ω ↦ c) Y P).toReal = 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal aemeasurable_const hY.aemeasurable,
    condEntropyRVReal_const_left c hY.aemeasurable, shannonEntropyRVReal_const, sub_zero]

/-- **Binary common-information and redundancy benchmark**: on `Bool × Bool`, independent fair
coins have zero Gács–Körner common information and zero set-intersection redundancy, whereas
identical fair coins attain $\log 2$ for both. -/
theorem exists_bool_gacsKornerCommonInfo_zero_and_pos :
    (∃ (P : Measure (Bool × Bool)) (X : Fin 2 → Bool × Bool → Bool) (Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ Measurable Y ∧
        gacsKornerCommonInfo P X = 0 ∧ setIntersectionRed P X Y = 0) ∧
    (∃ (P : Measure (Bool × Bool)) (X : Fin 2 → Bool × Bool → Bool) (Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ Measurable Y ∧
        gacsKornerCommonInfo P X = Real.log 2 ∧ setIntersectionRed P X Y = Real.log 2) := by
  let u : PMF Bool := PMF.uniformFintype Bool
  let P₀ : Measure (Bool × Bool) := u.toMeasure.prod u.toMeasure
  let Xind : Fin 2 → Bool × Bool → Bool := fun i ↦ if i = 0 then Prod.fst else Prod.snd
  let Xdiag : Fin 2 → Bool × Bool → Bool := fun _ ↦ Prod.fst
  have hXind : ∀ i, Measurable (Xind i) := fun i ↦ by fin_cases i <;> fun_prop
  have hXdiag : ∀ i, Measurable (Xdiag i) := fun _ ↦ measurable_fst
  have hP₀_pos : ∀ z : Bool × Bool, 0 < P₀.real {z} := fun ⟨a, b⟩ ↦ by
    rw [prod_real_singleton_eq, Measure.real, Measure.real,
      u.toMeasure_apply_singleton a (measurableSet_singleton a),
      u.toMeasure_apply_singleton b (measurableSet_singleton b)]
    simp [u, Fintype.card_bool]
  have hconst_of_ind : ∀ {k : ℕ} (Q : Bool × Bool → Fin (k + 1)), Measurable Q →
      (∀ i, detRefines P₀ Q (Xind i)) → ∀ z : Bool × Bool, Q z = Q (false, false) :=
    fun Q hQ hQX z ↦ by
      have hfst : detRefines P₀ Q Prod.fst := hQX 0
      have hsnd : detRefines P₀ Q Prod.snd := hQX 1
      have hff_ft : Q (false, false) = Q (false, true) :=
        apply_eq_of_detRefines_singleton hQ.aemeasurable measurable_fst.aemeasurable hfst
          (hP₀_pos _) (hP₀_pos _) rfl
      have hff_tf : Q (false, false) = Q (true, false) :=
        apply_eq_of_detRefines_singleton hQ.aemeasurable measurable_snd.aemeasurable hsnd
          (hP₀_pos _) (hP₀_pos _) rfl
      have hft_tt : Q (false, true) = Q (true, true) :=
        apply_eq_of_detRefines_singleton hQ.aemeasurable measurable_snd.aemeasurable hsnd
          (hP₀_pos _) (hP₀_pos _) rfl
      rcases z with ⟨a, b⟩
      cases a <;> cases b
      · rfl
      · exact hff_ft.symm
      · exact hff_tf.symm
      · exact (hff_ft.trans hft_tt).symm
  have hent_fst : shannonEntropyRVReal Prod.fst P₀ = Real.log 2 := by
    have hmap : P₀.map Prod.fst = u.toMeasure := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff u).2 rfl, Fintype.card_bool, Nat.cast_ofNat]
  refine ⟨⟨P₀, Xind, Prod.fst, inferInstance, hXind, measurable_fst, ?_, ?_⟩,
    ⟨P₀, Xdiag, Prod.fst, inferInstance, hXdiag, measurable_fst, ?_, ?_⟩⟩
  · refine le_antisymm ?_ (gacsKornerCommonInfo_nonneg P₀ Xind)
    rw [gacsKornerCommonInfo_def]
    refine Real.sSup_le (fun r ⟨k, Q, hQ, hQX, hr⟩ ↦ ?_) le_rfl
    have hQeq : Q = fun _ ↦ Q (false, false) := funext (hconst_of_ind Q hQ hQX)
    rw [hr, hQeq, shannonEntropyRVReal_const]
  · refine le_antisymm ?_ (setIntersectionRed_nonneg P₀ Xind Prod.fst)
    rw [setIntersectionRed_def]
    refine Real.sSup_le (fun r ⟨k, Q, hQ, hQX, hr⟩ ↦ ?_) le_rfl
    have hQeq : Q = fun _ ↦ Q (false, false) := funext (hconst_of_ind Q hQ hQX)
    rw [hr, hQeq, toReal_mutualInfoRV_const_left P₀ (Q (false, false)) measurable_fst]
  · refine le_antisymm ?_ ?_
    · rw [← hent_fst]; exact gacsKornerCommonInfo_le_shannonEntropyRVReal P₀ Xdiag 0 measurable_fst
    · rw [← hent_fst]
      exact le_gacsKornerCommonInfo_of_detRefines P₀ hXdiag measurable_fst fun _ ↦
        detRefines_refl measurable_fst.aemeasurable
  · refine le_antisymm ?_ ?_
    · rw [← hent_fst]
      exact setIntersectionRed_le_shannonEntropyRVReal P₀ Xdiag measurable_fst
    · have hmi : (mutualInfoRV Prod.fst Prod.fst P₀).toReal = Real.log 2 := by
        rw [toReal_mutualInfoRV_eq_shannonEntropyRVReal_of_detRefines measurable_fst measurable_fst
          (detRefines_refl measurable_fst.aemeasurable), hent_fst]
      rw [← hmi]
      exact le_setIntersectionRed_of_detRefines P₀ hXdiag measurable_fst measurable_fst fun _ ↦
        detRefines_refl measurable_fst.aemeasurable

/-- **Target-asymmetry sharpness witness**: on `Bool × Bool` with product measure
$\mathrm{Bernoulli}(1/2) \otimes \mathrm{Bernoulli}(1/4)$ and $X_0(z) = z_1$, $X_1(z) = z_1$,
$X_2(z) = z_1 \oplus z_2$, omitting $X_2$ yields strictly positive redundancy
$\log 2 - h_{\mathrm{bin}}(1/4) > 0$, whereas omitting $X_0$ yields $0 = C_{\mathrm{GK}}(X; P)$. -/
theorem exists_bool_setIntersectionRed_target_asymm :
    ∃ (P : Measure (Bool × Bool)) (X : Fin 3 → Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧
        setIntersectionRed P (fun j : {j : Fin 3 // j ≠ 2} ↦ X j.val) (X 2) =
          Real.log 2 - Real.binEntropy (4⁻¹ : ℝ) ∧
        0 < Real.log 2 - Real.binEntropy (4⁻¹ : ℝ) ∧
        setIntersectionRed P (fun j : {j : Fin 3 // j ≠ 0} ↦ X j.val) (X 0) = 0 ∧
        gacsKornerCommonInfo P X = 0 := by
  let p₁ : PMF Bool := PMF.uniformFintype Bool
  let p₂ : PMF Bool := PMF.ofFintype (fun b : Bool ↦ cond b (4⁻¹ : ℝ≥0∞) (3 * 4⁻¹)) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← one_mul (4⁻¹ : ℝ≥0∞),
      ← mul_assoc (3 : ℝ≥0∞), ← add_mul, show (1 : ℝ≥0∞) + 3 * 1 = 4 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let P : Measure (Bool × Bool) := p₁.toMeasure.prod p₂.toMeasure
  let X : Fin 3 → Bool × Bool → Bool := ![Prod.fst, Prod.fst, fun z ↦ xor z.1 z.2]
  have hX : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hp₁_t : (p₁ true).toReal = (2⁻¹ : ℝ) := by simp [p₁]
  have hp₁_f : (p₁ false).toReal = (2⁻¹ : ℝ) := by simp [p₁]
  have hp₂_t : (p₂ true).toReal = (4⁻¹ : ℝ) := by simp [p₂]
  have hp₂_f : (p₂ false).toReal = (3 / 4 : ℝ) := by
    simp only [p₂, PMF.ofFintype_apply, Bool.cond_false, ENNReal.toReal_mul]; norm_num
  have hP_tt : P.real {(true, true)} = (8⁻¹ : ℝ) := by
    rw [prod_real_singleton_eq, Measure.real, Measure.real,
      p₁.toMeasure_apply_singleton true (measurableSet_singleton true),
      p₂.toMeasure_apply_singleton true (measurableSet_singleton true), hp₁_t, hp₂_t]; norm_num
  have hP_tf : P.real {(true, false)} = (3 / 8 : ℝ) := by
    rw [prod_real_singleton_eq, Measure.real, Measure.real,
      p₁.toMeasure_apply_singleton true (measurableSet_singleton true),
      p₂.toMeasure_apply_singleton false (measurableSet_singleton false), hp₁_t, hp₂_f]; norm_num
  have hP_ft : P.real {(false, true)} = (8⁻¹ : ℝ) := by
    rw [prod_real_singleton_eq, Measure.real, Measure.real,
      p₁.toMeasure_apply_singleton false (measurableSet_singleton false),
      p₂.toMeasure_apply_singleton true (measurableSet_singleton true), hp₁_f, hp₂_t]; norm_num
  have hP_ff : P.real {(false, false)} = (3 / 8 : ℝ) := by
    rw [prod_real_singleton_eq, Measure.real, Measure.real,
      p₁.toMeasure_apply_singleton false (measurableSet_singleton false),
      p₂.toMeasure_apply_singleton false (measurableSet_singleton false), hp₁_f, hp₂_f]; norm_num
  have hP_pos : ∀ z : Bool × Bool, 0 < P.real {z} := fun ⟨a, b⟩ ↦ by
    cases a <;> cases b <;> simp [hP_tt, hP_tf, hP_ft, hP_ff]
  have hX2_map : ∀ y : Bool, (P.map (X 2)).real {y} = (2⁻¹ : ℝ) := fun y ↦ by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
      show X 2 ⁻¹' ({y} : Set Bool) =
        ((Finset.univ.filter fun z : Bool × Bool ↦ X 2 z = y : Finset (Bool × Bool)) :
          Set (Bool × Bool)) by ext z; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _,
      Finset.sum_filter, Fintype.sum_prod_type]
    cases y
    · simp only [Fintype.sum_bool, X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Bool.xor_true, Bool.not_true, ↓reduceIte, Bool.xor_false]
      change P.real {(true, true)} + 0 + (0 + P.real {(false, false)}) = 2⁻¹
      rw [hP_tt, hP_ff]; norm_num
    · simp only [Fintype.sum_bool, X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Bool.xor_true, Bool.not_true, ↓reduceIte, Bool.xor_false]
      change 0 + P.real {(true, false)} + (P.real {(false, true)} + 0) = 2⁻¹
      rw [hP_tf, hP_ft]; norm_num
  have hH_X2 : shannonEntropyRVReal (X 2) P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool, hX2_map true,
      hX2_map false]
    simp only [Real.negMulLog, Real.log_inv]; ring
  let ρ : Measure (Bool × Bool) := P.map fun z ↦ (X 2 z, X 0 z)
  have hρ_sing : ∀ x y : Bool, ρ.real {(x, y)} =
      ∑ z : Bool × Bool, if (X 2 z, X 0 z) = (x, y) then P.real {z} else 0 := fun x y ↦ by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, y)),
      show (fun z : Bool × Bool ↦ (X 2 z, X 0 z)) ⁻¹' ({(x, y)} : Set (Bool × Bool)) =
        ((Finset.univ.filter fun z : Bool × Bool ↦ (X 2 z, X 0 z) = (x, y) :
          Finset (Bool × Bool)) : Set (Bool × Bool)) by ext z; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _,
      Finset.sum_filter]; rfl
  have hρ_eval : ∀ x y : Bool, ρ.real {(x, y)} =
      (if xor true true = x ∧ true = y then P.real {(true, true)} else 0) +
      (if xor true false = x ∧ true = y then P.real {(true, false)} else 0) +
      (if xor false true = x ∧ false = y then P.real {(false, true)} else 0) +
      (if xor false false = x ∧ false = y then P.real {(false, false)} else 0) :=
    fun x y ↦ by
      rw [hρ_sing, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero, Prod.mk.injEq]
      ring
  have hρ_tt : ρ.real {(true, true)} = (3 / 8 : ℝ) := by rw [hρ_eval]; simp [hP_tf]
  have hρ_ft : ρ.real {(false, true)} = (8⁻¹ : ℝ) := by rw [hρ_eval]; simp [hP_tt]
  have hρ_tf : ρ.real {(true, false)} = (8⁻¹ : ℝ) := by rw [hρ_eval]; simp [hP_ft]
  have hρ_ff : ρ.real {(false, false)} = (3 / 8 : ℝ) := by rw [hρ_eval]; simp [hP_ff]
  have hρ_snd_t : ρ.snd.real {true} = (2⁻¹ : ℝ) := by
    rw [snd_real_singleton_eq, Fintype.sum_bool, hρ_tt, hρ_ft]; norm_num
  have hρ_snd_f : ρ.snd.real {false} = (2⁻¹ : ℝ) := by
    rw [snd_real_singleton_eq, Fintype.sum_bool, hρ_tf, hρ_ff]; norm_num
  have hcond : condEntropyRVReal (X 2) (X 0) P = Real.binEntropy (4⁻¹ : ℝ) := by
    rw [condEntropyRVReal_def]
    change condEntropyReal ρ = Real.binEntropy (4⁻¹ : ℝ)
    rw [condEntropyReal_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      hρ_snd_t, hρ_snd_f, hρ_tt, hρ_ft, hρ_tf, hρ_ff,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have hlog1 : Real.log ((2⁻¹ : ℝ) / (3 / 8 : ℝ)) = -Real.log (3 / 4 : ℝ) := by
      rw [show (2⁻¹ : ℝ) / (3 / 8 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog2 : Real.log ((2⁻¹ : ℝ) / (8⁻¹ : ℝ)) = -Real.log (4⁻¹ : ℝ) := by
      rw [show (2⁻¹ : ℝ) / (8⁻¹ : ℝ) = (4⁻¹ : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog1, hlog2, show (1 - (4⁻¹ : ℝ)) = 3 / 4 by norm_num]; ring
  have hmi02 : (mutualInfoRV (X 0) (X 2) P).toReal = Real.log 2 - Real.binEntropy (4⁻¹ : ℝ) := by
    rw [mutualInfoRV_comm (hX 0).aemeasurable (hX 2).aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX 2).aemeasurable (hX 0).aemeasurable,
      hH_X2, hcond]
  have hred2 : setIntersectionRed P (fun j : {j : Fin 3 // j ≠ 2} ↦ X j.val) (X 2) =
      Real.log 2 - Real.binEntropy (4⁻¹ : ℝ) := by
    rw [← hmi02]
    refine le_antisymm
      (setIntersectionRed_le_mutualInfoRV P (fun j : {j : Fin 3 // j ≠ 2} ↦ X j.val)
        ⟨0, by decide⟩ (hX 0) (hX 2)) ?_
    refine le_setIntersectionRed_of_detRefines P (fun j ↦ hX j.val) (hX 2) (hX 0) fun j ↦ ?_
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact detRefines_refl (hX 0).aemeasurable
    · exact detRefines_refl (hX 0).aemeasurable
    · exact False.elim (hj rfl)
  have hpos_gap : 0 < Real.log 2 - Real.binEntropy (4⁻¹ : ℝ) := by
    have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    have hlog23 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num : (2 / 3 : ℝ) ≠ 1)
    have hbin_eq : Real.binEntropy (4⁻¹ : ℝ) - Real.log 2 =
        (4⁻¹ : ℝ) * Real.log 2 + (3 / 4 : ℝ) * Real.log (2 / 3) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog]
      rw [show (1 - (4⁻¹ : ℝ)) = 3 / 4 by norm_num,
        show Real.log (4⁻¹ : ℝ) = -Real.log 4 by rw [Real.log_inv],
        show Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) by rw [← inv_div, Real.log_inv],
        show Real.log (4 : ℝ) = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
        show Real.log (4 / 3 : ℝ) = Real.log 2 + Real.log (2 / 3) by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
      ring
    linarith
  have hconst_erase0 : ∀ {k : ℕ} (Q : Bool × Bool → Fin (k + 1)), Measurable Q →
      (∀ j : {j : Fin 3 // j ≠ 0}, detRefines P Q (X j.val)) →
      ∀ z : Bool × Bool, Q z = Q (false, false) := fun Q hQ hQX z ↦ by
    have hfst : detRefines P Q Prod.fst := hQX ⟨1, by decide⟩
    have hxor : detRefines P Q (fun w : Bool × Bool ↦ xor w.1 w.2) := hQX ⟨2, by decide⟩
    have htt_tf : Q (true, true) = Q (true, false) :=
      apply_eq_of_detRefines_singleton hQ.aemeasurable measurable_fst.aemeasurable hfst
        (hP_pos _) (hP_pos _) rfl
    have hft_ff : Q (false, true) = Q (false, false) :=
      apply_eq_of_detRefines_singleton hQ.aemeasurable measurable_fst.aemeasurable hfst
        (hP_pos _) (hP_pos _) rfl
    have htf_ft : Q (true, false) = Q (false, true) :=
      apply_eq_of_detRefines_singleton hQ.aemeasurable Measurable.of_discrete.aemeasurable hxor
        (hP_pos _) (hP_pos _) rfl
    rcases z with ⟨a, b⟩
    cases a <;> cases b <;> simp [htt_tf, hft_ff, htf_ft]
  have hred0 : setIntersectionRed P (fun j : {j : Fin 3 // j ≠ 0} ↦ X j.val) (X 0) = 0 := by
    refine le_antisymm ?_ (setIntersectionRed_nonneg P _ _)
    rw [setIntersectionRed_def]
    refine Real.sSup_le (fun r ⟨k, Q, hQ, hQX, hr⟩ ↦ ?_) le_rfl
    have hQeq : Q = fun _ ↦ Q (false, false) := funext (hconst_erase0 Q hQ hQX)
    rw [hr, hQeq, toReal_mutualInfoRV_const_left P (Q (false, false)) (hX 0)]
  have hgk0 : gacsKornerCommonInfo P X = 0 :=
    le_antisymm ((gacsKornerCommonInfo_le_setIntersectionRed_erase P hX 0).trans_eq hred0)
      (gacsKornerCommonInfo_nonneg P X)
  exact ⟨P, X, inferInstance, hX, hred2, hpos_gap, hred0, hgk0⟩

end Witnesses

end PaperLib.InformationTheory

end
