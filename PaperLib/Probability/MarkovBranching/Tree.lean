module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Continuous-Time Ulam–Harris Markov Branching Trees

Constructs the canonical continuous-time Ulam–Harris Markov branching tree sample space and product
probability measure (`ProbabilityTheory.ContinuousBranchingSample`,
`ProbabilityTheory.continuousBranchingMeasure`), subtree shifts (`ProbabilityTheory.branchSubtree`),
root decomposition (`ProbabilityTheory.branchSplitRoot`), depth-truncated population counts
(`ProbabilityTheory.branchAliveCountLe`), and total population size
(`ProbabilityTheory.continuousBranchingCountENN`, `ProbabilityTheory.continuousBranchingCount`).

## Main declarations

- `ProbabilityTheory.ContinuousBranchingSample`, `ProbabilityTheory.continuousBranchingMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_continuousBranchingMeasure`.
- `ProbabilityTheory.branchSubtree`, `ProbabilityTheory.branchSplitRoot`,
  `ProbabilityTheory.map_branchSplitRoot_continuousBranchingMeasure`,
  `ProbabilityTheory.map_eval_fst_continuousBranchingMeasure`.
- `ProbabilityTheory.branchAliveCountLe`, `ProbabilityTheory.continuousBranchingCountENN`,
  `ProbabilityTheory.continuousBranchingCount` (with monotonicity and measurability APIs).

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory
/-! ### 1. Canonical Continuous-Time Ulam–Harris Tree Sample Space and Law -/

section SampleSpaceAndLaw

/-- Canonical Ulam–Harris tree sample space pairing vertex lifetimes with offspring counts. -/
abbrev ContinuousBranchingSample : Type := (List ℕ → ℝ) × (List ℕ → ℕ)

/-- Canonical product measure
$\bigl(\bigotimes_u \mathrm{Exp}(\mu)\bigr) \otimes \bigl(\bigotimes_u \nu\bigr)$. -/
def continuousBranchingMeasure (μ : ℝ) (ν : PMF ℕ) : Measure ContinuousBranchingSample :=
  (Measure.infinitePi fun _ : List ℕ ↦ expMeasure μ).prod
    (Measure.infinitePi fun _ : List ℕ ↦ ν.toMeasure)

/-- Definitional unfolding of `ProbabilityTheory.continuousBranchingMeasure`. -/
theorem continuousBranchingMeasure_def (μ : ℝ) (ν : PMF ℕ) :
    continuousBranchingMeasure μ ν = (Measure.infinitePi fun _ : List ℕ ↦ expMeasure μ).prod
      (Measure.infinitePi fun _ : List ℕ ↦ ν.toMeasure) := rfl

/-- When $\mu > 0$, `ProbabilityTheory.continuousBranchingMeasure` is a probability measure. -/
instance instIsProbabilityMeasureContinuousBranchingMeasure (μ : ℝ) [Fact (0 < μ)] (ν : PMF ℕ) :
    IsProbabilityMeasure (continuousBranchingMeasure μ ν) := by
  have := isProbabilityMeasure_expMeasure (Fact.out : 0 < μ)
  rw [continuousBranchingMeasure_def]; infer_instance

/-- When $\mu > 0$, `ProbabilityTheory.continuousBranchingMeasure` is a probability measure. -/
theorem isProbabilityMeasure_continuousBranchingMeasure {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) :
    IsProbabilityMeasure (continuousBranchingMeasure μ ν) := by
  have : Fact (0 < μ) := ⟨hμ⟩; infer_instance

/-- Subtree shift $\theta_{[i]} \omega$ rooted at the $i$-th child of the root $[]$. -/
def branchSubtree (ω : ContinuousBranchingSample) (i : ℕ) : ContinuousBranchingSample :=
  (fun u ↦ ω.1 (i :: u), fun u ↦ ω.2 (i :: u))

/-- Definitional unfolding of `ProbabilityTheory.branchSubtree`. -/
theorem branchSubtree_def (ω : ContinuousBranchingSample) (i : ℕ) :
    branchSubtree ω i = (fun u ↦ ω.1 (i :: u), fun u ↦ ω.2 (i :: u)) := rfl

/-- First coordinate (lifetime configuration) of `ProbabilityTheory.branchSubtree`. -/
@[simp, grind =] theorem branchSubtree_fst (ω : ContinuousBranchingSample) (i : ℕ) (u : List ℕ) :
    (branchSubtree ω i).1 u = ω.1 (i :: u) := rfl

/-- Second coordinate (offspring configuration) of `ProbabilityTheory.branchSubtree`. -/
@[simp, grind =] theorem branchSubtree_snd (ω : ContinuousBranchingSample) (i : ℕ) (u : List ℕ) :
    (branchSubtree ω i).2 u = ω.2 (i :: u) := rfl

/-- Measurability of `ProbabilityTheory.branchSubtree` $(\cdot)\;i$. -/
@[fun_prop] theorem measurable_branchSubtree (i : ℕ) :
    Measurable (fun ω : ContinuousBranchingSample ↦ branchSubtree ω i) :=
  (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (i :: u)).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (i :: u)).comp measurable_snd)

private def consPi {α : Type*} (p : α × (ℕ → List ℕ → α)) : List ℕ → α
  | [] => p.1
  | i :: u => p.2 i u

private lemma measurable_consPi {α : Type*} [MeasurableSpace α] : Measurable (consPi (α := α)) :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_consPi_prod_infinitePi {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ ρ)).map
        consPi = Measure.infinitePi fun _ : List ℕ ↦ ρ := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_; classical
  let sC := s.erase []; let I := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set α := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨w, ⟨hw, hh⟩, e⟩ ↦ ?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    subst e; cases w with
    | nil => simp only [List.head?_nil, reduceCtorEq] at hh
    | cons j v => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : consPi ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨x, g⟩; simp only [Set.mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hx, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, consPi] using hx
    | cons i u =>
      have hw' := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_consPi (MeasurableSet.pi s.countable_toSet ht),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦
      MeasurableSet.pi (J i).countable_toSet fun u hu ↦
        ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu)),
    Finset.prod_congr rfl fun i _ ↦ Measure.infinitePi_pi (fun _ : List ℕ ↦ ρ) fun u hu ↦
      ht (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, ρ (t (i :: u))) = ∏ w ∈ sC, ρ (t w) by
    rw [hU, Finset.prod_biUnion hD]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2 :
      (∏ x ∈ (J i).image (fun u ↦ i :: u), ρ (t x)) = ∏ u ∈ J i, ρ (t (i :: u))).symm]
  by_cases h0 : [] ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ ρ (t w)) h0
  · simp [S₀, h0, sC]

private lemma mem_pi_insert_update_iff {Ω : Type*} (a : ℕ) (r : Finset ℕ) (har : a ∉ r)
    (A : ℕ → Set Ω) (A₀ : Set Ω) (f : ℕ → Ω) :
    f a ∈ A₀ ∧ f ∈ (r : Set ℕ).pi A ↔
      f ∈ ((insert a r : Finset ℕ) : Set ℕ).pi (Function.update A a A₀) := by
  simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_insert]
  refine ⟨fun ⟨ha, hr⟩ i hi ↦ ?_, fun h ↦ ⟨by simpa using h a (Or.inl rfl), fun i hi ↦ ?_⟩⟩
  · rcases hi with rfl | hi; · simpa using ha
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi har)]; exact hr i hi
  · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi har)] using h i (Or.inr hi)

private lemma map_prod_infinitePi {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Q₁ : Measure Ω₁) (Q₂ : Measure Ω₂) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    ((Measure.infinitePi fun _ : ℕ ↦ Q₁).prod (Measure.infinitePi fun _ : ℕ ↦ Q₂)).map
        (fun p i ↦ (p.1 i, p.2 i)) = Measure.infinitePi fun _ : ℕ ↦ Q₁.prod Q₂ := by
  classical
  let M₁ := Measure.infinitePi fun _ : ℕ ↦ Q₁; let M₂ := Measure.infinitePi fun _ : ℕ ↦ Q₂
  let ψ : (ℕ → Ω₁) × (ℕ → Ω₂) → ℕ → Ω₁ × Ω₂ := fun p i ↦ (p.1 i, p.2 i)
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp
      measurable_snd)
  have hind : ∀ s r : Finset ℕ, Disjoint r s →
      ∀ (A : ℕ → Set Ω₁) (B : ℕ → Set Ω₂) (t : ℕ → Set (Ω₁ × Ω₂)),
        (∀ i ∈ r, MeasurableSet (A i)) → (∀ i ∈ r, MeasurableSet (B i)) →
        (∀ i ∈ s, MeasurableSet (t i)) →
        (M₁.prod M₂) (((r : Set ℕ).pi A ×ˢ (r : Set ℕ).pi B) ∩ ψ ⁻¹' ((s : Set ℕ).pi t)) =
          (M₁ ((r : Set ℕ).pi A) * M₂ ((r : Set ℕ).pi B)) * ∏ i ∈ s, (Q₁.prod Q₂) (t i) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro r _ A B t _ _ _; simp [Measure.prod_prod]
    | @insert a s has ih =>
      intro r hdisj A B t hA hB ht
      obtain ⟨har, hds⟩ := Finset.disjoint_insert_right.mp hdisj
      have hdisj' := Finset.disjoint_insert_left.mpr ⟨has, hds⟩
      have ht_s : ∀ i ∈ s, MeasurableSet (t i) := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      let E := ((r : Set ℕ).pi A ×ˢ (r : Set ℕ).pi B) ∩ ψ ⁻¹' ((s : Set ℕ).pi t)
      have hcoord : Measurable (fun p : (ℕ → Ω₁) × (ℕ → Ω₂) ↦ (p.1 a, p.2 a)) :=
        ((measurable_pi_apply a).comp measurable_fst).prodMk
          ((measurable_pi_apply a).comp measurable_snd)
      let μ₁ := ((M₁.prod M₂).restrict E).map (fun p ↦ (p.1 a, p.2 a))
      let μ₂ := ((M₁ ((r : Set ℕ).pi A) * M₂ ((r : Set ℕ).pi B)) *
        ∏ i ∈ s, (Q₁.prod Q₂) (t i)) • (Q₁.prod Q₂)
      have heq_μ : μ₁ = μ₂ := by
        refine Measure.ext_prod fun {A₀} {B₀} hA₀ hB₀ ↦ ?_
        have hpre_eq : (fun p : (ℕ → Ω₁) × (ℕ → Ω₂) ↦ (p.1 a, p.2 a)) ⁻¹' (A₀ ×ˢ B₀) ∩ E =
            (((insert a r : Finset ℕ) : Set ℕ).pi (Function.update A a A₀) ×ˢ
              ((insert a r : Finset ℕ) : Set ℕ).pi (Function.update B a B₀)) ∩
              ψ ⁻¹' ((s : Set ℕ).pi t) := by
          ext ⟨f, g⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_prod, E]
          rw [← mem_pi_insert_update_iff a r har A A₀ f, ← mem_pi_insert_update_iff a r har B B₀ g]
          tauto
        have hA' : ∀ i ∈ insert a r, MeasurableSet (Function.update A a A₀ i) := fun i hi ↦
          (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ by simpa using hA₀)
            fun hi' ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' har)]; exact hA i hi'
        have hB' : ∀ i ∈ insert a r, MeasurableSet (Function.update B a B₀ i) := fun i hi ↦
          (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ by simpa using hB₀)
            fun hi' ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' har)]; exact hB i hi'
        rw [Measure.map_apply hcoord (hA₀.prod hB₀),
          Measure.restrict_apply ((hA₀.prod hB₀).preimage hcoord), hpre_eq,
          ih (insert a r) hdisj' _ _ t hA' hB' ht_s, Measure.infinitePi_pi _ hA',
          Measure.infinitePi_pi _ hB', Finset.prod_insert har, Finset.prod_insert har]
        simp only [Function.update_self]
        have hprod₁ : (∏ x ∈ r, Q₁ (Function.update A a A₀ x)) = M₁ ((r : Set ℕ).pi A) :=
          (Measure.infinitePi_pi (fun _ : ℕ ↦ Q₁) hA).symm ▸ Finset.prod_congr rfl fun x hx ↦
            by rw [Function.update_of_ne (ne_of_mem_of_not_mem hx har)]
        have hprod₂ : (∏ x ∈ r, Q₂ (Function.update B a B₀ x)) = M₂ ((r : Set ℕ).pi B) :=
          (Measure.infinitePi_pi (fun _ : ℕ ↦ Q₂) hB).symm ▸ Finset.prod_congr rfl fun x hx ↦
            by rw [Function.update_of_ne (ne_of_mem_of_not_mem hx har)]
        rw [hprod₁, hprod₂]; simp only [μ₂, smul_apply, smul_eq_mul, Measure.prod_prod]; ring
      have hta := DFunLike.congr_fun heq_μ (t a)
      have hpre_ta : (fun p : (ℕ → Ω₁) × (ℕ → Ω₂) ↦ (p.1 a, p.2 a)) ⁻¹' (t a) ∩ E =
          ((r : Set ℕ).pi A ×ˢ (r : Set ℕ).pi B) ∩
            ψ ⁻¹' (((insert a s : Finset ℕ) : Set ℕ).pi t) := by
        ext ⟨f, g⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_prod, E, Set.mem_pi,
          Finset.mem_coe, Finset.mem_insert, ψ]
        exact ⟨fun ⟨ha, hfg, hs⟩ ↦ ⟨hfg, fun i hi ↦ hi.elim (fun e ↦ e ▸ ha) (hs i)⟩,
          fun ⟨hfg, his⟩ ↦ ⟨his a (Or.inl rfl), hfg, fun i hi ↦ his i (Or.inr hi)⟩⟩
      rw [Measure.map_apply hcoord (ht a (Finset.mem_insert_self a s)), Measure.restrict_apply
        ((ht a (Finset.mem_insert_self a s)).preimage hcoord), hpre_ta] at hta
      rw [hta, Finset.prod_insert has]; simp only [μ₂, smul_apply, smul_eq_mul]; ring
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hψ (MeasurableSet.pi s.countable_toSet ht)]
  simpa using hind s ∅ (Finset.disjoint_empty_left s) (fun _ ↦ univ) (fun _ ↦ univ) t
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim) ht

/-- Root decomposition splitting a tree into root lifetime, offspring count, and child subtrees. -/
def branchSplitRoot (ω : ContinuousBranchingSample) :
    ℝ × ℕ × (ℕ → ContinuousBranchingSample) := (ω.1 [], ω.2 [], fun i ↦ branchSubtree ω i)

/-- Definitional unfolding of `ProbabilityTheory.branchSplitRoot`. -/
theorem branchSplitRoot_def (ω : ContinuousBranchingSample) :
    branchSplitRoot ω = (ω.1 [], ω.2 [], fun i ↦ branchSubtree ω i) := rfl

/-- Measurability of `ProbabilityTheory.branchSplitRoot`. -/
@[fun_prop] theorem measurable_branchSplitRoot : Measurable branchSplitRoot :=
  ((measurable_pi_apply []).comp measurable_fst).prodMk
    (((measurable_pi_apply []).comp measurable_snd).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_branchSubtree i))

/-- Law of the root decomposition under `ProbabilityTheory.continuousBranchingMeasure`. -/
theorem map_branchSplitRoot_continuousBranchingMeasure {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) :
    (continuousBranchingMeasure μ ν).map branchSplitRoot =
      (expMeasure μ).prod
        (ν.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ continuousBranchingMeasure μ ν)) := by
  have hexp := isProbabilityMeasure_expMeasure hμ
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  let Ω₁ := ℕ → List ℕ → ℝ; let Ω₂ := ℕ → List ℕ → ℕ
  let P₁ := Measure.infinitePi fun _ : List ℕ ↦ expMeasure μ
  let P₂ := Measure.infinitePi fun _ : List ℕ ↦ ν.toMeasure
  let M₁ := Measure.infinitePi fun _ : ℕ ↦ P₁; let M₂ := Measure.infinitePi fun _ : ℕ ↦ P₂
  let M := Measure.infinitePi fun _ : ℕ ↦ P₁.prod P₂
  let joinRoot : ℝ × ℕ × (ℕ → ContinuousBranchingSample) → ContinuousBranchingSample :=
    fun p ↦ (consPi (p.1, fun i ↦ (p.2.2 i).1), consPi (p.2.1, fun i ↦ (p.2.2 i).2))
  have hjoin_meas : Measurable joinRoot :=
    (measurable_consPi.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd.snd)))).prodMk
    (measurable_consPi.comp (measurable_snd.fst.prodMk (measurable_pi_iff.mpr fun i ↦
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd.snd))))
  have hsplit_join : branchSplitRoot ∘ joinRoot = id := by
    ext ⟨x, k, g⟩ <;> simp [branchSplitRoot, joinRoot, consPi, branchSubtree]
  have hmap_join :
      ((expMeasure μ).prod (ν.toMeasure.prod M)).map joinRoot = continuousBranchingMeasure μ ν := by
    rw [continuousBranchingMeasure_def]; refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    rw [Measure.map_apply hjoin_meas (hA.prod hB), Measure.prod_prod]
    let fA : ℝ × Ω₁ → ℝ≥0∞ := (consPi ⁻¹' A).indicator 1
    let fB : ℕ × Ω₂ → ℝ≥0∞ := (consPi ⁻¹' B).indicator 1
    have hfA : Measurable fA := measurable_one.indicator (hA.preimage measurable_consPi)
    have hfB : Measurable fB := measurable_one.indicator (hB.preimage measurable_consPi)
    have h_ind_eq : (joinRoot ⁻¹' (A ×ˢ B)).indicator
        (1 : ℝ × ℕ × (ℕ → ContinuousBranchingSample) → ℝ≥0∞) =
        fun p ↦ fA (p.1, fun i ↦ (p.2.2 i).1) * fB (p.2.1, fun i ↦ (p.2.2 i).2) := by
      ext p; by_cases hpA : (p.1, fun i ↦ (p.2.2 i).1) ∈ consPi ⁻¹' A <;>
        by_cases hpB : (p.2.1, fun i ↦ (p.2.2 i).2) ∈ consPi ⁻¹' B <;> simp_all [fA, fB, joinRoot]
    rw [← lintegral_indicator_one ((hA.prod hB).preimage hjoin_meas), h_ind_eq,
      lintegral_prod _ (by fun_prop)]
    have h_inner : ∀ x : ℝ, (∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample),
          fA (x, fun i ↦ (q.2 i).1) * fB (q.1, fun i ↦ (q.2 i).2) ∂(ν.toMeasure.prod M)) =
        (∫⁻ g₁ : Ω₁, fA (x, g₁) ∂M₁) *
          (∫⁻ k : ℕ, ∫⁻ g₂ : Ω₂, fB (k, g₂) ∂M₂ ∂ν.toMeasure) := by
      intro x; rw [lintegral_prod _ (by fun_prop)]
      have h_g : ∀ k : ℕ, (∫⁻ g : ℕ → ContinuousBranchingSample,
          fA (x, fun i ↦ (g i).1) * fB (k, fun i ↦ (g i).2) ∂M) =
          (∫⁻ g₁ : Ω₁, fA (x, g₁) ∂M₁) * (∫⁻ g₂ : Ω₂, fB (k, g₂) ∂M₂) := fun k ↦ by
        let φ : (ℕ → ContinuousBranchingSample) → Ω₁ × Ω₂ := fun g ↦ (fun i ↦ (g i).1, fun i ↦
          (g i).2)
        have hφ : Measurable φ :=
          (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
        have hM_eq : M.map φ = M₁.prod M₂ := by
          dsimp only [M, M₁, M₂]
          rw [← map_prod_infinitePi P₁ P₂, Measure.map_map hφ (by fun_prop),
            show φ ∘ (fun p i ↦ (p.1 i, p.2 i)) = id from rfl, Measure.map_id]
        have hfA1 : Measurable (fun g₁ : Ω₁ ↦ fA (x, g₁)) :=
          hfA.comp (measurable_const.prodMk measurable_id)
        have hfB1 : Measurable (fun g₂ : Ω₂ ↦ fB (k, g₂)) :=
          hfB.comp (measurable_const.prodMk measurable_id)
        have h_map_int : lintegral M (fun g ↦ fA (x, fun i ↦ (g i).1) * fB (k, fun i ↦ (g i).2)) =
            ∫⁻ p : Ω₁ × Ω₂, fA (x, p.1) * fB (k, p.2) ∂(M₁.prod M₂) := by
          rw [← hM_eq, lintegral_map (by fun_prop) hφ]
        rw [h_map_int, lintegral_prod (fun p : Ω₁ × Ω₂ ↦ fA (x, p.1) * fB (k, p.2))
            ((hfA1.comp measurable_fst).mul (hfB1.comp measurable_snd)).aemeasurable,
          show (fun g₁ : Ω₁ ↦ ∫⁻ g₂ : Ω₂, fA (x, g₁) * fB (k, g₂) ∂M₂) =
            fun g₁ ↦ fA (x, g₁) * ∫⁻ g₂, fB (k, g₂) ∂M₂ from
            funext fun g₁ ↦ lintegral_const_mul _ hfB1, lintegral_mul_const _ hfA1]
      rw [show (fun k : ℕ ↦ ∫⁻ g : ℕ → ContinuousBranchingSample,
            fA (x, fun i ↦ (g i).1) * fB (k, fun i ↦ (g i).2) ∂M) =
          fun k ↦ (∫⁻ g₁ : Ω₁, fA (x, g₁) ∂M₁) * (∫⁻ g₂ : Ω₂, fB (k, g₂) ∂M₂) from funext h_g,
        lintegral_const_mul _ hfB.lintegral_prod_right']
    rw [show (fun x : ℝ ↦ ∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample),
          fA (x, fun i ↦ (q.2 i).1) * fB (q.1, fun i ↦ (q.2 i).2) ∂(ν.toMeasure.prod M)) =
        fun x ↦ (∫⁻ g₁ : Ω₁, fA (x, g₁) ∂M₁) *
          (∫⁻ k : ℕ, ∫⁻ g₂ : Ω₂, fB (k, g₂) ∂M₂ ∂ν.toMeasure) from funext h_inner,
      lintegral_mul_const _ hfA.lintegral_prod_right']
    have hP₁ : (∫⁻ x : ℝ, ∫⁻ g₁ : Ω₁, fA (x, g₁) ∂M₁ ∂expMeasure μ) = P₁ A := by
      have hm₁ : ((expMeasure μ).prod M₁).map consPi = P₁ :=
        map_consPi_prod_infinitePi (expMeasure μ)
      rw [← lintegral_prod fA hfA.aemeasurable, ← hm₁,
        Measure.map_apply measurable_consPi hA, ←
          lintegral_indicator_one (hA.preimage measurable_consPi)]
    have hP₂ : (∫⁻ k : ℕ, ∫⁻ g₂ : Ω₂, fB (k, g₂) ∂M₂ ∂ν.toMeasure) = P₂ B := by
      have hm₂ : (ν.toMeasure.prod M₂).map consPi = P₂ :=
        map_consPi_prod_infinitePi ν.toMeasure
      rw [← lintegral_prod fB hfB.aemeasurable, ← hm₂,
        Measure.map_apply measurable_consPi hB, ←
          lintegral_indicator_one (hB.preimage measurable_consPi)]
    rw [hP₁, hP₂]
  change (continuousBranchingMeasure μ ν).map branchSplitRoot = (expMeasure μ).prod
    (ν.toMeasure.prod M)
  rw [← hmap_join, Measure.map_map measurable_branchSplitRoot hjoin_meas, hsplit_join,
    Measure.map_id]

/-- Marginal law of the root lifetime under `ProbabilityTheory.continuousBranchingMeasure`. -/
theorem map_eval_fst_continuousBranchingMeasure {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) :
    (continuousBranchingMeasure μ ν).map ((fun f : List ℕ → ℝ ↦ f []) ∘ Prod.fst) =
      expMeasure μ := by
  have hexp := isProbabilityMeasure_expMeasure hμ
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  rw [show ((fun f : List ℕ → ℝ ↦ f []) ∘ Prod.fst) = Prod.fst ∘ branchSplitRoot from rfl,
    ← Measure.map_map measurable_fst measurable_branchSplitRoot,
      map_branchSplitRoot_continuousBranchingMeasure hμ ν]
  exact Measure.fst_prod

/-- Depth-$N$ truncated population size $Z_{\le N}(t, \omega)$ at time $t \in \mathbb{R}$. -/
def branchAliveCountLe : ℕ → ℝ → ContinuousBranchingSample → ℕ
  | 0, t, ω => if 0 ≤ t ∧ t < max (ω.1 []) 0 then 1 else 0
  | N + 1, t, ω => if 0 ≤ t ∧ t < max (ω.1 []) 0 then 1
    else ∑ i ∈ Finset.range (ω.2 []), branchAliveCountLe N (t - max (ω.1 []) 0) (branchSubtree ω i)

/-- Depth-$0$ evaluation of `ProbabilityTheory.branchAliveCountLe`. -/
@[simp, grind =] theorem branchAliveCountLe_zero (t : ℝ) (ω : ContinuousBranchingSample) :
    branchAliveCountLe 0 t ω = if 0 ≤ t ∧ t < max (ω.1 []) 0 then 1 else 0 := rfl

/-- Inductive step of `ProbabilityTheory.branchAliveCountLe` at depth $N + 1$. -/
@[simp, grind =] theorem branchAliveCountLe_succ (N : ℕ) (t : ℝ) (ω : ContinuousBranchingSample) :
    branchAliveCountLe (N + 1) t ω = if 0 ≤ t ∧ t < max (ω.1 []) 0 then 1
      else ∑ i ∈ Finset.range (ω.2 []),
        branchAliveCountLe N (t - max (ω.1 []) 0) (branchSubtree ω i) := rfl

/-- For negative times $t < 0$, `ProbabilityTheory.branchAliveCountLe` vanishes at every depth. -/
theorem branchAliveCountLe_of_neg {N : ℕ} {t : ℝ} (ht : t < 0)
    (ω : ContinuousBranchingSample) : branchAliveCountLe N t ω = 0 := by
  induction N generalizing t ω with
  | zero => rw [branchAliveCountLe_zero, ite_eq_right (fun h ↦ ht.not_ge h.1)]
  | succ N ih =>
    rw [branchAliveCountLe_succ, ite_eq_right (fun h ↦ ht.not_ge h.1)]
    exact Finset.sum_eq_zero fun i _ ↦ ih (by linarith [le_max_right (ω.1 []) 0]) _

/-- Monotonicity of `ProbabilityTheory.branchAliveCountLe` in the truncation depth $N$. -/
theorem branchAliveCountLe_mono {N : ℕ} {t : ℝ} {ω : ContinuousBranchingSample} :
    branchAliveCountLe N t ω ≤ branchAliveCountLe (N + 1) t ω := by
  induction N generalizing t ω with
  | zero => rw [branchAliveCountLe_zero, branchAliveCountLe_succ]; split_ifs <;> simp
  | succ N ih =>
    rw [branchAliveCountLe_succ, branchAliveCountLe_succ]
    split_ifs <;> [exact le_rfl; exact Finset.sum_le_sum fun i _ ↦ ih]

/-- Monotonicity of `N ↦ branchAliveCountLe N t ω` as a function `ℕ → ℕ`. -/
theorem branchAliveCountLe_mono_nat (t : ℝ) (ω : ContinuousBranchingSample) :
    Monotone (fun N : ℕ ↦ branchAliveCountLe N t ω) :=
  monotone_nat_of_le_succ fun _ ↦ branchAliveCountLe_mono

/-- Joint measurability of `ProbabilityTheory.branchAliveCountLe` in $(t, \omega)$. -/
theorem measurable_uncurry_branchAliveCountLe (N : ℕ) :
    Measurable (Function.uncurry (branchAliveCountLe N)) := by
  have hτ : Measurable (fun p : ℝ × ContinuousBranchingSample ↦ max (p.2.1 []) 0) :=
    ((measurable_pi_apply []).comp (measurable_fst.comp measurable_snd)).max measurable_const
  have hS :
      MeasurableSet {p : ℝ × ContinuousBranchingSample | 0 ≤ p.1 ∧ p.1 < max (p.2.1 []) 0} :=
    (measurable_fst measurableSet_Ici).inter (measurableSet_lt measurable_fst hτ)
  induction N with
  | zero => exact Measurable.ite hS measurable_const measurable_const
  | succ N ih =>
    have h_pair : Measurable (fun q : (ℝ × ContinuousBranchingSample) × ℕ ↦
        ∑ i ∈ Finset.range q.2,
          branchAliveCountLe N (q.1.1 - max (q.1.2.1 []) 0) (branchSubtree q.1.2 i)) :=
      measurable_from_prod_countable_left fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
        ih.comp ((measurable_fst.sub hτ).prodMk ((measurable_branchSubtree i).comp measurable_snd))
    exact Measurable.ite hS measurable_const (h_pair.comp
      (measurable_id.prodMk ((measurable_pi_apply []).comp (measurable_snd.comp measurable_snd))))

/-- Sample-space measurability of `ProbabilityTheory.branchAliveCountLe` $N\;t$. -/
@[fun_prop] theorem measurable_branchAliveCountLe (N : ℕ) (t : ℝ) :
    Measurable (branchAliveCountLe N t) :=
  (measurable_uncurry_branchAliveCountLe N).comp (measurable_const.prodMk measurable_id)

/-- Extended-natural population size
$Z_\infty(t, \omega) = \sup_{N \in \mathbb{N}} Z_{\le N}(t, \omega)$. -/
def continuousBranchingCountENN (t : ℝ) (ω : ContinuousBranchingSample) : ℕ∞ :=
  ⨆ N : ℕ, (branchAliveCountLe N t ω : ℕ∞)

/-- Definitional unfolding of `ProbabilityTheory.continuousBranchingCountENN`. -/
theorem continuousBranchingCountENN_def (t : ℝ) (ω : ContinuousBranchingSample) :
    continuousBranchingCountENN t ω = ⨆ N : ℕ, (branchAliveCountLe N t ω : ℕ∞) := rfl

/-- For negative times $t < 0$, `ProbabilityTheory.continuousBranchingCountENN` vanishes. -/
@[simp, grind =] theorem continuousBranchingCountENN_of_neg {t : ℝ} (ht : t < 0)
    (ω : ContinuousBranchingSample) : continuousBranchingCountENN t ω = 0 := by
  simp [continuousBranchingCountENN_def, branchAliveCountLe_of_neg ht ω]

/-- Joint measurability of `ProbabilityTheory.continuousBranchingCountENN` in $(t, \omega)$. -/
theorem measurable_uncurry_continuousBranchingCountENN :
    Measurable (Function.uncurry continuousBranchingCountENN) := by
  intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  rcases eq_or_ne k ⊤ with rfl | hk
  · have hset : Function.uncurry continuousBranchingCountENN ⁻¹' {(⊤ : ℕ∞)} = ⋂ m : ℕ, ⋃ N : ℕ,
        {p : ℝ × ContinuousBranchingSample | m < branchAliveCountLe N p.1 p.2} := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, Function.uncurry_apply_pair, continuousBranchingCountENN_def,
        iSup_eq_top]
      refine ⟨fun h m ↦ ?_, fun h b hb ↦ ?_⟩
      · obtain ⟨N, hN⟩ := h m (ENat.natCast_lt_top m); exact ⟨N, Nat.cast_lt.mp hN⟩
      · lift b to ℕ using hb.ne; obtain ⟨N, hN⟩ := h b; exact ⟨N, Nat.cast_lt.mpr hN⟩
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      measurableSet_lt measurable_const (measurable_uncurry_branchAliveCountLe N)
  · lift k to ℕ using hk
    have hset : Function.uncurry continuousBranchingCountENN ⁻¹' {(k : ℕ∞)} =
        (⋂ N : ℕ, {p : ℝ × ContinuousBranchingSample | branchAliveCountLe N p.1 p.2 ≤ k}) ∩
          (⋃ N : ℕ, {p : ℝ × ContinuousBranchingSample | branchAliveCountLe N p.1 p.2 = k}) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_iUnion, Set.mem_ofPred_eq, Function.uncurry_apply_pair,
        continuousBranchingCountENN_def]
      refine ⟨fun h ↦ ⟨fun N ↦ Nat.cast_le.mp (h ▸ le_iSup _ N), ?_⟩,
        fun ⟨hle, N, hN⟩ ↦ le_antisymm (iSup_le fun n ↦ Nat.cast_le.mpr (hle n))
          (le_iSup_of_le N (by rw [hN]))⟩
      by_contra hnot; push Not at hnot
      have hlt : (⨆ N : ℕ, (branchAliveCountLe N t ω : ℕ∞)) < k := by
        cases k with
        | zero => exact (hnot 0 (Nat.eq_zero_of_le_zero (Nat.cast_le.mp
            (h ▸ le_iSup (fun N ↦ (branchAliveCountLe N t ω : ℕ∞)) 0)))).elim
        | succ m =>
          refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (Nat.cast_lt.mpr (Nat.lt_succ_self m))
          exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (lt_of_le_of_ne
            (h ▸ le_iSup (fun N ↦ (branchAliveCountLe N t ω : ℕ∞)) N)
            (Nat.cast_injective.ne (hnot N)))))
      rw [h] at hlt; exact (lt_irrefl _ hlt).elim
    rw [hset]
    exact (MeasurableSet.iInter fun N ↦
      measurableSet_le (measurable_uncurry_branchAliveCountLe N) measurable_const).inter
      (MeasurableSet.iUnion fun N ↦
        (measurable_uncurry_branchAliveCountLe N) (measurableSet_singleton k))

/-- Sample-space measurability of `ProbabilityTheory.continuousBranchingCountENN` $t$. -/
@[fun_prop] theorem measurable_continuousBranchingCountENN (t : ℝ) :
    Measurable (continuousBranchingCountENN t) :=
  measurable_uncurry_continuousBranchingCountENN.comp (measurable_const.prodMk measurable_id)

/-- Natural-number population size $Z(t, \omega) = Z_\infty(t, \omega).\mathrm{toNat}$. -/
def continuousBranchingCount (t : ℝ) (ω : ContinuousBranchingSample) : ℕ :=
  (continuousBranchingCountENN t ω).toNat

/-- Definitional unfolding of `ProbabilityTheory.continuousBranchingCount`. -/
theorem continuousBranchingCount_def (t : ℝ) (ω : ContinuousBranchingSample) :
    continuousBranchingCount t ω = (continuousBranchingCountENN t ω).toNat := rfl

/-- For negative times $t < 0$, `ProbabilityTheory.continuousBranchingCount` vanishes. -/
@[simp, grind =] theorem continuousBranchingCount_of_neg {t : ℝ} (ht : t < 0)
    (ω : ContinuousBranchingSample) : continuousBranchingCount t ω = 0 := by
  simp [continuousBranchingCount_def, continuousBranchingCountENN_of_neg ht ω]

/-- Joint measurability of `ProbabilityTheory.continuousBranchingCount` in $(t, \omega)$. -/
theorem measurable_uncurry_continuousBranchingCount :
    Measurable (Function.uncurry continuousBranchingCount) :=
  measurable_from_top.comp measurable_uncurry_continuousBranchingCountENN

/-- Sample-space measurability of `ProbabilityTheory.continuousBranchingCount` $t$. -/
@[fun_prop] theorem measurable_continuousBranchingCount (t : ℝ) :
    Measurable (continuousBranchingCount t) :=
  measurable_uncurry_continuousBranchingCount.comp (measurable_const.prodMk measurable_id)

end SampleSpaceAndLaw

end ProbabilityTheory
