module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Topology.UniformSpace.Cauchy
import TauCeti.SetTheory.Descriptive.Tree

/-!
# Polish Space Permanence and the Kunen–Martin Boundedness Theorem

This module establishes two Polish-space permanence theorems (compact metrizable spaces and
countable disjoint unions of Polish spaces are Polish) together with the **Kunen–Martin
boundedness theorem** for analytic well-founded relations: any well-founded relation `R` on a
Hausdorff space `X` whose graph `{p : X × X | R p.1 p.2}` is analytic has ordinal ranks uniformly
bounded below the first uncountable ordinal `ω₁`.

The proof reduces a nonempty analytic well-founded relation `R` to a single well-founded
descriptive tree over the countable alphabet `ULift (List ℕ)` via a continuous surjection
`(ℕ → ℕ) → R`, interleaving the coordinates of chains of Baire-space codes so that any
infinite branch decodes to an infinite descending `R`-chain (using Hausdorffness of `X` and
continuity of the surjection). Induction along `R` embeds `WellFounded.rank R x` into the node
rank of the root of the tree, whose total tree rank is strictly below `ω₁` by
`Descriptive.Tree.IsWellFounded.rank_lt_omega_one`.

## Main declarations

- `CompactSpace.polishSpace_of_metrizableSpace`: every compact metrizable topological space is
  Polish.
- `Sigma.polishSpace`: every countable disjoint union of Polish spaces is Polish.
- `MeasureTheory.AnalyticSet.exists_wellFoundedRank_lt_omega_one`: the Kunen–Martin boundedness
  theorem for analytic well-founded relations on a Hausdorff topological space.
- `StandardBorelSpace.exists_wellFoundedRank_lt_omega_one`: the Kunen–Martin boundedness theorem
  for analytic well-founded relations on a standard Borel space (with respect to
  `upgradeStandardBorel`).
- `StandardBorelSpace.exists_wellFoundedRank_lt_omega_one_of_measurableSet`: the Borel
  specialization of the Kunen–Martin boundedness theorem on a standard Borel space.
- `PolishSpace.exists_wellFoundedRank_lt_omega_one_of_isClosed`: the closed-relation
  specialization of the Kunen–Martin boundedness theorem on a Polish space.
- `CompactSpace.polishSpace_Icc_zero_one`, `Sigma.polishSpace_nat_real`,
  `exists_wellFoundedRank_lt_omega_one_fin3`: concrete non-vacuity witnesses on nontrivial spaces.

## References

* Florent P. Baudier, Christian Rosendal, *Abstract embeddability ranks*, arXiv:2305.13505
  (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open Cardinal Descriptive Descriptive.Tree Filter Function Ordinal Set TopologicalSpace Topology
open scoped Uniformity

/-! ### Polish-space permanence -/

/-- Every compact metrizable topological space is Polish. -/
theorem CompactSpace.polishSpace_of_metrizableSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : PolishSpace X := by
  let : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have : (𝓤 X).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
  have : CompleteSpace X := complete_of_compact
  have : IsCompletelyMetrizableSpace X :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  infer_instance

/-- Every countable disjoint union of Polish spaces is Polish. -/
theorem Sigma.polishSpace {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] : PolishSpace (Σ i, X i) :=
  inferInstance

/-! ### Kunen–Martin tree construction -/

section KunenMartinTree

/-- Diagonal encoding of step `k` of a tuple `α : Fin (k + 1) → (ℕ → ℕ)`: records the
`k`-th coordinate of each earlier sequence `α 0, …, α (k - 1)` followed by the first `k + 1`
coordinates of `α k`. -/
private def encodeStep (k : ℕ) (α : Fin (k + 1) → (ℕ → ℕ)) : ULift.{u} (List ℕ) :=
  ULift.up ((List.ofFn fun i : Fin k ↦ α i.castSucc k) ++
    (List.ofFn fun m : Fin (k + 1) ↦ α (Fin.last k) m))

private lemma encodeStep_getD_lt {k i : ℕ} (hi : i < k) (α : Fin (k + 1) → (ℕ → ℕ)) :
    (encodeStep.{u} k α).down.getD i 0 = α ⟨i, by omega⟩ k := by
  simp only [encodeStep, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hi])]
  simp [hi]

private lemma encodeStep_getD_ge {k m : ℕ} (hm : m ≤ k) (α : Fin (k + 1) → (ℕ → ℕ)) :
    (encodeStep.{u} k α).down.getD (k + m) 0 = α ⟨k, Nat.lt_succ_self k⟩ m := by
  simp only [encodeStep, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  have hm' : m < k + 1 := Nat.lt_succ_of_le hm
  rw [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn]
  simp [hm']
  rfl

/-- Chain compatibility condition for a finite tuple `α : Fin k → (ℕ → ℕ)` with respect to
`f : (ℕ → ℕ) → X × X`. -/
private abbrev IsKunenMartinChain {X : Type u} (f : (ℕ → ℕ) → X × X) {k : ℕ}
    (α : Fin k → (ℕ → ℕ)) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < k) → (f (α ⟨i, by omega⟩)).1 = (f (α ⟨i + 1, hi⟩)).2

/-- Prefix-closed descriptive tree over `ULift (List ℕ)` encoding finite chains of Baire-space
witnesses `(α 0, …, α (k - 1))` satisfying `(f (α i)).1 = (f (α (i + 1))).2`. -/
private def kunenMartinTree {X : Type u} (f : (ℕ → ℕ) → X × X) :
    Descriptive.tree (ULift.{u} (List ℕ)) where
  val := {u | ∃ α : Fin u.length → (ℕ → ℕ),
    u = List.ofFn (fun j : Fin u.length ↦ encodeStep.{u} j.val fun i ↦ α ⟨i.val, by omega⟩) ∧
    IsKunenMartinChain f α}
  property := by
    intro u a ⟨α, hu, hchain⟩
    refine ⟨fun i ↦ α ⟨i.val, by simp⟩, ?_, fun i hi ↦ hchain i (by simp; omega)⟩
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      have hj' : j < (u ++ [a]).length := by simp; omega
      have hget := congrArg (fun l : List (ULift.{u} (List ℕ)) ↦ l[j]?) hu
      simp only [List.getElem?_eq_getElem hj', List.getElem?_ofFn, hj', dite_true,
        Option.some.injEq] at hget
      have hleft : (u ++ [a])[j] = u[j] := List.getElem_append_left hj₁
      rw [← hleft, hget]
      simp

private lemma nil_mem_kunenMartinTree {X : Type u} (f : (ℕ → ℕ) → X × X) :
    ([] : List (ULift.{u} (List ℕ))) ∈ kunenMartinTree f :=
  ⟨Fin.elim0, by simp, fun i hi ↦ by simp at hi⟩

/-- If `f : (ℕ → ℕ) → X × X` is continuous and takes values inside a well-founded relation
`R` on a Hausdorff space `X`, then `kunenMartinTree f` is well-founded. -/
private theorem isWellFounded_kunenMartinTree {X : Type u} [TopologicalSpace X] [T2Space X]
    {R : X → X → Prop} (hwf : WellFounded R) {f : (ℕ → ℕ) → X × X} (hf : Continuous f)
    (hfR : ∀ α, R (f α).1 (f α).2) :
    Descriptive.Tree.IsWellFounded (kunenMartinTree f) := by
  by_contra hnot
  obtain ⟨b, hb⟩ := Descriptive.Tree.not_isWellFounded_iff.mp hnot
  have hwit : ∀ k : ℕ, ∃ α : Fin k → (ℕ → ℕ),
      (∀ j : Fin k, b j.val = encodeStep.{u} j.val fun i ↦ α ⟨i.val, by omega⟩) ∧
      IsKunenMartinChain f α := by
    intro k
    obtain ⟨α, hu, hchain⟩ := hb k
    have hlen : (List.ofFn fun j : Fin k ↦ b j.val).length = k := List.length_ofFn
    refine ⟨fun j ↦ α ⟨j.val, hlen.symm ▸ j.isLt⟩,
      fun j ↦ ?_, fun i hi ↦ hchain i (hlen.symm ▸ hi)⟩
    have hj' : j.val < (List.ofFn fun r : Fin k ↦ b r.val).length := hlen.symm ▸ j.isLt
    have hget := congrArg (fun l : List (ULift.{u} (List ℕ)) ↦ l[j.val]?) hu
    simp only [List.getElem?_ofFn, j.isLt, hj', dite_true, Option.some.injEq] at hget
    exact hget
  choose αk hαk_enc hαk_chain using hwit
  let αStar : ℕ → ℕ → ℕ := fun i m ↦
    if i < m then (b m).down.getD i 0 else (b i).down.getD (i + m) 0
  have hagree : ∀ (k i m : ℕ) (hi : i < k), m < k → αk k ⟨i, hi⟩ m = αStar i m := by
    intro k i m hi hm
    simp only [αStar]
    split_ifs with him
    · rw [hαk_enc k ⟨m, hm⟩, encodeStep_getD_lt him]
    · have him' : m ≤ i := Nat.le_of_not_lt him
      rw [hαk_enc k ⟨i, hi⟩, encodeStep_getD_ge him']
  have htend (i : ℕ) :
      Tendsto (fun k ↦ αk (k + i + 2) ⟨i, by omega⟩) atTop (𝓝 (αStar i)) :=
    tendsto_pi_nhds.mpr fun m ↦ tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦
      hagree (k + i + 2) i m (by omega) (by omega)
  have htend_succ (i : ℕ) :
      Tendsto (fun k ↦ αk (k + i + 2) ⟨i + 1, by omega⟩) atTop (𝓝 (αStar (i + 1))) :=
    tendsto_pi_nhds.mpr fun m ↦ tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦
      hagree (k + i + 2) (i + 1) m (by omega) (by omega)
  have hlink : ∀ i : ℕ, (f (αStar i)).1 = (f (αStar (i + 1))).2 := by
    intro i
    have h1 : Tendsto (fun k ↦ (f (αk (k + i + 2) ⟨i, by omega⟩)).1) atTop
        (𝓝 (f (αStar i)).1) :=
      ((continuous_fst.comp hf).tendsto (αStar i)).comp (htend i)
    have h2 : Tendsto (fun k ↦ (f (αk (k + i + 2) ⟨i + 1, by omega⟩)).2) atTop
        (𝓝 (f (αStar (i + 1))).2) :=
      ((continuous_snd.comp hf).tendsto (αStar (i + 1))).comp (htend_succ i)
    have heq : (fun k ↦ (f (αk (k + i + 2) ⟨i, by omega⟩)).1) =
        fun k ↦ (f (αk (k + i + 2) ⟨i + 1, by omega⟩)).2 :=
      funext fun k ↦ hαk_chain (k + i + 2) i (by omega)
    exact tendsto_nhds_unique (heq ▸ h1) h2
  let x : ℕ → X
    | 0 => (f (αStar 0)).2
    | i + 1 => (f (αStar i)).1
  have hdesc : ∀ i : ℕ, R (x (i + 1)) (x i) := by
    intro i
    cases i with
    | zero => exact hfR (αStar 0)
    | succ j =>
      change R (f (αStar (j + 1))).1 (f (αStar j)).1
      rw [hlink j]
      exact hfR (αStar (j + 1))
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨x, hdesc⟩

private lemma list_ofFn_encodeStep_mem {X : Type u} (f : (ℕ → ℕ) → X × X) {k : ℕ}
    (α : Fin k → (ℕ → ℕ)) (hchain : IsKunenMartinChain f α) :
    List.ofFn (fun j : Fin k ↦ encodeStep.{u} j.val fun i ↦ α ⟨i.val, by omega⟩) ∈
      kunenMartinTree f :=
  ⟨fun j ↦ α ⟨j.val, by simpa using j.isLt⟩,
    List.ext_getElem (by simp) (fun _ _ _ ↦ by simp), fun i hi ↦ hchain i (by simpa using hi)⟩

/-- Inductive rank comparison: every `x : X` reachable from a valid chain node `u` of
`kunenMartinTree f` has `R`-rank bounded by the `ChildRel`-rank of `u`. -/
private theorem rank_le_nodeRank_kunenMartinTree {X : Type u} {R : X → X → Prop}
    (hwf : WellFounded R) {f : (ℕ → ℕ) → X × X}
    (hsurj : ∀ y x, R y x → ∃ β : ℕ → ℕ, (f β).1 = y ∧ (f β).2 = x)
    (hT : Descriptive.Tree.IsWellFounded (kunenMartinTree f)) (x : X) :
    ∀ (k : ℕ) (α : Fin k → (ℕ → ℕ)) (hchain : IsKunenMartinChain f α),
      (k = 0 ∨ ∃ hk : 0 < k, (f (α ⟨k - 1, by omega⟩)).1 = x) →
      @WellFounded.rank X R hwf x ≤
        (hT.apply ⟨List.ofFn (fun j : Fin k ↦
            encodeStep.{u} j.val fun i ↦ α ⟨i.val, by omega⟩),
          list_ofFn_encodeStep_mem f α hchain⟩).rank := by
  induction x using hwf.induction with
  | h x ih =>
    intro k α hchain hend
    let u : List (ULift.{u} (List ℕ)) :=
      List.ofFn (fun j : Fin k ↦ encodeStep.{u} j.val fun i ↦ α ⟨i.val, by omega⟩)
    have hu : u ∈ kunenMartinTree f := list_ofFn_encodeStep_mem f α hchain
    rw [@WellFounded.rank_eq X R hwf x]
    refine Ordinal.iSup_le fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨β, hβ1, hβ2⟩ := hsurj y x hy
    let α' : Fin (k + 1) → (ℕ → ℕ) :=
      fun j ↦ if hj : j.val < k then α ⟨j.val, hj⟩ else β
    have hsnoc_lt {m : ℕ} (hm : m < k) : α' ⟨m, Nat.lt_succ_of_lt hm⟩ = α ⟨m, hm⟩ := by
      simp [α', hm]
    have hsnoc_last : α' ⟨k, Nat.lt_succ_self k⟩ = β := by simp [α']
    have hchain' : IsKunenMartinChain f α' := by
      intro i hi
      by_cases hik : i + 1 < k
      · rw [hsnoc_lt (by omega : i < k), hsnoc_lt hik]
        exact hchain i hik
      · have hkpos : 0 < k := by omega
        have h1 : α' ⟨i, by omega⟩ = α ⟨k - 1, by omega⟩ := by
          have : (⟨i, by omega⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
          rw [this, hsnoc_lt (by omega)]
        have h2 : α' ⟨i + 1, hi⟩ = β := by
          have : (⟨i + 1, hi⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by
            ext; dsimp; omega
          rw [this, hsnoc_last]
        have hfx : (f (α ⟨k - 1, by omega⟩)).1 = x := by
          rcases hend with rfl | ⟨_, hfx⟩ <;> [omega; exact hfx]
        rw [h1, h2, hfx, hβ2]
    have hend' : k + 1 = 0 ∨ ∃ hk : 0 < k + 1, (f (α' ⟨k + 1 - 1, by omega⟩)).1 = y := by
      refine Or.inr ⟨Nat.succ_pos k, ?_⟩
      have hlast : α' ⟨k + 1 - 1, by omega⟩ = β := by simpa using hsnoc_last
      rw [hlast, hβ1]
    let u' : List (ULift.{u} (List ℕ)) :=
      List.ofFn (fun j : Fin (k + 1) ↦ encodeStep.{u} j.val fun i ↦ α' ⟨i.val, by omega⟩)
    have hu' : u' ∈ kunenMartinTree f := list_ofFn_encodeStep_mem f α' hchain'
    have hstep : Descriptive.Tree.ChildRel (kunenMartinTree f) ⟨u', hu'⟩ ⟨u, hu⟩ := by
      rw [Descriptive.Tree.childRel_iff]
      refine ⟨encodeStep.{u} k α', List.ext_getElem (by simp [u', u]) fun j hj₁ hj₂ ↦ ?_⟩
      have hj1' : j < k + 1 := by simpa [u'] using hj₁
      have hlen_u : u.length = k := by simp [u]
      by_cases hjk : j < k
      · have hleft : (u ++ [encodeStep.{u} k α'])[j] = u[j]'(hlen_u ▸ hjk) :=
          List.getElem_append_left (hlen_u ▸ hjk)
        change u'[j] = (u ++ [encodeStep.{u} k α'])[j]
        rw [hleft]
        simp only [u', u, List.getElem_ofFn]
        congr 1; funext i; exact hsnoc_lt (by omega)
      · have hjeq : j = k := by omega
        subst hjeq
        have hright : (u ++ [encodeStep.{u} j α'])[j] = encodeStep.{u} j α' := by
          rw [List.getElem_append_right (by omega)]; simp [hlen_u]
        change u'[j] = (u ++ [encodeStep.{u} j α'])[j]
        rw [hright]
        dsimp [u']; rw [List.getElem_ofFn]
    have hlt : (hT.apply ⟨u', hu'⟩).rank < (hT.apply ⟨u, hu⟩).rank :=
      (hT.apply ⟨u, hu⟩).rank_lt_of_rel hstep
    exact Order.succ_le_of_lt ((ih y hy (k + 1) α' hchain' hend').trans_lt hlt)

end KunenMartinTree

/-! ### Kunen–Martin boundedness theorems -/

namespace MeasureTheory

/-- **Kunen–Martin boundedness theorem.** Let `R` be a well-founded relation on a Hausdorff
topological space `X` whose graph `{p : X × X | R p.1 p.2}` is analytic. Then there exists a
countable ordinal `γ < ω₁` strictly bounding `@WellFounded.rank X R hwf x` for every `x : X`. -/
theorem AnalyticSet.exists_wellFoundedRank_lt_omega_one {X : Type u} [TopologicalSpace X]
    [T2Space X] {R : X → X → Prop} (hwf : WellFounded R)
    (hR : AnalyticSet {p : X × X | R p.1 p.2}) :
    ∃ γ : Ordinal.{u}, γ < ω₁ ∧ ∀ x : X, @WellFounded.rank X R hwf x < γ := by
  obtain ⟨Y, _, _, g, hg, hrange⟩ := analyticSet_iff_exists_polishSpace_range.mp hR
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨1, ?_, fun x ↦ ?_⟩
    · simpa using (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.omega_pos 1)
    · have hempty : ∀ y, ¬ R y x := fun y hy ↦ by
        have hmem : (y, x) ∈ Set.range g := hrange.symm ▸ hy
        obtain ⟨y₀, _⟩ := hmem
        exact isEmptyElim y₀
      have hzero : @WellFounded.rank X R hwf x = 0 := by
        rw [@WellFounded.rank_eq X R hwf x]
        exact le_antisymm (Ordinal.iSup_le fun y ↦ False.elim (hempty y.val y.property)) zero_le
      rw [hzero]
      exact zero_lt_one
  · obtain ⟨h, hh, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
    let f : (ℕ → ℕ) → X × X := g ∘ h
    have hf : Continuous f := hg.comp hh
    have hf_range : Set.range f = {p : X × X | R p.1 p.2} := by
      rw [Set.range_comp, hsurj.range_eq, Set.image_univ, hrange]
    have hfR : ∀ α, R (f α).1 (f α).2 := fun α ↦ by
      have : f α ∈ {p : X × X | R p.1 p.2} := hf_range ▸ Set.mem_range_self α
      exact this
    have hf_surj : ∀ y x, R y x → ∃ β : ℕ → ℕ, (f β).1 = y ∧ (f β).2 = x := by
      intro y x hyx
      have hmem : (y, x) ∈ Set.range f := hf_range.symm ▸ hyx
      obtain ⟨β, hβ⟩ := hmem
      exact ⟨β, congrArg Prod.fst hβ, congrArg Prod.snd hβ⟩
    have hT : Descriptive.Tree.IsWellFounded (kunenMartinTree f) :=
      isWellFounded_kunenMartinTree hwf hf hfR
    refine ⟨Descriptive.Tree.rank (kunenMartinTree f), hT.rank_lt_omega_one, fun x ↦ ?_⟩
    have hle := rank_le_nodeRank_kunenMartinTree hwf hf_surj hT x 0 Fin.elim0
      (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) (Or.inl rfl)
    have hlt : (hT.apply ⟨[], nil_mem_kunenMartinTree f⟩).rank <
        Descriptive.Tree.rank (kunenMartinTree f) := by
      rw [hT.rank_eq_iSup]
      exact (Order.lt_succ _).trans_le
        (Ordinal.le_iSup (fun v : kunenMartinTree f ↦ Order.succ (hT.apply v).rank)
          ⟨[], nil_mem_kunenMartinTree f⟩)
    exact hle.trans_lt hlt

end MeasureTheory

/-- **Kunen–Martin boundedness theorem on a standard Borel space.** Let `R` be a well-founded
relation on a standard Borel space `X` whose graph `{p : X × X | R p.1 p.2}` is analytic in the
product of the compatible Polish topology `upgradeStandardBorel X`. Then there exists a countable
ordinal `γ < ω₁` strictly bounding `@WellFounded.rank X R hwf x` for every `x : X`. -/
theorem StandardBorelSpace.exists_wellFoundedRank_lt_omega_one {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {R : X → X → Prop} (hwf : WellFounded R)
    (hR : @MeasureTheory.AnalyticSet (X × X)
      (@instTopologicalSpaceProd X X (upgradeStandardBorel X).toTopologicalSpace
        (upgradeStandardBorel X).toTopologicalSpace)
      {p : X × X | R p.1 p.2}) :
    ∃ γ : Ordinal.{u}, γ < ω₁ ∧ ∀ x : X, @WellFounded.rank X R hwf x < γ := by
  let := upgradeStandardBorel X
  exact MeasureTheory.AnalyticSet.exists_wellFoundedRank_lt_omega_one hwf hR

/-- **Kunen–Martin boundedness theorem for Borel relations on a standard Borel space.** Let `R` be
a well-founded Borel relation on a standard Borel space `X`. Then there exists a countable ordinal
`γ < ω₁` strictly bounding `@WellFounded.rank X R hwf x` for every `x : X`. -/
theorem StandardBorelSpace.exists_wellFoundedRank_lt_omega_one_of_measurableSet {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop} (hwf : WellFounded R)
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) :
    ∃ γ : Ordinal.{u}, γ < ω₁ ∧ ∀ x : X, @WellFounded.rank X R hwf x < γ := by
  let := upgradeStandardBorel X
  exact StandardBorelSpace.exists_wellFoundedRank_lt_omega_one hwf hR.analyticSet

/-- **Kunen–Martin boundedness theorem for closed relations on a Polish space.** Let `R` be a
well-founded relation on a Polish space `X` whose graph `{p : X × X | R p.1 p.2}` is closed in
`X × X`. Then there exists a countable ordinal `γ < ω₁` strictly bounding
`@WellFounded.rank X R hwf x` for every `x : X`. -/
theorem PolishSpace.exists_wellFoundedRank_lt_omega_one_of_isClosed {X : Type u}
    [TopologicalSpace X] [PolishSpace X] {R : X → X → Prop} (hwf : WellFounded R)
    (hR : IsClosed {p : X × X | R p.1 p.2}) :
    ∃ γ : Ordinal.{u}, γ < ω₁ ∧ ∀ x : X, @WellFounded.rank X R hwf x < γ :=
  MeasureTheory.AnalyticSet.exists_wellFoundedRank_lt_omega_one hwf hR.analyticSet

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `CompactSpace.polishSpace_of_metrizableSpace`: the compact unit
interval `[0, 1] ⊆ ℝ` is Polish. -/
theorem CompactSpace.polishSpace_Icc_zero_one : PolishSpace (Set.Icc (0 : ℝ) 1) :=
  CompactSpace.polishSpace_of_metrizableSpace

/-- Non-vacuity witness for `Sigma.polishSpace`: the countable disjoint union `Σ _ : ℕ, ℝ` is
Polish. -/
theorem Sigma.polishSpace_nat_real : PolishSpace (Σ _ : ℕ, ℝ) :=
  Sigma.polishSpace

/-- Non-vacuity witness for the Kunen–Martin boundedness theorem: on `Fin 3` with `<`, the maximal
element `2` has strictly positive rank, while all ranks are uniformly bounded below `ω₁`. -/
theorem exists_wellFoundedRank_lt_omega_one_fin3 :
    ∃ γ : Ordinal.{0}, γ < ω₁ ∧
      0 < @WellFounded.rank (Fin 3) (· < ·) wellFounded_lt (2 : Fin 3) ∧
      ∀ x : Fin 3, @WellFounded.rank (Fin 3) (· < ·) wellFounded_lt x < γ := by
  obtain ⟨γ, hγ, hbound⟩ := PolishSpace.exists_wellFoundedRank_lt_omega_one_of_isClosed
    (X := Fin 3) (R := (· < ·)) wellFounded_lt (isClosed_discrete _)
  have hpos : 0 < @WellFounded.rank (Fin 3) (· < ·) wellFounded_lt (2 : Fin 3) :=
    zero_le.trans_lt (WellFounded.rank_lt_of_rel (a := (0 : Fin 3)) (b := (2 : Fin 3)) (by decide))
  exact ⟨γ, hγ, hpos, hbound⟩
