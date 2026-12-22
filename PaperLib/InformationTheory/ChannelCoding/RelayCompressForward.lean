module

public import PaperLib.InformationTheory.ChannelCoding.RelayNetwork
public import PaperLib.InformationTheory.Entropy.DiscreteBits

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Compress-Forward Joint Distributions, Ordered Relay Partitions, and Rate Regions

Single-letter information-theoretic carriers and algebraic infrastructure for compress-forward
coding over discrete memoryless $d$-node relay networks ($3 \le d$): factored input and joint
distributions (`cfInputPMF`, `cfJointPMF`) with marginals; coordinate-subset dependent product
equivalences with `@[simp]` forward and inverse APIs; coordinate projections, single-relay
conditional mutual information `relayCondMI`, per-node joint entropies, subset compression-rate
sums `rateSum`, and stage conditional entropy `stageCondEntropy`; ordered relay partitions
`OrderedRelayPartition` and rate regions (`orderedPartitionRateBound`,
`orderedPartitionRateRegion`); and the `Subsingleton`-alphabet convex-combination identity and
deterministic-relay `constRelayChannel` domination, proved under standard Lean axioms.

## Main declarations

- `InformationTheory.cfInputPMF`, `InformationTheory.cfJointPMF`,
  `InformationTheory.piSubtypeSplitEquiv`, `InformationTheory.piFinsetUnionEquiv`,
  `InformationTheory.yhatSubUnionEquiv`, `InformationTheory.stageCondEntropy`.
- `InformationTheory.OrderedRelayPartition`, `InformationTheory.orderedPartitionRateBound`,
  `InformationTheory.orderedPartitionRateRegion`,
  `InformationTheory.exists_constRelay_channelMutualInfo_ge_of_subsingleton_yhat`.

## References

* Jonathan Ponniah, *Compress-Forward Schemes for General Networks*, arXiv:2209.10017 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Factored compress-forward input and joint distributions -/

section FactoredDistributions
variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
/-- Product input distribution across all `d` network nodes combining `pX1`, `pX`, and `default`. -/
def cfInputPMF : PMF (∀ i : Fin d, X i) :=
  PMF.pi fun i : Fin d ↦
    if h1 : i = sourceNode d hd then h1 ▸ pX1
    else if hS : i ∈ relayNodes d then pX ⟨i, hS⟩
    else PMF.pure ((show i = destNode d hd from
      ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hS) ▸ default)

/-- Definitional unfolding of `cfInputPMF`. -/
lemma cfInputPMF_def : cfInputPMF hd pX1 pX = PMF.pi fun i : Fin d ↦
    if h1 : i = sourceNode d hd then h1 ▸ pX1
    else if hS : i ∈ relayNodes d then pX ⟨i, hS⟩
    else PMF.pure ((show i = destNode d hd from
      ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hS) ▸
      default) := by rfl

/-- Pointwise evaluation of `cfInputPMF` at a `d`-node input tuple `x : ∀ i : Fin d, X i`. -/
@[simp] theorem cfInputPMF_apply (x : ∀ i : Fin d, X i) :
    cfInputPMF hd pX1 pX x = pX1 (x (sourceNode d hd)) * ∏ i : relayNodes d, pX i (x i.val) := by
  classical
  rw [cfInputPMF_def, PMF.pi_apply]
  have huniv : Finset.univ = insert (sourceNode d hd) (insert (destNode d hd) (relayNodes d)) := by
    ext i; rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | h | rfl <;> simp [*]
  have hnot1 : sourceNode d hd ∉ insert (destNode d hd) (relayNodes d) := by
    simp [sourceNode_ne_destNode d hd, sourceNode_notMem_relayNodes d hd]
  conv_lhs => rw [huniv]
  rw [Finset.prod_insert hnot1, Finset.prod_insert (destNode_notMem_relayNodes d hd)]
  simp only [↓reduceDIte]
  have hdest : (if h1 : destNode d hd = sourceNode d hd then h1 ▸ pX1
      else if hS : destNode d hd ∈ relayNodes d then pX ⟨destNode d hd, hS⟩
      else PMF.pure ((show destNode d hd = destNode d hd from rfl) ▸ default))
        (x (destNode d hd)) = 1 := by
    simp [(sourceNode_ne_destNode d hd).symm, destNode_notMem_relayNodes d hd,
      Unique.eq_default (x (destNode d hd))]
  rw [hdest, one_mul]; congr 1; rw [← Finset.prod_coe_sort (relayNodes d)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp [show i.val ≠ sourceNode d hd from fun h ↦ sourceNode_notMem_relayNodes d hd
        (h ▸ i.property), i.property]

/-- Factored compress-forward joint `PMF` combining `pX1`, `pX`, `pYhat`, and `W`. -/
def cfJointPMF :
    PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :=
  (channelJointPMF (cfInputPMF hd pX1 pX) W).bind fun xy ↦
    (PMF.pi fun i : relayNodes d ↦ pYhat i (xy.1 i.val, xy.2 i.val)).map fun yhat ↦
        (xy.1, xy.2, yhat)

/-- Definitional unfolding of `cfJointPMF`. -/
lemma cfJointPMF_def : cfJointPMF hd pX1 pX pYhat W =
    (channelJointPMF (cfInputPMF hd pX1 pX) W).bind fun xy ↦
      (PMF.pi fun i : relayNodes d ↦ pYhat i (xy.1 i.val, xy.2 i.val)).map
        fun yhat ↦ (xy.1, xy.2, yhat) := by rfl

/-- Pointwise evaluation of `cfJointPMF` matching its factored product formula. -/
@[simp] theorem cfJointPMF_apply (x : ∀ i : Fin d, X i) (y : ∀ i : Fin d, Y i)
    (yhat : ∀ i : relayNodes d, Yhat i.val) :
    cfJointPMF hd pX1 pX pYhat W (x, y, yhat) =
      pX1 (x (sourceNode d hd)) * (∏ i : relayNodes d, pX i (x i.val)) *
        W x y * (∏ i : relayNodes d, pYhat i (x i.val, y i.val) (yhat i)) := by
  classical
  rw [cfJointPMF_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [channelJointPMF_apply, cfInputPMF_apply, PMF.map_apply, tsum_eq_single yhat]
    · simp [PMF.pi_apply, mul_assoc]
    · intro yhat' hyhat'; split_ifs with h
      · exact False.elim (hyhat' (congrArg (fun ω ↦ ω.2.2) h).symm)
      · rfl
  · rintro ⟨x', y'⟩ hxy; rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]; intro yhat'
    split_ifs with h
    · exact False.elim (hxy (Prod.ext (congrArg (fun ω ↦ ω.1) h).symm
        (congrArg (fun ω ↦ ω.2.1) h).symm))
    · rfl

/-- Projecting `cfJointPMF` onto `(X, Y)` recovers `channelJointPMF (cfInputPMF hd pX1 pX) W`. -/
@[simp] theorem cfJointPMF_map_xy :
    (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ (ω.1, ω.2.1)) =
      channelJointPMF (cfInputPMF hd pX1 pX) W := by
  rw [cfJointPMF_def, PMF.map_bind]
  have h1 : (fun xy : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ↦
      ((PMF.pi fun i : relayNodes d ↦ pYhat i (xy.1 i.val, xy.2 i.val)).map
        fun yhat ↦ (xy.1, xy.2, yhat)).map (fun ω ↦ (ω.1, ω.2.1))) = PMF.pure := by
    funext ⟨x, y⟩; rw [PMF.map_comp]; exact PMF.map_const _ (x, y)
  rw [h1, PMF.bind_pure]

/-- Projecting `cfJointPMF` onto `X` recovers `cfInputPMF hd pX1 pX`. -/
@[simp] theorem cfJointPMF_map_x :
    (cfJointPMF hd pX1 pX pYhat W).map Prod.fst = cfInputPMF hd pX1 pX := by
  have hcomp : (Prod.fst : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : relayNodes d, Yhat i.val) → ∀ i : Fin d, X i) =
      Prod.fst ∘ fun ω ↦ (ω.1, ω.2.1) := rfl
  rw [hcomp, ← PMF.map_comp, cfJointPMF_map_xy, map_fst_channelJointPMF]
end FactoredDistributions

/-! ### Coordinate-subset dependent product equivalences -/

section SplitEquiv
variable {ι : Type*} {α : ι → Type*} (P : ι → Prop) [DecidablePred P] (f : ∀ i : ι, α i)
  (p : (∀ i : {i // P i}, α i.val) × (∀ i : {i // ¬P i}, α i.val))
/-- Dependent product equivalence splitting `∀ i : ι, α i` along a decidable predicate `P`. -/
def piSubtypeSplitEquiv : (∀ i, α i) ≃ (∀ i : {i // P i}, α i.val) × (∀ i : {i // ¬P i}, α i.val) :=
  { toFun := fun g ↦ (fun i ↦ g i.val, fun j ↦ g j.val)
    invFun := fun q i ↦ if hi : P i then q.1 ⟨i, hi⟩ else q.2 ⟨i, hi⟩
    left_inv := fun g ↦ by ext i; dsimp only; split_ifs <;> rfl
    right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext i; simp [i.property]) (by ext j; simp [j.property]) }

/-- First-component evaluation of `piSubtypeSplitEquiv P`. -/
@[simp] theorem piSubtypeSplitEquiv_apply_fst (i : {i // P i}) :
    (piSubtypeSplitEquiv P f).1 i = f i.val := by rfl

/-- Second-component evaluation of `piSubtypeSplitEquiv P`. -/
@[simp] theorem piSubtypeSplitEquiv_apply_snd (j : {i // ¬P i}) :
    (piSubtypeSplitEquiv P f).2 j = f j.val := by rfl

/-- Inverse evaluation of `piSubtypeSplitEquiv P` on coordinates satisfying `P`. -/
@[simp] theorem piSubtypeSplitEquiv_symm_apply_pos {i : ι} (hi : P i) :
    (piSubtypeSplitEquiv P).symm p i = p.1 ⟨i, hi⟩ := by simp [piSubtypeSplitEquiv, hi]

/-- Inverse evaluation of `piSubtypeSplitEquiv P` on coordinates not satisfying `P`. -/
@[simp] theorem piSubtypeSplitEquiv_symm_apply_neg {i : ι} (hi : ¬P i) :
    (piSubtypeSplitEquiv P).symm p i = p.2 ⟨i, hi⟩ := by simp [piSubtypeSplitEquiv, hi]
end SplitEquiv
section SubtypeUnion
variable {ι : Type*} {α : ι → Type*} {P Q : ι → Prop} [DecidablePred P]
  (hdisj : ∀ i, ¬(P i ∧ Q i)) (f : ∀ i : {i // P i ∨ Q i}, α i.val)
  (p : (∀ i : {i // P i}, α i.val) × (∀ i : {i // Q i}, α i.val))
/-- Dependent product equivalence splitting `{i // P i ∨ Q i}` along disjoint predicates. -/
def piSubtypeUnionEquiv :
    (∀ i : {i // P i ∨ Q i}, α i.val) ≃ (∀ i : {i // P i}, α i.val) × (∀ i : {i // Q i}, α i.val) :=
  { toFun := fun g ↦ (fun i ↦ g ⟨i.val, Or.inl i.property⟩, fun j ↦ g ⟨j.val, Or.inr j.property⟩)
    invFun := fun q i ↦ if hi : P i.val then q.1 ⟨i.val, hi⟩ else q.2 ⟨i.val,
        i.property.resolve_left hi⟩
    left_inv := fun g ↦ by ext i; dsimp only; split_ifs <;> rfl
    right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext i; simp [i.property])
      (by ext j; simp [show ¬P j.val from fun hp ↦ hdisj j.val ⟨hp, j.property⟩]) }

/-- First-component evaluation of `piSubtypeUnionEquiv`. -/
@[simp] theorem piSubtypeUnionEquiv_apply_fst (i : {i // P i}) :
    (piSubtypeUnionEquiv hdisj f).1 i = f ⟨i.val, Or.inl i.property⟩ := by rfl

/-- Second-component evaluation of `piSubtypeUnionEquiv`. -/
@[simp] theorem piSubtypeUnionEquiv_apply_snd (j : {i // Q i}) :
    (piSubtypeUnionEquiv hdisj f).2 j = f ⟨j.val, Or.inr j.property⟩ := by rfl

/-- Left inverse evaluation of `piSubtypeUnionEquiv` when `P i.1` holds. -/
@[simp] theorem piSubtypeUnionEquiv_symm_apply_left (i : {i // P i ∨ Q i}) (hi : P i.val) :
    (piSubtypeUnionEquiv hdisj).symm p i = p.1 ⟨i.val, hi⟩ := by simp [piSubtypeUnionEquiv, hi]

/-- Right inverse evaluation of `piSubtypeUnionEquiv` when `Q i.1` holds. -/
@[simp] theorem piSubtypeUnionEquiv_symm_apply_right (i : {i // P i ∨ Q i}) (hi : Q i.val) :
    (piSubtypeUnionEquiv hdisj).symm p i = p.2 ⟨i.val, hi⟩ := by
  simp [piSubtypeUnionEquiv, show ¬P i.val from fun hp ↦ hdisj i.val ⟨hp, hi⟩]
end SubtypeUnion
section SubtypeCongr
variable {ι : Type*} {α : ι → Type*} {P Q : ι → Prop} (h : ∀ i, P i ↔ Q i)
/-- Dependent product equivalence along a pointwise equivalence of subtype predicates. -/
def piSubtypeCongr : (∀ i : {i // P i}, α i.val) ≃ (∀ i : {i // Q i}, α i.val) :=
  { toFun := fun f i ↦ f ⟨i.val, (h i.val).mpr i.property⟩, invFun :=
      fun g i ↦ g ⟨i.val, (h i.val).mp i.property⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Forward evaluation of `piSubtypeCongr`. -/
@[simp] theorem piSubtypeCongr_apply (f : ∀ i : {i // P i}, α i.val) (i : {i // Q i}) :
    piSubtypeCongr h f i = f ⟨i.val, (h i.val).mpr i.property⟩ := by rfl

/-- Inverse evaluation of `piSubtypeCongr`. -/
@[simp] theorem piSubtypeCongr_symm_apply (g : ∀ i : {i // Q i}, α i.val) (i : {i // P i}) :
    (piSubtypeCongr h).symm g i = g ⟨i.val, (h i.val).mp i.property⟩ := by rfl
end SubtypeCongr
section FinsetUnion
variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} {A B : Finset ι} (hdisj : Disjoint A B)
  (f : ∀ i : ↥(A ∪ B), α i.val) (p : (∀ i : ↥A, α i.val) × (∀ i : ↥B, α i.val))
/-- Dependent product equivalence splitting `↥(A ∪ B)` for disjoint `Finset`s `A` and `B`. -/
def piFinsetUnionEquiv : (∀ i : ↥(A ∪ B), α i.val) ≃ (∀ i : ↥A, α i.val) × (∀ i : ↥B, α i.val) :=
  (piSubtypeCongr (α := α) (fun _ ↦ Finset.mem_union)).trans
    (piSubtypeUnionEquiv (α := α) (fun _ ⟨hiA, hiB⟩ ↦ Finset.disjoint_left.mp hdisj hiA hiB))

/-- First-component evaluation of `piFinsetUnionEquiv`. -/
@[simp] theorem piFinsetUnionEquiv_apply_fst (i : ↥A) :
    (piFinsetUnionEquiv hdisj f).1 i = f ⟨i.val, Finset.mem_union_left B i.property⟩ := by rfl

/-- Second-component evaluation of `piFinsetUnionEquiv`. -/
@[simp] theorem piFinsetUnionEquiv_apply_snd (j : ↥B) :
    (piFinsetUnionEquiv hdisj f).2 j = f ⟨j.val, Finset.mem_union_right A j.property⟩ := by rfl

/-- Left inverse evaluation of `piFinsetUnionEquiv` on elements of `A`. -/
@[simp] theorem piFinsetUnionEquiv_symm_apply_left (i : ↥(A ∪ B)) (hi : i.val ∈ A) :
    (piFinsetUnionEquiv hdisj).symm p i = p.1 ⟨i.val, hi⟩ := by simp [piFinsetUnionEquiv, hi]

/-- Right inverse evaluation of `piFinsetUnionEquiv` on elements of `B`. -/
@[simp] theorem piFinsetUnionEquiv_symm_apply_right (i : ↥(A ∪ B)) (hi : i.val ∈ B) :
    (piFinsetUnionEquiv hdisj).symm p i = p.2 ⟨i.val, hi⟩ := by simp [piFinsetUnionEquiv, hi]
end FinsetUnion
section FinsetCongrAndSingleton
variable {ι : Type*} {α : ι → Type*} {A B : Finset ι}
/-- Dependent product equivalence along an equality of `Finset`s. -/
def piFinsetCongr (h : A = B) : (∀ i : ↥A, α i.val) ≃ (∀ i : ↥B, α i.val) :=
  piSubtypeCongr (fun _ ↦ by rw [h])

/-- Forward evaluation of `piFinsetCongr`. -/
@[simp] theorem piFinsetCongr_apply (h : A = B) (f : ∀ i : ↥A, α i.val) (i : ↥B) :
    piFinsetCongr h f i = f ⟨i.val, h ▸ i.property⟩ := by subst h; rfl

/-- Inverse evaluation of `piFinsetCongr`. -/
@[simp] theorem piFinsetCongr_symm_apply (h : A = B) (g : ∀ i : ↥B, α i.val) (i : ↥A) :
    (piFinsetCongr h).symm g i = g ⟨i.val, h ▸ i.property⟩ := by subst h; rfl

/-- Singleton product equivalence `(∀ i : ↥({a} : Finset ι), α i.1) ≃ α a`. -/
def piFinsetSingletonEquiv (a : ι) : (∀ i : ↥({a} : Finset ι), α i.val) ≃ α a :=
  { toFun := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
    invFun := fun x i ↦ (Finset.mem_singleton.mp i.property).symm ▸ x
    left_inv := fun f ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
    right_inv := fun _ ↦ rfl }

/-- Forward evaluation of `piFinsetSingletonEquiv`. -/
@[simp] theorem piFinsetSingletonEquiv_apply (a : ι) (f : ∀ i : ↥({a} : Finset ι), α i.val) :
    piFinsetSingletonEquiv a f = f ⟨a, Finset.mem_singleton_self a⟩ := by rfl

/-- Inverse evaluation of `piFinsetSingletonEquiv`. -/
@[simp] theorem piFinsetSingletonEquiv_symm_apply (a : ι) (x : α a) (i : ↥({a} : Finset ι)) :
    (piFinsetSingletonEquiv a).symm x i = (Finset.mem_singleton.mp i.property).symm ▸ x := by rfl
end FinsetCongrAndSingleton
section YhatSubUnion
variable {d : ℕ} {Yhat : Fin d → Type*} {A B : Finset (Fin d)} (hdisj : Disjoint A B)
  (f : ∀ i : {i : relayNodes d // i.val ∈ A ∪ B}, Yhat i.val.val)
  (p : (∀ i : {i : relayNodes d // i.val ∈ A}, Yhat i.val.val) ×
    (∀ i : {i : relayNodes d // i.val ∈ B}, Yhat i.val.val))
/-- Equivalence splitting relay-restricted tuples on `A ∪ B` for disjoint `A, B`. -/
def yhatSubUnionEquiv :
    (∀ i : {i : relayNodes d // i.val ∈ A ∪ B}, Yhat i.val.val) ≃
      (∀ i : {i : relayNodes d // i.val ∈ A}, Yhat i.val.val) ×
        (∀ i : {i : relayNodes d // i.val ∈ B}, Yhat i.val.val) :=
  (piSubtypeCongr (α := fun i : relayNodes d ↦ Yhat i.val) (fun _ ↦ Finset.mem_union)).trans
    (piSubtypeUnionEquiv (α := fun i : relayNodes d ↦ Yhat i.val)
      (fun _ ⟨hiA, hiB⟩ ↦ Finset.disjoint_left.mp hdisj hiA hiB))

/-- First-component evaluation of `yhatSubUnionEquiv`. -/
@[simp] theorem yhatSubUnionEquiv_apply_fst (i : {i : relayNodes d // i.val ∈ A}) :
    (yhatSubUnionEquiv hdisj f).1 i = f ⟨i.val, Finset.mem_union_left B i.property⟩ := by rfl

/-- Second-component evaluation of `yhatSubUnionEquiv`. -/
@[simp] theorem yhatSubUnionEquiv_apply_snd (j : {i : relayNodes d // i.val ∈ B}) :
    (yhatSubUnionEquiv hdisj f).2 j = f ⟨j.val, Finset.mem_union_right A j.property⟩ := by rfl

/-- Left inverse evaluation of `yhatSubUnionEquiv` when `i.1.1 ∈ A`. -/
@[simp] theorem yhatSubUnionEquiv_symm_apply_left (i : {i : relayNodes d // i.val ∈ A ∪ B})
    (hi : i.val.val ∈ A) : (yhatSubUnionEquiv hdisj).symm p i = p.1 ⟨i.val, hi⟩ := by
  simp [yhatSubUnionEquiv, hi]

/-- Right inverse evaluation of `yhatSubUnionEquiv` when `i.1.1 ∈ B`. -/
@[simp] theorem yhatSubUnionEquiv_symm_apply_right (i : {i : relayNodes d // i.val ∈ A ∪ B})
    (hi : i.val.val ∈ B) : (yhatSubUnionEquiv hdisj).symm p i = p.2 ⟨i.val, hi⟩ := by
  simp [yhatSubUnionEquiv, hi]
end YhatSubUnion
section YhatSubCongrAndSingleton
variable {d : ℕ} {Yhat : Fin d → Type*} {A B : Finset (Fin d)}
/-- Dependent product equivalence on relay-restricted tuples along an equality of `Finset`s. -/
def yhatSubCongr (h : A = B) : (∀ i : {i : relayNodes d // i.val ∈ A}, Yhat i.val.val) ≃
    (∀ i : {i : relayNodes d // i.val ∈ B}, Yhat i.val.val) :=
  piSubtypeCongr (α := fun i : relayNodes d ↦ Yhat i.val) (fun _ ↦ by rw [h])

/-- Forward evaluation of `yhatSubCongr`. -/
@[simp] theorem yhatSubCongr_apply (h : A = B)
    (f : ∀ i : {i : relayNodes d // i.val ∈ A}, Yhat i.val.val)
        (i : {i : relayNodes d // i.val ∈ B}) :
    yhatSubCongr h f i = f ⟨i.val, h ▸ i.property⟩ := by subst h; rfl

/-- Inverse evaluation of `yhatSubCongr`. -/
@[simp] theorem yhatSubCongr_symm_apply (h : A = B)
    (g : ∀ i : {i : relayNodes d // i.val ∈ B}, Yhat i.val.val)
        (i : {i : relayNodes d // i.val ∈ A}) :
    (yhatSubCongr h).symm g i = g ⟨i.val, h ▸ i.property⟩ := by subst h; rfl

/-- Singleton equivalence on relay-restricted tuples for `a ∈ relayNodes d`. -/
def yhatSubSingletonEquiv {a : Fin d} (ha : a ∈ relayNodes d) :
    (∀ i : {i : relayNodes d // i.val ∈ ({a} : Finset (Fin d))}, Yhat i.val.val) ≃ Yhat a :=
  { toFun := fun f ↦ f ⟨⟨a, ha⟩, Finset.mem_singleton_self a⟩
    invFun := fun y i ↦ (Finset.mem_singleton.mp i.property).symm ▸ y
    left_inv := fun f ↦ by ext ⟨⟨j, _⟩, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
    right_inv := fun _ ↦ rfl }

/-- Forward evaluation of `yhatSubSingletonEquiv`. -/
@[simp] theorem yhatSubSingletonEquiv_apply {a : Fin d} (ha : a ∈ relayNodes d)
    (f : ∀ i : {i : relayNodes d // i.val ∈ ({a} : Finset (Fin d))}, Yhat i.val.val) :
    yhatSubSingletonEquiv ha f = f ⟨⟨a, ha⟩, Finset.mem_singleton_self a⟩ := by rfl

/-- Inverse evaluation of `yhatSubSingletonEquiv`. -/
@[simp] theorem yhatSubSingletonEquiv_symm_apply {a : Fin d} (ha : a ∈ relayNodes d) (y : Yhat a)
    (i : {i : relayNodes d // i.val ∈ ({a} : Finset (Fin d))}) :
    (yhatSubSingletonEquiv ha).symm y i = (Finset.mem_singleton.mp i.property).symm ▸ y := by rfl
end YhatSubCongrAndSingleton

/-! ### Coordinate projections, rate sums, and stage conditional entropy -/

section CoordProjections
variable {d : ℕ} {X Y Yhat : Fin d → Type*} (S : Finset (Fin d))
  (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val))
/-- Coordinate restriction of channel inputs `X_S` to `S : Finset (Fin d)`. -/
def xSubRV : ∀ i : ↥S, X i.val := fun i ↦ ω.1 i.val

/-- Pointwise evaluation of `xSubRV`. -/
@[simp] theorem xSubRV_apply (i : ↥S) : xSubRV S ω i = ω.1 i.val := by rfl

/-- Coordinate restriction of channel outputs `Y_S` to `S : Finset (Fin d)`. -/
def ySubRV : ∀ i : ↥S, Y i.val := fun i ↦ ω.2.1 i.val

/-- Pointwise evaluation of `ySubRV`. -/
@[simp] theorem ySubRV_apply (i : ↥S) : ySubRV S ω i = ω.2.1 i.val := by rfl

/-- Coordinate restriction of relay compression variables `\hat{Y}_S` to relays in `S`. -/
def yhatSubRV : ∀ i : {i : relayNodes d // i.val ∈ S}, Yhat i.val.val := fun i ↦ ω.2.2 i.val

/-- Pointwise evaluation of `yhatSubRV`. -/
@[simp] theorem yhatSubRV_apply (i : {i : relayNodes d // i.val ∈ S}) :
    yhatSubRV S ω i = ω.2.2 i.val := by rfl

/-- Joint coordinate projection `(X_S, \hat{Y}_S)` for `S : Finset (Fin d)`. -/
def xySubRV : (∀ i : ↥S, X i.val) × (∀ i : {i : relayNodes d // i.val ∈ S}, Yhat i.val.val) :=
  (xSubRV S ω, yhatSubRV S ω)

/-- Pointwise evaluation of `xySubRV`. -/
@[simp] theorem xySubRV_apply : xySubRV S ω = (xSubRV S ω, yhatSubRV S ω) := by rfl
end CoordProjections

/-- Destination channel output random variable `Y_{d-1}` for `3 ≤ d`. -/
def yDestRV {d : ℕ} {X Y Yhat : Fin d → Type*} (hd : 3 ≤ d := by omega)
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    Y (destNode d hd) := ω.2.1 (destNode d hd)

/-- Pointwise evaluation of `yDestRV`. -/
@[simp] theorem yDestRV_apply {d : ℕ} {X Y Yhat : Fin d → Type*} (hd : 3 ≤ d := by omega)
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)) :
    yDestRV hd ω = ω.2.1 (destNode d hd) := by rfl

section RelayEntropiesAndRates
variable {d : ℕ} {X Y Yhat : Fin d → Type*}

/-- Subset compression-rate sum $\hat{R}_S = \sum_{i \in S \cap \mathcal{R}(d)} \hat{R}_i$. -/
def rateSum (Rhat : relayNodes d → ℝ) (S : Finset (Fin d)) : ℝ :=
  ∑ i : relayNodes d, if i.val ∈ S then Rhat i else 0

/-- Definitional unfolding of `rateSum`. -/
lemma rateSum_def (Rhat : relayNodes d → ℝ) (S : Finset (Fin d)) :
    rateSum Rhat S = ∑ i : relayNodes d, if i.val ∈ S then Rhat i else 0 := by rfl

/-- Additivity of `rateSum` over disjoint subsets. -/
theorem rateSum_union_of_disjoint (Rhat : relayNodes d → ℝ) {S T : Finset (Fin d)}
    (hdisj : Disjoint S T) : rateSum Rhat (S ∪ T) = rateSum Rhat S + rateSum Rhat T := by
  rw [rateSum_def, rateSum_def, rateSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hiS : i.val ∈ S
  · simp [hiS, Finset.disjoint_left.mp hdisj hiS]
  · by_cases hiT : i.val ∈ T <;> simp [hiS, hiT]

/-- `rateSum Rhat ∅ = 0`. -/
@[simp] theorem rateSum_empty (Rhat : relayNodes d → ℝ) : rateSum Rhat ∅ = 0 := by
  simp [rateSum_def]

/-- Partition decomposition `rateSum Rhat (S \ U) + rateSum Rhat (S ∩ U) = rateSum Rhat S`. -/
theorem rateSum_sdiff_add_inter (Rhat : relayNodes d → ℝ) (S U : Finset (Fin d)) :
    rateSum Rhat (S \ U) + rateSum Rhat (S ∩ U) = rateSum Rhat S := by
  rw [← rateSum_union_of_disjoint Rhat (Finset.disjoint_sdiff_inter S U),
    Finset.sdiff_union_inter]

/-- Singleton evaluation of `rateSum` at a relay node `a ∈ relayNodes d`. -/
theorem rateSum_singleton (Rhat : relayNodes d → ℝ) {a : Fin d} (ha : a ∈ relayNodes d) :
    rateSum Rhat {a} = Rhat ⟨a, ha⟩ := by
  rw [rateSum_def, Fintype.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro j hj; simp [show j.val ≠ a from fun h ↦ hj (Subtype.ext h)]

section RelayMI
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
  (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
/-- Single-relay conditional mutual information $I(\hat{Y}_i; Y_i \mid X_i)$ in bits. -/
def relayCondMI (i : relayNodes d) : ℝ :=
  condMutualInfoRVBits P (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.2.1 i.val) (fun ω ↦ ω.1 i.val)

/-- Definitional unfolding of `relayCondMI`. -/
lemma relayCondMI_def (i : relayNodes d) : relayCondMI P i =
    condMutualInfoRVBits P (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.2.1 i.val) (fun ω ↦ ω.1 i.val) := by rfl

/-- Nonnegativity of `relayCondMI`. -/
theorem relayCondMI_nonneg (i : relayNodes d) : 0 ≤ relayCondMI P i := by
  rw [relayCondMI_def]; exact condMutualInfoRVBits_nonneg _ _ _ _

/-- When `Yhat i.1` is a `Subsingleton`, `relayCondMI P i` vanishes. -/
theorem relayCondMI_eq_zero_of_subsingleton (i : relayNodes d) [Subsingleton (Yhat i.val)] :
    relayCondMI P i = 0 := by
  rw [relayCondMI_def]; exact condMutualInfoRVBits_of_subsingleton_left _ _ _ _
end RelayMI

section NodeJointEntropy
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Yhat i)]
  (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
/-- Single-node joint entropy $H(X_i, \hat{Y}_i)$ (in bits) at relay `i : relayNodes d`. -/
def nodeJointEntropyBits (i : relayNodes d) : ℝ := entropyRVBits P fun ω ↦ (ω.1 i.val, ω.2.2 i)

/-- Definitional unfolding of `nodeJointEntropyBits`. -/
lemma nodeJointEntropyBits_def (i : relayNodes d) :
    nodeJointEntropyBits P i = entropyRVBits P fun ω ↦ (ω.1 i.val, ω.2.2 i) := by rfl

/-- Nonnegativity of `nodeJointEntropyBits`. -/
theorem nodeJointEntropyBits_nonneg (i : relayNodes d) : 0 ≤ nodeJointEntropyBits P i := by
  rw [nodeJointEntropyBits_def]; exact entropyRVBits_nonneg _ _

/-- Sum of single-node joint entropies $\sum_{i \in S \cap \mathcal{R}(d)} H(X_i, \hat{Y}_i)$. -/
def sumNodeJointEntropyBits (S : Finset (Fin d)) : ℝ :=
  ∑ i : relayNodes d, if i.val ∈ S then nodeJointEntropyBits P i else 0

/-- Definitional unfolding of `sumNodeJointEntropyBits`. -/
lemma sumNodeJointEntropyBits_def (S : Finset (Fin d)) : sumNodeJointEntropyBits P S =
    ∑ i : relayNodes d, if i.val ∈ S then nodeJointEntropyBits P i else 0 := by rfl

/-- Additivity of `sumNodeJointEntropyBits` over disjoint subsets. -/
theorem sumNodeJointEntropyBits_union_of_disjoint {S T : Finset (Fin d)} (hdisj : Disjoint S T) :
    sumNodeJointEntropyBits P (S ∪ T) =
      sumNodeJointEntropyBits P S + sumNodeJointEntropyBits P T :=
  rateSum_union_of_disjoint (nodeJointEntropyBits P) hdisj

/-- `sumNodeJointEntropyBits` vanishes on the empty subset. -/
@[simp] theorem sumNodeJointEntropyBits_empty : sumNodeJointEntropyBits P ∅ = 0 :=
  rateSum_empty (nodeJointEntropyBits P)

/-- Partition decomposition for `sumNodeJointEntropyBits` along `S \ U` and `S ∩ U`. -/
theorem sumNodeJointEntropyBits_sdiff_add_inter (S U : Finset (Fin d)) :
    sumNodeJointEntropyBits P (S \ U) + sumNodeJointEntropyBits P (S ∩ U) =
      sumNodeJointEntropyBits P S :=
  rateSum_sdiff_add_inter (nodeJointEntropyBits P) S U
end NodeJointEntropy

section StageEntropy
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)] (hd : 3 ≤ d)
  (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
  (B Btilde : ℤ → Finset (Fin d)) (l : ℤ)
/-- Stage conditional entropy functional
$H(X_{B_l}, \hat{Y}_{B_{l-1}} \mid X_{\tilde{B}_l}, \hat{Y}_{\tilde{B}_{l-1}}, Y_{d-1})$ in bits. -/
def stageCondEntropy : ℝ :=
  condEntropyRVBits P (fun ω ↦ (xSubRV (B l) ω, yhatSubRV (B (l - 1)) ω))
    (fun ω ↦ (xSubRV (Btilde l) ω, yhatSubRV (Btilde (l - 1)) ω, yDestRV hd ω))

/-- Definitional unfolding of `stageCondEntropy`. -/
lemma stageCondEntropy_def : stageCondEntropy hd P B Btilde l =
    condEntropyRVBits P (fun ω ↦ (xSubRV (B l) ω, yhatSubRV (B (l - 1)) ω))
      (fun ω ↦ (xSubRV (Btilde l) ω, yhatSubRV (Btilde (l - 1)) ω, yDestRV hd ω)) := by rfl

/-- Nonnegativity of `stageCondEntropy`. -/
theorem stageCondEntropy_nonneg : 0 ≤ stageCondEntropy hd P B Btilde l := by
  rw [stageCondEntropy_def]; exact condEntropyRVBits_nonneg _ _ _
end StageEntropy
end RelayEntropiesAndRates

/-! ### Ordered relay partitions and compress-forward rate regions -/

/-- Ordered partition of `relayNodes d` into `numStages ≥ 1` nonempty pairwise-disjoint relay
subsets covering `relayNodes d`. -/
@[ext]
structure OrderedRelayPartition (d : ℕ) where
  /-- Number of ordered relay stages (`numStages ≥ 1`). -/
  numStages : ℕ
  /-- Positivity of `numStages`. -/
  numStages_pos : 0 < numStages
  /-- Ordered family of relay stage subsets. -/
  parts : Fin numStages → Finset (Fin d)
  /-- Every stage subset is contained in `relayNodes d`. -/
  subset_relay : ∀ r : Fin numStages, parts r ⊆ relayNodes d
  /-- Every stage subset is nonempty. -/
  parts_nonempty : ∀ r : Fin numStages, (parts r).Nonempty
  /-- Distinct stage subsets are pairwise disjoint. -/
  pairwiseDisjoint : ∀ r q : Fin numStages, r ≠ q → Disjoint (parts r) (parts q)
  /-- The union of all stage subsets equals `relayNodes d`. -/
  biUnion_eq : Finset.univ.biUnion parts = relayNodes d

/-- Every `OrderedRelayPartition d` witnesses `3 ≤ d` via its nonempty stage `0`. -/
theorem OrderedRelayPartition.three_le {d : ℕ} (P : OrderedRelayPartition d) : 3 ≤ d := by
  obtain ⟨i, hi⟩ := P.parts_nonempty ⟨0, P.numStages_pos⟩
  have := mem_relayNodes_iff.mp (P.subset_relay _ hi); omega

/-- Single-stage ordered relay partition `(relayNodes d)` for any `3 ≤ d`. -/
def singleOrderedRelayPartition (d : ℕ) (hd : 3 ≤ d := by omega) : OrderedRelayPartition d :=
  { numStages := 1, numStages_pos := zero_lt_one, parts := fun _ ↦ relayNodes d
    subset_relay := fun _ ↦ Finset.Subset.rfl, parts_nonempty := fun _ ↦ relayNodes_nonempty d hd
    pairwiseDisjoint := fun r q hne ↦ False.elim (hne (Subsingleton.elim r q))
    biUnion_eq := by simp }

section OrderedPartitionSets
variable {d : ℕ} (P : OrderedRelayPartition d)
/-- Integer-indexed stage subset of `P`, equal to `∅` outside `0 ≤ l < P.numStages`. -/
def OrderedRelayPartition.partSet (l : ℤ) : Finset (Fin d) :=
  if h : 0 ≤ l ∧ l.toNat < P.numStages then P.parts ⟨l.toNat, h.2⟩ else ∅

/-- Definitional unfolding of `OrderedRelayPartition.partSet`. -/
lemma OrderedRelayPartition.partSet_def (l : ℤ) : P.partSet l =
    if h : 0 ≤ l ∧ l.toNat < P.numStages then P.parts ⟨l.toNat, h.2⟩ else ∅ := by rfl

/-- Evaluating `P.partSet` at `(r.val : ℤ)` recovers `P.parts r`. -/
@[simp] theorem OrderedRelayPartition.partSet_coe (r : Fin P.numStages) :
    P.partSet (r.val : ℤ) = P.parts r := by simp [OrderedRelayPartition.partSet_def, r.isLt]

/-- For `l < 0`, `P.partSet l = ∅`. -/
@[simp] theorem OrderedRelayPartition.partSet_of_neg {l : ℤ} (hl : l < 0) : P.partSet l = ∅ := by
  rw [OrderedRelayPartition.partSet_def]; split_ifs with h <;> [omega; rfl]

/-- For `(P.numStages : ℤ) ≤ l`, `P.partSet l = ∅`. -/
@[simp] theorem OrderedRelayPartition.partSet_of_ge {l : ℤ} (hl : (P.numStages : ℤ) ≤ l) :
    P.partSet l = ∅ := by rw [OrderedRelayPartition.partSet_def]; split_ifs with h <;> [omega; rfl]

/-- Every `P.partSet l` is contained in `relayNodes d`. -/
theorem OrderedRelayPartition.partSet_subset_relay (l : ℤ) : P.partSet l ⊆ relayNodes d := by
  rw [OrderedRelayPartition.partSet_def]
  split_ifs with h <;> [exact P.subset_relay _; exact Finset.empty_subset _]

/-- Active stage subset `S ∩ P.partSet l` at stage index `l : ℤ`. -/
def OrderedRelayPartition.activeSet (S : Finset (Fin d)) (l : ℤ) : Finset (Fin d) :=
  S ∩ P.partSet l

/-- Definitional unfolding of `OrderedRelayPartition.activeSet`. -/
lemma OrderedRelayPartition.activeSet_def (S : Finset (Fin d)) (l : ℤ) :
    P.activeSet S l = S ∩ P.partSet l := by rfl

/-- Prefix union $\bigcup_{q=0}^l P_q$ of stage subsets up to index `l : ℤ`. -/
def OrderedRelayPartition.prefixParts (l : ℤ) : Finset (Fin d) :=
  (Finset.Icc (0 : ℤ) l).biUnion P.partSet

/-- Definitional unfolding of `OrderedRelayPartition.prefixParts`. -/
lemma OrderedRelayPartition.prefixParts_def (l : ℤ) :
    P.prefixParts l = (Finset.Icc (0 : ℤ) l).biUnion P.partSet := by rfl

/-- Conditioning stage subset `P.prefixParts l \ P.activeSet S l` at stage index `l : ℤ`. -/
def OrderedRelayPartition.condSet (S : Finset (Fin d)) (l : ℤ) : Finset (Fin d) :=
  P.prefixParts l \ P.activeSet S l

/-- Definitional unfolding of `OrderedRelayPartition.condSet`. -/
lemma OrderedRelayPartition.condSet_def (S : Finset (Fin d)) (l : ℤ) :
    P.condSet S l = P.prefixParts l \ P.activeSet S l := by rfl
end OrderedPartitionSets

section OrderedPartitionRateRegion
variable {d : ℕ} {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (Yhat i)]
section RateBoundAndSet
variable (Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val)))
  (P : OrderedRelayPartition d)
/-- Compress-forward compression-rate upper bound for ordered relay partition `P` at `S`. -/
def orderedPartitionRateBound (S : Finset (Fin d)) : ℝ :=
  sumNodeJointEntropyBits Q S - ∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
    stageCondEntropy P.three_le Q (P.activeSet S) (P.condSet S) l

/-- Definitional unfolding of `orderedPartitionRateBound`. -/
lemma orderedPartitionRateBound_def (S : Finset (Fin d)) :
    orderedPartitionRateBound Q P S = sumNodeJointEntropyBits Q S -
      ∑ l ∈ Finset.Icc (0 : ℤ) (P.numStages : ℤ),
        stageCondEntropy P.three_le Q (P.activeSet S) (P.condSet S) l := by rfl

/-- Open compression-rate region requiring `rateSum Rhat S < orderedPartitionRateBound Q P S` on
every nonempty `S ⊆ relayNodes d`. -/
def orderedPartitionRateRegion : Set (relayNodes d → ℝ) :=
  {Rhat : relayNodes d → ℝ | ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
    rateSum Rhat S < orderedPartitionRateBound Q P S}
end RateBoundAndSet
/-- Membership characterization for `orderedPartitionRateRegion Q P`. -/
@[simp, grind =] theorem mem_orderedPartitionRateRegion_iff
    {Q : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.val))}
    {P : OrderedRelayPartition d} {Rhat : relayNodes d → ℝ} :
    Rhat ∈ orderedPartitionRateRegion Q P ↔
      ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
        rateSum Rhat S < orderedPartitionRateBound Q P S := by rfl
end OrderedPartitionRateRegion

/-! ### Deterministic-relay mutual-information bridge for trivial compressions -/

section SubsingletonRelayBridge
private lemma pmfCondEntropyReal_disintegrate {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF (α × β)) (p : PMF β) (K : β → PMF α) (hq : ∀ a b, q (a, b) = p b * K b a) :
    pmfCondEntropyReal q = ∑ b : β, (p b).toReal * pmfShannonEntropyReal (K b) := by
  classical
  have hsnd : ∀ b : β, q.map Prod.snd b = p b := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
    trans ∑ a : α, q (a, b)
    · rw [Fintype.sum_eq_single b]; · simp
      intro b' hb'; simp [Ne.symm hb']
    · have hK : ∑ a : α, K b a = 1 := by simpa [tsum_fintype] using (K b).tsum_coe
      simp_rw [hq, ← Finset.mul_sum]; rw [hK, mul_one]
  rw [pmfCondEntropyReal_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmfShannonEntropyReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsnd b, hq a b, ENNReal.toReal_mul]
  set r := (p b).toReal; set u := (K b a).toReal
  by_cases hr : r = 0
  · simp [hr]
  · have hdiv : r / (r * u) = u⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
    rw [hdiv, Real.log_inv, Real.negMulLog]; ring

section EmbedRelay
variable {d : ℕ} (hd : 3 ≤ d) {X : Fin d → Type*} [Unique (X (destNode d hd))]
  (x₀ : X (sourceNode d hd)) (xRelay : ∀ i : relayNodes d, X i.val)
private def embedRelayInput : ∀ i : Fin d, X i := fun i ↦
  if h1 : i = sourceNode d hd then h1 ▸ x₀
  else if hR : i ∈ relayNodes d then xRelay ⟨i, hR⟩
  else (show i = destNode d hd from
    ((eq_source_or_mem_relayNodes_or_eq_dest hd i).resolve_left h1).resolve_left hR) ▸ default

private lemma embedRelayInput_source : embedRelayInput hd x₀ xRelay (sourceNode d hd) = x₀ := by
  simp [embedRelayInput]

private lemma embedRelayInput_relay (i : relayNodes d) :
    embedRelayInput hd x₀ xRelay i.val = xRelay i := by
  simp [embedRelayInput, show i.val ≠ sourceNode d hd from
    fun h ↦ sourceNode_notMem_relayNodes d hd (h ▸ i.property), i.property]

private lemma eq_embedRelayInput_iff (x : ∀ i : Fin d, X i) :
    (x (sourceNode d hd) = x₀ ∧ (fun i : relayNodes d ↦ x i.val) = xRelay) ↔
      x = embedRelayInput hd x₀ xRelay := by
  refine ⟨fun ⟨hx₀, hxR⟩ ↦ funext fun i ↦ ?_, fun h ↦ h ▸ ⟨embedRelayInput_source hd x₀ xRelay,
    funext (embedRelayInput_relay hd x₀ xRelay)⟩⟩
  rcases eq_source_or_mem_relayNodes_or_eq_dest hd i with rfl | hrel | rfl
  · rw [embedRelayInput_source, hx₀]
  · rw [embedRelayInput_relay hd x₀ xRelay ⟨i, hrel⟩, ← hxR]
  · exact Subsingleton.elim _ _
end EmbedRelay

private lemma condMutualInfoRVBits_source_dest_eq_sum {d : ℕ} (hd : 3 ≤ d)
    {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.val))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) :
    condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 (sourceNode d hd)) (yDestRV hd) (xSubRV (relayNodes d)) =
      ∑ xRelay : ∀ i : relayNodes d, X i.val,
        (PMF.pi pX xRelay).toReal * channelMutualInfo pX1 (constRelayChannel hd xRelay W) := by
  classical
  set Q := cfJointPMF hd pX1 pX pYhat W
  let J := channelJointPMF (cfInputPMF hd pX1 pX) W
  have hQxy : Q.map (fun ω ↦ (ω.1, ω.2.1)) = J := cfJointPMF_map_xy hd pX1 pX pYhat W
  let p₀R : PMF (X (sourceNode d hd) × (∀ i : relayNodes d, X i.val)) :=
    pX1.bind fun x₀ ↦ (PMF.pi pX).map fun xR ↦ (x₀, xR)
  have hp₀R : ∀ x₀ xR, p₀R (x₀, xR) = pX1 x₀ * PMF.pi pX xR := fun x₀ xR ↦ by
    simpa [p₀R, channelJointPMF_def] using channelJointPMF_apply pX1 (fun _ ↦ PMF.pi pX) x₀ xR
  let q₂ := Q.map fun ω ↦ (yDestRV hd ω, (ω.1 (sourceNode d hd), xSubRV (relayNodes d) ω))
  have hq₂ : ∀ yd z, q₂ (yd, z) = p₀R z * constRelayChannel hd z.2 W z.1 yd := by
    rintro yd ⟨x₀, xR⟩
    have hmap : q₂ = J.map fun xy ↦
        (xy.2 (destNode d hd), (xy.1 (sourceNode d hd), fun i : relayNodes d ↦ xy.1 i.val)) := by
      rw [← hQxy, PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans ∑ y : ∀ i, Y i, if yd = y (destNode d hd) then J (embedRelayInput hd x₀ xR, y) else 0
    · rw [Fintype.sum_eq_single (embedRelayInput hd x₀ xR)]
      · exact Finset.sum_congr rfl fun y _ ↦ by simp [embedRelayInput_source, embedRelayInput_relay]
      · intro x hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; split_ifs with h
        · obtain ⟨_, hx₀, hxR⟩ := Prod.mk.injEq _ _ _ _ ▸ Prod.mk.inj h
          exact False.elim (hx ((eq_embedRelayInput_iff hd x₀ xR x).mp ⟨hx₀.symm, hxR.symm⟩))
        · rfl
    · rw [hp₀R, constRelayChannel_apply, PMF.map_apply, tsum_fintype]
      change _ = pX1 x₀ * PMF.pi pX xR *
        ∑ y : ∀ i, Y i, if yd = y (destNode d hd) then W (embedRelayInput hd x₀ xR) y else 0
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hyd
      · rw [channelJointPMF_apply, cfInputPMF_apply, embedRelayInput_source, PMF.pi_apply]
        simp_rw [embedRelayInput_relay]
      · simp
  let q₁ := Q.map fun ω ↦ (yDestRV hd ω, xSubRV (relayNodes d) ω)
  have hq₁ : ∀ yd xR,
      q₁ (yd, xR) = PMF.pi pX xR * channelOutputPMF pX1 (constRelayChannel hd xR W) yd := by
    intro yd xR
    have hmap : q₁ = q₂.map fun w ↦ (w.1, w.2.2) := by rw [PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans ∑ x₀ : X (sourceNode d hd), q₂ (yd, (x₀, xR))
    · rw [Fintype.sum_eq_single yd]
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [Fintype.sum_eq_single xR]; · simp
        intro xR' hxR'; simp [Ne.symm hxR']
      · intro y' hy'; simp [Ne.symm hy']
    · rw [channelOutputPMF_apply_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x₀ _ ↦ by rw [hq₂ yd (x₀, xR), hp₀R]; ring
  rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_def,
    condEntropyRVBits_def,
    pmfCondEntropyReal_disintegrate q₁ (PMF.pi pX)
      (fun xR ↦ channelOutputPMF pX1 (constRelayChannel hd xR W)) hq₁,
    pmfCondEntropyReal_disintegrate q₂ p₀R (fun z ↦ constRelayChannel hd z.2 W z.1) hq₂,
    Fintype.sum_prod_type_right]
  have hq₂_sum : (∑ xR : ∀ i : relayNodes d, X i.val, ∑ x₀ : X (sourceNode d hd),
        (p₀R (x₀, xR)).toReal * pmfShannonEntropyReal (constRelayChannel hd xR W x₀)) =
      ∑ xR : ∀ i : relayNodes d, X i.val, (PMF.pi pX xR).toReal *
        ∑ x₀ : X (sourceNode d hd),
          (pX1 x₀).toReal * pmfShannonEntropyReal (constRelayChannel hd xR W x₀) :=
    Finset.sum_congr rfl fun xR _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x₀ _ ↦ by rw [hp₀R, ENNReal.toReal_mul]; ring
  rw [hq₂_sum, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun xR _ ↦ by rw [channelMutualInfo_def]; ring

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (Yhat i)] [∀ i, Subsingleton (Yhat i)] [Unique (X (destNode d hd))]
  (pX1 : PMF (X (sourceNode d hd))) (pX : ∀ i : relayNodes d, PMF (X i.val))
  (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.val × Y i.val) (Yhat i.val))
  (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))

/-- When every compression alphabet `Yhat i` is a `Subsingleton`,
$I(X_0; \hat{Y}_{\mathcal{R}(d)}, Y_{d-1} \mid X_{\mathcal{R}(d)})$ under `cfJointPMF` equals the
convex combination of `channelMutualInfo pX1 (constRelayChannel hd xRelay W)`. -/
theorem condMutualInfoRVBits_subsingleton_yhat_eq_sum_channelMutualInfo :
    condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 (sourceNode d hd))
        (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
        (xSubRV (relayNodes d)) =
      ∑ xRelay : ∀ i : relayNodes d, X i.val,
        (PMF.pi pX xRelay).toReal * channelMutualInfo pX1 (constRelayChannel hd xRelay W) := by
  set Q := cfJointPMF hd pX1 pX pYhat W
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val) :=
    ⟨⟨yhatSubRV (relayNodes d) ω₀⟩, fun a ↦ Subsingleton.elim a _⟩
  let e := Equiv.uniqueProd (Y (destNode d hd))
    (∀ i : {i : relayNodes d // i.val ∈ relayNodes d}, Yhat i.val.val)
  exact (condMutualInfoRVBits_comp_equiv_snd Q e
    (fun ω ↦ ω.1 (sourceNode d hd)) (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
    (xSubRV (relayNodes d))).symm.trans (condMutualInfoRVBits_source_dest_eq_sum hd pX1 pX pYhat W)

/-- **Deterministic-relay mutual-information domination under trivial compressions**: when every
compression alphabet `Yhat i` is a `Subsingleton`, there exists a deterministic relay input tuple
`xRelay : ∀ i : relayNodes d, X i.1` whose induced point-to-point channel
`constRelayChannel hd xRelay W` achieves mutual information at least
$I(X_0; \hat{Y}_{\mathcal{R}(d)}, Y_{d-1} \mid X_{\mathcal{R}(d)})$. -/
theorem exists_constRelay_channelMutualInfo_ge_of_subsingleton_yhat :
    ∃ xRelay : ∀ i : relayNodes d, X i.val,
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (fun ω ↦ ω.1 (sourceNode d hd))
          (fun ω ↦ (yhatSubRV (relayNodes d) ω, yDestRV hd ω))
          (xSubRV (relayNodes d)) ≤
        channelMutualInfo pX1 (constRelayChannel hd xRelay W) := by
  classical
  rw [condMutualInfoRVBits_subsingleton_yhat_eq_sum_channelMutualInfo hd pX1 pX pYhat W]
  set C := ∑ xRelay : ∀ i : relayNodes d, X i.val,
    (PMF.pi pX xRelay).toReal * channelMutualInfo pX1 (constRelayChannel hd xRelay W)
  by_contra! hlt
  have hsum_one : ∑ xRelay : ∀ i : relayNodes d, X i.val, (PMF.pi pX xRelay).toReal = 1 :=
    (PMF.pi pX).sum_toReal_eq_one
  obtain ⟨x₀, _, hx₀⟩ : ∃ x₀ ∈ (Finset.univ : Finset (∀ i : relayNodes d, X i.val)),
      0 < (PMF.pi pX x₀).toReal := by
    by_contra! hall
    have := Finset.sum_eq_zero fun xR hx ↦ le_antisymm (hall xR hx) ENNReal.toReal_nonneg
    linarith
  have hstrict : C < ∑ xRelay : ∀ i : relayNodes d, X i.val, (PMF.pi pX xRelay).toReal * C :=
    Finset.sum_lt_sum
      (fun xRelay _ ↦ mul_le_mul_of_nonneg_left (hlt xRelay).le ENNReal.toReal_nonneg)
      ⟨x₀, Finset.mem_univ x₀, mul_lt_mul_of_pos_left (hlt x₀) hx₀⟩
  rw [← Finset.sum_mul, hsum_one, one_mul] at hstrict
  exact lt_irrefl C hstrict
end SubsingletonRelayBridge

end InformationTheory
end
