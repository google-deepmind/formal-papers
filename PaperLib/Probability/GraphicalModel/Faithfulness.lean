module

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Probability.GraphicalModel.DsepCompleteness
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost-Everywhere Faithfulness of Bayesian Networks

Parameterization of discrete Bayesian networks over finite acyclic directed graphs (`Digraph V`)
via products of open probability simplices: the set of CPT parameter vectors yielding an
unfaithful Bayesian network distribution has Lebesgue measure zero, so almost every CPT
parameterization (both in `ℝ^N` and in the open product of simplices) is faithful (Meek 1995;
Koller–Friedman 2009).

All declarations are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.cptParamIdx`, `ProbabilityTheory.cptOfParam`,
  `ProbabilityTheory.isOpenSimplexProd`, `ProbabilityTheory.isOpen_isOpenSimplexProd`,
  `ProbabilityTheory.nonempty_isOpenSimplexProd`,
  `ProbabilityTheory.volume_isOpenSimplexProd_pos`,
  `ProbabilityTheory.mem_isOpenSimplexProd_imp_isCondProbTableFamily`,
  `ProbabilityTheory.bayesianJointDist_pos_of_mem_isOpenSimplexProd`
- `ProbabilityTheory.IsFaithfulBayesianNetwork`
- `ProbabilityTheory.cptEntryPoly`, `ProbabilityTheory.jointDistPoly`,
  `ProbabilityTheory.cylinderMarginalPoly`, `ProbabilityTheory.condIndepPoly`,
  `ProbabilityTheory.condIndepPoly_ne_zero_of_not_dSeparated`
- `ProbabilityTheory.volume_not_isFaithfulBayesianNetwork_eq_zero`,
  `ProbabilityTheory.ae_isFaithful_cptOfParam`,
  `ProbabilityTheory.exists_isFaithfulBayesianNetwork`

## References

* Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu Ye, Yisen Wang, et al., *Understanding the Role of
  Equivariance in Self-supervised Learning*, arXiv:2411.06508 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Function MeasureTheory Relation
open scoped BigOperators

namespace ProbabilityTheory

section Parameterization

variable {V : Type*} {α : V → Type*}

/-- Index type for the free conditional probability table parameters of a digraph `D`,
omitting one baseline state `a₀ v : α v` for every vertex `v` and parent configuration `u`. -/
@[expose] def cptParamIdx (D : Digraph V) (α : V → Type*) (a₀ : ∀ v, α v) : Type _ :=
  (v : V) × (∀ w : D.inNeighborSet v, α w.val) × {a : α v // a ≠ a₀ v}

/-- Definitional equality for `cptParamIdx`. -/
lemma cptParamIdx_def (D : Digraph V) (α : V → Type*) (a₀ : ∀ v, α v) :
    cptParamIdx D α a₀ =
      ((v : V) × (∀ w : D.inNeighborSet v, α w.val) × {a : α v // a ≠ a₀ v}) := by rfl

/-- `cptParamIdx D α a₀` is finite when `V` and every state space `α v` are finite. -/
instance instFiniteCptParamIdx [Finite V] [∀ v, Finite (α v)]
    {D : Digraph V} {a₀ : ∀ v, α v} : Finite (cptParamIdx D α a₀) := by
  rw [cptParamIdx_def]
  infer_instance

/-- Finite enumeration of `cptParamIdx D α a₀` when `V` and every state space `α v` carry
`Fintype` instances. -/
noncomputable instance instFintypeCptParamIdx [Fintype V] [∀ v, Fintype (α v)]
    {D : Digraph V} {a₀ : ∀ v, α v} : Fintype (cptParamIdx D α a₀) :=
  Fintype.ofFinite _

private lemma sum_ne_add_apply_eq {β : Type*} [Fintype β] (b₀ : β) (f : β → ℝ) :
    (∑' b : {b : β // b ≠ b₀}, f b.val) + f b₀ = ∑ b : β, f b := by
  classical
  let _ : Fintype {b : β // b ≠ b₀} := Fintype.ofFinite _
  rw [tsum_fintype]
  have hpart : (∑ b : {b : β // b ≠ b₀}, f b.val) = ∑ b ∈ Finset.univ.erase b₀, f b := by
    refine Finset.sum_bij (fun b _ ↦ b.val)
      (fun b _ ↦ Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hpart, Finset.sum_erase_add _ _ (Finset.mem_univ b₀)]

/-- Conditional probability table family induced by a parameter vector `θ : cptParamIdx D α a₀ → ℝ`,
setting the baseline state `a₀ v` to one minus the remaining entries. -/
noncomputable def cptOfParam (D : Digraph V) (a₀ : ∀ v, α v)
    (θ : cptParamIdx D α a₀ → ℝ) :
    ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ := fun v u a ↦ by
  classical
  exact if ha : a = a₀ v then 1 - ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩
  else θ ⟨v, u, ⟨a, ha⟩⟩

/-- Definitional equality for `cptOfParam`. -/
lemma cptOfParam_def (D : Digraph V) (a₀ : ∀ v, α v)
    (θ : cptParamIdx D α a₀ → ℝ) :
    cptOfParam D a₀ θ = fun v u a ↦ by
      classical
      exact if ha : a = a₀ v then 1 - ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩
      else θ ⟨v, u, ⟨a, ha⟩⟩ := by rfl

/-- Evaluation of `cptOfParam` at a non-baseline state `a ≠ a₀ v`. -/
@[simp, grind =] lemma cptOfParam_apply_ne (D : Digraph V) (a₀ : ∀ v, α v)
    (θ : cptParamIdx D α a₀ → ℝ) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val)
    {a : α v} (ha : a ≠ a₀ v) :
    cptOfParam D a₀ θ v u a = θ ⟨v, u, ⟨a, ha⟩⟩ := by
  classical
  dsimp only [cptOfParam]
  exact dite_eq_right ha

/-- `tsum` evaluation of `cptOfParam` at the baseline state `a₀ v`. -/
lemma cptOfParam_apply_eq_tsum (D : Digraph V) (a₀ : ∀ v, α v)
    (θ : cptParamIdx D α a₀ → ℝ) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) :
    cptOfParam D a₀ θ v u (a₀ v) =
      1 - ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ := by
  classical
  dsimp only [cptOfParam]
  exact dite_eq_left rfl

/-- Finite-sum evaluation of `cptOfParam` at the baseline state `a₀ v`. -/
@[simp, grind =] lemma cptOfParam_apply_eq [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) (θ : cptParamIdx D α a₀ → ℝ) (v : V)
    (u : ∀ w : D.inNeighborSet v, α w.val) :
    cptOfParam D a₀ θ v u (a₀ v) =
      1 - ∑ b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ := by
  rw [cptOfParam_apply_eq_tsum, tsum_fintype]

/-- Every valid conditional probability table family `K` on `D` is realized as `cptOfParam D a₀ θ`
for a parameter vector `θ`. -/
theorem exists_param_cptOfParam_eq [∀ v, Fintype (α v)] (D : Digraph V) (a₀ : ∀ v, α v)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) :
    ∃ θ : cptParamIdx D α a₀ → ℝ, cptOfParam D a₀ θ = K := by
  refine ⟨fun idx ↦ K idx.1 idx.2.1 idx.2.2.val, funext fun v ↦ funext fun u ↦ funext fun a ↦ ?_⟩
  by_cases ha : a = a₀ v
  · subst ha
    rw [cptOfParam_apply_eq_tsum]
    have hsum := sum_ne_add_apply_eq (a₀ v) (K v u)
    rw [hK.sum_eq_one v u] at hsum
    linarith
  · exact cptOfParam_apply_ne D a₀ _ v u ha

/-- Open product of standard simplices in the CPT parameter space `cptParamIdx D α a₀ → ℝ`:
every free parameter is strictly positive and every parent-conditioned row sum of free
parameters is strictly less than `1`. -/
def isOpenSimplexProd (D : Digraph V) (a₀ : ∀ v, α v) :
    Set (cptParamIdx D α a₀ → ℝ) :=
  {θ | (∀ idx, 0 < θ idx) ∧
    ∀ v (u : ∀ w : D.inNeighborSet v, α w.val),
      ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ < 1}

/-- Definitional equality for `isOpenSimplexProd`. -/
lemma isOpenSimplexProd_def (D : Digraph V) (a₀ : ∀ v, α v) :
    isOpenSimplexProd D a₀ =
      {θ | (∀ idx, 0 < θ idx) ∧
        ∀ v (u : ∀ w : D.inNeighborSet v, α w.val),
          ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ < 1} := by rfl

/-- Membership characterization of `isOpenSimplexProd` using finite sums. -/
lemma mem_isOpenSimplexProd_iff [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {D : Digraph V} {a₀ : ∀ v, α v} {θ : cptParamIdx D α a₀ → ℝ} :
    θ ∈ isOpenSimplexProd D a₀ ↔
      (∀ idx, 0 < θ idx) ∧
      ∀ v (u : ∀ w : D.inNeighborSet v, α w.val),
        ∑ b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ < 1 := by
  simp only [isOpenSimplexProd, Set.mem_ofPred_eq, tsum_fintype]

/-- Membership characterization of `isOpenSimplexProd` using `tsum`. -/
lemma mem_isOpenSimplexProd_iff_tsum
    {D : Digraph V} {a₀ : ∀ v, α v} {θ : cptParamIdx D α a₀ → ℝ} :
    θ ∈ isOpenSimplexProd D a₀ ↔
      (∀ idx, 0 < θ idx) ∧
      ∀ v (u : ∀ w : D.inNeighborSet v, α w.val),
        ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ < 1 := by rfl

/-- `isOpenSimplexProd D a₀` is open in the product topology on `cptParamIdx D α a₀ → ℝ`. -/
theorem isOpen_isOpenSimplexProd [Finite V] [∀ v, Finite (α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) :
    IsOpen (isOpenSimplexProd D a₀) := by
  classical
  have h1 : IsOpen {θ : cptParamIdx D α a₀ → ℝ | ∀ idx, 0 < θ idx} := by
    rw [show {θ : cptParamIdx D α a₀ → ℝ | ∀ idx, 0 < θ idx} =
        ⋂ idx : cptParamIdx D α a₀, {θ | 0 < θ idx} by ext; simp]
    exact isOpen_iInter_of_finite fun idx ↦ isOpen_lt continuous_const (continuous_apply idx)
  have h2 : IsOpen {θ : cptParamIdx D α a₀ → ℝ |
      ∀ v (u : ∀ w : D.inNeighborSet v, α w.val),
        ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ < 1} := by
    rw [show {θ : cptParamIdx D α a₀ → ℝ |
        ∀ v (u : ∀ w : D.inNeighborSet v, α w.val),
          ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ < 1} =
        ⋂ p : (v : V) × (∀ w : D.inNeighborSet v, α w.val),
          {θ | ∑' b : {b : α p.1 // b ≠ a₀ p.1}, θ ⟨p.1, p.2, b⟩ < 1} by
      ext; simp [Sigma.forall]]
    refine isOpen_iInter_of_finite fun p ↦ ?_
    let _ : Fintype {b : α p.1 // b ≠ a₀ p.1} := Fintype.ofFinite _
    simp_rw [tsum_fintype]
    exact isOpen_lt (by fun_prop : Continuous fun θ : cptParamIdx D α a₀ → ℝ ↦
      ∑ b : {b : α p.1 // b ≠ a₀ p.1}, θ ⟨p.1, p.2, b⟩) continuous_const
  exact h1.inter h2

/-- `isOpenSimplexProd D a₀` is nonempty, witnessed by the uniform parameter
`1 / Nat.card (α idx.1)`. -/
theorem nonempty_isOpenSimplexProd [∀ v, Finite (α v)] (D : Digraph V) (a₀ : ∀ v, α v) :
    (isOpenSimplexProd D a₀).Nonempty := by
  classical
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite _
  refine ⟨fun idx ↦ (1 : ℝ) / Fintype.card (α idx.1), fun idx ↦ ?_, fun v u ↦ ?_⟩
  · have : Nonempty (α idx.1) := ⟨a₀ idx.1⟩
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · rw [tsum_fintype]
    have eSub : {b : α v // b ≠ a₀ v} ≃ {b : α v // b ∈ Finset.univ.erase (a₀ v)} :=
      ⟨fun b ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩⟩,
       fun b ↦ ⟨b.val, (Finset.mem_erase.mp b.property).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard : Fintype.card {b : α v // b ≠ a₀ v} + 1 = Fintype.card (α v) := by
      rw [Fintype.card_congr eSub, Fintype.card_coe,
        Finset.card_erase_add_one (Finset.mem_univ (a₀ v)), Finset.card_univ]
    have hpos : (0 : ℝ) < Fintype.card (α v) := by
      have : Nonempty (α v) := ⟨a₀ v⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (∑ _b : {b : α v // b ≠ a₀ v}, (1 : ℝ) / Fintype.card (α v)) =
        (Fintype.card {b : α v // b ≠ a₀ v} : ℝ) * ((1 : ℝ) / Fintype.card (α v)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only
    rw [hsum, mul_one_div, div_lt_one hpos]
    exact_mod_cast (by omega : Fintype.card {b : α v // b ≠ a₀ v} < Fintype.card (α v))

/-- `isOpenSimplexProd D a₀` has strictly positive Lebesgue volume. -/
theorem volume_isOpenSimplexProd_pos [Fintype V] [∀ v, Fintype (α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) :
    0 < volume (isOpenSimplexProd D a₀) :=
  (isOpen_isOpenSimplexProd D a₀).measure_pos volume (nonempty_isOpenSimplexProd D a₀)

/-- Every parameter vector `θ ∈ isOpenSimplexProd D a₀` defines a strictly positive valid CPT
family `cptOfParam D a₀ θ` on `D`. -/
theorem mem_isOpenSimplexProd_imp_isCondProbTableFamily [∀ v, Fintype (α v)]
    {D : Digraph V} {a₀ : ∀ v, α v} {θ : cptParamIdx D α a₀ → ℝ}
    (hθ : θ ∈ isOpenSimplexProd D a₀) :
    IsCondProbTableFamily D (cptOfParam D a₀ θ) := by
  intro v u
  rw [isProbDist_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases ha : a = a₀ v
    · subst ha
      rw [cptOfParam_apply_eq_tsum]
      linarith [hθ.2 v u]
    · rw [cptOfParam_apply_ne D a₀ θ v u ha]
      exact (hθ.1 ⟨v, u, ⟨a, ha⟩⟩).le
  · rw [← sum_ne_add_apply_eq (a₀ v) (cptOfParam D a₀ θ v u), cptOfParam_apply_eq_tsum]
    have hcongr : (∑' b : {b : α v // b ≠ a₀ v}, cptOfParam D a₀ θ v u b.val) =
        ∑' b : {b : α v // b ≠ a₀ v}, θ ⟨v, u, b⟩ :=
      tsum_congr fun b ↦ cptOfParam_apply_ne D a₀ θ v u b.property
    rw [hcongr]
    ring

/-- Every entry of `cptOfParam D a₀ θ` is strictly positive when `θ ∈ isOpenSimplexProd D a₀`. -/
theorem cptOfParam_pos_of_mem_isOpenSimplexProd
    {D : Digraph V} {a₀ : ∀ v, α v} {θ : cptParamIdx D α a₀ → ℝ}
    (hθ : θ ∈ isOpenSimplexProd D a₀) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) (a : α v) :
    0 < cptOfParam D a₀ θ v u a := by
  by_cases ha : a = a₀ v
  · subst ha
    rw [cptOfParam_apply_eq_tsum]
    exact sub_pos.mpr (hθ.2 v u)
  · rw [cptOfParam_apply_ne D a₀ θ v u ha]
    exact hθ.1 ⟨v, u, ⟨a, ha⟩⟩

/-- For `θ ∈ isOpenSimplexProd D a₀`, the induced Bayesian joint distribution is strictly positive
at every configuration `x`. -/
theorem bayesianJointDist_pos_of_mem_isOpenSimplexProd [Fintype V]
    {D : Digraph V} {a₀ : ∀ v, α v} {θ : cptParamIdx D α a₀ → ℝ}
    (hθ : θ ∈ isOpenSimplexProd D a₀) (x : ∀ v, α v) :
    0 < bayesianJointDist D (cptOfParam D a₀ θ) x :=
  Finset.prod_pos fun v _ ↦ cptOfParam_pos_of_mem_isOpenSimplexProd hθ v _ (x v)

/-- A probability distribution `p` on `∀ v, α v` is *faithful* to a digraph `D` if for all
pairwise disjoint `A, B, C : Set V`, conditional independence `configCondIndep hp A B C` holds
if and only if `D.DSeparated A B C`. -/
def IsFaithfulBayesianNetwork [Fintype (∀ v, α v)]
    (D : Digraph V) (p : (∀ v, α v) → ℝ) (hp : IsProbDist p) : Prop :=
  ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
    (configCondIndep hp A B C ↔ D.DSeparated A B C)

/-- Definitional equality for `IsFaithfulBayesianNetwork`. -/
lemma isFaithfulBayesianNetwork_def [Fintype (∀ v, α v)]
    (D : Digraph V) (p : (∀ v, α v) → ℝ) (hp : IsProbDist p) :
    IsFaithfulBayesianNetwork D p hp =
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
        (configCondIndep hp A B C ↔ D.DSeparated A B C)) := by rfl

/-- Characterization of `IsFaithfulBayesianNetwork` via equivalence of conditional independence
and d-separation on all pairwise disjoint triples. -/
theorem isFaithfulBayesianNetwork_iff
    [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ} {hp : IsProbDist p} :
    IsFaithfulBayesianNetwork D p hp ↔
      ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
        (configCondIndep hp A B C ↔ D.DSeparated A B C) := by rfl

/-- A faithful Bayesian network distribution satisfies `IsDirectedGlobalMarkov`. -/
theorem IsFaithfulBayesianNetwork.isDirectedGlobalMarkov
    [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ} {hp : IsProbDist p}
    (hf : IsFaithfulBayesianNetwork D p hp) :
    IsDirectedGlobalMarkov D (configCondIndep hp) :=
  fun _ _ _ hAB hAC hBC hsep ↦ (hf hAB hAC hBC).mpr hsep

end Parameterization

section AlmostEverywhereFaithfulness

variable {V : Type*} {α : V → Type*}

/-- Multivariate polynomial over `cptParamIdx D α a₀` representing the `(v, u, a)` entry of
`cptOfParam D a₀ θ`. -/
noncomputable def cptEntryPoly [∀ v, Fintype (α v)] (D : Digraph V) (a₀ : ∀ v, α v)
    (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) (a : α v) :
    MvPolynomial (cptParamIdx D α a₀) ℝ := by
  classical
  exact if ha : a = a₀ v then
    1 - ∑ b : {b : α v // b ≠ a₀ v}, MvPolynomial.X ⟨v, u, b⟩
  else MvPolynomial.X ⟨v, u, ⟨a, ha⟩⟩

/-- Definitional equality for `cptEntryPoly`. -/
lemma cptEntryPoly_def [∀ v, Fintype (α v)] (D : Digraph V) (a₀ : ∀ v, α v)
    (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) (a : α v) :
    cptEntryPoly D a₀ v u a = by
      classical
      exact if ha : a = a₀ v then
        1 - ∑ b : {b : α v // b ≠ a₀ v}, MvPolynomial.X ⟨v, u, b⟩
      else MvPolynomial.X ⟨v, u, ⟨a, ha⟩⟩ := by rfl

/-- Evaluating `cptEntryPoly D a₀ v u a` at `θ` recovers `cptOfParam D a₀ θ v u a`. -/
@[simp, grind =] lemma cptEntryPoly_eval [∀ v, Fintype (α v)] (D : Digraph V) (a₀ : ∀ v, α v)
    (θ : cptParamIdx D α a₀ → ℝ) (v : V) (u : ∀ w : D.inNeighborSet v, α w.val) (a : α v) :
    MvPolynomial.eval θ (cptEntryPoly D a₀ v u a) = cptOfParam D a₀ θ v u a := by
  classical
  by_cases ha : a = a₀ v
  · subst ha
    dsimp only [cptEntryPoly]
    rw [dite_eq_left rfl, map_sub, map_one, map_sum, cptOfParam_apply_eq_tsum, tsum_fintype]
    exact congrArg ((1 : ℝ) - ·) (Finset.sum_congr rfl fun b _ ↦ MvPolynomial.eval_X _)
  · dsimp only [cptEntryPoly]
    rw [dite_eq_right ha, cptOfParam_apply_ne D a₀ θ v u ha]
    exact MvPolynomial.eval_X _

/-- Multivariate polynomial representing `bayesianJointDist D (cptOfParam D a₀ θ) x`. -/
noncomputable def jointDistPoly [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (a₀ : ∀ v, α v) (x : ∀ v, α v) : MvPolynomial (cptParamIdx D α a₀) ℝ :=
  ∏ v : V, cptEntryPoly D a₀ v (fun w ↦ x w.val) (x v)

/-- Definitional equality for `jointDistPoly`. -/
lemma jointDistPoly_def [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (a₀ : ∀ v, α v) (x : ∀ v, α v) :
    jointDistPoly D a₀ x = ∏ v : V, cptEntryPoly D a₀ v (fun w ↦ x w.val) (x v) := by rfl

/-- Evaluating `jointDistPoly D a₀ x` at `θ` recovers
`bayesianJointDist D (cptOfParam D a₀ θ) x`. -/
@[simp, grind =] lemma jointDistPoly_eval [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (a₀ : ∀ v, α v) (θ : cptParamIdx D α a₀ → ℝ) (x : ∀ v, α v) :
    MvPolynomial.eval θ (jointDistPoly D a₀ x) =
      bayesianJointDist D (cptOfParam D a₀ θ) x := by
  rw [jointDistPoly_def, map_prod, bayesianJointDist_def]
  simp [cptEntryPoly_eval]

/-- Multivariate polynomial representing
`cylinderMarginal (bayesianJointDist D (cptOfParam D a₀ θ)) S x`. -/
noncomputable def cylinderMarginalPoly [Fintype V] [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) (S : Set V) (x : ∀ v, α v) :
    MvPolynomial (cptParamIdx D α a₀) ℝ := by
  classical
  exact ∑ y : ∀ v, α v, if ∀ v ∈ S, y v = x v then jointDistPoly D a₀ y else 0

/-- Definitional equality for `cylinderMarginalPoly`. -/
lemma cylinderMarginalPoly_def [Fintype V] [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) (S : Set V) (x : ∀ v, α v) :
    cylinderMarginalPoly D a₀ S x = by
      classical
      exact ∑ y : ∀ v, α v, if ∀ v ∈ S, y v = x v then jointDistPoly D a₀ y else 0 := by rfl

/-- Evaluating `cylinderMarginalPoly D a₀ S x` at `θ` recovers the cylinder marginal
probability. -/
@[simp, grind =] lemma cylinderMarginalPoly_eval [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (D : Digraph V) (a₀ : ∀ v, α v) (θ : cptParamIdx D α a₀ → ℝ)
    (S : Set V) (x : ∀ v, α v) :
    MvPolynomial.eval θ (cylinderMarginalPoly D a₀ S x) =
      cylinderMarginal (bayesianJointDist D (cptOfParam D a₀ θ)) S x := by
  classical
  rw [cylinderMarginalPoly_def, map_sum, cylinderMarginal_eq_sum]
  refine Finset.sum_congr
    (congrArg (fun i : Fintype (∀ v, α v) ↦ @Finset.univ _ i) (Subsingleton.elim _ _))
    fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ S, y v = x v
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hy).elim, jointDistPoly_eval]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hy h).elim, map_zero]

/-- Polynomial discrepancy measuring failure of conditional independence of `A` and `B` given
`C` at configuration `x` under `cptOfParam D a₀ θ`. -/
noncomputable def condIndepPoly [Fintype V] [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) (A B C : Set V) (x : ∀ v, α v) :
    MvPolynomial (cptParamIdx D α a₀) ℝ :=
  cylinderMarginalPoly D a₀ (A ∪ B ∪ C) x * cylinderMarginalPoly D a₀ C x -
    cylinderMarginalPoly D a₀ (A ∪ C) x * cylinderMarginalPoly D a₀ (B ∪ C) x

/-- Definitional equality for `condIndepPoly`. -/
lemma condIndepPoly_def [Fintype V] [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (D : Digraph V) (a₀ : ∀ v, α v) (A B C : Set V) (x : ∀ v, α v) :
    condIndepPoly D a₀ A B C x =
      cylinderMarginalPoly D a₀ (A ∪ B ∪ C) x * cylinderMarginalPoly D a₀ C x -
        cylinderMarginalPoly D a₀ (A ∪ C) x * cylinderMarginalPoly D a₀ (B ∪ C) x := by rfl

/-- Vanishing of `condIndepPoly D a₀ A B C x` at `θ` is equivalent to the conditional
independence product identity at configuration `x`. -/
@[simp, grind =] lemma condIndepPoly_eval_eq_zero_iff [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (D : Digraph V) (a₀ : ∀ v, α v) (θ : cptParamIdx D α a₀ → ℝ)
    (A B C : Set V) (x : ∀ v, α v) :
    MvPolynomial.eval θ (condIndepPoly D a₀ A B C x) = 0 ↔
      cylinderMarginal (bayesianJointDist D (cptOfParam D a₀ θ)) (A ∪ B ∪ C) x *
          cylinderMarginal (bayesianJointDist D (cptOfParam D a₀ θ)) C x =
        cylinderMarginal (bayesianJointDist D (cptOfParam D a₀ θ)) (A ∪ C) x *
          cylinderMarginal (bayesianJointDist D (cptOfParam D a₀ θ)) (B ∪ C) x := by
  rw [condIndepPoly_def, map_sub, map_mul, map_mul,
    cylinderMarginalPoly_eval, cylinderMarginalPoly_eval,
    cylinderMarginalPoly_eval, cylinderMarginalPoly_eval, sub_eq_zero]

/-- Whenever `A`, `B`, `C` are pairwise disjoint and not d-separated in an acyclic digraph `D`
whose coordinate spaces have cardinality at least `2`, there exists a configuration `x₀` such
that `condIndepPoly D a₀ A B C x₀` is a nonzero polynomial. -/
theorem condIndepPoly_ne_zero_of_not_dSeparated [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (hcard : ∀ v, 2 ≤ Fintype.card (α v))
    {D : Digraph V} (hD : D.IsAcyclic) (a₀ : ∀ v, α v) {A B C : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hnot : ¬ D.DSeparated A B C) :
    ∃ x₀ : ∀ v, α v, condIndepPoly D a₀ A B C x₀ ≠ 0 := by
  have hex_ab : ∃ a ∈ A, ∃ b ∈ B, ¬ D.DSeparated {a} {b} C := by
    by_contra! hall
    exact hnot (Digraph.dSeparated_iff.mpr fun a ha b hb p hp ↦
      hall a ha b hb (Set.mem_singleton a) (Set.mem_singleton b) p hp)
  obtain ⟨a, haA, b, hbB, hnot_ab⟩ := hex_ab
  have hab : a ≠ b := fun heq ↦ Set.disjoint_left.mp hAB haA (heq ▸ hbB)
  have haC : a ∉ C := Set.disjoint_left.mp hAC haA
  have hbC : b ∉ C := Set.disjoint_left.mp hBC hbB
  obtain ⟨K, hK, hnot_ci⟩ :=
    exists_isCondProbTableFamily_not_configCondIndep_of_not_dSeparated
      hcard hD hab haC hbC hnot_ab
  let _ : ∀ v, Nonempty (α v) :=
    fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v))
  let hpK := @isProbDist_bayesianJointDist _ _ _ _ _ _ _ _ hD hK
  have hnot_ABC : ¬ configCondIndep hpK A B C := fun hci ↦
    hnot_ci ((isSemiGraphoid_configCondIndep hpK).mono
      (Set.singleton_subset_iff.mpr haA) (Set.singleton_subset_iff.mpr hbB) hci)
  obtain ⟨θ, rfl⟩ := exists_param_cptOfParam_eq D a₀ hK
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint hpK hAB] at hnot_ABC
  push Not at hnot_ABC
  obtain ⟨x₀, hx₀⟩ := hnot_ABC
  refine ⟨x₀, fun hpoly ↦ hx₀ ?_⟩
  have hev : MvPolynomial.eval θ (condIndepPoly D a₀ A B C x₀) = 0 := by
    rw [hpoly, map_zero]
  exact (condIndepPoly_eval_eq_zero_iff D a₀ θ A B C x₀).mp hev

/-- **Lebesgue nullity of unfaithful Bayesian network parameterizations**: for any finite acyclic
digraph `D` and finite coordinate spaces of cardinality at least `2`, the set of valid CPT
parameter vectors `θ : cptParamIdx D α a₀ → ℝ` whose Bayesian joint distribution fails to be
faithful to `D` has Lebesgue measure zero. -/
theorem volume_not_isFaithfulBayesianNetwork_eq_zero [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (hcard : ∀ v, 2 ≤ Fintype.card (α v))
    {D : Digraph V} (hD : D.IsAcyclic) (a₀ : ∀ v, α v) :
    volume {θ : cptParamIdx D α a₀ → ℝ |
      ∃ (hK : IsCondProbTableFamily D (cptOfParam D a₀ θ)),
        ¬ IsFaithfulBayesianNetwork D (bayesianJointDist D (cptOfParam D a₀ θ))
          (@isProbDist_bayesianJointDist _ _ _ _
            (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
            _ _ _ hD hK)} = 0 := by
  classical
  let _ : ∀ v, Nonempty (α v) :=
    fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v))
  let badTriples : Finset (Set V × Set V × Set V) :=
    Finset.univ.filter fun t ↦
      Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧
        ¬ D.DSeparated t.1 t.2.1 t.2.2
  have hsub : {θ : cptParamIdx D α a₀ → ℝ |
      ∃ (hK : IsCondProbTableFamily D (cptOfParam D a₀ θ)),
        ¬ IsFaithfulBayesianNetwork D (bayesianJointDist D (cptOfParam D a₀ θ))
          (@isProbDist_bayesianJointDist _ _ _ _
            (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
            _ _ _ hD hK)} ⊆
      ⋃ t ∈ badTriples,
        {θ : cptParamIdx D α a₀ → ℝ |
          ∀ x : ∀ v, α v, MvPolynomial.eval θ (condIndepPoly D a₀ t.1 t.2.1 t.2.2 x) = 0} := by
    rintro θ ⟨hK, hnf⟩
    let hp := @isProbDist_bayesianJointDist _ _ _ _
      (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
      _ _ _ hD hK
    rw [isFaithfulBayesianNetwork_iff] at hnf
    push Not at hnf
    obtain ⟨A, B, C, hAB, hAC, hBC, hnot_iff⟩ := hnf
    have hfac : HasBayesianFactorization D (bayesianJointDist D (cptOfParam D a₀ θ)) :=
      hasBayesianFactorization_iff.mpr ⟨cptOfParam D a₀ θ, hK, rfl⟩
    have hmarkov : D.DSeparated A B C → configCondIndep hp A B C :=
      fun hsep ↦ hfac.isDirectedGlobalMarkov hp hD hAB hAC hBC hsep
    rcases hnot_iff with ⟨hci, hnot_sep⟩ | ⟨hnot_ci, hsep⟩
    · rw [Set.mem_iUnion]
      refine ⟨(A, B, C), ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hAC, hBC, hnot_sep⟩, fun x ↦ ?_⟩
      rw [condIndepPoly_eval_eq_zero_iff]
      exact (configCondIndep_iff_cylinderMarginal_of_disjoint hp hAB).mp hci x
    · exact (hnot_ci (hmarkov hsep)).elim
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun t ↦ measure_iUnion_null fun ht ↦ ?_
  have ht' := Finset.mem_filter.mp ht
  obtain ⟨x₀, hx₀⟩ := condIndepPoly_ne_zero_of_not_dSeparated hcard hD a₀
    ht'.2.1 ht'.2.2.1 ht'.2.2.2.1 ht'.2.2.2.2
  have hsub_x₀ : {θ : cptParamIdx D α a₀ → ℝ |
      ∀ x : ∀ v, α v, MvPolynomial.eval θ (condIndepPoly D a₀ t.1 t.2.1 t.2.2 x) = 0} ⊆
      {θ : cptParamIdx D α a₀ → ℝ |
        MvPolynomial.eval θ (condIndepPoly D a₀ t.1 t.2.1 t.2.2 x₀) = 0} :=
    fun _ hθ ↦ hθ x₀
  exact measure_mono_null hsub_x₀
    (MvPolynomial.volume_setOfPred_eval_eq_zero (condIndepPoly D a₀ t.1 t.2.1 t.2.2 x₀) hx₀)

/-- **Almost-everywhere faithfulness on the open CPT simplex**: for any finite acyclic digraph `D`,
finite coordinate spaces of cardinality at least `2`, and baseline configuration `a₀`, almost every
parameter vector `θ ∈ isOpenSimplexProd D a₀` with respect to Lebesgue measure induces a faithful
Bayesian network distribution. -/
theorem ae_isFaithful_cptOfParam [Fintype V] [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) {D : Digraph V} (hD : D.IsAcyclic)
    (a₀ : ∀ v, α v) :
    ∀ᵐ θ ∂volume.restrict (isOpenSimplexProd D a₀),
      ∀ (hK : IsCondProbTableFamily D (cptOfParam D a₀ θ)),
        IsFaithfulBayesianNetwork D (bayesianJointDist D (cptOfParam D a₀ θ))
          (@isProbDist_bayesianJointDist _ _ _ _
            (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
            _ _ _ hD hK) := by
  rw [ae_iff]
  have hnull := volume_not_isFaithfulBayesianNetwork_eq_zero hcard hD a₀
  have hle : (volume.restrict (isOpenSimplexProd D a₀))
      {θ | ¬ ∀ (hK : IsCondProbTableFamily D (cptOfParam D a₀ θ)),
        IsFaithfulBayesianNetwork D (bayesianJointDist D (cptOfParam D a₀ θ))
          (@isProbDist_bayesianJointDist _ _ _ _
            (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
            _ _ _ hD hK)} ≤
      volume {θ : cptParamIdx D α a₀ → ℝ |
        ∃ (hK : IsCondProbTableFamily D (cptOfParam D a₀ θ)),
          ¬ IsFaithfulBayesianNetwork D (bayesianJointDist D (cptOfParam D a₀ θ))
            (@isProbDist_bayesianJointDist _ _ _ _
              (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
              _ _ _ hD hK)} := by
    refine (Measure.restrict_apply_le _ _).trans (measure_mono fun θ hθ ↦ ?_)
    simp only [Set.mem_ofPred_eq, not_forall] at hθ ⊢
    exact hθ
  exact le_antisymm (hle.trans (le_of_eq hnull)) bot_le

/-- **Existence of strictly positive faithful Bayesian networks**: for any finite acyclic
digraph `D` and finite coordinate spaces of cardinality at least `2`, there exists a strictly
positive conditional probability table family `K` on `D` whose Bayesian joint distribution is
faithful to `D`. -/
theorem exists_isFaithfulBayesianNetwork [Fintype V] [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (hcard : ∀ v, 2 ≤ Fintype.card (α v))
    {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
      (hK : IsCondProbTableFamily D K),
      (∀ v u a, 0 < K v u a) ∧
      IsFaithfulBayesianNetwork D (bayesianJointDist D K)
        (@isProbDist_bayesianJointDist _ _ _ _
          (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
          _ _ _ hD hK) := by
  let _ : ∀ v, Nonempty (α v) :=
    fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v))
  let a₀ : ∀ v, α v := fun v ↦ Classical.arbitrary (α v)
  let N := {θ : cptParamIdx D α a₀ → ℝ |
    ∃ (hK : IsCondProbTableFamily D (cptOfParam D a₀ θ)),
      ¬ IsFaithfulBayesianNetwork D (bayesianJointDist D (cptOfParam D a₀ θ))
        (@isProbDist_bayesianJointDist _ _ _ _
          (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
          _ _ _ hD hK)}
  have hdiff_pos : 0 < volume (isOpenSimplexProd D a₀ \ N) := by
    rw [MeasureTheory.measure_sdiff_null (volume_not_isFaithfulBayesianNetwork_eq_zero hcard hD a₀)]
    exact volume_isOpenSimplexProd_pos D a₀
  have hne : (isOpenSimplexProd D a₀ \ N).Nonempty :=
    nonempty_of_measure_ne_zero hdiff_pos.ne'
  obtain ⟨θ, hθ_simplex, hθ_notN⟩ := hne
  have hK := mem_isOpenSimplexProd_imp_isCondProbTableFamily hθ_simplex
  refine ⟨cptOfParam D a₀ θ, hK, cptOfParam_pos_of_mem_isOpenSimplexProd hθ_simplex, ?_⟩
  by_contra hnf
  exact hθ_notN ⟨hK, hnf⟩

end AlmostEverywhereFaithfulness

end ProbabilityTheory
