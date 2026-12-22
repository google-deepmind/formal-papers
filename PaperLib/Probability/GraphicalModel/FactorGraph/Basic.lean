module

public import PaperLib.Probability.GraphicalModel.HammersleyClifford
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.ZMod.Defs

/-!
# Factor Graphs, Gibbs Factorizations, Tanh Belief Propagation, and Girth Characterization

Bipartite factor graphs `ProbabilityTheory.FactorGraph`, primal interaction and bipartite Levi
graphs, factor-product Gibbs distributions and their Hammersley–Clifford global Markov bridge,
binary parity-check factor graphs, exact equivalence of binary sum-product message passing with
the hyperbolic-tangent belief propagation equations, $C_4$-freeness / girth $\ge 6$
characterizations, and concrete finite factor graph witnesses.

## Main declarations

- `ProbabilityTheory.FactorGraph`, `ProbabilityTheory.FactorGraph.primalGraph`,
  `ProbabilityTheory.FactorGraph.leviGraph`, `ProbabilityTheory.FactorGraph.isClique_factorNbrs`,
  `ProbabilityTheory.FactorGraph.leviGraph_isBipartite`,
  `ProbabilityTheory.FactorGraph.sum_card_varNbrs_eq_sum_card_factorNbrs`.
- `ProbabilityTheory.factorPartition`, `ProbabilityTheory.factorPartition_eq_sum_exp`,
  `ProbabilityTheory.factorGibbs`, `ProbabilityTheory.isProbDist_factorGibbs`,
  `ProbabilityTheory.hasPosCliqueFactorization_factorGibbs`,
  `ProbabilityTheory.isGlobalMarkov_factorGibbs`.
- `ProbabilityTheory.parityFactor`, `ProbabilityTheory.tanhCoupling`,
  `ProbabilityTheory.tanhFactorToVar`, `ProbabilityTheory.tanhVarToFactor`,
  `ProbabilityTheory.sumProductFactorToVar`, `ProbabilityTheory.sumProductFactorToVar_diff_div_sum`,
  `ProbabilityTheory.sumProductVarToFactor`,
  `ProbabilityTheory.prod_add_sub_div_add_eq_tanhVarToFactor`,
  `ProbabilityTheory.sumProductVarToFactor_diff_div_sum`.
- `ProbabilityTheory.FactorGraph.c4Free_tfae`,
  `ProbabilityTheory.FactorGraph.leviGraph_egirth_ge_six_iff_card_inter_le_one`,
  `ProbabilityTheory.FactorGraph.not_exists_fourCycle_leviGraph_iff`.
- Nontrivial concrete witnesses (`ProbabilityTheory.treeParityFactorGraph`,
  `ProbabilityTheory.cycleParityFactorGraph`, `ProbabilityTheory.unaryCheckFactorGraph`,
  `ProbabilityTheory.fourCycleFactorGraph`).

## References

* Ragavi Krishnamoorthy, Florian Gerhardt, Johannes Knaute, Thomas Klir, Stefan Raimund Maschek,
  et al., *Certified decoding of quantum LDPC codes*, arXiv:2608.25545 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Factor Graphs, Primal Graphs, and Levi Graphs -/

section FactorGraphCore

variable {V F : Type*}

/-- A bipartite factor graph on variable nodes `V` and factor nodes `F`, specified by symmetric
variable and factor neighborhood finsets. -/
@[ext]
structure FactorGraph (V F : Type*) where
  /-- Factors incident to a variable node `v : V`. -/
  varNbrs : V → Finset F
  /-- Variables incident to a factor node `a : F`. -/
  factorNbrs : F → Finset V
  /-- Incidence symmetry between variable neighborhoods and factor neighborhoods. -/
  mem_varNbrs_iff : ∀ v a, a ∈ varNbrs v ↔ v ∈ factorNbrs a

attribute [simp, grind =] FactorGraph.mem_varNbrs_iff

namespace FactorGraph

/-- Symmetry characterization of `v ∈ G.factorNbrs a` in terms of `G.varNbrs`. -/
lemma mem_factorNbrs_iff (G : FactorGraph V F) (v : V) (a : F) :
    v ∈ G.factorNbrs a ↔ a ∈ G.varNbrs v :=
  (G.mem_varNbrs_iff v a).symm

/-- Extensionality for `FactorGraph` via factor neighborhoods alone. -/
lemma ext_factorNbrs {G₁ G₂ : FactorGraph V F} (h : G₁.factorNbrs = G₂.factorNbrs) :
    G₁ = G₂ := by
  ext v a
  · rw [G₁.mem_varNbrs_iff, G₂.mem_varNbrs_iff, h]
  · rw [h]

/-- Extensionality for `FactorGraph` via variable neighborhoods alone. -/
lemma ext_varNbrs {G₁ G₂ : FactorGraph V F} (h : G₁.varNbrs = G₂.varNbrs) :
    G₁ = G₂ := by
  ext a v
  · rw [h]
  · rw [G₁.mem_factorNbrs_iff, G₂.mem_factorNbrs_iff, h]

/-- The primal (2-section / Markov) simple graph on `V`, connecting distinct variables that share
at least one factor. -/
def primalGraph (G : FactorGraph V F) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ a : F, u ∈ G.factorNbrs a ∧ v ∈ G.factorNbrs a
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `G.primalGraph`. -/
@[simp, grind =]
lemma primalGraph_adj (G : FactorGraph V F) (u v : V) :
    G.primalGraph.Adj u v ↔ u ≠ v ∧ ∃ a : F, u ∈ G.factorNbrs a ∧ v ∈ G.factorNbrs a :=
  Iff.rfl

/-- Every factor neighborhood `G.factorNbrs a` forms a clique in `G.primalGraph`. -/
lemma isClique_factorNbrs (G : FactorGraph V F) (a : F) :
    G.primalGraph.IsClique (G.factorNbrs a : Set V) :=
  fun _ hu _ hv huv ↦ ⟨huv, a, hu, hv⟩

/-- The bipartite Levi (Tanner / incidence) simple graph on `V ⊕ F`. -/
def leviGraph (G : FactorGraph V F) : SimpleGraph (V ⊕ F) where
  Adj x y := match x, y with
    | .inl v, .inr a => v ∈ G.factorNbrs a
    | .inr a, .inl v => v ∈ G.factorNbrs a
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩

/-- Adjacency in `G.leviGraph` between variable `v` and factor `a`. -/
@[simp, grind =]
lemma leviGraph_adj_inl_inr (G : FactorGraph V F) (v : V) (a : F) :
    G.leviGraph.Adj (.inl v) (.inr a) ↔ v ∈ G.factorNbrs a :=
  Iff.rfl

/-- Adjacency in `G.leviGraph` between factor `a` and variable `v`. -/
@[simp, grind =]
lemma leviGraph_adj_inr_inl (G : FactorGraph V F) (a : F) (v : V) :
    G.leviGraph.Adj (.inr a) (.inl v) ↔ v ∈ G.factorNbrs a :=
  Iff.rfl

/-- Variable nodes are non-adjacent in `G.leviGraph`. -/
@[simp]
lemma not_leviGraph_adj_inl_inl (G : FactorGraph V F) (u v : V) :
    ¬ G.leviGraph.Adj (.inl u) (.inl v) :=
  id

/-- Factor nodes are non-adjacent in `G.leviGraph`. -/
@[simp]
lemma not_leviGraph_adj_inr_inr (G : FactorGraph V F) (a b : F) :
    ¬ G.leviGraph.Adj (.inr a) (.inr b) :=
  id

/-- The Levi graph `G.leviGraph` is bipartite with parts `V` and `F`. -/
theorem leviGraph_isBipartite (G : FactorGraph V F) : G.leviGraph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) fun {x y} h ↦ by
    cases x <;> cases y <;> simp_all⟩

/-- Bipartite handshaking identity: the sum of variable degrees equals the sum of factor
degrees. -/
theorem sum_card_varNbrs_eq_sum_card_factorNbrs [Fintype V] [Fintype F]
    (G : FactorGraph V F) :
    ∑ v : V, (G.varNbrs v).card = ∑ a : F, (G.factorNbrs a).card := by
  classical
  simp_rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a ↦ G.factorNbrs a)]
  intro v a
  simp

end FactorGraph

end FactorGraphCore

/-! ### 2. Factor Partition Function, Gibbs Distribution, and Hammersley–Clifford Bridge -/

section FactorGibbs

variable {V F : Type*} [Fintype V] [Fintype F]

/-- The partition function $Z = \sum_x \prod_{a \in F} \psi_a(x)$ of configuration spaces `α v`
and factor potentials `ψ`. -/
noncomputable def factorPartition (α : V → Type*)
    [∀ v, Fintype (α v)] (ψ : F → (∀ v, α v) → ℝ) : ℝ := by
  classical exact ∑ x : ∀ v, α v, ∏ a : F, ψ a x

/-- Definitional sum-product formula for `factorPartition`. -/
lemma factorPartition_def (α : V → Type*) [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (ψ : F → (∀ v, α v) → ℝ) :
    factorPartition α ψ = ∑ x : ∀ v, α v, ∏ a : F, ψ a x :=
  congrArg (fun i ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _) (Subsingleton.elim _ _)

/-- Exponential-family identity: when $\psi_a(x) = \exp(\theta_a(x))$, `factorPartition` equals
$\sum_x \exp(\sum_a \theta_a(x))$. -/
theorem factorPartition_eq_sum_exp (α : V → Type*) [∀ v, Fintype (α v)]
    [Fintype (∀ v, α v)] (θ : F → (∀ v, α v) → ℝ) :
    factorPartition α (fun a x ↦ Real.exp (θ a x)) =
      ∑ x : ∀ v, α v, Real.exp (∑ a : F, θ a x) := by
  rw [factorPartition_def]
  exact Finset.sum_congr rfl fun x _ ↦ (Real.exp_sum Finset.univ fun a ↦ θ a x).symm

/-- Strict positivity of `factorPartition` when coordinate spaces are nonempty and all factors are
strictly positive. -/
theorem factorPartition_pos (α : V → Type*) [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] (ψ : F → (∀ v, α v) → ℝ) (hpos : ∀ a x, 0 < ψ a x) :
    0 < factorPartition α ψ := by
  classical
  rw [factorPartition_def]
  exact Finset.sum_pos (fun x _ ↦ Finset.prod_pos fun a _ ↦ hpos a x) Finset.univ_nonempty

/-- The Gibbs probability distribution $p_\psi(x) = Z(\psi)^{-1} \prod_{a \in F} \psi_a(x)$
induced by factor potentials `ψ`. -/
noncomputable def factorGibbs (α : V → Type*) [∀ v, Fintype (α v)]
    (ψ : F → (∀ v, α v) → ℝ) (x : ∀ v, α v) : ℝ :=
  (∏ a : F, ψ a x) / factorPartition α ψ

/-- Definitional formula for `factorGibbs`. -/
lemma factorGibbs_def (α : V → Type*) [∀ v, Fintype (α v)]
    (ψ : F → (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    factorGibbs α ψ x = (∏ a : F, ψ a x) / factorPartition α ψ :=
  rfl

/-- Strict positivity of `factorGibbs` when coordinate spaces are nonempty and factors are
strictly positive. -/
theorem factorGibbs_pos (α : V → Type*) [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] (ψ : F → (∀ v, α v) → ℝ) (hpos : ∀ a x, 0 < ψ a x)
    (x : ∀ v, α v) : 0 < factorGibbs α ψ x :=
  div_pos (Finset.prod_pos fun a _ ↦ hpos a x) (factorPartition_pos α ψ hpos)

/-- Normalization of `factorGibbs`: the total mass over all configurations equals `1`. -/
theorem sum_factorGibbs_eq_one (α : V → Type*) [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)] (ψ : F → (∀ v, α v) → ℝ)
    (hpos : ∀ a x, 0 < ψ a x) :
    ∑ x : ∀ v, α v, factorGibbs α ψ x = 1 := by
  simp_rw [factorGibbs_def]
  rw [← Finset.sum_div, ← factorPartition_def α ψ]
  exact div_self (factorPartition_pos α ψ hpos).ne'

/-- `factorGibbs` defines a valid finite probability distribution `IsProbDist`. -/
theorem isProbDist_factorGibbs (α : V → Type*) [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)] (ψ : F → (∀ v, α v) → ℝ)
    (hpos : ∀ a x, 0 < ψ a x) :
    IsProbDist (factorGibbs α ψ) :=
  isProbDist_iff.mpr ⟨fun x ↦ (factorGibbs_pos α ψ hpos x).le,
    sum_factorGibbs_eq_one α ψ hpos⟩

/-- **Primal-graph positive clique factorization**: if each factor `ψ a` depends only on
`G.factorNbrs a` and is strictly positive, then `factorGibbs α ψ` admits a positive clique
factorization over `G.primalGraph`. -/
theorem hasPosCliqueFactorization_factorGibbs (G : FactorGraph V F) (α : V → Type*)
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] (ψ : F → (∀ v, α v) → ℝ)
    (hdep : ∀ a, DependsOn (ψ a) (G.factorNbrs a : Set V)) (hpos : ∀ a x, 0 < ψ a x) :
    HasPosCliqueFactorization G.primalGraph (factorGibbs α ψ) := by
  have hZ := factorPartition_pos α ψ hpos
  refine HasPosCliqueFactorization.of_prod_cliques (ι := Option F)
    (Option.elim · ∅ G.factorNbrs) (Option.elim · (fun _ ↦ (factorPartition α ψ)⁻¹) ψ)
    (fun i x ↦ by cases i <;> simp [hZ, hpos])
    (fun i ↦ by cases i; exacts [fun _ _ _ ↦ rfl, hdep _])
    (fun i ↦ by cases i; exacts [by simp, G.isClique_factorNbrs _])
    (fun x ↦ ?_)
  simp [factorGibbs_def, div_eq_mul_inv, mul_comm]

/-- **Global Markov property on the primal graph**: for local strictly positive factor potentials,
the induced Gibbs law `factorGibbs α ψ` satisfies `IsGlobalMarkov G.primalGraph`. -/
theorem isGlobalMarkov_factorGibbs (G : FactorGraph V F) (α : V → Type*) [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)] (ψ : F → (∀ v, α v) → ℝ)
    (hdep : ∀ a, DependsOn (ψ a) (G.factorNbrs a : Set V)) (hpos : ∀ a x, 0 < ψ a x) :
    IsGlobalMarkov G.primalGraph
      (configCondIndep (isProbDist_factorGibbs α ψ hpos)) :=
  (hasPosCliqueFactorization_factorGibbs G α ψ hdep hpos).isGlobalMarkov
    (isProbDist_factorGibbs α ψ hpos)

end FactorGibbs

/-! ### 3. Parity-Check Factors and Sum-Product = Tanh-Rule Equivalence -/

section ParityAndTanhBP

variable {V F : Type*}

private lemma zmodTwo_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 :=
  match s with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    calc |f i| * |∏ j ∈ s, f j|
        ≤ 1 * 1 := mul_le_mul (hf i (Finset.mem_insert_self i s))
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Binary parity-check factor `w ^ (r a + ∑ v ∈ G.factorNbrs a, u v).val` for syndrome
`r : F → ZMod 2` and penalty weight `w : ℝ`. -/
def parityFactor (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) (a : F)
    (u : V → ZMod 2) : ℝ :=
  w ^ (r a + ∑ v ∈ G.factorNbrs a, u v).val

/-- Definitional formula for `parityFactor`. -/
lemma parityFactor_def (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) (a : F)
    (u : V → ZMod 2) :
    parityFactor G r w a u = w ^ (r a + ∑ v ∈ G.factorNbrs a, u v).val :=
  rfl

/-- Every parity-check factor evaluates to either `1` (check satisfied) or `w` (violated). -/
lemma parityFactor_eq_one_or_self (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) (a : F)
    (u : V → ZMod 2) :
    parityFactor G r w a u = 1 ∨ parityFactor G r w a u = w := by
  rw [parityFactor_def]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmodTwo_eq_zero_or_one (r a + ∑ v ∈ G.factorNbrs a, u v) with h | h <;>
    simp [h, h1]

/-- Strict positivity of `parityFactor` whenever `0 < w`. -/
lemma parityFactor_pos (G : FactorGraph V F) (r : F → ZMod 2) {w : ℝ} (hw : 0 < w)
    (a : F) (u : V → ZMod 2) : 0 < parityFactor G r w a u :=
  pow_pos hw _

/-- Locality of `parityFactor`: `parityFactor G r w a` depends only on `G.factorNbrs a`. -/
lemma dependsOn_parityFactor (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ) (a : F) :
    DependsOn (parityFactor G r w a) (G.factorNbrs a : Set V) := by
  intro u₁ u₂ h
  simp only [parityFactor_def]
  rw [Finset.sum_congr rfl fun v hv ↦ h v hv]

/-- Hyperbolic-tangent channel coupling $\tau_a = (-1)^{r_a} \frac{1 - w}{1 + w}$ for check `a`. -/
noncomputable def tanhCoupling (r : F → ZMod 2) (w : ℝ) (a : F) : ℝ :=
  (if r a = 0 then 1 else -1) * ((1 - w) / (1 + w))

/-- Definitional formula for `tanhCoupling`. -/
lemma tanhCoupling_def (r : F → ZMod 2) (w : ℝ) (a : F) :
    tanhCoupling r w a = (if r a = 0 then 1 else -1) * ((1 - w) / (1 + w)) :=
  rfl

/-- For `0 < w`, `|tanhCoupling r w a| < 1`. -/
lemma abs_tanhCoupling_lt_one (r : F → ZMod 2) {w : ℝ} (hw : 0 < w) (a : F) :
    |tanhCoupling r w a| < 1 := by
  rw [tanhCoupling_def, abs_mul]
  have hs : |(if r a = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  rw [hs, one_mul, abs_lt]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- For `0 < w` and `w ≠ 1`, `tanhCoupling r w a ≠ 0`. -/
lemma tanhCoupling_ne_zero (r : F → ZMod 2) {w : ℝ} (hw : 0 < w) (hw₁ : w ≠ 1) (a : F) :
    tanhCoupling r w a ≠ 0 := by
  rw [tanhCoupling_def]
  refine mul_ne_zero (by split_ifs <;> norm_num) (div_ne_zero (sub_ne_zero.mpr hw₁.symm) ?_)
  linarith

/-- Tanh factor-to-variable message update
$\widehat{m}_{a \to v} = \tau_a \prod_{v' \in \partial a \setminus \{v\}} m_{v' \to a}$. -/
noncomputable def tanhFactorToVar (G : FactorGraph V F) [DecidableEq V] (r : F → ZMod 2) (w : ℝ)
    (dVar : V → F → ℝ) (a : F) (v : V) : ℝ :=
  tanhCoupling r w a * ∏ v' ∈ (G.factorNbrs a).erase v, dVar v' a

/-- Definitional formula for `tanhFactorToVar`. -/
lemma tanhFactorToVar_def (G : FactorGraph V F) [DecidableEq V] (r : F → ZMod 2) (w : ℝ)
    (dVar : V → F → ℝ) (a : F) (v : V) :
    tanhFactorToVar G r w dVar a v =
      tanhCoupling r w a * ∏ v' ∈ (G.factorNbrs a).erase v, dVar v' a :=
  rfl

/-- If incoming variable-to-factor messages satisfy `|dVar v' a| ≤ 1` and `0 < w`, then
`|tanhFactorToVar G r w dVar a v| < 1`. -/
lemma abs_tanhFactorToVar_lt_one (G : FactorGraph V F) [DecidableEq V] (r : F → ZMod 2)
    {w : ℝ} (hw : 0 < w) (dVar : V → F → ℝ) (a : F) (v : V)
    (hd : ∀ v' ∈ (G.factorNbrs a).erase v, |dVar v' a| ≤ 1) :
    |tanhFactorToVar G r w dVar a v| < 1 := by
  rw [tanhFactorToVar_def, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_prod_le_one ((G.factorNbrs a).erase v) (fun v' ↦ dVar v' a) hd)).trans_lt
    (abs_tanhCoupling_lt_one r hw a)

/-- Tanh variable-to-factor message update
$m_{v \to a} = \tanh\big(\sum_{a' \in \partial v \setminus \{a\}}
\mathrm{artanh}(\widehat{m}_{a' \to v})\big)$. -/
noncomputable def tanhVarToFactor (G : FactorGraph V F) [DecidableEq F]
    (dFac : F → V → ℝ) (v : V) (a : F) : ℝ :=
  Real.tanh (∑ a' ∈ (G.varNbrs v).erase a, Real.artanh (dFac a' v))

/-- Definitional formula for `tanhVarToFactor`. -/
lemma tanhVarToFactor_def (G : FactorGraph V F) [DecidableEq F]
    (dFac : F → V → ℝ) (v : V) (a : F) :
    tanhVarToFactor G dFac v a =
      Real.tanh (∑ a' ∈ (G.varNbrs v).erase a, Real.artanh (dFac a' v)) :=
  rfl

/-- Every `tanhVarToFactor` message lies strictly in `(-1, 1)`. -/
lemma abs_tanhVarToFactor_lt_one (G : FactorGraph V F) [DecidableEq F]
    (dFac : F → V → ℝ) (v : V) (a : F) :
    |tanhVarToFactor G dFac v a| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- Binary sum-product factor-to-variable message $m_{a \to v}(b)$ summed over configurations
with $u_v = b$. -/
def sumProductFactorToVar [Fintype V] [DecidableEq V] (G : FactorGraph V F)
    (r : F → ZMod 2) (w : ℝ) (μ : V → F → ZMod 2 → ℝ) (a : F) (v : V)
    (b : ZMod 2) : ℝ :=
  ∑ u : V → ZMod 2, if u v = b then
    parityFactor G r w a u * ∏ v' ∈ (G.factorNbrs a).erase v, μ v' a (u v') else 0

/-- Definitional formula for `sumProductFactorToVar`. -/
lemma sumProductFactorToVar_def [Fintype V] [DecidableEq V] (G : FactorGraph V F)
    (r : F → ZMod 2) (w : ℝ) (μ : V → F → ZMod 2 → ℝ) (a : F) (v : V) (b : ZMod 2) :
    sumProductFactorToVar G r w μ a v b = ∑ u : V → ZMod 2, if u v = b then
      parityFactor G r w a u * ∏ v' ∈ (G.factorNbrs a).erase v, μ v' a (u v') else 0 :=
  rfl

/-- Binary sum-product variable-to-factor message $\nu_{v \to a}(b)$ taking the product over
incident checks $a' \ne a$. -/
def sumProductVarToFactor [DecidableEq F] (G : FactorGraph V F)
    (ν : V → F → ZMod 2 → ℝ) (v : V) (a : F) (b : ZMod 2) : ℝ :=
  ∏ a' ∈ (G.varNbrs v).erase a, ν v a' b

/-- Definitional formula for `sumProductVarToFactor`. -/
lemma sumProductVarToFactor_def [DecidableEq F] (G : FactorGraph V F)
    (ν : V → F → ZMod 2 → ℝ) (v : V) (a : F) (b : ZMod 2) :
    sumProductVarToFactor G ν v a b = ∏ a' ∈ (G.varNbrs v).erase a, ν v a' b :=
  rfl

private def zmodSpin (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

private lemma zmodSpin_zero : zmodSpin 0 = 1 := rfl

private lemma zmodSpin_one : zmodSpin 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodSpin, h10]

private lemma zmodSpin_add (x y : ZMod 2) :
    zmodSpin (x + y) = zmodSpin x * zmodSpin y := by
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one y with rfl | rfl
  · simp [zmodSpin_zero]
  · simp [zmodSpin_zero, zmodSpin_one]
  · simp [zmodSpin_zero, zmodSpin_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zmodSpin_zero, zmodSpin_one]
    norm_num

private lemma zmodSpin_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodSpin (∑ i ∈ s, f i) = ∏ i ∈ s, zmodSpin (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zmodSpin_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodSpin_add, ih]

private lemma parityFactor_eq_half_mul (G : FactorGraph V F) (r : F → ZMod 2)
    {w : ℝ} (hw : 1 + w ≠ 0) (a : F) (u : V → ZMod 2) :
    parityFactor G r w a u =
      ((1 + w) / 2) * (1 + tanhCoupling r w a * ∏ v ∈ G.factorNbrs a, zmodSpin (u v)) := by
  rw [parityFactor_def, tanhCoupling_def]
  have hspin : (if r a = 0 then (1 : ℝ) else -1) * ∏ v ∈ G.factorNbrs a, zmodSpin (u v) =
      zmodSpin (r a + ∑ v ∈ G.factorNbrs a, u v) := by
    rw [zmodSpin_add, zmodSpin_sum]; rfl
  have hrearr : ((1 + w) / 2) *
      (1 + ((if r a = 0 then (1 : ℝ) else -1) * ((1 - w) / (1 + w))) *
        ∏ v ∈ G.factorNbrs a, zmodSpin (u v)) =
      ((1 + w) / 2) *
        (1 + ((if r a = 0 then (1 : ℝ) else -1) * ∏ v ∈ G.factorNbrs a, zmodSpin (u v)) *
          ((1 - w) / (1 + w))) := by ring
  rw [hrearr, hspin]
  rcases zmodTwo_eq_zero_or_one (r a + ∑ v ∈ G.factorNbrs a, u v) with h | h <;> rw [h]
  · simp only [ZMod.val_zero, pow_zero, zmodSpin_zero, one_mul]
    field_simp
    ring
  · simp only [ZMod.val_one, pow_one, zmodSpin_one, neg_mul, one_mul]
    field_simp
    ring

private lemma sum_zmodTwo (g : ZMod 2 → ℝ) : (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [hz, Finset.sum_pair h01]

private lemma sum_update_zmodTwo {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (h : (V → ZMod 2) → ℝ) :
    2 * (∑ u : V → ZMod 2, h u) =
      ∑ u : V → ZMod 2, (h (Function.update u v 0) + h (Function.update u v 1)) := by
  let e := (Equiv.piSplitAt v (fun _ : V ↦ ZMod 2)).symm
  have hmain : (∑ u : V → ZMod 2, h u) =
      ∑ u' : ∀ w : {w : V // w ≠ v}, ZMod 2, (h (e (0, u')) + h (e (1, u'))) := by
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    simp_rw [sum_zmodTwo]
  have hconst : ∀ c : ZMod 2,
      (∑ u : V → ZMod 2, h (Function.update u v c)) =
        2 * ∑ u' : ∀ w : {w : V // w ≠ v}, ZMod 2, h (e (c, u')) := by
    intro c
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    have hupd : ∀ (b : ZMod 2) (u' : ∀ w : {w : V // w ≠ v}, ZMod 2),
        Function.update (e (b, u')) v c = e (c, u') := by
      intro b u'
      ext w
      by_cases hw : w = v
      · subst hw; simp [e]
      · simp [e, hw]
    simp_rw [hupd, sum_zmodTwo, ← two_mul, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, hconst 0, hconst 1, ← mul_add, ← Finset.sum_add_distrib, hmain]

private lemma prod_update_of_notMem {V : Type*} [DecidableEq V]
    (S : Finset V) {v : V} (hv : v ∉ S) (g : V → ZMod 2 → ℝ) (u : V → ZMod 2) (b : ZMod 2) :
    (∏ x ∈ S, g x (Function.update u v b x)) = ∏ x ∈ S, g x (u x) := by
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hne : x ≠ v := fun h ↦ hv (h ▸ hx)
  rw [Function.update_of_ne hne]

private lemma sum_prod_finset_zmodTwo {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (g : V → ZMod 2 → ℝ) :
    (∑ u : V → ZMod 2, ∏ v ∈ S, g v (u v)) =
      (2 : ℝ) ^ (Fintype.card V - S.card) * ∏ v ∈ S, (g v 0 + g v 1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert x S hx ih =>
    have hcard : Fintype.card V - S.card = (Fintype.card V - (insert x S).card) + 1 := by
      have hle : (insert x S).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hx] at hle ⊢
      omega
    have h2 : 2 * (∑ u : V → ZMod 2, ∏ v ∈ insert x S, g v (u v)) =
        (g x 0 + g x 1) * (∑ u : V → ZMod 2, ∏ v ∈ S, g v (u v)) := by
      rw [sum_update_zmodTwo x]
      have hterm : ∀ u : V → ZMod 2,
          (∏ v ∈ insert x S, g v (Function.update u x 0 v)) +
            (∏ v ∈ insert x S, g v (Function.update u x 1 v)) =
          (g x 0 + g x 1) * ∏ v ∈ S, g v (u v) := by
        intro u
        rw [Finset.prod_insert hx, Finset.prod_insert hx, Function.update_self,
          Function.update_self, prod_update_of_notMem S hx g u 0,
          prod_update_of_notMem S hx g u 1]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [ih] at h2
    have hpow : (2 : ℝ) ^ (Fintype.card V - S.card) =
        2 * (2 : ℝ) ^ (Fintype.card V - (insert x S).card) := by
      rw [hcard, pow_succ']
    rw [hpow] at h2
    rw [Finset.prod_insert hx]
    linarith

/-- **Sum-Product = Tanh-Rule Equivalence (Factor-to-Variable)**: for `1 + w ≠ 0` and binary
incoming messages `μ v' a b = (1 + (if b = 0 then dVar v' a else -dVar v' a)) / 2` on a neighbor
`v ∈ G.factorNbrs a`, the normalized sum-product difference `(m 0 - m 1) / (m 0 + m 1)` equals
`tanhFactorToVar G r w dVar a v`. -/
theorem sumProductFactorToVar_diff_div_sum [Fintype V] [DecidableEq V]
    (G : FactorGraph V F) (r : F → ZMod 2) {w : ℝ} (hw : 1 + w ≠ 0) (dVar : V → F → ℝ)
    {a : F} {v : V} (hv : v ∈ G.factorNbrs a) :
    let μ : V → F → ZMod 2 → ℝ :=
      fun v' a' b ↦ (1 + (if b = 0 then dVar v' a' else -dVar v' a')) / 2
    let m := sumProductFactorToVar G r w μ a v
    (m 0 - m 1) / (m 0 + m 1) = tanhFactorToVar G r w dVar a v := by
  intro μ m
  set S : Finset V := (G.factorNbrs a).erase v
  have hvS : v ∉ S := Finset.notMem_erase v (G.factorNbrs a)
  have hsum_nbrs : ∀ (u : V → ZMod 2) (b : ZMod 2),
      (∑ v' ∈ G.factorNbrs a, Function.update u v b v') = b + ∑ v' ∈ S, u v' := by
    intro u b
    rw [← Finset.add_sum_erase _ _ hv, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun v' hv' ↦ ?_
    have hne : v' ≠ v := fun h ↦ hvS (h ▸ hv')
    rw [Function.update_of_ne hne]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hsum_add : 2 * (m 0 + m 1) = (1 + w) * (2 : ℝ) ^ (Fintype.card V - S.card) := by
    have hm_eq : m 0 + m 1 = ∑ u : V → ZMod 2,
        parityFactor G r w a u * ∏ v' ∈ S, μ v' a (u v') := by
      simp only [m, sumProductFactorToVar_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases zmodTwo_eq_zero_or_one (u v) with hu | hu <;> simp [hu, h10, S]
    rw [hm_eq, sum_update_zmodTwo v]
    have hterm : ∀ u : V → ZMod 2,
        parityFactor G r w a (Function.update u v 0) *
            (∏ v' ∈ S, μ v' a (Function.update u v 0 v')) +
          parityFactor G r w a (Function.update u v 1) *
            (∏ v' ∈ S, μ v' a (Function.update u v 1 v')) =
        (1 + w) * (∏ v' ∈ S, μ v' a (u v')) := by
      intro u
      rw [prod_update_of_notMem S hvS (fun v' ↦ μ v' a) u 0,
        prod_update_of_notMem S hvS (fun v' ↦ μ v' a) u 1, ← add_mul]
      congr 1
      simp only [parityFactor_def, hsum_nbrs]
      have hq0 : r a + (0 + ∑ v' ∈ S, u v') = r a + ∑ v' ∈ S, u v' := by ring
      have hq1 : r a + (1 + ∑ v' ∈ S, u v') = (r a + ∑ v' ∈ S, u v') + 1 := by ring
      rw [hq0, hq1]
      rcases zmodTwo_eq_zero_or_one (r a + ∑ v' ∈ S, u v') with hq | hq <;> rw [hq]
      · simp [hv1, add_comm]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [h11, hv1, add_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_prod_finset_zmodTwo S (fun v' b ↦ μ v' a b)]
    have hμ_sum : ∀ v' ∈ S, μ v' a 0 + μ v' a 1 = 1 := fun v' _ ↦ by
      simp only [μ, ↓reduceIte, h10]; ring
    rw [Finset.prod_eq_one hμ_sum, mul_one]
  have hsum_sub : 2 * (m 0 - m 1) = (1 - w) * (if r a = 0 then (1 : ℝ) else -1) *
      (2 : ℝ) ^ (Fintype.card V - S.card) * ∏ v' ∈ S, dVar v' a := by
    have hm_eq : m 0 - m 1 = ∑ u : V → ZMod 2,
        zmodSpin (u v) * parityFactor G r w a u * ∏ v' ∈ S, μ v' a (u v') := by
      simp only [m, sumProductFactorToVar_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases zmodTwo_eq_zero_or_one (u v) with hu | hu <;>
        simp [hu, h10, zmodSpin_zero, zmodSpin_one, S]
    rw [hm_eq, sum_update_zmodTwo v]
    have hterm : ∀ u : V → ZMod 2,
        zmodSpin (Function.update u v 0 v) * parityFactor G r w a (Function.update u v 0) *
            (∏ v' ∈ S, μ v' a (Function.update u v 0 v')) +
          zmodSpin (Function.update u v 1 v) * parityFactor G r w a (Function.update u v 1) *
            (∏ v' ∈ S, μ v' a (Function.update u v 1 v')) =
        (1 - w) * (if r a = 0 then (1 : ℝ) else -1) *
          ∏ v' ∈ S, (zmodSpin (u v') * μ v' a (u v')) := by
      intro u
      rw [prod_update_of_notMem S hvS (fun v' ↦ μ v' a) u 0,
        prod_update_of_notMem S hvS (fun v' ↦ μ v' a) u 1, Function.update_self,
        Function.update_self, zmodSpin_zero, zmodSpin_one, one_mul, neg_one_mul, neg_mul,
        ← sub_eq_add_neg, ← sub_mul, Finset.prod_mul_distrib]
      have hdiff : parityFactor G r w a (Function.update u v 0) -
          parityFactor G r w a (Function.update u v 1) =
          (1 - w) * (if r a = 0 then (1 : ℝ) else -1) * ∏ v' ∈ S, zmodSpin (u v') := by
        simp only [parityFactor_def, hsum_nbrs]
        have hspin : (if r a = 0 then (1 : ℝ) else -1) * ∏ v' ∈ S, zmodSpin (u v') =
            zmodSpin (r a + ∑ v' ∈ S, u v') := by
          rw [zmodSpin_add, zmodSpin_sum]; rfl
        rw [mul_assoc, hspin]
        have hq0 : r a + (0 + ∑ v' ∈ S, u v') = r a + ∑ v' ∈ S, u v' := by ring
        have hq1 : r a + (1 + ∑ v' ∈ S, u v') = (r a + ∑ v' ∈ S, u v') + 1 := by ring
        rw [hq0, hq1]
        rcases zmodTwo_eq_zero_or_one (r a + ∑ v' ∈ S, u v') with hq | hq <;> rw [hq]
        · simp [zmodSpin_zero, hv1]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [h11, zmodSpin_one, hv1]
      rw [hdiff]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_prod_finset_zmodTwo S (fun v' b ↦ zmodSpin b * μ v' a b)]
    have hμ_sub : ∀ v' ∈ S,
        zmodSpin 0 * μ v' a 0 + zmodSpin 1 * μ v' a 1 = dVar v' a := fun v' _ ↦ by
      simp only [μ, ↓reduceIte, h10, zmodSpin_zero, zmodSpin_one]; ring
    rw [Finset.prod_congr rfl hμ_sub]
    ring
  rw [← mul_div_mul_left (m 0 - m 1) (m 0 + m 1) (by norm_num : (2 : ℝ) ≠ 0),
    hsum_sub, hsum_add, tanhFactorToVar_def, tanhCoupling_def]
  have hpow_ne : (2 : ℝ) ^ (Fintype.card V - S.card) ≠ 0 := by positivity
  field_simp
  ring

/-- **Sum-Product = Tanh-Rule Equivalence (Variable-to-Factor)**: for incoming factor-to-variable
differences satisfying `|dFac a' v| < 1` on `(G.varNbrs v).erase a`, the normalized product
difference `(∏ (1 + dFac) - ∏ (1 - dFac)) / (∏ (1 + dFac) + ∏ (1 - dFac))` equals
`tanhVarToFactor G dFac v a`. -/
theorem prod_add_sub_div_add_eq_tanhVarToFactor [DecidableEq F]
    (G : FactorGraph V F) (dFac : F → V → ℝ) (v : V) (a : F)
    (hd : ∀ a' ∈ (G.varNbrs v).erase a, |dFac a' v| < 1) :
    ((∏ a' ∈ (G.varNbrs v).erase a, (1 + dFac a' v)) -
        (∏ a' ∈ (G.varNbrs v).erase a, (1 - dFac a' v))) /
      ((∏ a' ∈ (G.varNbrs v).erase a, (1 + dFac a' v)) +
        (∏ a' ∈ (G.varNbrs v).erase a, (1 - dFac a' v))) =
      tanhVarToFactor G dFac v a := by
  set S : Finset F := (G.varNbrs v).erase a
  set P : ℝ := ∏ a' ∈ S, (1 + dFac a' v)
  set Q : ℝ := ∏ a' ∈ S, (1 - dFac a' v)
  have hQ_pos : 0 < Q := Finset.prod_pos fun a' ha' ↦ by linarith [(abs_lt.mp (hd a' ha')).2]
  have hQ_ne : Q ≠ 0 := hQ_pos.ne'
  set y : ℝ := ∑ a' ∈ S, Real.artanh (dFac a' v)
  have hexp2y : Real.exp (2 * y) = P / Q := by
    have hexp_term : ∀ a' ∈ S,
        Real.exp (2 * Real.artanh (dFac a' v)) = (1 + dFac a' v) / (1 - dFac a' v) := by
      intro a' ha'
      have ha'_mem : dFac a' v ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (hd a' ha')
      have hdiv_nonneg : 0 ≤ (1 + dFac a' v) / (1 - dFac a' v) :=
        div_nonneg (by linarith [ha'_mem.1]) (by linarith [ha'_mem.2])
      rw [two_mul, Real.exp_add, Real.exp_artanh ha'_mem, ← sq, Real.sq_sqrt hdiv_nonneg]
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_congr rfl hexp_term, Finset.prod_div_distrib]
  have htanh : Real.tanh y = (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := by
    rw [Real.tanh_eq, Real.exp_neg]
    have hexp_ne : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    have h2y : Real.exp (2 * y) = Real.exp y * Real.exp y := by
      rw [two_mul, Real.exp_add]
    field_simp
    rw [h2y]
    ring
  rw [tanhVarToFactor_def]
  change (P - Q) / (P + Q) = Real.tanh y
  rw [htanh, hexp2y]
  field_simp

/-- Corollary of `prod_add_sub_div_add_eq_tanhVarToFactor` expressed directly in terms of binary
sum-product messages `ν v a' b = (1 + (if b = 0 then dFac a' v else -dFac a' v)) / 2`. -/
theorem sumProductVarToFactor_diff_div_sum [DecidableEq F]
    (G : FactorGraph V F) (dFac : F → V → ℝ) (v : V) (a : F)
    (hd : ∀ a' ∈ (G.varNbrs v).erase a, |dFac a' v| < 1) :
    let ν : V → F → ZMod 2 → ℝ :=
      fun v' a' b ↦ (1 + (if b = 0 then dFac a' v' else -dFac a' v')) / 2
    let m := sumProductVarToFactor G ν v a
    (m 0 - m 1) / (m 0 + m 1) = tanhVarToFactor G dFac v a := by
  intro ν m
  have hm0 : m 0 = (∏ a' ∈ (G.varNbrs v).erase a, (1 + dFac a' v)) /
      (2 : ℝ) ^ ((G.varNbrs v).erase a).card := by
    simp [m, sumProductVarToFactor_def, ν, Finset.prod_div_distrib]
  have hm1 : m 1 = (∏ a' ∈ (G.varNbrs v).erase a, (1 - dFac a' v)) /
      (2 : ℝ) ^ ((G.varNbrs v).erase a).card := by
    simp [m, sumProductVarToFactor_def, ν, Finset.prod_div_distrib, sub_eq_add_neg]
  rw [hm0, hm1, ← prod_add_sub_div_add_eq_tanhVarToFactor G dFac v a hd]
  have h2_ne : (2 : ℝ) ^ ((G.varNbrs v).erase a).card ≠ 0 := by positivity
  field_simp

end ParityAndTanhBP

/-! ### 4. $C_4$-Freeness and Girth $\ge 6$ Characterization -/

section C4FreeAndGirth

variable {V F : Type*}

private def leviSide {V F : Type*} : V ⊕ F → Bool
  | .inl _ => true
  | .inr _ => false

private lemma leviSide_adj {G : FactorGraph V F} {x y : V ⊕ F}
    (h : G.leviGraph.Adj x y) : leviSide x = !(leviSide y) := by
  cases x <;> cases y <;> simp_all [leviSide]

private lemma even_length_of_closed_walk {G : FactorGraph V F} {x : V ⊕ F}
    (c : G.leviGraph.Walk x x) : Even c.length := by
  have hwalk : ∀ {a b : V ⊕ F} (p : G.leviGraph.Walk a b),
      (leviSide a = leviSide b ↔ Even p.length) := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v w huv q ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih, leviSide_adj huv]
      cases leviSide v <;> cases leviSide w <;> decide
  exact (hwalk c).mp rfl

private lemma fourCycle_vertices {V F : Type*} {G : FactorGraph V F}
    {x y : V ⊕ F} (c : G.leviGraph.Walk x y) (hxy : x = y)
    (hnodup : c.support.tail.Nodup) (hlen : c.length = 4) :
    ∃ v₁ v₂ : V, ∃ a₁ a₂ : F, v₁ ≠ v₂ ∧ a₁ ≠ a₂ ∧
      v₁ ∈ G.factorNbrs a₁ ∧ v₂ ∈ G.factorNbrs a₁ ∧
      v₁ ∈ G.factorNbrs a₂ ∧ v₂ ∈ G.factorNbrs a₂ := by
  cases c with
  | nil => simp at hlen
  | @cons _ x1 _ h01 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ x2 _ h12 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ x3 _ h23 c3 =>
        cases c3 with
        | nil => simp at hlen
        | @cons _ x4 _ h30 c4 =>
          cases c4 with
          | cons _ _ => simp at hlen
          | nil =>
            subst hxy
            rcases x with v₁ | a₁
            · rcases x1 with _ | a₁
              · exact False.elim ((G.not_leviGraph_adj_inl_inl _ _) h01)
              · rcases x2 with v₂ | _
                · rcases x3 with _ | a₂
                  · exact False.elim ((G.not_leviGraph_adj_inl_inl _ _) h23)
                  · have hvne : v₁ ≠ v₂ := by intro heq; subst heq; simp at hnodup
                    have hane : a₁ ≠ a₂ := by intro heq; subst heq; simp at hnodup
                    exact ⟨v₁, v₂, a₁, a₂, hvne, hane,
                      (G.leviGraph_adj_inl_inr v₁ a₁).mp h01,
                      (G.leviGraph_adj_inr_inl a₁ v₂).mp h12,
                      (G.leviGraph_adj_inr_inl a₂ v₁).mp h30,
                      (G.leviGraph_adj_inl_inr v₂ a₂).mp h23⟩
                · exact False.elim ((G.not_leviGraph_adj_inr_inr _ _) h12)
            · rcases x1 with v₁ | _
              · rcases x2 with _ | a₂
                · exact False.elim ((G.not_leviGraph_adj_inl_inl _ _) h12)
                · rcases x3 with v₂ | _
                  · have hvne : v₁ ≠ v₂ := by intro heq; subst heq; simp at hnodup
                    have hane : a₁ ≠ a₂ := by intro heq; subst heq; simp at hnodup
                    exact ⟨v₁, v₂, a₁, a₂, hvne, hane,
                      (G.leviGraph_adj_inr_inl a₁ v₁).mp h01,
                      (G.leviGraph_adj_inr_inl a₁ v₂).mp h30,
                      (G.leviGraph_adj_inl_inr v₁ a₂).mp h12,
                      (G.leviGraph_adj_inl_inr v₂ a₂).mp h23⟩
                  · exact False.elim ((G.not_leviGraph_adj_inr_inr _ _) h23)
              · exact False.elim ((G.not_leviGraph_adj_inr_inr _ _) h01)

/-- **4-cycle freeness and girth $\ge 6$ equivalence**: in a bipartite factor graph `G`, having
Levi-graph extended girth at least `6`, having no 4-cycles, having factor-neighborhood pairwise
intersections of size at most `1`, having no two distinct factors sharing two distinct variables,
and having variable-neighborhood pairwise intersections of size at most `1` are all equivalent. -/
theorem FactorGraph.c4Free_tfae [DecidableEq V] [DecidableEq F] (G : FactorGraph V F) :
    List.TFAE [
      (6 : ℕ∞) ≤ G.leviGraph.egirth,
      ∀ ⦃x : V ⊕ F⦄ (c : G.leviGraph.Walk x x), c.IsCycle → 6 ≤ c.length,
      ¬ ∃ (x : V ⊕ F) (c : G.leviGraph.Walk x x), c.IsCycle ∧ c.length = 4,
      ∀ ⦃a₁ a₂ : F⦄, a₁ ≠ a₂ → (G.factorNbrs a₁ ∩ G.factorNbrs a₂).card ≤ 1,
      ∀ ⦃a₁ a₂ : F⦄ ⦃v₁ v₂ : V⦄, a₁ ≠ a₂ → v₁ ≠ v₂ →
        v₁ ∈ G.factorNbrs a₁ → v₁ ∈ G.factorNbrs a₂ →
        v₂ ∈ G.factorNbrs a₁ → v₂ ∈ G.factorNbrs a₂ → False,
      ∀ ⦃v₁ v₂ : V⦄, v₁ ≠ v₂ → (G.varNbrs v₁ ∩ G.varNbrs v₂).card ≤ 1
    ] := by
  tfae_have 1 ↔ 2 := by
    simp only [SimpleGraph.le_egirth]
    exact forall₂_congr fun x c ↦ imp_congr_right fun _ ↦ by norm_cast
  tfae_have 2 → 3 := fun h ⟨x, c, hc, hlen⟩ ↦ by have := h c hc; omega
  tfae_have 3 → 2 := by
    intro hno x c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have heven : Even c.length := even_length_of_closed_walk c
    rcases heven with ⟨k, hk⟩
    have hk2 : k = 2 ∨ 3 ≤ k := by omega
    rcases hk2 with rfl | hk3
    · exact False.elim (hno ⟨x, c, hc, by omega⟩)
    · omega
  tfae_have 3 → 5 := by
    intro hno a₁ a₂ v₁ v₂ ha hv hv₁a₁ hv₁a₂ hv₂a₁ hv₂a₂
    have e01 : G.leviGraph.Adj (.inl v₁) (.inr a₁) := hv₁a₁
    have e12 : G.leviGraph.Adj (.inr a₁) (.inl v₂) := hv₂a₁
    have e23 : G.leviGraph.Adj (.inl v₂) (.inr a₂) := hv₂a₂
    have e30 : G.leviGraph.Adj (.inr a₂) (.inl v₁) := hv₁a₂
    let c : G.leviGraph.Walk (.inl v₁) (.inl v₁) :=
      .cons e01 (.cons e12 (.cons e23 (.cons e30 .nil)))
    have hcyc : c.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
      · simp [c, hv, ha, hv.symm]
      · simp [c, ha, hv.symm]
    exact hno ⟨.inl v₁, c, hcyc, rfl⟩
  tfae_have 5 → 4 := by
    intro hno a₁ a₂ ha
    by_contra! hgt
    obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := Finset.one_lt_card_iff.mp hgt
    rw [Finset.mem_inter] at hv₁ hv₂
    exact hno ha hne hv₁.1 hv₁.2 hv₂.1 hv₂.2
  tfae_have 4 → 6 := by
    intro h v₁ v₂ hv
    by_contra! hgt
    obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := Finset.one_lt_card_iff.mp hgt
    rw [Finset.mem_inter, G.mem_varNbrs_iff, G.mem_varNbrs_iff] at ha₁ ha₂
    have hle := h hne
    have hlt : 1 < (G.factorNbrs a₁ ∩ G.factorNbrs a₂).card :=
      Finset.one_lt_card_iff.mpr ⟨v₁, v₂, Finset.mem_inter.mpr ⟨ha₁.1, ha₂.1⟩,
        Finset.mem_inter.mpr ⟨ha₁.2, ha₂.2⟩, hv⟩
    omega
  tfae_have 6 → 3 := by
    intro h ⟨x, c, hc, hlen⟩
    obtain ⟨v₁, v₂, a₁, a₂, hvne, hane, hv₁a₁, hv₂a₁, hv₁a₂, hv₂a₂⟩ :=
      fourCycle_vertices c rfl hc.support_nodup hlen
    have hle := h hvne
    have hlt : 1 < (G.varNbrs v₁ ∩ G.varNbrs v₂).card :=
      Finset.one_lt_card_iff.mpr
        ⟨a₁, a₂,
         Finset.mem_inter.mpr ⟨(G.mem_varNbrs_iff v₁ a₁).mpr hv₁a₁,
           (G.mem_varNbrs_iff v₂ a₁).mpr hv₂a₁⟩,
         Finset.mem_inter.mpr ⟨(G.mem_varNbrs_iff v₁ a₂).mpr hv₁a₂,
           (G.mem_varNbrs_iff v₂ a₂).mpr hv₂a₂⟩,
         hane⟩
    omega
  tfae_finish

/-- Extended girth $\ge 6$ in `G.leviGraph` iff every two distinct factors share at most one
variable. -/
theorem FactorGraph.leviGraph_egirth_ge_six_iff_card_inter_le_one
    [DecidableEq V] (G : FactorGraph V F) :
    (6 : ℕ∞) ≤ G.leviGraph.egirth ↔
      ∀ ⦃a₁ a₂ : F⦄, a₁ ≠ a₂ → (G.factorNbrs a₁ ∩ G.factorNbrs a₂).card ≤ 1 := by
  classical
  exact G.c4Free_tfae.out 1 4

/-- `G.leviGraph` has no 4-cycles iff no two distinct factors share two distinct variables. -/
theorem FactorGraph.not_exists_fourCycle_leviGraph_iff (G : FactorGraph V F) :
    (¬ ∃ (x : V ⊕ F) (c : G.leviGraph.Walk x x), c.IsCycle ∧ c.length = 4) ↔
      ∀ ⦃a₁ a₂ : F⦄ ⦃v₁ v₂ : V⦄, a₁ ≠ a₂ → v₁ ≠ v₂ →
        v₁ ∈ G.factorNbrs a₁ → v₁ ∈ G.factorNbrs a₂ →
        v₂ ∈ G.factorNbrs a₁ → v₂ ∈ G.factorNbrs a₂ → False := by
  classical
  exact G.c4Free_tfae.out 3 5

end C4FreeAndGirth

/-! ### 5. Concrete Nontrivial Factor Graph Witnesses -/

section ConcreteWitnesses

/-- A concrete nontrivial tree factor graph on `Fin 3` variables and `Fin 2` parity checks:
check `0` couples `{0, 1}` and check `1` couples `{1, 2}`. -/
def treeParityFactorGraph : FactorGraph (Fin 3) (Fin 2) where
  varNbrs v := match v with
    | 0 => {0}
    | 1 => {0, 1}
    | 2 => {1}
  factorNbrs a := match a with
    | 0 => {0, 1}
    | 1 => {1, 2}
  mem_varNbrs_iff v a := by fin_cases v <;> fin_cases a <;> decide

@[simp]
lemma treeParityFactorGraph_varNbrs (v : Fin 3) :
    treeParityFactorGraph.varNbrs v = match v with
      | 0 => {0} | 1 => {0, 1} | 2 => {1} :=
  rfl

@[simp]
lemma treeParityFactorGraph_factorNbrs (a : Fin 2) :
    treeParityFactorGraph.factorNbrs a = match a with
      | 0 => {0, 1} | 1 => {1, 2} :=
  rfl

/-- `treeParityFactorGraph` has no 4-cycles and satisfies the pairwise factor overlap bound. -/
theorem treeParityFactorGraph_c4Free :
    ∀ ⦃a₁ a₂ : Fin 2⦄, a₁ ≠ a₂ →
      (treeParityFactorGraph.factorNbrs a₁ ∩ treeParityFactorGraph.factorNbrs a₂).card ≤ 1 := by
  intro a₁ a₂ hne
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all

/-- `treeParityFactorGraph` is acyclic (a tree) on `Fin 3 ⊕ Fin 2`. -/
theorem treeParityFactorGraph_isAcyclic : treeParityFactorGraph.leviGraph.IsAcyclic := by
  let toPath : Fin 3 ⊕ Fin 2 → Fin 5
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
    | .inl 2 => 4
  have hinj : Function.Injective toPath := by
    intro x y h
    rcases x with v | a <;> rcases y with v' | a'
    · fin_cases v <;> fin_cases v' <;> simp_all [toPath]
    · fin_cases v <;> fin_cases a' <;> simp_all [toPath]
    · fin_cases a <;> fin_cases v' <;> simp_all [toPath]
    · fin_cases a <;> fin_cases a' <;> simp_all [toPath]
  have hadj : ∀ {x y : Fin 3 ⊕ Fin 2},
      treeParityFactorGraph.leviGraph.Adj x y →
        (SimpleGraph.pathGraph 5).Adj (toPath x) (toPath y) := by
    intro x y h
    rcases x with v | a <;> rcases y with v' | a'
    · exact False.elim h
    · fin_cases v <;> fin_cases a' <;>
        simp_all [toPath, SimpleGraph.pathGraph_adj]
    · fin_cases a <;> fin_cases v' <;>
        simp_all [toPath, SimpleGraph.pathGraph_adj]
    · exact False.elim h
  exact (SimpleGraph.isAcyclic_pathGraph 5).comap ⟨toPath, hadj⟩ hinj

/-- A concrete 3-variable, 3-check cycle factor graph whose checks all have degree `2` and whose
Levi graph has extended girth `6`. -/
def cycleParityFactorGraph : FactorGraph (Fin 3) (Fin 3) where
  varNbrs v := match v with
    | 0 => {0, 2}
    | 1 => {0, 1}
    | 2 => {1, 2}
  factorNbrs a := match a with
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  mem_varNbrs_iff v a := by fin_cases v <;> fin_cases a <;> decide

@[simp]
lemma cycleParityFactorGraph_varNbrs (v : Fin 3) :
    cycleParityFactorGraph.varNbrs v = match v with
      | 0 => {0, 2} | 1 => {0, 1} | 2 => {1, 2} :=
  rfl

@[simp]
lemma cycleParityFactorGraph_factorNbrs (a : Fin 3) :
    cycleParityFactorGraph.factorNbrs a = match a with
      | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} :=
  rfl

/-- Every check of `cycleParityFactorGraph` has degree `2`, and its Levi graph has extended girth
at least `6`. -/
theorem cycleParityFactorGraph_deg_and_girth :
    (∀ a : Fin 3, 2 ≤ (cycleParityFactorGraph.factorNbrs a).card) ∧
      (6 : ℕ∞) ≤ cycleParityFactorGraph.leviGraph.egirth := by
  refine ⟨fun a ↦ by fin_cases a <;> decide, ?_⟩
  rw [cycleParityFactorGraph.leviGraph_egirth_ge_six_iff_card_inter_le_one]
  intro a₁ a₂ hne
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all

/-- A concrete factor graph on `Fin 2` variables and `Fin 2` checks with a degree-1 unary check
`0 ↦ {0}` and a degree-2 check `1 ↦ {0, 1}`. -/
def unaryCheckFactorGraph : FactorGraph (Fin 2) (Fin 2) where
  varNbrs v := match v with
    | 0 => {0, 1}
    | 1 => {1}
  factorNbrs a := match a with
    | 0 => {0}
    | 1 => {0, 1}
  mem_varNbrs_iff v a := by fin_cases v <;> fin_cases a <;> decide

@[simp]
lemma unaryCheckFactorGraph_varNbrs (v : Fin 2) :
    unaryCheckFactorGraph.varNbrs v = match v with
      | 0 => {0, 1} | 1 => {1} :=
  rfl

@[simp]
lemma unaryCheckFactorGraph_factorNbrs (a : Fin 2) :
    unaryCheckFactorGraph.factorNbrs a = match a with
      | 0 => {0} | 1 => {0, 1} :=
  rfl

/-- A concrete 4-cycle factor graph on `Fin 2` variables and `Fin 2` parity checks where both checks
depend on both variables. -/
def fourCycleFactorGraph : FactorGraph (Fin 2) (Fin 2) where
  varNbrs _ := Finset.univ
  factorNbrs _ := Finset.univ
  mem_varNbrs_iff _ _ := by simp

@[simp]
lemma fourCycleFactorGraph_varNbrs (v : Fin 2) :
    fourCycleFactorGraph.varNbrs v = Finset.univ :=
  rfl

@[simp]
lemma fourCycleFactorGraph_factorNbrs (a : Fin 2) :
    fourCycleFactorGraph.factorNbrs a = Finset.univ :=
  rfl

/-- `fourCycleFactorGraph` fails the 4-cycle-free intersection bound. -/
theorem not_c4Free_fourCycleFactorGraph :
    ¬ (∀ ⦃a₁ a₂ : Fin 2⦄, a₁ ≠ a₂ →
      (fourCycleFactorGraph.factorNbrs a₁ ∩ fourCycleFactorGraph.factorNbrs a₂).card ≤ 1) := by
  intro h
  have hle := h (show (0 : Fin 2) ≠ 1 by decide)
  have hcard :
      (fourCycleFactorGraph.factorNbrs 0 ∩ fourCycleFactorGraph.factorNbrs 1).card = 2 := by
    decide
  omega

/-- Witness that `fourCycleFactorGraph` admits a genuine 4-cycle in its Levi graph. -/
theorem exists_fourCycle_fourCycleFactorGraph :
    ∃ (x : Fin 2 ⊕ Fin 2) (c : fourCycleFactorGraph.leviGraph.Walk x x),
      c.IsCycle ∧ c.length = 4 := by
  have hnot : ¬ (¬ ∃ (x : Fin 2 ⊕ Fin 2) (c : fourCycleFactorGraph.leviGraph.Walk x x),
      c.IsCycle ∧ c.length = 4) := by
    have hiff := fourCycleFactorGraph.c4Free_tfae.out 3 4
    rw [hiff]
    exact not_c4Free_fourCycleFactorGraph
  push Not at hnot
  exact hnot

/-- Nontrivial witness combining Gibbs global Markov on `treeParityFactorGraph`, extended girth
$\ge 6$ on `cycleParityFactorGraph`, and a genuine 4-cycle on `fourCycleFactorGraph`. -/
theorem exists_nontrivial_factorGraph_witnesses :
    (∀ r : Fin 2 → ZMod 2,
      IsGlobalMarkov treeParityFactorGraph.primalGraph
        (configCondIndep (isProbDist_factorGibbs (fun _ ↦ ZMod 2)
          (parityFactor treeParityFactorGraph r 2)
          (fun a u ↦ parityFactor_pos treeParityFactorGraph r (by norm_num) a u)))) ∧
    ((∀ a : Fin 3, 2 ≤ (cycleParityFactorGraph.factorNbrs a).card) ∧
      (6 : ℕ∞) ≤ cycleParityFactorGraph.leviGraph.egirth) ∧
    (∃ (x : Fin 2 ⊕ Fin 2) (c : fourCycleFactorGraph.leviGraph.Walk x x),
      c.IsCycle ∧ c.length = 4) :=
  ⟨fun r ↦ isGlobalMarkov_factorGibbs treeParityFactorGraph (fun _ ↦ ZMod 2)
      (parityFactor treeParityFactorGraph r 2)
      (dependsOn_parityFactor treeParityFactorGraph r 2)
      (fun a u ↦ parityFactor_pos treeParityFactorGraph r (by norm_num) a u),
    cycleParityFactorGraph_deg_and_girth,
    exists_fourCycle_fourCycleFactorGraph⟩

end ConcreteWitnesses

end ProbabilityTheory
