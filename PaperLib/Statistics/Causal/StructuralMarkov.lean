module

public import PaperLib.Probability.GraphicalModel.Graphoid
public import PaperLib.Statistics.Causal.StructuralCausalModel
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Nonparametric Structural Mechanisms, Interventions, and Fixing Kernels

This module develops nonparametric structural equation models (functional causal mechanisms) on
finite acyclic directed graphs (`Digraph V`) factored onto `ProbabilityTheory.CausalMechanism`,
surgical causal interventions, the nonparametric structural Markov property, interactive
sub-$\sigma$-algebra conditional independence, ancestral bipartition conditional independence, and
the one-step interventional fixing kernel identity.

## Main declarations

- `ProbabilityTheory.StructuralMechanism`,
  `ProbabilityTheory.StructuralMechanism.toCausalMechanism`,
  `ProbabilityTheory.StructuralMechanism.IsSolution`,
  `ProbabilityTheory.StructuralMechanism.eval`,
  `ProbabilityTheory.StructuralMechanism.measurable_eval`,
  `ProbabilityTheory.StructuralMechanism.eval_eq_of_isAncestralSet`:
  nonparametric structural mechanisms on `Digraph V` (factored onto `CausalMechanism`), uniqueness
  of solutions on finite acyclic digraphs, recursive evaluation, joint measurability, and
  ancestral locality.
- `ProbabilityTheory.singletonConfig`, `ProbabilityTheory.extendInsert`,
  `ProbabilityTheory.StructuralMechanism.intervene`,
  `ProbabilityTheory.StructuralMechanism.measurable_eval_intervene`,
  `ProbabilityTheory.StructuralMechanism.eval_intervene_insert_eq_of_notMem_descendantSet`,
  `ProbabilityTheory.StructuralMechanism.eval_intervene_insert_self`,
  `ProbabilityTheory.StructuralMechanism.eval_intervene_singleton_intervene`:
  surgical `do`-interventions on `D.deleteInEdges R`, joint measurability in `(z, e)`,
  non-descendant invariance, consistency on observed values, and sequential composition.
- `ProbabilityTheory.IsStructuralMarkov`, `ProbabilityTheory.IsStructuralMarkov.of_model`,
  `ProbabilityTheory.IsStructuralMarkov.of_type0_noise`,
  `ProbabilityTheory.IsStructuralMarkov.of_state_noise`,
  `ProbabilityTheory.IsStructuralMarkov.mono`,
  `ProbabilityTheory.IsStructuralMarkov.iIndepFun_bot`:
  nonparametric structural Markov property on finite DAGs, universe-polymorphic constructors,
  spanning-DAG monotonicity, and mutual independence on the empty digraph.
- `ProbabilityTheory.subsigmaCondIndep_bot_iff_indep`,
  `ProbabilityTheory.SubsigmaCondIndep.sup_self_left`,
  `ProbabilityTheory.SubsigmaCondIndep.sup_cond_of_le`,
  `ProbabilityTheory.subsigmaCondIndep_of_interactive_seq`,
  `ProbabilityTheory.StructuralMechanism.subsigmaCondIndep_ancestral_bipartition`:
  interactive sub-$\sigma$-algebra conditional independence and ancestral DAG bipartition
  conditional independence.
- `ProbabilityTheory.StructuralMechanism.fixingKernel`,
  `ProbabilityTheory.StructuralMechanism.indepFun_eval_nonDescendant_and_compl_noise`,
  `ProbabilityTheory.StructuralMechanism.map_eval_prod_compl_eq_compProd_fixingKernel`,
  `ProbabilityTheory.StructuralMechanism.ae_eq_map_intervene_singleton_of_indepFun`,
  `ProbabilityTheory.StructuralMechanism.ae_eq_map_intervene_singleton_of_indepFun_self`:
  interventional fixing Markov kernel, unconditional independence under root-non-descendant
  independence, composition-product joint law factorization, and almost-everywhere fixing
  invariance on standard Borel state spaces.
- `ProbabilityTheory.directedEdgeFinTwo`, `ProbabilityTheory.boolDiagMeasure`,
  `ProbabilityTheory.isStructuralMarkov_directedEdgeFinTwo_boolDiagMeasure`,
  `ProbabilityTheory.indepFun_of_isStructuralMarkov_bot_finTwo`,
  `ProbabilityTheory.not_isStructuralMarkov_bot_boolDiagMeasure`:
  concrete two-vertex positive and negative witnesses separating `0 → 1` from `⊥`.

## References

* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Relation Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Nonparametric structural mechanisms and acyclic evaluation -/

/-- A nonparametric structural equation mechanism on a directed graph `D : Digraph V` with state
spaces `𝒳 : V → Type*` and exogenous noise spaces `ℰ : V → Type*`, assigning to each vertex `v`
a jointly measurable structural equation `mech v : (∀ u : D.inNeighborSet v, 𝒳 u.1) → ℰ v → 𝒳 v`
from parent states and local exogenous noise to the state at `v`. -/
@[ext]
structure StructuralMechanism {V : Type*} (D : Digraph V) (𝒳 : V → Type*) (ℰ : V → Type*)
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] where
  /-- Structural equation at vertex `v` mapping parent configurations and noise `ℰ v` to `𝒳 v`. -/
  mech : ∀ v : V, (∀ u : D.inNeighborSet v, 𝒳 u.val) → ℰ v → 𝒳 v
  /-- Joint measurability of the uncurried structural mechanism at every vertex `v`. -/
  measurable_mech : ∀ v : V, Measurable (Function.uncurry (mech v))

namespace StructuralMechanism
section GeneralDigraph
variable {V : Type*} {D : Digraph V} {𝒳 : V → Type*} {ℰ : V → Type*}
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)]

/-- Canonical view of a `StructuralMechanism` as a `CausalMechanism` over `D`. -/
@[expose] def toCausalMechanism (M : StructuralMechanism D 𝒳 ℰ) : CausalMechanism D 𝒳 ℰ :=
  ⟨M.mech⟩

/-- Every `StructuralMechanism` satisfies `CausalMechanism.IsMeasurable`. -/
theorem toCausalMechanism_isMeasurable (M : StructuralMechanism D 𝒳 ℰ) :
    M.toCausalMechanism.IsMeasurable :=
  M.measurable_mech

/-- Composing `M.mech v` with measurable parent and noise maps yields a measurable map. -/
theorem measurable_mech_comp (M : StructuralMechanism D 𝒳 ℰ) (v : V)
    {Ω : Type*} [MeasurableSpace Ω] {pa : Ω → ∀ u : D.inNeighborSet v, 𝒳 u.val} {ε : Ω → ℰ v}
    (hpa : Measurable pa) (hε : Measurable ε) :
    Measurable (fun ω ↦ M.mech v (pa ω) (ε ω)) :=
  M.toCausalMechanism_isMeasurable.measurable_mech_comp v hpa hε

/-- A configuration `x : ∀ v, 𝒳 v` is a structural solution of `M` for exogenous noise realization
`e : ∀ v, ℰ v` if `x v = M.mech v (fun u ↦ x u.1) (e v)` holds at every vertex `v : V`. -/
def IsSolution (M : StructuralMechanism D 𝒳 ℰ) (e : ∀ v, ℰ v) (x : ∀ v, 𝒳 v) : Prop :=
  M.toCausalMechanism.IsSolution e x

/-- Definitional equation for `StructuralMechanism.IsSolution`. -/
lemma isSolution_def (M : StructuralMechanism D 𝒳 ℰ) (e : ∀ v, ℰ v) (x : ∀ v, 𝒳 v) :
    M.IsSolution e x = ∀ v : V, x v = M.mech v (fun u ↦ x u.val) (e v) := by rfl

/-- Pointwise characterization of `StructuralMechanism.IsSolution`. -/
theorem isSolution_iff {M : StructuralMechanism D 𝒳 ℰ} {e : ∀ v, ℰ v} {x : ∀ v, 𝒳 v} :
    M.IsSolution e x ↔ ∀ v : V, x v = M.mech v (fun u ↦ x u.val) (e v) := by rw [isSolution_def]

/-- Structural equation satisfied at vertex `v` by a solution `x` of `M` at noise `e`. -/
theorem IsSolution.apply {M : StructuralMechanism D 𝒳 ℰ} {e : ∀ v, ℰ v} {x : ∀ v, 𝒳 v}
    (hx : M.IsSolution e x) (v : V) : x v = M.mech v (fun u ↦ x u.val) (e v) := hx v

end GeneralDigraph

section FiniteDAG
variable {V : Type*} [Finite V] {D : Digraph V} {𝒳 : V → Type*} {ℰ : V → Type*}
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)]

/-- On a finite acyclic digraph `D`, any two solutions of `M` for the same exogenous noise
realization `e` are equal. -/
theorem IsSolution.eq_of_isSolution {M : StructuralMechanism D 𝒳 ℰ} (hD : D.IsAcyclic)
    {e : ∀ v, ℰ v} {x₁ x₂ : ∀ v, 𝒳 v} (h₁ : M.IsSolution e x₁) (h₂ : M.IsSolution e x₂) :
    x₁ = x₂ :=
  CausalMechanism.IsSolution.eq_of_isSolution (wellFounded_adj_of_isAcyclic hD) h₁ h₂

/-- Recursive evaluation of a structural mechanism `M` on a finite acyclic digraph `D` at
exogenous noise realization `e : ∀ v, ℰ v`, defined by well-founded recursion along
`D.Adj`. -/
noncomputable def eval (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (e : ∀ v, ℰ v) : ∀ v, 𝒳 v :=
  M.toCausalMechanism.eval (wellFounded_adj_of_isAcyclic hD) e

/-- Structural fixed-point equation for `M.eval hD e` at vertex `v`. -/
theorem eval_apply (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic) (e : ∀ v, ℰ v) (v : V) :
    M.eval hD e v = M.mech v (fun u ↦ M.eval hD e u.val) (e v) :=
  M.toCausalMechanism.eval_eq (wellFounded_adj_of_isAcyclic hD) e v

/-- `M.eval hD e` solves the structural equations of `M` at exogenous noise `e`. -/
theorem isSolution_eval (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic) (e : ∀ v, ℰ v) :
    M.IsSolution e (M.eval hD e) := eval_apply M hD e

/-- Any structural solution `x` of `M` on a finite acyclic digraph equals `M.eval hD e`. -/
theorem eq_eval_of_isSolution {M : StructuralMechanism D 𝒳 ℰ} (hD : D.IsAcyclic)
    {e : ∀ v, ℰ v} {x : ∀ v, 𝒳 v} (hx : M.IsSolution e x) : x = M.eval hD e :=
  M.toCausalMechanism.eq_eval_of_isSolution (wellFounded_adj_of_isAcyclic hD) hx

/-- On a finite acyclic digraph, `M.IsSolution e x` holds if and only if `x = M.eval hD e`. -/
theorem isSolution_iff_eq_eval {M : StructuralMechanism D 𝒳 ℰ} (hD : D.IsAcyclic)
    {e : ∀ v, ℰ v} {x : ∀ v, 𝒳 v} : M.IsSolution e x ↔ x = M.eval hD e :=
  M.toCausalMechanism.isSolution_iff_eq_eval (wellFounded_adj_of_isAcyclic hD)

/-- The solution map `M.eval hD : (∀ v, ℰ v) → (∀ v, 𝒳 v)` of a structural mechanism on a
finite acyclic digraph is measurable with respect to the product $\sigma$-algebras. -/
theorem measurable_eval (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic) :
    Measurable (M.eval hD) :=
  M.toCausalMechanism_isMeasurable.measurable_eval (wellFounded_adj_of_isAcyclic hD)

/-- Composing `M.eval hD` with coordinatewise measurable exogenous noise variables `E v : Ω → ℰ v`
produces a measurable joint state vector `Ω → ∀ v, 𝒳 v`. -/
theorem measurable_eval_comp (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {Ω : Type*} [MeasurableSpace Ω] {E : ∀ v, Ω → ℰ v} (hE : ∀ v, Measurable (E v)) :
    Measurable (fun ω ↦ M.eval hD (fun v ↦ E v ω)) :=
  M.toCausalMechanism_isMeasurable.measurable_eval_comp (wellFounded_adj_of_isAcyclic hD) hE

/-- Ancestral locality of acyclic evaluation: if `N` is `D`-ancestral and `e₁, e₂` agree on `N`,
then `M.eval hD e₁` and `M.eval hD e₂` agree at every vertex of `N`. -/
theorem eval_eq_of_isAncestralSet (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {N : Set V} (hN : D.IsAncestralSet N) {e₁ e₂ : ∀ v, ℰ v} (he : ∀ v ∈ N, e₁ v = e₂ v)
    {u : V} (hu : u ∈ N) : M.eval hD e₁ u = M.eval hD e₂ u :=
  M.toCausalMechanism.eval_eq_of_isAncestralSet (wellFounded_adj_of_isAcyclic hD) hN he hu

end FiniteDAG
end StructuralMechanism

/-! ### 2. Surgical causal interventions, non-descendant invariance, and consistency -/

/-- Single-vertex partial configuration on `{r} : Set V` carrying value `x_r : 𝒳 r`. -/
def singletonConfig {V : Type*} {𝒳 : V → Type*} (r : V) (x_r : 𝒳 r) :
    ∀ s : ({r} : Set V), 𝒳 s.val :=
  fun s ↦ Eq.ndrec x_r (Set.mem_singleton_iff.mp s.property).symm

/-- Definitional equation for `singletonConfig`. -/
lemma singletonConfig_def {V : Type*} {𝒳 : V → Type*} (r : V) (x_r : 𝒳 r) :
    singletonConfig r x_r = fun s ↦ Eq.ndrec x_r (Set.mem_singleton_iff.mp s.property).symm := by
        rfl

/-- Evaluation of `singletonConfig r x_r` at `⟨r, Set.mem_singleton r⟩`. -/
@[simp, grind =]
theorem singletonConfig_apply {V : Type*} {𝒳 : V → Type*} (r : V) (x_r : 𝒳 r) :
    singletonConfig r x_r ⟨r, Set.mem_singleton r⟩ = x_r := by rfl

/-- `singletonConfig r` is measurable from `𝒳 r` into `∀ s : ({r} : Set V), 𝒳 s.1`. -/
theorem measurable_singletonConfig {V : Type*} {𝒳 : V → Type*} [∀ v, MeasurableSpace (𝒳 v)]
    (r : V) : Measurable (singletonConfig (𝒳 := 𝒳) r) := by
  rw [measurable_pi_iff]; rintro ⟨s, hs⟩
  rcases Set.mem_singleton_iff.mp hs with rfl; exact measurable_id

/-- Extend a partial configuration `z : ∀ s : R, 𝒳 s.1` on `R : Set V` to `insert r R` by
assigning `x_r : 𝒳 r` at vertex `r` and preserving `z` on `R \ {r}`. -/
noncomputable def extendInsert {V : Type*} {𝒳 : V → Type*} {R : Set V} {r : V}
    (x_r : 𝒳 r) (z : ∀ s : R, 𝒳 s.val) : ∀ s : (insert r R : Set V), 𝒳 s.val :=
  fun s ↦ by
    classical
    exact if h : s.val = r then Eq.ndrec x_r h.symm else z ⟨s.val, s.property.resolve_left h⟩

/-- Definitional equation for `extendInsert`. -/
lemma extendInsert_def {V : Type*} {𝒳 : V → Type*} {R : Set V} {r : V}
    (x_r : 𝒳 r) (z : ∀ s : R, 𝒳 s.val) :
    extendInsert x_r z = fun s ↦ by
      classical
      exact if h : s.val =
          r then Eq.ndrec x_r h.symm else z ⟨s.val, s.property.resolve_left h⟩ := by rfl

/-- Evaluation of `extendInsert x_r z` at `r`. -/
@[simp, grind =]
theorem extendInsert_self {V : Type*} {𝒳 : V → Type*} {R : Set V} {r : V}
    (x_r : 𝒳 r) (z : ∀ s : R, 𝒳 s.val) :
    extendInsert x_r z ⟨r, Set.mem_insert r R⟩ = x_r := by rw [extendInsert_def]; simp

/-- Evaluation of `extendInsert x_r z` at `s ≠ r`. -/
@[simp, grind =]
theorem extendInsert_of_ne {V : Type*} {𝒳 : V → Type*} {R : Set V} {r : V}
    {s : (insert r R : Set V)} (hs : s.val ≠ r) (x_r : 𝒳 r) (z : ∀ t : R, 𝒳 t.val) :
    extendInsert x_r z s = z ⟨s.val, s.property.resolve_left hs⟩ := by
        rw [extendInsert_def]; simp [hs]

/-- When `r ∉ R`, `extendInsert x_r z` restricts back to `z` on `R`. -/
theorem extendInsert_of_notMem {V : Type*} {𝒳 : V → Type*} {R : Set V} {r : V}
    (hr : r ∉ R) (x_r : 𝒳 r) (z : ∀ t : R, 𝒳 t.val) (t : R) :
    extendInsert x_r z ⟨t.val, Set.mem_insert_of_mem r t.property⟩ = z t :=
  extendInsert_of_ne (s :=
      ⟨t.val, Set.mem_insert_of_mem r t.property⟩) (fun h ↦ hr (h ▸ t.property)) x_r z

namespace StructuralMechanism
section Intervention
variable {V : Type*} {D : Digraph V} {𝒳 : V → Type*} {ℰ : V → Type*}
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)]

/-- Surgical causal intervention `do(X_R = z)` on `M : StructuralMechanism D 𝒳 ℰ`, yielding a
structural mechanism on the mutilated digraph `D.deleteInEdges R` in which vertices `v ∈ R` are
clamped to `z ⟨v, hv⟩` and vertices `v ∉ R` retain their original structural equation `M.mech v`
along their unchanged incoming neighborhood `(D.deleteInEdges R).inNeighborSet v`. -/
noncomputable def intervene (M : StructuralMechanism D 𝒳 ℰ) (R : Set V)
    (z : ∀ r : R, 𝒳 r.val) : StructuralMechanism (D.deleteInEdges R) 𝒳 ℰ where
  mech := (M.toCausalMechanism.intervene R z).mech
  measurable_mech := M.toCausalMechanism_isMeasurable.intervene R z

/-- At an intervened vertex `v ∈ R`, `(M.intervene R z).mech v` is constant with value
`z ⟨v, hv⟩`. -/
@[simp, grind =]
theorem mech_intervene_of_mem (M : StructuralMechanism D 𝒳 ℰ) {R : Set V}
    (z : ∀ r : R, 𝒳 r.val) {v : V} (hv : v ∈ R)
    (pa : ∀ u : (D.deleteInEdges R).inNeighborSet v, 𝒳 u.val) (ε : ℰ v) :
    (M.intervene R z).mech v pa ε = z ⟨v, hv⟩ :=
  M.toCausalMechanism.intervene_mech_of_mem z hv pa ε

/-- At an un-intervened vertex `v ∉ R`, `(M.intervene R z).mech v` delegates to `M.mech v`. -/
@[simp, grind =]
theorem mech_intervene_of_notMem (M : StructuralMechanism D 𝒳 ℰ) {R : Set V}
    (z : ∀ r : R, 𝒳 r.val) {v : V} (hv : v ∉ R)
    (pa : ∀ u : (D.deleteInEdges R).inNeighborSet v, 𝒳 u.val) (ε : ℰ v) :
    (M.intervene R z).mech v pa ε = M.mech v (fun u ↦ pa ⟨u.val, ⟨hv, u.property⟩⟩) ε :=
  M.toCausalMechanism.intervene_mech_of_notMem z hv pa ε

section FiniteIntervention
variable [Finite V]

/-- At an intervened vertex `v ∈ R`, `(M.intervene R z).eval` evaluates to `z ⟨v, hv⟩`. -/
@[simp, grind =]
theorem eval_intervene_of_mem (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {R : Set V} (z : ∀ r : R, 𝒳 r.val) (e : ∀ v, ℰ v) {v : V} (hv : v ∈ R) :
    (M.intervene R z).eval (hD.deleteInEdges R) e v = z ⟨v, hv⟩ :=
  M.toCausalMechanism.eval_intervene_of_mem (wellFounded_adj_of_isAcyclic hD) z e hv

/-- At an un-intervened vertex `v ∉ R`, `(M.intervene R z).eval` satisfies the original structural
equation `M.mech v` evaluated on the intervened parent states. -/
theorem eval_intervene_of_notMem (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {R : Set V} (z : ∀ r : R, 𝒳 r.val) (e : ∀ v, ℰ v) {v : V} (hv : v ∉ R) :
    (M.intervene R z).eval (hD.deleteInEdges R) e v =
      M.mech v (fun u ↦ (M.intervene R z).eval (hD.deleteInEdges R) e u.val) (e v) :=
  M.toCausalMechanism.eval_intervene_of_notMem (wellFounded_adj_of_isAcyclic hD) z e hv

/-- Intervening on the empty vertex set `∅` leaves acyclic evaluation unchanged. -/
@[simp]
theorem eval_intervene_empty (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (z : ∀ r : (∅ : Set V), 𝒳 r.val) (e : ∀ v, ℰ v) :
    (M.intervene ∅ z).eval (hD.deleteInEdges ∅) e = M.eval hD e :=
  M.toCausalMechanism.eval_intervene_empty (wellFounded_adj_of_isAcyclic hD) z e

/-- Joint measurability of intervened acyclic evaluation `(z, e) ↦ (M.intervene R z).eval _ e`
on `(∀ r : R, 𝒳 r.1) × (∀ v, ℰ v)`. -/
theorem measurable_eval_intervene (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (R : Set V) :
    Measurable (fun p : (∀ r : R, 𝒳 r.val) × (∀ v, ℰ v) ↦
      (M.intervene R p.1).eval (hD.deleteInEdges R) p.2) :=
  M.toCausalMechanism_isMeasurable.measurable_eval_intervene (wellFounded_adj_of_isAcyclic hD) R

/-- Joint measurability of single-vertex intervened evaluation
`(x_r, e) ↦ (M.intervene {r} (singletonConfig r x_r)).eval (hD.deleteInEdges {r}) e` on
`𝒳 r × (∀ v, ℰ v)`. -/
theorem measurable_eval_intervene_singleton (M : StructuralMechanism D 𝒳 ℰ)
    (hD : D.IsAcyclic) (r : V) :
    Measurable (fun p : 𝒳 r × (∀ v, ℰ v) ↦
      (M.intervene {r} (singletonConfig r p.1)).eval (hD.deleteInEdges {r}) p.2) :=
  (M.measurable_eval_intervene hD {r}).comp
    (((measurable_singletonConfig r).comp measurable_fst).prodMk measurable_snd)

/-- Surgical non-descendant invariance relative to `D.deleteInEdges R`: if `r ∉ R` and
`u ∉ (D.deleteInEdges R).descendantSet {r}`, then additionally intervening on `r` with any value
`x_r : 𝒳 r` leaves `eval` at `u` unchanged. -/
theorem eval_intervene_insert_eq_of_notMem_descendantSet_deleteInEdges
    (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic) {R : Set V} {r : V} (hr : r ∉ R)
    (z : ∀ s : R, 𝒳 s.val) (x_r : 𝒳 r) (e : ∀ v, ℰ v) {u : V}
    (hu : u ∉ (D.deleteInEdges R).descendantSet {r}) :
    (M.intervene (insert r R) (extendInsert x_r z)).eval
      (hD.deleteInEdges (insert r R)) e u =
      (M.intervene R z).eval (hD.deleteInEdges R) e u :=
  M.toCausalMechanism.eval_intervene_subset_eq_of_notMem_descendantSet
    (wellFounded_adj_of_isAcyclic hD) (Set.subset_insert r R) z (extendInsert x_r z)
    (fun s ↦ extendInsert_of_notMem hr x_r z s) e fun ⟨w, hw, hw_reach⟩ ↦
      hu ⟨w, hw.1.elim id fun h ↦ (hw.2 h).elim, hw_reach⟩

/-- Non-descendant invariance under incremental causal intervention: if `r ∉ R` and
`u ∉ D.descendantSet {r}`, then intervening additionally at `r` with any value `x_r : 𝒳 r` leaves
`eval` at `u` unchanged pointwise for every `e`. -/
theorem eval_intervene_insert_eq_of_notMem_descendantSet
    (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic) {R : Set V} {r : V} (hr : r ∉ R)
    (z : ∀ s : R, 𝒳 s.val) (x_r : 𝒳 r) (e : ∀ v, ℰ v) {u : V}
    (hu : u ∉ D.descendantSet {r}) :
    (M.intervene (insert r R) (extendInsert x_r z)).eval
      (hD.deleteInEdges (insert r R)) e u =
      (M.intervene R z).eval (hD.deleteInEdges R) e u :=
  M.eval_intervene_insert_eq_of_notMem_descendantSet_deleteInEdges hD hr z x_r e
    fun ⟨s, hs, hsu⟩ ↦ hu ⟨s, hs, ReflTransGen.mono (fun _ _ h ↦ (D.deleteInEdges_le R) h) s u hsu⟩

/-- Single-vertex non-descendant invariance: if `u ∉ D.descendantSet {r}`, intervening at `{r}`
with any value `x_r` leaves `eval` at `u` equal to the observational value `M.eval hD e u`. -/
theorem eval_intervene_singleton_eq_of_notMem_descendantSet
    (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic) {r : V}
    (x_r : 𝒳 r) (e : ∀ v, ℰ v) {u : V} (hu : u ∉ D.descendantSet {r}) :
    (M.intervene {r} (singletonConfig r x_r)).eval (hD.deleteInEdges {r}) e u =
      M.eval hD e u := by
  have hsub := M.toCausalMechanism.eval_intervene_subset_eq_of_notMem_descendantSet
    (wellFounded_adj_of_isAcyclic hD) (Set.empty_subset {r}) (fun s ↦ s.property.elim)
    (singletonConfig r x_r) (fun s ↦ s.property.elim) e
    fun ⟨s, hs, hsu⟩ ↦ hu ⟨s, hs.1, ReflTransGen.mono (fun _ _ h ↦ h.2) s u hsu⟩
  exact hsub.trans (congrFun (M.toCausalMechanism.eval_intervene_empty
    (wellFounded_adj_of_isAcyclic hD) (fun s ↦ s.property.elim) e) u)

/-- Observational consistency: intervening on any subset `R` with the realized observational
values `fun s : R ↦ M.eval hD e s.1` reproduces `M.eval hD e` everywhere. -/
theorem eval_intervene_self (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (R : Set V) (e : ∀ v, ℰ v) :
    (M.intervene R (fun s ↦ M.eval hD e s.val)).eval (hD.deleteInEdges R) e = M.eval hD e :=
  M.toCausalMechanism.eval_intervene_self (wellFounded_adj_of_isAcyclic hD) R e

/-- Single-vertex consistency: intervening on `{r}` at `M.eval hD e r` reproduces `M.eval hD e`. -/
theorem eval_intervene_singleton_self (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (r : V) (e : ∀ v, ℰ v) :
    (M.intervene {r} (singletonConfig r (M.eval hD e r))).eval (hD.deleteInEdges {r}) e =
      M.eval hD e := by
  refine M.toCausalMechanism.eval_intervene_eq_eval_of_eq
    (wellFounded_adj_of_isAcyclic hD) {r} _ e fun ⟨s, hs⟩ ↦ ?_
  rw [Set.mem_singleton_iff] at hs
  subst hs
  simp [eval]

/-- Consistency under incremental intervention: if `x = (M.intervene R z).eval _ e` and we further
intervene at `r ∉ R` with value `x r`, the resulting solution equals `x` everywhere. -/
theorem eval_intervene_insert_self (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {R : Set V} {r : V} (hr : r ∉ R) (z : ∀ s : R, 𝒳 s.val) (e : ∀ v, ℰ v) :
    (M.intervene (insert r R)
      (extendInsert ((M.intervene R z).eval (hD.deleteInEdges R) e r) z)).eval
      (hD.deleteInEdges (insert r R)) e =
      (M.intervene R z).eval (hD.deleteInEdges R) e :=
  M.toCausalMechanism.eval_intervene_insert_self_eq (wellFounded_adj_of_isAcyclic hD) hr z
    (extendInsert ((M.intervene R z).eval (hD.deleteInEdges R) e r) z) e
    (extendInsert_self _ z) (fun s ↦ extendInsert_of_notMem hr _ z s)

/-- Sequential intervention composition: intervening on `R` with `z` and then on `{r}` (`r ∉ R`)
with `x_r` produces the same evaluation as intervening on `insert r R` with
`extendInsert x_r z`. -/
theorem eval_intervene_singleton_intervene (M : StructuralMechanism D 𝒳 ℰ)
    (hD : D.IsAcyclic) {R : Set V} {r : V} (hr : r ∉ R) (z : ∀ s : R, 𝒳 s.val)
    (x_r : 𝒳 r) (e : ∀ v, ℰ v) :
    ((M.intervene R z).intervene {r} (singletonConfig r x_r)).eval
      ((hD.deleteInEdges R).deleteInEdges {r}) e =
      (M.intervene (insert r R) (extendInsert x_r z)).eval
        (hD.deleteInEdges (insert r R)) e := by
  have hcomp := M.toCausalMechanism.eval_intervene_intervene_eq (wellFounded_adj_of_isAcyclic hD)
    z (singletonConfig r x_r)
    (fun s ↦ extendInsert x_r z ⟨s.val, Set.union_singleton ▸ s.property⟩)
    (fun ⟨t, ht⟩ ↦ by
      rcases Set.mem_singleton_iff.mp ht with rfl
      exact extendInsert_self x_r z)
    (fun s _ ↦ extendInsert_of_notMem hr x_r z s) e
  change ((M.toCausalMechanism.intervene R z).intervene {r} (singletonConfig r x_r)).eval _ e = _
  rw [hcomp]
  symm
  refine (M.toCausalMechanism.intervene (R ∪ {r}) _).eq_eval_of_isSolution
    (wellFounded_deleteInEdges (wellFounded_adj_of_isAcyclic hD) (R ∪ {r})) fun v ↦ ?_
  by_cases hv : v ∈ insert r R
  · have hv' : v ∈ R ∪ {r} := Set.union_singleton ▸ hv
    rw [CausalMechanism.intervene_mech_of_mem _ _ hv',
      eval_intervene_of_mem M hD _ e hv]
  · have hv' : v ∉ R ∪ {r} := fun h ↦ hv (Set.union_singleton.symm ▸ h)
    rw [CausalMechanism.intervene_mech_of_notMem _ _ hv',
      eval_intervene_of_notMem M hD _ e hv]
    rfl

end FiniteIntervention
end Intervention
end StructuralMechanism

/-! ### 3. The nonparametric structural Markov property -/

section StructuralMarkov
universe u w

/-- A probability measure `P` on `∀ v : V, 𝒳 v` over a finite vertex type `V` is *nonparametrically
structural Markov* with respect to `D : Digraph V` if `D` is acyclic and `P` is the pushforward of
mutually independent exogenous noise variables `E : ∀ v, Ω → ℰ v` on a probability space
`(Ω, P₀)` through the acyclic solution map `M.eval hD` of a `StructuralMechanism D 𝒳 ℰ`. -/
def IsStructuralMarkov {V : Type u} {𝒳 : V → Type w} [Finite V] [∀ v, MeasurableSpace (𝒳 v)]
    (D : Digraph V) (P : Measure (∀ v, 𝒳 v)) : Prop :=
  ∃ (hD : D.IsAcyclic) (Ω : Type (max u w)) (_ : MeasurableSpace Ω) (P₀ : Measure Ω)
    (_ : IsProbabilityMeasure P₀) (ℰ : V → Type (max u w)) (_ : ∀ v, MeasurableSpace (ℰ v))
    (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ),
    iIndepFun E P₀ ∧ (∀ v, Measurable (E v)) ∧
      P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P

/-- Definitional equation for `IsStructuralMarkov`. -/
lemma isStructuralMarkov_def {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] (D : Digraph V) (P : Measure (∀ v, 𝒳 v)) :
    IsStructuralMarkov D P =
      ∃ (hD : D.IsAcyclic) (Ω : Type (max u w)) (_ : MeasurableSpace Ω) (P₀ : Measure Ω)
        (_ : IsProbabilityMeasure P₀) (ℰ : V → Type (max u w)) (_ : ∀ v, MeasurableSpace (ℰ v))
        (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ),
        iIndepFun E P₀ ∧ (∀ v, Measurable (E v)) ∧
          P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P := by rfl

/-- Existential characterization of `IsStructuralMarkov D P`. -/
theorem isStructuralMarkov_iff {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} {P : Measure (∀ v, 𝒳 v)} :
    IsStructuralMarkov D P ↔
      ∃ (hD : D.IsAcyclic) (Ω : Type (max u w)) (_ : MeasurableSpace Ω) (P₀ : Measure Ω)
        (_ : IsProbabilityMeasure P₀) (ℰ : V → Type (max u w)) (_ : ∀ v, MeasurableSpace (ℰ v))
        (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ),
        iIndepFun E P₀ ∧ (∀ v, Measurable (E v)) ∧
          P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P := by rw [isStructuralMarkov_def]

/-- Every graph supporting a structural Markov distribution is acyclic. -/
theorem IsStructuralMarkov.isAcyclic {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} {P : Measure (∀ v, 𝒳 v)}
    (h : IsStructuralMarkov D P) : D.IsAcyclic := h.1

/-- Every structural Markov measure is a probability measure. -/
theorem IsStructuralMarkov.isProbabilityMeasure {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} {P : Measure (∀ v, 𝒳 v)}
    (h : IsStructuralMarkov D P) : IsProbabilityMeasure P := by
  rcases h with ⟨hD, Ω, mΩ, P₀, hP₀, ℰ, mℰ, E, M, -, hE, rfl⟩
  exact ⟨by rw [Measure.map_apply (M.measurable_eval_comp hD hE) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma isStructuralMarkov_of_equiv {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} (hD : D.IsAcyclic)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type*} [mℰ : ∀ v, MeasurableSpace (ℰ v)]
    {ℰ' : V → Type (max u w)} (φ : ∀ v, ℰ v ≃ ℰ' v)
    (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ)
    (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {P : Measure (∀ v, 𝒳 v)} (hP : P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P) :
    IsStructuralMarkov D P := by
  let _ : ∀ v, MeasurableSpace (ℰ' v) := fun v ↦ MeasurableSpace.map (φ v) (mℰ v)
  have hφ_meas : ∀ v, Measurable (φ v) := fun _ _ hs ↦ hs
  have hφ_symm_meas : ∀ v, Measurable (φ v).symm := fun v s hs ↦ by
    change MeasurableSet[mℰ v] ((φ v) ⁻¹' ((φ v).symm ⁻¹' s))
    simpa [Set.preimage_preimage] using hs
  let Ω' : Type (max u w) := ∀ v : V, ℰ' v
  let Φ : Ω → Ω' := fun ω v ↦ φ v (E v ω)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun v ↦ (hφ_meas v).comp (hE v)
  let P₀' : Measure Ω' := P₀.map Φ
  have hP₀' : IsProbabilityMeasure P₀' :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let E' : ∀ v, Ω' → ℰ' v := fun v ω' ↦ ω' v
  have hE' : ∀ v, Measurable (E' v) := fun v ↦ measurable_pi_apply v
  have hIndep' : iIndepFun E' P₀' := by
    rw [iIndepFun_iff] at hIndep ⊢
    intro s f hf
    have hf_meas : ∀ i ∈ s, MeasurableSet (f i) := fun i hi ↦ (hE' i).comap_le (f i) (hf i hi)
    rw [Measure.map_apply hΦ (Finset.measurableSet_biInter s hf_meas), Set.preimage_iInter₂]
    have hpre : ∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (E i) (mℰ i)] (Φ ⁻¹' f i) := by
      intro i hi; rcases hf i hi with ⟨t, ht, hft⟩; exact ⟨(φ i) ⁻¹' t, ht, by rw [← hft]; rfl⟩
    rw [hIndep s hpre]
    exact Finset.prod_congr rfl fun i hi ↦ (Measure.map_apply hΦ (hf_meas i hi)).symm
  let M' : StructuralMechanism D 𝒳 ℰ' :=
    { mech := fun v pa ε' ↦ M.mech v pa ((φ v).symm ε')
      measurable_mech := fun v ↦
        (M.measurable_mech v).comp (measurable_fst.prodMk ((hφ_symm_meas v).comp measurable_snd)) }
  have heval : ∀ ω : Ω, M'.eval hD (Φ ω) = M.eval hD (fun v ↦ E v ω) := fun ω ↦ by
    symm
    refine M'.eq_eval_of_isSolution hD fun v ↦ ?_
    change M.eval hD (fun w ↦ E w ω) v = M.mech v (fun u ↦ M.eval hD (fun w ↦ E w ω) u.val)
      ((φ v).symm (φ v (E v ω)))
    rw [Equiv.symm_apply_apply]
    exact M.eval_apply hD (fun w ↦ E w ω) v
  refine ⟨hD, Ω', inferInstance, P₀', hP₀', ℰ', inferInstance, E', M', hIndep', hE', ?_⟩
  rw [Measure.map_map (M'.measurable_eval hD) hΦ]
  convert hP using 2; funext ω; exact heval ω

/-- Universe-polymorphic constructor for `IsStructuralMarkov` accepting any sample space
`Ω : Type*` and exogenous noise family `ℰ : V → Type (max u w)`. -/
theorem IsStructuralMarkov.of_model {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} (hD : D.IsAcyclic)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type (max u w)} [∀ v, MeasurableSpace (ℰ v)]
    (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ)
    (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {P : Measure (∀ v, 𝒳 v)} (hP : P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P) :
    IsStructuralMarkov D P :=
  isStructuralMarkov_of_equiv hD P₀ (fun _ ↦ Equiv.refl _) E M hIndep hE hP

/-- Universe-polymorphic constructor for `IsStructuralMarkov` accepting any sample space
`Ω : Type*` and `Type 0`-valued exogenous noise spaces `ℰ : V → Type` (such as `ℝ`, `Bool`, or
`ℕ → Bool`). -/
theorem IsStructuralMarkov.of_type0_noise {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} (hD : D.IsAcyclic)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type} [∀ v, MeasurableSpace (ℰ v)]
    (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ)
    (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {P : Measure (∀ v, 𝒳 v)} (hP : P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P) :
    IsStructuralMarkov D P :=
  isStructuralMarkov_of_equiv hD P₀ (fun _ ↦ Equiv.ulift.{max u w}.symm) E M hIndep hE hP

/-- Universe-polymorphic constructor for `IsStructuralMarkov` accepting any sample space
`Ω : Type*` and exogenous noise spaces `ℰ : V → Type w` in the state universe `w`. -/
theorem IsStructuralMarkov.of_state_noise {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D : Digraph V} (hD : D.IsAcyclic)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type w} [∀ v, MeasurableSpace (ℰ v)]
    (E : ∀ v, Ω → ℰ v) (M : StructuralMechanism D 𝒳 ℰ)
    (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {P : Measure (∀ v, 𝒳 v)} (hP : P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω)) = P) :
    IsStructuralMarkov D P :=
  isStructuralMarkov_of_equiv hD P₀ (fun _ ↦ Equiv.ulift.{u}.symm) E M hIndep hE hP

/-- Spanning-subdigraph monotonicity of `IsStructuralMarkov`: if `D₁ ≤ D₂` and `D₂` is acyclic,
every distribution structural Markov over `D₁` is also structural Markov over `D₂`. -/
theorem IsStructuralMarkov.mono {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (hD₂ : D₂.IsAcyclic)
    {P : Measure (∀ v, 𝒳 v)} (h : IsStructuralMarkov D₁ P) :
    IsStructuralMarkov D₂ P := by
  rcases h with ⟨hD₁, Ω, mΩ, P₀, hP₀, ℰ, mℰ, E, M, hIndep, hE, rfl⟩
  let M₂ : StructuralMechanism D₂ 𝒳 ℰ :=
    { mech := fun v pa ε ↦ M.mech v (fun u ↦ pa ⟨u.val, hle u.property⟩) ε
      measurable_mech := fun v ↦
        (M.measurable_mech v).comp <|
          (measurable_pi_iff.mpr fun u ↦
            (measurable_pi_apply
                (⟨u.val, hle u.property⟩ : D₂.inNeighborSet v)).comp measurable_fst).prodMk
            measurable_snd }
  refine ⟨hD₂, Ω, mΩ, P₀, hP₀, ℰ, mℰ, E, M₂, hIndep, hE, ?_⟩
  congr 1; funext ω
  exact (StructuralMechanism.eq_eval_of_isSolution hD₂ fun v ↦ M.eval_apply hD₁ _ v).symm

/-- On the empty digraph `⊥ : Digraph V`, every structural Markov distribution makes the
coordinate projections mutually independent (`iIndepFun`). -/
theorem IsStructuralMarkov.iIndepFun_bot {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {P : Measure (∀ v, 𝒳 v)}
    (h : IsStructuralMarkov (⊥ : Digraph V) P) :
    iIndepFun (fun v (x : ∀ w, 𝒳 w) ↦ x v) P := by
  rcases h with ⟨hD, Ω, mΩ, P₀, hP₀, ℰ, mℰ, E, M, hIndep, hE, rfl⟩
  let g : ∀ v, ℰ v → 𝒳 v := fun v ε ↦ M.mech v (fun u ↦ u.property.elim) ε
  have hg : ∀ v, Measurable (g v) := fun v ↦
    (M.measurable_mech v).comp
        ((measurable_pi_iff.mpr fun u ↦ u.property.elim).prodMk measurable_id)
  have hcomp : iIndepFun (fun v ω ↦ g v (E v ω)) P₀ := hIndep.comp g hg
  have heval : ∀ ω v, M.eval hD (fun w ↦ E w ω) v = g v (E v ω) := fun ω v ↦ by
    rw [M.eval_apply]; congr 1; funext u; exact u.property.elim
  let Ψ : Ω → ∀ v, 𝒳 v := fun ω ↦ M.eval hD (fun w ↦ E w ω)
  have hΨ : Measurable Ψ := M.measurable_eval_comp hD hE
  rw [iIndepFun_iff] at hcomp ⊢
  intro s f hf
  have hf_meas : ∀ i ∈ s, MeasurableSet (f i) :=
    fun i hi ↦ (measurable_pi_apply i).comap_le (f i) (hf i hi)
  rw [Measure.map_apply hΨ (Finset.measurableSet_biInter s hf_meas), Set.preimage_iInter₂]
  have hpre : ∀ i ∈ s,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ g i (E i ω)) inferInstance] (Ψ ⁻¹' f i) := by
    intro i hi; rcases hf i hi with ⟨t, ht, hft⟩
    refine ⟨t, ht, ?_⟩; rw [← hft]; ext ω
    change g i (E i ω) ∈ t ↔ M.eval hD (fun w ↦ E w ω) i ∈ t; rw [heval ω i]
  rw [hcomp s hpre]
  exact Finset.prod_congr rfl fun i hi ↦ (Measure.map_apply hΨ (hf_meas i hi)).symm

end StructuralMarkov

/-! ### 4. Interactive conditional independence and the fixing kernel identity -/

section InteractiveCondIndep
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On a probability space, conditional independence of `m₁` and `m₂` given the trivial
$\sigma$-algebra `⊥` is equivalent to unconditional independence `Indep m₁ m₂ P₀`. -/
theorem subsigmaCondIndep_bot_iff_indep {P₀ : @Measure Ω mΩ} [IsProbabilityMeasure P₀]
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    SubsigmaCondIndep ⊥ m₁ m₂ P₀ ↔ @Indep Ω m₁ m₂ mΩ P₀ := by
  rw [subsigmaCondIndep_iff, @Indep_iff Ω m₁ m₂ mΩ P₀]
  have h_bot : ∀ s : Set Ω, MeasurableSet[mΩ] s →
      P₀[s.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ (P₀ s).toReal := fun s hs ↦ by
    rw [condExp_bot]
    have h_int : ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂P₀ = (P₀ s).toReal := by
      change ∫ x, s.indicator 1 x ∂P₀ = (P₀ s).toReal
      simpa [Measure.real] using @integral_indicator_one Ω mΩ P₀ s hs
    simp [h_int]
  constructor
  · intro h t₁ t₂ ht₁ ht₂
    have hae := h ht₁ ht₂
    rw [h_bot (t₁ ∩ t₂) ((hm₁ _ ht₁).inter (hm₂ _ ht₂)), h_bot t₁ (hm₁ _ ht₁),
      h_bot t₂ (hm₂ _ ht₂)] at hae
    have _ : (ae P₀).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P₀)
    obtain ⟨_, hω⟩ := hae.exists
    dsimp only [Pi.mul_apply] at hω; rw [← ENNReal.toReal_mul] at hω
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P₀ _)
      (ENNReal.mul_ne_top (measure_ne_top P₀ _) (measure_ne_top P₀ _))).mp hω
  · intro h t₁ ht₁ t₂ ht₂
    rw [h_bot (t₁ ∩ t₂) ((hm₁ _ ht₁).inter (hm₂ _ ht₂)), h_bot t₁ (hm₁ _ ht₁),
      h_bot t₂ (hm₂ _ ht₂)]
    exact Filter.EventuallyEq.of_eq (funext fun _ ↦ by
      simp [Pi.mul_apply, h t₁ t₂ ht₁ ht₂, ENNReal.toReal_mul])

/-- Left conditioning absorption: if `SubsigmaCondIndep m' m₁ m₂ μ`, then `m' ⊔ m₁` remains
conditionally independent of `m₂` given `m'`. -/
theorem SubsigmaCondIndep.sup_self_left {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h : SubsigmaCondIndep m' m₁ m₂ μ) : SubsigmaCondIndep m' (m' ⊔ m₁) m₂ μ :=
  SubsigmaCondIndep.sup_left hm' hm' hm₁ hm₂
    (subsigmaCondIndep_of_le_left hm' le_rfl hm₂) (by simpa only [sup_idem] using h)

/-- Right conditioning absorption: if `SubsigmaCondIndep m' m₁ m₂ μ`, then `m₁` remains
conditionally independent of `m' ⊔ m₂` given `m'`. -/
theorem SubsigmaCondIndep.sup_self_right {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h : SubsigmaCondIndep m' m₁ m₂ μ) : SubsigmaCondIndep m' m₁ (m' ⊔ m₂) μ :=
  (h.symm.sup_self_left hm' hm₂ hm₁).symm

/-- Single-step interactive conditioning: if `SubsigmaCondIndep m' m₁ m₂ μ` and a sub-$\sigma$-
algebra `n ≤ mΩ` satisfies either `n ≤ m' ⊔ m₁` or `n ≤ m' ⊔ m₂`, then
`SubsigmaCondIndep (m' ⊔ n) m₁ m₂ μ`. -/
theorem SubsigmaCondIndep.sup_cond_of_le {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {m' m₁ m₂ n : MeasurableSpace Ω} (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hn : n ≤ mΩ) (h : SubsigmaCondIndep m' m₁ m₂ μ) (hstep : n ≤ m' ⊔ m₁ ∨ n ≤ m' ⊔ m₂) :
    SubsigmaCondIndep (m' ⊔ n) m₁ m₂ μ := by
  rcases hstep with hn₁ | hn₂
  · exact (((h.sup_self_left hm' hm₁ hm₂).mono_left
      (sup_le le_sup_right hn₁)).symm.weak_union_sup hm' hm₂ hm₁ hn).symm
  · exact ((h.sup_self_right hm' hm₁ hm₂).mono_right
      (sup_le le_sup_right hn₂)).weak_union_sup hm' hm₁ hm₂ hn

/-- **Interactive conditional independence lemma**: if `ℱ₁, ℱ₂ ≤ mΩ` are unconditionally
independent under a probability measure `P₀`, and `𝒢 : ℕ → MeasurableSpace Ω` starts at `𝒢 0 = ⊥`
and evolves via `𝒢 (k + 1) = 𝒢 k ⊔ m k` where each `m k ≤ mΩ` satisfies either
`m k ≤ 𝒢 k ⊔ ℱ₁` or `m k ≤ 𝒢 k ⊔ ℱ₂`, then `SubsigmaCondIndep (𝒢 n) ℱ₁ ℱ₂ P₀` for every `n`. -/
theorem subsigmaCondIndep_of_interactive_seq {P₀ : @Measure Ω mΩ} [IsProbabilityMeasure P₀]
    {ℱ₁ ℱ₂ : MeasurableSpace Ω} (hℱ₁ : ℱ₁ ≤ mΩ) (hℱ₂ : ℱ₂ ≤ mΩ)
    (hIndep : @Indep Ω ℱ₁ ℱ₂ mΩ P₀)
    {𝒢 m : ℕ → MeasurableSpace Ω} {n : ℕ} (h𝒢₀ : 𝒢 0 = ⊥)
    (h𝒢_succ : ∀ k, k < n → 𝒢 (k + 1) = 𝒢 k ⊔ m k)
    (hm_le : ∀ k, k < n → m k ≤ mΩ)
    (hstep : ∀ k, k < n → m k ≤ 𝒢 k ⊔ ℱ₁ ∨ m k ≤ 𝒢 k ⊔ ℱ₂) :
    SubsigmaCondIndep (𝒢 n) ℱ₁ ℱ₂ P₀ := by
  have haux : ∀ k, k ≤ n → 𝒢 k ≤ mΩ ∧ SubsigmaCondIndep (𝒢 k) ℱ₁ ℱ₂ P₀ := by
    intro k hk; induction k with
    | zero => rw [h𝒢₀]; exact ⟨bot_le, (subsigmaCondIndep_bot_iff_indep hℱ₁ hℱ₂).mpr hIndep⟩
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      obtain ⟨h𝒢k, hCIk⟩ := ih (le_of_lt hkn); rw [h𝒢_succ k hkn]
      exact ⟨sup_le h𝒢k (hm_le k hkn),
        hCIk.sup_cond_of_le h𝒢k hℱ₁ hℱ₂ (hm_le k hkn) (hstep k hkn)⟩
  exact (haux n le_rfl).2

end InteractiveCondIndep

namespace StructuralMechanism

private lemma isAncestralSet_compl_descendantSet {V : Type*} {D : Digraph V} (S : Set V) :
    D.IsAncestralSet (D.descendantSet S)ᶜ :=
  fun _ _ huv hv ⟨s, hs, hsu⟩ ↦ hv ⟨s, hs, hsu.tail huv⟩

private lemma inNeighborSet_subset_compl_descendantSet {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) (r : V) : D.inNeighborSet r ⊆ (D.descendantSet {r})ᶜ := by
  intro u hu ⟨s, hs, hsu⟩
  have hsr : s = r := Set.mem_singleton_iff.mp hs; subst hsr
  exact hD s (TransGen.tail' hsu hu)

private lemma comap_prodMk_eq_sup {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) :
    MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance =
      MeasurableSpace.comap f mα ⊔ MeasurableSpace.comap g mβ := by
  change MeasurableSpace.comap (fun ω ↦ (f ω, g ω))
    (MeasurableSpace.comap Prod.fst mα ⊔ MeasurableSpace.comap Prod.snd mβ) = _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]; rfl

private lemma measurable_mech_of_measurable_sub {V : Type*} {D : Digraph V}
    {𝒳 : V → Type*} {ℰ : V → Type*} [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)]
    (M : StructuralMechanism D 𝒳 ℰ) (v : V) {Ω : Type*} (m : MeasurableSpace Ω)
    {pa : ∀ u : D.inNeighborSet v, Ω → 𝒳 u.val} {ε : Ω → ℰ v}
    (hpa : ∀ u, Measurable[m] (pa u)) (hε : Measurable[m] ε) :
    Measurable[m] (fun ω ↦ M.mech v (fun u ↦ pa u ω) (ε ω)) := by
  let _ : MeasurableSpace Ω := m
  exact M.measurable_mech_comp v (measurable_pi_iff.mpr hpa) hε

section BipartitionAndFixing
variable {V : Type*} [Finite V] {D : Digraph V} {𝒳 : V → Type*} {ℰ : V → Type*}
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **DAG bipartition conditional independence**: for any structural mechanism `M` on a finite
acyclic digraph `D`, mutually independent measurable exogenous noises `E`, vertex subset `V₁`, and
`D`-ancestral vertex set `N`, the exogenous noise sub-$\sigma$-algebras over `V₁` and `V₁ᶜ` remain
conditionally independent given the evaluated state vector on `N`. -/
theorem subsigmaCondIndep_ancestral_bipartition (M : StructuralMechanism D 𝒳 ℰ)
    (hD : D.IsAcyclic) {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    (V₁ : Set V) {N : Set V} (hN : D.IsAncestralSet N) :
    SubsigmaCondIndep
      (MeasurableSpace.comap (fun ω (u : N) ↦ M.eval hD (fun v ↦ E v ω) u.val) inferInstance)
      (⨆ v ∈ V₁, MeasurableSpace.comap (E v) inferInstance)
      (⨆ v ∈ V₁ᶜ, MeasurableSpace.comap (E v) inferInstance) P₀ := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  let X : ∀ v, Ω → 𝒳 v := fun v ω ↦ M.eval hD (fun w ↦ E w ω) v
  have hX : ∀ v, Measurable (X v) := fun v ↦
    (measurable_pi_apply v).comp (M.measurable_eval_comp hD hE)
  have hℱ₁_le : TauCeti.Probability.blockSigma E V₁ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le V₁ fun v _ ↦ hE v
  have hℱ₂_le : TauCeti.Probability.blockSigma E V₁ᶜ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le V₁ᶜ fun v _ ↦ hE v
  have hℱ_indep : Indep (TauCeti.Probability.blockSigma E V₁)
      (TauCeti.Probability.blockSigma E V₁ᶜ) P₀ :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hIndep hE disjoint_compl_right
  let n := Fintype.card V
  let Nk : ℕ → Set V := fun k ↦ {v ∈ N | (σ v : ℕ) < k}
  let 𝒢 : ℕ → MeasurableSpace Ω := fun k ↦ TauCeti.Probability.blockSigma X (Nk k)
  let m : ℕ → MeasurableSpace Ω := fun k ↦
    if hk : k < n then TauCeti.Probability.blockSigma X ({σ.symm ⟨k, hk⟩} ∩ N) else ⊥
  have h𝒢₀ : 𝒢 0 = ⊥ := by
    have h0 : Nk 0 = ∅ := by ext v; simp [Nk]
    simp [𝒢, h0, TauCeti.Probability.blockSigma_empty]
  have hNk_succ : ∀ k (hk : k < n), Nk (k + 1) = Nk k ∪ ({σ.symm ⟨k, hk⟩} ∩ N) := fun k hk ↦ by
    ext v
    simp only [Nk, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hvN, hlt⟩ ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact .inl ⟨hvN, hlt'⟩
      · exact .inr ⟨σ.injective ((σ.apply_symm_apply _).symm ▸ Fin.ext heq), hvN⟩
    · rintro (⟨hvN, hlt⟩ | ⟨rfl, hvN⟩)
      · exact ⟨hvN, Nat.lt_succ_of_lt hlt⟩
      · simp [hvN]
  have h𝒢_succ : ∀ k, k < n → 𝒢 (k + 1) = 𝒢 k ⊔ m k := fun k hk ↦ by
    simp only [𝒢, m, hk, ↓reduceDIte, hNk_succ k hk, blockSigma_union]
  have hm_le : ∀ k, k < n → m k ≤ mΩ := fun k hk ↦ by
    simp only [m, hk, ↓reduceDIte]; exact TauCeti.Probability.blockSigma_le _ fun v _ ↦ hX v
  have hstep : ∀ k, k < n →
      m k ≤ 𝒢 k ⊔ TauCeti.Probability.blockSigma E V₁ ∨
        m k ≤ 𝒢 k ⊔ TauCeti.Probability.blockSigma E V₁ᶜ := fun k hk ↦ by
    simp only [m, hk, ↓reduceDIte]
    set v := σ.symm ⟨k, hk⟩
    have hv_val : (σ v : ℕ) = k := by simp [v]
    by_cases hvN : v ∈ N
    · have hpa_meas : ∀ u : D.inNeighborSet v, Measurable[𝒢 k] (X u.val) := fun u ↦ by
        refine TauCeti.Probability.blockSigma_le_iff.mp le_rfl u.val ⟨hN u.property hvN, ?_⟩
        have hlt : σ u.val < σ v := hσ u.property; omega
      have hX_eq : X v = fun ω ↦ M.mech v (fun u ↦ X u.val ω) (E v ω) :=
        funext fun ω ↦ M.eval_apply hD _ v
      by_cases hv₁ : v ∈ V₁
      · refine .inl (TauCeti.Probability.blockSigma_le_iff.mpr fun w hw ↦ ?_)
        have hwv : w = v := Set.mem_singleton_iff.mp hw.1; subst hwv; rw [hX_eq]
        exact M.measurable_mech_of_measurable_sub v (𝒢 k ⊔ TauCeti.Probability.blockSigma E V₁)
          (fun u ↦ (hpa_meas u).mono le_sup_left le_rfl)
          ((TauCeti.Probability.blockSigma_le_iff.mp le_rfl v hv₁).mono le_sup_right le_rfl)
      · refine .inr (TauCeti.Probability.blockSigma_le_iff.mpr fun w hw ↦ ?_)
        have hwv : w = v := Set.mem_singleton_iff.mp hw.1; subst hwv; rw [hX_eq]
        exact M.measurable_mech_of_measurable_sub v (𝒢 k ⊔ TauCeti.Probability.blockSigma E V₁ᶜ)
          (fun u ↦ (hpa_meas u).mono le_sup_left le_rfl)
          ((TauCeti.Probability.blockSigma_le_iff.mp le_rfl v hv₁).mono le_sup_right le_rfl)
    · have hempty : ({v} ∩ N : Set V) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl; exact hvN
      rw [hempty, TauCeti.Probability.blockSigma_empty]; exact .inl bot_le
  have hCI := subsigmaCondIndep_of_interactive_seq hℱ₁_le hℱ₂_le hℱ_indep h𝒢₀ h𝒢_succ hm_le hstep
  have hNn : Nk n = N := by ext v; simp [Nk, n]
  dsimp only [𝒢] at hCI
  rw [hNn, TauCeti.Probability.blockSigma_eq_comap_restrict X N,
    TauCeti.Probability.blockSigma_def E V₁, TauCeti.Probability.blockSigma_def E V₁ᶜ] at hCI
  exact hCI

/-- Interventional Markov kernel `κ : Kernel (𝒳 r) (∀ u : ({r}ᶜ : Set V), 𝒳 u.1)` mapping each
clamped value `x_r : 𝒳 r` to the interventional law of the remaining coordinates `{r}ᶜ` under `P₀`
in `M.intervene {r} (singletonConfig r x_r)`. -/
noncomputable def fixingKernel (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (P₀ : Measure Ω) (E : ∀ v, Ω → ℰ v) (hE : ∀ v, Measurable (E v)) (r : V) :
    Kernel (𝒳 r) (∀ u : ({r}ᶜ : Set V), 𝒳 u.val) :=
  Kernel.deterministic
    (fun p : 𝒳 r × Ω ↦ fun u : ({r}ᶜ : Set V) ↦
      (M.intervene {r} (singletonConfig r p.1)).eval
        (hD.deleteInEdges {r}) (fun v ↦ E v p.2) u.val)
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.val).comp <|
      (M.measurable_eval_intervene_singleton hD r).comp <|
        measurable_fst.prodMk ((measurable_pi_iff.mpr hE).comp measurable_snd))
    ∘ₖ (Kernel.id ×ₖ Kernel.const (𝒳 r) P₀)

/-- `M.fixingKernel` is a Markov kernel whenever `P₀` is a probability measure. -/
instance instIsMarkovKernelFixingKernel (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (E : ∀ v, Ω → ℰ v) (hE : ∀ v, Measurable (E v)) (r : V) :
    IsMarkovKernel (M.fixingKernel hD P₀ E hE r) := by
  dsimp only [fixingKernel]; infer_instance

/-- Pointwise evaluation of `M.fixingKernel` at `x_r : 𝒳 r` as the interventional pushforward law
on `{r}ᶜ`. -/
@[simp, grind =]
theorem fixingKernel_apply (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    (P₀ : Measure Ω) [SFinite P₀]
    (E : ∀ v, Ω → ℰ v) (hE : ∀ v, Measurable (E v)) (r : V) (x_r : 𝒳 r) :
    M.fixingKernel hD P₀ E hE r x_r =
      P₀.map (fun ω (u : ({r}ᶜ : Set V)) ↦
        (M.intervene {r} (singletonConfig r x_r)).eval
          (hD.deleteInEdges {r}) (fun v ↦ E v ω) u.val) := by
  have hF : Measurable (fun p : 𝒳 r × Ω ↦ fun u : ({r}ᶜ : Set V) ↦
      (M.intervene {r} (singletonConfig r p.1)).eval
        (hD.deleteInEdges {r}) (fun v ↦ E v p.2) u.val) :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.val).comp <|
      (M.measurable_eval_intervene_singleton hD r).comp <|
        measurable_fst.prodMk ((measurable_pi_iff.mpr hE).comp measurable_snd)
  dsimp only [fixingKernel]
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hF, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hF measurable_prodMk_left]; rfl

/-- **Unconditional independence of a root-independent vertex from non-descendants and
complementary exogenous noises**: if `r ∈ V₁` and `X_r` is independent of `X_N` for
`N = (D.descendantSet {r})ᶜ`, then `X_r` is unconditionally independent of the joint pair
`(X_N, E_{V₁ᶜ})` under `P₀`. -/
theorem indepFun_eval_nonDescendant_and_compl_noise (M : StructuralMechanism D 𝒳 ℰ)
    (hD : D.IsAcyclic) {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {V₁ : Set V} {r : V} (hr : r ∈ V₁)
    (hIndep_r : IndepFun (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)
      (fun ω (u : ((D.descendantSet {r})ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) P₀) :
    IndepFun (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)
      (fun ω ↦ (fun (u : ((D.descendantSet {r})ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val,
        fun (v : (V₁ᶜ : Set V)) ↦ E v ω)) P₀ := by
  set N : Set V := (D.descendantSet {r})ᶜ
  let Xr : Ω → 𝒳 r := fun ω ↦ M.eval hD (fun v ↦ E v ω) r
  let XN : Ω → ∀ u : N, 𝒳 u.val := fun ω u ↦ M.eval hD (fun v ↦ E v ω) u.val
  let EV₂ : Ω → ∀ v : (V₁ᶜ : Set V), ℰ v.val := fun ω v ↦ E v.val ω
  have hXr_meas : Measurable Xr := (measurable_pi_apply r).comp (M.measurable_eval_comp hD hE)
  have hXN_meas : Measurable XN := measurable_pi_iff.mpr fun u ↦
    (measurable_pi_apply u.val).comp (M.measurable_eval_comp hD hE)
  have hmr_le : MeasurableSpace.comap Xr inferInstance ≤ mΩ := hXr_meas.comap_le
  have hmN_le : MeasurableSpace.comap XN inferInstance ≤ mΩ := hXN_meas.comap_le
  have hℱ₁_le : (⨆ v ∈ V₁, MeasurableSpace.comap (E v) inferInstance) ≤ mΩ := by
    rw [← TauCeti.Probability.blockSigma_def]
    exact TauCeti.Probability.blockSigma_le V₁ fun v _ ↦ hE v
  have hℱ₂_le : (⨆ v ∈ V₁ᶜ, MeasurableSpace.comap (E v) inferInstance) ≤ mΩ := by
    rw [← TauCeti.Probability.blockSigma_def]
    exact TauCeti.Probability.blockSigma_le V₁ᶜ fun v _ ↦ hE v
  have hCI_bipart := M.subsigmaCondIndep_ancestral_bipartition hD hIndep hE V₁
    (isAncestralSet_compl_descendantSet {r})
  have hmr_sub : MeasurableSpace.comap Xr inferInstance ≤
      MeasurableSpace.comap XN inferInstance ⊔
        (⨆ v ∈ V₁, MeasurableSpace.comap (E v) inferInstance) := by
    have hpa : ∀ u : D.inNeighborSet r, u.val ∈ N :=
      fun u ↦ inNeighborSet_subset_compl_descendantSet hD r u.property
    have hXr_eq : Xr = fun ω ↦ M.mech r (fun u ↦ XN ω ⟨u.val, hpa u⟩) (E r ω) :=
      funext fun ω ↦ M.eval_apply hD _ r
    have hpa_m : ∀ u : D.inNeighborSet r,
        Measurable[MeasurableSpace.comap XN inferInstance] (fun ω ↦ XN ω ⟨u.val, hpa u⟩) :=
      fun u ↦ @Measurable.comp Ω _ _ (MeasurableSpace.comap XN inferInstance) _ _ _ _
        (measurable_pi_apply (⟨u.val, hpa u⟩ : N)) (Measurable.of_comap_le le_rfl)
    have hEr_m : Measurable[⨆ v ∈ V₁, MeasurableSpace.comap (E v) inferInstance] (E r) :=
      Measurable.of_comap_le (le_biSup (fun v ↦ MeasurableSpace.comap (E v) inferInstance) hr)
    have hXr_m : Measurable[MeasurableSpace.comap XN inferInstance ⊔
        (⨆ v ∈ V₁, MeasurableSpace.comap (E v) inferInstance)] Xr := by
      rw [hXr_eq]
      exact M.measurable_mech_of_measurable_sub r _
        (fun u ↦ (hpa_m u).mono le_sup_left le_rfl) (hEr_m.mono le_sup_right le_rfl)
    exact hXr_m.comap_le
  have hCI_r := (hCI_bipart.sup_self_left hmN_le hℱ₁_le hℱ₂_le).mono_left hmr_sub
  have hCI_base := (subsigmaCondIndep_bot_iff_indep hmr_le hmN_le).mpr
    (IndepFun_iff_Indep Xr XN P₀ |>.mp hIndep_r)
  have hCI_join := SubsigmaCondIndep.sup_right bot_le hmr_le hmN_le hℱ₂_le hCI_base
    (by simpa only [sup_bot_eq] using hCI_r)
  have hIndep_sup := (subsigmaCondIndep_bot_iff_indep hmr_le (sup_le hmN_le hℱ₂_le)).mp hCI_join
  have hℱ₂_eq : (⨆ v ∈ V₁ᶜ, MeasurableSpace.comap (E v) inferInstance) =
      MeasurableSpace.comap EV₂ inferInstance := by
    dsimp only [EV₂]
    rw [← TauCeti.Probability.blockSigma_def, TauCeti.Probability.blockSigma_eq_comap_restrict]
  rw [IndepFun_iff_Indep, comap_prodMk_eq_sup, ← hℱ₂_eq]
  exact hIndep_sup

/-- **Composition-product representation of the observational joint law via the fixing kernel**:
if `r ∈ V₁`, `D.descendantSet {r} \ {r} ⊆ V₁ᶜ`, and `X_r` is independent of `X_N` for
`N = (D.descendantSet {r})ᶜ`, then the observational joint distribution of `(X_r, X_{{r}ᶜ})`
equals `(P₀.map X_r) ⊗ₘ M.fixingKernel hD P₀ E hE r`. -/
theorem map_eval_prod_compl_eq_compProd_fixingKernel (M : StructuralMechanism D 𝒳 ℰ)
    (hD : D.IsAcyclic) {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {V₁ : Set V} {r : V} (hr : r ∈ V₁) (hM : D.descendantSet {r} \ {r} ⊆ V₁ᶜ)
    (hIndep_r : IndepFun (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)
      (fun ω (u : ((D.descendantSet {r})ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) P₀) :
    P₀.map (fun ω ↦ (M.eval hD (fun v ↦ E v ω) r,
      fun (u : ({r}ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val)) =
      (P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)) ⊗ₘ M.fixingKernel hD P₀ E hE r := by
  classical
  set N : Set V := (D.descendantSet {r})ᶜ
  let Ztype := (∀ u : N, 𝒳 u.val) × (∀ v : (V₁ᶜ : Set V), ℰ v.val)
  let Xr : Ω → 𝒳 r := fun ω ↦ M.eval hD (fun v ↦ E v ω) r
  let Z : Ω → Ztype := fun ω ↦
    (fun u : N ↦ M.eval hD (fun v ↦ E v ω) u.val, fun v : (V₁ᶜ : Set V) ↦ E v.val ω)
  have hXr : Measurable Xr := (measurable_pi_apply r).comp (M.measurable_eval_comp hD hE)
  have hZ : Measurable Z :=
    (measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply u.val).comp (M.measurable_eval_comp hD hE)).prodMk
      (measurable_pi_iff.mpr fun v ↦ hE v.val)
  have h_mem_V₁c : ∀ {w : V}, w ≠ r → w ∉ N → w ∈ V₁ᶜ :=
    fun hwr hwN ↦ hM ⟨not_not.mp hwN, hwr⟩
  let Ψ : 𝒳 r × Ztype → ∀ v : V, 𝒳 v := fun q ↦
    (wellFounded_adj_of_isAcyclic hD).fix (fun w rec ↦
      if hwr : w = r then Eq.ndrec q.1 hwr.symm
      else if hwN : w ∈ N then q.2.1 ⟨w, hwN⟩
      else M.mech w (fun u ↦ rec u.val u.property) (q.2.2 ⟨w, h_mem_V₁c hwr hwN⟩))
  have hΨ_eq : ∀ (q : 𝒳 r × Ztype) (w : V), Ψ q w =
      if hwr : w = r then Eq.ndrec q.1 hwr.symm
      else if hwN : w ∈ N then q.2.1 ⟨w, hwN⟩
      else M.mech w (fun u ↦ Ψ q u.val) (q.2.2 ⟨w, h_mem_V₁c hwr hwN⟩) :=
    fun q w ↦ WellFounded.fix_eq (wellFounded_adj_of_isAcyclic hD) _ w
  have hΨ_meas : Measurable Ψ := by
    rw [measurable_pi_iff]; intro v
    refine (wellFounded_adj_of_isAcyclic hD).induction
      (C := fun w ↦ Measurable (fun q ↦ Ψ q w)) v fun w ih ↦ ?_
    rw [show (fun q ↦ Ψ q w) = _ from funext fun q ↦ hΨ_eq q w]
    by_cases hwr : w = r
    · subst hwr; simp only [↓reduceDIte]; exact measurable_fst
    · simp only [hwr, ↓reduceDIte]; by_cases hwN : w ∈ N
      · simp only [hwN, ↓reduceDIte]
        exact (measurable_pi_apply (⟨w, hwN⟩ : N)).comp (measurable_fst.comp measurable_snd)
      · simp only [hwN, ↓reduceDIte]
        exact M.measurable_mech_comp w (measurable_pi_iff.mpr fun u ↦ ih u.val u.property)
          ((measurable_pi_apply (⟨w, h_mem_V₁c hwr hwN⟩ : (V₁ᶜ : Set V))).comp
            (measurable_snd.comp measurable_snd))
  have hΨ_do : ∀ (x_r : 𝒳 r) (ω : Ω) (v : V), Ψ (x_r, Z ω) v =
      (M.intervene {r} (singletonConfig r x_r)).eval
        (hD.deleteInEdges {r}) (fun w ↦ E w ω) v := fun x_r ω v ↦ by
    refine (wellFounded_adj_of_isAcyclic hD).induction
      (C := fun w ↦ Ψ (x_r, Z ω) w =
        (M.intervene {r} (singletonConfig r x_r)).eval
          (hD.deleteInEdges {r}) (fun u ↦ E u ω) w) v fun w ih ↦ ?_
    rw [hΨ_eq]; by_cases hwr : w = r
    · subst hwr; simp only [↓reduceDIte]
      rw [eval_intervene_of_mem M hD _ _ (Set.mem_singleton w), singletonConfig_apply]
    · simp only [hwr, ↓reduceDIte]; by_cases hwN : w ∈ N
      · simp only [hwN, ↓reduceDIte]
        exact (M.eval_intervene_singleton_eq_of_notMem_descendantSet hD x_r _ hwN).symm
      · simp only [hwN, ↓reduceDIte]
        have hwr' : w ∉ ({r} : Set V) := fun h ↦ hwr (Set.mem_singleton_iff.mp h)
        rw [eval_intervene_of_notMem M hD _ _ hwr']; congr 1; funext u; exact ih u.val u.property
  let Φ : 𝒳 r × Ztype → ∀ u : ({r}ᶜ : Set V), 𝒳 u.val := fun q u ↦ Ψ q u.val
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.val).comp hΨ_meas
  have hΦ_obs : ∀ ω : Ω,
      Φ (Xr ω, Z ω) = fun u : ({r}ᶜ : Set V) ↦ M.eval hD (fun v ↦ E v ω) u.val := fun ω ↦ by
    funext u; dsimp only [Φ]
    rw [hΨ_do (Xr ω) ω u.val, M.eval_intervene_singleton_self hD r (fun v ↦ E v ω)]
  have hprod_law : P₀.map (fun ω ↦ (Xr ω, Z ω)) = (P₀.map Xr).prod (P₀.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXr.aemeasurable hZ.aemeasurable).mp
      (M.indepFun_eval_nonDescendant_and_compl_noise hD hIndep hE hr hIndep_r)
  have hPair_meas : Measurable (fun q : 𝒳 r × Ztype ↦ (q.1, Φ q)) :=
    measurable_fst.prodMk hΦ_meas
  have h_lhs : P₀.map (fun ω ↦ (Xr ω, fun u : ({r}ᶜ : Set V) ↦ M.eval hD (fun v ↦ E v ω) u.val)) =
      ((P₀.map Xr).prod (P₀.map Z)).map (fun q ↦ (q.1, Φ q)) := by
    rw [← hprod_law, Measure.map_map hPair_meas (hXr.prodMk hZ)]
    congr 1; funext ω; exact Prod.ext rfl (hΦ_obs ω).symm
  rw [h_lhs]
  have _ : IsProbabilityMeasure (P₀.map Xr) :=
    ⟨by rw [Measure.map_apply hXr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P₀.map Z) :=
    ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  ext s hs
  rw [Measure.map_apply hPair_meas hs, Measure.prod_apply (hPair_meas hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun x_r ↦ ?_
  rw [fixingKernel_apply]
  have hslice_meas : Measurable (fun z : Ztype ↦ Φ (x_r, z)) :=
    hΦ_meas.comp (measurable_const.prodMk measurable_id)
  have h_do_eq : (fun ω (u : ({r}ᶜ : Set V)) ↦
      (M.intervene {r} (singletonConfig r x_r)).eval
        (hD.deleteInEdges {r}) (fun v ↦ E v ω) u.val) = (fun z ↦ Φ (x_r, z)) ∘ Z :=
    funext fun ω ↦ funext fun u ↦ (hΨ_do x_r ω u.val).symm
  rw [h_do_eq, ← Measure.map_map hslice_meas hZ,
    Measure.map_apply hslice_meas (measurable_prodMk_left hs)]; rfl

/-- **Almost-everywhere interventional fixing invariance**: on standard Borel state spaces, if
`r ∈ V₁`, `D.descendantSet {r} \ {r} ⊆ V₁ᶜ`, and `X_r` is independent of the remaining coordinates
`X_{{r}ᶜ}` under `P₀`, then for `(P₀.map X_r)`-almost every `x_r : 𝒳 r`, the interventional law
of `X_{{r}ᶜ}` under `do(X_r = x_r)` equals the observational law of `X_{{r}ᶜ}`. -/
theorem ae_eq_map_intervene_singleton_of_indepFun [∀ v, StandardBorelSpace (𝒳 v)]
    (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v))
    {V₁ : Set V} {r : V} (hr : r ∈ V₁) (hM : D.descendantSet {r} \ {r} ⊆ V₁ᶜ)
    (hIndep_compl : IndepFun (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)
      (fun ω (u : ({r}ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) P₀) :
    ∀ᵐ x_r ∂(P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)),
      P₀.map (fun ω (u : ({r}ᶜ : Set V)) ↦
        (M.intervene {r} (singletonConfig r x_r)).eval
          (hD.deleteInEdges {r}) (fun v ↦ E v ω) u.val) =
        P₀.map (fun ω (u : ({r}ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) := by
  let Xr : Ω → 𝒳 r := fun ω ↦ M.eval hD (fun v ↦ E v ω) r
  let Xc : Ω → ∀ u : ({r}ᶜ : Set V), 𝒳 u.val := fun ω u ↦ M.eval hD (fun v ↦ E v ω) u.val
  have hXr : Measurable Xr := (measurable_pi_apply r).comp (M.measurable_eval_comp hD hE)
  have hXc : Measurable Xc := measurable_pi_iff.mpr fun u ↦
    (measurable_pi_apply u.val).comp (M.measurable_eval_comp hD hE)
  have hN_sub : (D.descendantSet {r})ᶜ ⊆ ({r}ᶜ : Set V) :=
    fun u hu hur ↦ hu (Set.mem_singleton_iff.mp hur ▸ D.subset_descendantSet {r} rfl)
  let proj : (∀ u : ({r}ᶜ : Set V), 𝒳 u.val) → ∀ u : ((D.descendantSet {r})ᶜ : Set V), 𝒳 u.val :=
    fun f u ↦ f ⟨u.val, hN_sub u.property⟩
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨u.val, hN_sub u.property⟩ : ({r}ᶜ : Set V))
  have hIndep_N : IndepFun Xr
      (fun ω (u : ((D.descendantSet {r})ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) P₀ :=
    hIndep_compl.comp measurable_id hproj
  have h_compProd := M.map_eval_prod_compl_eq_compProd_fixingKernel hD hIndep hE hr hM hIndep_N
  have h_prod : P₀.map (fun ω ↦ (Xr ω, Xc ω)) = (P₀.map Xr).prod (P₀.map Xc) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXr.aemeasurable hXc.aemeasurable).mp hIndep_compl
  have _ : IsProbabilityMeasure (P₀.map Xr) :=
    ⟨by rw [Measure.map_apply hXr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P₀.map Xc) :=
    ⟨by rw [Measure.map_apply hXc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [h_prod, ← Measure.compProd_const] at h_compProd
  filter_upwards [Kernel.ae_eq_of_compProd_eq h_compProd.symm] with x_r hx_r
  simpa only [fixingKernel_apply, Kernel.const_apply] using hx_r

/-- Specialization of `ae_eq_map_intervene_singleton_of_indepFun` to `V₁ = {r}`: in a Markovian
structural model without latent noise sharing, independence of `X_r` from `X_{{r}ᶜ}` implies
almost-everywhere equality between the `do(X_r = x_r)` law and the observational law on `{r}ᶜ`. -/
theorem ae_eq_map_intervene_singleton_of_indepFun_self [∀ v, StandardBorelSpace (𝒳 v)]
    (M : StructuralMechanism D 𝒳 ℰ) (hD : D.IsAcyclic)
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} (hIndep : iIndepFun E P₀) (hE : ∀ v, Measurable (E v)) {r : V}
    (hIndep_compl : IndepFun (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)
      (fun ω (u : ({r}ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) P₀) :
    ∀ᵐ x_r ∂(P₀.map (fun ω ↦ M.eval hD (fun v ↦ E v ω) r)),
      P₀.map (fun ω (u : ({r}ᶜ : Set V)) ↦
        (M.intervene {r} (singletonConfig r x_r)).eval
          (hD.deleteInEdges {r}) (fun v ↦ E v ω) u.val) =
        P₀.map (fun ω (u : ({r}ᶜ : Set V)) ↦ M.eval hD (fun v ↦ E v ω) u.val) :=
  M.ae_eq_map_intervene_singleton_of_indepFun hD hIndep hE
    (Set.mem_singleton r) (fun _ h ↦ h.2) hIndep_compl

end BipartitionAndFixing
end StructuralMechanism

/-! ### 5. Concrete non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- The directed two-vertex DAG `0 → 1` on `Fin 2`. -/
def directedEdgeFinTwo : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

/-- Definitional equation for `directedEdgeFinTwo`. -/
lemma directedEdgeFinTwo_def : directedEdgeFinTwo = ⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ := by rfl

/-- Adjacency characterization for `directedEdgeFinTwo`. -/
@[simp, grind =]
theorem directedEdgeFinTwo_adj {u v : Fin 2} :
    directedEdgeFinTwo.Adj u v ↔ u = 0 ∧ v = 1 := by rw [directedEdgeFinTwo_def]

/-- `directedEdgeFinTwo` is acyclic. -/
theorem isAcyclic_directedEdgeFinTwo : directedEdgeFinTwo.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  exact ⟨inferInstance, by rintro u v ⟨rfl, rfl⟩; decide⟩

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [(by norm_num : (1 : ℝ≥0∞) + 1 = 2)]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The fair-coin diagonal probability measure
$\frac{1}{2}\delta_{(0, 0)} + \frac{1}{2}\delta_{(1, 1)}$ on `Fin 2 → Bool`, realizing perfect
correlation `x 0 = x 1`. -/
noncomputable def boolDiagMeasure : Measure (Fin 2 → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (fun _ ↦ false) + Measure.dirac (fun _ ↦ true))

/-- Definitional equation for `boolDiagMeasure`. -/
lemma boolDiagMeasure_def :
    boolDiagMeasure =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (fun _ ↦ false) + Measure.dirac (fun _ ↦ true)) := by rfl

/-- `boolDiagMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBoolDiagMeasure : IsProbabilityMeasure boolDiagMeasure := by
  refine ⟨?_⟩
  rw [boolDiagMeasure_def]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [(by norm_num : (1 : ℝ≥0∞) + 1 = 2)]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma map_diag_fairCoinMeasure :
    fairCoinMeasure.map (fun b (_ : Fin 2) ↦ b) = boolDiagMeasure := by
  have hf : Measurable (fun b : Bool ↦ fun _ : Fin 2 ↦ b) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  ext s hs
  rw [Measure.map_apply hf hs, fairCoinMeasure, boolDiagMeasure_def]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hf hs)]
  have h_ind : ∀ b : Bool, ((fun b : Bool ↦ fun _ : Fin 2 ↦ b) ⁻¹' s).indicator 1 b =
      s.indicator (1 : (Fin 2 → Bool) → ℝ≥0∞) (fun _ ↦ b) :=
    fun b ↦ by by_cases hb : (fun _ : Fin 2 ↦ b) ∈ s <;> simp [hb]
  rw [h_ind false, h_ind true]

/-- The perfectly correlated law `boolDiagMeasure` is structural Markov with respect to the
directed edge `0 → 1`. -/
theorem isStructuralMarkov_directedEdgeFinTwo_boolDiagMeasure :
    IsStructuralMarkov directedEdgeFinTwo boolDiagMeasure := by
  have _ : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P₀ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ fairCoinMeasure)
  let E : ∀ v : Fin 2, (Fin 2 → Bool) → Bool := fun v ω ↦ ω v
  have hE : ∀ v, Measurable (E v) := fun v ↦ measurable_pi_apply v
  have hIndep : iIndepFun E P₀ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let M : StructuralMechanism directedEdgeFinTwo (fun _ ↦ Bool) (fun _ ↦ Bool) :=
    { mech := fun v pa ε ↦ if hv : v = 1 then pa ⟨0, ⟨rfl, hv⟩⟩ else ε
      measurable_mech := fun _ ↦ Measurable.of_discrete }
  have heval : ∀ ω : Fin 2 → Bool,
      M.eval isAcyclic_directedEdgeFinTwo (fun v ↦ E v ω) = fun _ ↦ ω 0 := fun ω ↦
    (M.eq_eval_of_isSolution isAcyclic_directedEdgeFinTwo fun v ↦ by fin_cases v <;> rfl).symm
  refine IsStructuralMarkov.of_model isAcyclic_directedEdgeFinTwo P₀ E M hIndep hE ?_
  have hd : Measurable (fun b : Bool ↦ fun _ : Fin 2 ↦ b) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have h_eq : (fun ω ↦ M.eval isAcyclic_directedEdgeFinTwo (fun v ↦ E v ω)) =
      (fun b : Bool ↦ fun _ : Fin 2 ↦ b) ∘ (fun ω : Fin 2 → Bool ↦ ω 0) := funext heval
  rw [h_eq, ← Measure.map_map hd (measurable_pi_apply 0),
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) 0).map_eq,
    map_diag_fairCoinMeasure]

/-- On the empty two-vertex digraph `⊥ : Digraph (Fin 2)`, every structural Markov distribution
renders coordinate `0` independent of coordinate `1`. -/
theorem indepFun_of_isStructuralMarkov_bot_finTwo {𝒳 : Fin 2 → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] {P : Measure (∀ v, 𝒳 v)}
    (h : IsStructuralMarkov (⊥ : Digraph (Fin 2)) P) :
    IndepFun (fun x ↦ x 0) (fun x ↦ x 1) P :=
  h.iIndepFun_bot.indepFun (by decide : (0 : Fin 2) ≠ 1)

/-- Under `boolDiagMeasure`, coordinates `0` and `1` are not independent. -/
theorem not_indepFun_boolDiagMeasure :
    ¬ IndepFun (fun x : Fin 2 → Bool ↦ x 0) (fun x : Fin 2 → Bool ↦ x 1) boolDiagMeasure := by
  intro hind
  let s₀ : Set (Fin 2 → Bool) := (fun x ↦ x 0) ⁻¹' {true}
  let s₁ : Set (Fin 2 → Bool) := (fun x ↦ x 1) ⁻¹' {true}
  have hrect := (IndepFun_iff _ _ _).mp hind s₀ s₁
    ⟨{true}, MeasurableSet.of_discrete, rfl⟩ ⟨{true}, MeasurableSet.of_discrete, rfl⟩
  rw [boolDiagMeasure_def] at hrect
  simp only [s₀, s₁, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Bool.false_eq_true, and_self,
    not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, Pi.one_apply, zero_add,
    smul_eq_mul, mul_one] at hrect
  have hreal := congrArg ENNReal.toReal hrect
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal

/-- The diagonal law `boolDiagMeasure` is not structural Markov with respect to the empty
digraph `⊥ : Digraph (Fin 2)`. -/
theorem not_isStructuralMarkov_bot_boolDiagMeasure :
    ¬ IsStructuralMarkov (⊥ : Digraph (Fin 2)) boolDiagMeasure :=
  fun h ↦ not_indepFun_boolDiagMeasure (indepFun_of_isStructuralMarkov_bot_finTwo h)

end Witnesses
end ProbabilityTheory
