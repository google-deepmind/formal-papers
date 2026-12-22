module

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Dynamics.ReactionNetwork.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Euclidean Embedded Reaction Networks, Graphic Properties, and Deficiency Zero

Foundational theory for chemical reaction networks embedded as finite directed graphs in Euclidean
species space `σ → ℝ` (E-graphs):

1. **Euclidean reaction networks & graphic properties**: `Dynamics.EuclideanReactionNetwork σ`
   (`V : Finset (σ → ℝ)`, `E : Finset ((σ → ℝ) × (σ → ℝ))`, no self-loops or isolated complexes),
   `reactionVec`, `toDigraph`, `LinkageClass`, `linkageClassCount`, `SCC`, `IsTerminalSCC`,
   `IsStronglyConnectedLinkageClass`, `IsWeaklyReversible`, `IsConsistent`, and
   `IsWeaklyReversible.isConsistent`.
2. **Mass-action kinetics, bridges & steady states**: `HasPosRates`, `complexPower`,
   `massActionDrift`, `HasNatComplexes`, bridges `toMassActionNetwork`
   (into `ODE.MassActionNetwork`) and `toReactionNetwork` (into `Dynamics.ReactionNetwork`),
   `stoichiometricSubspace`, `stoichiometricCompatibilityClass`, `IsPosEquilibrium`, and
   `IsComplexBalancedEquilibrium`.
3. **Deficiency & deficiency-zero characterization**: `stoichiometricDim`, `deficiency`
   (`δ = |V| - ℓ - s`), `stoichiometricDim_add_linkageClassCount_le_card`,
   `deficiency_add_linkageClassCount_add_stoichiometricDim`, and `deficiency_eq_zero_iff`.
4. **Non-degenerate witnesses**: `euclideanReactionNetworkDeficiencyZeroWitness` and
   `euclideanReactionNetworkWeaklyReversibleConsistentWitness`.

## References

* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation Set
open scoped Matrix

namespace Dynamics

/-! ### 1. Euclidean Reaction Networks and Graphic Properties -/

/-- A Euclidean embedded reaction network `G = (V, E)` in species space `σ → ℝ` with finite
complex set `V`, finite directed reaction set `E`, no self-loops, and no isolated complexes. -/
@[ext]
structure EuclideanReactionNetwork (σ : Type*) where
  /-- Finite set of complex vectors `V ⊂ ℝ^σ`. -/
  V : Finset (σ → ℝ)
  /-- Finite set of directed reactions `(y, y') ∈ V × V`. -/
  E : Finset ((σ → ℝ) × (σ → ℝ))
  /-- Every reaction source lies in `V`. -/
  source_mem : ∀ e ∈ E, e.1 ∈ V
  /-- Every reaction target lies in `V`. -/
  target_mem : ∀ e ∈ E, e.2 ∈ V
  /-- No reaction is a self-loop `y → y`. -/
  no_self_loop : ∀ e ∈ E, e.1 ≠ e.2
  /-- No complex in `V` is isolated. -/
  no_isolated : ∀ y ∈ V, ∃ e ∈ E, e.1 = y ∨ e.2 = y

namespace EuclideanReactionNetwork

section GraphProperties

variable {σ : Type*} (G : EuclideanReactionNetwork σ)

/-- The reaction vector `y' - y ∈ ℝ^σ` of a directed edge `e = (y, y')`. -/
@[expose] def reactionVec (e : (σ → ℝ) × (σ → ℝ)) : σ → ℝ := e.2 - e.1

theorem reactionVec_def (e : (σ → ℝ) × (σ → ℝ)) : reactionVec e = e.2 - e.1 := rfl

@[simp, grind =]
theorem reactionVec_apply (e : (σ → ℝ) × (σ → ℝ)) (i : σ) :
    reactionVec e i = e.2 i - e.1 i := rfl

/-- The underlying finite directed graph of `G` on the vertex subtype `G.V`. -/
@[expose] def toDigraph : Digraph G.V where
  Adj u v := (u.val, v.val) ∈ G.E

@[simp, grind =]
theorem toDigraph_adj_iff (u v : G.V) : G.toDigraph.Adj u v ↔ (u.val, v.val) ∈ G.E := Iff.rfl

/-- `G.toDigraph` is loopless. -/
theorem toDigraph_isLoopless : G.toDigraph.IsLoopless := fun _ h ↦ G.no_self_loop _ h rfl

/-- A linkage class of `G`: a weakly connected component of `G.toDigraph`. -/
abbrev LinkageClass := G.toDigraph.WCC

/-- The linkage class containing vertex `u : G.V`. -/
@[expose] def toLinkageClass (u : G.V) : G.LinkageClass := G.toDigraph.toWCC u

/-- The number `ℓ` of linkage classes of `G`. -/
@[expose] noncomputable def linkageClassCount : ℕ := Nat.card G.LinkageClass

theorem linkageClassCount_def : G.linkageClassCount = Nat.card G.LinkageClass := rfl

/-- A strongly connected component of `G`. -/
abbrev SCC := G.toDigraph.SCC

/-- The strongly connected component containing vertex `u : G.V`. -/
@[expose] def toSCC (u : G.V) : G.SCC := G.toDigraph.toSCC u

/-- A strongly connected component `SC` is terminal if no reaction leaves `SC`. -/
@[expose] def IsTerminalSCC (SC : G.SCC) : Prop := SC.IsSink

theorem isTerminalSCC_def (SC : G.SCC) : G.IsTerminalSCC SC = SC.IsSink := rfl

@[simp, grind =]
theorem isTerminalSCC_iff (SC : G.SCC) :
    G.IsTerminalSCC SC ↔ ∀ e ∈ G.E, ∀ hu : e.1 ∈ G.V, ∀ hv : e.2 ∈ G.V,
      ⟨e.1, hu⟩ ∈ SC.carrier → ⟨e.2, hv⟩ ∈ SC.carrier := by
  rw [isTerminalSCC_def, Digraph.SCC.isSink_iff_forall_adj]
  exact ⟨fun h e he hu hv h1 ↦ h ⟨e.1, hu⟩ h1 ⟨e.2, hv⟩ he,
    fun h u hu v huv ↦ h (u.val, v.val) huv u.property v.property hu⟩

/-- A linkage class `L` is strongly connected if every reaction in `L` has a directed return
path. -/
@[expose] def IsStronglyConnectedLinkageClass (L : G.LinkageClass) : Prop :=
  ∀ u ∈ L.carrier, ∀ v ∈ L.carrier, G.toDigraph.Adj u v → ReflTransGen G.toDigraph.Adj v u

theorem isStronglyConnectedLinkageClass_def (L : G.LinkageClass) :
    G.IsStronglyConnectedLinkageClass L ↔
      ∀ u ∈ L.carrier, ∀ v ∈ L.carrier, G.toDigraph.Adj u v → ReflTransGen G.toDigraph.Adj v u :=
  Iff.rfl

/-- `G` is weakly reversible if each of its linkage classes is strongly connected. -/
@[expose] def IsWeaklyReversible : Prop :=
  ∀ L : G.LinkageClass, G.IsStronglyConnectedLinkageClass L

theorem isWeaklyReversible_def :
    G.IsWeaklyReversible ↔ ∀ L : G.LinkageClass, G.IsStronglyConnectedLinkageClass L := Iff.rfl

/-- Weak reversibility holds iff every reaction `u → v` admits a directed return path `v ↝ u`. -/
theorem isWeaklyReversible_iff_forall_adj :
    G.IsWeaklyReversible ↔ ∀ u v : G.V, G.toDigraph.Adj u v → ReflTransGen G.toDigraph.Adj v u :=
  ⟨fun h u v huv ↦ h (G.toLinkageClass u) u rfl v (Digraph.toWCC_eq_of_adj huv).symm huv,
    fun h _ u _ v _ huv ↦ h u v huv⟩

/-- Weak reversibility holds iff every strongly connected component of `G` is terminal. -/
theorem isWeaklyReversible_iff_forall_isTerminalSCC :
    G.IsWeaklyReversible ↔ ∀ SC : G.SCC, G.IsTerminalSCC SC := by
  rw [isWeaklyReversible_iff_forall_adj]
  refine ⟨fun h SC ↦ Digraph.SCC.isSink_iff_forall_adj.mpr fun u hu v huv ↦ ?_,
    fun h u v huv ↦ ?_⟩
  · exact hu ▸ (Digraph.toSCC_eq_iff.mpr ⟨h u v huv, .single huv⟩ : v ∈ (G.toSCC u).carrier)
  · have hv : v ∈ (G.toSCC u).carrier :=
      (Digraph.SCC.isSink_iff_forall_adj.mp (h (G.toSCC u))) u rfl v huv
    exact (Digraph.toSCC_eq_iff.mp hv).1

/-- `G` is consistent if there exist positive scalars `λ_e > 0` for `e ∈ E` such that
`∑_{e ∈ E} λ_e (e.2 - e.1) = 0`. -/
@[expose] def IsConsistent : Prop :=
  ∃ lam : G.E → ℝ, (∀ e : G.E, 0 < lam e) ∧ ∑ e : G.E, lam e • reactionVec e.val = 0

theorem isConsistent_def :
    G.IsConsistent ↔
      ∃ lam : G.E → ℝ, (∀ e : G.E, 0 < lam e) ∧ ∑ e : G.E, lam e • reactionVec e.val = 0 :=
  Iff.rfl

private lemma exists_edgeList_of_reflTransGen {u v : G.V} (h : ReflTransGen G.toDigraph.Adj u v) :
    ∃ L : List G.E, (L.map fun x : G.E ↦ reactionVec x.val).sum = v.val - u.val := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @tail w z _ hwz ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨⟨(w.val, z.val), hwz⟩ :: L, ?_⟩
    simp only [List.map_cons, List.sum_cons, hL]; rw [reactionVec]; abel

private lemma sum_count_smul_eq_map_sum {α : Type*} [Fintype α] [BEq α] [LawfulBEq α]
    (f : α → σ → ℝ) (M : List α) :
    (∑ x : α, (M.count x : ℝ) • f x) = (M.map f).sum := by
  induction M with
  | nil => simp
  | cons a M ih =>
    classical
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_smul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp [add_comm]

/-- Every weakly reversible Euclidean reaction network is consistent. -/
theorem IsWeaklyReversible.isConsistent {σ : Type*} (G : EuclideanReactionNetwork σ)
    (hwr : G.IsWeaklyReversible) : G.IsConsistent := by
  classical
  have hadj := G.isWeaklyReversible_iff_forall_adj.mp hwr
  have hex : ∀ e : G.E, ∃ L : List G.E,
      (L.map fun x : G.E ↦ reactionVec x.val).sum = e.val.1 - e.val.2 := fun e ↦
    G.exists_edgeList_of_reflTransGen
      (hadj ⟨e.val.1, G.source_mem e.val e.property⟩ ⟨e.val.2, G.target_mem e.val e.property⟩
          e.property)
  choose L hL using hex
  let lam : G.E → ℝ := fun e' ↦
    ∑ e : G.E, ((if e = e' then (1 : ℝ) else 0) + ((L e).count e' : ℝ))
  refine ⟨lam, fun e' ↦ ?_, ?_⟩
  · simp only [lam, Finset.sum_add_distrib]
    have h1 : (∑ e : G.E, if e = e' then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single e' (fun e _ hee' ↦ by simp [hee'])
        (fun h ↦ absurd (Finset.mem_univ e') h)]; simp
    linarith [show 0 ≤ ∑ e : G.E, ((L e).count e' : ℝ) from
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _]
  · simp only [lam, Finset.sum_smul, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm,
      Finset.sum_comm (f := fun e' e : G.E ↦ ((L e).count e' : ℝ) • reactionVec e'.val),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hfirst : (∑ e' : G.E, (if e = e' then (1 : ℝ) else 0) • reactionVec e'.val) =
        reactionVec e.val := by
      rw [Finset.sum_eq_single e (fun e' _ hee' ↦ by simp [Ne.symm hee'])
        (fun h ↦ absurd (Finset.mem_univ e) h)]; simp
    have hsecond : (∑ e' : G.E, ((L e).count e' : ℝ) • reactionVec e'.val) =
        ((L e).map fun x : G.E ↦ reactionVec x.val).sum :=
      sum_count_smul_eq_map_sum (fun x : G.E ↦ reactionVec x.val) (L e)
    rw [hfirst, hsecond, hL e, reactionVec]; abel

end GraphProperties

/-! ### 2. Mass-Action Kinetics, Bridges, and Stoichiometry -/

section KineticsAndBridges

variable {σ : Type*} (G : EuclideanReactionNetwork σ)

/-- Positive reaction rate vector `k : G.E → ℝ`. -/
@[expose] def HasPosRates (k : G.E → ℝ) : Prop := ∀ e : G.E, 0 < k e

/-- Monomial `x^y = ∏ i, (x i) ^ (y i)` on `σ → ℝ` for finite species `σ`. -/
@[expose] noncomputable def complexPower [Fintype σ] (x y : σ → ℝ) : ℝ :=
  ∏ i : σ, (x i) ^ (y i)

theorem complexPower_def [Fintype σ] (x y : σ → ℝ) :
    complexPower x y = ∏ i : σ, (x i) ^ (y i) := rfl

/-- On `ℝ_{>0}^σ`, every complex power `x^y` is strictly positive. -/
theorem complexPower_pos [Fintype σ] {x : σ → ℝ} (hx : ∀ i, 0 < x i) (y : σ → ℝ) :
    0 < complexPower x y :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (y i)

/-- At `x = (1, ..., 1)`, `1^y = 1` for every vector `y : σ → ℝ`. -/
@[simp]
theorem complexPower_one [Fintype σ] (y : σ → ℝ) :
    complexPower (fun _ : σ ↦ (1 : ℝ)) y = 1 := by simp [complexPower]

/-- Mass-action drift vector field `f_{G, k}(x) = ∑_{e ∈ E} k_e x^{e.1} (e.2 - e.1)` on `σ → ℝ`. -/
@[expose] noncomputable def massActionDrift [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) : σ → ℝ :=
  ∑ e : G.E, (k e * complexPower x e.val.1) • reactionVec e.val

theorem massActionDrift_def [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) :
    G.massActionDrift k x = ∑ e : G.E, (k e * complexPower x e.val.1) • reactionVec e.val := rfl

@[simp, grind =]
theorem massActionDrift_apply [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) (i : σ) :
    G.massActionDrift k x i =
        ∑ e : G.E, k e * complexPower x e.val.1 * (e.val.2 i - e.val.1 i) := by
  simp only [massActionDrift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reactionVec_apply]

/-- Every complex vector `y ∈ G.V` has non-negative integer coordinates `V ⊂ ℕ^σ`. -/
@[expose] def HasNatComplexes : Prop :=
  ∀ y ∈ G.V, ∀ i : σ, ∃ m : ℕ, y i = (m : ℝ)

/-- Canonical bridge into `ODE.MassActionNetwork` when `G.HasNatComplexes` holds. -/
noncomputable def toMassActionNetwork (hnat : G.HasNatComplexes) (k : G.E → ℝ) :
    ODE.MassActionNetwork σ G.V G.E ℝ where
  complexMatrix := Matrix.of fun i u ↦ (hnat u.val u.property i).choose
  sourceComplex e := ⟨e.val.1, G.source_mem e.val e.property⟩
  targetComplex e := ⟨e.val.2, G.target_mem e.val e.property⟩
  rate := k

/-- For `G.HasNatComplexes`, `G.massActionDrift k x` agrees identically with
`(G.toMassActionNetwork hnat k).massActionDrift x`. -/
theorem toMassActionNetwork_massActionDrift_eq [Fintype σ] (hnat : G.HasNatComplexes)
    (k : G.E → ℝ) (x : σ → ℝ) :
    (G.toMassActionNetwork hnat k).massActionDrift x = G.massActionDrift k x := by
  ext i
  rw [ODE.MassActionNetwork.massActionDrift_apply, massActionDrift_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hmon : (G.toMassActionNetwork hnat k).complexMonomial x
      ((G.toMassActionNetwork hnat k).sourceComplex e) = complexPower x e.val.1 := by
    rw [ODE.MassActionNetwork.complexMonomial_def, complexPower_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hm : e.val.1 j = ((hnat e.val.1 (G.source_mem e.val e.property) j).choose : ℝ) :=
      (hnat e.val.1 (G.source_mem e.val e.property) j).choose_spec
    simp only [toMassActionNetwork, Matrix.of_apply]
    conv_rhs => rw [hm, Real.rpow_natCast]
  have hstoich : (G.toMassActionNetwork hnat k).stoichiometricMatrixRing ℝ i e =
      e.val.2 i - e.val.1 i := by
    rw [ODE.MassActionNetwork.stoichiometricMatrixRing_apply]
    simp only [toMassActionNetwork, Matrix.of_apply]
    rw [← (hnat e.val.2 (G.target_mem e.val e.property) i).choose_spec,
      ← (hnat e.val.1 (G.source_mem e.val e.property) i).choose_spec]
  rw [hstoich, ODE.MassActionNetwork.massActionFlux_def, hmon]
  simp only [toMassActionNetwork]; ring

/-- The stoichiometric subspace `𝒮_G = span {y' - y : y → y' ∈ E} ⊆ ℝ^σ`. -/
@[expose] def stoichiometricSubspace : Submodule ℝ (σ → ℝ) :=
  Submodule.span ℝ (Set.range fun e : G.E ↦ reactionVec e.val)

theorem stoichiometricSubspace_def :
    G.stoichiometricSubspace = Submodule.span ℝ (Set.range fun e : G.E ↦ reactionVec e.val) := rfl

theorem reactionVec_mem_stoichiometricSubspace (e : G.E) :
    reactionVec e.val ∈ G.stoichiometricSubspace := Submodule.subset_span ⟨e, rfl⟩

theorem massActionDrift_mem_stoichiometricSubspace [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) :
    G.massActionDrift k x ∈ G.stoichiometricSubspace := by
  rw [massActionDrift_def]
  exact Submodule.sum_mem _ fun e _ ↦
    Submodule.smul_mem _ _ (G.reactionVec_mem_stoichiometricSubspace e)

private noncomputable def natComplexOf (hnat : G.HasNatComplexes) (u : G.V) : σ → ℕ :=
  fun i ↦ (hnat u.val u.property i).choose

private lemma natComplexOf_injective (hnat : G.HasNatComplexes) :
    Function.Injective (G.natComplexOf hnat) := by
  intro u v huv
  apply Subtype.ext; ext i
  have h3 : (hnat u.val u.property i).choose = (hnat v.val v.property i).choose := congrFun huv i
  rw [(hnat u.val u.property i).choose_spec, (hnat v.val v.property i).choose_spec, h3]

/-- Canonical bridge into `Dynamics.ReactionNetwork σ` when `G.HasNatComplexes` and `G.V.Nonempty`
hold. -/
noncomputable def toReactionNetwork (hnat : G.HasNatComplexes) (hne : G.V.Nonempty) :
    Dynamics.ReactionNetwork σ := by
  classical
  exact
    { complexes := G.V.attach.image (G.natComplexOf hnat)
      reactions := G.E.attach.image fun e ↦
        (G.natComplexOf hnat ⟨e.val.1, G.source_mem e.val e.property⟩,
         G.natComplexOf hnat ⟨e.val.2, G.target_mem e.val e.property⟩)
      complexes_nonempty := by
        obtain ⟨y, hy⟩ := hne
        exact ⟨G.natComplexOf hnat ⟨y, hy⟩,
          Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
      reactions_subset := by
        intro r hr
        simp only [Finset.mem_image, Finset.mem_attach, true_and] at hr
        obtain ⟨e, rfl⟩ := hr
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
      loopless := by
        rintro z _ hmem
        simp only [Finset.mem_image, Finset.mem_attach, true_and] at hmem
        obtain ⟨e, heq⟩ := hmem
        have h12 : G.natComplexOf hnat ⟨e.val.1, G.source_mem e.val e.property⟩ =
            G.natComplexOf hnat ⟨e.val.2, G.target_mem e.val e.property⟩ :=
          (Prod.mk.inj heq).1.trans (Prod.mk.inj heq).2.symm
        exact G.no_self_loop e.val e.property (Subtype.mk.inj (G.natComplexOf_injective hnat h12))
      no_isolated := by
        intro z hz
        simp only [Finset.mem_image, Finset.mem_attach, true_and] at hz
        obtain ⟨u, rfl⟩ := hz
        obtain ⟨e, he, hinc⟩ := G.no_isolated u.val u.property
        let e' : G.E := ⟨e, he⟩
        let r := (G.natComplexOf hnat ⟨e.1, G.source_mem e he⟩,
          G.natComplexOf hnat ⟨e.2, G.target_mem e he⟩)
        have hr : r ∈ G.E.attach.image fun x : G.E ↦
            (G.natComplexOf hnat ⟨x.val.1, G.source_mem x.val x.property⟩,
             G.natComplexOf hnat ⟨x.val.2, G.target_mem x.val x.property⟩) :=
          Finset.mem_image_of_mem _ (Finset.mem_attach _ e')
        rcases hinc with hsrc | htgt
        · have hu_eq : (⟨e.1, G.source_mem e he⟩ : G.V) = u := Subtype.ext hsrc
          refine ⟨r.2, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), Or.inl ?_⟩
          simpa [r, hu_eq] using hr
        · have hu_eq : (⟨e.2, G.target_mem e he⟩ : G.V) = u := Subtype.ext htgt
          refine ⟨r.1, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), Or.inr ?_⟩
          simpa [r, hu_eq] using hr }

/-- `G.toReactionNetwork` preserves the number of complexes `|V|`. -/
theorem toReactionNetwork_complexes_card (hnat : G.HasNatComplexes) (hne : G.V.Nonempty) :
    (G.toReactionNetwork hnat hne).numComplexes = G.V.card := by
  classical
  change (G.V.attach.image (G.natComplexOf hnat)).card = G.V.card
  rw [Finset.card_image_of_injective _ (G.natComplexOf_injective hnat), Finset.card_attach]

/-- `G.toReactionNetwork` has the same stoichiometric subspace as `G`. -/
theorem toReactionNetwork_stoichSubspace (hnat : G.HasNatComplexes) (hne : G.V.Nonempty) :
    (G.toReactionNetwork hnat hne).stoichSubspace = G.stoichiometricSubspace := by
  rw [Dynamics.ReactionNetwork.stoichSubspace_def, stoichiometricSubspace_def]
  congr 1; ext v
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, toReactionNetwork, Finset.mem_image,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    refine ⟨e, funext fun i ↦ ?_⟩
    simp only [Dynamics.ReactionNetwork.reactionVector_apply, natComplexOf, reactionVec_apply]
    rw [← (hnat e.val.2 (G.target_mem e.val e.property) i).choose_spec,
      ← (hnat e.val.1 (G.source_mem e.val e.property) i).choose_spec]
  · rintro ⟨e, rfl⟩
    refine ⟨_, ⟨e, rfl⟩, funext fun i ↦ ?_⟩
    simp only [Dynamics.ReactionNetwork.reactionVector_apply, natComplexOf, reactionVec_apply]
    rw [← (hnat e.val.2 (G.target_mem e.val e.property) i).choose_spec,
      ← (hnat e.val.1 (G.source_mem e.val e.property) i).choose_spec]

/-- The stoichiometric compatibility class `𝒮_{x₀} = (x₀ + 𝒮_G) ∩ ℝ_{>0}^σ`. -/
@[expose] def stoichiometricCompatibilityClass (x₀ : σ → ℝ) : Set (σ → ℝ) :=
  {x : σ → ℝ | (x - x₀ ∈ G.stoichiometricSubspace) ∧ ∀ i, 0 < x i}

theorem stoichiometricCompatibilityClass_def (x₀ : σ → ℝ) :
    G.stoichiometricCompatibilityClass x₀ =
      {x : σ → ℝ | (x - x₀ ∈ G.stoichiometricSubspace) ∧ ∀ i, 0 < x i} := rfl

@[simp, grind =]
theorem mem_stoichiometricCompatibilityClass_iff {x₀ x : σ → ℝ} :
    x ∈ G.stoichiometricCompatibilityClass x₀ ↔
      (x - x₀ ∈ G.stoichiometricSubspace) ∧ ∀ i, 0 < x i := Iff.rfl

theorem mem_stoichiometricCompatibilityClass_self {x₀ : σ → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    x₀ ∈ G.stoichiometricCompatibilityClass x₀ := by simp [hx₀]

/-- `x^* ∈ ℝ_{>0}^σ` is a positive steady state (equilibrium) of `(G, k)`. -/
@[expose] def IsPosEquilibrium [Fintype σ] (k : G.E → ℝ) (x : σ → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ G.massActionDrift k x = 0

/-- `x^* ∈ ℝ_{>0}^σ` is a complex-balanced steady state of `(G, k)`. -/
@[expose] noncomputable def IsComplexBalancedEquilibrium [Fintype σ] (k : G.E → ℝ)
    (x : σ → ℝ) : Prop :=
  let _ := Classical.decEq (σ → ℝ)
  (∀ i, 0 < x i) ∧
    ∀ y₀ ∈ G.V,
      (∑ e : G.E, if e.val.1 = y₀ then k e * complexPower x y₀ else 0) =
        ∑ e : G.E, if e.val.2 = y₀ then k e * complexPower x e.val.1 else 0

/-- Every complex-balanced steady state is a positive steady state. -/
theorem IsComplexBalancedEquilibrium.isPosEquilibrium [Fintype σ] {k : G.E → ℝ} {x : σ → ℝ}
    (hcb : G.IsComplexBalancedEquilibrium k x) : G.IsPosEquilibrium k x := by
  let _ := Classical.decEq (σ → ℝ)
  refine ⟨hcb.1, funext fun i ↦ ?_⟩
  rw [massActionDrift_apply]
  have hsplit : (∑ e : G.E, k e * complexPower x e.val.1 * (e.val.2 i - e.val.1 i)) =
      (∑ e : G.E, k e * complexPower x e.val.1 * e.val.2 i) -
        ∑ e : G.E, k e * complexPower x e.val.1 * e.val.1 i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hgroup (p : G.E → σ → ℝ) (hp : ∀ e : G.E, p e ∈ G.V) :
      (∑ e : G.E, k e * complexPower x e.val.1 * p e i) =
        ∑ y₀ ∈ G.V, (∑ e : G.E, if p e = y₀ then k e * complexPower x e.val.1 else 0) * y₀ i := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (p e)]
    · simp
    · intro y₀ _ hy₀; simp [hy₀.symm]
    · intro hmem; exact absurd (hp e) hmem
  rw [hsplit, Pi.zero_apply, sub_eq_zero,
    hgroup (fun e ↦ e.val.2) (fun e ↦ G.target_mem e.val e.property),
    hgroup (fun e ↦ e.val.1) (fun e ↦ G.source_mem e.val e.property)]
  refine Finset.sum_congr rfl fun y₀ hy₀ ↦ congrArg (· * y₀ i) ?_
  have hsrc : (∑ e : G.E, if e.val.1 = y₀ then k e * complexPower x e.val.1 else 0) =
      ∑ e : G.E, if e.val.1 = y₀ then k e * complexPower x y₀ else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by split_ifs with h <;> simp [h]
  rw [hsrc, hcb.2 y₀ hy₀]

end KineticsAndBridges

/-! ### 3. Deficiency and Deficiency-Zero Characterization -/

section Deficiency

variable {σ : Type*} (G : EuclideanReactionNetwork σ)

/-- Dimension `s = dim_ℝ 𝒮_G` of the stoichiometric subspace of `G`. -/
@[expose] noncomputable def stoichiometricDim : ℕ :=
  Module.finrank ℝ G.stoichiometricSubspace

theorem stoichiometricDim_def :
    G.stoichiometricDim = Module.finrank ℝ G.stoichiometricSubspace := rfl

/-- The stoichiometric deficiency `δ = |V| - ℓ - s` of `G`. -/
@[expose] noncomputable def deficiency : ℕ :=
  G.V.card - G.linkageClassCount - G.stoichiometricDim

theorem deficiency_def :
    G.deficiency = G.V.card - G.linkageClassCount - G.stoichiometricDim := rfl

/-- Stoichiometric subspace associated with a linkage class `L` of `G`. -/
@[expose] def linkageStoichiometricSubspace (L : G.LinkageClass) : Submodule ℝ (σ → ℝ) :=
  Submodule.span ℝ {v : σ → ℝ | ∃ e : G.E,
    (⟨e.val.1, G.source_mem e.val e.property⟩ : G.V) ∈ L.carrier ∧
      (⟨e.val.2, G.target_mem e.val e.property⟩ : G.V) ∈ L.carrier ∧
      reactionVec e.val = v}

theorem linkageStoichiometricSubspace_def (L : G.LinkageClass) :
    G.linkageStoichiometricSubspace L =
      Submodule.span ℝ {v : σ → ℝ | ∃ e : G.E,
        (⟨e.val.1, G.source_mem e.val e.property⟩ : G.V) ∈ L.carrier ∧
          (⟨e.val.2, G.target_mem e.val e.property⟩ : G.V) ∈ L.carrier ∧
          reactionVec e.val = v} := rfl

private theorem finite_linkageStoichiometricSubspace (L : G.LinkageClass) :
    Module.Finite ℝ (G.linkageStoichiometricSubspace L) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_range fun e : G.E ↦ reactionVec e.val).subset
    (by rintro _ ⟨e, _, _, rfl⟩; exact ⟨e, rfl⟩))

theorem linkageStoichiometricSubspace_le (L : G.LinkageClass) :
    G.linkageStoichiometricSubspace L ≤ G.stoichiometricSubspace := by
  rw [linkageStoichiometricSubspace, Submodule.span_le]
  rintro _ ⟨e, _, _, rfl⟩; exact G.reactionVec_mem_stoichiometricSubspace e

/-- The global stoichiometric subspace is the supremum of the linkage-class stoichiometric
subspaces. -/
theorem iSup_linkageStoichiometricSubspace_eq :
    (⨆ L : G.LinkageClass, G.linkageStoichiometricSubspace L) = G.stoichiometricSubspace := by
  refine le_antisymm (iSup_le G.linkageStoichiometricSubspace_le) ?_
  rw [stoichiometricSubspace, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  let L := G.toLinkageClass ⟨e.val.1, G.source_mem e.val e.property⟩
  have h1 : (⟨e.val.1, G.source_mem e.val e.property⟩ : G.V) ∈ L.carrier := rfl
  exact le_iSup G.linkageStoichiometricSubspace L
    (Submodule.subset_span ⟨e, h1, Digraph.WCC.mem_carrier_of_adj_left h1 e.property, rfl⟩)

/-- Within a linkage class `L`, `linkageStoichiometricSubspace L` equals
`vectorSpan ℝ (Subtype.val '' L.carrier)`. -/
theorem linkageStoichiometricSubspace_eq_vectorSpan (L : G.LinkageClass) :
    G.linkageStoichiometricSubspace L = vectorSpan ℝ (Subtype.val '' L.carrier) := by
  refine le_antisymm ?_ ?_
  · rw [linkageStoichiometricSubspace, Submodule.span_le]
    rintro _ ⟨e, h1, h2, rfl⟩
    exact vsub_mem_vectorSpan ℝ
      (Set.mem_image_of_mem Subtype.val h2) (Set.mem_image_of_mem Subtype.val h1)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp (hw.trans hu.symm)
    have hp : ∀ {a b : G.V}, G.toDigraph.toSimpleGraphInclusive.Walk a b →
        a ∈ L.carrier → b.val -ᵥ a.val ∈ G.linkageStoichiometricSubspace L := by
      intro a b q; induction q with
      | nil => intro _; simp
      | @cons a x b hax _ ih =>
        intro ha
        have hx : x ∈ L.carrier :=
          (Digraph.toWCC_eq_iff_reachable.mpr hax.reachable.symm).trans ha
        have hstep : x.val -ᵥ a.val ∈ G.linkageStoichiometricSubspace L := by
          rcases hax with ⟨_, hadj | hadj⟩
          · exact Submodule.subset_span ⟨⟨(a.val, x.val), hadj⟩, ha, hx, rfl⟩
          · have hmem : reactionVec (x.val, a.val) ∈ G.linkageStoichiometricSubspace L :=
              Submodule.subset_span ⟨⟨(x.val, a.val), hadj⟩, hx, ha, rfl⟩
            simpa [reactionVec, vsub_eq_sub, neg_sub] using
              Submodule.neg_mem (G.linkageStoichiometricSubspace L) hmem
        simpa [vsub_eq_sub, sub_add_sub_cancel] using Submodule.add_mem _ (ih hx) hstep
    exact hp p hw

/-- The vertices within a linkage class `L` are affinely independent. -/
@[expose] def IsAffinelyIndependentLinkageClass (L : G.LinkageClass) : Prop :=
  AffineIndependent ℝ (fun u : L.carrier ↦ u.val.val)

theorem isAffinelyIndependentLinkageClass_def (L : G.LinkageClass) :
    G.IsAffinelyIndependentLinkageClass L ↔ AffineIndependent ℝ (fun u : L.carrier ↦ u.val.val) :=
  Iff.rfl

private lemma linkageClass_range_eq (L : G.LinkageClass) [Fintype G.V] :
    (Set.range fun u : L.finset ↦ u.val.val) = Subtype.val '' L.carrier := by
  ext x
  simp only [Set.mem_range, Subtype.exists, Digraph.WCC.mem_finset, Set.mem_image,
    Digraph.WCC.mem_carrier, exists_prop]

/-- For each linkage class `L`, `finrank (linkageStoichiometricSubspace L) ≤ L.finset.card - 1`. -/
theorem finrank_linkageStoichiometricSubspace_le (L : G.LinkageClass) :
    Module.finrank ℝ (G.linkageStoichiometricSubspace L) ≤ L.finset.card - 1 := by
  classical
  rw [G.linkageStoichiometricSubspace_eq_vectorSpan L, ← G.linkageClass_range_eq L]
  have hpos : 0 < L.finset.card := L.card_finset_pos
  have hcard : Fintype.card L.finset = (L.finset.card - 1) + 1 := by rw [Fintype.card_coe]; omega
  exact finrank_vectorSpan_range_le ℝ (fun u : L.finset ↦ u.val.val) hcard

/-- `finrank (linkageStoichiometricSubspace L) = L.finset.card - 1` iff the vertices in `L` are
affinely independent. -/
theorem finrank_linkageStoichiometricSubspace_eq_iff (L : G.LinkageClass) :
    Module.finrank ℝ (G.linkageStoichiometricSubspace L) = L.finset.card - 1 ↔
      G.IsAffinelyIndependentLinkageClass L := by
  classical
  let emb1 : L.carrier ↪ L.finset :=
    ⟨fun u ↦ ⟨u.val, Digraph.WCC.mem_finset.mpr u.property⟩, fun _ _ h ↦ Subtype.ext
        (Subtype.mk.inj h)⟩
  let emb2 : L.finset ↪ L.carrier :=
    ⟨fun u ↦ ⟨u.val, Digraph.WCC.mem_finset.mp u.property⟩, fun _ _ h ↦ Subtype.ext
        (Subtype.mk.inj h)⟩
  have hpos : 0 < L.finset.card := L.card_finset_pos
  have hcard : Fintype.card L.finset = (L.finset.card - 1) + 1 := by rw [Fintype.card_coe]; omega
  rw [G.linkageStoichiometricSubspace_eq_vectorSpan L, ← G.linkageClass_range_eq L,
    ← affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun u : L.finset ↦ u.val.val) hcard,
    IsAffinelyIndependentLinkageClass]
  exact ⟨fun h ↦ h.comp_embedding emb1, fun h ↦ h.comp_embedding emb2⟩

private lemma moduleFinite_finset_sup {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (p : ι → Submodule ℝ V) (hp : ∀ i ∈ s, Module.Finite ℝ (p i)) :
    Module.Finite ℝ (s.sup p : Submodule ℝ V) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    exact Module.Finite.iff_fg.mpr (Submodule.FG.sup
      (Module.Finite.iff_fg.mp (hp a (Finset.mem_insert_self a s)))
      (Module.Finite.iff_fg.mp (ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))))

private lemma finrank_finset_sup_le_sum {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (p : ι → Submodule ℝ V) (hp : ∀ i ∈ s, Module.Finite ℝ (p i)) :
    Module.finrank ℝ (s.sup p : Submodule ℝ V) ≤ ∑ i ∈ s, Module.finrank ℝ (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, finrank_bot ℝ V, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hpa := hp a (Finset.mem_insert_self a s)
    have hps := moduleFinite_finset_sup s p fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (p a) (s.sup p)
    have hih := ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    omega

private lemma finrank_iSup_eq_sum_iff {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (p : ι → Submodule ℝ V) (hp : ∀ i, Module.Finite ℝ (p i)) :
    Module.finrank ℝ ↥(⨆ i, p i) = ∑ i, Module.finrank ℝ (p i) ↔ iSupIndep p := by
  classical
  suffices h : ∀ s : Finset ι,
      Module.finrank ℝ (s.sup p : Submodule ℝ V) = ∑ i ∈ s, Module.finrank ℝ (p i) ↔
        ∀ t ⊆ s, ∀ f : ι → V, (∀ i ∈ t, f i ∈ p i) → ∑ i ∈ t, f i = 0 → ∀ i ∈ t, f i = 0 by
    rw [← Finset.sup_univ_eq_iSup, h Finset.univ, iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    refine ⟨fun h0 t f hf hsum i hi ↦ h0 t (Finset.subset_univ t) f hf hsum i hi,
      fun h0 t _ f hf hsum i hi ↦ h0 t f hf hsum i hi⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, finrank_bot ℝ V, Finset.sum_empty]
    refine ⟨fun _ t ht _ _ _ i hi ↦ absurd (ht hi) (Finset.notMem_empty _), fun _ ↦ rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hpa := hp a
    have hps := moduleFinite_finset_sup s p fun i _ ↦ hp i
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (p a) (s.sup p)
    have hle := finrank_finset_sup_le_sum s p fun i _ ↦ hp i
    constructor
    · intro heq
      have hdisj : Disjoint (p a) (s.sup p) := by
        rw [disjoint_iff, ← Submodule.finrank_eq_zero]; omega
      have hind_s := ih.mp (by omega)
      intro t ht f hf hsum i hi
      have hts : t.erase a ⊆ s := fun x hx ↦
        (Finset.mem_insert.mp (ht (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
      have hsum_erase_mem : (∑ j ∈ t.erase a, f j) ∈ s.sup p := by
        rw [Finset.sup_eq_iSup]
        exact Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem (hts hj) (hf j (Finset.mem_of_mem_erase hj)))
      have hfa : (if a ∈ t then f a else 0) = 0 := by
        have hmem_a : (if a ∈ t then f a else 0) ∈ p a := by
          split_ifs with h; exacts [hf a h, Submodule.zero_mem _]
        have hsplit : (if a ∈ t then f a else 0) + ∑ j ∈ t.erase a, f j = 0 := by
          by_cases hat : a ∈ t
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hat h), Finset.add_sum_erase _ _ hat, hsum]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hat), zero_add,
              Finset.erase_eq_of_notMem hat, hsum]
        have hbot : (if a ∈ t then f a else 0) ∈ p a ⊓ s.sup p :=
          ⟨hmem_a, (eq_neg_of_add_eq_zero_left hsplit) ▸ Submodule.neg_mem _ hsum_erase_mem⟩
        rwa [hdisj.eq_bot, Submodule.mem_bot] at hbot
      by_cases hia : i = a
      · subst hia; simpa [hi] using hfa
      · have hsum' : ∑ j ∈ t.erase a, f j = 0 := by
          by_cases hat : a ∈ t
          · have hfa' : f a = 0 := by simpa [hat] using hfa
            have htot := Finset.add_sum_erase t f hat
            rw [hfa', zero_add, hsum] at htot
            exact htot
          · rw [Finset.erase_eq_of_notMem hat, hsum]
        exact hind_s (t.erase a) hts f (fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)) hsum' i
          (Finset.mem_erase.mpr ⟨hia, hi⟩)
    · intro hind
      have hdisj : Disjoint (p a) (s.sup p) := by
        rw [disjoint_iff, Finset.sup_eq_iSup, Submodule.eq_bot_iff]
        rintro x ⟨hxa, hxs⟩
        change x ∈ ⨆ k ∈ s, p k at hxs
        rw [Submodule.mem_iSup_finset_iff_exists_sum] at hxs
        obtain ⟨μ, hμ_sum⟩ := hxs
        let f : ι → V := fun j ↦ if j = a then -x else (μ j : V)
        have hf : ∀ j ∈ insert a s, f j ∈ p j := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · simp [f, Submodule.neg_mem _ hxa]
          · have hja : j ≠ a := fun h ↦ ha (h ▸ hjs)
            simp [f, hja, SetLike.coe_mem (μ j)]
        have hsum_zero : ∑ j ∈ insert a s, f j = 0 := by
          rw [Finset.sum_insert ha]
          have hfs : (∑ j ∈ s, f j) = x := by
            rw [← hμ_sum]
            refine Finset.sum_congr rfl fun j hjs ↦ ?_
            have hja : j ≠ a := fun h ↦ ha (h ▸ hjs)
            simp [f, hja]
          simp [f, hfs]
        have hfa := hind (insert a s) (Finset.Subset.refl _) f hf hsum_zero a
          (Finset.mem_insert_self a s)
        simpa [f] using hfa
      have hind_s : ∀ t ⊆ s, ∀ f : ι → V,
          (∀ i ∈ t, f i ∈ p i) → ∑ i ∈ t, f i = 0 → ∀ i ∈ t, f i = 0 :=
        fun t ht ↦ hind t (ht.trans (Finset.subset_insert a s))
      rw [hdisj.eq_bot, finrank_bot ℝ V, add_zero] at hsup
      rw [hsup, ih.mpr hind_s]

private lemma deficiency_chain :
    ∃ _ : Fintype G.LinkageClass,
      G.stoichiometricDim ≤ ∑ L : G.LinkageClass,
        Module.finrank ℝ (G.linkageStoichiometricSubspace L) ∧
      (∑ L : G.LinkageClass, Module.finrank ℝ (G.linkageStoichiometricSubspace L)) ≤
        ∑ L : G.LinkageClass, (L.finset.card - 1) ∧
      (∑ L : G.LinkageClass, (L.finset.card - 1)) + G.linkageClassCount = G.V.card := by
  classical
  have : Finite G.LinkageClass := Finite.of_surjective _ G.toDigraph.toWCC_surjective
  let inst : Fintype G.LinkageClass := Fintype.ofFinite G.LinkageClass
  refine ⟨inst, ?_, ?_, ?_⟩
  · rw [stoichiometricDim_def, ← G.iSup_linkageStoichiometricSubspace_eq,
      ← Finset.sup_univ_eq_iSup]
    exact finrank_finset_sup_le_sum Finset.univ G.linkageStoichiometricSubspace
      fun L _ ↦ G.finite_linkageStoichiometricSubspace L
  · exact Finset.sum_le_sum fun L _ ↦ G.finrank_linkageStoichiometricSubspace_le L
  · have hsum_card : ∑ L : G.LinkageClass, L.finset.card = G.V.card := by
      rw [← Fintype.card_coe G.V, ← Finset.card_univ (α := G.V),
        ← Digraph.WCC.biUnion_finset (D := G.toDigraph), Finset.card_biUnion]
      exact fun _ _ _ _ hne ↦ Digraph.WCC.disjoint_finset_of_ne hne
    calc (∑ L : G.LinkageClass, (L.finset.card - 1)) + G.linkageClassCount
      _ = (∑ L : G.LinkageClass, (L.finset.card - 1)) + ∑ _ : G.LinkageClass, 1 := by
          rw [linkageClassCount_def, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, mul_one]
      _ = ∑ L : G.LinkageClass, ((L.finset.card - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ L : G.LinkageClass, L.finset.card :=
          Finset.sum_congr rfl fun L _ ↦ Nat.sub_add_cancel L.card_finset_pos
      _ = G.V.card := hsum_card

/-- **Feinberg's fundamental inequality** `s + ℓ ≤ |V|` for Euclidean reaction networks. -/
theorem stoichiometricDim_add_linkageClassCount_le_card :
    G.stoichiometricDim + G.linkageClassCount ≤ G.V.card := by
  obtain ⟨_, h1, h2, h3⟩ := G.deficiency_chain; omega

/-- Exact additive identity `δ + ℓ + s = |V|` showing that `deficiency` never clamps. -/
theorem deficiency_add_linkageClassCount_add_stoichiometricDim :
    G.deficiency + G.linkageClassCount + G.stoichiometricDim = G.V.card := by
  have h := G.stoichiometricDim_add_linkageClassCount_le_card; rw [deficiency_def]; omega

/-- **Deficiency-zero characterization**: `δ = 0` iff (a) the vertices within each linkage class
are affinely independent, and (b) the linkage-class stoichiometric subspaces are linearly
independent. -/
theorem deficiency_eq_zero_iff :
    G.deficiency = 0 ↔
      (∀ L : G.LinkageClass, G.IsAffinelyIndependentLinkageClass L) ∧
        iSupIndep G.linkageStoichiometricSubspace := by
  classical
  obtain ⟨inst, hdim_le, hsum_le, hsum_sub⟩ := G.deficiency_chain
  let _ := inst
  have hineq := G.stoichiometricDim_add_linkageClassCount_le_card
  have heq_iff := finrank_iSup_eq_sum_iff G.linkageStoichiometricSubspace
    G.finite_linkageStoichiometricSubspace
  rw [deficiency_def]
  constructor
  · intro hδ
    have hdim_split : G.stoichiometricDim = ∑ L : G.LinkageClass,
        Module.finrank ℝ (G.linkageStoichiometricSubspace L) := by omega
    have hsum_eq : ∑ L : G.LinkageClass, Module.finrank ℝ (G.linkageStoichiometricSubspace L) =
        ∑ L : G.LinkageClass, (L.finset.card - 1) := by omega
    refine ⟨fun L ↦ ?_, ?_⟩
    · rw [← G.finrank_linkageStoichiometricSubspace_eq_iff L]
      exact (Finset.sum_eq_sum_iff_of_le (fun (L' : G.LinkageClass) _ ↦
        G.finrank_linkageStoichiometricSubspace_le L')).mp hsum_eq L (Finset.mem_univ L)
    · rw [stoichiometricDim_def, ← G.iSup_linkageStoichiometricSubspace_eq] at hdim_split
      exact heq_iff.mp hdim_split
  · rintro ⟨haff, hind⟩
    have hsum_eq : ∑ L : G.LinkageClass, Module.finrank ℝ (G.linkageStoichiometricSubspace L) =
        ∑ L : G.LinkageClass, (L.finset.card - 1) :=
      Finset.sum_congr rfl fun L _ ↦ (G.finrank_linkageStoichiometricSubspace_eq_iff L).mpr (haff L)
    have hdim_split : G.stoichiometricDim = ∑ L : G.LinkageClass,
        Module.finrank ℝ (G.linkageStoichiometricSubspace L) := by
      rw [stoichiometricDim_def, ← G.iSup_linkageStoichiometricSubspace_eq]
      exact heq_iff.mpr hind
    omega

end Deficiency

end EuclideanReactionNetwork

/-! ### 4. Non-Degenerate Witnesses -/

section Witnesses

/-- Reversible isomerization network `X₁ ⇌ X₂` in `ℝ²` (`|V| = 2`, `ℓ = 1`, `s = 1`, `δ = 0`). -/
noncomputable def euclideanReactionNetworkDeficiencyZeroWitness :
    EuclideanReactionNetwork (Fin 2) where
  V := ({(![1, 0] : Fin 2 → ℝ), ![0, 1]} : Finset (Fin 2 → ℝ))
  E := ({((![1, 0] : Fin 2 → ℝ), ![0, 1]), (![0, 1], ![1, 0])} :
    Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
  source_mem := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl <;> simp only [true_or, or_true]
  target_mem := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl <;> simp only [true_or, or_true]
  no_self_loop := by
    intro e he h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact absurd (congrFun h 0) (by norm_num)
  no_isolated := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨(![1, 0], ![0, 1]), by simp, Or.inl rfl⟩
    · exact ⟨(![1, 0], ![0, 1]), by simp, Or.inr rfl⟩

/-- `euclideanReactionNetworkDeficiencyZeroWitness` has deficiency `0`. -/
theorem euclideanReactionNetworkDeficiencyZeroWitness_deficiency :
    euclideanReactionNetworkDeficiencyZeroWitness.deficiency = 0 := by
  let G := euclideanReactionNetworkDeficiencyZeroWitness
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hcard : G.V.card = 2 := by simp [G, euclideanReactionNetworkDeficiencyZeroWitness, hne]
  have hlink : G.linkageClassCount = 1 := by
    have : Finite G.LinkageClass := Finite.of_surjective _ G.toDigraph.toWCC_surjective
    let v₀ : G.V := ⟨![1, 0], by simp [G, euclideanReactionNetworkDeficiencyZeroWitness]⟩
    let v₁ : G.V := ⟨![0, 1], by simp [G, euclideanReactionNetworkDeficiencyZeroWitness]⟩
    have hadj01 : G.toDigraph.Adj v₀ v₁ := by
      simp [G, euclideanReactionNetworkDeficiencyZeroWitness, v₀, v₁]
    have hsub : Subsingleton G.LinkageClass := by
      refine ⟨fun W₁ W₂ ↦ ?_⟩
      obtain ⟨u, rfl⟩ := G.toDigraph.toWCC_surjective W₁
      obtain ⟨v, rfl⟩ := G.toDigraph.toWCC_surjective W₂
      have hall : ∀ w : G.V, G.toDigraph.toWCC w = G.toDigraph.toWCC v₀ := by
        intro w; rcases Finset.mem_insert.mp w.property with hw | hw
        · exact congrArg _ (Subtype.ext hw)
        · rw [Finset.mem_singleton] at hw
          exact (Subtype.ext hw : w = v₁) ▸ (Digraph.toWCC_eq_of_adj hadj01).symm
      exact (hall u).trans (hall v).symm
    have hnonempty : Nonempty G.LinkageClass := ⟨G.toLinkageClass v₀⟩
    rw [EuclideanReactionNetwork.linkageClassCount_def]; exact Nat.card_unique
  have hspan : G.stoichiometricSubspace =
      Submodule.span ℝ ({(![1, -1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    apply le_antisymm
    · rw [EuclideanReactionNetwork.stoichiometricSubspace_def, Submodule.span_le]
      rintro _ ⟨⟨e, he⟩, rfl⟩; change EuclideanReactionNetwork.reactionVec e ∈ _
      simp only [G, euclideanReactionNetworkDeficiencyZeroWitness, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have hv : EuclideanReactionNetwork.reactionVec ((![1, 0] : Fin 2 → ℝ), ![0, 1]) =
            -(![1, -1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num [EuclideanReactionNetwork.reactionVec]
        rw [hv]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · have hv : EuclideanReactionNetwork.reactionVec ((![0, 1] : Fin 2 → ℝ), ![1, 0]) =
            (![1, -1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num [EuclideanReactionNetwork.reactionVec]
        rw [hv]; exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hv : (![1, -1] : Fin 2 → ℝ) =
          EuclideanReactionNetwork.reactionVec ((![0, 1] : Fin 2 → ℝ), ![1, 0]) := by
        ext i; fin_cases i <;> norm_num [EuclideanReactionNetwork.reactionVec]
      rw [hv]; exact G.reactionVec_mem_stoichiometricSubspace
        ⟨(![0, 1], ![1, 0]), by simp [G, euclideanReactionNetworkDeficiencyZeroWitness]⟩
  have hdim : G.stoichiometricDim = 1 := by
    rw [EuclideanReactionNetwork.stoichiometricDim_def, hspan]
    refine finrank_span_singleton fun h0 ↦ ?_
    have := congrFun h0 0; norm_num at this
  change G.deficiency = 0
  rw [EuclideanReactionNetwork.deficiency_def, hcard, hlink, hdim]

/-- Directed 3-cycle network `2X₁ → X₁ + X₂ → 2X₂ → 2X₁` in `ℝ²`, witnessing a non-symmetric
weakly reversible and consistent Euclidean reaction network. -/
noncomputable def euclideanReactionNetworkWeaklyReversibleConsistentWitness :
    EuclideanReactionNetwork (Fin 2) where
  V := ({(![2, 0] : Fin 2 → ℝ), ![1, 1], ![0, 2]} : Finset (Fin 2 → ℝ))
  E := ({((![2, 0] : Fin 2 → ℝ), ![1, 1]), (![1, 1], ![0, 2]), (![0, 2], ![2, 0])} :
    Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
  source_mem := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp only [true_or, or_true]
  target_mem := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp only [true_or, or_true]
  no_self_loop := by
    intro e he h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact absurd (congrFun h 0) (by norm_num)
  no_isolated := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨(![2, 0], ![1, 1]), by simp, Or.inl rfl⟩
    · exact ⟨(![2, 0], ![1, 1]), by simp, Or.inr rfl⟩
    · exact ⟨(![1, 1], ![0, 2]), by simp, Or.inr rfl⟩

/-- `euclideanReactionNetworkWeaklyReversibleConsistentWitness` is weakly reversible and
consistent. -/
theorem euclideanReactionNetworkWeaklyReversibleConsistentWitness_props :
    euclideanReactionNetworkWeaklyReversibleConsistentWitness.IsWeaklyReversible ∧
      euclideanReactionNetworkWeaklyReversibleConsistentWitness.IsConsistent := by
  let G := euclideanReactionNetworkWeaklyReversibleConsistentWitness
  have hwr : G.IsWeaklyReversible := by
    rw [EuclideanReactionNetwork.isWeaklyReversible_iff_forall_adj]
    intro u v huv
    change (u.val, v.val) ∈ G.E at huv
    simp only [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness, Finset.mem_insert,
      Finset.mem_singleton] at huv
    let x₀ : G.V :=
      ⟨![2, 0], by simp [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness]⟩
    let x₁ : G.V :=
      ⟨![1, 1], by simp [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness]⟩
    let x₂ : G.V :=
      ⟨![0, 2], by simp [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness]⟩
    have h01 : G.toDigraph.Adj x₀ x₁ := by
      simp [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness, x₀, x₁]
    have h12 : G.toDigraph.Adj x₁ x₂ := by
      simp [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness, x₁, x₂]
    have h20 : G.toDigraph.Adj x₂ x₀ := by
      simp [G, euclideanReactionNetworkWeaklyReversibleConsistentWitness, x₂, x₀]
    rcases huv with h | h | h
    · rw [(Subtype.ext (Prod.mk.inj h).1 : u = x₀), (Subtype.ext (Prod.mk.inj h).2 : v = x₁)]
      exact (ReflTransGen.single h12).trans (ReflTransGen.single h20)
    · rw [(Subtype.ext (Prod.mk.inj h).1 : u = x₁), (Subtype.ext (Prod.mk.inj h).2 : v = x₂)]
      exact (ReflTransGen.single h20).trans (ReflTransGen.single h01)
    · rw [(Subtype.ext (Prod.mk.inj h).1 : u = x₂), (Subtype.ext (Prod.mk.inj h).2 : v = x₀)]
      exact (ReflTransGen.single h01).trans (ReflTransGen.single h12)
  exact ⟨hwr, hwr.isConsistent⟩

end Witnesses

end Dynamics
