/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Halfspace Inequality Systems, Redundancy, Sign-Code Polyhedra, and Graph Traversal

Optimization and polyhedral geometry infrastructure for real affine halfspace arrangements,
redundant inequality identification, sign-code polyhedral partitions, convex-domain
one-adjacent graph connectivity, hyperplane pre-screening, and finite-graph breadth-first
traversal. All results are proved under standard Lean axioms:

- **Redundant inequalities and boundary hyperplanes**: `PaperLib.Optimization.IsRedundantIneq`,
  `PaperLib.Optimization.isRedundantIneq_of_flipped_empty` (flipped-inequality emptiness
  sufficiency via $\tilde{\mathcal{R}} = \mathcal{R} \cup \hat{\mathcal{R}}$),
  duplicate-inequality sharpness `PaperLib.Optimization.exists_isRedundantIneq_not_flipped_empty`,
  and boundary hyperplanes `PaperLib.Optimization.IsBoundaryHyperplane`.
- **Sign-code polyhedra and convex-domain connectivity**: `PaperLib.Optimization.signPolytope`,
  bridges to `TauCeti.polyhedron`, convexity (`PaperLib.Optimization.convex_signPolytope`),
  closedness (`PaperLib.Optimization.isClosed_signPolytope`), point encoding
  `PaperLib.Optimization.encodeHalfspaces`, one-adjacency `PaperLib.Optimization.IsOneAdjacentIn`,
  and the convex-domain hyperplane-crossing theorem
  `PaperLib.Optimization.exists_oneAdjacent_closer_of_convex` yielding full graph connectedness
  `PaperLib.Optimization.reachable_oneAdjacentIn_of_convex`.
- **Hyperplane pre-screening and finite-graph BFS**:
  `PaperLib.Optimization.prescreenHyperplanes`, hypercube boxes
  `PaperLib.Optimization.hypercubeBox`, one-step soundness
  `PaperLib.Optimization.mem_prescreenHyperplanes_of_oneAdjacentIn`, well-founded finite-graph BFS
  `PaperLib.Optimization.bfsTraverse` (`PaperLib.Optimization.mem_bfsTraverse_iff`), and complete
  convex-domain halfspace traversal `PaperLib.Optimization.bfsTraverseHalfspaces` with cardinality
  bound `PaperLib.Optimization.card_bfsTraverseHalfspaces_le`.
- **Nontrivial `Fin 2 → ℝ` witnesses**: explicit non-vacuity and separation examples.

## Main declarations

- `PaperLib.Optimization.IsRedundantIneq`, `PaperLib.Optimization.isRedundantIneq_def`,
  `PaperLib.Optimization.isRedundantIneq_iff`,
  `PaperLib.Optimization.isRedundantIneq_of_flipped_empty`,
  `PaperLib.Optimization.exists_isRedundantIneq_not_flipped_empty`.
- `PaperLib.Optimization.evalAffine`, `PaperLib.Optimization.signedAffine`,
  `PaperLib.Optimization.signPolytope`,
  `PaperLib.Optimization.signPolytope_eq_tauCeti_polyhedron`,
  `PaperLib.Optimization.convex_signPolytope`, `PaperLib.Optimization.isClosed_signPolytope`,
  `PaperLib.Optimization.encodeHalfspaces`,
  `PaperLib.Optimization.mem_signPolytope_encodeHalfspaces`,
  `PaperLib.Optimization.iUnion_signPolytope_eq_univ`.
- `PaperLib.Optimization.flipBit`, `PaperLib.Optimization.IsBoundaryHyperplane`,
  `PaperLib.Optimization.IsOneAdjacentIn`,
  `PaperLib.Optimization.exists_oneAdjacent_closer_of_convex`,
  `PaperLib.Optimization.reachable_oneAdjacentIn_of_convex`.
- `PaperLib.Optimization.hypercubeBox`, `PaperLib.Optimization.convex_hypercubeBox`,
  `PaperLib.Optimization.isCompact_hypercubeBox`,
  `PaperLib.Optimization.prescreenHyperplanes`,
  `PaperLib.Optimization.mem_prescreenHyperplanes_of_oneAdjacentIn`.
- `PaperLib.Optimization.bfsTraverse`, `PaperLib.Optimization.mem_bfsTraverse_iff`,
  `PaperLib.Optimization.card_bfsTraverse_boolFun_le`,
  `PaperLib.Optimization.bfsTraverseHalfspaces`,
  `PaperLib.Optimization.mem_bfsTraverseHalfspaces_iff`,
  `PaperLib.Optimization.exists_mem_bfsTraverseHalfspaces_mem`,
  `PaperLib.Optimization.card_bfsTraverseHalfspaces_le`.

## References

- B. Grünbaum, *Convex Polytopes*, GTM 221, Springer, 2003, DOI `10.1007/978-1-4613-0019-9`.
- M. Conforti, G. Cornuéjols, G. Zambelli, *Integer Programming*, GTM 271, Springer, 2014,
  DOI `10.1007/978-3-319-11008-0`.
- R. Anderson, J. Huchette, W. Ma, C. Tjandraatmadja, J. P. Vielma, *Strong mixed-integer
  programming formulations for trained neural networks*, Math. Program. (2020),
  DOI `10.1007/s10107-020-01474-5`.
- B. Grimstad, H. Andersson, *ReLU networks as surrogate models in mixed-integer linear programs*,
  Comput. Chem. Eng. (2019), DOI `10.1016/j.compchemeng.2019.106580`.
- T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. (1975), DOI `10.1090/memo/0154`.
* Shaojie Xu, Joel Vaughan, Jie Chen, Aijun Zhang, Agus Sudjianto, *Traversing the Local
  Polytopes of ReLU Neural Networks: A Unified Approach for Network Verification*,
  arXiv:2111.08922 (2021) (source licensed under CC BY 4.0).
-/

open Matrix Set

namespace PaperLib.Optimization

section RedundantInequalities

variable {E ι : Type*}

/-- The polyhedral set cut out by a family of real-valued inequality constraints `g k x ≤ 0`. -/
@[expose]
public def ineqSet (g : ι → E → ℝ) : Set E :=
  {x | ∀ k, g k x ≤ 0}

public lemma ineqSet_def (g : ι → E → ℝ) : ineqSet g = {x | ∀ k, g k x ≤ 0} := rfl

@[grind =]
public lemma mem_ineqSet_iff {g : ι → E → ℝ} {x : E} : x ∈ ineqSet g ↔ ∀ k, g k x ≤ 0 := Iff.rfl

/-- An inequality `g m x ≤ 0` is redundant with respect to the system `g` when removing index `m`
leaves the feasible set `ineqSet g` unchanged. -/
@[expose]
public def IsRedundantIneq (g : ι → E → ℝ) (m : ι) : Prop :=
  ineqSet g = {x | ∀ k, k ≠ m → g k x ≤ 0}

public lemma isRedundantIneq_def (g : ι → E → ℝ) (m : ι) :
    IsRedundantIneq g m = (ineqSet g = {x | ∀ k, k ≠ m → g k x ≤ 0}) := rfl

@[grind =]
public theorem isRedundantIneq_iff {g : ι → E → ℝ} {m : ι} :
    IsRedundantIneq g m ↔ ineqSet g = {x | ∀ k, k ≠ m → g k x ≤ 0} := Iff.rfl

/-- Sufficient condition for redundancy: if reversing the `m`-th inequality to `0 ≤ g m x` yields
an empty feasible set, then `g m x ≤ 0` is redundant in `ineqSet g`. -/
public theorem isRedundantIneq_of_flipped_empty {g : ι → E → ℝ} {m : ι}
    (hflip : {x | (∀ k, k ≠ m → g k x ≤ 0) ∧ 0 ≤ g m x} = ∅) :
    IsRedundantIneq g m := by
  ext x
  simp only [mem_ineqSet_iff, mem_ofPred_eq]
  refine ⟨fun hx k _ ↦ hx k, fun hx k ↦ ?_⟩
  by_cases hkm : k = m
  · subst hkm
    by_contra! hpos
    have hxmem : x ∈ {y | (∀ j, j ≠ k → g j y ≤ 0) ∧ 0 ≤ g k y} := ⟨hx, hpos.le⟩
    rw [hflip] at hxmem
    exact hxmem
  · exact hx k hkm

/-- Duplicate-inequality sharpness counterexample: when two indices carry the same linear
inequality `x ≤ 0` on `ℝ`, index `0` is redundant even though flipping it to `0 ≤ x` leaves `{0}`,
which is nonempty. -/
public theorem exists_isRedundantIneq_not_flipped_empty :
    ∃ (g : Fin 2 → ℝ → ℝ),
      (ineqSet g).Nonempty ∧
      IsRedundantIneq g 0 ∧
      {x | (∀ k, k ≠ 0 → g k x ≤ 0) ∧ 0 ≤ g 0 x}.Nonempty := by
  refine ⟨fun _ x ↦ x, ⟨0, fun _ ↦ le_rfl⟩, ?_, ⟨0, fun _ _ ↦ le_rfl, le_rfl⟩⟩
  ext x
  simp only [mem_ineqSet_iff, mem_ofPred_eq]
  constructor
  · intro hx _ _
    exact hx 0
  · intro hx k
    exact hx ⟨1, by decide⟩ (by decide)

end RedundantInequalities

section SignCodePolyhedra

variable {P : ℕ} {ι : Type*}

/-- Affine hyperplane evaluation `w m ⬝ᵥ x + b m` on `Fin P → ℝ`. -/
@[expose]
public def evalAffine (w : ι → Fin P → ℝ) (b : ι → ℝ) (m : ι) (x : Fin P → ℝ) : ℝ :=
  dotProduct (w m) x + b m

public lemma evalAffine_def (w : ι → Fin P → ℝ) (b : ι → ℝ) (m : ι) (x : Fin P → ℝ) :
    evalAffine w b m x = dotProduct (w m) x + b m := rfl

@[simp, grind =]
public lemma evalAffine_apply (w : ι → Fin P → ℝ) (b : ι → ℝ) (m : ι) (x : Fin P → ℝ) :
    evalAffine w b m x = dotProduct (w m) x + b m := rfl

/-- Signed residual for binary code `c : ι → Bool`: `-(w m ⬝ᵥ x + b m)` when `c m = true` (active
halfspace `0 ≤ w m ⬝ᵥ x + b m`), and `w m ⬝ᵥ x + b m` when `c m = false` (inactive halfspace
`w m ⬝ᵥ x + b m ≤ 0`). -/
@[expose]
public def signedAffine (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) (m : ι)
    (x : Fin P → ℝ) : ℝ :=
  if c m then -(evalAffine w b m x) else evalAffine w b m x

public lemma signedAffine_def (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) (m : ι)
    (x : Fin P → ℝ) :
    signedAffine w b c m x = if c m then -(evalAffine w b m x) else evalAffine w b m x := rfl

@[simp, grind =]
public lemma signedAffine_true {w : ι → Fin P → ℝ} {b : ι → ℝ} {c : ι → Bool} {m : ι}
    (hm : c m = true) (x : Fin P → ℝ) :
    signedAffine w b c m x = -(dotProduct (w m) x + b m) := by
  simp [signedAffine, hm]

@[simp, grind =]
public lemma signedAffine_false {w : ι → Fin P → ℝ} {b : ι → ℝ} {c : ι → Bool} {m : ι}
    (hm : c m = false) (x : Fin P → ℝ) :
    signedAffine w b c m x = dotProduct (w m) x + b m := by
  simp [signedAffine, hm]

public lemma signedAffine_convex_combo (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) (m : ι)
    (t : ℝ) (x y : Fin P → ℝ) :
    signedAffine w b c m ((1 - t) • x + t • y) =
      (1 - t) * signedAffine w b c m x + t * signedAffine w b c m y := by
  have hlin : evalAffine w b m ((1 - t) • x + t • y) =
      (1 - t) * evalAffine w b m x + t * evalAffine w b m y := by
    simp only [evalAffine, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  cases hcm : c m
  · simp only [signedAffine, hcm, Bool.false_eq_true, ↓reduceIte]
    exact hlin
  · simp only [signedAffine, hcm, ↓reduceIte, hlin]
    ring

/-- The closed convex local polyhedron `signPolytope w b c` cut out by the binary activation pattern
`c : ι → Bool`. -/
@[expose]
public def signPolytope (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) : Set (Fin P → ℝ) :=
  ineqSet (signedAffine w b c)

public lemma signPolytope_def (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) :
    signPolytope w b c = ineqSet (signedAffine w b c) := rfl

@[grind =]
public theorem mem_signPolytope_iff {w : ι → Fin P → ℝ} {b : ι → ℝ} {c : ι → Bool}
    {x : Fin P → ℝ} :
    x ∈ signPolytope w b c ↔ ∀ m, signedAffine w b c m x ≤ 0 := Iff.rfl

public theorem mem_signPolytope_iff_branch {w : ι → Fin P → ℝ} {b : ι → ℝ} {c : ι → Bool}
    {x : Fin P → ℝ} :
    x ∈ signPolytope w b c ↔
      ∀ m, (c m = true → 0 ≤ dotProduct (w m) x + b m) ∧
           (c m = false → dotProduct (w m) x + b m ≤ 0) := by
  refine ⟨fun hx m ↦ ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩, fun hx m ↦ ?_⟩
  · have h := hx m; rw [signedAffine_true ht] at h; linarith
  · have h := hx m; rw [signedAffine_false hf] at h; exact h
  · cases hcm : c m
    · rw [signedAffine_false hcm]; exact (hx m).2 hcm
    · rw [signedAffine_true hcm]; linarith [(hx m).1 hcm]

/-- Bridge between `PaperLib.Optimization.signPolytope` and `TauCeti.polyhedron`. -/
public theorem signPolytope_eq_tauCeti_polyhedron (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (c : ι → Bool) :
    signPolytope w b c =
      TauCeti.polyhedron
        (fun m : ι ↦
          { toFun := fun x ↦ if c m then dotProduct (w m) x else -(dotProduct (w m) x)
            map_add' := fun x y ↦ by
              cases hcm : c m
              · simp [dotProduct_add]; ring
              · simp [dotProduct_add]
            map_smul' := fun r x ↦ by
              cases c m <;> simp [dotProduct_smul, smul_eq_mul] })
        (fun m : ι ↦ if c m then -(b m) else b m) := by
  ext x
  simp only [mem_signPolytope_iff, TauCeti.mem_polyhedron, LinearMap.coe_mk, AddHom.coe_mk]
  refine forall_congr' fun m ↦ ?_
  cases hcm : c m
  · rw [signedAffine_false hcm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro h <;> linarith
  · simp [signedAffine_true hcm]

/-- Every sign-code polyhedron `signPolytope w b c` is convex. -/
public theorem convex_signPolytope (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) :
    Convex ℝ (signPolytope w b c) := by
  rw [signPolytope_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

/-- Every sign-code polyhedron `signPolytope w b c` is closed in `Fin P → ℝ`. -/
public theorem isClosed_signPolytope (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) :
    IsClosed (signPolytope w b c) := by
  have hEq : signPolytope w b c =
      ⋂ m : ι, {x : Fin P → ℝ | signedAffine w b c m x ≤ 0} := by
    ext x; simp [mem_signPolytope_iff]
  rw [hEq]
  refine isClosed_iInter fun m ↦ ?_
  have hsum : Continuous (fun x : Fin P → ℝ ↦ ∑ j : Fin P, w m j * x j) := by
    induction (Finset.univ : Finset (Fin P)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, ← Pi.mul_def, ← Pi.add_def]
      exact (continuous_const.mul (continuous_apply a)).add ih
  have hdot : Continuous (fun x : Fin P → ℝ ↦ dotProduct (w m) x + b m) :=
    hsum.add continuous_const
  have hcont : Continuous (fun x : Fin P → ℝ ↦ signedAffine w b c m x) := by
    cases hcm : c m
    · simpa [signedAffine, hcm] using hdot
    · have hneg : Continuous (fun x : Fin P → ℝ ↦ -(dotProduct (w m) x + b m)) := hdot.neg
      simpa [signedAffine, hcm] using hneg
  exact isClosed_le hcont continuous_const

/-- Point-to-code encoder mapping `x` to the binary vector `m ↦ decide (0 ≤ w m ⬝ᵥ x + b m)`. -/
@[expose]
public noncomputable def encodeHalfspaces (w : ι → Fin P → ℝ) (b : ι → ℝ) (x : Fin P → ℝ) :
    ι → Bool :=
  fun m ↦ decide (0 ≤ dotProduct (w m) x + b m)

public lemma encodeHalfspaces_def (w : ι → Fin P → ℝ) (b : ι → ℝ) (x : Fin P → ℝ) :
    encodeHalfspaces w b x = fun m ↦ decide (0 ≤ dotProduct (w m) x + b m) := rfl

@[simp, grind =]
public lemma encodeHalfspaces_apply (w : ι → Fin P → ℝ) (b : ι → ℝ) (x : Fin P → ℝ) (m : ι) :
    encodeHalfspaces w b x m = decide (0 ≤ dotProduct (w m) x + b m) := rfl

/-- Every point `x` belongs to the local polyhedron indexed by `encodeHalfspaces w b x`. -/
public theorem mem_signPolytope_encodeHalfspaces (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (x : Fin P → ℝ) :
    x ∈ signPolytope w b (encodeHalfspaces w b x) := by
  intro m
  by_cases h : 0 ≤ dotProduct (w m) x + b m
  · have hm : encodeHalfspaces w b x m = true := decide_eq_true h
    rw [signedAffine_true hm]
    linarith
  · have hm : encodeHalfspaces w b x m = false := decide_eq_false h
    rw [signedAffine_false hm]
    linarith

/-- The family of sign-code polyhedra covers the entire ambient space `Fin P → ℝ`. -/
public theorem iUnion_signPolytope_eq_univ (w : ι → Fin P → ℝ) (b : ι → ℝ) :
    (⋃ c : ι → Bool, signPolytope w b c) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨encodeHalfspaces w b x, mem_signPolytope_encodeHalfspaces w b x⟩

end SignCodePolyhedra

section AdjacencyAndConnectivity

variable {P : ℕ} {ι : Type*}

/-- Flipping coordinate `m` of a binary vector `c : ι → Bool`. -/
@[expose]
public def flipBit [DecidableEq ι] (c : ι → Bool) (m : ι) : ι → Bool :=
  Function.update c m (!c m)

public lemma flipBit_def [DecidableEq ι] (c : ι → Bool) (m : ι) :
    flipBit c m = Function.update c m (!c m) := rfl

@[simp, grind =]
public lemma flipBit_self [DecidableEq ι] (c : ι → Bool) (m : ι) :
    flipBit c m m = !c m := by
  simp [flipBit]

@[simp, grind =]
public lemma flipBit_ne [DecidableEq ι] (c : ι → Bool) {m k : ι} (hkm : k ≠ m) :
    flipBit c m k = c k := by
  simp [flipBit, hkm]

@[simp]
public lemma flipBit_flipBit [DecidableEq ι] (c : ι → Bool) (m : ι) :
    flipBit (flipBit c m) m = c := by
  ext k
  by_cases hkm : k = m
  · subst hkm; simp
  · simp [hkm]

public lemma signedAffine_flipBit_self [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (c : ι → Bool) (m : ι) (x : Fin P → ℝ) :
    signedAffine w b (flipBit c m) m x = - signedAffine w b c m x := by
  cases hcm : c m
  · have h1 : flipBit c m m = true := by simp [hcm]
    rw [signedAffine_true h1, signedAffine_false hcm]
  · have h1 : flipBit c m m = false := by simp [hcm]
    rw [signedAffine_false h1, signedAffine_true hcm, neg_neg]

public lemma signedAffine_flipBit_ne [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (c : ι → Bool) {m k : ι} (hkm : k ≠ m) (x : Fin P → ℝ) :
    signedAffine w b (flipBit c m) k x = signedAffine w b c k x := by
  simp [signedAffine, hkm]

/-- Hyperplane `m` is a boundary of `signPolytope w b c` when `signPolytope w b c` is nonempty
and flipping bit `m` yields a nonempty polyhedron. -/
@[expose]
public def IsBoundaryHyperplane [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (c : ι → Bool) (m : ι) : Prop :=
  (signPolytope w b c).Nonempty ∧ (signPolytope w b (flipBit c m)).Nonempty

public lemma isBoundaryHyperplane_def [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (c : ι → Bool) (m : ι) :
    IsBoundaryHyperplane w b c m =
      ((signPolytope w b c).Nonempty ∧ (signPolytope w b (flipBit c m)).Nonempty) := rfl

@[simp, grind =]
public theorem isBoundaryHyperplane_iff [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (c : ι → Bool) (m : ι) :
    IsBoundaryHyperplane w b c m ↔
      (signPolytope w b c).Nonempty ∧ (signPolytope w b (flipBit c m)).Nonempty := Iff.rfl

/-- Two binary codes `c` and `c'` are one-adjacent within a region `B` when both
`B ∩ signPolytope w b c` and `B ∩ signPolytope w b c'` are nonempty and `c'` is obtained from `c`
by flipping a single coordinate `m`. -/
@[expose]
public def IsOneAdjacentIn [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (B : Set (Fin P → ℝ)) (c c' : ι → Bool) : Prop :=
  (B ∩ signPolytope w b c).Nonempty ∧
  (B ∩ signPolytope w b c').Nonempty ∧
  ∃ m, c' = flipBit c m

public lemma isOneAdjacentIn_def [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (B : Set (Fin P → ℝ)) (c c' : ι → Bool) :
    IsOneAdjacentIn w b B c c' =
      ((B ∩ signPolytope w b c).Nonempty ∧
       (B ∩ signPolytope w b c').Nonempty ∧
       ∃ m, c' = flipBit c m) := rfl

@[grind =]
public theorem isOneAdjacentIn_iff [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (B : Set (Fin P → ℝ)) (c c' : ι → Bool) :
    IsOneAdjacentIn w b B c c' ↔
      (B ∩ signPolytope w b c).Nonempty ∧
      (B ∩ signPolytope w b c').Nonempty ∧
      ∃ m, c' = flipBit c m := Iff.rfl

public theorem isOneAdjacentIn_symm [DecidableEq ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (B : Set (Fin P → ℝ)) {c c' : ι → Bool} (h : IsOneAdjacentIn w b B c c') :
    IsOneAdjacentIn w b B c' c := by
  rcases h with ⟨hc, hc', m, rfl⟩
  exact ⟨hc', hc, m, (flipBit_flipBit c m).symm⟩

/-- Convex-domain hyperplane-crossing lemma: for any convex set `B`, if `B ∩ signPolytope w b c`
and `B ∩ signPolytope w b c'` are nonempty with `c ≠ c'`, then flipping some disagreeing bit `m`
produces a one-adjacent code `flipBit c m` whose polyhedron also intersects `B`. -/
public theorem exists_oneAdjacent_closer_of_convex [Finite ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) {B : Set (Fin P → ℝ)} (hB : Convex ℝ B)
    {c c' : ι → Bool} (hc : (B ∩ signPolytope w b c).Nonempty)
    (hc' : (B ∩ signPolytope w b c').Nonempty) (hne : c ≠ c') :
    ∃ m, c m ≠ c' m ∧ IsOneAdjacentIn w b B c (flipBit c m) := by
  have := Fintype.ofFinite ι
  rcases hc with ⟨x₀, hx₀B, hx₀R⟩
  rcases hc' with ⟨y, hyB, hyR⟩
  let D : Finset ι := Finset.univ.filter (fun m ↦ c m ≠ c' m)
  have hDne : D.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hne
    ext m
    by_contra hdiff
    have hmD : m ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hdiff⟩
    rw [hEmp] at hmD
    exact Finset.notMem_empty m hmD
  let γ : ℝ → Fin P → ℝ := fun t ↦ (1 - t) • x₀ + t • y
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ m ∈ D, signedAffine w b c m (γ t) ≤ 0}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun m _ ↦ ?_⟩
    have hγ0 : γ 0 = x₀ := by simp [γ]
    rw [hγ0]
    exact hx₀R m
  have hSbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hSclosed : IsClosed S := by
    have hEq : S = Icc (0 : ℝ) 1 ∩
        ⋂ m ∈ D, {t : ℝ | signedAffine w b c m (γ t) ≤ 0} := by
      ext t; simp [S]
    rw [hEq]
    refine isClosed_Icc.inter (isClosed_biInter fun m _ ↦ ?_)
    have hcont : Continuous (fun t : ℝ ↦ signedAffine w b c m (γ t)) := by
      have hlin : (fun t : ℝ ↦ signedAffine w b c m (γ t)) =
          fun t ↦ (1 - t) * signedAffine w b c m x₀ + t * signedAffine w b c m y :=
        funext fun t ↦ signedAffine_convex_combo w b c m t x₀ y
      rw [hlin]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    exact isClosed_le hcont continuous_const
  set t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hSclosed.csSup_mem ⟨0, h0S⟩ hSbdd
  have ht₀_ge : 0 ≤ t₀ := ht₀S.1.1
  have ht₀_le : t₀ ≤ 1 := ht₀S.1.2
  set z : Fin P → ℝ := γ t₀
  have hzB : z ∈ B := hB hx₀B hyB (sub_nonneg.mpr ht₀_le) ht₀_ge (sub_add_cancel 1 t₀)
  have hzR : z ∈ signPolytope w b c := by
    intro m
    by_cases hmD : m ∈ D
    · exact ht₀S.2 m hmD
    · have hcm_eq : c m = c' m := by
        by_contra hne_m
        exact hmD (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne_m⟩)
      have hy_c : signedAffine w b c m y ≤ 0 := by
        have hy' := hyR m
        simpa [signedAffine, hcm_eq] using hy'
      rw [signedAffine_convex_combo w b c m t₀ x₀ y]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht₀_le) (hx₀R m))
        (mul_nonpos_of_nonneg_of_nonpos ht₀_ge hy_c)
  have hex_nonneg : ∃ m ∈ D, 0 ≤ signedAffine w b c m z := by
    rcases lt_or_eq_of_le ht₀_le with ht₀_lt | ht₀_eq
    · by_contra! hneg
      let stepFun : ι → ℝ := fun m ↦
        (- signedAffine w b c m z) / (|signedAffine w b c m y - signedAffine w b c m x₀| + 1)
      have hstep_pos : ∀ m ∈ D, 0 < stepFun m := fun m hm ↦
        div_pos (neg_pos.mpr (hneg m hm)) (by positivity)
      set δ : ℝ := min (1 - t₀) (D.inf' hDne stepFun)
      have hδ_pos : 0 < δ :=
        lt_min (sub_pos.mpr ht₀_lt) ((Finset.lt_inf'_iff hDne).mpr hstep_pos)
      have htδ_le1 : t₀ + δ ≤ 1 := by linarith [min_le_left (1 - t₀) (D.inf' hDne stepFun)]
      have htδ_ge0 : 0 ≤ t₀ + δ := by linarith
      have htδ_mem : t₀ + δ ∈ S := by
        refine ⟨⟨htδ_ge0, htδ_le1⟩, fun m hm ↦ ?_⟩
        have hδ_le_m : δ ≤ stepFun m :=
          (min_le_right _ _).trans (Finset.inf'_le stepFun hm)
        set v : ℝ := signedAffine w b c m y - signedAffine w b c m x₀
        have hlin_z : signedAffine w b c m z =
            signedAffine w b c m x₀ + t₀ * v := by
          have hc0 := signedAffine_convex_combo w b c m t₀ x₀ y
          have hv : v = signedAffine w b c m y - signedAffine w b c m x₀ := rfl
          linarith
        have hlin_td : signedAffine w b c m (γ (t₀ + δ)) =
            signedAffine w b c m z + δ * v := by
          have hc1 := signedAffine_convex_combo w b c m (t₀ + δ) x₀ y
          have hv : v = signedAffine w b c m y - signedAffine w b c m x₀ := rfl
          linarith
        rw [hlin_td]
        have hden_pos : 0 < |v| + 1 := by positivity
        have hdv : δ * v ≤ (- signedAffine w b c m z) := by
          calc δ * v ≤ δ * |v| :=
                mul_le_mul_of_nonneg_left (le_abs_self v) hδ_pos.le
            _ ≤ stepFun m * |v| :=
                mul_le_mul_of_nonneg_right hδ_le_m (abs_nonneg v)
            _ = (- signedAffine w b c m z) * (|v| / (|v| + 1)) := by
                simp only [stepFun, v]; ring
            _ ≤ (- signedAffine w b c m z) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr (hneg m hm).le)
                rw [div_le_one hden_pos]
                linarith [abs_nonneg v]
            _ = - signedAffine w b c m z := mul_one _
        linarith
      have hle_sup : t₀ + δ ≤ t₀ := le_csSup hSbdd htδ_mem
      linarith
    · rcases hDne with ⟨m, hmD⟩
      refine ⟨m, hmD, ?_⟩
      have hz_eq_y : z = y := by simp [z, γ, ht₀_eq]
      rw [hz_eq_y]
      have hne_m : c m ≠ c' m := (Finset.mem_filter.mp hmD).2
      have hflip_m : c' m = !c m := by
        cases h1 : c m <;> cases h2 : c' m <;> simp_all
      have hy' := hyR m
      have hrel : signedAffine w b c' m y = - signedAffine w b c m y := by
        cases h1 : c m
        · have h2 : c' m = true := by simp [hflip_m, h1]
          rw [signedAffine_true h2, signedAffine_false h1]
        · have h2 : c' m = false := by simp [hflip_m, h1]
          rw [signedAffine_false h2, signedAffine_true h1, neg_neg]
      linarith
  rcases hex_nonneg with ⟨m, hmD, hm_nonneg⟩
  have hne_m : c m ≠ c' m := (Finset.mem_filter.mp hmD).2
  refine ⟨m, hne_m, ⟨x₀, hx₀B, hx₀R⟩, ⟨z, hzB, fun k ↦ ?_⟩, m, rfl⟩
  by_cases hkm : k = m
  · subst hkm
    rw [signedAffine_flipBit_self]
    linarith
  · rw [signedAffine_flipBit_ne w b c hkm]
    exact hzR k

/-- Any two binary codes whose polyhedra intersect a common convex set `B` are connected by a
finite sequence of one-adjacent transitions within `B`. -/
public theorem reachable_oneAdjacentIn_of_convex [Finite ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) {B : Set (Fin P → ℝ)} (hB : Convex ℝ B)
    {c c' : ι → Bool} (hc : (B ∩ signPolytope w b c).Nonempty)
    (hc' : (B ∩ signPolytope w b c').Nonempty) :
    Relation.ReflTransGen (IsOneAdjacentIn w b B) c c' := by
  have := Fintype.ofFinite ι
  let dist : (ι → Bool) → (ι → Bool) → ℕ :=
    fun u v ↦ (Finset.univ.filter (fun m ↦ u m ≠ v m)).card
  have hmain : ∀ n : ℕ, ∀ u : ι → Bool,
      dist u c' = n → (B ∩ signPolytope w b u).Nonempty →
      Relation.ReflTransGen (IsOneAdjacentIn w b B) u c' := by
    intro n
    induction n with
    | zero =>
      intro u hdist _
      have hu_eq : u = c' := by
        ext m
        by_contra hne
        have hm : m ∈ Finset.univ.filter (fun k ↦ u k ≠ c' k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
        have hpos : 0 < dist u c' := Finset.card_pos.mpr ⟨m, hm⟩
        omega
      rw [hu_eq]
    | succ n ih =>
      intro u hdist hu
      have hne : u ≠ c' := by
        rintro rfl
        simp [dist] at hdist
      obtain ⟨m, hm_ne, hadj⟩ := exists_oneAdjacent_closer_of_convex w b hB hu hc' hne
      have hsub : Finset.univ.filter (fun k ↦ flipBit u m k ≠ c' k) =
          (Finset.univ.filter (fun k ↦ u k ≠ c' k)).erase m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hkm : k = m
        · subst hkm
          have hflip_eq : flipBit u k k = c' k := by
            cases h1 : u k <;> cases h2 : c' k <;> simp_all
          simp only [hflip_eq, ne_eq, not_true_eq_false, false_iff, not_and, Decidable.not_not]
          intro h
          exact h.elim
        · simp [hkm]
      have hdist' : dist (flipBit u m) c' = n := by
        simp only [dist, hsub]
        have hm_mem : m ∈ Finset.univ.filter (fun k ↦ u k ≠ c' k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩
        rw [Finset.card_erase_of_mem hm_mem]
        change dist u c' - 1 = n
        omega
      exact Relation.ReflTransGen.head hadj (ih (flipBit u m) hdist' hadj.2.1)
  exact hmain (dist c c') c rfl hc

end AdjacencyAndConnectivity

section HypercubeAndPrescreening

variable {P : ℕ} {ι : Type*}

/-- Axis-aligned closed hypercube `{x | ∀ j, l j ≤ x j ∧ x j ≤ u j}` in `Fin P → ℝ`. -/
@[expose]
public def hypercubeBox (l u : Fin P → ℝ) : Set (Fin P → ℝ) :=
  pi univ fun j ↦ Icc (l j) (u j)

public lemma hypercubeBox_def (l u : Fin P → ℝ) :
    hypercubeBox l u = pi univ fun j ↦ Icc (l j) (u j) := rfl

@[grind =]
public theorem mem_hypercubeBox_iff {l u x : Fin P → ℝ} :
    x ∈ hypercubeBox l u ↔ ∀ j, l j ≤ x j ∧ x j ≤ u j := by
  simp [hypercubeBox, Pi.le_def, forall_and]

public theorem convex_hypercubeBox (l u : Fin P → ℝ) : Convex ℝ (hypercubeBox l u) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

public theorem isCompact_hypercubeBox (l u : Fin P → ℝ) : IsCompact (hypercubeBox l u) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Hyperplane pre-screening set: indices `m` whose hyperplane `w m ⬝ᵥ x + b m = 0` cuts through
`B`, i.e., both halfspaces `{x | w m ⬝ᵥ x + b m ≤ 0}` and `{x | 0 ≤ w m ⬝ᵥ x + b m}` intersect `B`.
-/
public noncomputable def prescreenHyperplanes [Fintype ι] (w : ι → Fin P → ℝ) (b : ι → ℝ)
    (B : Set (Fin P → ℝ)) : Finset ι :=
  by
    classical
    exact Finset.univ.filter fun m ↦
      (B ∩ {x | dotProduct (w m) x + b m ≤ 0}).Nonempty ∧
      (B ∩ {x | 0 ≤ dotProduct (w m) x + b m}).Nonempty

@[simp, grind =]
public theorem mem_prescreenHyperplanes_iff [Fintype ι] {w : ι → Fin P → ℝ} {b : ι → ℝ}
    {B : Set (Fin P → ℝ)} {m : ι} :
    m ∈ prescreenHyperplanes w b B ↔
      (B ∩ {x | dotProduct (w m) x + b m ≤ 0}).Nonempty ∧
      (B ∩ {x | 0 ≤ dotProduct (w m) x + b m}).Nonempty := by
  classical
  simp [prescreenHyperplanes]

/-- Any one-adjacent transition inside `B` flips a hyperplane index belonging to
`prescreenHyperplanes w b B`. -/
public theorem mem_prescreenHyperplanes_of_oneAdjacentIn [Fintype ι] [DecidableEq ι]
    {w : ι → Fin P → ℝ} {b : ι → ℝ} {B : Set (Fin P → ℝ)} {c : ι → Bool} {m : ι}
    (hadj : IsOneAdjacentIn w b B c (flipBit c m)) :
    m ∈ prescreenHyperplanes w b B := by
  rcases hadj with ⟨⟨x, hxB, hxR⟩, ⟨y, hyB, hyR⟩, _⟩
  rw [mem_prescreenHyperplanes_iff]
  have hxm : signedAffine w b c m x ≤ 0 := hxR m
  have hym : signedAffine w b (flipBit c m) m y ≤ 0 := hyR m
  rw [signedAffine_flipBit_self] at hym
  cases hcm : c m
  · rw [signedAffine_false hcm] at hxm hym
    refine ⟨⟨x, hxB, hxm⟩, ⟨y, hyB, ?_⟩⟩
    change 0 ≤ dotProduct (w m) y + b m
    linarith
  · rw [signedAffine_true hcm] at hxm hym
    refine ⟨⟨y, hyB, ?_⟩, ⟨x, hxB, ?_⟩⟩
    · change dotProduct (w m) y + b m ≤ 0
      linarith
    · change 0 ≤ dotProduct (w m) x + b m
      linarith

end HypercubeAndPrescreening

section GraphBFS

private noncomputable def bfsLoop {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → α → Prop) (visited : Finset α) (queue : List α) : Finset α :=
  by
    classical
    exact match queue with
    | [] => visited
    | c :: rest =>
      let nextSet : Finset α := Finset.univ.filter fun c' ↦ c' ∉ visited ∧ step c c'
      let nextList : List α := nextSet.toList
      bfsLoop step (visited ∪ nextSet) (rest ++ nextList)
termination_by 2 * (Fintype.card α - visited.card) + queue.length
decreasing_by
  classical
  set nextSet : Finset α := Finset.univ.filter fun c' ↦ c' ∉ visited ∧ step c c'
  have hdisj : Disjoint visited nextSet := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2.1 hx
  have hcard_union : (visited ∪ nextSet).card = visited.card + nextSet.card :=
    Finset.card_union_of_disjoint hdisj
  have hcard_le : visited.card + nextSet.card ≤ Fintype.card α := by
    rw [← hcard_union]
    exact Finset.card_le_univ _
  rw [hcard_union, List.length_append, Finset.length_toList, List.length_cons]
  omega

private lemma bfsLoop_subset {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → α → Prop) (visited : Finset α) (queue : List α) :
    visited ⊆ bfsLoop step visited queue := by
  classical
  match queue with
  | [] => simp [bfsLoop]
  | c :: rest =>
    rw [bfsLoop]
    exact Finset.subset_union_left.trans (bfsLoop_subset step _ _)
termination_by 2 * (Fintype.card α - visited.card) + queue.length
decreasing_by
  classical
  set nextSet : Finset α := Finset.univ.filter fun c' ↦ c' ∉ visited ∧ step c c'
  have hdisj : Disjoint visited nextSet := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2.1 hx
  have hcard_union : (visited ∪ nextSet).card = visited.card + nextSet.card :=
    Finset.card_union_of_disjoint hdisj
  have hcard_le : visited.card + nextSet.card ≤ Fintype.card α := by
    rw [← hcard_union]; exact Finset.card_le_univ _
  rw [hcard_union, List.length_append, Finset.length_toList, List.length_cons]
  omega

private lemma bfsLoop_inv {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → α → Prop) (x₀ : α) (visited : Finset α) (queue : List α)
    (hq_vis : ∀ x ∈ queue, x ∈ visited)
    (hvis_reach : ∀ x ∈ visited, Relation.ReflTransGen step x₀ x)
    (hpop_closed : ∀ x ∈ visited, x ∉ queue → ∀ y, step x y → y ∈ visited) :
    (∀ x ∈ bfsLoop step visited queue, Relation.ReflTransGen step x₀ x) ∧
    (∀ x ∈ bfsLoop step visited queue, ∀ y, step x y → y ∈ bfsLoop step visited queue) := by
  classical
  match queue with
  | [] =>
    rw [bfsLoop]
    refine ⟨hvis_reach, fun x hx y hxy ↦ hpop_closed x hx List.not_mem_nil y hxy⟩
  | c :: rest =>
    rw [bfsLoop]
    set nextSet : Finset α := Finset.univ.filter fun c' ↦ c' ∉ visited ∧ step c c'
    set visited' : Finset α := visited ∪ nextSet
    set queue' : List α := rest ++ nextSet.toList
    have hc_vis : c ∈ visited := hq_vis c List.mem_cons_self
    have hc_reach : Relation.ReflTransGen step x₀ c := hvis_reach c hc_vis
    have hq'_vis : ∀ x ∈ queue', x ∈ visited' := by
      intro x hx
      rcases List.mem_append.mp hx with hx_rest | hx_next
      · exact Finset.mem_union_left _ (hq_vis x (List.mem_cons_of_mem c hx_rest))
      · exact Finset.mem_union_right _ (Finset.mem_toList.mp hx_next)
    have hvis'_reach : ∀ x ∈ visited', Relation.ReflTransGen step x₀ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx_v | hx_n
      · exact hvis_reach x hx_v
      · have hstep : step c x := (Finset.mem_filter.mp hx_n).2.2
        exact Relation.ReflTransGen.tail hc_reach hstep
    have hpop'_closed : ∀ x ∈ visited', x ∉ queue' → ∀ y, step x y → y ∈ visited' := by
      intro x hx hx_nq y hxy
      have hx_v : x ∈ visited := by
        rcases Finset.mem_union.mp hx with hx_v | hx_n
        · exact hx_v
        · exfalso; exact hx_nq (List.mem_append_right _ (Finset.mem_toList.mpr hx_n))
      by_cases hxc : x = c
      · subst hxc
        by_cases hy_v : y ∈ visited
        · exact Finset.mem_union_left _ hy_v
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_v, hxy⟩)
      · have hx_nq0 : x ∉ c :: rest := by
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hx_rest
          · exact hxc rfl
          · exact hx_nq (List.mem_append_left _ hx_rest)
        exact Finset.mem_union_left _ (hpop_closed x hx_v hx_nq0 y hxy)
    exact bfsLoop_inv step x₀ visited' queue' hq'_vis hvis'_reach hpop'_closed
termination_by 2 * (Fintype.card α - visited.card) + queue.length
decreasing_by
  classical
  set nextSet : Finset α := Finset.univ.filter fun c' ↦ c' ∉ visited ∧ step c c'
  have hdisj : Disjoint visited nextSet := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2.1 hx
  have hcard_union : (visited ∪ nextSet).card = visited.card + nextSet.card :=
    Finset.card_union_of_disjoint hdisj
  have hcard_le : visited.card + nextSet.card ≤ Fintype.card α := by
    rw [← hcard_union]; exact Finset.card_le_univ _
  rw [hcard_union, List.length_append, Finset.length_toList, List.length_cons]
  omega

/-- Breadth-first traversal of a finite graph `(α, step)` starting from `x₀`. -/
public noncomputable def bfsTraverse {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → α → Prop) (x₀ : α) : Finset α :=
  bfsLoop step {x₀} [x₀]

public theorem self_mem_bfsTraverse {α : Type*} [Fintype α] [DecidableEq α]
    (step : α → α → Prop) (x₀ : α) :
    x₀ ∈ bfsTraverse step x₀ :=
  bfsLoop_subset step {x₀} [x₀] (Finset.mem_singleton_self x₀)

/-- Exact characterization of breadth-first traversal: `y ∈ bfsTraverse step x₀` if and only if
`y` is reachable from `x₀` via a finite path of `step`-edges. -/
@[simp, grind =]
public theorem mem_bfsTraverse_iff {α : Type*} [Fintype α] [DecidableEq α]
    {step : α → α → Prop} {x₀ y : α} :
    y ∈ bfsTraverse step x₀ ↔ Relation.ReflTransGen step x₀ y := by
  have hinv := bfsLoop_inv step x₀ {x₀} [x₀]
    (fun x hx ↦ by simpa using hx)
    (fun x hx ↦ by obtain rfl := Finset.mem_singleton.mp hx; exact Relation.ReflTransGen.refl)
    (fun x hx hnq ↦ by exfalso; exact hnq (by simpa using hx))
  refine ⟨hinv.1 y, fun hreach ↦ ?_⟩
  induction hreach with
  | refl => exact self_mem_bfsTraverse step x₀
  | @tail b c _ hbc ih => exact hinv.2 b ih c hbc

/-- Complexity bound for binary-vector BFS: if every transition in `step` agrees with its source
outside a subset `T : Finset ι`, then at most `2 ^ T.card` binary vectors are visited. -/
public theorem card_bfsTraverse_boolFun_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {step : (ι → Bool) → (ι → Bool) → Prop} (T : Finset ι)
    (hstep : ∀ u v, step u v → ∀ k ∉ T, v k = u k) (c₀ : ι → Bool) :
    (bfsTraverse step c₀).card ≤ 2 ^ T.card := by
  have hag : ∀ u, Relation.ReflTransGen step c₀ u → ∀ k ∉ T, u k = c₀ k := by
    intro u hreach
    induction hreach with
    | refl => intro _ _; rfl
    | @tail a b _ hab ih =>
      intro k hkT
      exact (hstep a b hab k hkT).trans (ih k hkT)
  let restrict : (ι → Bool) → (T → Bool) := fun c k ↦ c k.val
  have hinj : Set.InjOn restrict (bfsTraverse step c₀) := by
    intro u hu v hv huv
    have hreach_u := mem_bfsTraverse_iff.mp hu
    have hreach_v := mem_bfsTraverse_iff.mp hv
    ext k
    by_cases hkT : k ∈ T
    · exact congrFun huv ⟨k, hkT⟩
    · exact (hag u hreach_u k hkT).trans (hag v hreach_v k hkT).symm
  have hle := Finset.card_le_card_of_injOn restrict (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hle

/-- Bounded halfspace BFS traversal starting from `x₀ ∈ B` using pre-screened one-adjacent
transitions within `B`. -/
@[expose]
public noncomputable def bfsTraverseHalfspaces {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) :
    Finset (ι → Bool) :=
  bfsTraverse
    (fun c c' ↦ ∃ m ∈ prescreenHyperplanes w b B,
      c' = flipBit c m ∧ (B ∩ signPolytope w b c').Nonempty)
    (encodeHalfspaces w b x₀)

public lemma bfsTraverseHalfspaces_def {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) :
    bfsTraverseHalfspaces w b B x₀ =
      bfsTraverse
        (fun c c' ↦ ∃ m ∈ prescreenHyperplanes w b B,
          c' = flipBit c m ∧ (B ∩ signPolytope w b c').Nonempty)
        (encodeHalfspaces w b x₀) := rfl

/-- Thoroughness of bounded halfspace BFS: for any convex set `B` and `x₀ ∈ B`,
`bfsTraverseHalfspaces w b B x₀` visits every binary code `c` whose polyhedron intersects `B`. -/
public theorem mem_bfsTraverseHalfspaces_iff {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin P → ℝ} {b : ι → ℝ} {B : Set (Fin P → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin P → ℝ} (hx₀ : x₀ ∈ B) {c : ι → Bool} :
    c ∈ bfsTraverseHalfspaces w b B x₀ ↔ (B ∩ signPolytope w b c).Nonempty := by
  have hc₀ : (B ∩ signPolytope w b (encodeHalfspaces w b x₀)).Nonempty :=
    ⟨x₀, hx₀, mem_signPolytope_encodeHalfspaces w b x₀⟩
  rw [bfsTraverseHalfspaces_def, mem_bfsTraverse_iff]
  refine ⟨fun hreach ↦ ?_, fun hc ↦ ?_⟩
  · induction hreach with
    | refl => exact hc₀
    | @tail u v _ huv _ =>
      rcases huv with ⟨_, _, rfl, hne⟩
      exact hne
  · have hreach1 : Relation.ReflTransGen (IsOneAdjacentIn w b B) (encodeHalfspaces w b x₀) c :=
      reachable_oneAdjacentIn_of_convex w b hB hc₀ hc
    clear hc
    induction hreach1 with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases huv with ⟨hu_ne, hv_ne, m, rfl⟩
      have hadj : IsOneAdjacentIn w b B u (flipBit u m) := ⟨hu_ne, hv_ne, m, rfl⟩
      have hmT : m ∈ prescreenHyperplanes w b B :=
        mem_prescreenHyperplanes_of_oneAdjacentIn hadj
      exact Relation.ReflTransGen.tail ih ⟨m, hmT, rfl, hv_ne⟩

/-- Point coverage of bounded halfspace BFS: every point `x ∈ B` belongs to `signPolytope w b c`
for some code `c ∈ bfsTraverseHalfspaces w b B x₀`. -/
public theorem exists_mem_bfsTraverseHalfspaces_mem {P : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : ι → Fin P → ℝ} {b : ι → ℝ} {B : Set (Fin P → ℝ)} (hB : Convex ℝ B)
    {x₀ : Fin P → ℝ} (hx₀ : x₀ ∈ B) {x : Fin P → ℝ} (hx : x ∈ B) :
    ∃ c ∈ bfsTraverseHalfspaces w b B x₀, x ∈ signPolytope w b c := by
  refine ⟨encodeHalfspaces w b x, ?_, mem_signPolytope_encodeHalfspaces w b x⟩
  rw [mem_bfsTraverseHalfspaces_iff hB hx₀]
  exact ⟨x, hx, mem_signPolytope_encodeHalfspaces w b x⟩

/-- Pre-screening cardinality bound: the number of polyhedra visited by `bfsTraverseHalfspaces`
is at most `2 ^ (prescreenHyperplanes w b B).card`. -/
public theorem card_bfsTraverseHalfspaces_le {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (B : Set (Fin P → ℝ)) (x₀ : Fin P → ℝ) :
    (bfsTraverseHalfspaces w b B x₀).card ≤ 2 ^ (prescreenHyperplanes w b B).card := by
  refine card_bfsTraverse_boolFun_le (prescreenHyperplanes w b B) ?_ (encodeHalfspaces w b x₀)
  rintro u v ⟨m, hmT, rfl, _⟩ k hkT
  have hkm : k ≠ m := fun h ↦ hkT (h ▸ hmT)
  exact flipBit_ne u hkm

end GraphBFS

section Witnesses

/-- Nontrivial `Fin 2 → ℝ` witness for `bfsTraverseHalfspaces` and pre-screening on a hypercube
cut by 2 orthogonal hyperplanes (`x₀ = 0` and `x₁ = 0`). -/
example :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (l u : Fin 2 → ℝ),
      (hypercubeBox l u).Nonempty ∧
      (prescreenHyperplanes w b (hypercubeBox l u)).card = 2 ∧
      (bfsTraverseHalfspaces w b (hypercubeBox l u) ![1, 1]).card = 4 := by
  let w : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
  let b : Fin 2 → ℝ := ![0, 0]
  let l : Fin 2 → ℝ := ![-1, -1]
  let u : Fin 2 → ℝ := ![1, 1]
  have hbox : (hypercubeBox l u).Nonempty :=
    ⟨![0, 0], fun j ↦ by fin_cases j <;> norm_num [l, u]⟩
  have hT : prescreenHyperplanes w b (hypercubeBox l u) = Finset.univ := by
    ext m
    fin_cases m <;> simp only [mem_prescreenHyperplanes_iff, Finset.mem_univ, iff_true]
    · exact
        ⟨⟨![-1, 0], fun j ↦ by fin_cases j <;> norm_num [l, u], by norm_num [w, b, dotProduct]⟩,
         ⟨![1, 0], fun j ↦ by fin_cases j <;> norm_num [l, u], by norm_num [w, b, dotProduct]⟩⟩
    · exact
        ⟨⟨![0, -1], fun j ↦ by fin_cases j <;> norm_num [l, u], by norm_num [w, b, dotProduct]⟩,
         ⟨![0, 1], fun j ↦ by fin_cases j <;> norm_num [l, u], by norm_num [w, b, dotProduct]⟩⟩
  have hbfs : bfsTraverseHalfspaces w b (hypercubeBox l u) ![1, 1] = Finset.univ := by
    ext c
    simp only [Finset.mem_univ, iff_true]
    rw [mem_bfsTraverseHalfspaces_iff (convex_hypercubeBox l u)
      (fun j ↦ by fin_cases j <;> norm_num [l, u])]
    cases h0 : c 0 <;> cases h1 : c 1
    · refine ⟨![-1, -1], fun j ↦ by fin_cases j <;> norm_num [l, u], ?_⟩
      rw [mem_signPolytope_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [signedAffine_false h0]; norm_num [w, b, dotProduct]
      · rw [signedAffine_false h1]; norm_num [w, b, dotProduct]
    · refine ⟨![-1, 1], fun j ↦ by fin_cases j <;> norm_num [l, u], ?_⟩
      rw [mem_signPolytope_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [signedAffine_false h0]; norm_num [w, b, dotProduct]
      · rw [signedAffine_true h1]; norm_num [w, b, dotProduct]
    · refine ⟨![1, -1], fun j ↦ by fin_cases j <;> norm_num [l, u], ?_⟩
      rw [mem_signPolytope_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [signedAffine_true h0]; norm_num [w, b, dotProduct]
      · rw [signedAffine_false h1]; norm_num [w, b, dotProduct]
    · refine ⟨![1, 1], fun j ↦ by fin_cases j <;> norm_num [l, u], ?_⟩
      rw [mem_signPolytope_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [signedAffine_true h0]; norm_num [w, b, dotProduct]
      · rw [signedAffine_true h1]; norm_num [w, b, dotProduct]
  refine ⟨w, b, l, u, hbox, ?_, ?_⟩
  · rw [hT]; simp
  · rw [hbfs]; simp

end Witnesses

end PaperLib.Optimization
