module

public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import Mathlib.Combinatorics.Colex
public import Mathlib.Topology.Constructions

import Mathlib.Topology.Compactness.Compact

/-!
# Baire-Space Continuity, Compactness, and Sharpness for Single-Oracle Programs

This module develops the topological continuity and compactness theory of single-oracle programs
(`TauCeti.Oracle.Single.Code`) on Baire space `ℕ → ℕ`, establishing clopenness of halting fibers,
openness of convergence domains, continuity of oracle and use functionals, uniform fuel and use
bounds on compact sets of oracles, bounded-branching trees, and set oracles, and sharpness on full
Baire space via `comp oracle oracle`.

## Main results

- `PaperLib.Oracle.Single.Code.isClopen_evaln_eq_some`,
  `PaperLib.Oracle.Single.Code.isOpen_isSome_evaln`,
  `PaperLib.Oracle.Single.Code.isClopen_mem_evalHalt`,
  `PaperLib.Oracle.Single.Code.isOpen_mem_eval`,
  `PaperLib.Oracle.Single.Code.isOpen_mem_evalUse`,
  `PaperLib.Oracle.Single.Code.isOpen_dom_eval`,
  `PaperLib.Oracle.Single.Code.continuous_get_eval`,
  `PaperLib.Oracle.Single.Code.continuous_get_evalUse`,
  `PaperLib.Oracle.Single.Code.continuous_evalFun`,
  `PaperLib.Oracle.Single.Code.continuous_evalUseFun`: clopen halting fibers, open convergence
  domains, and Baire-space continuity on convergence subsets.
- `PaperLib.Oracle.Single.Code.isCompact_forall_le`,
  `PaperLib.Oracle.Single.Code.exists_uniform_evaln_of_isCompact`,
  `PaperLib.Oracle.Single.Code.exists_uniform_use_bound_of_isCompact`,
  `PaperLib.Oracle.Single.Code.finite_outputs_of_isCompact`,
  `PaperLib.Oracle.Single.Code.finite_uses_of_isCompact`,
  `PaperLib.Oracle.Single.Code.exists_uniform_evaln_of_forall_le`,
  `PaperLib.Oracle.Single.Code.exists_uniform_use_bound_of_forall_le`,
  `PaperLib.Oracle.Single.Code.forall_setAnswers_isSome_iff_forall_lt_two_pow`,
  `PaperLib.Oracle.Single.Code.forall_dom_eval_oracle_iff_exists_forall_setAnswers_isSome`,
  `PaperLib.Oracle.Single.Code.forall_dom_eval_oracle_iff_exists_uniform_fuel`,
  `PaperLib.Oracle.Single.Code.exists_uniform_use_bound_oracle`: uniform fuel and use bounds on
  compact oracle sets, bounded-branching trees, and set oracles.
- `PaperLib.Oracle.Single.Code.evalHalt_comp_oracle_oracle_zero`,
  `PaperLib.Oracle.Single.Code.eval_comp_oracle_oracle_zero`,
  `PaperLib.Oracle.Single.Code.evalUse_comp_oracle_oracle_zero`,
  `PaperLib.Oracle.Single.Code.dom_eval_comp_oracle_oracle_zero`,
  `PaperLib.Oracle.Single.Code.not_exists_uniform_use_bound_comp_oracle_oracle_zero`,
  `PaperLib.Oracle.Single.Code.not_exists_uniform_evaln_comp_oracle_oracle_zero`: sharpness of
  compactness on full Baire space via `comp oracle oracle`.

## References

- [S. C. Kleene and E. L. Post, *The Upper Semi-Lattice of Degrees of Recursive
  Unsolvability*][kleene_post_1954] (Ann. of Math., 1954, DOI: 10.2307/1969708).
- [J. Myhill and J. C. Shepherdson, *Effective Operations on Partial Recursive
  Functions*][myhill_shepherdson_1955] (Z. Math. Logik Grundlag. Math., 1955,
  DOI: 10.1002/malq.19550010407).
- [H. G. Rice, *On Completely Recursively Enumerable Classes and Their Key Arrays*][rice_1956]
  (J. Symbolic Logic, 1956, DOI: 10.2307/2269105).
- [R. I. Soare, *Recursively Enumerable Sets and Degrees*][soare1987] (Springer-Verlag, 1987,
  DOI: 10.1007/978-3-662-02460-7).
- [P. Odifreddi, *Classical Recursion Theory*][odifreddi1989] (Elsevier, 1989,
  ISBN: 9780444872951).
- [R. I. Soare, *Turing Computability: Theory and Applications*][soare_2016] (Springer-Verlag,
  2016, DOI: 10.1007/978-3-642-31933-4).
-/

public section

namespace PaperLib.Oracle.Single.Code

open TauCeti.Oracle.Single TauCeti.Oracle.Single.Code

/-! ### Clopen halting fibers and continuity on Baire space -/

section Continuity

private theorem isOpen_prefix_cylinder (O : ℕ → ℕ) (u : ℕ) :
    IsOpen {O' : ℕ → ℕ | ∀ z < u, O' z = O z} := by
  have heq : {O' : ℕ → ℕ | ∀ z < u, O' z = O z} =
      (Finset.range u : Set ℕ).pi fun z ↦ ({O z} : Set ℕ) := by
    ext O'; simp
  rw [heq]
  exact isOpen_set_pi (Finset.finite_toSet _) fun z _ ↦ isOpen_discrete _

/-- For fixed fuel `k`, program `c`, input `x`, and halting record `d`, the fiber of total oracles
for which `evaln` produces `some d` is clopen in Baire space `ℕ → ℕ`. -/
theorem isClopen_evaln_eq_some (k : ℕ) (c : Code) (x : ℕ) (d : Halt) :
    IsClopen {O : ℕ → ℕ | evaln (fun z ↦ some (O z)) k c x = some d} := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun O hO ↦ ?_),
    isOpen_iff_forall_mem_open.2 fun O hO ↦ ?_⟩
  · refine ⟨{O' : ℕ → ℕ | ∀ z < d.use, O' z = O z}, fun O' hcyl hO' ↦ hO ?_,
      isOpen_prefix_cylinder O d.use, fun _ _ ↦ rfl⟩
    exact evaln_eq_some_of_eqOn hO' fun z hz ↦ by simp [hcyl z (Set.mem_Iio.1 hz)]
  · refine ⟨{O' : ℕ → ℕ | ∀ z < d.use, O' z = O z}, fun O' hcyl ↦ ?_,
      isOpen_prefix_cylinder O d.use, fun _ _ ↦ rfl⟩
    exact evaln_eq_some_of_eqOn hO fun z hz ↦ by simp [hcyl z (Set.mem_Iio.1 hz)]

/-- For fixed fuel `k`, program `c`, and input `x`, the set of total oracles on which `evaln`
halts is open in Baire space `ℕ → ℕ`. -/
theorem isOpen_isSome_evaln (k : ℕ) (c : Code) (x : ℕ) :
    IsOpen {O : ℕ → ℕ | (evaln (fun z ↦ some (O z)) k c x).isSome} := by
  have heq : {O : ℕ → ℕ | (evaln (fun z ↦ some (O z)) k c x).isSome} =
      ⋃ d : Halt, {O : ℕ → ℕ | evaln (fun z ↦ some (O z)) k c x = some d} := by
    ext O; simp [Option.isSome_iff_exists]
  rw [heq]
  exact isOpen_iUnion fun d ↦ (isClopen_evaln_eq_some k c x d).2

/-- **Clopenness of halting fibers.** For any program `c`, input `x`, and halting record `d : Halt`,
the set `{O : ℕ → ℕ | d ∈ evalHalt (O : ℕ →. ℕ) c x}` is clopen in Baire space `ℕ → ℕ`: the prefix
cylinder below `d.use` witnesses openness of both the fiber and its complement. -/
theorem isClopen_mem_evalHalt (c : Code) (x : ℕ) (d : Halt) :
    IsClopen {O : ℕ → ℕ | d ∈ evalHalt (O : ℕ →. ℕ) c x} := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun O hO ↦ ?_),
    isOpen_iff_forall_mem_open.2 fun O hO ↦ ?_⟩
  · refine ⟨{O' : ℕ → ℕ | ∀ z < d.use, O' z = O z}, fun O' hcyl hO' ↦ hO ?_,
      isOpen_prefix_cylinder O d.use, fun _ _ ↦ rfl⟩
    exact mem_evalHalt_of_eqOn hO' fun z hz ↦ by simp [hcyl z (Set.mem_Iio.1 hz)]
  · refine ⟨{O' : ℕ → ℕ | ∀ z < d.use, O' z = O z}, fun O' hcyl ↦ ?_,
      isOpen_prefix_cylinder O d.use, fun _ _ ↦ rfl⟩
    exact mem_evalHalt_of_eqOn hO fun z hz ↦ by simp [hcyl z (Set.mem_Iio.1 hz)]

/-- For any program `c`, input `x`, and output `y`, `{O : ℕ → ℕ | y ∈ eval (O : ℕ →. ℕ) c x}` is
open in Baire space `ℕ → ℕ`. -/
theorem isOpen_mem_eval (c : Code) (x y : ℕ) :
    IsOpen {O : ℕ → ℕ | y ∈ eval (O : ℕ →. ℕ) c x} := by
  have heq : {O : ℕ → ℕ | y ∈ eval (O : ℕ →. ℕ) c x} =
      ⋃ u : ℕ, {O : ℕ → ℕ | (⟨y, u⟩ : Halt) ∈ evalHalt (O : ℕ →. ℕ) c x} := by
    ext O; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mk_mem_evalHalt_iff]
    exact ⟨fun hy ↦
      ⟨(evalUse (O : ℕ →. ℕ) c x).get (dom_evalUse_iff.2 (Part.dom_iff_mem.2 ⟨y, hy⟩)),
      hy, Part.get_mem _⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
  rw [heq]
  exact isOpen_iUnion fun u ↦ (isClopen_mem_evalHalt c x ⟨y, u⟩).2

/-- For any program `c`, input `x`, and use `u`, `{O : ℕ → ℕ | u ∈ evalUse (O : ℕ →. ℕ) c x}` is
open in Baire space `ℕ → ℕ`. -/
theorem isOpen_mem_evalUse (c : Code) (x u : ℕ) :
    IsOpen {O : ℕ → ℕ | u ∈ evalUse (O : ℕ →. ℕ) c x} := by
  have heq : {O : ℕ → ℕ | u ∈ evalUse (O : ℕ →. ℕ) c x} =
      ⋃ y : ℕ, {O : ℕ → ℕ | (⟨y, u⟩ : Halt) ∈ evalHalt (O : ℕ →. ℕ) c x} := by
    ext O; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mk_mem_evalHalt_iff]
    exact ⟨fun hu ↦ ⟨(eval (O : ℕ →. ℕ) c x).get (dom_evalUse_iff.1 (Part.dom_iff_mem.2 ⟨u, hu⟩)),
      Part.get_mem _, hu⟩, fun ⟨_, _, hu⟩ ↦ hu⟩
  rw [heq]
  exact isOpen_iUnion fun y ↦ (isClopen_mem_evalHalt c x ⟨y, u⟩).2

/-- For any program `c` and input `x`, the convergence domain
`{O : ℕ → ℕ | (eval (O : ℕ →. ℕ) c x).Dom}` is open in Baire space `ℕ → ℕ`. -/
theorem isOpen_dom_eval (c : Code) (x : ℕ) :
    IsOpen {O : ℕ → ℕ | (eval (O : ℕ →. ℕ) c x).Dom} := by
  have heq : {O : ℕ → ℕ | (eval (O : ℕ →. ℕ) c x).Dom} =
      ⋃ y : ℕ, {O : ℕ → ℕ | y ∈ eval (O : ℕ →. ℕ) c x} := by
    ext O; simp [Part.dom_iff_mem]
  rw [heq]
  exact isOpen_iUnion (isOpen_mem_eval c x)

/-- On any subset `S : Set (ℕ → ℕ)` where `eval (O : ℕ →. ℕ) c x` converges, the output map
`O ↦ (eval (O : ℕ →. ℕ) c x).get _` is continuous. -/
theorem continuous_get_eval {S : Set (ℕ → ℕ)} {c : Code} {x : ℕ}
    (hS : ∀ O ∈ S, (eval (O : ℕ →. ℕ) c x).Dom) :
    Continuous fun O : S ↦ (eval ((O : ℕ → ℕ) : ℕ →. ℕ) c x).get (hS O.val O.property) := by
  rw [continuous_discrete_rng]
  intro y
  have heq : (fun O : S ↦ (eval ((O : ℕ → ℕ) : ℕ →. ℕ) c x).get (hS O.val O.property)) ⁻¹' {y} =
      Subtype.val ⁻¹' {O : ℕ → ℕ | y ∈ eval (O : ℕ →. ℕ) c x} := by
    ext O; simp [Part.get_eq_iff_mem]
  rw [heq]
  exact (isOpen_mem_eval c x y).preimage continuous_subtypeVal

/-- On any subset `S : Set (ℕ → ℕ)` where `eval (O : ℕ →. ℕ) c x` converges, the use map
`O ↦ (evalUse (O : ℕ →. ℕ) c x).get _` is continuous. -/
theorem continuous_get_evalUse {S : Set (ℕ → ℕ)} {c : Code} {x : ℕ}
    (hS : ∀ O ∈ S, (eval (O : ℕ →. ℕ) c x).Dom) :
    Continuous fun O : S ↦
      (evalUse ((O : ℕ → ℕ) : ℕ →. ℕ) c x).get (dom_evalUse_iff.2 (hS O.val O.property)) := by
  rw [continuous_discrete_rng]
  intro u
  have heq : (fun O : S ↦
        (evalUse ((O : ℕ →
            ℕ) : ℕ →. ℕ) c x).get (dom_evalUse_iff.2 (hS O.val O.property))) ⁻¹' {u} =
      Subtype.val ⁻¹' {O : ℕ → ℕ | u ∈ evalUse (O : ℕ →. ℕ) c x} := by
    ext O; simp [Part.get_eq_iff_mem]
  rw [heq]
  exact (isOpen_mem_evalUse c x u).preimage continuous_subtypeVal

/-- Any oracle functional `S → (ℕ → ℕ)` computed by a program `c` that halts on all inputs across
`S : Set (ℕ → ℕ)` is continuous for the product topology on Baire space. -/
theorem continuous_evalFun {S : Set (ℕ → ℕ)} {c : Code}
    (hS : ∀ O ∈ S, ∀ x, (eval (O : ℕ →. ℕ) c x).Dom) :
    Continuous (fun O : S ↦ fun x ↦ (eval ((O : ℕ →
        ℕ) : ℕ →. ℕ) c x).get (hS O.val O.property x)) :=
  continuous_pi_iff.2 fun x ↦ continuous_get_eval fun O hO ↦ hS O hO x

/-- When a program `c` halts on all inputs across `S : Set (ℕ → ℕ)`, the induced use functional
`S → (ℕ → ℕ)` is continuous on `S`. -/
theorem continuous_evalUseFun {S : Set (ℕ → ℕ)} {c : Code}
    (hS : ∀ O ∈ S, ∀ x, (eval (O : ℕ →. ℕ) c x).Dom) :
    Continuous (fun O : S ↦ fun x ↦
      (evalUse ((O : ℕ → ℕ) : ℕ →. ℕ) c x).get (dom_evalUse_iff.2 (hS O.val O.property x))) :=
  continuous_pi_iff.2 fun x ↦ continuous_get_evalUse fun O hO ↦ hS O hO x

end Continuity

/-! ### Compactness on bounded-branching trees and set oracles, and sharpness -/

section Compactness

/-- **Compactness of bounded-branching trees.** For any coordinatewise bound `b : ℕ → ℕ`, the tree
`{O : ℕ → ℕ | ∀ z, O z ≤ b z}` is compact in Baire space `ℕ → ℕ`. -/
theorem isCompact_forall_le (b : ℕ → ℕ) : IsCompact {O : ℕ → ℕ | ∀ z, O z ≤ b z} := by
  have heq : {O : ℕ → ℕ | ∀ z, O z ≤ b z} = Set.univ.pi fun z ↦ Set.Iic (b z) := by
    ext O; simp
  rw [heq]
  exact isCompact_univ_pi fun z ↦ (Set.finite_Iic (b z)).isCompact

/-- **Uniform fuel on compact oracle sets.** If `K : Set (ℕ → ℕ)` is compact and `eval` of `c` at
`x` converges for every `O ∈ K`, then a single fuel `k` suffices for `evaln` to halt across all
`O ∈ K`. -/
theorem exists_uniform_evaln_of_isCompact {K : Set (ℕ → ℕ)} (hK : IsCompact K) {c : Code} {x : ℕ}
    (hdom : ∀ O ∈ K, (eval (O : ℕ →. ℕ) c x).Dom) :
    ∃ k : ℕ, ∀ O ∈ K, (evaln (fun z ↦ some (O z)) k c x).isSome := by
  let U : ℕ → Set (ℕ → ℕ) := fun k ↦ {O : ℕ → ℕ | (evaln (fun z ↦ some (O z)) k c x).isSome}
  have hcover : K ⊆ ⋃ k : ℕ, U k := by
    intro O hO
    have hHalt : (evalHalt (O : ℕ →. ℕ) c x).Dom := dom_evalHalt_iff.2 (hdom O hO)
    obtain ⟨k, hk⟩ := mem_evalHalt_coe_iff.1 (Part.get_mem hHalt)
    exact Set.mem_iUnion.2 ⟨k, by simp [U, hk]⟩
  have hdir : Directed (· ⊆ ·) U := by
    refine directed_of_isDirected_le fun k₁ k₂ hle O hO ↦ ?_
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hO
    exact Option.isSome_iff_exists.2 ⟨d, evaln_mono hle hd⟩
  exact hK.elim_directed_cover U (fun k ↦ isOpen_isSome_evaln k c x) hcover hdir

/-- **Uniform fuel and use bound on compact oracle sets.** Over a compact set `K : Set (ℕ → ℕ)` on
which `eval (O : ℕ →. ℕ) c x` converges, there exists `k : ℕ` bounding both the halting fuel and
the oracle use `evalUse` uniformly across all `O ∈ K`. -/
theorem exists_uniform_use_bound_of_isCompact {K : Set (ℕ → ℕ)} (hK : IsCompact K) {c : Code}
    {x : ℕ} (hdom : ∀ O ∈ K, (eval (O : ℕ →. ℕ) c x).Dom) :
    ∃ k : ℕ, ∀ O ∈ K,
      (evaln (fun z ↦ some (O z)) k c x).isSome ∧ ∀ u ∈ evalUse (O : ℕ →. ℕ) c x, u ≤ k := by
  obtain ⟨k, hk⟩ := exists_uniform_evaln_of_isCompact hK hdom
  refine ⟨k, fun O hO ↦ ⟨hk O hO, fun u hu ↦ ?_⟩⟩
  refine le_of_mem_evalUse_of_evaln_isSome ?_ hu
  simpa using hk O hO

/-- Over a compact set `K : Set (ℕ → ℕ)` on which `eval (O : ℕ →. ℕ) c x` converges, only finitely
many outputs occur across `O ∈ K`. -/
theorem finite_outputs_of_isCompact {K : Set (ℕ → ℕ)} (hK : IsCompact K) {c : Code} {x : ℕ}
    (hdom : ∀ O ∈ K, (eval (O : ℕ →. ℕ) c x).Dom) :
    {y : ℕ | ∃ O ∈ K, y ∈ eval (O : ℕ →. ℕ) c x}.Finite := by
  have hK' : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.1 hK
  have himg : IsCompact
      ((fun O : K ↦ (eval ((O : ℕ → ℕ) : ℕ →. ℕ) c x).get (hdom O.val O.property)) '' Set.univ) :=
    hK'.image (continuous_get_eval hdom)
  refine himg.finite_of_discrete.subset ?_
  rintro y ⟨O, hO, hy⟩
  exact ⟨⟨O, hO⟩, trivial, Part.get_eq_of_mem hy (hdom O hO)⟩

/-- Over a compact set `K : Set (ℕ → ℕ)` on which `eval (O : ℕ →. ℕ) c x` converges, only finitely
many uses occur across `O ∈ K`. -/
theorem finite_uses_of_isCompact {K : Set (ℕ → ℕ)} (hK : IsCompact K) {c : Code} {x : ℕ}
    (hdom : ∀ O ∈ K, (eval (O : ℕ →. ℕ) c x).Dom) :
    {u : ℕ | ∃ O ∈ K, u ∈ evalUse (O : ℕ →. ℕ) c x}.Finite := by
  have hK' : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.1 hK
  have himg : IsCompact
      ((fun O : K ↦
        (evalUse ((O : ℕ → ℕ) : ℕ →. ℕ) c x).get (dom_evalUse_iff.2 (hdom O.val O.property))) ''
        Set.univ) :=
    hK'.image (continuous_get_evalUse hdom)
  refine himg.finite_of_discrete.subset ?_
  rintro u ⟨O, hO, hu⟩
  exact ⟨⟨O, hO⟩, trivial, Part.get_eq_of_mem hu (dom_evalUse_iff.2 (hdom O hO))⟩

/-- **Uniform fuel on bounded-branching trees.** If `eval` of `c` at `x` converges for every total
oracle bounded coordinatewise by `b`, then a single fuel `k` suffices across all such oracles. -/
theorem exists_uniform_evaln_of_forall_le (b : ℕ → ℕ) {c : Code} {x : ℕ}
    (hdom : ∀ O : ℕ → ℕ, (∀ z, O z ≤ b z) → (eval (O : ℕ →. ℕ) c x).Dom) :
    ∃ k : ℕ, ∀ O : ℕ → ℕ, (∀ z, O z ≤ b z) → (evaln (fun z ↦ some (O z)) k c x).isSome :=
  exists_uniform_evaln_of_isCompact (isCompact_forall_le b) hdom

/-- **Uniform fuel and use bound on bounded-branching trees.** -/
theorem exists_uniform_use_bound_of_forall_le (b : ℕ → ℕ) {c : Code} {x : ℕ}
    (hdom : ∀ O : ℕ → ℕ, (∀ z, O z ≤ b z) → (eval (O : ℕ →. ℕ) c x).Dom) :
    ∃ k : ℕ, ∀ O : ℕ → ℕ, (∀ z, O z ≤ b z) →
      (evaln (fun z ↦ some (O z)) k c x).isSome ∧ ∀ u ∈ evalUse (O : ℕ →. ℕ) c x, u ≤ k :=
  exists_uniform_use_bound_of_isCompact (isCompact_forall_le b) hdom

/-- **Finite prefix equivalence for set oracles.** At fuel `k`, `evaln (setAnswers A) k c x` halts
for every `A : Set ℕ` if and only if it halts for the `2 ^ k` finite sets coded by `m < 2 ^ k` via
`Finset.equivBitIndices`. -/
theorem forall_setAnswers_isSome_iff_forall_lt_two_pow {k : ℕ} {c : Code} {x : ℕ} :
    (∀ A : Set ℕ, (evaln (setAnswers A) k c x).isSome) ↔
      ∀ m < 2 ^ k, (evaln (setAnswers (Finset.equivBitIndices m)) k c x).isSome := by
  refine ⟨fun h m _ ↦ h (Finset.equivBitIndices m), ?_⟩
  · intro hm A
    classical
    let D : Finset ℕ := (Finset.range k).filter (· ∈ A)
    let m : ℕ := Finset.equivBitIndices.symm D
    have hm_lt : m < 2 ^ k := by
      dsimp only [m]
      rw [Finset.equivBitIndices_symm_apply]
      exact Nat.geomSum_lt (by decide : 2 ≤ 2) fun z hz ↦
        Finset.mem_range.1 (Finset.mem_filter.1 hz).1
    have hm_some : (evaln (setAnswers D) k c x).isSome := by
      simpa [m, Finset.equivBitIndices.apply_symm_apply] using hm m hm_lt
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hm_some
    have huse : d.use ≤ k := evaln_use_le hd
    have heq : Set.EqOn (setAnswers D) (setAnswers A) (Set.Iio d.use) :=
      eqOn_setAnswers_iff.2 fun z hz ↦ by
        have hzk : z < k := (Set.mem_Iio.1 hz).trans_le huse
        simp [D, hzk]
    exact Option.isSome_iff_exists.2 ⟨d, evaln_eq_some_of_eqOn hd heq⟩

/-- `eval A.oracle c x` converges for every set `A : Set ℕ` if and only if some uniform fuel `k`
makes `evaln (setAnswers A) k c x` halt for every `A : Set ℕ`. -/
theorem forall_dom_eval_oracle_iff_exists_forall_setAnswers_isSome {c : Code} {x : ℕ} :
    (∀ A : Set ℕ, (eval A.oracle c x).Dom) ↔
      ∃ k : ℕ, ∀ A : Set ℕ, (evaln (setAnswers A) k c x).isSome := by
  constructor
  · intro hdom
    have hle : ∀ O : ℕ → ℕ, (∀ z, O z ≤ 1) → (eval (O : ℕ →. ℕ) c x).Dom := by
      intro O hO
      have hOA : (O : ℕ →. ℕ) = {z : ℕ | O z = 1}.oracle := by
        funext z
        rw [Set.oracle_apply]
        have hz := hO z
        by_cases hz1 : O z = 1
        · simp [hz1]
        · have hz0 : O z = 0 := by omega
          simp [hz0]
      exact hOA ▸ hdom {z : ℕ | O z = 1}
    obtain ⟨k, hk⟩ := exists_uniform_evaln_of_forall_le (fun _ ↦ 1) hle
    refine ⟨k, fun A ↦ ?_⟩
    classical
    have hA_le : ∀ z, (A.indicator 1 : ℕ → ℕ) z ≤ 1 := fun z ↦ by
      by_cases hz : z ∈ A <;> simp [hz]
    have h_ans : (fun z ↦ some ((A.indicator 1 : ℕ → ℕ) z)) = setAnswers A :=
      funext fun z ↦ (setAnswers_apply A z).symm
    exact h_ans ▸ hk (A.indicator 1) hA_le
  · rintro ⟨k, hk⟩ A
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hk A)
    exact dom_evalHalt_iff.1 (Part.dom_iff_mem.2 ⟨d, mem_evalHalt_oracle_iff.2 ⟨k, hd⟩⟩)

/-- **Set-oracle compactness characterization.** Program `c` on input `x` halts relative to every
set oracle `A : Set ℕ` if and only if there exists a uniform fuel `k` at which `evaln` halts for
all `2 ^ k` binary-coded subsets `m < 2 ^ k`. -/
theorem forall_dom_eval_oracle_iff_exists_uniform_fuel {c : Code} {x : ℕ} :
    (∀ A : Set ℕ, (eval A.oracle c x).Dom) ↔
      ∃ k : ℕ, ∀ m < 2 ^ k, (evaln (setAnswers (Finset.equivBitIndices m)) k c x).isSome := by
  simp_rw [forall_dom_eval_oracle_iff_exists_forall_setAnswers_isSome,
    forall_setAnswers_isSome_iff_forall_lt_two_pow]

/-- If `eval A.oracle c x` converges for every `A : Set ℕ`, there exists a uniform bound `k` on
both the halting fuel and the oracle use across all set oracles. -/
theorem exists_uniform_use_bound_oracle {c : Code} {x : ℕ}
    (hdom : ∀ A : Set ℕ, (eval A.oracle c x).Dom) :
    ∃ k : ℕ, ∀ A : Set ℕ,
      (evaln (setAnswers A) k c x).isSome ∧ ∀ u ∈ evalUse A.oracle c x, u ≤ k := by
  obtain ⟨k, hk⟩ := forall_dom_eval_oracle_iff_exists_forall_setAnswers_isSome.1 hdom
  refine ⟨k, fun A ↦ ⟨hk A, fun u hu ↦ le_of_mem_evalUse_of_evaln_isSome ?_ hu⟩⟩
  simpa using hk A

/-! ### Sharpness on full Baire space -/

/-- On input `0`, the double-query program `comp oracle oracle` halts for every total oracle
`O : ℕ → ℕ` with output `O (O 0)` and exact use `O 0 + 1`. -/
theorem evalHalt_comp_oracle_oracle_zero (O : ℕ → ℕ) :
    evalHalt (O : ℕ →. ℕ) (comp oracle oracle) 0 = Part.some ⟨O (O 0), O 0 + 1⟩ := by simp

/-- On input `0`, `comp oracle oracle` halts for every total oracle `O : ℕ → ℕ` and returns
`O (O 0)`. -/
theorem eval_comp_oracle_oracle_zero (O : ℕ → ℕ) :
    eval (O : ℕ →. ℕ) (comp oracle oracle) 0 = Part.some (O (O 0)) := by
  simp [← map_output_evalHalt]

/-- On input `0`, `comp oracle oracle` has exact oracle use `O 0 + 1` relative to every total
oracle `O : ℕ → ℕ`. -/
theorem evalUse_comp_oracle_oracle_zero (O : ℕ → ℕ) :
    evalUse (O : ℕ →. ℕ) (comp oracle oracle) 0 = Part.some (O 0 + 1) := by simp

/-- `comp oracle oracle` on input `0` converges relative to every total oracle `O : ℕ → ℕ`. -/
theorem dom_eval_comp_oracle_oracle_zero (O : ℕ → ℕ) :
    (eval (O : ℕ →. ℕ) (comp oracle oracle) 0).Dom := by
  rw [eval_comp_oracle_oracle_zero]
  trivial

/-- **Sharpness of compactness on Baire space (use).** Although `comp oracle oracle` on input `0`
converges for every total oracle `O : ℕ → ℕ`, its use `O 0 + 1` admits no uniform upper bound
across full Baire space `ℕ → ℕ`. -/
theorem not_exists_uniform_use_bound_comp_oracle_oracle_zero :
    ¬ ∃ B : ℕ, ∀ O : ℕ → ℕ, ∀ u ∈ evalUse (O : ℕ →. ℕ) (comp oracle oracle) 0, u ≤ B := by
  rintro ⟨B, hB⟩
  have hle : B + 1 ≤ B := hB (fun _ ↦ B) (B + 1) (by simp)
  omega

/-- **Sharpness of compactness on Baire space (fuel).** Although `comp oracle oracle` on input `0`
converges for every total oracle `O : ℕ → ℕ`, no single fuel `k` suffices for `evaln` to halt
across all `O : ℕ → ℕ`. -/
theorem not_exists_uniform_evaln_comp_oracle_oracle_zero :
    ¬ ∃ k : ℕ, ∀ O : ℕ → ℕ, (evaln (fun z ↦ some (O z)) k (comp oracle oracle) 0).isSome := by
  rintro ⟨k, hk⟩
  refine not_exists_uniform_use_bound_comp_oracle_oracle_zero ⟨k, fun O u hu ↦ ?_⟩
  refine le_of_mem_evalUse_of_evaln_isSome ?_ hu
  simpa using hk O

end Compactness

end PaperLib.Oracle.Single.Code
