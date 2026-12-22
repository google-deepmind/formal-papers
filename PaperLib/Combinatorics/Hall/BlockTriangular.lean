module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.FinCases

/-!
# Block Triangularization and Strong Hall Irreducibility of Bipartite Matchings

Given a bipartite incidence relation `R : A → B → Prop` between columns/variables `A` and
rows/constraints `B` together with a bijection `μ : A ≃ B` (typically a perfect matching
`Digraph.IsPerfectMatchingFor R μ`, meaning `∀ a, R a (μ a)`), the Dulmage–Mendelsohn /
Duff–Reid–Pothen–Fan block triangularization projects `(R, μ)` onto a directed graph on `A` and
decomposes the matched edges along the condensation of its strongly connected components:

1. **Duff–Reid projection digraph and matching invariance (`Digraph.bipartiteProject`)**:
   `(bipartiteProject R μ).Adj a₁ a₂ ↔ R a₁ (μ a₂)` is reflexive if and only if `μ` is a perfect
   matching for `R`, commutes with subset restriction (`bipartiteProject_restrictRel_eq_induce`)
   and transpose duality (`bipartiteProject_flip_symm`), and—when `[Finite A]` and `μ₁, μ₂` are
   both perfect matchings for `R`—has matching-invariant reflexive-transitive reachability
   (`reflTransGen_bipartiteProject_eq`) and canonically order-isomorphic strongly connected
   component posets (`bipartiteProjectSCCOrderIso`).
2. **Condensation topological ordering and `Digraph.blockTriangularize`**:
   On finite `A`, compressing `bipartiteProject R μ` onto its acyclic condensation yields a
   canonical topological numbering `sccTopOrder R μ` (`sccIdx R μ`) and an ordered edge-block
   partition `blockTriangularize R μ : List (Finset (A × B))` satisfying exact length, matching
   invariance of block count, nonemptiness, pairwise disjointness, cardinality sum, union,
   inter-block lower triangularity (`not_rel_of_lt_blockTriangularize`), and
   `Matrix.BlockTriangular` on `M.submatrix μ id`
   (`Matrix.blockTriangular_submatrix_bipartiteProject`).
3. **Strong Hall Property and block irreducibility (`Digraph.HasStrongHallProperty`)**:
   Strict neighborhood expansion `S.ncard < {b | ∃ a ∈ S, R a b}.ncard` on nonempty proper subsets
   `S ⊂ A` is equivalent (given `[Finite A]` and a perfect matching `μ`) to strong connectivity of
   `bipartiteProject R μ` (`isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty`) and, on
   nonempty finite `A`, to `(blockTriangularize R μ).length = 1`. Restricting `(R, μ)` to any
   component `C : (bipartiteProject R μ).SCC` or any edge block `T ∈ blockTriangularize R μ` yields
   a strongly connected projection digraph, Strong Hall irreducibility, and idempotence
   `(blockTriangularize ...).length = 1`.
4. **Lower-triangular permutation criterion and diagonal matching uniqueness**:
   Any lower-triangular pair of bijections `(eA, eB)` uniquely pins every perfect matching onto the
   diagonal (`apply_eq_of_isPerfectMatchingFor_of_not_rel`), and existence of such `(eA, eB)` is
   equivalent to all SCCs (equivalently all blocks in `blockTriangularize R μ`) having size `1`, or
   `(blockTriangularize R μ).length = Fintype.card A` (`tfae_exists_lowerTriangular_equiv`).
5. **Benchmarks on `Fin 3`**:
   `lowerTriangularRelFinThree` decomposes into `3` singleton blocks and fails
   `HasStrongHallProperty`, whereas `cyclicRelFinThree` satisfies `HasStrongHallProperty`, forms `1`
   irreducible block of size `3`, admits multiple perfect matchings, and admits no lower-triangular
   permutation.

## Main declarations

- `Digraph.IsPerfectMatchingFor`, `Digraph.bipartiteProject`, `Digraph.restrictRel`,
  `Digraph.restrictMatching`, `Digraph.finsetRestrictMatching`,
  `Digraph.isReflexive_bipartiteProject_iff`, `Digraph.bipartiteProject_restrictRel_eq_induce`,
  `Digraph.bipartiteProject_flip_symm`, `Digraph.reflTransGen_bipartiteProject_eq`,
  `Digraph.toSCC_bipartiteProject_le_iff`, `Digraph.toSCC_bipartiteProject_eq_iff`,
  `Digraph.bipartiteProjectSCCOrderIso`
- `Digraph.instFintypeSCC` (scoped to `Digraph`), `Digraph.card_scc_bipartiteProject_eq`,
  `Digraph.sccTopOrder`, `Digraph.sccIdx`, `Digraph.sccTopOrder_symm_toSCC_le_of_rel`,
  `Digraph.not_rel_of_sccIdx_lt`, `Digraph.blockTriangularize`,
  `Digraph.length_blockTriangularize`,
  `Digraph.length_blockTriangularize_eq_of_isPerfectMatchingFor`,
  `Digraph.nonempty_of_mem_blockTriangularize`, `Digraph.pairwise_disjoint_blockTriangularize`,
  `Digraph.snd_eq_of_mem_blockTriangularize`, `Digraph.rel_of_mem_blockTriangularize`,
  `Digraph.sum_map_card_blockTriangularize`, `Digraph.foldr_union_blockTriangularize`,
  `Digraph.not_rel_of_lt_blockTriangularize`, `Matrix.blockTriangular_submatrix_bipartiteProject`,
  `Matrix.submatrix_eq_zero_of_sccIdx_lt`
- `Digraph.HasStrongHallProperty`, `Digraph.hasStrongHallProperty_iff_finset`,
  `Digraph.isStronglyConnected_iff_subsingleton_scc`,
  `Digraph.isStronglyConnected_iff_card_scc_eq_one`,
  `Digraph.isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty`,
  `Digraph.isStronglyConnected_bipartiteProject_iff_length_blockTriangularize_eq_one`,
  `Digraph.hasStrongHallProperty_iff_length_blockTriangularize_eq_one`,
  `Digraph.isStronglyConnected_bipartiteProject_scc`,
  `Digraph.hasStrongHallProperty_restrictRel_scc`, `Digraph.edgeBlockCols`,
  `Digraph.edgeBlockRows`, `Digraph.edgeBlockMatching`,
  `Digraph.length_blockTriangularize_edgeBlock`, `Digraph.hasStrongHallProperty_edgeBlock`
- `Digraph.apply_eq_of_isPerfectMatchingFor_of_not_rel`,
  `Digraph.eq_of_isPerfectMatchingFor_of_not_rel`,
  `Matrix.isLowerTriangular_submatrix_of_not_rel`,
  `Digraph.exists_lowerTriangular_equiv_iff_forall_scc_ncard_eq_one`,
  `Digraph.exists_lowerTriangular_equiv_iff_forall_mem_blockTriangularize_card_eq_one`,
  `Digraph.exists_lowerTriangular_equiv_iff_length_blockTriangularize_eq_card`,
  `Digraph.tfae_exists_lowerTriangular_equiv`
- `Digraph.lowerTriangularRelFinThree`, `Digraph.blockTriangularize_lowerTriangularRelFinThree`,
  `Digraph.not_hasStrongHallProperty_lowerTriangularRelFinThree`,
  `Digraph.cyclicRelFinThree`, `Digraph.hasStrongHallProperty_cyclicRelFinThree`,
  `Digraph.blockTriangularize_cyclicRelFinThree`,
  `Digraph.not_exists_lowerTriangular_equiv_cyclicRelFinThree`

## References

* Sakshi Naik, Lorenz Biegler, Russell Bent, Robert Parker, *Variable aggregation for nonlinear
  optimization problems*, arXiv:2502.13869 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset OrderDual Relation

namespace Digraph

section ProjectionAndInvariance
variable {A B : Type*}

/-- A bijection `μ : A ≃ B` is a perfect matching for the bipartite incidence relation
`R : A → B → Prop` if `(a, μ a)` belongs to `R` for every `a : A`. -/
def IsPerfectMatchingFor (R : A → B → Prop) (μ : A ≃ B) : Prop := ∀ a : A, R a (μ a)

lemma isPerfectMatchingFor_def (R : A → B → Prop) (μ : A ≃ B) :
    IsPerfectMatchingFor R μ = ∀ a : A, R a (μ a) := rfl

@[simp, grind =] theorem isPerfectMatchingFor_iff {R : A → B → Prop} {μ : A ≃ B} :
    IsPerfectMatchingFor R μ ↔ ∀ a : A, R a (μ a) := .rfl

/-- Every vertex `a : A` is incident under `R` to its matched partner `μ a`. -/
theorem IsPerfectMatchingFor.apply {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) (a : A) : R a (μ a) := hμ a

/-- A perfect matching for `R` is preserved under enlarging the incidence relation. -/
theorem IsPerfectMatchingFor.mono {R₁ R₂ : A → B → Prop} {μ : A ≃ B}
    (hR : ∀ a b, R₁ a b → R₂ a b) (hμ : IsPerfectMatchingFor R₁ μ) :
    IsPerfectMatchingFor R₂ μ := fun a ↦ hR a (μ a) (hμ a)

/-- Inverting a perfect matching `μ : A ≃ B` for `R` yields a perfect matching `μ.symm : B ≃ A` for
`flip R`. -/
theorem IsPerfectMatchingFor.symm {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) : IsPerfectMatchingFor (flip R) μ.symm :=
  fun b ↦ by simpa only [flip, Equiv.apply_symm_apply] using hμ (μ.symm b)

/-- The Duff–Reid projection digraph on `A` induced by an incidence relation `R : A → B → Prop` and
a bijection `μ : A ≃ B`, with directed arc `a₁ → a₂` precisely when `R a₁ (μ a₂)`. -/
def bipartiteProject (R : A → B → Prop) (μ : A ≃ B) : Digraph A where Adj a₁ a₂ := R a₁ (μ a₂)

lemma bipartiteProject_def (R : A → B → Prop) (μ : A ≃ B) :
    bipartiteProject R μ = ⟨fun a₁ a₂ ↦ R a₁ (μ a₂)⟩ := rfl

@[simp, grind =] theorem bipartiteProject_adj (R : A → B → Prop) (μ : A ≃ B) (a₁ a₂ : A) :
    (bipartiteProject R μ).Adj a₁ a₂ ↔ R a₁ (μ a₂) := .rfl

/-- The Duff–Reid projection digraph `bipartiteProject R μ` is reflexive if and only if `μ` is a
perfect matching for `R`. -/
theorem isReflexive_bipartiteProject_iff {R : A → B → Prop} {μ : A ≃ B} :
    (bipartiteProject R μ).IsReflexive ↔ IsPerfectMatchingFor R μ := isReflexive_iff

/-- Every perfect matching `μ` for `R` makes `bipartiteProject R μ` a reflexive digraph. -/
theorem IsPerfectMatchingFor.isReflexive_bipartiteProject {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) : (bipartiteProject R μ).IsReflexive :=
  isReflexive_bipartiteProject_iff.mpr hμ

/-- Monotonicity of `bipartiteProject` in the incidence relation `R`. -/
theorem bipartiteProject_mono {R₁ R₂ : A → B → Prop} (hR : ∀ a b, R₁ a b → R₂ a b) (μ : A ≃ B) :
    bipartiteProject R₁ μ ≤ bipartiteProject R₂ μ := fun a₁ a₂ hadj ↦ hR a₁ (μ a₂) hadj

/-- Row–column duality of `bipartiteProject`: projecting `flip R` along `μ.symm` coincides with
pushing the converse `(bipartiteProject R μ).reverse` forward along `μ`. -/
theorem bipartiteProject_flip_symm (R : A → B → Prop) (μ : A ≃ B) :
    bipartiteProject (flip R) μ.symm = (bipartiteProject R μ).reverse.mapEquiv μ := by
  ext b₁ b₂; simp [flip]

/-- Restriction of a binary incidence relation `R : A → B → Prop` to subtypes `S : Set A` and
`W : Set B`. -/
def restrictRel (R : A → B → Prop) (S : Set A) (W : Set B) (a : S) (b : W) : Prop := R a.val b.val

lemma restrictRel_def (R : A → B → Prop) (S : Set A) (W : Set B) :
    restrictRel R S W = fun a b ↦ R a.val b.val := rfl

@[simp, grind =] theorem restrictRel_apply (R : A → B → Prop) (S : Set A) (W : Set B)
    (a : S) (b : W) : restrictRel R S W a b ↔ R a.val b.val := .rfl

/-- Restriction of a bijection `μ : A ≃ B` to a subset `S : Set A` onto its image `μ '' S`. -/
noncomputable def restrictMatching (μ : A ≃ B) (S : Set A) : S ≃ (μ '' S) :=
  Equiv.Set.image μ S μ.injective

lemma restrictMatching_def (μ : A ≃ B) (S : Set A) :
    restrictMatching μ S = Equiv.Set.image μ S μ.injective := rfl

@[simp] theorem coe_restrictMatching_apply (μ : A ≃ B) (S : Set A) (x : S) :
    ((restrictMatching μ S x : μ '' S) : B) = μ x.val := rfl

/-- Restricting a perfect matching `μ` for `R` to `S` and `μ '' S` yields a perfect matching for
`restrictRel R S (μ '' S)`. -/
theorem IsPerfectMatchingFor.restrict {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) (S : Set A) :
    IsPerfectMatchingFor (restrictRel R S (μ '' S)) (restrictMatching μ S) := fun x ↦ hμ x.val

/-- Projecting the restricted pair `(restrictRel R S (μ '' S), restrictMatching μ S)` coincides
identically with the induced subdigraph `(bipartiteProject R μ).induce S`. -/
@[simp] theorem bipartiteProject_restrictRel_eq_induce (R : A → B → Prop) (μ : A ≃ B) (S : Set A) :
    bipartiteProject (restrictRel R S (μ '' S)) (restrictMatching μ S) =
      (bipartiteProject R μ).induce S := by ext x y; simp

/-- Restriction of `μ : A ≃ B` to a finite set `S : Finset A` onto `S.image μ`. -/
def finsetRestrictMatching [DecidableEq B] (μ : A ≃ B) (S : Finset A) : S ≃ S.image μ where
  toFun x := ⟨μ x.val, Finset.mem_image_of_mem μ x.property⟩
  invFun y := ⟨μ.symm y.val, by
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp y.property
    rw [← hay, μ.symm_apply_apply]; exact ha⟩
  left_inv x := Subtype.ext (μ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (μ.apply_symm_apply y.val)

@[simp] theorem coe_finsetRestrictMatching_apply [DecidableEq B] (μ : A ≃ B) (S : Finset A)
    (x : S) : ((finsetRestrictMatching μ S x : S.image μ) : B) = μ x.val := rfl

/-- Restricting a perfect matching `μ` for `R` to `S : Finset A` and `S.image μ` yields a perfect
matching. -/
theorem IsPerfectMatchingFor.finsetRestrict [DecidableEq B] {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) (S : Finset A) :
    IsPerfectMatchingFor (restrictRel R S (S.image μ)) (finsetRestrictMatching μ S) :=
  fun x ↦ by simp [hμ x.val]

/-- Projecting `(restrictRel R S (S.image μ), finsetRestrictMatching μ S)` coincides with the
induced subdigraph `(bipartiteProject R μ).induce S`. -/
@[simp] theorem bipartiteProject_finsetRestrictMatching_eq_induce [DecidableEq B]
    (R : A → B → Prop) (μ : A ≃ B) (S : Finset A) :
    bipartiteProject (restrictRel R S (S.image μ)) (finsetRestrictMatching μ S) =
      (bipartiteProject R μ).induce (S : Set A) := by ext x y; simp

private lemma exists_iterate_apply_eq_self [Finite A] (σ : Equiv.Perm A) (a : A) :
    ∃ d : ℕ, (σ^[d]) (σ a) = a := by
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ (σ^[k]) a
  have hlt : ∀ {p q : ℕ}, p < q → (σ^[p]) a = (σ^[q]) a → ∃ d : ℕ, (σ^[d]) (σ a) = a := by
    intro p q hpq hpq_eq
    refine ⟨q - p - 1, ?_⟩
    have hqp : p + (q - p - 1 + 1) = q := by omega
    have hiter : (σ^[q - p - 1 + 1]) a = a :=
      (σ.injective.iterate p) (by rw [← Function.iterate_add_apply, hqp, hpq_eq])
    rwa [Function.iterate_succ_apply] at hiter
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  exacts [hlt hij hij_eq, hlt hji hij_eq.symm]

private lemma reflTransGen_bipartiteProject_le_of_isPerfectMatchingFor [Finite A]
    {R : A → B → Prop} {μ₁ μ₂ : A ≃ B} (h₂ : IsPerfectMatchingFor R μ₂) {a₁ a₂ : A}
    (hreach : ReflTransGen (bipartiteProject R μ₂).Adj a₁ a₂) :
    ReflTransGen (bipartiteProject R μ₁).Adj a₁ a₂ := by
  let σ : Equiv.Perm A := μ₂.trans μ₁.symm
  have hμ_eq : ∀ y : A, μ₁ (σ y) = μ₂ y := fun y ↦ μ₁.apply_symm_apply (μ₂ y)
  have hstep : ∀ y : A, (bipartiteProject R μ₁).Adj y (σ y) := fun y ↦ by
    rw [bipartiteProject_adj, hμ_eq y]; exact h₂ y
  have hiter : ∀ (k : ℕ) (y : A), ReflTransGen (bipartiteProject R μ₁).Adj y ((σ^[k]) y) := by
    intro k y; induction k with
    | zero => exact .refl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.tail (hstep ((σ^[k]) y))
  induction hreach with
  | refl => exact .refl
  | @tail x z _ hxz ih =>
    have hadj₁ : (bipartiteProject R μ₁).Adj x (σ z) := by
      rw [bipartiteProject_adj, hμ_eq z]; exact hxz
    obtain ⟨d, hd⟩ := exists_iterate_apply_eq_self σ z
    have hback := hiter d (σ z); rw [hd] at hback
    exact (ih.tail hadj₁).trans hback

/-- **Matching invariance of projection reachability**: on a finite column type `A`, any two perfect
matchings `μ₁, μ₂ : A ≃ B` for `R` induce identical reflexive-transitive reachability relations on
`A`. -/
theorem reflTransGen_bipartiteProject_eq [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) :
    ReflTransGen (bipartiteProject R μ₁).Adj = ReflTransGen (bipartiteProject R μ₂).Adj := by
  ext a₁ a₂
  exact ⟨reflTransGen_bipartiteProject_le_of_isPerfectMatchingFor h₁,
    reflTransGen_bipartiteProject_le_of_isPerfectMatchingFor h₂⟩

/-- On a finite column type `A`, the strongly connected component reachability preorder of
`bipartiteProject R μ` does not depend on the choice of perfect matching `μ`. -/
theorem toSCC_bipartiteProject_le_iff [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) {a₁ a₂ : A} :
    (bipartiteProject R μ₁).toSCC a₁ ≤ (bipartiteProject R μ₁).toSCC a₂ ↔
      (bipartiteProject R μ₂).toSCC a₁ ≤ (bipartiteProject R μ₂).toSCC a₂ := by
  rw [toSCC_le_iff, toSCC_le_iff, reflTransGen_bipartiteProject_eq h₁ h₂]

/-- On a finite column type `A`, strongly connected component equivalence in `bipartiteProject R μ`
does not depend on the choice of perfect matching `μ`. -/
theorem toSCC_bipartiteProject_eq_iff [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) {a₁ a₂ : A} :
    (bipartiteProject R μ₁).toSCC a₁ = (bipartiteProject R μ₁).toSCC a₂ ↔
      (bipartiteProject R μ₂).toSCC a₁ = (bipartiteProject R μ₂).toSCC a₂ := by
  rw [toSCC_eq_iff, toSCC_eq_iff, reflTransGen_bipartiteProject_eq h₁ h₂]

/-- Canonical carrier-preserving order isomorphism between the strongly connected component posets
of `bipartiteProject R μ₁` and `bipartiteProject R μ₂` for any two perfect matchings `μ₁, μ₂` on a
finite type `A`. -/
def bipartiteProjectSCCOrderIso [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) :
    (bipartiteProject R μ₁).SCC ≃o (bipartiteProject R μ₂).SCC where
  toFun C := Quotient.liftOn C (bipartiteProject R μ₂).toSCC fun _ _ h ↦
    (toSCC_bipartiteProject_eq_iff h₁ h₂).mp (toSCC_eq_iff.mpr
      ⟨nonempty_arrowWalk_iff_reflTransGen.mp h.1, nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  invFun C := Quotient.liftOn C (bipartiteProject R μ₁).toSCC fun _ _ h ↦
    (toSCC_bipartiteProject_eq_iff h₁ h₂).mpr (toSCC_eq_iff.mpr
      ⟨nonempty_arrowWalk_iff_reflTransGen.mp h.1, nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  left_inv C := by obtain ⟨a, rfl⟩ := (bipartiteProject R μ₁).toSCC_surjective C; rfl
  right_inv C := by obtain ⟨a, rfl⟩ := (bipartiteProject R μ₂).toSCC_surjective C; rfl
  map_rel_iff' {C₁ C₂} := by
    obtain ⟨a₁, rfl⟩ := (bipartiteProject R μ₁).toSCC_surjective C₁
    obtain ⟨a₂, rfl⟩ := (bipartiteProject R μ₁).toSCC_surjective C₂
    exact (toSCC_bipartiteProject_le_iff h₁ h₂).symm

@[simp] theorem bipartiteProjectSCCOrderIso_toSCC [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) (a : A) :
    bipartiteProjectSCCOrderIso h₁ h₂ ((bipartiteProject R μ₁).toSCC a) =
      (bipartiteProject R μ₂).toSCC a := rfl

@[simp] theorem bipartiteProjectSCCOrderIso_symm_toSCC [Finite A] {R : A → B → Prop}
    {μ₁ μ₂ : A ≃ B} (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) (a : A) :
    (bipartiteProjectSCCOrderIso h₁ h₂).symm ((bipartiteProject R μ₂).toSCC a) =
      (bipartiteProject R μ₁).toSCC a := rfl

/-- `bipartiteProjectSCCOrderIso` preserves strongly connected component vertex carriers
identically. -/
theorem carrier_bipartiteProjectSCCOrderIso [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂)
    (C : (bipartiteProject R μ₁).SCC) :
    (bipartiteProjectSCCOrderIso h₁ h₂ C).carrier = C.carrier := by
  obtain ⟨a, rfl⟩ := (bipartiteProject R μ₁).toSCC_surjective C
  ext x; simp only [bipartiteProjectSCCOrderIso_toSCC, SCC.mem_carrier]
  exact (toSCC_bipartiteProject_eq_iff h₁ h₂).symm

end ProjectionAndInvariance

section BlockTriangularize

/-- Canonical `Fintype` instance on the strongly connected components `D.SCC` of any digraph `D`
over a finite vertex type `V`, scoped to `Digraph`. -/
@[instance_reducible] noncomputable def instFintypeSCC {V : Type*} [Finite V] (D : Digraph V) :
    Fintype D.SCC :=
  Fintype.ofFinite D.SCC

scoped[Digraph] attribute [instance] Digraph.instFintypeSCC

open scoped Digraph

/-- On a finite column type `A`, the number of strongly connected components of
`bipartiteProject R μ` is invariant across all perfect matchings `μ` for `R`. -/
theorem card_scc_bipartiteProject_eq {A B : Type*} [Finite A] {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) :
    Fintype.card (bipartiteProject R μ₁).SCC = Fintype.card (bipartiteProject R μ₂).SCC :=
  Fintype.card_congr (bipartiteProjectSCCOrderIso h₁ h₂).toEquiv

section TopologicalOrder
variable {A B : Type*} [Fintype A]

/-- Canonical topological ordering `Fin (Fintype.card (bipartiteProject R μ).SCC) ≃
(bipartiteProject R μ).SCC` of the condensation DAG of `bipartiteProject R μ`. -/
noncomputable def sccTopOrder (R : A → B → Prop) (μ : A ≃ B) :
    Fin (Fintype.card (bipartiteProject R μ).SCC) ≃ (bipartiteProject R μ).SCC :=
  (Classical.choose
    (isAcyclic_iff_exists_equiv_fin.mp (isAcyclic_condensation (bipartiteProject R μ)))).symm

lemma sccTopOrder_def (R : A → B → Prop) (μ : A ≃ B) :
    sccTopOrder R μ =
      (Classical.choose
        (isAcyclic_iff_exists_equiv_fin.mp (isAcyclic_condensation (bipartiteProject R μ)))).symm :=
  rfl

/-- Every condensation arc `C₁ → C₂` of `bipartiteProject R μ` strictly increases the topological
index `(sccTopOrder R μ).symm`. -/
theorem sccTopOrder_symm_lt_of_condensation_adj {R : A → B → Prop} {μ : A ≃ B}
    {C₁ C₂ : (bipartiteProject R μ).SCC}
    (hadj : (bipartiteProject R μ).condensation.Adj C₁ C₂) :
    (sccTopOrder R μ).symm C₁ < (sccTopOrder R μ).symm C₂ := by
  rw [sccTopOrder_def, Equiv.symm_symm]
  exact Classical.choose_spec
    (isAcyclic_iff_exists_equiv_fin.mp (isAcyclic_condensation (bipartiteProject R μ))) hadj

/-- Strict reachability `C₁ < C₂` in `(bipartiteProject R μ).SCC` strictly increases
`(sccTopOrder R μ).symm`. -/
theorem sccTopOrder_symm_lt_of_lt {R : A → B → Prop} {μ : A ≃ B}
    {C₁ C₂ : (bipartiteProject R μ).SCC} (hlt : C₁ < C₂) :
    (sccTopOrder R μ).symm C₁ < (sccTopOrder R μ).symm C₂ := by
  have htr : TransGen (bipartiteProject R μ).condensation.Adj C₁ C₂ :=
    transGen_condensation_iff_lt.mpr hlt
  clear hlt
  induction htr with
  | single hadj => exact sccTopOrder_symm_lt_of_condensation_adj hadj
  | tail _ hadj ih => exact lt_trans ih (sccTopOrder_symm_lt_of_condensation_adj hadj)

/-- Reachability `C₁ ≤ C₂` in `(bipartiteProject R μ).SCC` is monotone under
`(sccTopOrder R μ).symm`. -/
theorem sccTopOrder_symm_le_of_le {R : A → B → Prop} {μ : A ≃ B}
    {C₁ C₂ : (bipartiteProject R μ).SCC} (hle : C₁ ≤ C₂) :
    (sccTopOrder R μ).symm C₁ ≤ (sccTopOrder R μ).symm C₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  exacts [le_rfl, (sccTopOrder_symm_lt_of_lt hlt).le]

/-- Whenever `R a₁ (μ a₂)` holds, the topological component index of `a₁` is at most that of `a₂`.
-/
theorem sccTopOrder_symm_toSCC_le_of_rel {R : A → B → Prop} {μ : A ≃ B} {a₁ a₂ : A}
    (hR : R a₁ (μ a₂)) :
    (sccTopOrder R μ).symm ((bipartiteProject R μ).toSCC a₁) ≤
      (sccTopOrder R μ).symm ((bipartiteProject R μ).toSCC a₂) :=
  sccTopOrder_symm_le_of_le (toSCC_le_of_adj hR)

/-- Topological block index of a column vertex `a : A` in `bipartiteProject R μ`. -/
noncomputable def sccIdx (R : A → B → Prop) (μ : A ≃ B) (a : A) :
    Fin (Fintype.card (bipartiteProject R μ).SCC) :=
  (sccTopOrder R μ).symm ((bipartiteProject R μ).toSCC a)

lemma sccIdx_def (R : A → B → Prop) (μ : A ≃ B) (a : A) :
    sccIdx R μ a = (sccTopOrder R μ).symm ((bipartiteProject R μ).toSCC a) := rfl

@[simp] theorem sccTopOrder_sccIdx (R : A → B → Prop) (μ : A ≃ B) (a : A) :
    sccTopOrder R μ (sccIdx R μ a) = (bipartiteProject R μ).toSCC a :=
  (sccTopOrder R μ).apply_symm_apply _

theorem sccIdx_eq_iff {R : A → B → Prop} {μ : A ≃ B} {a₁ a₂ : A} :
    sccIdx R μ a₁ = sccIdx R μ a₂ ↔
      (bipartiteProject R μ).toSCC a₁ = (bipartiteProject R μ).toSCC a₂ :=
  (sccTopOrder R μ).symm.injective.eq_iff

/-- Every incidence `R a₁ (μ a₂)` satisfies `sccIdx R μ a₁ ≤ sccIdx R μ a₂`. -/
theorem sccIdx_le_of_rel {R : A → B → Prop} {μ : A ≃ B} {a₁ a₂ : A} (hR : R a₁ (μ a₂)) :
    sccIdx R μ a₁ ≤ sccIdx R μ a₂ := sccTopOrder_symm_toSCC_le_of_rel hR

/-- **Block lower-triangular zero condition**: if `sccIdx R μ a₁ < sccIdx R μ a₂`, then column `a₂`
cannot appear in row `μ a₁` (`¬ R a₂ (μ a₁)`). -/
theorem not_rel_of_sccIdx_lt {R : A → B → Prop} {μ : A ≃ B} {a₁ a₂ : A}
    (hlt : sccIdx R μ a₁ < sccIdx R μ a₂) : ¬ R a₂ (μ a₁) :=
  fun hR ↦ not_le_of_gt hlt (sccIdx_le_of_rel hR)

end TopologicalOrder

section EdgeBlocks
variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- **Duff–Reid / Pothen–Fan block triangularization**: ordered edge-block partition of the matched
pairs `(a, μ a)`, listing for each strongly connected component `C` of `bipartiteProject R μ` in
topological order `sccTopOrder R μ` its matched edge set `C.finset.image (fun a ↦ (a, μ a))`. -/
noncomputable def blockTriangularize (R : A → B → Prop) (μ : A ≃ B) : List (Finset (A × B)) :=
  (List.finRange (Fintype.card (bipartiteProject R μ).SCC)).map fun i ↦
    (sccTopOrder R μ i).finset.image fun a ↦ (a, μ a)

lemma blockTriangularize_def (R : A → B → Prop) (μ : A ≃ B) :
    blockTriangularize R μ =
      (List.finRange (Fintype.card (bipartiteProject R μ).SCC)).map fun i ↦
        (sccTopOrder R μ i).finset.image fun a ↦ (a, μ a) := rfl

/-- The number of diagonal blocks in `blockTriangularize R μ` equals the number of strongly
connected components of `bipartiteProject R μ`. -/
@[simp] theorem length_blockTriangularize (R : A → B → Prop) (μ : A ≃ B) :
    (blockTriangularize R μ).length = Fintype.card (bipartiteProject R μ).SCC := by
  simp [blockTriangularize_def]

theorem length_blockTriangularize_eq_natCard (R : A → B → Prop) (μ : A ≃ B) :
    (blockTriangularize R μ).length = Nat.card (bipartiteProject R μ).SCC := by
  rw [length_blockTriangularize, Nat.card_eq_fintype_card]

/-- The number of blocks in `blockTriangularize R μ` is invariant across all perfect matchings `μ`
for `R`. -/
theorem length_blockTriangularize_eq_of_isPerfectMatchingFor {R : A → B → Prop} {μ₁ μ₂ : A ≃ B}
    (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) :
    (blockTriangularize R μ₁).length = (blockTriangularize R μ₂).length := by
  rw [length_blockTriangularize, length_blockTriangularize, card_scc_bipartiteProject_eq h₁ h₂]

/-- Explicit formula for the `i`-th edge block of `blockTriangularize R μ`. -/
theorem getElem_blockTriangularize (R : A → B → Prop) (μ : A ≃ B) (i : ℕ)
    (hi : i < (blockTriangularize R μ).length) :
    (blockTriangularize R μ)[i] =
      (sccTopOrder R μ ⟨i, length_blockTriangularize R μ ▸ hi⟩).finset.image fun a ↦ (a, μ a) := by
  simp [blockTriangularize_def]

@[simp, grind =] theorem mem_getElem_blockTriangularize_iff {R : A → B → Prop} {μ : A ≃ B}
    {i : ℕ} {hi : i < (blockTriangularize R μ).length} {p : A × B} :
    p ∈ (blockTriangularize R μ)[i] ↔ (sccIdx R μ p.1 : ℕ) = i ∧ p.2 = μ p.1 := by
  rw [getElem_blockTriangularize, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hEq : sccIdx R μ a = ⟨i, length_blockTriangularize R μ ▸ hi⟩ :=
      (sccTopOrder R μ).symm_apply_eq.mpr (SCC.mem_finset.mp ha)
    exact ⟨congrArg Fin.val hEq, rfl⟩
  · rintro ⟨hidx, hp2⟩
    refine ⟨p.1, SCC.mem_finset.mpr ?_, Prod.ext rfl hp2.symm⟩
    have hfin : sccIdx R μ p.1 = ⟨i, length_blockTriangularize R μ ▸ hi⟩ := Fin.ext hidx
    rw [← hfin, sccTopOrder_sccIdx]

/-- A finite edge set `T` belongs to `blockTriangularize R μ` if and only if it is the matched edge
image of some strongly connected component of `bipartiteProject R μ`. -/
theorem mem_blockTriangularize_iff {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)} :
    T ∈ blockTriangularize R μ ↔
      ∃ C : (bipartiteProject R μ).SCC, T = C.finset.image fun a ↦ (a, μ a) := by
  simp only [blockTriangularize_def, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨sccTopOrder R μ i, hi.symm⟩,
    fun ⟨C, hC⟩ ↦ ⟨(sccTopOrder R μ).symm C, by rw [(sccTopOrder R μ).apply_symm_apply, hC]⟩⟩

omit [Fintype A] in
private lemma card_image_graph_eq (μ : A ≃ B) (S : Finset A) :
    (S.image fun a ↦ (a, μ a)).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h ↦ (Prod.mk.inj h).1

@[simp] theorem card_getElem_blockTriangularize (R : A → B → Prop) (μ : A ≃ B) (i : ℕ)
    (hi : i < (blockTriangularize R μ).length) :
    ((blockTriangularize R μ)[i]).card =
      (sccTopOrder R μ ⟨i, length_blockTriangularize R μ ▸ hi⟩).finset.card := by
  rw [getElem_blockTriangularize, card_image_graph_eq]

/-- Every block `T ∈ blockTriangularize R μ` is nonempty. -/
theorem nonempty_of_mem_blockTriangularize {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)}
    (hT : T ∈ blockTriangularize R μ) : T.Nonempty := by
  obtain ⟨C, rfl⟩ := mem_blockTriangularize_iff.mp hT
  exact C.finset_nonempty.image _

/-- Every block `T ∈ blockTriangularize R μ` has positive cardinality. -/
theorem card_pos_of_mem_blockTriangularize {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)}
    (hT : T ∈ blockTriangularize R μ) : 0 < T.card :=
  (nonempty_of_mem_blockTriangularize hT).card_pos

/-- The blocks in `blockTriangularize R μ` are pairwise disjoint. -/
theorem pairwise_disjoint_blockTriangularize (R : A → B → Prop) (μ : A ≃ B) :
    (blockTriangularize R μ).Pairwise Disjoint := by
  rw [blockTriangularize_def, List.pairwise_map]
  refine (List.nodup_finRange _).imp fun {i j} hij ↦ Finset.disjoint_left.mpr ?_
  intro p hp₁ hp₂
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hp₁
  obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp hp₂
  obtain ⟨rfl, -⟩ := Prod.mk.inj heq
  exact Finset.disjoint_left.mp
    (SCC.disjoint_finset_of_ne ((sccTopOrder R μ).injective.ne hij)) ha₁ ha₂

/-- Every edge `p` in any block `T ∈ blockTriangularize R μ` is a matched pair `p.2 = μ p.1`. -/
theorem snd_eq_of_mem_blockTriangularize {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)}
    (hT : T ∈ blockTriangularize R μ) {p : A × B} (hp : p ∈ T) : p.2 = μ p.1 := by
  obtain ⟨C, rfl⟩ := mem_blockTriangularize_iff.mp hT
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp; rfl

/-- When `μ` is a perfect matching for `R`, every edge `p` in any block `T ∈ blockTriangularize R μ`
satisfies `R p.1 p.2`. -/
theorem rel_of_mem_blockTriangularize {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) {T : Finset (A × B)} (hT : T ∈ blockTriangularize R μ)
    {p : A × B} (hp : p ∈ T) : R p.1 p.2 := by
  rw [snd_eq_of_mem_blockTriangularize hT hp]; exact hμ p.1

/-- The sum of the cardinalities of the blocks in `blockTriangularize R μ` equals `Fintype.card A`.
-/
theorem sum_map_card_blockTriangularize (R : A → B → Prop) (μ : A ≃ B) :
    ((blockTriangularize R μ).map Finset.card).sum = Fintype.card A := by
  rw [blockTriangularize_def, List.map_map]
  have hfun : (Finset.card ∘ fun i : Fin (Fintype.card (bipartiteProject R μ).SCC) ↦
      (sccTopOrder R μ i).finset.image fun a ↦ (a, μ a)) =
      fun i ↦ (sccTopOrder R μ i).finset.card := by
    ext i; exact card_image_graph_eq μ (sccTopOrder R μ i).finset
  rw [hfun, ← Fin.sum_univ_def, Equiv.sum_comp (sccTopOrder R μ) (fun C ↦ C.finset.card),
    SCC.sum_card_finset]

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- The union of all blocks in `blockTriangularize R μ` equals the full matched edge set
`Finset.univ.image (fun a ↦ (a, μ a))`. -/
theorem foldr_union_blockTriangularize (R : A → B → Prop) (μ : A ≃ B) :
    (blockTriangularize R μ).foldr (· ∪ ·) ∅ = Finset.univ.image fun a ↦ (a, μ a) := by
  ext p; rw [mem_foldr_union_iff, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, hp⟩
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (snd_eq_of_mem_blockTriangularize hT hp).symm⟩
  · rintro ⟨a, -, rfl⟩
    refine ⟨((bipartiteProject R μ).toSCC a).finset.image fun x ↦ (x, μ x),
      mem_blockTriangularize_iff.mpr ⟨(bipartiteProject R μ).toSCC a, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨a, SCC.mem_finset.mpr rfl, rfl⟩

/-- **Inter-block lower triangularity**: for block indices `i < j`, no variable `pⱼ.1` from the
later block `(blockTriangularize R μ)[j]` participates in any constraint `pᵢ.2` from the earlier
block `(blockTriangularize R μ)[i]`. -/
theorem not_rel_of_lt_blockTriangularize {R : A → B → Prop} {μ : A ≃ B} {i j : ℕ}
    (hi : i < (blockTriangularize R μ).length) (hj : j < (blockTriangularize R μ).length)
    (hij : i < j) {pᵢ pⱼ : A × B}
    (hpᵢ : pᵢ ∈ (blockTriangularize R μ)[i]) (hpⱼ : pⱼ ∈ (blockTriangularize R μ)[j]) :
    ¬ R pⱼ.1 pᵢ.2 := by
  obtain ⟨hidx_i, hpᵢ_snd⟩ := mem_getElem_blockTriangularize_iff.mp hpᵢ
  obtain ⟨hidx_j, -⟩ := mem_getElem_blockTriangularize_iff.mp hpⱼ
  rw [hpᵢ_snd]; exact not_rel_of_sccIdx_lt (Fin.lt_def.mpr (by omega))

end EdgeBlocks
end BlockTriangularize
end Digraph

namespace Matrix
section BlockTriangular
variable {A B α : Type*} [Fintype A] [Zero α]

/-- Pointwise entry vanishing above the block diagonal: if `M : Matrix B A α` is supported on `R`
(`M b a ≠ 0 → R a b`), then `M (μ a₁) a₂ = 0` whenever `sccIdx R μ a₁ < sccIdx R μ a₂`. -/
theorem submatrix_eq_zero_of_sccIdx_lt {R : A → B → Prop} (μ : A ≃ B) {M : Matrix B A α}
    (hM : ∀ b a, M b a ≠ 0 → R a b) {a₁ a₂ : A}
    (hlt : Digraph.sccIdx R μ a₁ < Digraph.sccIdx R μ a₂) : M (μ a₁) a₂ = 0 := by
  by_contra hne; exact Digraph.not_rel_of_sccIdx_lt hlt (hM (μ a₁) a₂ hne)

/-- **Matrix block lower triangularity**: for any matrix `M : Matrix B A α` supported on the
incidence relation `R`, permuting rows by `μ` yields a square matrix `M.submatrix μ id` that is
block lower triangular (`Matrix.BlockTriangular` with `OrderDual.toDual ∘ Digraph.sccIdx R μ`). -/
theorem blockTriangular_submatrix_bipartiteProject {R : A → B → Prop} (μ : A ≃ B)
    {M : Matrix B A α} (hM : ∀ b a, M b a ≠ 0 → R a b) :
    (M.submatrix μ id).BlockTriangular (toDual ∘ Digraph.sccIdx R μ) :=
  fun _ _ hlt ↦ submatrix_eq_zero_of_sccIdx_lt μ hM hlt

end BlockTriangular
end Matrix

namespace Digraph
section StrongHallAndIrreducibility
variable {A B : Type*}

/-- The **Strong Hall Property** (Coleman–Edenbrandt–Gilbert 1986): every nonempty proper subset
`S ⊂ A` strictly expands (`S.ncard < {b : B | ∃ a ∈ S, R a b}.ncard`). -/
def HasStrongHallProperty (R : A → B → Prop) : Prop :=
  ∀ S : Set A, S.Nonempty → S ≠ Set.univ → S.ncard < {b : B | ∃ a ∈ S, R a b}.ncard

lemma hasStrongHallProperty_def (R : A → B → Prop) :
    HasStrongHallProperty R =
      ∀ S : Set A, S.Nonempty → S ≠ Set.univ → S.ncard < {b : B | ∃ a ∈ S, R a b}.ncard := rfl

@[grind =] theorem hasStrongHallProperty_iff {R : A → B → Prop} :
    HasStrongHallProperty R ↔
      ∀ S : Set A, S.Nonempty → S ≠ Set.univ → S.ncard < {b : B | ∃ a ∈ S, R a b}.ncard := .rfl

/-- `Finset` characterization of `HasStrongHallProperty` on finite decidable domains. -/
theorem hasStrongHallProperty_iff_finset [Fintype A] [Fintype B] {R : A → B → Prop}
    [DecidableRel R] :
    HasStrongHallProperty R ↔
      ∀ S : Finset A, S.Nonempty → S ≠ Finset.univ →
        S.card < (Finset.univ.filter fun b : B ↦ ∃ a ∈ S, R a b).card := by
  classical
  rw [hasStrongHallProperty_iff]
  have hnbhd : ∀ S : Finset A,
      ((Finset.univ.filter fun b : B ↦ ∃ a ∈ S, R a b : Finset B) : Set B) =
        {b : B | ∃ a ∈ (S : Set A), R a b} := fun S ↦ by ext b; simp
  constructor
  · intro h S hne hnu
    have hne' : (S : Set A).Nonempty := Finset.coe_nonempty.mpr hne
    have hnu' : (S : Set A) ≠ Set.univ := fun huniv ↦ hnu (Finset.coe_inj.mp (by simpa using huniv))
    have hlt := h (S : Set A) hne' hnu'
    rwa [Set.ncard_coe_finset, ← hnbhd S, Set.ncard_coe_finset] at hlt
  · intro h S hne hnu
    let Sf : Finset A := S.toFinset
    have hcoe : (Sf : Set A) = S := Set.coe_toFinset S
    have hne' : Sf.Nonempty := Finset.coe_nonempty.mp (hcoe.symm ▸ hne)
    have hnu' : Sf ≠ Finset.univ := fun huniv ↦ hnu (by rw [← hcoe, huniv, Finset.coe_univ])
    have hlt := h Sf hne' hnu'
    rwa [← Set.ncard_coe_finset, ← Set.ncard_coe_finset (Finset.univ.filter _), hnbhd Sf,
      hcoe] at hlt

/-- A digraph `D` is strongly connected if and only if its strongly connected component type `D.SCC`
is a subsingleton. -/
theorem isStronglyConnected_iff_subsingleton_scc {V : Type*} {D : Digraph V} :
    D.IsStronglyConnected ↔ Subsingleton D.SCC := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  constructor
  · intro h; refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
    exact toSCC_eq_iff.mpr ⟨h u v, h v u⟩
  · exact fun h u v ↦ (toSCC_eq_iff.mp (Subsingleton.elim (D.toSCC u) (D.toSCC v))).1

/-- On a finite nonempty vertex type `V`, `D` is strongly connected if and only if
`Fintype.card D.SCC = 1`. -/
theorem isStronglyConnected_iff_card_scc_eq_one {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V} : D.IsStronglyConnected ↔ Fintype.card D.SCC = 1 := by
  rw [isStronglyConnected_iff_subsingleton_scc]
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨fun _ ↦ Fintype.card_eq_one_iff.mpr ⟨D.toSCC v, fun C ↦ Subsingleton.elim C _⟩,
    fun h ↦ Fintype.card_le_one_iff_subsingleton.mp h.le⟩

/-- **Strong Hall Equivalence**: on a finite column type `A` with a perfect matching `μ : A ≃ B`
for `R`, the Duff–Reid projection digraph `bipartiteProject R μ` is strongly connected if and only
if `R` satisfies `HasStrongHallProperty`. -/
theorem isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty [Finite A]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) :
    (bipartiteProject R μ).IsStronglyConnected ↔ HasStrongHallProperty R := by
  have : Finite B := Finite.of_equiv A μ
  rw [hasStrongHallProperty_iff]
  constructor
  · intro hsc S hne hnu
    obtain ⟨u, hu, v, hv, hadj⟩ := hsc.exists_adj_mem_notMem hne hnu
    have hsub : insert (μ v) (μ '' S) ⊆ {b : B | ∃ a ∈ S, R a b} := by
      intro b hb
      rcases hb with rfl | ⟨a, ha, rfl⟩
      exacts [⟨u, hu, hadj⟩, ⟨a, ha, hμ a⟩]
    have hnotMem : μ v ∉ μ '' S := fun ⟨a, ha, heq⟩ ↦ hv (μ.injective heq ▸ ha)
    have hcard : (insert (μ v) (μ '' S)).ncard = S.ncard + 1 := by
      rw [Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
        Set.ncard_image_of_injective S μ.injective]
    have hle : (insert (μ v) (μ '' S)).ncard ≤ {b : B | ∃ a ∈ S, R a b}.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro hSH u v
    let S : Set A := {x : A | ReflTransGen (bipartiteProject R μ).Adj u x}
    by_contra hv
    have hnu : S ≠ Set.univ := fun huniv ↦ hv (by
      have hvS : v ∈ S := huniv.symm ▸ Set.mem_univ v; exact hvS)
    have hlt : S.ncard < {b : B | ∃ a ∈ S, R a b}.ncard := hSH S ⟨u, .refl⟩ hnu
    have hsub : {b : B | ∃ a ∈ S, R a b} ⊆ μ '' S := by
      rintro b ⟨a, ha, hab⟩
      refine ⟨μ.symm b, ?_, μ.apply_symm_apply b⟩
      exact ha.tail (by simpa only [bipartiteProject_adj, Equiv.apply_symm_apply] using hab)
    have hle : {b : B | ∃ a ∈ S, R a b}.ncard ≤ S.ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
        (Set.ncard_image_of_injective S μ.injective)
    omega

/-- On a finite nonempty column type `A`, `bipartiteProject R μ` is strongly connected if and only
if `blockTriangularize R μ` has length `1`. -/
theorem isStronglyConnected_bipartiteProject_iff_length_blockTriangularize_eq_one
    [Fintype A] [DecidableEq A] [DecidableEq B] [Nonempty A] (R : A → B → Prop) (μ : A ≃ B) :
    (bipartiteProject R μ).IsStronglyConnected ↔ (blockTriangularize R μ).length = 1 := by
  rw [isStronglyConnected_iff_card_scc_eq_one, length_blockTriangularize]

/-- On a finite nonempty column type `A` with a perfect matching `μ` for `R`, `R` satisfies
`HasStrongHallProperty` if and only if `blockTriangularize R μ` has length `1`. -/
theorem hasStrongHallProperty_iff_length_blockTriangularize_eq_one
    [Fintype A] [DecidableEq A] [DecidableEq B] [Nonempty A]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) :
    HasStrongHallProperty R ↔ (blockTriangularize R μ).length = 1 := by
  rw [← isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty hμ,
    isStronglyConnected_bipartiteProject_iff_length_blockTriangularize_eq_one]

/-- **Block strong connectivity**: restricting `(R, μ)` to any strongly connected component
`C : (bipartiteProject R μ).SCC` yields a strongly connected Duff–Reid projection digraph. -/
theorem isStronglyConnected_bipartiteProject_scc {R : A → B → Prop} {μ : A ≃ B}
    (C : (bipartiteProject R μ).SCC) :
    (bipartiteProject (restrictRel R C.carrier (μ '' C.carrier))
      (restrictMatching μ C.carrier)).IsStronglyConnected := by
  rw [bipartiteProject_restrictRel_eq_induce]; exact isStronglyConnected_induce_scc C

/-- The restricted projection digraph on any component `C` has a subsingleton `SCC` type. -/
theorem subsingleton_scc_bipartiteProject_scc {R : A → B → Prop} {μ : A ≃ B}
    (C : (bipartiteProject R μ).SCC) :
    Subsingleton
      (bipartiteProject (restrictRel R C.carrier (μ '' C.carrier))
        (restrictMatching μ C.carrier)).SCC :=
  isStronglyConnected_iff_subsingleton_scc.mp (isStronglyConnected_bipartiteProject_scc C)

/-- On a finite column type `A`, the restricted projection digraph on any component `C` has
`Fintype.card ...SCC = 1`. -/
theorem card_scc_bipartiteProject_scc [Finite A] {R : A → B → Prop} {μ : A ≃ B}
    (C : (bipartiteProject R μ).SCC) :
    Fintype.card
      (bipartiteProject (restrictRel R C.carrier (μ '' C.carrier))
        (restrictMatching μ C.carrier)).SCC = 1 := by
  have : Nonempty C.carrier := C.carrier_nonempty.to_subtype
  exact isStronglyConnected_iff_card_scc_eq_one.mp (isStronglyConnected_bipartiteProject_scc C)

/-- **Block Strong Hall Irreducibility**: on a finite column type `A` with a perfect matching `μ`
for `R`, every strongly connected component `C : (bipartiteProject R μ).SCC` induces a restricted
relation satisfying `HasStrongHallProperty`. -/
theorem hasStrongHallProperty_restrictRel_scc [Finite A] {R : A → B → Prop} {μ : A ≃ B}
    (hμ : IsPerfectMatchingFor R μ) (C : (bipartiteProject R μ).SCC) :
    HasStrongHallProperty (restrictRel R C.carrier (μ '' C.carrier)) :=
  (isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty (hμ.restrict C.carrier)).mp
    (isStronglyConnected_bipartiteProject_scc C)

/-- **Component block-triangularization idempotence**: re-applying `blockTriangularize` to the
finite vertex set `C.finset` of any component `C` produces a single block (`length = 1`). -/
theorem length_blockTriangularize_finsetRestrict_scc [Fintype A] [DecidableEq A] [DecidableEq B]
    (R : A → B → Prop) (μ : A ≃ B) (C : (bipartiteProject R μ).SCC) :
    (blockTriangularize (restrictRel R C.finset (C.finset.image μ))
      (finsetRestrictMatching μ C.finset)).length = 1 := by
  have : Nonempty C.finset := C.finset_nonempty.to_subtype
  rw [length_blockTriangularize, ← isStronglyConnected_iff_card_scc_eq_one,
    bipartiteProject_finsetRestrictMatching_eq_induce, SCC.coe_finset]
  exact isStronglyConnected_induce_scc C

/-- Column vertex set `{a | ∃ b, (a, b) ∈ T}` of an edge block `T : Finset (A × B)`. -/
def edgeBlockCols [DecidableEq A] (T : Finset (A × B)) : Finset A := T.image Prod.fst

lemma edgeBlockCols_def [DecidableEq A] (T : Finset (A × B)) :
    edgeBlockCols T = T.image Prod.fst := rfl

@[simp, grind =] theorem mem_edgeBlockCols_iff [DecidableEq A] {T : Finset (A × B)} {a : A} :
    a ∈ edgeBlockCols T ↔ ∃ p ∈ T, p.1 = a := Finset.mem_image

/-- Row vertex set `{b | ∃ a, (a, b) ∈ T}` of an edge block `T : Finset (A × B)`. -/
def edgeBlockRows [DecidableEq B] (T : Finset (A × B)) : Finset B := T.image Prod.snd

lemma edgeBlockRows_def [DecidableEq B] (T : Finset (A × B)) :
    edgeBlockRows T = T.image Prod.snd := rfl

@[simp, grind =] theorem mem_edgeBlockRows_iff [DecidableEq B] {T : Finset (A × B)} {b : B} :
    b ∈ edgeBlockRows T ↔ ∃ p ∈ T, p.2 = b := Finset.mem_image

/-- For any block `T ∈ blockTriangularize R μ`, `μ` restricts to a bijection between
`edgeBlockCols T` and `edgeBlockRows T`. -/
def edgeBlockMatching [Fintype A] [DecidableEq A] [DecidableEq B] {R : A → B → Prop} {μ : A ≃ B}
    {T : Finset (A × B)} (hT : T ∈ blockTriangularize R μ) :
    edgeBlockCols T ≃ edgeBlockRows T where
  toFun x := ⟨μ x.val, by
    obtain ⟨p, hp, hpx⟩ := mem_edgeBlockCols_iff.mp x.property
    exact mem_edgeBlockRows_iff.mpr
      ⟨p, hp, (snd_eq_of_mem_blockTriangularize hT hp).trans (congrArg μ hpx)⟩⟩
  invFun y := ⟨μ.symm y.val, by
    obtain ⟨p, hp, hpy⟩ := mem_edgeBlockRows_iff.mp y.property
    refine mem_edgeBlockCols_iff.mpr ⟨p, hp, ?_⟩
    rw [← hpy, snd_eq_of_mem_blockTriangularize hT hp, μ.symm_apply_apply]⟩
  left_inv x := Subtype.ext (μ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (μ.apply_symm_apply y.val)

@[simp] theorem coe_edgeBlockMatching_apply [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)} (hT : T ∈ blockTriangularize R μ)
    (x : edgeBlockCols T) :
    ((edgeBlockMatching hT x : edgeBlockRows T) : B) = μ x.val := rfl

/-- When `μ` is a perfect matching for `R`, `edgeBlockMatching hT` is a perfect matching for the
induced block relation `restrictRel R (edgeBlockCols T) (edgeBlockRows T)`. -/
theorem IsPerfectMatchingFor.edgeBlock [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) {T : Finset (A × B)}
    (hT : T ∈ blockTriangularize R μ) :
    IsPerfectMatchingFor (restrictRel R (edgeBlockCols T) (edgeBlockRows T))
      (edgeBlockMatching hT) := fun x ↦ by simp [hμ x.val]

/-- For every block `T ∈ blockTriangularize R μ`, the restricted Duff–Reid projection digraph on
`T` is strongly connected. -/
theorem isStronglyConnected_bipartiteProject_edgeBlock [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)} (hT : T ∈ blockTriangularize R μ) :
    (bipartiteProject (restrictRel R (edgeBlockCols T) (edgeBlockRows T))
      (edgeBlockMatching hT)).IsStronglyConnected := by
  obtain ⟨C, rfl⟩ := mem_blockTriangularize_iff.mp hT
  let S : Finset A := edgeBlockCols (C.finset.image fun a ↦ (a, μ a))
  have hmem : ∀ a : A, a ∈ S ↔ a ∈ C.carrier := fun a ↦ by simp [S]
  have heq :
      bipartiteProject
        (restrictRel R S (edgeBlockRows (C.finset.image fun a ↦ (a, μ a))))
        (edgeBlockMatching hT) =
        (bipartiteProject R μ).induce (S : Set A) := by ext x y; simp [S]
  rw [heq]
  let e : S ≃ C.carrier :=
    { toFun := fun x ↦ ⟨x.val, (hmem x.val).mp x.property⟩
      invFun := fun y ↦ ⟨y.val, (hmem y.val).mpr y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmap : ((bipartiteProject R μ).induce (S : Set A)).mapEquiv e =
      (bipartiteProject R μ).induce C.carrier := by ext x y; simp [e]
  rw [← isStronglyConnected_mapEquiv_iff (e := e), hmap]
  exact isStronglyConnected_induce_scc C

/-- **Edge-block idempotence (`size(T_T) = 1`)**: for every block `T ∈ blockTriangularize R μ`,
block-triangularizing the subproblem induced by `T` yields a partition of length `1`. -/
theorem length_blockTriangularize_edgeBlock [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} {T : Finset (A × B)} (hT : T ∈ blockTriangularize R μ) :
    (blockTriangularize (restrictRel R (edgeBlockCols T) (edgeBlockRows T))
      (edgeBlockMatching hT)).length = 1 := by
  have : Nonempty (edgeBlockCols T) :=
    ((nonempty_of_mem_blockTriangularize hT).image Prod.fst).to_subtype
  rw [length_blockTriangularize, ← isStronglyConnected_iff_card_scc_eq_one]
  exact isStronglyConnected_bipartiteProject_edgeBlock hT

/-- **Edge-block Strong Hall Property**: when `μ` is a perfect matching for `R`, every block
`T ∈ blockTriangularize R μ` satisfies `HasStrongHallProperty`. -/
theorem hasStrongHallProperty_edgeBlock [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) {T : Finset (A × B)}
    (hT : T ∈ blockTriangularize R μ) :
    HasStrongHallProperty (restrictRel R (edgeBlockCols T) (edgeBlockRows T)) :=
  (isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty (hμ.edgeBlock hT)).mp
    (isStronglyConnected_bipartiteProject_edgeBlock hT)

end StrongHallAndIrreducibility

section LowerTriangularCriterion
variable {A B : Type*}

/-- **Diagonal matching uniqueness**: if `eA : Fin n ≃ A` and `eB : Fin n ≃ B` place `R` in lower
triangular form (`i < j → ¬ R (eA j) (eB i)`), then every perfect matching `μ : A ≃ B` for `R` must
pair `eA i` with `eB i` along the diagonal for all `i : Fin n`. -/
theorem apply_eq_of_isPerfectMatchingFor_of_not_rel {n : ℕ} {R : A → B → Prop}
    {eA : Fin n ≃ A} {eB : Fin n ≃ B} (hlow : ∀ i j : Fin n, i < j → ¬ R (eA j) (eB i))
    {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) (i : Fin n) :
    μ (eA i) = eB i := by
  let τ : Equiv.Perm (Fin n) := eA.trans (μ.trans eB.symm)
  have hτ_le : ∀ j : Fin n, (j : ℕ) ≤ (τ j : ℕ) := fun j ↦ by
    by_contra hnot
    have hlt : τ j < j := Fin.lt_def.mpr (Nat.lt_of_not_ge hnot)
    have hR : R (eA j) (eB (τ j)) := by
      simpa only [τ, Equiv.trans_apply, Equiv.apply_symm_apply] using hμ (eA j)
    exact hlow (τ j) j hlt hR
  have hsum : ∑ j : Fin n, (j : ℕ) = ∑ j : Fin n, (τ j : ℕ) :=
    (Equiv.sum_comp τ fun k : Fin n ↦ (k : ℕ)).symm
  have hall_eq : ∀ j ∈ (Finset.univ : Finset (Fin n)), (j : ℕ) = (τ j : ℕ) :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hτ_le j).mp hsum
  have hτ_eq : τ i = i := Fin.ext (hall_eq i (Finset.mem_univ i)).symm
  calc μ (eA i) = eB (τ i) := by simp [τ]
    _ = eB i := congrArg eB hτ_eq

/-- Under a lower-triangular ordering `(eA, eB)` of `R`, any two perfect matchings for `R` are
equal. -/
theorem eq_of_isPerfectMatchingFor_of_not_rel {n : ℕ} {R : A → B → Prop}
    {eA : Fin n ≃ A} {eB : Fin n ≃ B} (hlow : ∀ i j : Fin n, i < j → ¬ R (eA j) (eB i))
    {μ₁ μ₂ : A ≃ B} (h₁ : IsPerfectMatchingFor R μ₁) (h₂ : IsPerfectMatchingFor R μ₂) :
    μ₁ = μ₂ := by
  ext a; obtain ⟨i, rfl⟩ := eA.surjective a
  rw [apply_eq_of_isPerfectMatchingFor_of_not_rel hlow h₁ i,
    apply_eq_of_isPerfectMatchingFor_of_not_rel hlow h₂ i]

/-- **Lower-triangular permutation criterion (SCC form)**: for finite `A` and a perfect matching
`μ : A ≃ B` for `R`, `R` admits row and column permutations `(eA, eB)` with no above-diagonal
incidences (`i < j → ¬ R (eA j) (eB i)`) if and only if every strongly connected component of
`bipartiteProject R μ` has cardinality `1`. -/
theorem exists_lowerTriangular_equiv_iff_forall_scc_ncard_eq_one [Fintype A]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) :
    (∃ (eA : Fin (Fintype.card A) ≃ A) (eB : Fin (Fintype.card A) ≃ B),
        ∀ i j : Fin (Fintype.card A), i < j → ¬ R (eA j) (eB i)) ↔
      ∀ C : (bipartiteProject R μ).SCC, C.carrier.ncard = 1 := by
  constructor
  · rintro ⟨eA, eB, hlow⟩ C
    have hdiag : ∀ i : Fin (Fintype.card A), μ (eA i) = eB i :=
      apply_eq_of_isPerfectMatchingFor_of_not_rel hlow hμ
    have hadj_le : ∀ {a₁ a₂ : A}, (bipartiteProject R μ).Adj a₁ a₂ →
        eA.symm a₁ ≤ eA.symm a₂ := by
      intro a₁ a₂ hadj; by_contra hnot
      have hR : R (eA (eA.symm a₁)) (eB (eA.symm a₂)) := by
        rw [eA.apply_symm_apply, ← hdiag (eA.symm a₂), eA.apply_symm_apply]; exact hadj
      exact hlow (eA.symm a₂) (eA.symm a₁) (lt_of_not_ge hnot) hR
    have hrt_le : ∀ {a₁ a₂ : A}, ReflTransGen (bipartiteProject R μ).Adj a₁ a₂ →
        eA.symm a₁ ≤ eA.symm a₂ := by
      intro a₁ a₂ hrt; induction hrt with
      | refl => exact le_rfl
      | tail _ hxy ih => exact ih.trans (hadj_le hxy)
    obtain ⟨a₀, ha₀⟩ := C.carrier_nonempty
    have hcar : C.carrier = {a₀} := by
      ext a; simp only [Set.mem_singleton_iff]
      refine ⟨fun ha ↦ eA.symm.injective (le_antisymm
        (hrt_le (SCC.reflTransGen_of_mem_carrier ha ha₀))
        (hrt_le (SCC.reflTransGen_of_mem_carrier ha₀ ha))), fun h ↦ h ▸ ha₀⟩
    rw [hcar, Set.ncard_singleton]
  · intro h1
    have hinj : Function.Injective (bipartiteProject R μ).toSCC := by
      intro a₁ a₂ heq; by_contra hne
      have hsub : ({a₁, a₂} : Set A) ⊆ ((bipartiteProject R μ).toSCC a₁).carrier := by
        intro x hx; rcases hx with rfl | rfl
        exacts [SCC.mem_carrier_self _ x, SCC.mem_carrier.mpr heq.symm]
      have h2 : ({a₁, a₂} : Set A).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hc1 := h1 ((bipartiteProject R μ).toSCC a₁)
      omega
    let eSCC : A ≃ (bipartiteProject R μ).SCC :=
      Equiv.ofBijective (bipartiteProject R μ).toSCC
        ⟨hinj, (bipartiteProject R μ).toSCC_surjective⟩
    have hcard : Fintype.card A = Fintype.card (bipartiteProject R μ).SCC :=
      Fintype.card_congr eSCC
    let eA : Fin (Fintype.card A) ≃ A :=
      (finCongr hcard).trans ((sccTopOrder R μ).trans eSCC.symm)
    have hsccIdx : ∀ k : Fin (Fintype.card A), (sccIdx R μ (eA k) : ℕ) = (k : ℕ) := fun k ↦ by
      have hto : (bipartiteProject R μ).toSCC (eA k) = sccTopOrder R μ (finCongr hcard k) := by
        change eSCC (eA k) = sccTopOrder R μ (finCongr hcard k); simp [eA]
      rw [sccIdx_def, hto, (sccTopOrder R μ).symm_apply_apply]; rfl
    refine ⟨eA, eA.trans μ, fun i j hij ↦ ?_⟩
    change ¬ R (eA j) (μ (eA i))
    refine not_rel_of_sccIdx_lt ?_
    rw [Fin.lt_def, hsccIdx i, hsccIdx j]; exact hij

/-- **Lower-triangular permutation criterion (block-size form)**: `R` admits a lower-triangular
pair of bijections `(eA, eB)` if and only if every block `T ∈ blockTriangularize R μ` has
cardinality `1`. -/
theorem exists_lowerTriangular_equiv_iff_forall_mem_blockTriangularize_card_eq_one
    [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) :
    (∃ (eA : Fin (Fintype.card A) ≃ A) (eB : Fin (Fintype.card A) ≃ B),
        ∀ i j : Fin (Fintype.card A), i < j → ¬ R (eA j) (eB i)) ↔
      ∀ T ∈ blockTriangularize R μ, T.card = 1 := by
  rw [exists_lowerTriangular_equiv_iff_forall_scc_ncard_eq_one hμ]
  refine ⟨fun h T hT ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨C, rfl⟩ := mem_blockTriangularize_iff.mp hT
    rw [card_image_graph_eq, SCC.card_finset_eq_ncard, h C]
  · rw [← SCC.card_finset_eq_ncard, ← card_image_graph_eq μ C.finset]
    exact h _ (mem_blockTriangularize_iff.mpr ⟨C, rfl⟩)

/-- **Lower-triangular permutation criterion (block-count form)**: `R` admits a lower-triangular
pair of bijections `(eA, eB)` if and only if `(blockTriangularize R μ).length = Fintype.card A`. -/
theorem exists_lowerTriangular_equiv_iff_length_blockTriangularize_eq_card
    [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) :
    (∃ (eA : Fin (Fintype.card A) ≃ A) (eB : Fin (Fintype.card A) ≃ B),
        ∀ i j : Fin (Fintype.card A), i < j → ¬ R (eA j) (eB i)) ↔
      (blockTriangularize R μ).length = Fintype.card A := by
  rw [exists_lowerTriangular_equiv_iff_forall_scc_ncard_eq_one hμ, length_blockTriangularize]
  have hsum : ∑ C : (bipartiteProject R μ).SCC, C.finset.card = Fintype.card A :=
    SCC.sum_card_finset
  have h1 : ∑ _C : (bipartiteProject R μ).SCC, (1 : ℕ) =
      Fintype.card (bipartiteProject R μ).SCC := by simp
  constructor
  · intro hall; rw [← hsum, ← h1]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [SCC.card_finset_eq_ncard, hall C]
  · intro hlen C
    have heq : ∑ _X : (bipartiteProject R μ).SCC, (1 : ℕ) =
        ∑ X : (bipartiteProject R μ).SCC, X.finset.card := by rw [h1, hsum, hlen]
    have hall := (Finset.sum_eq_sum_iff_of_le fun X _ ↦ X.card_finset_pos).mp heq
    rw [← SCC.card_finset_eq_ncard]; exact (hall C (Finset.mem_univ C)).symm

/-- **`List.TFAE` summary of lower-triangularizability**: for finite decidable `A, B` and a perfect
matching `μ : A ≃ B` for `R`, lower-triangular permutability, singleton SCCs, singleton blocks in
`blockTriangularize R μ`, and `(blockTriangularize R μ).length = Fintype.card A` are all
equivalent. -/
theorem tfae_exists_lowerTriangular_equiv [Fintype A] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} {μ : A ≃ B} (hμ : IsPerfectMatchingFor R μ) :
    List.TFAE
      [∃ (eA : Fin (Fintype.card A) ≃ A) (eB : Fin (Fintype.card A) ≃ B),
          ∀ i j : Fin (Fintype.card A), i < j → ¬ R (eA j) (eB i),
        ∀ C : (bipartiteProject R μ).SCC, C.carrier.ncard = 1,
        ∀ T ∈ blockTriangularize R μ, T.card = 1,
        (blockTriangularize R μ).length = Fintype.card A] := by
  tfae_have 1 ↔ 2 := exists_lowerTriangular_equiv_iff_forall_scc_ncard_eq_one hμ
  tfae_have 1 ↔ 3 := exists_lowerTriangular_equiv_iff_forall_mem_blockTriangularize_card_eq_one hμ
  tfae_have 1 ↔ 4 := exists_lowerTriangular_equiv_iff_length_blockTriangularize_eq_card hμ
  tfae_finish

end LowerTriangularCriterion
end Digraph

namespace Matrix

/-- Any lower-triangular pair of bijections `(eA, eB)` for `R` permutes every `R`-supported matrix
`M : Matrix B A α` into point-wise lower-triangular form `(M.submatrix eB eA).IsLowerTriangular`. -/
theorem isLowerTriangular_submatrix_of_not_rel {A B α : Type*} [Zero α] {n : ℕ}
    {R : A → B → Prop} {eA : Fin n ≃ A} {eB : Fin n ≃ B}
    (hlow : ∀ i j : Fin n, i < j → ¬ R (eA j) (eB i))
    {M : Matrix B A α} (hM : ∀ b a, M b a ≠ 0 → R a b) :
    (M.submatrix eB eA).IsLowerTriangular := by
  intro i j hij; by_contra hne; exact hlow i j hij (hM (eB i) (eA j) hne)

end Matrix

namespace Digraph
section Benchmarks

/-- Concrete `3 × 3` lower-triangular incidence relation `a ≤ b` on `Fin 3`. -/
def lowerTriangularRelFinThree (a b : Fin 3) : Prop := a ≤ b

lemma lowerTriangularRelFinThree_def (a b : Fin 3) :
    lowerTriangularRelFinThree a b = (a ≤ b) := rfl

@[simp, grind =] theorem lowerTriangularRelFinThree_iff {a b : Fin 3} :
    lowerTriangularRelFinThree a b ↔ a ≤ b := .rfl

/-- The identity bijection on `Fin 3` is a perfect matching for `lowerTriangularRelFinThree`. -/
theorem isPerfectMatchingFor_lowerTriangularRelFinThree :
    IsPerfectMatchingFor lowerTriangularRelFinThree (Equiv.refl (Fin 3)) := fun _ ↦ le_rfl

/-- `blockTriangularize` on `lowerTriangularRelFinThree` produces the `3` singleton diagonal blocks
`[{(0, 0)}, {(1, 1)}, {(2, 2)}]`. -/
theorem blockTriangularize_lowerTriangularRelFinThree :
    blockTriangularize lowerTriangularRelFinThree (Equiv.refl (Fin 3)) =
      [{(0, 0)}, {(1, 1)}, {(2, 2)}] := by
  let D := bipartiteProject lowerTriangularRelFinThree (Equiv.refl (Fin 3))
  have hrt : ∀ {u v : Fin 3}, ReflTransGen D.Adj u v ↔ u ≤ v := by
    refine ⟨fun h ↦ ?_, fun huv ↦ .single huv⟩
    induction h with
    | refl => exact le_rfl
    | tail _ hxy ih => exact ih.trans hxy
  have htoSCC_le : ∀ u v : Fin 3, D.toSCC u ≤ D.toSCC v ↔ u ≤ v := fun u v ↦ by
    rw [toSCC_le_iff, hrt]
  have htoSCC_inj : Function.Injective D.toSCC := fun u v h ↦
    le_antisymm ((htoSCC_le u v).mp h.le) ((htoSCC_le v u).mp h.ge)
  have hcard : Fintype.card D.SCC = 3 :=
    (Fintype.card_of_bijective ⟨htoSCC_inj, D.toSCC_surjective⟩).symm.trans (Fintype.card_fin 3)
  let f : Fin 3 → Fin (Fintype.card D.SCC) := fun k ↦
    sccIdx lowerTriangularRelFinThree (Equiv.refl (Fin 3)) k
  have hf_strictMono : StrictMono f := fun u v huv ↦
    sccTopOrder_symm_lt_of_lt (lt_of_le_of_ne ((htoSCC_le u v).mpr huv.le) (htoSCC_inj.ne huv.ne))
  have h01 : (f 0 : ℕ) < (f 1 : ℕ) := hf_strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (f 1 : ℕ) < (f 2 : ℕ) := hf_strictMono (by decide : (1 : Fin 3) < 2)
  have h2lt : (f 2 : ℕ) < 3 := by have := (f 2).isLt; omega
  have hf0 : (f 0 : ℕ) = 0 := by omega
  have hf1 : (f 1 : ℕ) = 1 := by omega
  have hf2 : (f 2 : ℕ) = 2 := by omega
  have hfinset : ∀ k : Fin 3, (D.toSCC k).finset = {k} := fun k ↦ by
    ext x; simp only [SCC.mem_finset, Finset.mem_singleton]
    exact ⟨fun hx ↦ htoSCC_inj hx, fun hx ↦ congrArg D.toSCC hx⟩
  have htop : ∀ (i : ℕ) (hi3 : i < 3) (hk : i < Fintype.card D.SCC),
      sccTopOrder lowerTriangularRelFinThree (Equiv.refl (Fin 3)) ⟨i, hk⟩ =
        D.toSCC ⟨i, hi3⟩ := by
    intro i hi3 hk
    have hfi : (⟨i, hk⟩ : Fin (Fintype.card D.SCC)) = f ⟨i, hi3⟩ := by
      apply Fin.ext
      match i, hi3 with
      | 0, _ => exact hf0.symm
      | 1, _ => exact hf1.symm
      | 2, _ => exact hf2.symm
    rw [hfi]; exact sccTopOrder_sccIdx lowerTriangularRelFinThree (Equiv.refl (Fin 3)) ⟨i, hi3⟩
  apply List.ext_getElem
  · simp [hcard]
  · intro i hi₁ hi₂
    rw [getElem_blockTriangularize]
    have hi_len := length_blockTriangularize lowerTriangularRelFinThree (Equiv.refl (Fin 3))
    match i, hi₂ with
    | 0, _ =>
      rw [htop 0 (by decide) (hi_len ▸ hi₁), hfinset ⟨0, by decide⟩]
      simp only [List.getElem_cons_zero]; rfl
    | 1, _ =>
      rw [htop 1 (by decide) (hi_len ▸ hi₁), hfinset ⟨1, by decide⟩]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rfl
    | 2, _ =>
      rw [htop 2 (by decide) (hi_len ▸ hi₁), hfinset ⟨2, by decide⟩]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rfl

/-- `lowerTriangularRelFinThree` admits a lower-triangular permutation. -/
theorem exists_lowerTriangular_equiv_lowerTriangularRelFinThree :
    ∃ (eA : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (eB : Fin (Fintype.card (Fin 3)) ≃ Fin 3),
      ∀ i j : Fin (Fintype.card (Fin 3)), i < j → ¬ lowerTriangularRelFinThree (eA j) (eB i) := by
  rw [exists_lowerTriangular_equiv_iff_length_blockTriangularize_eq_card
    isPerfectMatchingFor_lowerTriangularRelFinThree, blockTriangularize_lowerTriangularRelFinThree]
  decide

/-- `lowerTriangularRelFinThree` does not satisfy `HasStrongHallProperty` (witnessed by `{2}`). -/
theorem not_hasStrongHallProperty_lowerTriangularRelFinThree :
    ¬ HasStrongHallProperty lowerTriangularRelFinThree := by
  intro hSH
  have hnu : ({2} : Set (Fin 3)) ≠ Set.univ := fun huniv ↦ by
    have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := huniv.symm ▸ Set.mem_univ 0; simp at h0
  have hlt := hSH {2} ⟨2, rfl⟩ hnu
  have hnbhd : {b : Fin 3 | ∃ a ∈ ({2} : Set (Fin 3)), lowerTriangularRelFinThree a b} = {2} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
      lowerTriangularRelFinThree_iff]
    fin_cases b <;> decide
  rw [hnbhd, Set.ncard_singleton] at hlt
  exact lt_irrefl 1 hlt

/-- Concrete `3 × 3` cyclic irreducible incidence relation `b = a ∨ b = a + 1` on `Fin 3`. -/
def cyclicRelFinThree (a b : Fin 3) : Prop := b = a ∨ b = a + 1

lemma cyclicRelFinThree_def (a b : Fin 3) :
    cyclicRelFinThree a b = (b = a ∨ b = a + 1) := rfl

@[simp, grind =] theorem cyclicRelFinThree_iff {a b : Fin 3} :
    cyclicRelFinThree a b ↔ b = a ∨ b = a + 1 := .rfl

/-- The identity bijection on `Fin 3` is a perfect matching for `cyclicRelFinThree`. -/
theorem isPerfectMatchingFor_cyclicRelFinThree :
    IsPerfectMatchingFor cyclicRelFinThree (Equiv.refl (Fin 3)) := fun _ ↦ .inl rfl

/-- The cyclic shift `a ↦ a + 1` on `Fin 3` is a second, distinct perfect matching for
`cyclicRelFinThree`. -/
theorem isPerfectMatchingFor_cyclicRelFinThree_shift :
    IsPerfectMatchingFor cyclicRelFinThree (Equiv.addRight (1 : Fin 3)) := fun _ ↦ .inr rfl

private theorem isStronglyConnected_bipartiteProject_cyclicRelFinThree :
    (bipartiteProject cyclicRelFinThree (Equiv.refl (Fin 3))).IsStronglyConnected := by
  let D := bipartiteProject cyclicRelFinThree (Equiv.refl (Fin 3))
  have h01 : ReflTransGen D.Adj 0 1 := .single (.inr rfl)
  have h12 : ReflTransGen D.Adj 1 2 := .single (.inr rfl)
  have h20 : ReflTransGen D.Adj 2 0 := .single (.inr rfl)
  intro u v; fin_cases u <;> fin_cases v
  exacts [.refl, h01, h01.trans h12, h12.trans h20, .refl, h12, h20, h20.trans h01, .refl]

/-- `cyclicRelFinThree` satisfies `HasStrongHallProperty`. -/
theorem hasStrongHallProperty_cyclicRelFinThree :
    HasStrongHallProperty cyclicRelFinThree :=
  (isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty
    isPerfectMatchingFor_cyclicRelFinThree).mp
    isStronglyConnected_bipartiteProject_cyclicRelFinThree

/-- `blockTriangularize` on `cyclicRelFinThree` yields the single irreducible block
`[{(0, 0), (1, 1), (2, 2)}]` of size `3`. -/
theorem blockTriangularize_cyclicRelFinThree :
    blockTriangularize cyclicRelFinThree (Equiv.refl (Fin 3)) =
      [{(0, 0), (1, 1), (2, 2)}] := by
  have hsc := isStronglyConnected_bipartiteProject_cyclicRelFinThree
  have hlen : (blockTriangularize cyclicRelFinThree (Equiv.refl (Fin 3))).length = 1 :=
    (hasStrongHallProperty_iff_length_blockTriangularize_eq_one
      isPerfectMatchingFor_cyclicRelFinThree).mp hasStrongHallProperty_cyclicRelFinThree
  have hfinset : ∀ C : (bipartiteProject cyclicRelFinThree (Equiv.refl (Fin 3))).SCC,
      C.finset = Finset.univ := fun C ↦ by
    obtain ⟨a₀, rfl⟩ := (bipartiteProject cyclicRelFinThree (Equiv.refl (Fin 3))).toSCC_surjective C
    ext x; simp only [SCC.mem_finset, Finset.mem_univ, iff_true, toSCC_eq_iff]
    exact ⟨hsc x a₀, hsc a₀ x⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    have hi0 : i = 0 := by simp only [List.length_singleton] at hi₂; omega
    subst hi0
    rw [getElem_blockTriangularize, hfinset, List.getElem_cons_zero]
    clear hi₁ hi₂; decide

/-- `cyclicRelFinThree` admits no lower-triangular row/column permutation `(eA, eB)`. -/
theorem not_exists_lowerTriangular_equiv_cyclicRelFinThree :
    ¬ ∃ (eA : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (eB : Fin (Fintype.card (Fin 3)) ≃ Fin 3),
        ∀ i j : Fin (Fintype.card (Fin 3)), i < j → ¬ cyclicRelFinThree (eA j) (eB i) := by
  rw [exists_lowerTriangular_equiv_iff_length_blockTriangularize_eq_card
    isPerfectMatchingFor_cyclicRelFinThree, blockTriangularize_cyclicRelFinThree]
  decide

end Benchmarks
end Digraph
