module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Heuberger Matrices and Standardized Abelian Cayley Graphs

This module develops the matrix presentation of Cayley graphs on abelian groups (Heuberger 2003;
Cervantes and Krebs):
1. Cayley graph homomorphisms, isomorphisms, and generated-subgroup invariance of colorability,
   bipartiteness, and chromatic number (`SimpleGraph.addCayleyHomOfAddMonoidHom`,
   `SimpleGraph.addCayleyIsoOfAddEquiv`, `SimpleGraph.colorable_addCayley_closure_iff`);
2. the Heuberger column subgroup `Matrix.heubergerColSubgroup`, quotient `Matrix.HeubergerGroup`,
   standardized abelian Cayley graph `Matrix.sacg`, loop predicate `Matrix.HasHeubergerLoop`,
   connectedness `Matrix.connected_sacg`, and zero-row extension `Matrix.extendRows`;
3. realization of abelian and elementary-`2` Cayley graphs (`Matrix.zsmulEvalHom`,
   `Matrix.sacgIsoAddCayleyOfKerEq`, `Matrix.exists_fromCols_two_smul_one_ker_eq`);
4. SACG isomorphisms under column-subgroup equality, `Matrix.GeneralLinearGroup`, row permutations,
   and modulo-`2` reduction (`Matrix.sacgIsoOfColSubgroupEq`, `Matrix.sacgIsoMulGL`,
   `Matrix.sacgIsoSubmatrixRowEquiv`, `Matrix.sacgIsoFromColsModTwo`);
5. the column-sum parity characterization of loop-free bipartite SACGs and odd-support columns
   (`Matrix.not_hasHeubergerLoop_and_isBipartite_sacg_iff`,
   `Matrix.exists_col_odd_card_support_of_not_isBipartite`);
6. SACG homomorphisms and chromatic monotonicity (`Matrix.sacgHomOfColSubgroupLe`,
   `Matrix.sacgHomFromColsLeft`, `Matrix.sacgHomExtendRows`,
   `Matrix.chromaticNumber_sacg_le_of_hom`);
7. concrete witnesses and sharpness of loop-freeness on `(1_n | 2 I_n)` for `n = 1, 2, 3`.

## Main declarations

* `SimpleGraph.addCayleyHomOfAddMonoidHom`, `SimpleGraph.addCayleyIsoOfAddEquiv`,
  `SimpleGraph.addCayleyIsoOfAddEquivImage`, `SimpleGraph.addCayleySubgroupHom`,
  `SimpleGraph.colorable_addCayley_closure_iff`, `SimpleGraph.isBipartite_addCayley_closure_iff`,
  `SimpleGraph.chromaticNumber_addCayley_closure`.
* `Matrix.heubergerColSubgroup`, `Matrix.HeubergerGroup`, `Matrix.heubergerQuotHom`,
  `Matrix.heubergerGen`, `Matrix.heubergerGenSet`, `Matrix.sacg`, `Matrix.HasHeubergerLoop`,
  `Matrix.connected_sacg`, `Matrix.extendRows`, `Matrix.zsmulEvalHom`,
  `Matrix.sacgIsoAddCayleyOfKerEq`, `Matrix.hasHeubergerLoop_iff_of_ker_eq`,
  `Matrix.exists_fromCols_two_smul_one_ker_eq`.
* `Matrix.sacgAddEquivOfColSubgroupEq`, `Matrix.sacgIsoOfColSubgroupEq`,
  `Matrix.hasHeubergerLoop_iff_of_colSubgroup_eq`, `Matrix.sacgIsoMulGL`,
  `Matrix.sacgIsoSubmatrixRowEquiv`, `Matrix.modTwoMatrix`,
  `Matrix.heubergerColSubgroup_fromCols_two_smul_one_modTwoMatrix`,
  `Matrix.sacgIsoFromColsModTwo`.
* `Matrix.not_hasHeubergerLoop_and_isBipartite_sacg_iff`,
  `Matrix.isBipartite_sacg_iff_of_not_hasHeubergerLoop`,
  `Matrix.exists_col_odd_card_support_of_not_isBipartite`.
* `Matrix.sacgHomOfColSubgroupLe`, `Matrix.sacgHomFromColsLeft`, `Matrix.sacgHomExtendRows`,
  `Matrix.chromaticNumber_sacg_le_of_hom`.
* `Matrix.not_hasHeubergerLoop_and_isBipartite_fromCols_ones_fin_two`,
  `Matrix.not_hasHeubergerLoop_and_not_isBipartite_fromCols_ones_fin_three`,
  `Matrix.hasHeubergerLoop_and_isBipartite_fromCols_ones_fin_one`.

## References

* Jonathan Cervantes, Mike Krebs, *An alternate proof of Payan's theorem on cubelike graphs*,
  arXiv:2303.06267 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cayley Graph Homomorphisms and Generated-Subgroup Reduction -/

section HomAndClosure

variable {G H : Type*} [AddGroup G] [AddGroup H]

private lemma addCayley_adj_of_map_step {S : Set G} {T : Set H} (φ : G →+ H)
    (hφ : ∀ s ∈ S, s ≠ 0 → φ s ≠ 0 ∧ (φ s ∈ T ∨ -φ s ∈ T)) {u v : G}
    (hne : u ≠ v) (huv : -u + v ∈ S) : (addCayley T).Adj (φ u) (φ v) := by
  obtain ⟨hφ0, hφT⟩ := hφ (-u + v) huv fun h ↦ hne (neg_add_eq_zero.mp h)
  have hmap : φ (-u + v) = -φ u + φ v := by rw [map_add, map_neg]
  have hneg : -φ (-u + v) = -φ v + φ u := by rw [hmap, neg_add_rev, neg_neg]
  rw [addCayley_adj]
  refine ⟨fun heq ↦ hφ0 (by rw [hmap, heq, neg_add_cancel]), ?_⟩
  exact hφT.elim (fun h1 ↦ Or.inl (hmap ▸ h1)) (fun h2 ↦ Or.inr (hneg ▸ h2))

/-- An additive group homomorphism sending nonzero generators of `S` to nonzero elements of
`T ∪ (-T)` induces a graph homomorphism `SimpleGraph.addCayley S →g SimpleGraph.addCayley T`. -/
def addCayleyHomOfAddMonoidHom {S : Set G} {T : Set H} (φ : G →+ H)
    (hφ : ∀ s ∈ S, s ≠ 0 → φ s ≠ 0 ∧ (φ s ∈ T ∨ -φ s ∈ T)) :
    addCayley S →g addCayley T where
  toFun := φ
  map_rel' {u v} huv := by
    rw [addCayley_adj] at huv
    exact huv.2.elim (addCayley_adj_of_map_step φ hφ huv.1)
      fun h2 ↦ (addCayley_adj_of_map_step φ hφ huv.1.symm h2).symm

/-- Definitional unfolding of `SimpleGraph.addCayleyHomOfAddMonoidHom`. -/
theorem addCayleyHomOfAddMonoidHom_def {S : Set G} {T : Set H} (φ : G →+ H)
    (hφ : ∀ s ∈ S, s ≠ 0 → φ s ≠ 0 ∧ (φ s ∈ T ∨ -φ s ∈ T)) :
    (addCayleyHomOfAddMonoidHom φ hφ : G → H) = φ := by rfl

@[simp, grind =] theorem addCayleyHomOfAddMonoidHom_apply {S : Set G} {T : Set H} (φ : G →+ H)
    (hφ : ∀ s ∈ S, s ≠ 0 → φ s ≠ 0 ∧ (φ s ∈ T ∨ -φ s ∈ T)) (x : G) :
    addCayleyHomOfAddMonoidHom φ hφ x = φ x := by rfl

/-- An additive group isomorphism preserving and reflecting symmetrized nonzero generators induces a
graph isomorphism `SimpleGraph.addCayley S ≃g SimpleGraph.addCayley T`. -/
def addCayleyIsoOfAddEquiv {S : Set G} {T : Set H} (φ : G ≃+ H)
    (hφ : ∀ x : G, x ≠ 0 → (x ∈ S ∨ -x ∈ S ↔ φ x ∈ T ∨ -φ x ∈ T)) :
    addCayley S ≃g addCayley T where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    change (addCayley T).Adj (φ u) (φ v) ↔ (addCayley S).Adj u v
    rw [addCayley_adj, addCayley_adj, ne_eq, ne_eq, φ.injective.eq_iff]
    refine and_congr_right fun hne ↦ ?_
    have key := (hφ (-u + v) fun h ↦ hne (neg_add_eq_zero.mp h)).symm
    have hmap : φ (-u + v) = -φ u + φ v := by rw [map_add, map_neg]
    have hneg_dom : -(-u + v) = -v + u := by rw [neg_add_rev, neg_neg]
    have hneg_cod : -φ (-u + v) = -φ v + φ u := by rw [hmap, neg_add_rev, neg_neg]
    rwa [hneg_dom, hneg_cod, hmap] at key

/-- Definitional unfolding of `SimpleGraph.addCayleyIsoOfAddEquiv`. -/
theorem addCayleyIsoOfAddEquiv_def {S : Set G} {T : Set H} (φ : G ≃+ H)
    (hφ : ∀ x : G, x ≠ 0 → (x ∈ S ∨ -x ∈ S ↔ φ x ∈ T ∨ -φ x ∈ T)) :
    (addCayleyIsoOfAddEquiv φ hφ).toEquiv = φ.toEquiv := by rfl

@[simp, grind =] theorem addCayleyIsoOfAddEquiv_apply {S : Set G} {T : Set H} (φ : G ≃+ H)
    (hφ : ∀ x : G, x ≠ 0 → (x ∈ S ∨ -x ∈ S ↔ φ x ∈ T ∨ -φ x ∈ T)) (x : G) :
    addCayleyIsoOfAddEquiv φ hφ x = φ x := by rfl

@[simp, grind =] theorem addCayleyIsoOfAddEquiv_symm_apply {S : Set G} {T : Set H} (φ : G ≃+ H)
    (hφ : ∀ x : G, x ≠ 0 → (x ∈ S ∨ -x ∈ S ↔ φ x ∈ T ∨ -φ x ∈ T)) (y : H) :
    (addCayleyIsoOfAddEquiv φ hφ).symm y = φ.symm y := by rfl

/-- An additive group isomorphism mapping `S` bijectively onto `T` induces a graph isomorphism
`SimpleGraph.addCayley S ≃g SimpleGraph.addCayley T`. -/
def addCayleyIsoOfAddEquivImage {S : Set G} {T : Set H} (φ : G ≃+ H) (hST : φ '' S = T) :
    addCayley S ≃g addCayley T :=
  addCayleyIsoOfAddEquiv φ fun x _ ↦ by
    subst hST
    have hmem : ∀ z : G, φ z ∈ φ '' S ↔ z ∈ S := fun z ↦
      ⟨fun ⟨w, hwS, hw⟩ ↦ φ.injective hw ▸ hwS, fun hz ↦ ⟨z, hz, rfl⟩⟩
    rw [← map_neg, hmem x, hmem (-x)]

/-- Definitional unfolding of `SimpleGraph.addCayleyIsoOfAddEquivImage`. -/
theorem addCayleyIsoOfAddEquivImage_def {S : Set G} {T : Set H} (φ : G ≃+ H) (hST : φ '' S = T) :
    (addCayleyIsoOfAddEquivImage φ hST).toEquiv = φ.toEquiv := by rfl

@[simp, grind =] theorem addCayleyIsoOfAddEquivImage_apply {S : Set G} {T : Set H} (φ : G ≃+ H)
    (hST : φ '' S = T) (x : G) : addCayleyIsoOfAddEquivImage φ hST x = φ x := by rfl

@[simp, grind =] theorem addCayleyIsoOfAddEquivImage_symm_apply {S : Set G} {T : Set H}
    (φ : G ≃+ H) (hST : φ '' S = T) (y : H) :
    (addCayleyIsoOfAddEquivImage φ hST).symm y = φ.symm y := by rfl

/-- Inclusion of the generated subgroup `AddSubgroup.closure S` into `G` as a Cayley graph
homomorphism. -/
def addCayleySubgroupHom (S : Set G) :
    addCayley (Subtype.val ⁻¹' S : Set (AddSubgroup.closure S)) →g addCayley S :=
  addCayleyHomOfAddMonoidHom (AddSubgroup.closure S).subtype fun _ hs hs0 ↦
    ⟨Subtype.coe_ne_coe.mpr hs0, Or.inl hs⟩

/-- Definitional unfolding of `SimpleGraph.addCayleySubgroupHom`. -/
theorem addCayleySubgroupHom_def (S : Set G) :
    (addCayleySubgroupHom S : AddSubgroup.closure S → G) = Subtype.val := by rfl

@[simp, grind =] theorem addCayleySubgroupHom_apply (S : Set G) (x : AddSubgroup.closure S) :
    addCayleySubgroupHom S x = x.val := by rfl

/-- Restricting an additive Cayley graph `SimpleGraph.addCayley S` to the subgroup generated by `S`
preserves and reflects `k`-colorability for every `k : ℕ`. -/
theorem colorable_addCayley_closure_iff (S : Set G) (k : ℕ) :
    (addCayley (Subtype.val ⁻¹' S : Set (AddSubgroup.closure S))).Colorable k ↔
      (addCayley S).Colorable k := by
  let K : AddSubgroup G := AddSubgroup.closure S
  refine ⟨fun ⟨C⟩ ↦ ?_, fun h ↦ h.of_hom (addCayleySubgroupHom S)⟩
  let hsub : G → K := fun x ↦
    ⟨-((x : G ⧸ K).out) + x, QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (x : G ⧸ K))⟩
  refine ⟨Coloring.mk (fun x ↦ C (hsub x)) fun {u v} huv ↦ C.valid ?_⟩
  rw [addCayley_adj] at huv ⊢
  have hmemK : -u + v ∈ K := by
    rcases huv.2 with h1 | h2
    · exact AddSubgroup.subset_closure h1
    · have hn : -(-v + u) ∈ K := K.neg_mem (AddSubgroup.subset_closure h2)
      rwa [neg_add_rev, neg_neg] at hn
  have hcoset : (u : G ⧸ K) = (v : G ⧸ K) := QuotientAddGroup.eq.mpr hmemK
  set r₀ : G := (u : G ⧸ K).out
  have hr₀ : (v : G ⧸ K).out = r₀ := by rw [← hcoset]
  have hne' : hsub u ≠ hsub v := by
    intro heq
    have hval : -r₀ + u = -r₀ + v := by simpa [hsub, r₀, hr₀] using congrArg Subtype.val heq
    exact huv.1 (add_left_cancel hval)
  have hdiff1 : (-(hsub u) + hsub v : K).val = -u + v := by
    change -(-r₀ + u) + (-(v : G ⧸ K).out + v) = -u + v
    rw [hr₀, neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left]
  have hdiff2 : (-(hsub v) + hsub u : K).val = -v + u := by
    change -(-(v : G ⧸ K).out + v) + (-r₀ + u) = -v + u
    rw [hr₀, neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left]
  refine ⟨hne', huv.2.imp ?_ ?_⟩
  · exact fun h1 ↦ show (-(hsub u) + hsub v : K).val ∈ S by rwa [hdiff1]
  · exact fun h2 ↦ show (-(hsub v) + hsub u : K).val ∈ S by rwa [hdiff2]

/-- Restricting an additive Cayley graph `SimpleGraph.addCayley S` to `AddSubgroup.closure S`
preserves and reflects bipartiteness. -/
theorem isBipartite_addCayley_closure_iff (S : Set G) :
    (addCayley (Subtype.val ⁻¹' S : Set (AddSubgroup.closure S))).IsBipartite ↔
      (addCayley S).IsBipartite := colorable_addCayley_closure_iff S 2

/-- Restricting an additive Cayley graph `SimpleGraph.addCayley S` to `AddSubgroup.closure S`
preserves its chromatic number. -/
theorem chromaticNumber_addCayley_closure (S : Set G) :
    (addCayley (Subtype.val ⁻¹' S : Set (AddSubgroup.closure S))).chromaticNumber =
      (addCayley S).chromaticNumber :=
  le_antisymm
    (chromaticNumber_le_of_forall_imp fun n ↦ (colorable_addCayley_closure_iff S n).mpr)
    (chromaticNumber_le_of_forall_imp fun n ↦ (colorable_addCayley_closure_iff S n).mp)

end HomAndClosure
end SimpleGraph

namespace Matrix

/-! ### 2. Heuberger Column Subgroup, Quotient Group, and SACG -/

section BasicDefs

variable {ι κ : Type*}

/-- The additive subgroup of `ι → ℤ` generated by the columns of an integer matrix `M`. -/
def heubergerColSubgroup (M : Matrix ι κ ℤ) : AddSubgroup (ι → ℤ) :=
  AddSubgroup.closure (Set.range fun j : κ ↦ fun i : ι ↦ M i j)

/-- Definitional unfolding of `Matrix.heubergerColSubgroup`. -/
theorem heubergerColSubgroup_def (M : Matrix ι κ ℤ) :
    M.heubergerColSubgroup = AddSubgroup.closure (Set.range fun j : κ ↦ fun i : ι ↦ M i j) := by rfl

/-- Every column of `M` belongs to `M.heubergerColSubgroup`. -/
theorem col_mem_heubergerColSubgroup (M : Matrix ι κ ℤ) (j : κ) :
    (fun i : ι ↦ M i j) ∈ M.heubergerColSubgroup := AddSubgroup.subset_closure ⟨j, rfl⟩

/-- The Heuberger quotient group `(ι → ℤ) ⧸ M.heubergerColSubgroup` associated to `M`. -/
abbrev HeubergerGroup (M : Matrix ι κ ℤ) : Type _ := (ι → ℤ) ⧸ M.heubergerColSubgroup

/-- The canonical quotient homomorphism `(ι → ℤ) →+ M.HeubergerGroup`. -/
def heubergerQuotHom (M : Matrix ι κ ℤ) : (ι → ℤ) →+ M.HeubergerGroup :=
  QuotientAddGroup.mk' M.heubergerColSubgroup

/-- Definitional unfolding of `Matrix.heubergerQuotHom`. -/
theorem heubergerQuotHom_def (M : Matrix ι κ ℤ) :
    M.heubergerQuotHom = QuotientAddGroup.mk' M.heubergerColSubgroup := by rfl

/-- The quotient homomorphism `Matrix.heubergerQuotHom` is surjective. -/
theorem heubergerQuotHom_surjective (M : Matrix ι κ ℤ) :
    Function.Surjective M.heubergerQuotHom :=
  QuotientAddGroup.mk'_surjective M.heubergerColSubgroup

/-- The kernel of `Matrix.heubergerQuotHom` is `M.heubergerColSubgroup`. -/
@[simp] theorem ker_heubergerQuotHom (M : Matrix ι κ ℤ) :
    M.heubergerQuotHom.ker = M.heubergerColSubgroup :=
  QuotientAddGroup.ker_mk' M.heubergerColSubgroup

theorem heubergerQuotHom_eq_zero_iff {M : Matrix ι κ ℤ} {v : ι → ℤ} :
    M.heubergerQuotHom v = 0 ↔ v ∈ M.heubergerColSubgroup := by
  rw [← AddMonoidHom.mem_ker, ker_heubergerQuotHom]

/-- Every column of `M` maps to `0` under `Matrix.heubergerQuotHom`. -/
@[simp] theorem heubergerQuotHom_col (M : Matrix ι κ ℤ) (j : κ) :
    M.heubergerQuotHom (fun i ↦ M i j) = 0 :=
  heubergerQuotHom_eq_zero_iff.mpr (M.col_mem_heubergerColSubgroup j)

@[simp] theorem heubergerColSubgroup_fromCols {κ₁ κ₂ : Type*} (A : Matrix ι κ₁ ℤ)
    (B : Matrix ι κ₂ ℤ) :
    (fromCols A B).heubergerColSubgroup = A.heubergerColSubgroup ⊔ B.heubergerColSubgroup := by
  have hrange : (Set.range fun j : κ₁ ⊕ κ₂ ↦ fun i : ι ↦ fromCols A B i j) =
      (Set.range fun j : κ₁ ↦ fun i : ι ↦ A i j) ∪
        (Set.range fun j : κ₂ ↦ fun i : ι ↦ B i j) := by
    ext v; simp only [Set.mem_range, Set.mem_union, Sum.exists, fromCols_apply_inl,
      fromCols_apply_inr]
  rw [heubergerColSubgroup_def, heubergerColSubgroup_def, heubergerColSubgroup_def, hrange,
    AddSubgroup.closure_union]

end BasicDefs

section GeneratorsAndSACG

variable {ι κ : Type*} [DecidableEq ι]

/-- The `i`-th Heuberger generator in `M.HeubergerGroup`, given by the quotient image of the
standard basis vector `Pi.single i 1`. -/
def heubergerGen (M : Matrix ι κ ℤ) (i : ι) : M.HeubergerGroup :=
  M.heubergerQuotHom (Pi.single i 1)

/-- Definitional unfolding of `Matrix.heubergerGen`. -/
theorem heubergerGen_def (M : Matrix ι κ ℤ) (i : ι) :
    M.heubergerGen i = M.heubergerQuotHom (Pi.single i 1) := by rfl

theorem heubergerGen_eq_zero_iff {M : Matrix ι κ ℤ} {i : ι} :
    M.heubergerGen i = 0 ↔ Pi.single i 1 ∈ M.heubergerColSubgroup := heubergerQuotHom_eq_zero_iff

/-- The standard generating set `{M.heubergerGen i | i : ι}` in `M.HeubergerGroup`. -/
def heubergerGenSet (M : Matrix ι κ ℤ) : Set M.HeubergerGroup := Set.range M.heubergerGen

/-- Definitional unfolding of `Matrix.heubergerGenSet`. -/
theorem heubergerGenSet_def (M : Matrix ι κ ℤ) :
    M.heubergerGenSet = Set.range M.heubergerGen := by rfl

@[simp] theorem mem_heubergerGenSet_iff {M : Matrix ι κ ℤ} {x : M.HeubergerGroup} :
    x ∈ M.heubergerGenSet ↔ ∃ i : ι, M.heubergerGen i = x := Iff.rfl

/-- The standardized abelian Cayley graph (SACG) associated to an integer matrix `M`. -/
def sacg (M : Matrix ι κ ℤ) : SimpleGraph M.HeubergerGroup :=
  SimpleGraph.addCayley M.heubergerGenSet

/-- Definitional unfolding of `Matrix.sacg`. -/
theorem sacg_def (M : Matrix ι κ ℤ) : M.sacg = SimpleGraph.addCayley M.heubergerGenSet := by rfl

/-- Adjacency in `M.sacg` holds if and only if two distinct cosets differ by `± M.heubergerGen i`
for some row index `i : ι`. -/
theorem sacg_adj (M : Matrix ι κ ℤ) (u v : M.HeubergerGroup) :
    M.sacg.Adj u v ↔
      u ≠ v ∧ ∃ i : ι, -u + v = M.heubergerGen i ∨ -v + u = M.heubergerGen i := by
  rw [sacg_def, SimpleGraph.addCayley_adj, mem_heubergerGenSet_iff, mem_heubergerGenSet_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i, Or.inl hi.symm⟩
    · exact ⟨i, Or.inr hi.symm⟩
  · rintro ⟨i, hi | hi⟩
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩

/-- `M` has a Heuberger loop if some coordinate generator `M.heubergerGen i` is zero in
`M.HeubergerGroup` (corresponding to a self-loop in the Cayley multigraph presentation). -/
def HasHeubergerLoop (M : Matrix ι κ ℤ) : Prop := ∃ i : ι, M.heubergerGen i = 0

/-- Definitional unfolding of `Matrix.HasHeubergerLoop`. -/
theorem hasHeubergerLoop_def (M : Matrix ι κ ℤ) :
    M.HasHeubergerLoop ↔ ∃ i : ι, M.heubergerGen i = 0 := Iff.rfl

/-- `M` has no Heuberger loop if and only if every coordinate generator `M.heubergerGen i` is
nonzero in `M.HeubergerGroup`. -/
theorem not_hasHeubergerLoop_iff (M : Matrix ι κ ℤ) :
    ¬ M.HasHeubergerLoop ↔ ∀ i : ι, M.heubergerGen i ≠ 0 := not_exists

end GeneratorsAndSACG

section ConnectedAndExtendRows

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℤ) :
    v = ∑ i : ι, v i • Pi.single i (1 : ℤ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private lemma heubergerQuotHom_eq_sum_zsmul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ ℤ) (v : ι → ℤ) :
    M.heubergerQuotHom v = ∑ i : ι, v i • M.heubergerGen i := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_zsmul M.heubergerQuotHom (v i) (Pi.single i 1)

private lemma sacg_reachable_add_left {ι κ : Type*} [DecidableEq ι] (M : Matrix ι κ ℤ)
    (a : M.HeubergerGroup) {u v : M.HeubergerGroup} (h : M.sacg.Reachable u v) :
    M.sacg.Reachable (a + u) (a + v) := by
  rcases h with ⟨p⟩
  let f : M.sacg →g M.sacg :=
    { toFun := fun x ↦ a + x
      map_rel' := fun huv ↦ by
        rw [sacg_def] at huv ⊢; exact SimpleGraph.addCayley_adj_add_iff_right.mpr huv }
  exact (p.map f).reachable

/-- For any finite row index type `ι`, the standardized abelian Cayley graph `M.sacg` is
connected. -/
theorem connected_sacg {ι κ : Type*} [Finite ι] [DecidableEq ι] (M : Matrix ι κ ℤ) :
    M.sacg.Connected := by
  cases nonempty_fintype ι
  let R : AddSubgroup M.HeubergerGroup :=
    { carrier := {x | M.sacg.Reachable 0 x}
      zero_mem' := SimpleGraph.Reachable.refl 0
      add_mem' := fun {x y} hx hy ↦ by
        have hxy := sacg_reachable_add_left M x hy; rw [add_zero] at hxy; exact hx.trans hxy
      neg_mem' := fun {x} hx ↦ by
        have hnx := sacg_reachable_add_left M (-x) hx
        rw [add_zero, neg_add_cancel] at hnx; exact hnx.symm }
  have hgen : ∀ i : ι, M.heubergerGen i ∈ R := fun i ↦ by
    by_cases h0 : M.heubergerGen i = 0
    · simp [R, h0]
    · exact (sacg_adj M 0 (M.heubergerGen i) |>.mpr ⟨Ne.symm h0, i, Or.inl (by simp)⟩).reachable
  have hall : ∀ x : M.HeubergerGroup, x ∈ R := fun x ↦ by
    obtain ⟨v, rfl⟩ := M.heubergerQuotHom_surjective x
    rw [heubergerQuotHom_eq_sum_zsmul]
    exact R.sum_mem fun i _ ↦ R.zsmul_mem (hgen i) (v i)
  refine ⟨fun u v ↦ ?_⟩
  have huv := sacg_reachable_add_left M u (hall (-u + v))
  rwa [add_zero, add_neg_cancel_left] at huv

/-- Extend an integer matrix `M : Matrix ι₁ κ ℤ` along a row embedding `e : ι₁ ↪ ι₂` by padding
rows outside `Set.range e` with zeros. -/
noncomputable def extendRows {ι₁ ι₂ κ : Type*} (e : ι₁ ↪ ι₂) (M : Matrix ι₁ κ ℤ) :
    Matrix ι₂ κ ℤ :=
  fun i₂ j ↦ Function.extend e (fun i₁ ↦ M i₁ j) 0 i₂

/-- Definitional unfolding of `Matrix.extendRows`. -/
theorem extendRows_def {ι₁ ι₂ κ : Type*} (e : ι₁ ↪ ι₂) (M : Matrix ι₁ κ ℤ) :
    extendRows e M = fun i₂ j ↦ Function.extend e (fun i₁ ↦ M i₁ j) 0 i₂ := by rfl

@[simp, grind =] theorem extendRows_apply_embedding {ι₁ ι₂ κ : Type*} (e : ι₁ ↪ ι₂)
    (M : Matrix ι₁ κ ℤ) (i₁ : ι₁) (j : κ) : extendRows e M (e i₁) j = M i₁ j :=
  e.injective.extend_apply (fun i ↦ M i j) 0 i₁

theorem extendRows_apply_of_notMem_range {ι₁ ι₂ κ : Type*} (e : ι₁ ↪ ι₂) (M : Matrix ι₁ κ ℤ)
    {i₂ : ι₂} (hi : i₂ ∉ Set.range e) (j : κ) : extendRows e M i₂ j = 0 :=
  Function.extend_apply' (fun i ↦ M i j) (0 : ι₂ → ℤ) i₂ hi

end ConnectedAndExtendRows

/-! ### 3. Realization of Abelian and Elementary-`2` Cayley Graphs -/

section Realization

/-- The evaluation homomorphism `(ι → ℤ) →+ G` sending an integer vector `v` to `∑ i, v i • g i`. -/
def zsmulEvalHom {ι G : Type*} [Fintype ι] [AddCommGroup G] (g : ι → G) : (ι → ℤ) →+ G where
  toFun v := ∑ i : ι, v i • g i
  map_zero' := by simp
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]

/-- Definitional unfolding of `Matrix.zsmulEvalHom`. -/
theorem zsmulEvalHom_def {ι G : Type*} [Fintype ι] [AddCommGroup G] (g : ι → G) :
    (zsmulEvalHom g : (ι → ℤ) → G) = fun v ↦ ∑ i : ι, v i • g i := by rfl

@[simp, grind =] theorem zsmulEvalHom_apply {ι G : Type*} [Fintype ι] [AddCommGroup G] (g : ι → G)
    (v : ι → ℤ) : zsmulEvalHom g v = ∑ i : ι, v i • g i := by rfl

/-- Evaluating `Matrix.zsmulEvalHom` on a single-entry vector `Pi.single i c` yields `c • g i`. -/
@[grind =] theorem zsmulEvalHom_single {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] (g : ι → G) (i : ι) (c : ℤ) : zsmulEvalHom g (Pi.single i c) = c • g i := by
  simp

private lemma zsmulEvalHom_surjective_of_closure_eq_top {ι G : Type*} [Fintype ι]
    [AddCommGroup G] {g : ι → G} (hg : AddSubgroup.closure (Set.range g) = ⊤) :
    Function.Surjective (zsmulEvalHom g) := by
  classical
  rw [← AddMonoidHom.range_eq_top, eq_top_iff, ← hg, AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp⟩

private noncomputable def sacgAddEquivOfKerEqAux {ι κ G : Type*} [Fintype ι]
    [AddCommGroup G] {g : ι → G} (hg : AddSubgroup.closure (Set.range g) = ⊤)
    {M : Matrix ι κ ℤ} (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) :
    M.HeubergerGroup ≃+ G :=
  (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (zsmulEvalHom g)
      (zsmulEvalHom_surjective_of_closure_eq_top hg))

/-- If `g : ι → G` generates an additive abelian group `G` and `M.heubergerColSubgroup` equals the
relation kernel `(zsmulEvalHom g).ker`, then `M.sacg` is isomorphic to
`SimpleGraph.addCayley (Set.range g)`. -/
noncomputable def sacgIsoAddCayleyOfKerEq {ι κ G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] {g : ι → G} (hg : AddSubgroup.closure (Set.range g) = ⊤)
    {M : Matrix ι κ ℤ} (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) :
    M.sacg ≃g SimpleGraph.addCayley (Set.range g) :=
  SimpleGraph.addCayleyIsoOfAddEquivImage (sacgAddEquivOfKerEqAux hg hker) <| by
    have hφ_quot : ∀ v : ι → ℤ, sacgAddEquivOfKerEqAux hg hker (M.heubergerQuotHom v) =
        zsmulEvalHom g v := fun _ ↦ rfl
    ext y; simp only [Set.mem_image, mem_heubergerGenSet_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by simp [heubergerGen_def, hφ_quot]⟩
    · rintro ⟨i, rfl⟩; exact ⟨M.heubergerGen i, ⟨i, rfl⟩, by simp [heubergerGen_def, hφ_quot]⟩

@[simp, grind =] theorem sacgIsoAddCayleyOfKerEq_apply_heubergerQuotHom {ι κ G : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G] {g : ι → G}
    (hg : AddSubgroup.closure (Set.range g) = ⊤) {M : Matrix ι κ ℤ}
    (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) (v : ι → ℤ) :
    sacgIsoAddCayleyOfKerEq hg hker (M.heubergerQuotHom v) = zsmulEvalHom g v := by rfl

@[simp, grind =] theorem sacgIsoAddCayleyOfKerEq_apply_heubergerGen {ι κ G : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G] {g : ι → G}
    (hg : AddSubgroup.closure (Set.range g) = ⊤) {M : Matrix ι κ ℤ}
    (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) (i : ι) :
    sacgIsoAddCayleyOfKerEq hg hker (M.heubergerGen i) = g i := by
  simp [heubergerGen_def]

/-- The inverse of `Matrix.sacgIsoAddCayleyOfKerEq` sends `Matrix.zsmulEvalHom g v` back to
`M.heubergerQuotHom v`. -/
@[grind =] theorem sacgIsoAddCayleyOfKerEq_symm_apply_zsmulEvalHom {ι κ G : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G] {g : ι → G}
    (hg : AddSubgroup.closure (Set.range g) = ⊤) {M : Matrix ι κ ℤ}
    (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) (v : ι → ℤ) :
    (sacgIsoAddCayleyOfKerEq hg hker).symm (zsmulEvalHom g v) = M.heubergerQuotHom v := by
  apply (sacgIsoAddCayleyOfKerEq hg hker).toEquiv.injective
  simp

/-- The inverse of `Matrix.sacgIsoAddCayleyOfKerEq` sends each generator `g i` back to
`M.heubergerGen i`. -/
theorem sacgIsoAddCayleyOfKerEq_symm_apply_gen {ι κ G : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G] {g : ι → G}
    (hg : AddSubgroup.closure (Set.range g) = ⊤) {M : Matrix ι κ ℤ}
    (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) (i : ι) :
    (sacgIsoAddCayleyOfKerEq hg hker).symm (g i) = M.heubergerGen i := by
  apply (sacgIsoAddCayleyOfKerEq hg hker).toEquiv.injective
  simp

/-- When `M.heubergerColSubgroup = (zsmulEvalHom g).ker`, `M` has a Heuberger loop if and only if
some generator `g i` equals `0`. -/
theorem hasHeubergerLoop_iff_of_ker_eq {ι κ G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] {g : ι → G} {M : Matrix ι κ ℤ}
    (hker : M.heubergerColSubgroup = (zsmulEvalHom g).ker) :
    M.HasHeubergerLoop ↔ ∃ i : ι, g i = 0 := by
  simp only [hasHeubergerLoop_def, heubergerGen_eq_zero_iff, hker, AddMonoidHom.mem_ker,
    zsmulEvalHom_single, one_smul]

private lemma two_smul_one_col {ι : Type*} [DecidableEq ι] (j : ι) :
    (fun i : ι ↦ (2 • (1 : Matrix ι ι ℤ)) i j) = Pi.single j 2 := by
  ext i; simp [Matrix.one_apply, Pi.single_apply]

private lemma fromCols_inr_two_smul_one_col {ι κ : Type*} [DecidableEq ι] (A : Matrix ι κ ℤ)
    (j : ι) : (fun i : ι ↦ fromCols A (2 • (1 : Matrix ι ι ℤ)) i (Sum.inr j)) = Pi.single j 2 := by
  ext i; rw [fromCols_apply_inr]; exact congrFun (two_smul_one_col j) i

private lemma sum_zsmul_single_two {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℤ) :
    (∑ i : ι, q i • Pi.single i (2 : ℤ)) = fun j : ι ↦ q j * 2 := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- For any finite family `g : ι → G` of `2`-torsion elements in an additive abelian group `G`,
there exists an integer matrix `A` with finitely many columns such that the column subgroup of
`fromCols A (2 • 1)` equals `(zsmulEvalHom g).ker`. -/
theorem exists_fromCols_two_smul_one_ker_eq {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] (g : ι → G) (h2 : ∀ i : ι, 2 • g i = 0) :
    ∃ (k : ℕ) (A : Matrix ι (Fin k) ℤ),
      (fromCols A (2 • (1 : Matrix ι ι ℤ))).heubergerColSubgroup = (zsmulEvalHom g).ker := by
  classical
  have h2z : ∀ i : ι, (2 : ℤ) • g i = 0 := fun i ↦ by rw [two_zsmul, ← two_nsmul]; exact h2 i
  let bVec : (ι → Bool) → (ι → ℤ) := fun u i ↦ if u i then 1 else 0
  let F : Finset (ι → Bool) := Finset.univ.filter fun u ↦ zsmulEvalHom g (bVec u) = 0
  let e : Fin F.card ≃ F := F.equivFin.symm
  let A : Matrix ι (Fin F.card) ℤ := Matrix.of fun i j ↦ bVec (e j).val i
  refine ⟨F.card, A, le_antisymm ?_ ?_⟩
  · rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j | j, rfl⟩
    · simpa [A, AddMonoidHom.mem_ker] using (Finset.mem_filter.mp (e j).property).2
    · change zsmulEvalHom g (fun i : ι ↦ fromCols A (2 • (1 : Matrix ι ι ℤ)) i (Sum.inr j)) = 0
      rw [fromCols_inr_two_smul_one_col, zsmulEvalHom_single]; exact h2z j
  · intro v hv
    rw [AddMonoidHom.mem_ker] at hv
    let u : ι → Bool := fun i ↦ decide (v i % 2 = 1)
    have hrem : ∀ i : ι, bVec u i = v i % 2 := fun i ↦ by
      rcases Int.emod_two_eq_zero_or_one (v i) with h | h <;> simp [bVec, u, h]
    have hdecomp : ∀ i : ι, v i = bVec u i + (v i / 2) * 2 := fun i ↦ by
      rw [hrem i]; linarith [Int.emod_add_mul_ediv (v i) 2]
    have huF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
      rw [← hv]; simp only [zsmulEvalHom_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [hdecomp i]
      rw [add_smul, mul_smul, h2z i, smul_zero, add_zero]⟩
    set M₀ := fromCols A (2 • (1 : Matrix ι ι ℤ))
    have hbu_mem : bVec u ∈ M₀.heubergerColSubgroup := by
      have hcol := M₀.col_mem_heubergerColSubgroup (Sum.inl (e.symm ⟨u, huF⟩))
      have heq : (fun i : ι ↦ M₀ i (Sum.inl (e.symm ⟨u, huF⟩))) = bVec u := by ext i; simp [M₀, A]
      rwa [heq] at hcol
    have h2_mem : ∀ i : ι, Pi.single i (2 : ℤ) ∈ M₀.heubergerColSubgroup := fun i ↦ by
      have hcol := M₀.col_mem_heubergerColSubgroup (Sum.inr i)
      rwa [fromCols_inr_two_smul_one_col A i] at hcol
    have hdiff_eq : v - bVec u = ∑ i : ι, (v i / 2) • Pi.single i (2 : ℤ) := by
      rw [sum_zsmul_single_two]; ext j; simp only [Pi.sub_apply]; linarith [hdecomp j]
    have hdiff_mem : v - bVec u ∈ M₀.heubergerColSubgroup := by
      rw [hdiff_eq]
      exact M₀.heubergerColSubgroup.sum_mem fun i _ ↦
        M₀.heubergerColSubgroup.zsmul_mem (h2_mem i) (v i / 2)
    have hsum_mem := M₀.heubergerColSubgroup.add_mem hbu_mem hdiff_mem
    rwa [add_sub_cancel] at hsum_mem

end Realization

/-! ### 4. Column and Row Operations Preserving SACG -/

section Isomorphisms

/-- Equality of Heuberger column subgroups induces a canonical additive group isomorphism between
the Heuberger quotient groups. -/
def sacgAddEquivOfColSubgroupEq {ι κ₁ κ₂ : Type*} {M : Matrix ι κ₁ ℤ} {M' : Matrix ι κ₂ ℤ}
    (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) :
    M.HeubergerGroup ≃+ M'.HeubergerGroup :=
  QuotientAddGroup.quotientAddEquivOfEq h

/-- Definitional unfolding of `Matrix.sacgAddEquivOfColSubgroupEq`. -/
theorem sacgAddEquivOfColSubgroupEq_def {ι κ₁ κ₂ : Type*} {M : Matrix ι κ₁ ℤ}
    {M' : Matrix ι κ₂ ℤ} (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) :
    sacgAddEquivOfColSubgroupEq h = QuotientAddGroup.quotientAddEquivOfEq h := by rfl

@[simp, grind =] theorem sacgAddEquivOfColSubgroupEq_heubergerQuotHom {ι κ₁ κ₂ : Type*}
    {M : Matrix ι κ₁ ℤ} {M' : Matrix ι κ₂ ℤ}
    (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) (v : ι → ℤ) :
    sacgAddEquivOfColSubgroupEq h (M.heubergerQuotHom v) = M'.heubergerQuotHom v := by rfl

@[simp, grind =] theorem sacgAddEquivOfColSubgroupEq_symm_heubergerQuotHom {ι κ₁ κ₂ : Type*}
    {M : Matrix ι κ₁ ℤ} {M' : Matrix ι κ₂ ℤ}
    (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) (v : ι → ℤ) :
    (sacgAddEquivOfColSubgroupEq h).symm (M'.heubergerQuotHom v) = M.heubergerQuotHom v := by rfl

/-- Equality of Heuberger column subgroups induces an isomorphism of standardized abelian Cayley
graphs. -/
def sacgIsoOfColSubgroupEq {ι κ₁ κ₂ : Type*} [DecidableEq ι] {M : Matrix ι κ₁ ℤ}
    {M' : Matrix ι κ₂ ℤ} (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) :
    M.sacg ≃g M'.sacg :=
  SimpleGraph.addCayleyIsoOfAddEquivImage (sacgAddEquivOfColSubgroupEq h) <| by
    ext x; simp only [Set.mem_image, mem_heubergerGenSet_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨M.heubergerGen i, ⟨i, rfl⟩, rfl⟩

/-- Definitional unfolding of `Matrix.sacgIsoOfColSubgroupEq`. -/
theorem sacgIsoOfColSubgroupEq_def {ι κ₁ κ₂ : Type*} [DecidableEq ι] {M : Matrix ι κ₁ ℤ}
    {M' : Matrix ι κ₂ ℤ} (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) :
    (sacgIsoOfColSubgroupEq h).toEquiv = (sacgAddEquivOfColSubgroupEq h).toEquiv := by rfl

@[simp, grind =] theorem sacgIsoOfColSubgroupEq_apply {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    {M : Matrix ι κ₁ ℤ} {M' : Matrix ι κ₂ ℤ}
    (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) (x : M.HeubergerGroup) :
    sacgIsoOfColSubgroupEq h x = sacgAddEquivOfColSubgroupEq h x := by rfl

@[simp, grind =] theorem sacgIsoOfColSubgroupEq_symm_apply {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    {M : Matrix ι κ₁ ℤ} {M' : Matrix ι κ₂ ℤ}
    (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) (y : M'.HeubergerGroup) :
    (sacgIsoOfColSubgroupEq h).symm y = (sacgAddEquivOfColSubgroupEq h).symm y := by rfl

/-- Equality of Heuberger column subgroups preserves and reflects `Matrix.HasHeubergerLoop`. -/
theorem hasHeubergerLoop_iff_of_colSubgroup_eq {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    {M : Matrix ι κ₁ ℤ} {M' : Matrix ι κ₂ ℤ}
    (h : M.heubergerColSubgroup = M'.heubergerColSubgroup) :
    M.HasHeubergerLoop ↔ M'.HasHeubergerLoop := by
  simp only [hasHeubergerLoop_def, heubergerGen_eq_zero_iff, h]

private lemma heubergerColSubgroup_mul_le {ι κ κ' : Type*} [Fintype κ]
    (M : Matrix ι κ ℤ) (B : Matrix κ κ' ℤ) :
    (M * B).heubergerColSubgroup ≤ M.heubergerColSubgroup := by
  rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩; dsimp only
  have hcol : (fun i : ι ↦ (M * B) i j) = ∑ k : κ, B k j • (fun i : ι ↦ M i k) := by
    ext i; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hcol]
  exact M.heubergerColSubgroup.sum_mem fun k _ ↦
    M.heubergerColSubgroup.zsmul_mem (M.col_mem_heubergerColSubgroup k) (B k j)

/-- Right multiplication by an invertible integer matrix in `Matrix.GeneralLinearGroup κ ℤ`
preserves the Heuberger column subgroup. -/
theorem heubergerColSubgroup_mul_generalLinearGroup {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℤ) (U : Matrix.GeneralLinearGroup κ ℤ) :
    (M * (U : Matrix κ κ ℤ)).heubergerColSubgroup = M.heubergerColSubgroup := by
  refine le_antisymm (heubergerColSubgroup_mul_le M (U : Matrix κ κ ℤ)) ?_
  have hinv : M * (U : Matrix κ κ ℤ) * (↑U⁻¹ : Matrix κ κ ℤ) = M := by
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  simpa [hinv] using heubergerColSubgroup_mul_le (M * (U : Matrix κ κ ℤ)) (↑U⁻¹ : Matrix κ κ ℤ)

/-- Right multiplication of `M` by an invertible integer matrix `U : Matrix.GeneralLinearGroup κ ℤ`
induces a graph isomorphism `(M * U).sacg ≃g M.sacg`. -/
def sacgIsoMulGL {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℤ) (U : Matrix.GeneralLinearGroup κ ℤ) :
    (M * (U : Matrix κ κ ℤ)).sacg ≃g M.sacg :=
  sacgIsoOfColSubgroupEq (heubergerColSubgroup_mul_generalLinearGroup M U)

/-- Definitional unfolding of `Matrix.sacgIsoMulGL`. -/
theorem sacgIsoMulGL_def {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι κ ℤ) (U : Matrix.GeneralLinearGroup κ ℤ) :
    sacgIsoMulGL M U = sacgIsoOfColSubgroupEq (heubergerColSubgroup_mul_generalLinearGroup M U) :=
  by rfl

@[simp, grind =] theorem sacgIsoMulGL_apply_heubergerQuotHom {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ι] (M : Matrix ι κ ℤ) (U : Matrix.GeneralLinearGroup κ ℤ)
    (v : ι → ℤ) :
    sacgIsoMulGL M U ((M * (U : Matrix κ κ ℤ)).heubergerQuotHom v) = M.heubergerQuotHom v := by rfl

@[simp, grind =] theorem sacgIsoMulGL_symm_apply_heubergerQuotHom {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ι] (M : Matrix ι κ ℤ) (U : Matrix.GeneralLinearGroup κ ℤ)
    (v : ι → ℤ) :
    (sacgIsoMulGL M U).symm (M.heubergerQuotHom v) =
      (M * (U : Matrix κ κ ℤ)).heubergerQuotHom v := by rfl

private def submatrixRowPiAddEquiv {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) : (ι₁ → ℤ) ≃+ (ι₂ → ℤ) where
  toFun v i₂ := v (σ.symm i₂)
  invFun w i₁ := w (σ i₁)
  left_inv v := by ext i₁; simp
  right_inv w := by ext i₂; simp
  map_add' _ _ := rfl

private def sacgAddEquivSubmatrixRowEquiv {ι₁ ι₂ κ : Type*} (σ : ι₁ ≃ ι₂) (M : Matrix ι₂ κ ℤ) :
    (M.submatrix σ id).HeubergerGroup ≃+ M.HeubergerGroup where
  toFun := QuotientAddGroup.map _ _ (submatrixRowPiAddEquiv σ).toAddMonoidHom <| by
    rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩; simpa [submatrixRowPiAddEquiv] using M.col_mem_heubergerColSubgroup j
  invFun := QuotientAddGroup.map _ _ (submatrixRowPiAddEquiv σ).symm.toAddMonoidHom <| by
    rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩; exact (M.submatrix σ id).col_mem_heubergerColSubgroup j
  left_inv q := QuotientAddGroup.induction_on q fun v ↦
    congrArg (M.submatrix σ id).heubergerQuotHom ((submatrixRowPiAddEquiv σ).symm_apply_apply v)
  right_inv q := QuotientAddGroup.induction_on q fun w ↦
    congrArg M.heubergerQuotHom ((submatrixRowPiAddEquiv σ).apply_symm_apply w)
  map_add' := map_add _

/-- Permuting the rows of `M` along an equivalence `σ : ι₁ ≃ ι₂` induces a graph isomorphism
`(M.submatrix σ id).sacg ≃g M.sacg`. -/
def sacgIsoSubmatrixRowEquiv {ι₁ ι₂ κ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (σ : ι₁ ≃ ι₂) (M : Matrix ι₂ κ ℤ) : (M.submatrix σ id).sacg ≃g M.sacg :=
  SimpleGraph.addCayleyIsoOfAddEquivImage (sacgAddEquivSubmatrixRowEquiv σ M) <| by
    have hsingle : ∀ i₁ : ι₁, submatrixRowPiAddEquiv σ (Pi.single i₁ 1) = Pi.single (σ i₁) 1 :=
      fun i₁ ↦ by
        ext i₂
        simp only [submatrixRowPiAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.single_apply,
          σ.symm_apply_eq]
    ext y; simp only [Set.mem_image, mem_heubergerGenSet_iff]
    constructor
    · rintro ⟨_, ⟨i₁, rfl⟩, rfl⟩
      refine ⟨σ i₁, ?_⟩
      change M.heubergerGen (σ i₁) = M.heubergerQuotHom (submatrixRowPiAddEquiv σ (Pi.single i₁ 1))
      rw [hsingle, heubergerGen_def]
    · rintro ⟨i₂, rfl⟩
      refine ⟨(M.submatrix σ id).heubergerGen (σ.symm i₂), ⟨σ.symm i₂, rfl⟩, ?_⟩
      change M.heubergerQuotHom (submatrixRowPiAddEquiv σ (Pi.single (σ.symm i₂) 1)) =
        M.heubergerGen i₂
      rw [hsingle, σ.apply_symm_apply, heubergerGen_def]

@[simp, grind =] theorem sacgIsoSubmatrixRowEquiv_apply_heubergerQuotHom {ι₁ ι₂ κ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (σ : ι₁ ≃ ι₂) (M : Matrix ι₂ κ ℤ) (v : ι₁ → ℤ) :
    sacgIsoSubmatrixRowEquiv σ M ((M.submatrix σ id).heubergerQuotHom v) =
      M.heubergerQuotHom (fun i₂ ↦ v (σ.symm i₂)) := by rfl

@[simp, grind =] theorem sacgIsoSubmatrixRowEquiv_apply_heubergerGen {ι₁ ι₂ κ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (σ : ι₁ ≃ ι₂) (M : Matrix ι₂ κ ℤ) (i₁ : ι₁) :
    sacgIsoSubmatrixRowEquiv σ M ((M.submatrix σ id).heubergerGen i₁) = M.heubergerGen (σ i₁) := by
  have hsingle : (fun i₂ : ι₂ ↦ (Pi.single i₁ (1 : ℤ) : ι₁ → ℤ) (σ.symm i₂)) =
      Pi.single (σ i₁) 1 := by
    ext i₂; simp [Pi.single_apply, σ.symm_apply_eq]
  rw [heubergerGen_def, sacgIsoSubmatrixRowEquiv_apply_heubergerQuotHom, hsingle, heubergerGen_def]

@[simp, grind =] theorem sacgIsoSubmatrixRowEquiv_symm_apply_heubergerQuotHom {ι₁ ι₂ κ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (σ : ι₁ ≃ ι₂) (M : Matrix ι₂ κ ℤ) (w : ι₂ → ℤ) :
    (sacgIsoSubmatrixRowEquiv σ M).symm (M.heubergerQuotHom w) =
      (M.submatrix σ id).heubergerQuotHom (fun i₁ ↦ w (σ i₁)) := by rfl

@[simp, grind =] theorem sacgIsoSubmatrixRowEquiv_symm_apply_heubergerGen {ι₁ ι₂ κ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (σ : ι₁ ≃ ι₂) (M : Matrix ι₂ κ ℤ) (i₂ : ι₂) :
    (sacgIsoSubmatrixRowEquiv σ M).symm (M.heubergerGen i₂) =
      (M.submatrix σ id).heubergerGen (σ.symm i₂) := by
  have hsingle : (fun i₁ : ι₁ ↦ (Pi.single i₂ (1 : ℤ) : ι₂ → ℤ) (σ i₁)) =
      Pi.single (σ.symm i₂) 1 := by
    ext i₁; simp [Pi.single_apply, σ.eq_symm_apply]
  rw [heubergerGen_def, sacgIsoSubmatrixRowEquiv_symm_apply_heubergerQuotHom, hsingle,
    heubergerGen_def]

/-- Entrywise reduction modulo `2` of an integer matrix `A`, with entries in `{0, 1}`. -/
def modTwoMatrix {ι κ : Type*} (A : Matrix ι κ ℤ) : Matrix ι κ ℤ := fun i j ↦ A i j % 2

/-- Definitional unfolding of `Matrix.modTwoMatrix`. -/
theorem modTwoMatrix_def {ι κ : Type*} (A : Matrix ι κ ℤ) :
    modTwoMatrix A = fun i j ↦ A i j % 2 := by rfl

@[simp, grind =] theorem modTwoMatrix_apply {ι κ : Type*} (A : Matrix ι κ ℤ) (i : ι) (j : κ) :
    modTwoMatrix A i j = A i j % 2 := by rfl

/-- Every entry of `Matrix.modTwoMatrix A` equals `0` or `1`. -/
theorem modTwoMatrix_apply_eq_zero_or_one {ι κ : Type*} (A : Matrix ι κ ℤ) (i : ι) (j : κ) :
    modTwoMatrix A i j = 0 ∨ modTwoMatrix A i j = 1 := Int.emod_two_eq_zero_or_one (A i j)

/-- Reducing `A` entrywise modulo `2` preserves the Heuberger column subgroup of the `2 • 1`
augmented matrix `fromCols A (2 • 1)`. -/
theorem heubergerColSubgroup_fromCols_two_smul_one_modTwoMatrix {ι κ : Type*} [Finite ι]
    [DecidableEq ι] (A : Matrix ι κ ℤ) :
    (fromCols (modTwoMatrix A) (2 • (1 : Matrix ι ι ℤ))).heubergerColSubgroup =
      (fromCols A (2 • (1 : Matrix ι ι ℤ))).heubergerColSubgroup := by
  cases nonempty_fintype ι
  set T : Matrix ι ι ℤ := 2 • (1 : Matrix ι ι ℤ)
  have hT_single : ∀ i : ι, Pi.single i (2 : ℤ) ∈ T.heubergerColSubgroup := fun i ↦ by
    have hcol := T.col_mem_heubergerColSubgroup i; rwa [two_smul_one_col i] at hcol
  have hdiff : ∀ j : κ, (fun i : ι ↦ A i j) - (fun i : ι ↦ modTwoMatrix A i j) ∈
      T.heubergerColSubgroup := fun j ↦ by
    have heq : (fun i : ι ↦ A i j) - (fun i : ι ↦ modTwoMatrix A i j) =
        ∑ i : ι, (A i j / 2) • Pi.single i (2 : ℤ) := by
      rw [sum_zsmul_single_two]; ext i; simp only [Pi.sub_apply, modTwoMatrix_apply]
      linarith [Int.emod_add_mul_ediv (A i j) 2]
    rw [heq]
    exact T.heubergerColSubgroup.sum_mem fun i _ ↦
      T.heubergerColSubgroup.zsmul_mem (hT_single i) (A i j / 2)
  rw [heubergerColSubgroup_fromCols, heubergerColSubgroup_fromCols]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩; dsimp only
    have hsub := (A.heubergerColSubgroup ⊔ T.heubergerColSubgroup).sub_mem
      (AddSubgroup.mem_sup_left (A.col_mem_heubergerColSubgroup j))
      (AddSubgroup.mem_sup_right (hdiff j))
    rwa [sub_sub_cancel] at hsub
  · rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩; dsimp only
    have hadd := ((modTwoMatrix A).heubergerColSubgroup ⊔ T.heubergerColSubgroup).add_mem
      (AddSubgroup.mem_sup_right (hdiff j))
      (AddSubgroup.mem_sup_left ((modTwoMatrix A).col_mem_heubergerColSubgroup j))
    rwa [sub_add_cancel] at hadd

/-- Entrywise modulo-`2` reduction of `A` induces a graph isomorphism
`(fromCols A (2 • 1)).sacg ≃g (fromCols (modTwoMatrix A) (2 • 1)).sacg`. -/
def sacgIsoFromColsModTwo {ι κ : Type*} [Finite ι] [DecidableEq ι] (A : Matrix ι κ ℤ) :
    (fromCols A (2 • (1 : Matrix ι ι ℤ))).sacg ≃g
      (fromCols (modTwoMatrix A) (2 • (1 : Matrix ι ι ℤ))).sacg :=
  sacgIsoOfColSubgroupEq (heubergerColSubgroup_fromCols_two_smul_one_modTwoMatrix A).symm

/-- Definitional unfolding of `Matrix.sacgIsoFromColsModTwo`. -/
theorem sacgIsoFromColsModTwo_def {ι κ : Type*} [Finite ι] [DecidableEq ι] (A : Matrix ι κ ℤ) :
    sacgIsoFromColsModTwo A =
      sacgIsoOfColSubgroupEq (heubergerColSubgroup_fromCols_two_smul_one_modTwoMatrix A).symm :=
  by rfl

@[simp, grind =] theorem sacgIsoFromColsModTwo_apply_heubergerQuotHom {ι κ : Type*} [Finite ι]
    [DecidableEq ι] (A : Matrix ι κ ℤ) (v : ι → ℤ) :
    sacgIsoFromColsModTwo A ((fromCols A (2 • (1 : Matrix ι ι ℤ))).heubergerQuotHom v) =
      (fromCols (modTwoMatrix A) (2 • (1 : Matrix ι ι ℤ))).heubergerQuotHom v := by rfl

@[simp, grind =] theorem sacgIsoFromColsModTwo_symm_apply_heubergerQuotHom {ι κ : Type*}
    [Finite ι] [DecidableEq ι] (A : Matrix ι κ ℤ) (v : ι → ℤ) :
    (sacgIsoFromColsModTwo A).symm
        ((fromCols (modTwoMatrix A) (2 • (1 : Matrix ι ι ℤ))).heubergerQuotHom v) =
      (fromCols A (2 • (1 : Matrix ι ι ℤ))).heubergerQuotHom v := by rfl

end Isomorphisms

/-! ### 5. Bipartiteness Criterion -/

section Bipartite

private lemma zmod_two_eq_add_one_of_fin_two_ne {a b : Fin 2} (hne : a ≠ b) :
    (b.val : ZMod 2) = (a.val : ZMod 2) + 1 := by
  have ha : a.val = 0 ∨ a.val = 1 := by omega
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  have hne' : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hne' (ha.trans hb.symm))
  · rw [ha, hb]; decide
  · rw [ha, hb]; decide
  · exact False.elim (hne' (ha.trans hb.symm))

/-- For a finite row index type `ι`, `M` has no Heuberger loop and `M.sacg` is bipartite if and
only if every column of `M` has even sum. -/
theorem not_hasHeubergerLoop_and_isBipartite_sacg_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ ℤ) :
    (¬ M.HasHeubergerLoop ∧ M.sacg.IsBipartite) ↔ ∀ j : κ, Even (∑ i : ι, M i j) := by
  constructor
  · rintro ⟨hloop, ⟨C⟩⟩ j
    rw [not_hasHeubergerLoop_iff] at hloop
    let f : M.HeubergerGroup → ZMod 2 := fun x ↦ (C x).val
    have hstep : ∀ (x : M.HeubergerGroup) (i : ι), f (x + M.heubergerGen i) = f x + 1 := fun x i ↦
      zmod_two_eq_add_one_of_fin_two_ne <| C.valid <| sacg_adj M x (x + M.heubergerGen i) |>.mpr
        ⟨fun heq ↦ hloop i (left_eq_add.mp heq), i, Or.inl (neg_add_cancel_left x _)⟩
    have hzsmul : ∀ (i : ι) (z : ℤ) (x : M.HeubergerGroup),
        f (x + z • M.heubergerGen i) = f x + (z : ZMod 2) := by
      intro i z
      induction z using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [add_comm (n : ℤ) 1, add_smul, one_smul, ← add_assoc, ih (x + M.heubergerGen i),
          hstep x i, Int.cast_add, Int.cast_one]; abel
      | pred n ih =>
        intro x
        have hsub : f (x - M.heubergerGen i) = f x - 1 := by
          apply eq_sub_of_add_eq
          have h := (hstep (x - M.heubergerGen i) i).symm
          rwa [sub_add_cancel] at h
        have harg : x + (-(n : ℤ) - 1) • M.heubergerGen i =
            x - M.heubergerGen i + (-(n : ℤ)) • M.heubergerGen i := by
          rw [sub_eq_add_neg (-(n : ℤ)) 1, add_comm (-(n : ℤ)) (-1), add_smul, neg_one_smul,
            ← add_assoc, ← sub_eq_add_neg x]
        rw [harg, ih (x - M.heubergerGen i), hsub, Int.cast_sub, Int.cast_one]; abel
    have hsum : ∀ (s : Finset ι) (v : ι → ℤ) (x : M.HeubergerGroup),
        f (x + ∑ i ∈ s, v i • M.heubergerGen i) = f x + ∑ i ∈ s, (v i : ZMod 2) := by
      intro s v
      induction s using Finset.cons_induction with
      | empty => intro x; simp
      | cons a s ha ih =>
        intro x
        rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc, ih (x + v a • M.heubergerGen a),
          hzsmul a (v a) x, add_assoc]
    have hcol0 : ∑ i : ι, M i j • M.heubergerGen i = 0 := by
      rw [← heubergerQuotHom_eq_sum_zsmul, heubergerQuotHom_col]
    have hzero : ((∑ i : ι, M i j : ℤ) : ZMod 2) = 0 := by
      have h := hsum Finset.univ (fun i ↦ M i j) 0
      rw [hcol0, add_zero, ← Int.cast_sum] at h
      exact left_eq_add.mp h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    simpa [even_iff_two_dvd] using hzero
  · intro hEven
    let π : (ι → ℤ) →+ ZMod 2 :=
      { toFun := fun v ↦ ∑ i : ι, (v i : ZMod 2)
        map_zero' := by simp
        map_add' := fun u v ↦ by simp [Finset.sum_add_distrib] }
    have hle : M.heubergerColSubgroup ≤ π.ker := by
      rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      change ∑ i : ι, (M i j : ZMod 2) = 0
      rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [even_iff_two_dvd] using hEven j
    let πBar : M.HeubergerGroup →+ ZMod 2 :=
      QuotientAddGroup.lift M.heubergerColSubgroup π hle
    have hπ_gen : ∀ i : ι, πBar (M.heubergerGen i) = 1 := fun i ↦ by
      change π (Pi.single i 1) = 1; simp [π, Pi.single_apply]
    refine ⟨?_, ?_⟩
    · rw [not_hasHeubergerLoop_iff]
      exact fun i hi ↦ one_ne_zero (by rw [← hπ_gen i, hi, map_zero])
    · refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨(πBar x).val, (πBar x).val_lt⟩) fun {u v} huv ↦ ?_⟩
      intro heq
      have hbar : πBar u = πBar v := ZMod.val_injective 2 (Fin.mk.inj heq)
      rw [sacg_adj] at huv
      rcases huv.2 with ⟨i, h | h⟩ <;> exact zero_ne_one (by
        have hd := (congrArg πBar h).trans (hπ_gen i)
        rwa [map_add, map_neg, hbar, neg_add_cancel] at hd)

/-- If `M` has no Heuberger loop and `ι` is finite, then `M.sacg` is bipartite if and only if every
column sum of `M` is even. -/
theorem isBipartite_sacg_iff_of_not_hasHeubergerLoop {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι κ ℤ} (hloop : ¬ M.HasHeubergerLoop) :
    M.sacg.IsBipartite ↔ ∀ j : κ, Even (∑ i : ι, M i j) := by
  simpa [hloop] using not_hasHeubergerLoop_and_isBipartite_sacg_iff M

/-- If `A' : Matrix ι κ ℤ` has entries in `{0, 1}` and `fromCols A' (2 • 1)` is loop-free and has
non-bipartite `sacg`, then some column of `A'` has an odd number of nonzero entries. -/
theorem exists_col_odd_card_support_of_not_isBipartite {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {A' : Matrix ι κ ℤ} (h01 : ∀ i j, A' i j = 0 ∨ A' i j = 1)
    (hloop : ¬ (fromCols A' (2 • (1 : Matrix ι ι ℤ))).HasHeubergerLoop)
    (hnb : ¬ (fromCols A' (2 • (1 : Matrix ι ι ℤ))).sacg.IsBipartite) :
    ∃ j : κ, Odd (Finset.univ.filter fun i : ι ↦ A' i j ≠ 0).card := by
  rw [isBipartite_sacg_iff_of_not_hasHeubergerLoop hloop] at hnb
  push Not at hnb
  obtain ⟨j | i₀, hnotEven⟩ := hnb
  · refine ⟨j, ?_⟩
    have hsum_card : ∑ i : ι, A' i j = ((Finset.univ.filter fun i : ι ↦ A' i j ≠ 0).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases h01 i j with h | h <;> simp [h]
    simp only [fromCols_apply_inl] at hnotEven
    rwa [hsum_card, Int.odd_natCast] at hnotEven
  · have htwo : ∑ i : ι, fromCols A' (2 • (1 : Matrix ι ι ℤ)) i (Sum.inr i₀) = 2 := by
      rw [show (∑ i : ι, fromCols A' (2 • (1 : Matrix ι ι ℤ)) i (Sum.inr i₀)) =
        ∑ i : ι, Pi.single i₀ (2 : ℤ) i from Finset.sum_congr rfl fun i _ ↦
          congrFun (fromCols_inr_two_smul_one_col A' i₀) i]
      simp [Pi.single_apply]
    rw [htwo] at hnotEven
    rcases hnotEven with ⟨k, hk⟩
    omega

end Bipartite

/-! ### 6. Homomorphisms and Chromatic Monotonicity -/

section Homomorphisms

/-- If `M₁.heubergerColSubgroup ≤ M₂.heubergerColSubgroup` and `M₂` has no Heuberger loop, then the
quotient projection induces a graph homomorphism `M₁.sacg →g M₂.sacg`. -/
def sacgHomOfColSubgroupLe {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    {M₁ : Matrix ι κ₁ ℤ} {M₂ : Matrix ι κ₂ ℤ}
    (hle : M₁.heubergerColSubgroup ≤ M₂.heubergerColSubgroup)
    (hloop : ¬ M₂.HasHeubergerLoop) : M₁.sacg →g M₂.sacg :=
  SimpleGraph.addCayleyHomOfAddMonoidHom
    (QuotientAddGroup.map M₁.heubergerColSubgroup M₂.heubergerColSubgroup
      (AddMonoidHom.id (ι → ℤ)) hle)
    fun _ ⟨i, hgi⟩ _ ↦ by
      subst hgi
      exact ⟨not_hasHeubergerLoop_iff M₂ |>.mp hloop i, Or.inl ⟨i, rfl⟩⟩

@[simp, grind =] theorem sacgHomOfColSubgroupLe_apply_heubergerQuotHom {ι κ₁ κ₂ : Type*}
    [DecidableEq ι] {M₁ : Matrix ι κ₁ ℤ} {M₂ : Matrix ι κ₂ ℤ}
    (hle : M₁.heubergerColSubgroup ≤ M₂.heubergerColSubgroup)
    (hloop : ¬ M₂.HasHeubergerLoop) (v : ι → ℤ) :
    sacgHomOfColSubgroupLe hle hloop (M₁.heubergerQuotHom v) = M₂.heubergerQuotHom v := by rfl

@[simp, grind =] theorem sacgHomOfColSubgroupLe_apply_heubergerGen {ι κ₁ κ₂ : Type*}
    [DecidableEq ι] {M₁ : Matrix ι κ₁ ℤ} {M₂ : Matrix ι κ₂ ℤ}
    (hle : M₁.heubergerColSubgroup ≤ M₂.heubergerColSubgroup)
    (hloop : ¬ M₂.HasHeubergerLoop) (i : ι) :
    sacgHomOfColSubgroupLe hle hloop (M₁.heubergerGen i) = M₂.heubergerGen i := by rfl

/-- Appending columns `N` on the right of `M₁` induces a graph homomorphism
`M₁.sacg →g (fromCols M₁ N).sacg` whenever `fromCols M₁ N` has no Heuberger loop. -/
def sacgHomFromColsLeft {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    (M₁ : Matrix ι κ₁ ℤ) (N : Matrix ι κ₂ ℤ)
    (hloop : ¬ (fromCols M₁ N).HasHeubergerLoop) :
    M₁.sacg →g (fromCols M₁ N).sacg :=
  sacgHomOfColSubgroupLe (by rw [heubergerColSubgroup_fromCols]; exact le_sup_left) hloop

/-- Definitional unfolding of `Matrix.sacgHomFromColsLeft`. -/
theorem sacgHomFromColsLeft_def {ι κ₁ κ₂ : Type*} [DecidableEq ι]
    (M₁ : Matrix ι κ₁ ℤ) (N : Matrix ι κ₂ ℤ)
    (hloop : ¬ (fromCols M₁ N).HasHeubergerLoop) :
    sacgHomFromColsLeft M₁ N hloop =
      sacgHomOfColSubgroupLe (by rw [heubergerColSubgroup_fromCols]; exact le_sup_left) hloop :=
  by rfl

@[simp, grind =] theorem sacgHomFromColsLeft_apply_heubergerQuotHom {ι κ₁ κ₂ : Type*}
    [DecidableEq ι] (M₁ : Matrix ι κ₁ ℤ) (N : Matrix ι κ₂ ℤ)
    (hloop : ¬ (fromCols M₁ N).HasHeubergerLoop) (v : ι → ℤ) :
    sacgHomFromColsLeft M₁ N hloop (M₁.heubergerQuotHom v) =
      (fromCols M₁ N).heubergerQuotHom v := by rfl

@[simp, grind =] theorem sacgHomFromColsLeft_apply_heubergerGen {ι κ₁ κ₂ : Type*}
    [DecidableEq ι] (M₁ : Matrix ι κ₁ ℤ) (N : Matrix ι κ₂ ℤ)
    (hloop : ¬ (fromCols M₁ N).HasHeubergerLoop) (i : ι) :
    sacgHomFromColsLeft M₁ N hloop (M₁.heubergerGen i) = (fromCols M₁ N).heubergerGen i := by rfl

private noncomputable def extendRowsPiAddMonoidHom {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) :
    (ι₁ → ℤ) →+ (ι₂ → ℤ) where
  toFun v := Function.extend e v 0
  map_zero' := by simp [Function.extend_zero]
  map_add' u v := by
    ext i₂; by_cases hi : i₂ ∈ Set.range e
    · obtain ⟨i₁, rfl⟩ := hi; simp [e.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hi]

private noncomputable def sacgAddHomExtendRows {ι₁ ι₂ κ : Type*} (e : ι₁ ↪ ι₂)
    (M₁ : Matrix ι₁ κ ℤ) : M₁.HeubergerGroup →+ (extendRows e M₁).HeubergerGroup :=
  QuotientAddGroup.map M₁.heubergerColSubgroup (extendRows e M₁).heubergerColSubgroup
    (extendRowsPiAddMonoidHom e) <| by
      rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩; exact (extendRows e M₁).col_mem_heubergerColSubgroup j

/-- Extending rows of `M₁` with zeros along an embedding `e : ι₁ ↪ ι₂` induces a graph homomorphism
`M₁.sacg →g (extendRows e M₁).sacg` whenever every image generator `(extendRows e M₁).heubergerGen
(e i₁)` is nonzero. -/
noncomputable def sacgHomExtendRows {ι₁ ι₂ κ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) (M₁ : Matrix ι₁ κ ℤ)
    (hloop : ∀ i₁ : ι₁, (extendRows e M₁).heubergerGen (e i₁) ≠ 0) :
    M₁.sacg →g (extendRows e M₁).sacg :=
  SimpleGraph.addCayleyHomOfAddMonoidHom (sacgAddHomExtendRows e M₁) fun _ ⟨i₁, hgi⟩ _ ↦ by
    subst hgi
    have hsingle : extendRowsPiAddMonoidHom e (Pi.single i₁ 1) = Pi.single (e i₁) 1 := by
      ext i₂; by_cases hi : i₂ ∈ Set.range e
      · obtain ⟨i', rfl⟩ := hi
        simp [extendRowsPiAddMonoidHom, e.injective.extend_apply, Pi.single_apply,
          e.injective.eq_iff]
      · simp [extendRowsPiAddMonoidHom, Function.extend_apply' _ _ _ hi,
          show i₂ ≠ e i₁ from fun h ↦ hi ⟨i₁, h.symm⟩]
    have hgen : sacgAddHomExtendRows e M₁ (M₁.heubergerGen i₁) =
        (extendRows e M₁).heubergerGen (e i₁) := by
      change (extendRows e M₁).heubergerQuotHom (extendRowsPiAddMonoidHom e (Pi.single i₁ 1)) = _
      rw [hsingle, heubergerGen_def]
    rw [hgen]; exact ⟨hloop i₁, Or.inl ⟨e i₁, rfl⟩⟩

@[simp, grind =] theorem sacgHomExtendRows_apply_heubergerQuotHom {ι₁ ι₂ κ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ↪ ι₂) (M₁ : Matrix ι₁ κ ℤ)
    (hloop : ∀ i₁ : ι₁, (extendRows e M₁).heubergerGen (e i₁) ≠ 0) (v : ι₁ → ℤ) :
    sacgHomExtendRows e M₁ hloop (M₁.heubergerQuotHom v) =
      (extendRows e M₁).heubergerQuotHom (Function.extend e v 0) := by rfl

@[simp, grind =] theorem sacgHomExtendRows_apply_heubergerGen {ι₁ ι₂ κ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ↪ ι₂) (M₁ : Matrix ι₁ κ ℤ)
    (hloop : ∀ i₁ : ι₁, (extendRows e M₁).heubergerGen (e i₁) ≠ 0) (i₁ : ι₁) :
    sacgHomExtendRows e M₁ hloop (M₁.heubergerGen i₁) =
      (extendRows e M₁).heubergerGen (e i₁) := by
  have hsingle : Function.extend e (Pi.single i₁ (1 : ℤ)) 0 = Pi.single (e i₁) 1 := by
    ext i₂; by_cases hi : i₂ ∈ Set.range e
    · obtain ⟨i', rfl⟩ := hi
      simp [e.injective.extend_apply, Pi.single_apply, e.injective.eq_iff]
    · simp [Function.extend_apply' _ _ _ hi, show i₂ ≠ e i₁ from fun h ↦ hi ⟨i₁, h.symm⟩]
  rw [heubergerGen_def, sacgHomExtendRows_apply_heubergerQuotHom, hsingle, heubergerGen_def]

/-- Any graph homomorphism `M₁.sacg →g M₂.sacg` pulls colorings back, yielding
`M₁.sacg.chromaticNumber ≤ M₂.sacg.chromaticNumber`. -/
theorem chromaticNumber_sacg_le_of_hom {ι₁ κ₁ ι₂ κ₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ κ₁ ℤ} {M₂ : Matrix ι₂ κ₂ ℤ} (f : M₁.sacg →g M₂.sacg) :
    M₁.sacg.chromaticNumber ≤ M₂.sacg.chromaticNumber := SimpleGraph.chromaticNumber_mono_of_hom f

end Homomorphisms

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness: the `2 × (1 + 2)` matrix `(1_2 | 2 I_2)` has no Heuberger loop and
its standardized abelian Cayley graph is bipartite. -/
theorem not_hasHeubergerLoop_and_isBipartite_fromCols_ones_fin_two :
    ¬ (fromCols (Matrix.of fun (_ : Fin 2) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ))).HasHeubergerLoop ∧
      (fromCols (Matrix.of fun (_ : Fin 2) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 2) (Fin 2) ℤ))).sacg.IsBipartite := by
  rw [not_hasHeubergerLoop_and_isBipartite_sacg_iff]
  rintro (u | j)
  · cases u; exact ⟨1, by decide⟩
  · fin_cases j <;> exact ⟨1, by decide⟩

/-- Concrete non-bipartite witness: the `3 × (1 + 3)` matrix `(1_3 | 2 I_3)` has no Heuberger loop,
odd first-column sum `3`, and a non-bipartite standardized abelian Cayley graph. -/
theorem not_hasHeubergerLoop_and_not_isBipartite_fromCols_ones_fin_three :
    ¬ (fromCols (Matrix.of fun (_ : Fin 3) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 3) (Fin 3) ℤ))).HasHeubergerLoop ∧
      Odd (∑ i : Fin 3, (fromCols (Matrix.of fun (_ : Fin 3) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 3) (Fin 3) ℤ))) i (Sum.inl ())) ∧
      ¬ (fromCols (Matrix.of fun (_ : Fin 3) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 3) (Fin 3) ℤ))).sacg.IsBipartite := by
  set M₃ := fromCols (Matrix.of fun (_ : Fin 3) (_ : Unit) ↦ (1 : ℤ))
    (2 • (1 : Matrix (Fin 3) (Fin 3) ℤ))
  have hloop : ¬ M₃.HasHeubergerLoop := by
    rintro ⟨i₀, hi₀⟩
    rw [heubergerGen_eq_zero_iff] at hi₀
    let ψ : (Fin 3 → ℤ) →+ ZMod 2 :=
      { toFun := fun v ↦ (v i₀ : ZMod 2) + (v (i₀ + 1) : ZMod 2)
        map_zero' := by simp
        map_add' := fun u v ↦ by simp only [Pi.add_apply, Int.cast_add]; abel }
    have hle : M₃.heubergerColSubgroup ≤ ψ.ker := by
      rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
      rintro _ ⟨u | j, rfl⟩
      · cases u; change ((1 : ℤ) : ZMod 2) + ((1 : ℤ) : ZMod 2) = 0; decide
      · change ψ (fun i : Fin 3 ↦ M₃ i (Sum.inr j)) = 0
        rw [fromCols_inr_two_smul_one_col]; simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Pi.single_apply]
        split_ifs <;> decide
    have hmem : ψ (Pi.single i₀ 1) = 0 := AddMonoidHom.mem_ker.mp (hle hi₀)
    have hne : i₀ + 1 ≠ i₀ := by fin_cases i₀ <;> decide
    have hval : ψ (Pi.single i₀ 1) = 1 := by simp [ψ, hne]
    exact one_ne_zero (hval.symm.trans hmem)
  have hodd : Odd (∑ i : Fin 3, M₃ i (Sum.inl ())) := ⟨1, by decide⟩
  refine ⟨hloop, hodd, ?_⟩
  rw [isBipartite_sacg_iff_of_not_hasHeubergerLoop hloop]
  exact fun heven ↦ (Int.not_even_iff_odd.mpr hodd) (heven (Sum.inl ()))

/-- Sharpness witness for `Matrix.isBipartite_sacg_iff_of_not_hasHeubergerLoop`: the `1 × (1 + 1)`
matrix `(1_1 | 2 I_1)` has a Heuberger loop and odd first-column sum `1`, yet its standardized
simple graph equals `⊥` and is therefore bipartite. -/
theorem hasHeubergerLoop_and_isBipartite_fromCols_ones_fin_one :
    (fromCols (Matrix.of fun (_ : Fin 1) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 1) (Fin 1) ℤ))).HasHeubergerLoop ∧
      Odd (∑ i : Fin 1, (fromCols (Matrix.of fun (_ : Fin 1) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 1) (Fin 1) ℤ))) i (Sum.inl ())) ∧
      (fromCols (Matrix.of fun (_ : Fin 1) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 1) (Fin 1) ℤ))).sacg = ⊥ ∧
      (fromCols (Matrix.of fun (_ : Fin 1) (_ : Unit) ↦ (1 : ℤ))
        (2 • (1 : Matrix (Fin 1) (Fin 1) ℤ))).sacg.IsBipartite := by
  let M₁ := fromCols (Matrix.of fun (_ : Fin 1) (_ : Unit) ↦ (1 : ℤ))
    (2 • (1 : Matrix (Fin 1) (Fin 1) ℤ))
  have hgen0 : M₁.heubergerGen 0 = 0 := by
    have hsingle : Pi.single (0 : Fin 1) (1 : ℤ) = fun i : Fin 1 ↦ M₁ i (Sum.inl ()) := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [heubergerGen_def, hsingle, heubergerQuotHom_col]
  have hset : M₁.heubergerGenSet = {0} := by
    ext x; simp only [mem_heubergerGenSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Fin.eq_zero i, hgen0], fun hx ↦ ⟨0, hx ▸ hgen0⟩⟩
  have hbot : M₁.sacg = ⊥ := by rw [sacg_def, hset, SimpleGraph.addCayley_singleton_zero]
  exact ⟨⟨0, hgen0⟩, ⟨0, by decide⟩, hbot, hbot ▸ SimpleGraph.IsBipartite.bot _⟩

end Witnesses
end Matrix
