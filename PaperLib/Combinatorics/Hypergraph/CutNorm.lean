module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Hypergraph.HomDensity

/-!
# Symmetric Tuple Hypergraphs, Cut Norms, Squashed Octahedra, and Octahedral Norms

This module develops symmetric `k`-uniform tuple hypergraphs, weighted and unweighted homomorphism
densities, `d`-cut norms and `d`-discrepancy, squashed octahedra and `d`-deviation, and the
octahedral generalized inner product and norm (including the Gowers–Cauchy–Schwarz inequality and
the `(k - 1)`-cut-to-octahedral norm bound).

## Main declarations

- `Hypergraph.IsSymmetricTupleFun`, `Hypergraph.SymUniform`: coordinate-permutation-invariant tuple
  functions and symmetric `k`-uniform tuple hypergraphs (`edgeCount`, `edgeDensity`, `indicator`),
  together with `TauCeti.UniformHypergraph.toSymUniform`.
- `Hypergraph.evalOnFinset`, `Hypergraph.weightedHomDensity`, `Hypergraph.SymUniform.homDensity`:
  symmetric-tuple evaluation on `k`-element finsets, weighted homomorphism densities, vertex
  relabelling invariance, and comparison with `TauCeti.UniformHypergraph.injHomCount`.
- `Hypergraph.cutNorm`, `Hypergraph.SymUniform.discrepancy`,
  `Hypergraph.SymUniform.IsQuasirandomOfOrder`: the `d`-cut norm, multilinear `[0, 1]`-rounding and
  `[-1, 1]`-decomposition bounds, order monotonicity, and `d`-discrepancy.
- `Hypergraph.octTuple`, `Hypergraph.octInner`, `Hypergraph.octDiag`, `Hypergraph.octNorm`,
  `Hypergraph.abs_octInner_le_prod_octNorm`, `Hypergraph.cutNorm_pred_le_octNorm`: octahedral
  generalized inner product, Gowers–Cauchy–Schwarz inequality, norm axioms, and cut-to-octahedral
  norm bound.
- `TauCeti.UniformHypergraph.squashedOctEdge`, `TauCeti.UniformHypergraph.squashedOctahedron`,
  `Hypergraph.SymUniform.deviation`: the squashed octahedron hypergraph with `2 ^ d` edges and its
  homomorphism-density identity for `d`-deviation.

## References

* Davi Castro-Silva, *Quasirandom additive sets and Cayley hypergraphs*, arXiv:2305.03012 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace Hypergraph

/-! ### Section 1: Symmetric tuple functions and symmetric `k`-uniform tuple hypergraphs -/

section SymmetricTupleFun
variable {k : ℕ} {V α : Type*}

/-- A `k`-tuple function `w : (Fin k → V) → α` is symmetric if it is invariant under all coordinate
permutations `σ : Equiv.Perm (Fin k)`. -/
def IsSymmetricTupleFun (w : (Fin k → V) → α) : Prop :=
  ∀ (x : Fin k → V) (σ : Equiv.Perm (Fin k)), w (x ∘ σ) = w x

lemma isSymmetricTupleFun_def (w : (Fin k → V) → α) :
    IsSymmetricTupleFun w ↔ ∀ (x : Fin k → V) (σ : Equiv.Perm (Fin k)), w (x ∘ σ) = w x := by rfl

/-- Characterization of `IsSymmetricTupleFun` by coordinate-permutation invariance. -/
@[grind =] theorem isSymmetricTupleFun_iff (w : (Fin k → V) → α) :
    IsSymmetricTupleFun w ↔ ∀ (x : Fin k → V) (σ : Equiv.Perm (Fin k)), w (x ∘ σ) = w x := by rfl

/-- Applying a coordinate permutation preserves a symmetric `k`-tuple function. -/
theorem IsSymmetricTupleFun.comp_perm {w : (Fin k → V) → α} (hw : IsSymmetricTupleFun w)
    (x : Fin k → V) (σ : Equiv.Perm (Fin k)) : w (x ∘ σ) = w x := hw x σ

/-- Every constant `k`-tuple function is symmetric. -/
@[simp] theorem isSymmetricTupleFun_const (c : α) : IsSymmetricTupleFun (fun _ : Fin k → V ↦ c) :=
  fun _ _ ↦ rfl

/-- The zero `k`-tuple function is symmetric. -/
@[simp] theorem isSymmetricTupleFun_zero [Zero α] : IsSymmetricTupleFun (0 : (Fin k → V) → α) :=
  fun _ _ ↦ rfl

/-- Pointwise negation preserves `IsSymmetricTupleFun`. -/
theorem IsSymmetricTupleFun.neg [Neg α] {w : (Fin k → V) → α} (hw : IsSymmetricTupleFun w) :
    IsSymmetricTupleFun (-w) := fun x σ ↦ congrArg Neg.neg (hw x σ)

/-- Pointwise addition preserves `IsSymmetricTupleFun`. -/
theorem IsSymmetricTupleFun.add [Add α] {w₁ w₂ : (Fin k → V) → α} (hw₁ : IsSymmetricTupleFun w₁)
    (hw₂ : IsSymmetricTupleFun w₂) : IsSymmetricTupleFun (w₁ + w₂) :=
  fun x σ ↦ congrArg₂ (· + ·) (hw₁ x σ) (hw₂ x σ)

/-- Pointwise subtraction preserves `IsSymmetricTupleFun`. -/
theorem IsSymmetricTupleFun.sub [Sub α] {w₁ w₂ : (Fin k → V) → α} (hw₁ : IsSymmetricTupleFun w₁)
    (hw₂ : IsSymmetricTupleFun w₂) : IsSymmetricTupleFun (w₁ - w₂) :=
  fun x σ ↦ congrArg₂ (· - ·) (hw₁ x σ) (hw₂ x σ)

/-- Subtracting a constant from a symmetric `k`-tuple function yields a symmetric function. -/
theorem IsSymmetricTupleFun.sub_const [Sub α] {w : (Fin k → V) → α} (hw : IsSymmetricTupleFun w)
    (c : α) : IsSymmetricTupleFun (fun x ↦ w x - c) := hw.sub (isSymmetricTupleFun_const c)

/-- Pointwise scalar multiplication preserves `IsSymmetricTupleFun`. -/
theorem IsSymmetricTupleFun.smul {R : Type*} [SMul R α] (c : R) {w : (Fin k → V) → α}
    (hw : IsSymmetricTupleFun w) : IsSymmetricTupleFun (c • w) :=
  fun x σ ↦ congrArg (c • ·) (hw x σ)
end SymmetricTupleFun

/-- A symmetric `k`-uniform tuple hypergraph (`k`-graph with loops) on `V`: a subset of `Fin k → V`
invariant under all coordinate permutations in `Equiv.Perm (Fin k)`. -/
@[ext] structure SymUniform (k : ℕ) (V : Type*) where
  /-- The set of directed `k`-tuples forming hyperedges (allowing repeated coordinates). -/
  edgeSet : Set (Fin k → V)
  /-- Coordinate-permutation invariance of `edgeSet`. -/
  isSymm' : ∀ ⦃x : Fin k → V⦄, x ∈ edgeSet → ∀ σ : Equiv.Perm (Fin k), (x ∘ σ) ∈ edgeSet

namespace SymUniform
section Basic
variable {k : ℕ} {V : Type*}

/-- Membership in `H.edgeSet` is preserved under coordinate permutations. -/
theorem isSymm (H : SymUniform k V) {x : Fin k → V} (hx : x ∈ H.edgeSet)
    (σ : Equiv.Perm (Fin k)) : (x ∘ σ) ∈ H.edgeSet := H.isSymm' hx σ

@[simp, grind =] theorem mem_comp_perm_iff (H : SymUniform k V) (x : Fin k → V)
    (σ : Equiv.Perm (Fin k)) : x ∘ σ ∈ H.edgeSet ↔ x ∈ H.edgeSet := by
  refine ⟨fun h ↦ ?_, fun h ↦ H.isSymm h σ⟩
  have h' := H.isSymm h σ.symm; have heq : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
  rwa [heq] at h'

/-- The empty symmetric `k`-uniform tuple hypergraph on `V`. -/
def empty (k : ℕ) (V : Type*) : SymUniform k V := ⟨∅, fun _ hx _ ↦ hx.elim⟩

lemma empty_def (k : ℕ) (V : Type*) : empty k V = ⟨∅, fun _ hx _ ↦ hx.elim⟩ := by rfl

@[simp, grind =] theorem edgeSet_empty : (empty k V).edgeSet = ∅ := by rfl

/-- The complete symmetric `k`-uniform tuple hypergraph on `V`, containing every `k`-tuple. -/
def complete (k : ℕ) (V : Type*) : SymUniform k V := ⟨Set.univ, fun _ _ _ ↦ trivial⟩

lemma complete_def (k : ℕ) (V : Type*) : complete k V = ⟨Set.univ, fun _ _ _ ↦ trivial⟩ := by rfl

@[simp, grind =] theorem edgeSet_complete : (complete k V).edgeSet = Set.univ := by rfl

/-- The `{0, 1}`-valued edge indicator of a symmetric `k`-uniform tuple hypergraph `H`. -/
noncomputable def indicator (H : SymUniform k V) : (Fin k → V) → ℝ := by
  classical exact fun x ↦ if x ∈ H.edgeSet then 1 else 0

lemma indicator_def (H : SymUniform k V) (x : Fin k → V) :
    H.indicator x = (by classical exact if x ∈ H.edgeSet then 1 else 0) := by rfl

@[simp, grind =] theorem indicator_of_mem {H : SymUniform k V} {x : Fin k → V}
    (hx : x ∈ H.edgeSet) : H.indicator x = 1 := by classical simp [indicator_def, hx]

@[simp, grind =] theorem indicator_of_notMem {H : SymUniform k V} {x : Fin k → V}
    (hx : x ∉ H.edgeSet) : H.indicator x = 0 := by classical simp [indicator_def, hx]

/-- The edge indicator of the empty symmetric `k`-uniform tuple hypergraph is identically `0`. -/
theorem indicator_empty (x : Fin k → V) : (empty k V).indicator x = 0 :=
  indicator_of_notMem (by simp)

/-- The edge indicator of the complete symmetric `k`-uniform tuple hypergraph is identically `1`. -/
theorem indicator_complete (x : Fin k → V) : (complete k V).indicator x = 1 :=
  indicator_of_mem (by simp)

/-- The edge indicator of `H` is nonnegative. -/
theorem indicator_nonneg (H : SymUniform k V) (x : Fin k → V) : 0 ≤ H.indicator x := by
  classical
  rw [indicator_def]; split_ifs <;> norm_num

/-- The edge indicator of `H` is at most `1`. -/
theorem indicator_le_one (H : SymUniform k V) (x : Fin k → V) : H.indicator x ≤ 1 := by
  classical
  rw [indicator_def]; split_ifs <;> norm_num

/-- The edge indicator of `H` takes values in `[0, 1]`. -/
theorem indicator_mem_Icc (H : SymUniform k V) (x : Fin k → V) : H.indicator x ∈ Set.Icc 0 1 :=
  ⟨H.indicator_nonneg x, H.indicator_le_one x⟩

/-- The edge indicator of a symmetric `k`-uniform tuple hypergraph is a symmetric tuple function. -/
theorem isSymmetricTupleFun_indicator (H : SymUniform k V) : IsSymmetricTupleFun H.indicator := by
  intro x σ; by_cases hx : x ∈ H.edgeSet
  · rw [indicator_of_mem hx, indicator_of_mem ((H.mem_comp_perm_iff x σ).mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt (H.mem_comp_perm_iff x σ).mp hx)]

/-- Shifting a `{0, 1}`-valued indicator by `δ ∈ [0, 1]` stays within `[-1, 1]`. -/
theorem abs_indicator_sub_le_one (H : SymUniform k V) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (x : Fin k → V) : |H.indicator x - δ| ≤ 1 :=
  abs_le.mpr ⟨by linarith [H.indicator_nonneg x, hδ.2], by linarith [H.indicator_le_one x, hδ.1]⟩

/-- The directed-tuple edge count `|E(H)|` of a symmetric `k`-uniform tuple hypergraph. -/
noncomputable def edgeCount (H : SymUniform k V) : ℕ := Nat.card H.edgeSet

lemma edgeCount_def (H : SymUniform k V) : H.edgeCount = Nat.card H.edgeSet := by rfl

@[simp] theorem edgeCount_empty : (empty k V).edgeCount = 0 := by simp [edgeCount_def]
end Basic

section Finite
variable {k : ℕ} {V : Type*} [Fintype V]

/-- The vertex count `|V|` of a symmetric `k`-uniform tuple hypergraph on a finite type `V`. -/
def vertexCount : SymUniform k V → ℕ := fun _ ↦ Fintype.card V

lemma vertexCount_def (H : SymUniform k V) : H.vertexCount = Fintype.card V := by rfl

@[simp, grind =] theorem vertexCount_eq_card (H : SymUniform k V) :
    H.vertexCount = Fintype.card V := by rfl

@[simp] theorem edgeCount_complete : (complete k V).edgeCount = Fintype.card V ^ k := by
  simp [edgeCount_def, Nat.card_eq_fintype_card]

/-- A symmetric `k`-uniform tuple hypergraph on `V` has at most `|V| ^ k` tuple edges. -/
theorem edgeCount_le (H : SymUniform k V) : H.edgeCount ≤ Fintype.card V ^ k := by
  classical
  rw [edgeCount_def, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  exact (card_filter_le univ _).trans_eq (by simp)

/-- The tuple edge density `e(H) / |V| ^ k` of `H` on a finite vertex type `V`. -/
noncomputable def edgeDensity (H : SymUniform k V) : ℝ :=
  (H.edgeCount : ℝ) / ((Fintype.card V : ℝ) ^ k)

lemma edgeDensity_def (H : SymUniform k V) :
    H.edgeDensity = (H.edgeCount : ℝ) / ((Fintype.card V : ℝ) ^ k) := by rfl

@[simp] theorem edgeDensity_empty : (empty k V).edgeDensity = 0 := by simp [edgeDensity_def]

@[simp] theorem edgeDensity_complete [Nonempty V] : (complete k V).edgeDensity = 1 := by
  rw [edgeDensity_def, edgeCount_complete, Nat.cast_pow]
  exact div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- The tuple edge density equals the uniform expectation of `H.indicator` over `Fin k → V`. -/
theorem edgeDensity_eq_expect_indicator (H : SymUniform k V) :
    H.edgeDensity = 𝔼 x : Fin k → V, H.indicator x := by
  classical
  rw [Fintype.expect_eq_sum_div_card, edgeDensity_def, edgeCount_def]
  have hsum : (∑ x : Fin k → V, H.indicator x) = (Nat.card H.edgeSet : ℝ) := by
    simp_rw [indicator_def]; rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  rw [hsum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- The tuple edge density is nonnegative. -/
theorem edgeDensity_nonneg (H : SymUniform k V) : 0 ≤ H.edgeDensity := by
  rw [edgeDensity_def]; positivity

/-- The tuple edge density is at most `1`. -/
theorem edgeDensity_le_one (H : SymUniform k V) : H.edgeDensity ≤ 1 := by
  rw [edgeDensity_def]; exact div_le_one_of_le₀ (by exact_mod_cast H.edgeCount_le) (by positivity)

/-- The tuple edge density lies in `[0, 1]`. -/
theorem edgeDensity_mem_Icc (H : SymUniform k V) : H.edgeDensity ∈ Set.Icc 0 1 :=
  ⟨H.edgeDensity_nonneg, H.edgeDensity_le_one⟩

/-- On a nonempty finite vertex type, `H.indicator - H.edgeDensity` has expectation `0`. -/
@[simp] theorem expect_indicator_sub_edgeDensity [Nonempty V] (H : SymUniform k V) :
    (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity)) = 0 := by
  rw [Finset.expect_sub_distrib, ← H.edgeDensity_eq_expect_indicator, Fintype.expect_const,
    sub_self]

/-- The centered edge indicator of `H` is a symmetric tuple function. -/
theorem isSymmetricTupleFun_indicator_sub_edgeDensity (H : SymUniform k V) :
    IsSymmetricTupleFun (fun x ↦ H.indicator x - H.edgeDensity) :=
  H.isSymmetricTupleFun_indicator.sub_const H.edgeDensity

/-- The centered edge indicator of `H` has absolute value at most `1` pointwise. -/
theorem abs_indicator_sub_edgeDensity_le_one (H : SymUniform k V) (x : Fin k → V) :
    |H.indicator x - H.edgeDensity| ≤ 1 := H.abs_indicator_sub_le_one H.edgeDensity_mem_Icc x
end Finite
end SymUniform
end Hypergraph

namespace TauCeti.UniformHypergraph
section ToSymUniform
variable {k : ℕ} {V : Type*}

/-- Canonical embedding of `H : TauCeti.UniformHypergraph k V` as the symmetric `k`-uniform tuple
hypergraph of injective `k`-tuples whose underlying `k`-set lies in `H.edges`. -/
def toSymUniform (H : UniformHypergraph k V) : Hypergraph.SymUniform k V where
  edgeSet := {x : Fin k → V | Function.Injective x ∧
    by classical exact Finset.univ.image x ∈ H.edges}
  isSymm' x hx σ := by
    classical
    refine ⟨hx.1.comp σ.injective, ?_⟩
    have himg : Finset.univ.image (x ∘ σ) = Finset.univ.image x := by
      ext v; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
    rw [himg]; exact hx.2

lemma toSymUniform_def (H : UniformHypergraph k V) :
    H.toSymUniform.edgeSet = {x : Fin k → V | Function.Injective x ∧
      by classical exact Finset.univ.image x ∈ H.edges} := by rfl

@[simp, grind =] theorem mem_edgeSet_toSymUniform_iff [DecidableEq V] {H : UniformHypergraph k V}
    {x : Fin k → V} :
    x ∈ H.toSymUniform.edgeSet ↔ Function.Injective x ∧ Finset.univ.image x ∈ H.edges := by
  rw [toSymUniform_def, Set.mem_ofPred_eq]; convert Iff.rfl

/-- A `k`-tuple `x` lies in `H.toSymUniform.edgeSet` iff `Finset.univ.image x ∈ H.edges`. -/
theorem mem_edgeSet_toSymUniform_iff_image_mem [DecidableEq V] {H : UniformHypergraph k V}
    {x : Fin k → V} : x ∈ H.toSymUniform.edgeSet ↔ Finset.univ.image x ∈ H.edges := by
  rw [mem_edgeSet_toSymUniform_iff]; refine ⟨And.right, fun hmem ↦ ⟨?_, hmem⟩⟩
  have hcard : #(Finset.univ.image x) = #(Finset.univ : Finset (Fin k)) := by
    rw [H.edge_card _ hmem, card_univ, Fintype.card_fin]
  have hinjOn : Set.InjOn x (Finset.univ : Finset (Fin k)) := Finset.card_image_iff.mp hcard
  rwa [Finset.coe_univ, Set.injOn_univ] at hinjOn

/-- Each unordered `k`-edge of `H` contributes `k!` ordered injective tuples to `H.toSymUniform`. -/
theorem edgeCount_toSymUniform [Finite V] (H : UniformHypergraph k V) :
    H.toSymUniform.edgeCount = k.factorial * #H.edges := by
  classical
  cases nonempty_fintype V
  rw [Hypergraph.SymUniform.edgeCount_def,
    ← injHomCount_complete_left_of_card_eq (r := k) (U := Fin k) (Fintype.card_fin k),
    injHomCount_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hcomplete (f : Fin k ↪ V) :
      (complete k (Fin k)).IsHom H f ↔ Finset.univ.image f ∈ H.edges := by
    rw [isHom_iff]; refine ⟨fun h ↦ h Finset.univ (by simp), fun h e he ↦ ?_⟩
    have he' : e = Finset.univ := by
      rw [← card_eq_iff_eq_univ, Fintype.card_fin]; exact mem_edges_complete.mp he
    rwa [he']
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨⟨x.val, (mem_edgeSet_toSymUniform_iff.mp x.property).1⟩,
        (hcomplete _).mpr (mem_edgeSet_toSymUniform_iff.mp x.property).2⟩
      invFun := fun f ↦
        ⟨f.val, mem_edgeSet_toSymUniform_iff.mpr ⟨f.val.injective, (hcomplete f.val).mp f.property⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
end ToSymUniform
end TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### Section 2: Weighted and unweighted homomorphism densities -/

section HomDensity
variable {k : ℕ} {U U' V : Type*}

/-- Evaluates a `k`-tuple weight `w : (Fin k → V) → ℝ` on the restriction of `ϕ : U → V` to `e`. -/
noncomputable def evalOnFinset (w : (Fin k → V) → ℝ) (e : Finset U) (ϕ : U → V) : ℝ := by
  classical exact if h : Nonempty (Fin k ≃ ↥e) then w (fun i ↦ ϕ (h.some i)) else 0

lemma evalOnFinset_def (w : (Fin k → V) → ℝ) (e : Finset U) (ϕ : U → V) :
    evalOnFinset w e ϕ = (by
      classical exact if h : Nonempty (Fin k ≃ ↥e) then w (fun i ↦ ϕ (h.some i)) else 0) := by rfl

/-- For symmetric `w`, `evalOnFinset w e ϕ` agrees with `w (ϕ ∘ α)` for every `α : Fin k ≃ ↥e`. -/
theorem evalOnFinset_eq_of_equiv {w : (Fin k → V) → ℝ} (hw : IsSymmetricTupleFun w)
    {e : Finset U} (α : Fin k ≃ ↥e) (ϕ : U → V) : evalOnFinset w e ϕ = w (fun i ↦ ϕ (α i)) := by
  classical
  have hne : Nonempty (Fin k ≃ ↥e) := ⟨α⟩
  rw [evalOnFinset_def]; simp only [hne, ↓reduceDIte]
  have hcomp : (fun i ↦ ϕ (hne.some i)) ∘ (α.trans hne.some.symm) = fun i ↦ ϕ (α i) := by
    funext i; simp
  rw [← hcomp, hw.comp_perm]

private lemma nonempty_equiv_of_card_eq {e : Finset U} (he : #e = k) : Nonempty (Fin k ≃ ↥e) :=
  ⟨(Fintype.equivFinOfCardEq (by simp [he])).symm⟩

/-- Evaluating a constant tuple function on a `k`-element finset returns that constant. -/
theorem evalOnFinset_const_of_card_eq {e : Finset U} (he : #e = k) (c : ℝ) (ϕ : U → V) :
    evalOnFinset (fun _ : Fin k → V ↦ c) e ϕ = c := by
  obtain ⟨α⟩ := nonempty_equiv_of_card_eq he
  exact evalOnFinset_eq_of_equiv (isSymmetricTupleFun_const c) α ϕ

/-- On `#e = k`, `evalOnFinset G.toSymUniform.indicator e ϕ` indicates `e.image ϕ ∈ G.edges`. -/
theorem evalOnFinset_indicator_toSymUniform [DecidableEq V] {G : TauCeti.UniformHypergraph k V}
    {e : Finset U} (he : #e = k) (ϕ : U → V) :
    evalOnFinset G.toSymUniform.indicator e ϕ = if e.image ϕ ∈ G.edges then 1 else 0 := by
  obtain ⟨α⟩ := nonempty_equiv_of_card_eq he
  rw [evalOnFinset_eq_of_equiv G.toSymUniform.isSymmetricTupleFun_indicator α ϕ]
  have himg : Finset.univ.image (fun i : Fin k ↦ ϕ (α i)) = e.image ϕ := by
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(α i).val, (α i).property, hi⟩,
      fun ⟨u, hu, hvu⟩ ↦ ⟨α.symm ⟨u, hu⟩, by simpa using hvu⟩⟩
  by_cases hmem : e.image ϕ ∈ G.edges <;> simp only [hmem, ↓reduceIte]
  · exact SymUniform.indicator_of_mem
      (TauCeti.UniformHypergraph.mem_edgeSet_toSymUniform_iff_image_mem.mpr (himg.symm ▸ hmem))
  · exact SymUniform.indicator_of_notMem fun hx ↦ hmem
      (himg ▸ TauCeti.UniformHypergraph.mem_edgeSet_toSymUniform_iff_image_mem.mp hx)

/-- The weighted homomorphism density `t(F, w) = 𝔼 ϕ : U → V, ∏ e ∈ F.edges, w(ϕ|_e)`. -/
noncomputable def weightedHomDensity [Fintype U] [Fintype V]
    (F : TauCeti.UniformHypergraph k U) (w : (Fin k → V) → ℝ) : ℝ := by
  classical exact 𝔼 ϕ : U → V, ∏ e ∈ F.edges, evalOnFinset w e ϕ

lemma weightedHomDensity_def [Fintype U] [Fintype V]
    (F : TauCeti.UniformHypergraph k U) (w : (Fin k → V) → ℝ) :
    weightedHomDensity F w =
      (by classical exact 𝔼 ϕ : U → V, ∏ e ∈ F.edges, evalOnFinset w e ϕ) := by rfl

/-- Explicit expectation formula for `weightedHomDensity` when `[DecidableEq U]` is in scope. -/
theorem weightedHomDensity_eq_expect [Fintype U] [DecidableEq U] [Fintype V]
    (F : TauCeti.UniformHypergraph k U) (w : (Fin k → V) → ℝ) :
    weightedHomDensity F w = 𝔼 ϕ : U → V, ∏ e ∈ F.edges, evalOnFinset w e ϕ := by
  rw [weightedHomDensity_def]; congr!

@[simp] theorem weightedHomDensity_empty [Fintype U] [Fintype V] [Nonempty V]
    (w : (Fin k → V) → ℝ) : weightedHomDensity (TauCeti.UniformHypergraph.empty k U) w = 1 := by
  classical
  rw [weightedHomDensity_eq_expect, TauCeti.UniformHypergraph.edges_empty]
  simp only [Finset.prod_empty]; exact Fintype.expect_one

@[simp] theorem weightedHomDensity_const [Fintype U] [Fintype V] [Nonempty V]
    (F : TauCeti.UniformHypergraph k U) (c : ℝ) :
    weightedHomDensity F (fun _ : Fin k → V ↦ c) = c ^ #F.edges := by
  classical
  rw [weightedHomDensity_eq_expect]
  have hprod (ϕ : U → V) :
      (∏ e ∈ F.edges, evalOnFinset (fun _ : Fin k → V ↦ c) e ϕ) = c ^ #F.edges := by
    rw [Finset.prod_congr rfl fun e he ↦ evalOnFinset_const_of_card_eq (F.edge_card e he) c ϕ,
      Finset.prod_const]
  simp_rw [hprod]; exact Fintype.expect_const (c ^ #F.edges)

/-- Invariance of `weightedHomDensity` under pattern vertex relabelling `e : U ≃ U'`. -/
theorem weightedHomDensity_mapEquiv [Fintype U] [Fintype U'] [Fintype V] (e : U ≃ U')
    (F : TauCeti.UniformHypergraph k U) {w : (Fin k → V) → ℝ} (hw : IsSymmetricTupleFun w) :
    weightedHomDensity (F.mapEquiv e) w = weightedHomDensity F w := by
  classical
  rw [weightedHomDensity_eq_expect, weightedHomDensity_eq_expect]
  refine Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl V)).symm _ _ fun ϕ' ↦ ?_
  rw [TauCeti.UniformHypergraph.edges_mapEquiv, Finset.prod_map]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  obtain ⟨α⟩ := nonempty_equiv_of_card_eq (F.edge_card s hs)
  let β : Fin k ≃ ↥(s.map e.toEmbedding) := α.trans
    { toFun := fun u ↦ ⟨e u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
      invFun := fun v ↦ ⟨e.symm v.val, by
        rcases Finset.mem_map.mp v.property with ⟨u, hu, huv⟩; simpa [← huv] using hu⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.val) }
  change evalOnFinset w (s.map e.toEmbedding) ϕ' = _
  rw [evalOnFinset_eq_of_equiv hw β ϕ', evalOnFinset_eq_of_equiv hw α]; rfl

/-- The homomorphism density `t(F, H) = t(F, H.indicator)` of a pattern `F` in `H`. -/
noncomputable def SymUniform.homDensity [Fintype U] [Fintype V]
    (F : TauCeti.UniformHypergraph k U) (H : SymUniform k V) : ℝ := weightedHomDensity F H.indicator

lemma SymUniform.homDensity_def [Fintype U] [Fintype V]
    (F : TauCeti.UniformHypergraph k U) (H : SymUniform k V) :
    H.homDensity F = weightedHomDensity F H.indicator := by rfl

/-- Homomorphism density in a symmetric tuple hypergraph is nonnegative. -/
theorem SymUniform.homDensity_nonneg [Fintype U] [Fintype V]
    (F : TauCeti.UniformHypergraph k U) (H : SymUniform k V) : 0 ≤ H.homDensity F := by
  classical
  rw [SymUniform.homDensity_def, weightedHomDensity_eq_expect]
  refine Finset.expect_nonneg fun ϕ _ ↦ Finset.prod_nonneg fun e _ ↦ ?_
  rw [evalOnFinset_def]; split_ifs <;> [exact H.indicator_nonneg _; exact le_rfl]

/-- Homomorphism density in a symmetric tuple hypergraph is at most `1`. -/
theorem SymUniform.homDensity_le_one [Fintype U] [Fintype V] [Nonempty V]
    (F : TauCeti.UniformHypergraph k U) (H : SymUniform k V) : H.homDensity F ≤ 1 := by
  classical
  rw [SymUniform.homDensity_def, weightedHomDensity_eq_expect]
  refine Finset.expect_le (Finset.univ_nonempty (α := U → V)) fun ϕ _ ↦
    Finset.prod_le_one₀ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
  · rw [evalOnFinset_def]; split_ifs <;> [exact H.indicator_nonneg _; exact le_rfl]
  · rw [evalOnFinset_def]; split_ifs <;> [exact H.indicator_le_one _; exact zero_le_one]

@[simp] theorem SymUniform.homDensity_empty [Fintype U] [Fintype V] [Nonempty V]
    (H : SymUniform k V) : H.homDensity (TauCeti.UniformHypergraph.empty k U) = 1 :=
  weightedHomDensity_empty H.indicator

@[simp] theorem SymUniform.homDensity_mapEquiv [Fintype U] [Fintype U'] [Fintype V] (e : U ≃ U')
    (F : TauCeti.UniformHypergraph k U) (H : SymUniform k V) :
    H.homDensity (F.mapEquiv e) = H.homDensity F :=
  weightedHomDensity_mapEquiv e F H.isSymmetricTupleFun_indicator

/-- For a simple `k`-uniform host `G`, `G.toSymUniform.homDensity F = (F.homDensity G : ℝ)`. -/
theorem SymUniform.homDensity_toSymUniform [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F : TauCeti.UniformHypergraph k U) (G : TauCeti.UniformHypergraph k V) :
    G.toSymUniform.homDensity F = (F.homDensity G : ℝ) := by
  rw [SymUniform.homDensity_def, weightedHomDensity_eq_expect, Fintype.expect_eq_sum_div_card,
    TauCeti.UniformHypergraph.homDensity_def, TauCeti.UniformHypergraph.homCount_def]
  have hprod (ϕ : U → V) : (∏ e ∈ F.edges, evalOnFinset G.toSymUniform.indicator e ϕ) =
      if F.IsHom G ϕ then 1 else 0 := by
    rw [Finset.prod_congr rfl fun e he ↦
      evalOnFinset_indicator_toSymUniform (F.edge_card e he) ϕ]
    by_cases hhom : F.IsHom G ϕ <;> simp only [hhom, ↓reduceIte]
    · exact Finset.prod_eq_one fun e he ↦ by
        simp [TauCeti.UniformHypergraph.isHom_iff.mp hhom e he]
    · obtain ⟨e, he, hnot⟩ : ∃ e ∈ F.edges, e.image ϕ ∉ G.edges := by
        simpa [TauCeti.UniformHypergraph.isHom_iff] using hhom
      exact Finset.prod_eq_zero he (by simp [hnot])
  simp_rw [hprod]; rw [Finset.sum_boole, Fintype.card_fun]; push_cast; rfl

private lemma pow_le_descFactorial_add_choose_two :
    ∀ {m : ℕ}, 1 ≤ m → ∀ n : ℕ, n ^ m ≤ n.descFactorial m + m.choose 2 * n ^ (m - 1)
  | 1, _, n => by simp
  | m + 2, _, n => by
      have hc : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := by
        simpa using Nat.choose_succ_succ (m + 1) 1
      by_cases hle : n ≤ m + 1
      · have hn : n ≤ (m + 2).choose 2 := by omega
        calc n ^ (m + 2) = n * n ^ (m + 1) := pow_succ' n (m + 1)
          _ ≤ (m + 2).choose 2 * n ^ (m + 1) := Nat.mul_le_mul_right _ hn
          _ ≤ n.descFactorial (m + 2) + (m + 2).choose 2 * n ^ (m + 1) := Nat.le_add_left _ _
      · have ih := pow_le_descFactorial_add_choose_two (Nat.succ_pos m) n
        have hrem : (n - (m + 1)) * ((m + 1).choose 2 * n ^ m) ≤ (m + 1).choose 2 * n ^ (m + 1) :=
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (by rw [pow_succ']; ring)
        calc n ^ (m + 2) = (n - (m + 1)) * n ^ (m + 1) + (m + 1) * n ^ (m + 1) := by
              rw [← add_mul, Nat.sub_add_cancel (by omega), pow_succ']
          _ ≤ (n - (m + 1)) * (n.descFactorial (m + 1) + (m + 1).choose 2 * n ^ m) +
                (m + 1) * n ^ (m + 1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
          _ = n.descFactorial (m + 2) + (n - (m + 1)) * ((m + 1).choose 2 * n ^ m) +
                (m + 1) * n ^ (m + 1) := by rw [Nat.descFactorial_succ n (m + 1), mul_add]
          _ ≤ n.descFactorial (m + 2) + (m + 1).choose 2 * n ^ (m + 1) +
                (m + 1) * n ^ (m + 1) := Nat.add_le_add_right (Nat.add_le_add_left hrem _) _
          _ = n.descFactorial (m + 2) + (m + 2).choose 2 * n ^ (m + 1) := by rw [hc]; ring

/-- Comparing injective homomorphism counts `F.injHomCount G` with `G.toSymUniform.homDensity F *
|V| ^ |U|` incurs at most the diagonal collision error `(|U|.choose 2) * |V| ^ (|U| - 1)`. -/
theorem abs_injHomCount_sub_homDensity_mul_pow_le [Fintype U] [Fintype V] [DecidableEq V]
    [Nonempty V] (hU : 1 ≤ Fintype.card U) (F : TauCeti.UniformHypergraph k U)
    (G : TauCeti.UniformHypergraph k V) :
    |(F.injHomCount G : ℝ) - G.toSymUniform.homDensity F * (Fintype.card V : ℝ) ^ Fintype.card U| ≤
      ((Fintype.card U).choose 2 : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card U - 1) := by
  classical
  rw [SymUniform.homDensity_toSymUniform, TauCeti.UniformHypergraph.homDensity_def]; push_cast
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  have hinj_eq : F.injHomCount G = #{f : U → V | F.IsHom G f ∧ Function.Injective f} := by
    rw [TauCeti.UniformHypergraph.injHomCount_def]
    refine Finset.card_nbij (fun f : U ↪ V ↦ (f : U → V))
      (fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2, f.injective])
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h) fun f hf ↦ ?_
    rcases Finset.mem_filter.mp hf with ⟨_, hhom, hinj⟩; exact ⟨⟨f, hinj⟩, by simp [hhom], rfl⟩
  have hpart : F.homCount G = F.injHomCount G +
      #{f : U → V | F.IsHom G f ∧ ¬ Function.Injective f} := by
    rw [TauCeti.UniformHypergraph.homCount_def, hinj_eq, ← Finset.card_union_of_disjoint]
    · congr 1; ext f; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]; exact fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
  have hcard_inj : #(Finset.univ.filter fun f : U → V ↦ Function.Injective f) =
      (Fintype.card V).descFactorial (Fintype.card U) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding U V),
      Fintype.card_embedding_eq]
  have hcard_tot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (U → V))) (fun f : U → V ↦ Function.Injective f)
  rw [hcard_inj, Finset.card_univ, Fintype.card_fun] at hcard_tot
  have hsub : #{f : U → V | F.IsHom G f ∧ ¬ Function.Injective f} ≤
      #(Finset.univ.filter fun f : U → V ↦ ¬ Function.Injective f) :=
    Finset.card_le_card fun f hf ↦ by simpa using (Finset.mem_filter.mp hf).2.2
  have hpow := pow_le_descFactorial_add_choose_two hU (Fintype.card V)
  have hbad : #{f : U → V | F.IsHom G f ∧ ¬ Function.Injective f} ≤
      (Fintype.card U).choose 2 * Fintype.card V ^ (Fintype.card U - 1) := by omega
  have hdiff : (F.injHomCount G : ℝ) - (F.homCount G : ℝ) =
      -(#{f : U → V | F.IsHom G f ∧ ¬ Function.Injective f} : ℝ) := by rw [hpart]; push_cast; ring
  rw [hdiff, abs_neg, Nat.abs_cast]; exact_mod_cast hbad
end HomDensity

/-! ### Section 3: `d`-cut norm, `d`-discrepancy, and order-`d` quasirandomness -/

section CutNorm
variable {k : ℕ} {V : Type*} [Fintype V]

private noncomputable def cutCyl (d : ℕ)
    (S : ∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.val → V)) (x : Fin k → V) : ℝ :=
  ∏ B : {B : Finset (Fin k) // B.card = d},
    by classical exact if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0

/-- The `d`-cut norm `‖f‖_{□^k_d}` of `f : (Fin k → V) → ℝ`: the maximum over all families
`(S_B)_{B ∈ ([k] choose d)}` of `|𝔼 x : Fin k → V, f x * ∏ B, 1_{S_B}(x|_B)|`. -/
noncomputable def cutNorm (d : ℕ) (f : (Fin k → V) → ℝ) : ℝ :=
  sSup (Set.range fun S : (∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.val → V)) ↦
    |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
      by classical exact if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0|)

lemma cutNorm_def (d : ℕ) (f : (Fin k → V) → ℝ) :
    cutNorm d f = sSup (Set.range fun S : (∀ B : {B : Finset (Fin k) // B.card = d},
      Set (↥B.val → V)) ↦ |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
        by classical exact if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0|) := by rfl

/-- Every `{0, 1}`-indicator cylinder expectation is bounded above by `cutNorm d f`. -/
theorem le_cutNorm (d : ℕ) (f : (Fin k → V) → ℝ)
    (S : ∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.val → V)) :
    |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
        by classical exact if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0| ≤
      cutNorm d f := le_csSup (Set.finite_range _).bddAbove ⟨S, rfl⟩

/-- The `d`-cut norm is nonnegative. -/
theorem cutNorm_nonneg (d : ℕ) (f : (Fin k → V) → ℝ) : 0 ≤ cutNorm d f :=
  (abs_nonneg _).trans (le_cutNorm d f (fun _ ↦ ∅))

/-- Upper-bound characterization of `cutNorm d f`. -/
@[grind =] theorem cutNorm_le_iff (d : ℕ) (f : (Fin k → V) → ℝ) {M : ℝ} :
    cutNorm d f ≤ M ↔ ∀ S : (∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.val → V)),
      |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
          by classical exact if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0| ≤ M :=
  (csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)).trans Set.forall_mem_range

/-- Attainment of `cutNorm d f` on a finite vertex type `V`. -/
theorem exists_eq_cutNorm (d : ℕ) (f : (Fin k → V) → ℝ) :
    ∃ S : (∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.val → V)),
      |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
          by classical exact if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0| =
        cutNorm d f := (Set.range_nonempty _).csSup_mem (Set.finite_range _)

@[simp] theorem cutNorm_zero (d : ℕ) : cutNorm d (0 : (Fin k → V) → ℝ) = 0 :=
  le_antisymm ((cutNorm_le_iff d 0).mpr fun _ ↦ by simp) (cutNorm_nonneg d 0)

@[simp] theorem cutNorm_neg (d : ℕ) (f : (Fin k → V) → ℝ) : cutNorm d (-f) = cutNorm d f := by
  have haux (g : (Fin k → V) → ℝ) : cutNorm d (-g) ≤ cutNorm d g := by
    rw [cutNorm_le_iff]; intro S; change |𝔼 x : Fin k → V, (-g) x * cutCyl d S x| ≤ cutNorm d g
    have heq : (𝔼 x : Fin k → V, (-g) x * cutCyl d S x) = -(𝔼 x : Fin k → V, g x * cutCyl d S x) :=
      by simp_rw [Pi.neg_apply, neg_mul, Finset.expect_neg_distrib]
    rw [heq, abs_neg]; exact le_cutNorm d g S
  exact le_antisymm (haux f) (by simpa using haux (-f))

/-- Positive homogeneity of the `d`-cut norm under real scalar multiplication. -/
theorem cutNorm_smul (d : ℕ) (c : ℝ) (f : (Fin k → V) → ℝ) :
    cutNorm d (c • f) = |c| * cutNorm d f := by
  have hsc (S) : (𝔼 x : Fin k → V, (c • f) x * cutCyl d S x) =
      c * 𝔼 x : Fin k → V, f x * cutCyl d S x := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_expect]
  refine le_antisymm ((cutNorm_le_iff d (c • f)).mpr fun S ↦ ?_) ?_
  · change |𝔼 x : Fin k → V, (c • f) x * cutCyl d S x| ≤ |c| * cutNorm d f
    rw [hsc S, abs_mul]; exact mul_le_mul_of_nonneg_left (le_cutNorm d f S) (abs_nonneg c)
  · obtain ⟨S, hS⟩ := exists_eq_cutNorm d f
    have hS' : |𝔼 x : Fin k → V, f x * cutCyl d S x| = cutNorm d f := hS
    rw [← hS', ← abs_mul, ← hsc S]; exact le_cutNorm d (c • f) S

/-- Subadditivity (triangle inequality) of the `d`-cut norm. -/
theorem cutNorm_add_le (d : ℕ) (f g : (Fin k → V) → ℝ) :
    cutNorm d (f + g) ≤ cutNorm d f + cutNorm d g := by
  rw [cutNorm_le_iff]; intro S
  change |𝔼 x : Fin k → V, (f + g) x * cutCyl d S x| ≤ cutNorm d f + cutNorm d g
  have heq : (𝔼 x : Fin k → V, (f + g) x * cutCyl d S x) =
      (𝔼 x : Fin k → V, f x * cutCyl d S x) + (𝔼 x : Fin k → V, g x * cutCyl d S x) := by
    simp_rw [Pi.add_apply, add_mul, Finset.expect_add_distrib]
  rw [heq]; exact (abs_add_le _ _).trans (add_le_add (le_cutNorm d f S) (le_cutNorm d g S))

private lemma indicator_bounding_sum {ι : Type*} [Fintype ι] (u c : ι → ℝ)
    (hu : ∀ z, u z ∈ Set.Icc 0 1) {M : ℝ}
    (hpos : |∑ z : ι, (if z ∈ {w | 0 ≤ c w} then (1 : ℝ) else 0) * c z| ≤ M)
    (hneg : |∑ z : ι, (if z ∈ {w | c w < 0} then (1 : ℝ) else 0) * c z| ≤ M) :
    |∑ z : ι, u z * c z| ≤ M := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have hle : ∑ z : ι, (if z ∈ {w | c w < 0} then (1 : ℝ) else 0) * c z ≤ ∑ z : ι, u z * c z :=
      Finset.sum_le_sum fun z _ ↦ by
        have hz := hu z; simp only [Set.mem_ofPred_eq]; split_ifs <;> nlinarith [hz.1, hz.2]
    linarith [(abs_le.mp hneg).1]
  · have hle : ∑ z : ι, u z * c z ≤ ∑ z : ι, (if z ∈ {w | 0 ≤ c w} then (1 : ℝ) else 0) * c z :=
      Finset.sum_le_sum fun z _ ↦ by
        have hz := hu z; simp only [Set.mem_ofPred_eq]; split_ifs <;> nlinarith [hz.1, hz.2]
    linarith [(abs_le.mp hpos).2]

/-- Multilinear `[0, 1]`-rounding bound: testing `f` against any `[0, 1]`-valued family
`(u_B)_{B ∈ ([k] choose d)}` never exceeds `cutNorm d f`. -/
theorem abs_expect_mul_prod_Icc_zero_one_le_cutNorm (d : ℕ) (f : (Fin k → V) → ℝ)
    (u : ∀ B : {B : Finset (Fin k) // B.card = d}, (↥B.val → V) → ℝ)
    (hu : ∀ B z, u B z ∈ Set.Icc 0 1) :
    |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d}, u B (fun j ↦ x j.val)| ≤
      cutNorm d f := by
  classical
  suffices hmain : ∀ (𝒜 : Finset {B : Finset (Fin k) // B.card = d})
      (v : ∀ B : {B : Finset (Fin k) // B.card = d}, (↥B.val → V) → ℝ),
      (∀ B z, v B z ∈ Set.Icc 0 1) →
      (∀ B ∉ 𝒜, ∃ T : Set (↥B.val → V), ∀ z, v B z = if z ∈ T then 1 else 0) →
      |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d}, v B (fun j ↦ x j.val)| ≤
        cutNorm d f from
    hmain Finset.univ u hu fun B hB ↦ (hB (Finset.mem_univ B)).elim
  intro 𝒜; refine Finset.induction_on 𝒜 ?_ ?_
  · intro v _ hv_ind; choose S hS using fun B ↦ hv_ind B (Finset.notMem_empty B)
    have hprod (x : Fin k → V) :
        (∏ B : {B : Finset (Fin k) // B.card = d}, v B (fun j ↦ x j.val)) = cutCyl d S x := by
      simp only [cutCyl]; exact Finset.prod_congr rfl fun B _ ↦ by rw [hS B]
    simp_rw [hprod]; exact le_cutNorm d f S
  · intro B₀ 𝒜 _ ih v hv01 hv_ind
    let c : (↥B₀.val → V) → ℝ := fun z ↦ 𝔼 x : Fin k → V, if (fun j : ↥B₀.val ↦ x j.val) = z then
      f x * ∏ B ∈ Finset.univ.erase B₀, v B (fun j ↦ x j.val) else 0
    have hlin (g : (↥B₀.val → V) → ℝ) :
        (𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
            (Function.update v B₀ g) B (fun j ↦ x j.val)) = ∑ z : ↥B₀.val → V, g z * c z := by
      have hterm (x : Fin k → V) :
          f x * (∏ B : {B : Finset (Fin k) // B.card = d},
              (Function.update v B₀ g) B (fun j ↦ x j.val)) =
            ∑ z : ↥B₀.val → V, g z * (if (fun j : ↥B₀.val ↦ x j.val) = z then
              f x * ∏ B ∈ Finset.univ.erase B₀, v B (fun j ↦ x j.val) else 0) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ B₀), Function.update_self]
        have herase :
            (∏ B ∈ Finset.univ.erase B₀, (Function.update v B₀ g) B (fun j ↦ x j.val)) =
            ∏ B ∈ Finset.univ.erase B₀, v B (fun j ↦ x j.val) :=
          Finset.prod_congr rfl fun B hB ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hB)]
        rw [herase]
        have hsum_z : (∑ z : ↥B₀.val → V, g z * (if (fun j : ↥B₀.val ↦ x j.val) = z then
            f x * ∏ B ∈ Finset.univ.erase B₀, v B (fun j ↦ x j.val) else 0)) =
            g (fun j ↦ x j.val) * (f x * ∏ B ∈ Finset.univ.erase B₀, v B (fun j ↦ x j.val)) := by
          simp_rw [mul_ite, mul_zero]; simp
        rw [hsum_z]; ring
      simp_rw [hterm]; rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_expect _ _ _).symm
    have hupd (T : Set (↥B₀.val → V)) :
        |∑ z : ↥B₀.val → V, (if z ∈ T then (1 : ℝ) else 0) * c z| ≤ cutNorm d f := by
      rw [← hlin]; refine ih _ (fun B z ↦ ?_) (fun B hB ↦ ?_)
      · by_cases hBB₀ : B = B₀
        · subst hBB₀; rw [Function.update_self]; split_ifs <;> constructor <;> norm_num
        · rw [Function.update_of_ne hBB₀]; exact hv01 B z
      · by_cases hBB₀ : B = B₀
        · subst hBB₀; exact ⟨T, fun z ↦ by rw [Function.update_self]⟩
        · obtain ⟨S, hS⟩ := hv_ind B fun hm ↦ (Finset.mem_insert.mp hm).elim hBB₀ hB
          exact ⟨S, fun z ↦ by rw [Function.update_of_ne hBB₀, hS z]⟩
    have hcur : (𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d},
        v B (fun j ↦ x j.val)) = ∑ z : ↥B₀.val → V, v B₀ z * c z := by
      simpa [Function.update_eq_self] using hlin (v B₀)
    rw [hcur]; exact indicator_bounding_sum (v B₀) c (hv01 B₀) (hupd _) (hupd _)

/-- `[-1, 1]`-decomposition bound: testing `f` against any `[-1, 1]`-valued family
`(h_B)_{B ∈ ([k] choose d)}` is bounded by `2 ^ (k.choose d) * cutNorm d f`. -/
theorem abs_expect_mul_prod_abs_le_one_le_two_pow_mul_cutNorm (d : ℕ) (f : (Fin k → V) → ℝ)
    (h : ∀ B : {B : Finset (Fin k) // B.card = d}, (↥B.val → V) → ℝ) (hh : ∀ B z, |h B z| ≤ 1) :
    |𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d}, h B (fun j ↦ x j.val)| ≤
      (2 : ℝ) ^ (k.choose d) * cutNorm d f := by
  let uPart : Bool → ∀ B : {B : Finset (Fin k) // B.card = d}, (↥B.val → V) → ℝ :=
    fun b B z ↦ if b then max (h B z) 0 else max (-h B z) 0
  have huPart (b : Bool) (B) (z) : uPart b B z ∈ Set.Icc 0 1 := by
    cases b <;> simp only [uPart, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp (hh B z)).1]) zero_le_one⟩
    · exact ⟨le_max_right _ _, max_le (abs_le.mp (hh B z)).2 zero_le_one⟩
  have hdecomp (B) (z) : h B z = ∑ b : Bool, (if b then (1 : ℝ) else -1) * uPart b B z := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, uPart]
    rcases le_total 0 (h B z) with hpos | hneg
    · rw [max_eq_left hpos, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hneg, max_eq_left (by linarith)]; ring
  have hexpand :
      (𝔼 x : Fin k → V, f x * ∏ B : {B : Finset (Fin k) // B.card = d}, h B (fun j ↦ x j.val)) =
        ∑ σ : ({B : Finset (Fin k) // B.card = d} → Bool), (∏ B, if σ B then (1 : ℝ) else -1) *
          𝔼 x : Fin k → V, f x * ∏ B, uPart (σ B) B (fun j ↦ x j.val) := by
    have hprod (x : Fin k → V) :
        f x * (∏ B : {B : Finset (Fin k) // B.card = d}, h B (fun j ↦ x j.val)) =
          ∑ σ : ({B : Finset (Fin k) // B.card = d} → Bool), (∏ B, if σ B then (1 : ℝ) else -1) *
            (f x * ∏ B, uPart (σ B) B (fun j ↦ x j.val)) := by
      conv_lhs => arg 2; arg 2; ext B; rw [hdecomp B (fun j ↦ x j.val)]
      rw [Fintype.prod_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.prod_mul_distrib]; ring
    simp_rw [hprod]; rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_expect _ _ _).symm
  have hcardB : Fintype.card {B : Finset (Fin k) // B.card = d} = k.choose d := by
    have heqv : {B : Finset (Fin k) // B.card = d} ≃
        ↥((Finset.univ : Finset (Fin k)).powersetCard d) :=
      ⟨fun B ↦ ⟨B.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B.val, B.property⟩⟩,
       fun B ↦ ⟨B.val, (Finset.mem_powersetCard.mp B.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hexpand]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (σ : {B : Finset (Fin k) // B.card = d} → Bool) :
      |(∏ B, if σ B then (1 : ℝ) else -1) *
          𝔼 x : Fin k → V, f x * ∏ B, uPart (σ B) B (fun j ↦ x j.val)| ≤ cutNorm d f := by
    rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one fun B _ ↦ by split_ifs <;> norm_num, one_mul]
    exact abs_expect_mul_prod_Icc_zero_one_le_cutNorm d f (fun B ↦ uPart (σ B) B)
      fun B z ↦ huPart (σ B) B z
  refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardB,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Order monotonicity of the cut norm: `cutNorm d f ≤ cutNorm d' f` for `d ≤ d' ≤ k`. -/
theorem cutNorm_mono {d d' : ℕ} (hdd' : d ≤ d') (hd'k : d' ≤ k) (f : (Fin k → V) → ℝ) :
    cutNorm d f ≤ cutNorm d' f := by
  classical
  rw [cutNorm_le_iff]; intro S
  have hexists (B : {B : Finset (Fin k) // B.card = d}) :
      ∃ B' : {B' : Finset (Fin k) // B'.card = d'}, B.val ⊆ B'.val := by
    obtain ⟨t, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq (s := B.val)
      (t := Finset.univ) (n := d') (Finset.subset_univ B.val) (by rw [B.property]; exact hdd')
      (by simpa using hd'k)
    exact ⟨⟨t, hcard⟩, hsub⟩
  choose φ hφ using hexists
  let T : ∀ B' : {B' : Finset (Fin k) // B'.card = d'}, Set (↥B'.val → V) := fun B' ↦
    {z | ∀ (B : {B : Finset (Fin k) // B.card = d}) (h : B.val ⊆ B'.val),
      φ B = B' → (fun j : ↥B.val ↦ z ⟨j.val, h j.property⟩) ∈ S B}
  have hprod (x : Fin k → V) : cutCyl d S x = cutCyl d' T x := by
    simp only [cutCyl]
    by_cases hall : ∀ B : {B : Finset (Fin k) // B.card = d}, (fun j : ↥B.val ↦ x j.val) ∈ S B
    · have h1 : (∏ B : {B : Finset (Fin k) // B.card = d},
          if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun B _ ↦ by simp [hall B]
      have h2 : (∏ B' : {B' : Finset (Fin k) // B'.card = d'},
          if (fun j : ↥B'.val ↦ x j.val) ∈ T B' then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun B' _ ↦ by
          have hm : (fun j : ↥B'.val ↦ x j.val) ∈ T B' := fun B _ _ ↦ hall B; simp [hm]
      convert h1.trans h2.symm
    · push Not at hall; rcases hall with ⟨B₀, hB₀⟩
      have h1 : (∏ B : {B : Finset (Fin k) // B.card = d},
          if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ B₀) (by simp [hB₀])
      have hnotT : (fun j : ↥(φ B₀).val ↦ x j.val) ∉ T (φ B₀) := fun hT ↦ hB₀ (hT B₀ (hφ B₀) rfl)
      have h2 : (∏ B' : {B' : Finset (Fin k) // B'.card = d'},
          if (fun j : ↥B'.val ↦ x j.val) ∈ T B' then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (φ B₀)) (by simp [hnotT])
      convert h1.trans h2.symm
  change |𝔼 x : Fin k → V, f x * cutCyl d S x| ≤ cutNorm d' f
  simp_rw [hprod]; exact le_cutNorm d' f T

/-- Pointwise `L^∞` bound on the `d`-cut norm on a nonempty finite vertex type. -/
theorem cutNorm_le_of_abs_le [Nonempty V] (d : ℕ) {f : (Fin k → V) → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) : cutNorm d f ≤ M := by
  rw [cutNorm_le_iff]; intro S; change |𝔼 x : Fin k → V, f x * cutCyl d S x| ≤ M
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  rw [abs_mul]
  have hprod : |cutCyl d S x| ≤ 1 := by
    rw [cutCyl, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun B _ ↦ ?_
    classical
    split_ifs <;> norm_num
  exact (mul_le_of_le_one_right (abs_nonneg (f x)) hprod).trans (hf x)

namespace SymUniform
/-- The `d`-discrepancy `disc_d(H) = ‖H.indicator - H.edgeDensity‖_{□^k_d}` of `H`. -/
noncomputable def discrepancy (d : ℕ) (H : SymUniform k V) : ℝ :=
  cutNorm d (fun x ↦ H.indicator x - H.edgeDensity)

lemma discrepancy_def (d : ℕ) (H : SymUniform k V) :
    H.discrepancy d = cutNorm d (fun x ↦ H.indicator x - H.edgeDensity) := by rfl

/-- Order-`d` quasirandomness predicate `disc_d(H) ≤ ε`. -/
def IsQuasirandomOfOrder (d : ℕ) (ε : ℝ) (H : SymUniform k V) : Prop := H.discrepancy d ≤ ε

lemma isQuasirandomOfOrder_def (d : ℕ) (ε : ℝ) (H : SymUniform k V) :
    H.IsQuasirandomOfOrder d ε ↔ H.discrepancy d ≤ ε := by rfl

@[simp, grind =] theorem isQuasirandomOfOrder_iff (d : ℕ) (ε : ℝ) (H : SymUniform k V) :
    H.IsQuasirandomOfOrder d ε ↔ H.discrepancy d ≤ ε := by rfl

/-- The `d`-discrepancy is nonnegative. -/
theorem discrepancy_nonneg (d : ℕ) (H : SymUniform k V) : 0 ≤ H.discrepancy d := cutNorm_nonneg d _

/-- Order monotonicity of discrepancy: `H.discrepancy d ≤ H.discrepancy d'` for `d ≤ d' ≤ k`. -/
theorem discrepancy_mono {d d' : ℕ} (hdd' : d ≤ d') (hd'k : d' ≤ k) (H : SymUniform k V) :
    H.discrepancy d ≤ H.discrepancy d' := cutNorm_mono hdd' hd'k _

/-- On a nonempty finite vertex type, `H.discrepancy d ≤ 1`. -/
theorem discrepancy_le_one [Nonempty V] (d : ℕ) (H : SymUniform k V) : H.discrepancy d ≤ 1 :=
  cutNorm_le_of_abs_le d H.abs_indicator_sub_edgeDensity_le_one

@[simp] theorem discrepancy_empty (d : ℕ) : (empty k V).discrepancy d = 0 := by
  rw [discrepancy_def]
  have hzero : (fun x : Fin k → V ↦ (empty k V).indicator x - (empty k V).edgeDensity) = 0 := by
    funext x; simp
  rw [hzero, cutNorm_zero]

@[simp] theorem discrepancy_complete [Nonempty V] (d : ℕ) : (complete k V).discrepancy d = 0 := by
  rw [discrepancy_def]
  have hzero : (fun x : Fin k → V ↦ (complete k V).indicator x -
      (complete k V).edgeDensity) = 0 := by funext x; simp
  rw [hzero, cutNorm_zero]

/-- Monotonicity of `IsQuasirandomOfOrder` in order and tolerance. -/
theorem IsQuasirandomOfOrder.mono {d d' : ℕ} {ε ε' : ℝ} {H : SymUniform k V}
    (h : H.IsQuasirandomOfOrder d' ε) (hdd' : d ≤ d') (hd'k : d' ≤ k) (hε : ε ≤ ε') :
    H.IsQuasirandomOfOrder d ε' := (H.discrepancy_mono hdd' hd'k).trans (h.trans hε)
end SymUniform
end CutNorm

/-! ### Section 4: Octahedral inner product & norm, Gowers–Cauchy–Schwarz, and cut bound -/

private def splitFun {n : ℕ} (j : Fin n) (α : Type*) :
    (Fin n → α) ≃ α × ({i : Fin n // i ≠ j} → α) where
  toFun f := (f j, fun i ↦ f i.val)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv f := by funext i; by_cases h : i = j <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, g⟩; refine Prod.ext (by simp) (funext fun i ↦ by simp [i.property])

section Octahedral
variable {k : ℕ} {V : Type*}

/-- The `ω`-selected tuple `x^{(ω)}_i = if ω i then x₁ i else x₀ i`. -/
def octTuple (x₀ x₁ : Fin k → V) (ω : Fin k → Bool) : Fin k → V :=
  fun i ↦ if ω i then x₁ i else x₀ i

lemma octTuple_def (x₀ x₁ : Fin k → V) (ω : Fin k → Bool) :
    octTuple x₀ x₁ ω = fun i ↦ if ω i then x₁ i else x₀ i := by rfl

@[simp, grind =] theorem octTuple_apply (x₀ x₁ : Fin k → V) (ω : Fin k → Bool) (i : Fin k) :
    octTuple x₀ x₁ ω i = if ω i then x₁ i else x₀ i := by rfl

@[simp] theorem octTuple_const_false (x₀ x₁ : Fin k → V) :
    octTuple x₀ x₁ (fun _ ↦ false) = x₀ := by funext i; simp

@[simp] theorem octTuple_const_true (x₀ x₁ : Fin k → V) :
    octTuple x₀ x₁ (fun _ ↦ true) = x₁ := by funext i; simp

variable [Fintype V]

/-- The octahedral generalized inner product `⟨(f_ω)_{ω ∈ {0, 1}^k}⟩_{Oct^k}` on `V^k`. -/
noncomputable def octInner (f : (Fin k → Bool) → (Fin k → V) → ℝ) : ℝ :=
  𝔼 x₀ : Fin k → V, 𝔼 x₁ : Fin k → V, ∏ ω : Fin k → Bool, f ω (octTuple x₀ x₁ ω)

lemma octInner_def (f : (Fin k → Bool) → (Fin k → V) → ℝ) : octInner f =
    𝔼 x₀ : Fin k → V, 𝔼 x₁ : Fin k → V, ∏ ω : Fin k → Bool, f ω (octTuple x₀ x₁ ω) := by rfl

/-- Diagonal evaluation `⟨f, …, f⟩_{Oct^k}` of the octahedral generalized inner product. -/
noncomputable def octDiag (f : (Fin k → V) → ℝ) : ℝ := octInner (fun _ ↦ f)

lemma octDiag_def (f : (Fin k → V) → ℝ) : octDiag f = octInner (fun _ ↦ f) := by rfl

/-- The Gowers octahedral norm `‖f‖_{Oct^k} = ⟨f, …, f⟩_{Oct^k}^{1 / 2^k}`. -/
noncomputable def octNorm (f : (Fin k → V) → ℝ) : ℝ := (octDiag f) ^ ((1 : ℝ) / (2 ^ k : ℝ))

lemma octNorm_def (f : (Fin k → V) → ℝ) :
    octNorm f = (octDiag f) ^ ((1 : ℝ) / (2 ^ k : ℝ)) := by rfl

private noncomputable def octFiber (j : Fin k) (b : Bool) (f : (Fin k → Bool) → (Fin k → V) → ℝ)
    (y : ({i : Fin k // i ≠ j} → V) × ({i : Fin k // i ≠ j} → V)) : ℝ :=
  𝔼 v : V, ∏ τ : {i : Fin k // i ≠ j} → Bool, f ((splitFun j Bool).symm (b, τ))
    ((splitFun j V).symm (v, fun i ↦ if τ i then y.2 i else y.1 i))

private lemma octInner_eq_expect_octFiber_mul (j : Fin k) (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    octInner f = 𝔼 y : ({i : Fin k // i ≠ j} → V) × ({i : Fin k // i ≠ j} → V),
      octFiber j false f y * octFiber j true f y := by
  let Rest := {i : Fin k // i ≠ j} → V; let spV := splitFun j V; let spB := splitFun j Bool
  let eAll : ((Rest × Rest) × (V × V)) ≃ ((Fin k → V) × (Fin k → V)) :=
    { toFun := fun ⟨⟨y₀, y₁⟩, ⟨v₀, v₁⟩⟩ ↦ (spV.symm (v₀, y₀), spV.symm (v₁, y₁))
      invFun := fun ⟨x₀, x₁⟩ ↦ (((spV x₀).2, (spV x₁).2), ((spV x₀).1, (spV x₁).1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.eta, Equiv.symm_apply_apply] }
  have hprod (y : Rest × Rest) (vv : V × V) :
      (∏ ω : Fin k → Bool, f ω (octTuple (eAll (y, vv)).1 (eAll (y, vv)).2 ω)) =
        (∏ τ : {i : Fin k // i ≠ j} → Bool,
            f (spB.symm (false, τ)) (spV.symm (vv.1, fun i ↦ if τ i then y.2 i else y.1 i))) *
          (∏ τ : {i : Fin k // i ≠ j} → Bool,
            f (spB.symm (true, τ)) (spV.symm (vv.2, fun i ↦ if τ i then y.2 i else y.1 i))) := by
    rw [← spB.symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1 <;> refine Finset.prod_congr rfl fun τ _ ↦ congrArg (f _) ?_
    · funext i; by_cases hij : i = j <;> simp [octTuple, eAll, spV, spB, splitFun, hij]
    · funext i; by_cases hij : i = j <;> simp [octTuple, eAll, spV, spB, splitFun, hij]
  rw [octInner_def, ← Finset.expect_product', Finset.univ_product_univ,
    ← Fintype.expect_equiv eAll _ _ fun p ↦ (hprod p.1 p.2).symm,
    ← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [← Finset.univ_product_univ, Finset.expect_product]; dsimp only
  rw [← Fintype.expect_mul_expect]; rfl

private lemma octFiber_update (j : Fin k) (b b' : Bool) (f : (Fin k → Bool) → (Fin k → V) → ℝ)
    (y : ({i : Fin k // i ≠ j} → V) × ({i : Fin k // i ≠ j} → V)) :
    octFiber j b' (fun ω ↦ f (Function.update ω j b)) y = octFiber j b f y := by
  simp only [octFiber]; refine Finset.expect_congr rfl fun v _ ↦ Finset.prod_congr rfl fun τ _ ↦ ?_
  have hupd :
      Function.update ((splitFun j Bool).symm (b', τ)) j b = (splitFun j Bool).symm (b, τ) :=
    funext fun i ↦ by by_cases hij : i = j <;> simp [splitFun, hij]
  rw [hupd]

private lemma octInner_update_nonneg (j : Fin k) (b : Bool)
    (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    0 ≤ octInner (fun ω ↦ f (Function.update ω j b)) := by
  rw [octInner_eq_expect_octFiber_mul j]; refine Finset.expect_nonneg fun y _ ↦ ?_
  rw [octFiber_update, octFiber_update]; exact mul_self_nonneg _

private lemma octInner_sq_le_mul_update (j : Fin k) (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    (octInner f) ^ 2 ≤ octInner (fun ω ↦ f (Function.update ω j false)) *
      octInner (fun ω ↦ f (Function.update ω j true)) := by
  rw [octInner_eq_expect_octFiber_mul j f,
    octInner_eq_expect_octFiber_mul j (fun ω ↦ f (Function.update ω j false)),
    octInner_eq_expect_octFiber_mul j (fun ω ↦ f (Function.update ω j true))]
  simp_rw [octFiber_update, ← sq]; exact Finset.expect_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- For `1 ≤ k`, `octDiag f = ⟨f, …, f⟩_{Oct^k}` is nonnegative. -/
theorem octDiag_nonneg (hk : 1 ≤ k) (f : (Fin k → V) → ℝ) : 0 ≤ octDiag f := by
  rw [octDiag_def]; exact octInner_update_nonneg ⟨0, hk⟩ false (fun _ ↦ f)

/-- For `1 ≤ k`, `octNorm f` is nonnegative. -/
theorem octNorm_nonneg (hk : 1 ≤ k) (f : (Fin k → V) → ℝ) : 0 ≤ octNorm f :=
  Real.rpow_nonneg (octDiag_nonneg hk f) _

/-- Raising `octNorm f` to the `2 ^ k`-th power recovers `octDiag f` when `1 ≤ k`. -/
@[simp] theorem octNorm_pow_two_pow (hk : 1 ≤ k) (f : (Fin k → V) → ℝ) :
    (octNorm f) ^ (2 ^ k) = octDiag f := by
  rw [octNorm_def, one_div, ← Nat.cast_ofNat, ← Nat.cast_pow]
  exact Real.rpow_inv_natCast_pow (octDiag_nonneg hk f) (pow_ne_zero k two_ne_zero)

/-- Polynomial-power Gowers–Cauchy–Schwarz inequality: `|octInner f| ^ (2 ^ k) ≤ ∏ ω, octDiag (f ω)`
for `1 ≤ k`. -/
theorem abs_octInner_pow_two_pow_le_prod_octDiag (hk : 1 ≤ k)
    (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    |octInner f| ^ (2 ^ k) ≤ ∏ ω : Fin k → Bool, octDiag (f ω) := by
  suffices hind : ∀ (m : ℕ), m ≤ k → ∀ (g : (Fin k → Bool) → (Fin k → V) → ℝ),
      (∀ ω₁ ω₂ : Fin k → Bool, (∀ i : Fin k, (i : ℕ) < m → ω₁ i = ω₂ i) → g ω₁ = g ω₂) →
      |octInner g| ^ (2 ^ k) ≤ ∏ ω : Fin k → Bool, octDiag (g ω) from
    hind k le_rfl f fun _ _ h ↦ congrArg f (funext fun i ↦ h i i.isLt)
  intro m; induction m with
  | zero =>
      intro _ g hg
      have hconst (ω : Fin k → Bool) : g ω = g (fun _ ↦ false) :=
        hg ω (fun _ ↦ false) fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
      have hinner : octInner g = octDiag (g (fun _ ↦ false)) := by
        rw [octInner_def, octDiag_def, octInner_def]
        exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦
          Finset.prod_congr rfl fun ω _ ↦ by rw [hconst ω]
      rw [hinner, abs_of_nonneg (octDiag_nonneg hk _),
        Finset.prod_congr rfl fun ω _ ↦ by rw [hconst ω], Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  | succ r ih =>
      intro hrk g hg; let j : Fin k := ⟨r, hrk⟩
      have hdep (b : Bool) : ∀ ω₁ ω₂ : Fin k → Bool,
          (∀ i : Fin k, (i : ℕ) < r → ω₁ i = ω₂ i) →
          g (Function.update ω₁ j b) = g (Function.update ω₂ j b) := fun ω₁ ω₂ h ↦
        hg _ _ fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (i : ℕ) ≠ r := fun heq ↦ hij (Fin.ext heq)
            rw [Function.update_of_ne hij, Function.update_of_ne hij]; exact h i (by omega)
      let g_b : Bool → (Fin k → Bool) → (Fin k → V) → ℝ := fun b ω ↦ g (Function.update ω j b)
      have ih₀ := ih (Nat.le_of_succ_le hrk) (g_b false) (hdep false)
      have ih₁ := ih (Nat.le_of_succ_le hrk) (g_b true) (hdep true)
      have hcs : |octInner g| ^ 2 ≤ |octInner (g_b false)| * |octInner (g_b true)| := by
        rw [sq_abs]
        exact (octInner_sq_le_mul_update j g).trans ((le_abs_self _).trans_eq (abs_mul _ _))
      let U : Bool → Finset (Fin k → Bool) := fun b ↦ Finset.univ.filter fun ω ↦ ω j = b
      have hpart (F : (Fin k → Bool) → ℝ) :
          (∏ ω : Fin k → Bool, F ω) = (∏ ω ∈ U false, F ω) * (∏ ω ∈ U true, F ω) := by
        rw [← Finset.prod_union]
        · congr 1; ext ω; simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; cases ω j <;> simp
        · rw [Finset.disjoint_filter]; intro ω _ h₀ h₁; rw [h₀] at h₁; exact Bool.noConfusion h₁
      let flipJ : (Fin k → Bool) ≃ (Fin k → Bool) :=
        ⟨fun ω ↦ Function.update ω j (!ω j), fun ω ↦ Function.update ω j (!ω j),
         fun ω ↦ by funext i; by_cases hij : i = j <;> simp [hij],
         fun ω ↦ by funext i; by_cases hij : i = j <;> simp [hij]⟩
      have hprod_b (b : Bool) :
          (∏ ω : Fin k → Bool, octDiag (g_b b ω)) = (∏ ω ∈ U b, octDiag (g ω)) ^ 2 := by
        have hself : (∏ ω ∈ U b, octDiag (g_b b ω)) = ∏ ω ∈ U b, octDiag (g ω) :=
          Finset.prod_congr rfl fun ω hω ↦ by
            have hωj : ω j = b := (Finset.mem_filter.mp hω).2
            have hupd : Function.update ω j b = ω := by
              funext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
            exact congrArg octDiag (congrArg g hupd)
        have hflip : (∏ ω ∈ U (!b), octDiag (g_b b ω)) = ∏ ω ∈ U b, octDiag (g ω) := by
          refine Finset.prod_equiv flipJ (fun ω ↦ ?_) (fun ω hω ↦ ?_)
          · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, flipJ, Equiv.coe_fn_mk,
              Function.update_self]; cases ω j <;> cases b <;> simp
          · have hωj : ω j = !b := (Finset.mem_filter.mp hω).2
            have hupd : Function.update ω j b = flipJ ω := by
              funext i; by_cases hij : i = j
              · subst hij; simp [flipJ, hωj]
              · simp [flipJ, hij]
            exact congrArg octDiag (congrArg g hupd)
        cases b
        · change (∏ ω ∈ U true, octDiag (g_b false ω)) = _ at hflip; rw [hpart, hself, hflip, sq]
        · change (∏ ω ∈ U false, octDiag (g_b true ω)) = _ at hflip; rw [hpart, hself, hflip, sq]
      have hsq_le : (|octInner g| ^ (2 ^ k)) ^ 2 ≤ (∏ ω : Fin k → Bool, octDiag (g ω)) ^ 2 := by
        calc (|octInner g| ^ (2 ^ k)) ^ 2 = (|octInner g| ^ 2) ^ (2 ^ k) := by ring
          _ ≤ (|octInner (g_b false)| * |octInner (g_b true)|) ^ (2 ^ k) :=
              pow_le_pow_left₀ (sq_nonneg _) hcs _
          _ = (|octInner (g_b false)| ^ (2 ^ k)) * (|octInner (g_b true)| ^ (2 ^ k)) :=
              mul_pow _ _ _
          _ ≤ (∏ ω, octDiag (g_b false ω)) * (∏ ω, octDiag (g_b true ω)) :=
              mul_le_mul ih₀ ih₁ (by positivity) (Finset.prod_nonneg fun _ _ ↦ octDiag_nonneg hk _)
          _ = (∏ ω ∈ U false, octDiag (g ω)) ^ 2 * (∏ ω ∈ U true, octDiag (g ω)) ^ 2 := by
              rw [hprod_b false, hprod_b true]
          _ = (∏ ω : Fin k → Bool, octDiag (g ω)) ^ 2 := by rw [hpart, mul_pow]
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (Finset.prod_nonneg fun _ _ ↦ octDiag_nonneg hk _) hsq_le

/-- **Gowers–Cauchy–Schwarz inequality** (modulus form) for the octahedral inner product. -/
theorem abs_octInner_le_prod_octNorm (hk : 1 ≤ k) (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    |octInner f| ≤ ∏ ω : Fin k → Bool, octNorm (f ω) := by
  have hpow : |octInner f| ^ (2 ^ k) ≤ (∏ ω : Fin k → Bool, octNorm (f ω)) ^ (2 ^ k) := by
    rw [← Finset.prod_pow]; simp_rw [octNorm_pow_two_pow hk]
    exact abs_octInner_pow_two_pow_le_prod_octDiag hk f
  exact le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
    (Finset.prod_nonneg fun ω _ ↦ octNorm_nonneg hk (f ω)) hpow

/-- **Gowers–Cauchy–Schwarz inequality** for the octahedral inner product. -/
theorem octInner_le_prod_octNorm (hk : 1 ≤ k) (f : (Fin k → Bool) → (Fin k → V) → ℝ) :
    octInner f ≤ ∏ ω : Fin k → Bool, octNorm (f ω) :=
  (le_abs_self _).trans (abs_octInner_le_prod_octNorm hk f)

/-- Subadditivity (Minkowski / triangle inequality) of the Gowers octahedral norm for `1 ≤ k`. -/
theorem octNorm_add_le (hk : 1 ≤ k) (f g : (Fin k → V) → ℝ) :
    octNorm (f + g) ≤ octNorm f + octNorm g := by
  let h : Bool → (Fin k → V) → ℝ := fun b ↦ if b then g else f
  have hsum (x : Fin k → V) : (f + g) x = ∑ b : Bool, h b x := by simp [h, add_comm]
  have hdiag : octDiag (f + g) = ∑ σ : ((Fin k → Bool) → Bool), octInner (fun ω ↦ h (σ ω)) := by
    rw [octDiag_def, octInner_def]
    have hprod (x₀ x₁ : Fin k → V) : (∏ ω : Fin k → Bool, (f + g) (octTuple x₀ x₁ ω)) =
        ∑ σ : ((Fin k → Bool) → Bool), ∏ ω : Fin k → Bool, h (σ ω) (octTuple x₀ x₁ ω) := by
      simp_rw [hsum]; exact Fintype.prod_sum _
    simp_rw [hprod, Finset.expect_sum_comm]; rfl
  have hpow : (octNorm (f + g)) ^ (2 ^ k) ≤ (octNorm f + octNorm g) ^ (2 ^ k) := by
    rw [octNorm_pow_two_pow hk, hdiag]
    refine (Finset.sum_le_sum fun σ _ ↦ octInner_le_prod_octNorm hk (fun ω ↦ h (σ ω))).trans_eq ?_
    rw [← Fintype.prod_sum (fun _ (b : Bool) ↦ octNorm (h b))]
    have hterm : (∑ b : Bool, octNorm (h b)) = octNorm f + octNorm g := by simp [h, add_comm]
    rw [Finset.prod_congr rfl fun _ _ ↦ hterm, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
    (add_nonneg (octNorm_nonneg hk f) (octNorm_nonneg hk g)) hpow

/-- Positive homogeneity of the Gowers octahedral norm for `1 ≤ k`. -/
theorem octNorm_smul (hk : 1 ≤ k) (c : ℝ) (f : (Fin k → V) → ℝ) :
    octNorm (c • f) = |c| * octNorm f := by
  have heven : Even (2 ^ k) := Even.pow_of_ne_zero even_two (by omega)
  have hdiag : octDiag (c • f) = |c| ^ (2 ^ k) * octDiag f := by
    rw [octDiag_def, octInner_def, octDiag_def, octInner_def]
    have hprod (x₀ x₁ : Fin k → V) : (∏ ω : Fin k → Bool, (c • f) (octTuple x₀ x₁ ω)) =
        |c| ^ (2 ^ k) * ∏ ω : Fin k → Bool, f (octTuple x₀ x₁ ω) := by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, heven.pow_abs]
    simp_rw [hprod, ← Finset.mul_expect]
  have hpow : (octNorm (c • f)) ^ (2 ^ k) = (|c| * octNorm f) ^ (2 ^ k) := by
    rw [octNorm_pow_two_pow hk, hdiag, mul_pow, octNorm_pow_two_pow hk]
  exact (pow_left_inj₀ (octNorm_nonneg hk _)
    (mul_nonneg (abs_nonneg c) (octNorm_nonneg hk f)) (pow_ne_zero k two_ne_zero)).mp hpow

@[simp] theorem octNorm_zero (hk : 1 ≤ k) : octNorm (0 : (Fin k → V) → ℝ) = 0 := by
  simpa using octNorm_smul hk 0 (0 : (Fin k → V) → ℝ)

@[simp] theorem octNorm_neg (hk : 1 ≤ k) (f : (Fin k → V) → ℝ) : octNorm (-f) = octNorm f := by
  simpa using octNorm_smul hk (-1) f

/-- Pointwise `L^∞` bound on `octNorm`: if `|f x| ≤ M` everywhere, then `octNorm f ≤ M`. -/
theorem octNorm_le_of_abs_le (hk : 1 ≤ k) [Nonempty V] {f : (Fin k → V) → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) : octNorm f ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f (Classical.arbitrary _))).trans (hf _)
  have hdiag : octDiag f ≤ M ^ (2 ^ k) := by
    rw [octDiag_def, octInner_def]
    refine Finset.expect_le Finset.univ_nonempty fun x₀ _ ↦
      Finset.expect_le Finset.univ_nonempty fun x₁ _ ↦ (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hf _).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool])
  rw [← octNorm_pow_two_pow hk] at hdiag
  exact le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) hM hdiag

/-- At `k = 1`, `octNorm f` reduces to `|𝔼 x, f x|`. -/
theorem octNorm_one_eq_abs_expect {W : Type*} [Fintype W] (f : (Fin 1 → W) → ℝ) :
    octNorm f = |𝔼 x : Fin 1 → W, f x| := by
  have hdiag : octDiag f = |𝔼 x : Fin 1 → W, f x| ^ 2 := by
    rw [sq_abs, octDiag_def, octInner_def]
    have hprod (x₀ x₁ : Fin 1 → W) : (∏ ω : Fin 1 → Bool, f (octTuple x₀ x₁ ω)) = f x₀ * f x₁ := by
      let heqv : Bool ≃ (Fin 1 → Bool) :=
        ⟨fun b _ ↦ b, fun ω ↦ ω 0, fun _ ↦ rfl,
         fun ω ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
      rw [← heqv.prod_comp, Fintype.prod_bool, mul_comm]
      change f (octTuple x₀ x₁ (fun _ ↦ false)) * f (octTuple x₀ x₁ (fun _ ↦ true)) = f x₀ * f x₁
      rw [octTuple_const_false, octTuple_const_true]
    simp_rw [hprod]; rw [← Fintype.expect_mul_expect, sq]
  have hpow : (octNorm f) ^ (2 ^ 1) = |𝔼 x : Fin 1 → W, f x| ^ (2 ^ 1) := by
    rw [octNorm_pow_two_pow le_rfl, pow_one, hdiag]
  exact (pow_left_inj₀ (octNorm_nonneg le_rfl f) (abs_nonneg _) (by norm_num)).mp hpow

/-- Point separation of the Gowers octahedral norm for `2 ≤ k`: `octNorm f = 0 ↔ f = 0`. -/
@[simp, grind =] theorem octNorm_eq_zero_iff (hk : 2 ≤ k) [Nonempty V] (f : (Fin k → V) → ℝ) :
    octNorm f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ hf ▸ octNorm_zero (by omega)⟩
  classical
  funext z; rw [Pi.zero_apply]
  let ω₀ : Fin k → Bool := fun _ ↦ false
  let g : (Fin k → Bool) → (Fin k → V) → ℝ := fun ω x ↦
    if ω = ω₀ then f x else if ∀ i : Fin k, ω i = false → x i = z i then 1 else 0
  have hinner_prod (x₀ x₁ : Fin k → V) :
      (∏ ω : Fin k → Bool, g ω (octTuple x₀ x₁ ω)) = if x₀ = z then f z else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀)]
    have hhead : g ω₀ (octTuple x₀ x₁ ω₀) = f x₀ := by simp [g, ω₀]
    rw [hhead]; by_cases hx₀ : x₀ = z
    · subst hx₀; simp only [↓reduceIte]
      have hrest : (∏ ω ∈ Finset.univ.erase ω₀, g ω (octTuple x₀ x₁ ω)) = 1 :=
        Finset.prod_eq_one fun ω hω ↦ by
          have hne : ω ≠ ω₀ := Finset.ne_of_mem_erase hω
          have hcond : ∀ i : Fin k, ω i = false → octTuple x₀ x₁ ω i = x₀ i :=
            fun i hi ↦ by simp [octTuple, hi]
          dsimp only [g]; simp only [hne, ↓reduceIte]; split_ifs; rfl
      rw [hrest, mul_one]
    · simp only [hx₀, ↓reduceIte]
      have hex : ∃ i : Fin k, x₀ i ≠ z i := by contrapose! hx₀; exact funext hx₀
      rcases hex with ⟨i, hi⟩
      let i' : Fin k := if (i : ℕ) = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
      have hii' : i ≠ i' := fun heq ↦ by
        have hval := congrArg Fin.val heq; by_cases hi0 : (i : ℕ) = 0 <;> simp [i', hi0] at hval
      let ω₁ : Fin k → Bool := fun j ↦ decide (j = i')
      have hω₁_ne : ω₁ ≠ ω₀ := fun heq ↦ by simpa [ω₁, ω₀] using congrFun heq i'
      have hω₁_i : ω₁ i = false := by simp [ω₁, hii']
      have hgω₁ : g ω₁ (octTuple x₀ x₁ ω₁) = 0 := by
        have hnot : ¬ ∀ j : Fin k, ω₁ j = false → octTuple x₀ x₁ ω₁ j = z j := fun hall ↦ by
          have h1 := hall i hω₁_i
          simp only [octTuple_apply, hω₁_i, Bool.false_eq_true, ↓reduceIte] at h1; exact hi h1
        dsimp only [g]; simp only [hω₁_ne, ↓reduceIte]; split_ifs; rfl
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hω₁_ne, Finset.mem_univ ω₁⟩) hgω₁, mul_zero]
  have hinner : octInner g = f z / ((Fintype.card V : ℝ) ^ k) := by
    rw [octInner_def]; simp_rw [hinner_prod, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq' Finset.univ z]; simp [Fintype.card_fin]
  have hprod_zero : (∏ ω : Fin k → Bool, octNorm (g ω)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ω₀) (by simpa [g, ω₀] using h0)
  have habs := abs_octInner_le_prod_octNorm (by omega : 1 ≤ k) g
  have hdenom : |(Fintype.card V : ℝ) ^ k| = (Fintype.card V : ℝ) ^ k :=
    abs_of_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k)
  rw [hinner, hprod_zero, abs_div, hdenom] at habs
  have hpow_ne : ((Fintype.card V : ℝ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact abs_eq_zero.mp
    ((div_eq_zero_iff.mp (le_antisymm habs (by positivity))).resolve_right hpow_ne)

/-- **Cut-to-octahedral norm bound**: for `2 ≤ k`, `cutNorm (k - 1) f ≤ octNorm f`. -/
theorem cutNorm_pred_le_octNorm (hk : 2 ≤ k) (f : (Fin k → V) → ℝ) :
    cutNorm (k - 1) f ≤ octNorm f := by
  classical
  by_cases hV : Nonempty V
  · rw [cutNorm_le_iff]; intro S
    let ω₁ : Fin k → Bool := fun _ ↦ true
    let trueSet : (Fin k → Bool) → Finset (Fin k) := fun ω ↦ Finset.univ.filter fun j ↦ ω j = true
    let g : (Fin k → Bool) → (Fin k → V) → ℝ := fun ω x ↦
      if ω = ω₁ then f x else if hcard : #(trueSet ω) = k - 1 then
        if (fun j : ↥(trueSet ω) ↦ x j.val) ∈ S ⟨trueSet ω, hcard⟩ then 1 else 0 else 1
    have hcard_ω₁ : #(trueSet ω₁) = k := by simp [trueSet, ω₁]
    have hprod (x₀ x₁ : Fin k → V) : (∏ ω : Fin k → Bool, g ω (octTuple x₀ x₁ ω)) =
        f x₁ * ∏ B : {B : Finset (Fin k) // B.card = k - 1},
          if (fun j : ↥B.val ↦ x₁ j.val) ∈ S B then (1 : ℝ) else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₁)]
      have hhead : g ω₁ (octTuple x₀ x₁ ω₁) = f x₁ := by simp [g, ω₁]
      rw [hhead]; congr 1
      let W := (Finset.univ.erase ω₁).filter fun ω ↦ #(trueSet ω) = k - 1
      have hrest : (∏ ω ∈ Finset.univ.erase ω₁, g ω (octTuple x₀ x₁ ω)) =
          ∏ ω ∈ W, g ω (octTuple x₀ x₁ ω) := by
        refine (Finset.prod_filter_of_ne fun ω hω hne ↦ ?_).symm; by_contra hnc; apply hne
        have hω₁ : ω ≠ ω₁ := Finset.ne_of_mem_erase hω; simp [g, hω₁, hnc]
      rw [hrest]
      let toBlock : ∀ ω ∈ W, {B : Finset (Fin k) // B.card = k - 1} := fun ω hω ↦
        ⟨trueSet ω, (Finset.mem_filter.mp hω).2⟩
      refine Finset.prod_bij toBlock (fun _ _ ↦ Finset.mem_univ _)
        (fun ω_a _ ω_b _ heq ↦ ?_) (fun B _ ↦ ?_) (fun ω hω ↦ ?_)
      · have hset : trueSet ω_a = trueSet ω_b := congrArg Subtype.val heq
        funext j; have hmem_iff := Finset.ext_iff.mp hset j
        simp only [trueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_iff
        cases hja : ω_a j <;> cases hjb : ω_b j <;> simp_all
      · let ωB : Fin k → Bool := fun j ↦ decide (j ∈ B.val)
        have hts : trueSet ωB = B.val := by ext j; simp [trueSet, ωB]
        have hcardB : #(trueSet ωB) = k - 1 := by rw [hts, B.property]
        have hneB : ωB ≠ ω₁ := fun heq ↦ by rw [heq, hcard_ω₁] at hcardB; omega
        exact ⟨ωB, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hneB, Finset.mem_univ ωB⟩, hcardB⟩,
          Subtype.ext hts⟩
      · have hne : ω ≠ ω₁ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hω).1
        have hc : #(trueSet ω) = k - 1 := (Finset.mem_filter.mp hω).2
        have hrestr : (fun j : ↥(trueSet ω) ↦ octTuple x₀ x₁ ω j.val) =
            fun j : ↥(trueSet ω) ↦ x₁ j.val := funext fun j ↦ by
          simp [octTuple, (Finset.mem_filter.mp j.property).2]
        simp only [g, toBlock, hne, ↓reduceIte, hc, ↓reduceDIte, hrestr]
    have hinner : octInner g = 𝔼 x₁ : Fin k → V, f x₁ *
        ∏ B : {B : Finset (Fin k) // B.card = k - 1},
          if (fun j : ↥B.val ↦ x₁ j.val) ∈ S B then (1 : ℝ) else 0 := by
      rw [octInner_def]; simp_rw [hprod]; exact Fintype.expect_const _
    have hprod_norm : (∏ ω : Fin k → Bool, octNorm (g ω)) ≤ octNorm f := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₁)]
      have hhead : octNorm (g ω₁) = octNorm f := by simp [g, ω₁]
      rw [hhead]; refine mul_le_of_le_one_right (octNorm_nonneg (by omega) f) ?_
      refine Finset.prod_le_one₀ (fun ω _ ↦ octNorm_nonneg (by omega) (g ω)) fun ω hω ↦ ?_
      have hne : ω ≠ ω₁ := Finset.ne_of_mem_erase hω
      refine octNorm_le_of_abs_le (by omega) fun x ↦ ?_
      simp only [g, hne, ↓reduceIte]; split_ifs <;> norm_num
    have hgoal : |𝔼 x : Fin k → V, f x * cutCyl (k - 1) S x| = |octInner g| := by rw [hinner]; rfl
    change |𝔼 x : Fin k → V, f x * cutCyl (k - 1) S x| ≤ octNorm f
    rw [hgoal]; exact (abs_octInner_le_prod_octNorm (by omega) g).trans hprod_norm
  · have hemp : IsEmpty (Fin k → V) := by
      rw [not_nonempty_iff] at hV; exact ⟨fun x ↦ hV.false (x ⟨0, by omega⟩)⟩
    have hcut0 : cutNorm (k - 1) f = 0 :=
      le_antisymm ((cutNorm_le_iff _ _).mpr fun _ ↦ by simp [Finset.expect]) (cutNorm_nonneg _ _)
    have hoct0 : octNorm f = 0 := by
      rw [octNorm_def, octDiag_def, octInner_def]
      have hexp0 : (𝔼 x₀ : Fin k → V, 𝔼 x₁ : Fin k → V,
          ∏ ω : Fin k → Bool, f (octTuple x₀ x₁ ω)) = 0 := by simp [Finset.expect]
      rw [hexp0, Real.zero_rpow (by positivity)]
    rw [hcut0, hoct0]
end Octahedral
end Hypergraph

/-! ### Section 5: Squashed octahedra and `d`-deviation -/

namespace TauCeti.UniformHypergraph
section SquashedOctahedron

/-- The `ω`-indexed hyperedge `{(i, ω i) : i < d} ⊔ {j : j < k - d}` of the squashed octahedron. -/
def squashedOctEdge (k d : ℕ) (ω : Fin d → Bool) : Finset ((Fin d × Bool) ⊕ Fin (k - d)) :=
  (Finset.univ.image fun i : Fin d ↦ (Sum.inl (i, ω i) : (Fin d × Bool) ⊕ Fin (k - d))) ∪
    Finset.univ.image (Sum.inr : Fin (k - d) → (Fin d × Bool) ⊕ Fin (k - d))

lemma squashedOctEdge_def (k d : ℕ) (ω : Fin d → Bool) :
    squashedOctEdge k d ω =
      (Finset.univ.image fun i : Fin d ↦ (Sum.inl (i, ω i) : (Fin d × Bool) ⊕ Fin (k - d))) ∪
        Finset.univ.image (Sum.inr : Fin (k - d) → (Fin d × Bool) ⊕ Fin (k - d)) := by rfl

@[simp, grind =] theorem mem_squashedOctEdge_iff {k d : ℕ} {ω : Fin d → Bool}
    {v : (Fin d × Bool) ⊕ Fin (k - d)} : v ∈ squashedOctEdge k d ω ↔
      (∃ i : Fin d, Sum.inl (i, ω i) = v) ∨ ∃ j : Fin (k - d), Sum.inr j = v := by
  simp [squashedOctEdge_def]

/-- Every hyperedge `squashedOctEdge k d ω` has cardinality `k` when `d ≤ k`. -/
@[simp] theorem card_squashedOctEdge {k d : ℕ} (hdk : d ≤ k) (ω : Fin d → Bool) :
    #(squashedOctEdge k d ω) = k := by
  rw [squashedOctEdge_def, Finset.card_union_of_disjoint]
  · have hinj₁ : Function.Injective
        (fun i : Fin d ↦ (Sum.inl (i, ω i) : (Fin d × Bool) ⊕ Fin (k - d))) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [Finset.disjoint_left]; rintro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨_, _, hj⟩; simp at hj

/-- Distinct `ω ∈ {0, 1} ^ d` determine distinct hyperedges `squashedOctEdge k d ω`. -/
theorem squashedOctEdge_injective (k d : ℕ) : Function.Injective (squashedOctEdge k d) := by
  intro ω₁ ω₂ h; funext i
  have hmem : (Sum.inl (i, ω₁ i) : (Fin d × Bool) ⊕ Fin (k - d)) ∈ squashedOctEdge k d ω₂ := by
    rw [← h, mem_squashedOctEdge_iff]; exact Or.inl ⟨i, rfl⟩
  rcases mem_squashedOctEdge_iff.mp hmem with ⟨i', hi'⟩ | ⟨_, hj⟩
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at hi'
    exact hi'.2.symm.trans (congrArg ω₂ hi'.1)
  · simp at hj

/-- The squashed octahedron `Oct_d^{(k)}` on `(Fin d × Bool) ⊕ Fin (k - d)` with `2 ^ d` edges. -/
def squashedOctahedron (k d : ℕ) (hdk : d ≤ k) :
    UniformHypergraph k ((Fin d × Bool) ⊕ Fin (k - d)) where
  edges := Finset.univ.image (squashedOctEdge k d)
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨ω, _, rfl⟩; exact card_squashedOctEdge hdk ω

lemma squashedOctahedron_def (k d : ℕ) (hdk : d ≤ k) :
    (squashedOctahedron k d hdk).edges = Finset.univ.image (squashedOctEdge k d) := by rfl

@[simp, grind =] theorem mem_edges_squashedOctahedron_iff {k d : ℕ} {hdk : d ≤ k}
    {e : Finset ((Fin d × Bool) ⊕ Fin (k - d))} :
    e ∈ (squashedOctahedron k d hdk).edges ↔ ∃ ω : Fin d → Bool, squashedOctEdge k d ω = e := by
  simp [squashedOctahedron_def]

/-- The squashed octahedron `Oct_d^{(k)}` has `2 ^ d` hyperedges. -/
@[simp] theorem card_edges_squashedOctahedron (k d : ℕ) (hdk : d ≤ k) :
    #(squashedOctahedron k d hdk).edges = 2 ^ d := by
  rw [squashedOctahedron_def, Finset.card_image_of_injective _ (squashedOctEdge_injective k d),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
end SquashedOctahedron
end TauCeti.UniformHypergraph

namespace Hypergraph.SymUniform
section Deviation
variable {k : ℕ} {V : Type*} [Fintype V]

/-- The `d`-deviation `dev_d(H)` of a symmetric `k`-uniform tuple hypergraph `H` (`d ≤ k`). -/
noncomputable def deviation (d : ℕ) (hdk : d ≤ k) (H : SymUniform k V) : ℝ :=
  𝔼 x₀ : Fin d → V, 𝔼 x₁ : Fin d → V, 𝔼 y : Fin (k - d) → V, ∏ ω : Fin d → Bool,
    (H.indicator (fun i : Fin k ↦
      if h : (i : ℕ) < d then (if ω ⟨i, h⟩ then x₁ ⟨i, h⟩ else x₀ ⟨i, h⟩)
      else y ⟨(i : ℕ) - d, by omega⟩) - H.edgeDensity)

lemma deviation_def (d : ℕ) (hdk : d ≤ k) (H : SymUniform k V) :
    H.deviation d hdk = 𝔼 x₀ : Fin d → V, 𝔼 x₁ : Fin d → V, 𝔼 y : Fin (k - d) → V,
      ∏ ω : Fin d → Bool, (H.indicator (fun i : Fin k ↦
        if h : (i : ℕ) < d then (if ω ⟨i, h⟩ then x₁ ⟨i, h⟩ else x₀ ⟨i, h⟩)
        else y ⟨(i : ℕ) - d, by omega⟩) - H.edgeDensity) := by rfl

/-- For `1 ≤ d ≤ k`, the `d`-deviation `H.deviation d hdk` is nonnegative. -/
theorem deviation_nonneg {d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (H : SymUniform k V) :
    0 ≤ H.deviation d hdk := by
  rw [deviation_def]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset (Fin d → V)))
    (t := (Finset.univ : Finset (Fin (k - d) → V)))]
  exact Finset.expect_nonneg fun y _ ↦ octDiag_nonneg hd fun z : Fin d → V ↦
    H.indicator (fun i : Fin k ↦
      if h : (i : ℕ) < d then z ⟨i, h⟩ else y ⟨(i : ℕ) - d, by omega⟩) - H.edgeDensity

/-- On a nonempty finite vertex type, `H.deviation d hdk ≤ 1`. -/
theorem deviation_le_one [Nonempty V] {d : ℕ} (hdk : d ≤ k) (H : SymUniform k V) :
    H.deviation d hdk ≤ 1 := by
  rw [deviation_def]
  refine Finset.expect_le Finset.univ_nonempty fun x₀ _ ↦
    Finset.expect_le Finset.univ_nonempty fun x₁ _ ↦
      Finset.expect_le Finset.univ_nonempty fun y _ ↦ (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦
    H.abs_indicator_sub_edgeDensity_le_one _

/-- Homomorphism-density representation `dev_d(H) = t(Oct_d^{(k)}, H - δ(H))`. -/
theorem deviation_eq_weightedHomDensity_squashedOctahedron {d : ℕ} (hdk : d ≤ k)
    (H : SymUniform k V) :
    H.deviation d hdk = weightedHomDensity (TauCeti.UniformHypergraph.squashedOctahedron k d hdk)
      (fun x ↦ H.indicator x - H.edgeDensity) := by
  rw [deviation_def, weightedHomDensity_eq_expect,
    TauCeti.UniformHypergraph.squashedOctahedron_def]
  let U := (Fin d × Bool) ⊕ Fin (k - d)
  let eMap : ((Fin d → V) × (Fin d → V) × (Fin (k - d) → V)) ≃ (U → V) :=
    { toFun := fun p u ↦ match u with
        | Sum.inl (j, b) => if b then p.2.1 j else p.1 j
        | Sum.inr r => p.2.2 r
      invFun := fun ϕ ↦ (fun j ↦ ϕ (Sum.inl (j, false)),
        fun j ↦ ϕ (Sum.inl (j, true)), fun r ↦ ϕ (Sum.inr r))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> rfl
      right_inv := fun ϕ ↦ by funext u; rcases u with ⟨_, _ | _⟩ | _ <;> rfl }
  rw [← Fintype.expect_equiv eMap _ _ fun _ ↦ rfl]
  simp_rw [← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun x₀ _ ↦ Finset.expect_congr rfl fun x₁ _ ↦
    Finset.expect_congr rfl fun y _ ↦ ?_
  rw [Finset.prod_image fun _ _ _ _ h ↦ TauCeti.UniformHypergraph.squashedOctEdge_injective k d h]
  refine Finset.prod_congr rfl fun ω _ ↦ ?_
  let αFun : Fin k → ↥(TauCeti.UniformHypergraph.squashedOctEdge k d ω) := fun i ↦
    if h : (i : ℕ) < d then ⟨Sum.inl (⟨i, h⟩, ω ⟨i, h⟩),
      TauCeti.UniformHypergraph.mem_squashedOctEdge_iff.mpr (Or.inl ⟨⟨i, h⟩, rfl⟩)⟩
    else ⟨Sum.inr ⟨(i : ℕ) - d, by omega⟩,
      TauCeti.UniformHypergraph.mem_squashedOctEdge_iff.mpr
        (Or.inr ⟨⟨(i : ℕ) - d, by omega⟩, rfl⟩)⟩
  have hα_inj : Function.Injective αFun := by
    intro i₁ i₂ h12; have hval := congrArg Subtype.val h12
    by_cases h₁ : (i₁ : ℕ) < d <;> by_cases h₂ : (i₂ : ℕ) < d <;>
      simp only [αFun, h₁, h₂, ↓reduceDIte] at hval
    · exact Fin.ext (congrArg (@Fin.val d) (Prod.mk.inj (Sum.inl.inj hval)).1)
    · simp at hval
    · simp at hval
    · have hsub := congrArg Fin.val (Sum.inr.inj hval)
      exact Fin.ext (by dsimp at hsub; have := i₁.isLt; have := i₂.isLt; omega)
  let α : Fin k ≃ ↥(TauCeti.UniformHypergraph.squashedOctEdge k d ω) :=
    Equiv.ofBijective αFun ((Fintype.bijective_iff_injective_and_card αFun).mpr ⟨hα_inj, by
      rw [Fintype.card_fin, Fintype.card_coe,
        TauCeti.UniformHypergraph.card_squashedOctEdge hdk ω]⟩)
  rw [evalOnFinset_eq_of_equiv H.isSymmetricTupleFun_indicator_sub_edgeDensity α
    (eMap (x₀, x₁, y))]
  congr 2; funext i; change _ = eMap (x₀, x₁, y) (αFun i).val
  by_cases hi : (i : ℕ) < d <;> simp [αFun, hi, eMap]
end Deviation
end Hypergraph.SymUniform

/-! ### Section 6: Concrete non-degenerate witnesses and sharpness checks -/

namespace Hypergraph
section Witnesses

/-- At `k = 1` on `V = Bool`, there exists a nonzero function `f` with `octNorm f = 0`. -/
theorem exists_octNorm_one_eq_zero_and_ne_zero :
    ∃ f : (Fin 1 → Bool) → ℝ, octNorm f = 0 ∧ f ≠ 0 := by
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 else -1
  refine ⟨f, ?_, fun h0 ↦ by have hval := congrFun h0 (fun _ ↦ true); norm_num [f] at hval⟩
  rw [octNorm_one_eq_abs_expect]
  let heqv : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl,
     fun x ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
  have hexp : (𝔼 x : Fin 1 → Bool, f x) = 𝔼 b : Bool, (if b then (1 : ℝ) else -1) :=
    (Fintype.expect_equiv heqv (fun b : Bool ↦ if b then (1 : ℝ) else -1) f fun _ ↦ rfl).symm
  rw [hexp, Fintype.expect_eq_sum_div_card]; norm_num [Fintype.sum_bool]

/-- On `Fin 3`, the complete loop-free `3`-uniform hypergraph embedded into `SymUniform 3 (Fin 3)`
has `6` tuple edges, edge density `2 / 9`, and strictly positive order-`1` discrepancy, order-`2`
discrepancy, and octahedral norm bounded in `(0, 1]`. -/
theorem complete_three_fin_three_discrepancy_and_octNorm_pos :
    let H := (TauCeti.UniformHypergraph.complete 3 (Fin 3)).toSymUniform
    H.edgeCount = 6 ∧ H.edgeDensity = 2 / 9 ∧ 2 / 243 ≤ H.discrepancy 1 ∧
      H.discrepancy 1 ≤ H.discrepancy 2 ∧
      H.discrepancy 2 ≤ octNorm (fun x ↦ H.indicator x - H.edgeDensity) ∧
      octNorm (fun x ↦ H.indicator x - H.edgeDensity) ≤ 1 := by
  intro H
  have hcount : H.edgeCount = 6 := by
    rw [TauCeti.UniformHypergraph.edgeCount_toSymUniform,
      TauCeti.UniformHypergraph.card_edges_complete]; decide
  have hdens : H.edgeDensity = 2 / 9 := by rw [SymUniform.edgeDensity_def, hcount]; norm_num
  have hdisc1 : 2 / 243 ≤ H.discrepancy 1 := by
    rw [SymUniform.discrepancy_def]
    let S : ∀ B : {B : Finset (Fin 3) // B.card = 1}, Set (↥B.val → Fin 3) :=
      fun B ↦ {z | ∀ j : ↥B.val, z j = 0}
    refine le_trans ?_ (le_cutNorm 1 (fun x ↦ H.indicator x - H.edgeDensity) S)
    change (2 / 243 : ℝ) ≤ |𝔼 x : Fin 3 → Fin 3, (H.indicator x - H.edgeDensity) * cutCyl 1 S x|
    have hprod (x : Fin 3 → Fin 3) : cutCyl 1 S x = if x = (fun _ ↦ 0) then 1 else 0 := by
      simp only [cutCyl]; by_cases hx : x = fun _ ↦ 0
      · subst hx; simp only [↓reduceIte]
        have h1 : (∏ B : {B : Finset (Fin 3) // B.card = 1},
            if (fun _ : ↥B.val ↦ (0 : Fin 3)) ∈ S B then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun B _ ↦ by
            have hm : (fun _ : ↥B.val ↦ (0 : Fin 3)) ∈ S B := fun _ ↦ rfl; simp [hm]
        convert h1
      · simp only [hx, ↓reduceIte]
        have hex : ∃ i : Fin 3, x i ≠ 0 := by contrapose! hx; exact funext hx
        rcases hex with ⟨i, hi⟩
        let Bᵢ : {B : Finset (Fin 3) // B.card = 1} := ⟨{i}, Finset.card_singleton i⟩
        have hnot : (fun j : ↥Bᵢ.val ↦ x j.val) ∉ S Bᵢ :=
          fun hS ↦ hi (hS ⟨i, Finset.mem_singleton_self i⟩)
        have h0 : (∏ B : {B : Finset (Fin 3) // B.card = 1},
            if (fun j : ↥B.val ↦ x j.val) ∈ S B then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ Bᵢ) (by simp [hnot])
        convert h0
    simp_rw [hprod, mul_ite, mul_one, mul_zero]
    rw [Fintype.expect_eq_sum_div_card,
      Finset.sum_ite_eq' Finset.univ (fun _ : Fin 3 ↦ (0 : Fin 3))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hind0 : H.indicator (fun _ ↦ 0) = 0 := by
      refine SymUniform.indicator_of_notMem ?_
      rw [TauCeti.UniformHypergraph.mem_edgeSet_toSymUniform_iff]
      rintro ⟨hinj, _⟩; have h01 : (0 : Fin 3) = 1 := hinj rfl; omega
    rw [hind0, hdens, Fintype.card_fun, Fintype.card_fin]; norm_num
  refine ⟨hcount, hdens, hdisc1, H.discrepancy_mono (by omega) (by omega), ?_,
    octNorm_le_of_abs_le (by omega) H.abs_indicator_sub_edgeDensity_le_one⟩
  rw [SymUniform.discrepancy_def]; exact cutNorm_pred_le_octNorm (by omega) _
end Witnesses
end Hypergraph
