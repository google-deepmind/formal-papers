module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Basic

/-!
# Simplicial Chains, Join Acyclicity, and Barycentric Subdivision

This module develops finite ordered simplicial chain algebra over an arbitrary ring `R`, together
with the `n`-fold join `(ZMod p)^{*n}`, its reduced acyclicity, and its equivariant barycentric
subdivision:

1. Generic ordered simplicial chain complexes over any `[Ring R]` and universe-polymorphic vertex
   types (`PaperLib.Combinatorics.Hypergraph.SimplicialChain.SimpChain`, `simpBdry`, `simpAug`,
   `simpMap`) with `∂ ∘ ∂ = 0`, `ε ∘ ∂ = 0`, and chain-map naturality.
2. The `n`-fold join `(ZMod p)^{*n}` (`JoinChain`, `joinBdry`, `joinAug`, `joinShift`) and its
   reduced acyclicity up to dimension `n - 2` (`join_acyclic_zero`, `join_acyclic_succ`).
3. The equivariant barycentric subdivision chain map (`barycentricSubdiv`) into the order complex
   of the join face poset (`JoinOrderChain`, `joinOrderBdry`, `joinOrderAug`, `joinOrderShift`).

Legacy `ZMod`-namespaced specializations (`ZMod.SimpChain`, `ZMod.ChainA`, `ZMod.ChainB`,
`ZMod.sdA`, etc.) are preserved for downstream compatibility.

## References

* Saeed Shaebani, *Concerning Two Conjectures of Frick and Jafari*, arXiv:2206.00836 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.Hypergraph.SimplicialChain

/-! ### Generic Simplicial Chain Engine over an Arbitrary Ring -/

section GenericSimpChain

/-- Dependent subtype of `(k + 1)`-tuples in `W` satisfying the simplex predicate `P k`. -/
abbrev SimpTuple {W : Type*} (P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop) (k : ℕ) : Type _ :=
  {u : Fin (k + 1) → W // P k u}

/-- Formal `R`-linear combinations of `k`-simplices satisfying `P k`. -/
abbrev SimpChain (R : Type*) [Zero R] {W : Type*}
    (P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop) (k : ℕ) : Type _ :=
  SimpTuple P k →₀ R

/-- Deleting the `r`-th vertex of a `(k + 1)`-simplex yields a `k`-simplex. -/
@[expose] def simpFace {W : Type*} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    {k : ℕ} (r : Fin (k + 2)) (u : SimpTuple P (k + 1)) : SimpTuple P k :=
  ⟨u.val ∘ r.succAbove, hP r u.property⟩

@[simp, grind =]
lemma coe_simpFace {W : Type*} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    {k : ℕ} (r : Fin (k + 2)) (u : SimpTuple P (k + 1)) :
    (simpFace hP r u).val = u.val ∘ r.succAbove :=
  rfl

/-- Simplicial boundary linear map `∂_k : SimpChain R P (k + 1) →ₗ[R] SimpChain R P k`. -/
noncomputable def simpBdry (R : Type*) [Ring R] {W : Type*}
    {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    (k : ℕ) : SimpChain R P (k + 1) →ₗ[R] SimpChain R P k :=
  Finsupp.linearCombination R fun u ↦
    ∑ r : Fin (k + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (simpFace hP r u) (1 : R)

/-- Simplicial augmentation linear functional `ε : SimpChain R P 0 →ₗ[R] R`. -/
noncomputable def simpAug (R : Type*) [Ring R] {W : Type*}
    (P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop) : SimpChain R P 0 →ₗ[R] R :=
  Finsupp.linearCombination R fun _ ↦ (1 : R)

/-- Action of `simpBdry` on a single basis simplex. -/
lemma simpBdry_single {R : Type*} [Ring R] {W : Type*} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    {k : ℕ} (u : SimpTuple P (k + 1)) (c : R) :
    simpBdry R hP k (Finsupp.single u c) =
      c • ∑ r : Fin (k + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (simpFace hP r u) (1 : R) := by
  simp [simpBdry]

/-- Action of `simpAug` on a single `0`-simplex. -/
@[simp, grind =]
lemma simpAug_single {R : Type*} [Ring R] {W : Type*} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (u : SimpTuple P 0) (c : R) :
    simpAug R P (Finsupp.single u c) = c := by
  simp [simpAug]

/-- The augmentation vanishes on boundaries: `ε ∘ ∂_0 = 0`. -/
lemma simpAug_comp_simpBdry (R : Type*) [Ring R] {W : Type*}
    {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove)) :
    (simpAug R P).comp (simpBdry R hP 0) = 0 := by
  refine Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  simp [simpBdry_single, Fin.sum_univ_two, simpAug_single]

/-- The simplicial boundary squares to zero: `∂_k ∘ ∂_{k + 1} = 0`. -/
lemma simpBdry_comp_simpBdry (R : Type*) [Ring R] {W : Type*}
    {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    (k : ℕ) :
    (simpBdry R hP k).comp (simpBdry R hP (k + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, simpBdry_single,
    map_sum, map_smul, Finset.smul_sum, smul_smul, one_mul, ← pow_add, ← Finset.sum_product']
  let term : Fin (k + 3) × Fin (k + 2) → SimpChain R P k := fun q ↦
    (-1 : R) ^ ((q.1 : ℕ) + (q.2 : ℕ)) •
      Finsupp.single (simpFace hP q.2 (simpFace hP q.1 u)) (1 : R)
  change ∑ q ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))), term q = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (k + 3) × Fin (k + 2) ↦
    q.1 ≤ q.2.castSucc)]
  let φ : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun q ↦
    if h : q.1 ≤ q.2.castSucc then (q.2.succ, ⟨q.1.val, Nat.lt_of_le_of_lt h q.2.isLt⟩)
    else (q.2.castSucc, ⟨q.1.val - 1, by omega⟩)
  have hφ_pos : ∀ {q : Fin (k + 3) × Fin (k + 2)} (hq : q.1 ≤ q.2.castSucc),
      φ q = (q.2.succ, ⟨q.1.val, Nat.lt_of_le_of_lt hq q.2.isLt⟩) := fun hq ↦ by
    dsimp only [φ]; exact dite_eq_left hq
  have hbij : ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 3) × Fin (k + 2) ↦
        ¬ q.1 ≤ q.2.castSucc), term q =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 3) × Fin (k + 2) ↦
        q.1 ≤ q.2.castSucc), term (φ q) := by
    refine (Finset.sum_nbij φ ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro q hq
      have hle : q.1 ≤ q.2.castSucc := (Finset.mem_filter.mp hq).2
      have hval : (q.1 : ℕ) ≤ (q.2 : ℕ) := hle
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hφ_pos hle, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; dsimp only; omega
    · intro q₁ hq₁ q₂ hq₂ heq
      have h₁ : q₁.1 ≤ q₁.2.castSucc := (Finset.mem_filter.mp hq₁).2
      have h₂ : q₂.1 ≤ q₂.2.castSucc := (Finset.mem_filter.mp hq₂).2
      rw [hφ_pos h₁, hφ_pos h₂] at heq
      simp only [Prod.mk.injEq, Fin.succ_inj, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.2) heq.1
    · intro q hq
      have hgt : ¬ q.1 ≤ q.2.castSucc := (Finset.mem_filter.mp hq).2
      have hlt : q.2.val < q.1.val := by simpa [Fin.le_iff_val_le_val] using hgt
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have hlt2 : q.1.val - 1 < k + 2 := by omega
      have hle' : q.2.castSucc ≤ (⟨q.1.val - 1, hlt2⟩ : Fin (k + 2)).castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega
      refine ⟨(q.2.castSucc, ⟨q.1.val - 1, hlt2⟩), ?_, ?_⟩
      · simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hle'
      · rw [hφ_pos hle']; exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hle : q.1 ≤ q.2.castSucc := (Finset.mem_filter.mp hq).2
  have hface : simpFace hP (φ q).2 (simpFace hP (φ q).1 u) =
      simpFace hP q.2 (simpFace hP q.1 u) := by
    refine Subtype.ext (funext fun m ↦ ?_)
    simp only [simpFace, Function.comp_apply]; rw [hφ_pos hle]; grind [Fin.succAbove]
  have hexp : ((φ q).1 : ℕ) + ((φ q).2 : ℕ) = ((q.1 : ℕ) + (q.2 : ℕ)) + 1 := by
    rw [hφ_pos hle, Fin.val_succ]; dsimp only; omega
  simp only [term, hface, hexp, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]

/-- Simplicial chain map induced by a vertex map preserving simplex predicates. -/
noncomputable def simpMap (R : Type*) [Ring R] {W₁ W₂ : Type*}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u))
    (k : ℕ) : SimpChain R P₁ k →ₗ[R] SimpChain R P₂ k :=
  Finsupp.linearCombination R fun u ↦ Finsupp.single ⟨f ∘ u.val, hf u.property⟩ (1 : R)

/-- Action of `simpMap` on a single basis simplex. -/
lemma simpMap_single {R : Type*} [Ring R] {W₁ W₂ : Type*}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u))
    {k : ℕ} (u : SimpTuple P₁ k) (c : R) :
    simpMap R f hf k (Finsupp.single u c) = Finsupp.single ⟨f ∘ u.val, hf u.property⟩ c := by
  simp [simpMap]

/-- `simpMap` preserves augmentation: `ε₂ ∘ f_* = ε₁`. -/
lemma simpAug_comp_simpMap (R : Type*) [Ring R] {W₁ W₂ : Type*}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u)) :
    (simpAug R P₂).comp (simpMap R f hf 0) = simpAug R P₁ := by
  refine Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  simp [simpMap_single, simpAug_single]

/-- `simpMap` commutes with `simpBdry`. -/
lemma simpBdry_comp_simpMap (R : Type*) [Ring R] {W₁ W₂ : Type*}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (hP₁ : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W₁},
      P₁ (k + 1) u → P₁ k (u ∘ r.succAbove))
    (hP₂ : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W₂},
      P₂ (k + 1) u → P₂ k (u ∘ r.succAbove))
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u)) (k : ℕ) :
    (simpBdry R hP₂ k).comp (simpMap R f hf (k + 1)) =
      (simpMap R f hf k).comp (simpBdry R hP₁ k) := by
  refine Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpMap_single, simpBdry_single,
    one_smul, map_sum, map_smul, simpFace, Function.comp_assoc]

end GenericSimpChain

end PaperLib.Combinatorics.Hypergraph.SimplicialChain

namespace ZMod

/-! ### Generic Simplicial Chain Engine over `ZMod p` -/

section SimpChain

/-- Dependent subtype of `(k + 1)`-tuples in `W` satisfying the simplex predicate `P k`. -/
abbrev SimpTuple {W : Type} (P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop) (k : ℕ) : Type :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.SimpTuple P k

/-- Formal `ZMod p`-linear combinations of `k`-simplices satisfying `P k`. -/
abbrev SimpChain (p : ℕ) {W : Type}
    (P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop) (k : ℕ) : Type :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.SimpChain (ZMod p) P k

/-- Deleting the `r`-th vertex of a `(k + 1)`-simplex yields a `k`-simplex. -/
@[expose] def simpFace {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    {k : ℕ} (r : Fin (k + 2)) (u : SimpTuple P (k + 1)) : SimpTuple P k :=
  ⟨u.val ∘ r.succAbove, hP r u.property⟩

@[simp, grind =]
lemma coe_simpFace {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    {k : ℕ} (r : Fin (k + 2)) (u : SimpTuple P (k + 1)) :
    (simpFace hP r u).val = u.val ∘ r.succAbove :=
  rfl

/-- Simplicial boundary linear map `∂_k : SimpChain p P (k + 1) →ₗ[ZMod p] SimpChain p P k`. -/
noncomputable def simpBdry (p : ℕ) {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    (k : ℕ) : SimpChain p P (k + 1) →ₗ[ZMod p] SimpChain p P k :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpBdry (ZMod p) hP k

/-- Simplicial augmentation linear functional `ε : SimpChain p P 0 →ₗ[ZMod p] ZMod p`. -/
noncomputable def simpAug (p : ℕ) {W : Type}
    (P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop) : SimpChain p P 0 →ₗ[ZMod p] ZMod p :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpAug (ZMod p) P

/-- Action of `ZMod.simpBdry` on a single basis simplex. -/
lemma simpBdry_single {p : ℕ} {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    {k : ℕ} (u : SimpTuple P (k + 1)) (c : ZMod p) :
    simpBdry p hP k (Finsupp.single u c) =
      c • ∑ r : Fin (k + 2), (-1 : ZMod p) ^ (r : ℕ) • Finsupp.single (simpFace hP r u) 1 :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpBdry_single hP u c

/-- Action of `ZMod.simpAug` on a single `0`-simplex. -/
@[simp, grind =]
lemma simpAug_single {p : ℕ} {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (u : SimpTuple P 0) (c : ZMod p) :
    simpAug p P (Finsupp.single u c) = c :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpAug_single u c

/-- The augmentation vanishes on boundaries: `ε ∘ ∂_0 = 0`. -/
lemma simpAug_comp_simpBdry (p : ℕ) {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove)) :
    (simpAug p P).comp (simpBdry p hP 0) = 0 :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpAug_comp_simpBdry (ZMod p) hP

/-- The simplicial boundary squares to zero: `∂_k ∘ ∂_{k + 1} = 0`. -/
lemma simpBdry_comp_simpBdry (p : ℕ) {W : Type} {P : ∀ k : ℕ, (Fin (k + 1) → W) → Prop}
    (hP : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W}, P (k + 1) u → P k (u ∘ r.succAbove))
    (k : ℕ) :
    (simpBdry p hP k).comp (simpBdry p hP (k + 1)) = 0 :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpBdry_comp_simpBdry (ZMod p) hP k

/-- Simplicial chain map induced by a vertex map preserving simplex predicates. -/
noncomputable def simpMap (p : ℕ) {W₁ W₂ : Type}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u))
    (k : ℕ) : SimpChain p P₁ k →ₗ[ZMod p] SimpChain p P₂ k :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpMap (ZMod p) f hf k

/-- Action of `ZMod.simpMap` on a single basis simplex. -/
lemma simpMap_single {p : ℕ} {W₁ W₂ : Type}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u))
    {k : ℕ} (u : SimpTuple P₁ k) (c : ZMod p) :
    simpMap p f hf k (Finsupp.single u c) = Finsupp.single ⟨f ∘ u.val, hf u.property⟩ c :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpMap_single f hf u c

/-- `ZMod.simpMap` commutes with `ZMod.simpBdry`. -/
lemma simpBdry_comp_simpMap (p : ℕ) {W₁ W₂ : Type}
    {P₁ : ∀ k : ℕ, (Fin (k + 1) → W₁) → Prop}
    {P₂ : ∀ k : ℕ, (Fin (k + 1) → W₂) → Prop}
    (hP₁ : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W₁},
      P₁ (k + 1) u → P₁ k (u ∘ r.succAbove))
    (hP₂ : ∀ {k : ℕ} (r : Fin (k + 2)) {u : Fin (k + 2) → W₂},
      P₂ (k + 1) u → P₂ k (u ∘ r.succAbove))
    (f : W₁ → W₂) (hf : ∀ {k : ℕ} {u : Fin (k + 1) → W₁}, P₁ k u → P₂ k (f ∘ u)) (k : ℕ) :
    (simpBdry p hP₂ k).comp (simpMap p f hf (k + 1)) =
      (simpMap p f hf k).comp (simpBdry p hP₁ k) :=
  PaperLib.Combinatorics.Hypergraph.SimplicialChain.simpBdry_comp_simpMap (ZMod p) hP₁ hP₂ f hf k

end SimpChain

/-! ### Source Join Complex `(ZMod p)^{*n}` and Reduced Acyclicity -/

section SourceJoin

/-- Vertices of the `n`-fold join `(ZMod p)^{*n}`: pairs `(coord, groupElement)`. -/
abbrev JoinVert (p n : ℕ) : Type := Fin n × ZMod p

/-- Free `ZMod p`-shift action on vertices of the `n`-fold join `(ZMod p)^{*n}`. -/
@[expose] def shiftJoinVert {p n : ℕ} (g : ZMod p) (v : JoinVert p n) : JoinVert p n :=
  (v.1, g + v.2)

@[simp, grind =]
lemma shiftJoinVert_mk {p n : ℕ} (g : ZMod p) (i : Fin n) (a : ZMod p) :
    shiftJoinVert g (i, a) = (i, g + a) :=
  rfl

/-- Simplex predicate for the `n`-fold join `(ZMod p)^{*n}`: at most one group element per
coordinate. -/
@[expose] def IsJoinSimplex {p n : ℕ} (S : Finset (JoinVert p n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x.2 = y.2

/-- Face poset of nonempty simplices of the `n`-fold join `(ZMod p)^{*n}`. -/
abbrev JoinPoset (p n : ℕ) : Type :=
  {S : Finset (JoinVert p n) // S.Nonempty ∧ IsJoinSimplex S}

/-- `ZMod p`-shift action on `ZMod.JoinPoset p n`. -/
@[expose] def shiftJoinPoset {p n : ℕ} (g : ZMod p) (S : JoinPoset p n) : JoinPoset p n := by
  classical
  refine ⟨S.val.image (shiftJoinVert g), S.property.1.image _, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
  simp only [shiftJoinVert] at hxy ⊢
  rw [S.property.2 x₀ hx₀ y₀ hy₀ hxy]

@[simp, grind =]
lemma mem_shiftJoinPoset_iff {p n : ℕ} (g : ZMod p) (S : JoinPoset p n) (i : Fin n) (b : ZMod p) :
    (i, b) ∈ (shiftJoinPoset g S).val ↔ (i, b - g) ∈ S.val := by
  classical
  simp only [shiftJoinPoset, Finset.mem_image]
  constructor
  · rintro ⟨⟨i', a⟩, hmem, heq⟩
    simp only [shiftJoinVert_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simpa [add_sub_cancel_left] using hmem
  · intro hmem
    exact ⟨(i, b - g), hmem, by simp⟩

/-- Ordered simplex predicate on `JoinVert p n` with strictly increasing coordinates. -/
@[expose] def StrictJoinPred (p n : ℕ) (k : ℕ) (u : Fin (k + 1) → JoinVert p n) : Prop :=
  StrictMono (fun r ↦ (u r).1)

/-- Face preservation for `ZMod.StrictJoinPred`. -/
lemma strictJoinPred_face {p n k : ℕ} (r : Fin (k + 2))
    {u : Fin (k + 2) → JoinVert p n} (hu : StrictJoinPred p n (k + 1) u) :
    StrictJoinPred p n k (u ∘ r.succAbove) :=
  hu.comp (Fin.strictMono_succAbove r)

/-- Ordered `k`-simplices of the `n`-fold join `(ZMod p)^{*n}`. -/
abbrev StrictJoinSimplex (p n k : ℕ) : Type := SimpTuple (StrictJoinPred p n) k

/-- `k`-chains of the `n`-fold join `(ZMod p)^{*n}` with `ZMod p` coefficients. -/
abbrev ChainA (p n k : ℕ) : Type := SimpChain p (StrictJoinPred p n) k

/-- Boundary map on `ZMod.ChainA`. -/
noncomputable def bdryA (p n k : ℕ) : ChainA p n (k + 1) →ₗ[ZMod p] ChainA p n k :=
  simpBdry p strictJoinPred_face k

/-- Action of `ZMod.bdryA` on a single basis simplex. -/
lemma bdryA_single {p n k : ℕ} (u : StrictJoinSimplex p n (k + 1)) (c : ZMod p) :
    bdryA p n k (Finsupp.single u c) =
      c • ∑ r : Fin (k + 2), (-1 : ZMod p) ^ (r : ℕ) •
        Finsupp.single (simpFace strictJoinPred_face r u) 1 :=
  simpBdry_single strictJoinPred_face u c

/-- Augmentation map on `ZMod.ChainA p n 0`. -/
noncomputable def augA (p n : ℕ) : ChainA p n 0 →ₗ[ZMod p] ZMod p :=
  simpAug p (StrictJoinPred p n)

/-- Action of `ZMod.augA` on a single `0`-simplex. -/
@[simp, grind =]
lemma augA_single {p n : ℕ} (u : StrictJoinSimplex p n 0) (c : ZMod p) :
    augA p n (Finsupp.single u c) = c :=
  simpAug_single u c

/-- Shift invariance of `ZMod.StrictJoinPred`. -/
lemma strictJoinPred_shift {p n k : ℕ} (g : ZMod p) {u : Fin (k + 1) → JoinVert p n}
    (hu : StrictJoinPred p n k u) : StrictJoinPred p n k (shiftJoinVert g ∘ u) := hu

/-- `ZMod p`-shift action on `ZMod.ChainA p n k`. -/
noncomputable def shiftA {p n : ℕ} (g : ZMod p) (k : ℕ) :
    ChainA p n k →ₗ[ZMod p] ChainA p n k :=
  simpMap p (shiftJoinVert g) (strictJoinPred_shift g) k

/-- Action of `ZMod.shiftA` on a single basis simplex. -/
lemma shiftA_single {p n k : ℕ} (g : ZMod p) (u : StrictJoinSimplex p n k) (c : ZMod p) :
    shiftA g k (Finsupp.single u c) =
      Finsupp.single ⟨shiftJoinVert g ∘ u.val, strictJoinPred_shift g u.property⟩ c :=
  simpMap_single (shiftJoinVert g) (strictJoinPred_shift g) u c

/-- `ZMod.augA` is invariant under `ZMod.shiftA`. -/
@[simp]
lemma augA_shiftA {p n : ℕ} (g : ZMod p) (x : ChainA p n 0) :
    augA p n (shiftA g 0 x) = augA p n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c => rw [shiftA, simpMap_single, augA_single, augA_single]

/-- `ZMod.bdryA` commutes with `ZMod.shiftA`. -/
lemma bdryA_shiftA {p n k : ℕ} (g : ZMod p) (x : ChainA p n (k + 1)) :
    bdryA p n k (shiftA g (k + 1) x) = shiftA g k (bdryA p n k x) :=
  LinearMap.congr_fun
    (simpBdry_comp_simpMap p strictJoinPred_face strictJoinPred_face (shiftJoinVert g)
      (strictJoinPred_shift g) k) x

/-- Zero shift acts as the identity on `ZMod.ChainA`. -/
@[simp]
lemma shiftA_zero {p n : ℕ} (k : ℕ) (x : ChainA p n k) : shiftA (0 : ZMod p) k x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    rw [shiftA, simpMap_single]
    exact congrArg (fun z ↦ Finsupp.single z c)
      (Subtype.ext (funext fun r ↦ Prod.ext rfl (zero_add _)))

/-- Additive action law for `ZMod.shiftA`. -/
lemma shiftA_add {p n : ℕ} (g h : ZMod p) (k : ℕ) (x : ChainA p n k) :
    shiftA (g + h) k x = shiftA g k (shiftA h k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    simp only [shiftA, simpMap_single]
    exact congrArg (fun z ↦ Finsupp.single z c)
      (Subtype.ext (funext fun r ↦ Prod.ext rfl (add_assoc _ _ _)))

/-- `ZMod.augA` vanishes on boundaries in `ZMod.ChainA`. -/
lemma augA_bdryA {p n : ℕ} (x : ChainA p n 1) : augA p n (bdryA p n 0 x) = 0 :=
  LinearMap.congr_fun (simpAug_comp_simpBdry p strictJoinPred_face) x

/-- `ZMod.bdryA` squares to zero. -/
lemma bdryA_bdryA {p n k : ℕ} (x : ChainA p n (k + 2)) :
    bdryA p n k (bdryA p n (k + 1) x) = 0 :=
  LinearMap.congr_fun (simpBdry_comp_simpBdry p strictJoinPred_face k) x

/-- Canonical `0`-simplex of `ZMod.ChainA p n 0` at coordinate `i` and group element `a`. -/
@[expose] def mkStrictJoinZero {p n : ℕ} (v : JoinVert p n) : StrictJoinSimplex p n 0 :=
  ⟨fun _ ↦ v, fun _ _ hrs ↦ absurd hrs (by omega)⟩

private def inclVJ {p m : ℕ} (v : JoinVert p m) : JoinVert p (m + 1) := (v.1.castSucc, v.2)

private lemma strictJoinPred_incl {p m k : ℕ} {u : Fin (k + 1) → JoinVert p m}
    (hu : StrictJoinPred p m k u) : StrictJoinPred p (m + 1) k (inclVJ ∘ u) :=
  (Fin.strictMono_castSucc (n := m)).comp hu

private noncomputable def inclA (p m k : ℕ) : ChainA p m k →ₗ[ZMod p] ChainA p (m + 1) k :=
  simpMap p inclVJ strictJoinPred_incl k

private lemma inclA_single {p m k : ℕ} (w : StrictJoinSimplex p m k) (c : ZMod p) :
    inclA p m k (Finsupp.single w c) =
      Finsupp.single ⟨inclVJ ∘ w.val, strictJoinPred_incl w.property⟩ c :=
  simpMap_single inclVJ strictJoinPred_incl w c

private lemma bdryA_inclA {p m k : ℕ} (x : ChainA p m (k + 1)) :
    bdryA p (m + 1) k (inclA p m (k + 1) x) = inclA p m k (bdryA p m k x) :=
  LinearMap.congr_fun
    (simpBdry_comp_simpMap p strictJoinPred_face strictJoinPred_face inclVJ strictJoinPred_incl k) x

private def lastVert (p m : ℕ) (a : ZMod p) : StrictJoinSimplex p (m + 1) 0 :=
  mkStrictJoinZero (Fin.last m, a)

private def coneJoinSimplex {p m k : ℕ} (a : ZMod p) (w : StrictJoinSimplex p m k) :
    StrictJoinSimplex p (m + 1) (k + 1) := by
  refine ⟨Fin.snoc (inclVJ ∘ w.val) (Fin.last m, a), fun r s hrs ↦ ?_⟩
  induction s using Fin.lastCases with
  | last =>
    rcases Fin.exists_castSucc_eq.mpr hrs.ne with ⟨r₀, rfl⟩
    simp [Fin.snoc_castSucc, Fin.snoc_last, inclVJ, Fin.castSucc_lt_last]
  | cast s₀ =>
    rcases Fin.exists_castSucc_eq.mpr (lt_trans hrs (Fin.castSucc_lt_last s₀)).ne with ⟨r₀, rfl⟩
    simpa [Fin.snoc_castSucc, inclVJ] using w.property (Fin.castSucc_lt_castSucc_iff.mp hrs)

private noncomputable def coneJoinLin (p m k : ℕ) (a : ZMod p) :
    ChainA p m k →ₗ[ZMod p] ChainA p (m + 1) (k + 1) :=
  Finsupp.linearCombination (ZMod p) fun w ↦ Finsupp.single (coneJoinSimplex a w) 1

private lemma coneJoinLin_single {p m k : ℕ} (a : ZMod p) (w : StrictJoinSimplex p m k)
    (c : ZMod p) :
    coneJoinLin p m k a (Finsupp.single w c) = Finsupp.single (coneJoinSimplex a w) c := by
  simp [coneJoinLin]

private lemma bdryA_coneJoinLin_zero {p m : ℕ} (a : ZMod p) (x : ChainA p m 0) :
    bdryA p (m + 1) 0 (coneJoinLin p m 0 a x) =
      augA p m x • Finsupp.single (lastVert p m a) 1 - inclA p m 0 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, add_smul, hx₁, hx₂, sub_add_sub_comm]
  | single w c =>
    rw [coneJoinLin_single, bdryA_single, augA_single, inclA_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Finsupp.smul_single', mul_one, ← sub_eq_add_neg, smul_sub]
    congr 2; refine Subtype.ext (funext fun r ↦ ?_); fin_cases r; simp [simpFace, coneJoinSimplex]

private lemma coneJoinSimplex_face_castSucc {p m e : ℕ} (a : ZMod p)
    (w : StrictJoinSimplex p m (e + 1)) (j : Fin (e + 2)) :
    simpFace strictJoinPred_face j.castSucc (coneJoinSimplex a w) =
      coneJoinSimplex a (simpFace strictJoinPred_face j w) := by
  refine Subtype.ext (funext fun r ↦ ?_)
  induction r using Fin.lastCases with
  | last =>
    have hle : j.castSucc ≤ (Fin.last (e + 1)).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]; omega
    simp only [simpFace, Function.comp_apply]
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last]; simp [coneJoinSimplex]
  | cast r₀ =>
    by_cases hrj : r₀.castSucc < j
    · simp only [simpFace, Function.comp_apply]
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hrj)]
      simp only [coneJoinSimplex, Fin.snoc_castSucc, Function.comp_apply]
      rw [Fin.succAbove_of_castSucc_lt _ _ hrj]
    · have hle : j ≤ r₀.castSucc := Fin.not_lt.mp hrj
      simp only [simpFace, Function.comp_apply]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle),
        ← Fin.castSucc_succ]
      simp only [coneJoinSimplex, Fin.snoc_castSucc, Function.comp_apply]
      rw [Fin.succAbove_of_le_castSucc _ _ hle]

private lemma coneJoinSimplex_face_last {p m e : ℕ} (a : ZMod p)
    (w : StrictJoinSimplex p m (e + 1)) :
    simpFace strictJoinPred_face (Fin.last (e + 2)) (coneJoinSimplex a w) =
      ⟨inclVJ ∘ w.val, strictJoinPred_incl w.property⟩ :=
  Subtype.ext (funext fun _ ↦ by simp [simpFace, coneJoinSimplex])

private lemma bdryA_coneJoinLin_succ {p m e : ℕ} (a : ZMod p) (x : ChainA p m (e + 1)) :
    bdryA p (m + 1) (e + 1) (coneJoinLin p m (e + 1) a x) =
      coneJoinLin p m e a (bdryA p m e x) + (-1 : ZMod p) ^ (e + 2) • inclA p m (e + 1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, hx₁, hx₂, smul_add]; abel_nf
  | single w c =>
    rw [coneJoinLin_single, bdryA_single, bdryA_single, inclA_single, map_smul, map_sum,
      Fin.sum_univ_castSucc, smul_add]
    congr 1
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, coneJoinLin_single, Fin.val_castSucc, smul_smul, smul_smul,
        coneJoinSimplex_face_castSucc]
    · rw [Fin.val_last, smul_smul, coneJoinSimplex_face_last,
        Finsupp.smul_single', Finsupp.smul_single', mul_comm c, mul_one]

private noncomputable def projIncl (p m k : ℕ) :
    ChainA p (m + 1) k →ₗ[ZMod p] ChainA p m k := by
  classical
  refine Finsupp.linearCombination (ZMod p) fun u ↦
    if h : (u.val (Fin.last k)).1 < Fin.last m then
      Finsupp.single ⟨fun r ↦ (⟨(u.val r).1.val,
        Nat.lt_of_le_of_lt (u.property.monotone (Fin.le_last r)) h⟩, (u.val r).2),
        fun _ _ hrs ↦ u.property hrs⟩ 1
    else 0

private noncomputable def projCone (p m k : ℕ) (a : ZMod p) :
    ChainA p (m + 1) (k + 1) →ₗ[ZMod p] ChainA p m k := by
  classical
  refine Finsupp.linearCombination (ZMod p) fun u ↦
    if h : u.val (Fin.last (k + 1)) = (Fin.last m, a) then
      Finsupp.single ⟨fun r ↦ (⟨(u.val r.castSucc).1.val, by
        have hlt : (u.val r.castSucc).1 < (u.val (Fin.last (k + 1))).1 :=
          u.property (Fin.castSucc_lt_last r)
        rw [h] at hlt; exact hlt⟩,
        (u.val r.castSucc).2), fun _ _ hrs ↦ u.property (Fin.castSucc_lt_castSucc_iff.mpr hrs)⟩ 1
    else 0

private lemma projIncl_inclA {p m k : ℕ} (x : ChainA p m k) :
    projIncl p m k (inclA p m k x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single w c =>
    have hlt : ((inclVJ (p := p) ∘ w.val) (Fin.last k)).1 < Fin.last m := Fin.castSucc_lt_last _
    rw [inclA_single]
    simp only [projIncl, Finsupp.linearCombination_single, hlt, ↓reduceDIte,
      Finsupp.smul_single', mul_one]; congr 1

private lemma projCone_inclA {p m k : ℕ} (a : ZMod p) (x : ChainA p m (k + 1)) :
    projCone p m k a (inclA p m (k + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single w c =>
    have hne : inclVJ (p := p) (w.val (Fin.last (k + 1))) ≠ (Fin.last m, a) := fun heq ↦
      (Fin.castSucc_lt_last (w.val (Fin.last (k + 1))).1).ne (congrArg Prod.fst heq)
    rw [inclA_single]; simp [projCone, hne]

private lemma projCone_coneJoinLin {p m k : ℕ} [DecidableEq (ZMod p)] (a b : ZMod p)
    (x : ChainA p m k) :
    projCone p m k a (coneJoinLin p m k b x) = if b = a then x else 0 := by
  by_cases hba : b = a
  · subst hba; simp only [↓reduceIte]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | single w c =>
      have heq : (coneJoinSimplex b w).val (Fin.last (k + 1)) = (Fin.last m, b) := by
        simp [coneJoinSimplex]
      rw [coneJoinLin_single]
      simp only [projCone, Finsupp.linearCombination_single, heq, ↓reduceDIte,
        Finsupp.smul_single', mul_one]
      congr 1; refine Subtype.ext (funext fun r ↦ ?_); simp [coneJoinSimplex, inclVJ]
  · simp only [hba, ↓reduceIte]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | single w c =>
      have hne : (coneJoinSimplex b w).val (Fin.last (k + 1)) ≠ (Fin.last m, a) := by
        simp [coneJoinSimplex, hba]
      rw [coneJoinLin_single]; simp [projCone, hne]

private lemma decomp_chainA_succ {p m k : ℕ} [NeZero p]
    (x : ChainA p (m + 1) (k + 1)) :
    x = inclA p m (k + 1) (projIncl p m (k + 1) x) +
      ∑ a : ZMod p, coneJoinLin p m k a (projCone p m k a x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    conv_lhs => rw [ih₁, ih₂]
    simp only [map_add, Finset.sum_add_distrib]; abel_nf
  | single u c =>
    rcases (Fin.le_last (u.val (Fin.last (k + 1))).1).lt_or_eq with hlt | heq
    · have hcone : ∀ a : ZMod p, projCone p m k a (Finsupp.single u c) = 0 := fun a ↦ by
        have hne : u.val (Fin.last (k + 1)) ≠ (Fin.last m, a) := fun h ↦
          hlt.ne (congrArg Prod.fst h)
        simp [projCone, hne]
      simp only [hcone, map_zero, Finset.sum_const_zero, add_zero, projIncl,
        Finsupp.linearCombination_single, hlt, ↓reduceDIte, Finsupp.smul_single', inclA_single,
        mul_one]; congr 1
    · set a₀ : ZMod p := (u.val (Fin.last (k + 1))).2
      have hlast : u.val (Fin.last (k + 1)) = (Fin.last m, a₀) := Prod.ext heq rfl
      have hnlt : ¬ (u.val (Fin.last (k + 1))).1 < Fin.last m := heq.not_lt
      simp only [projIncl, Finsupp.linearCombination_single, hnlt, ↓reduceDIte, smul_zero,
        map_zero, zero_add]
      rw [Fintype.sum_eq_single a₀]
      · simp only [projCone, Finsupp.linearCombination_single, hlast, ↓reduceDIte,
          Finsupp.smul_single', coneJoinLin_single, mul_one]
        congr 1; refine Subtype.ext (funext fun r ↦ ?_)
        induction r using Fin.lastCases with
        | last => simp [coneJoinSimplex, hlast]
        | cast r₀ => simp [coneJoinSimplex, inclVJ]
      · intro a ha
        have hne : u.val (Fin.last (k + 1)) ≠ (Fin.last m, a) := by
          rw [hlast]; exact fun h ↦ ha (Prod.mk.inj h).2.symm
        simp [projCone, hne]

private lemma lapply_lastVert_inclA {p m : ℕ} (a : ZMod p) (x : ChainA p m 0) :
    FunLike.evalLinearMap (ZMod p) (ChainA p (m + 1) 0) (lastVert p m a) (inclA p m 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single w c =>
    have hne : (⟨inclVJ (p := p) ∘ w.val, strictJoinPred_incl w.property⟩ :
        StrictJoinSimplex p (m + 1) 0) ≠ lastVert p m a := fun h ↦
      (Fin.castSucc_lt_last (w.val 0).1).ne (congrArg Prod.fst (congrFun
        (congrArg Subtype.val h) 0))
    rw [inclA_single]; simp [Finsupp.single_eq_of_ne hne.symm]

/-- Reduced `0`-dimensional acyclicity of `(ZMod p)^{*n}` for `n ≥ 2`. -/
lemma acyclicA_zero {p n : ℕ} (hn : 2 ≤ n) (x : ChainA p n 0) (hx : augA p n x = 0) :
    ∃ y : ChainA p n 1, bdryA p n 0 y = x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let v₀ : StrictJoinSimplex p m 0 := mkStrictJoinZero (⟨0, by omega⟩, 0)
  suffices hgen : ∀ u : StrictJoinSimplex p (m + 1) 0, ∃ z : ChainA p (m + 1) 1,
      bdryA p (m + 1) 0 z = Finsupp.single u 1 - inclA p m 0 (Finsupp.single v₀ 1) by
    choose z hz using hgen
    let F : ChainA p (m + 1) 0 →ₗ[ZMod p] ChainA p (m + 1) 1 := Finsupp.linearCombination (ZMod p) z
    refine ⟨F x, ?_⟩
    have hbdry : ∀ w : ChainA p (m + 1) 0,
        bdryA p (m + 1) 0 (F w) = w - augA p (m + 1) w • inclA p m 0 (Finsupp.single v₀ 1) := by
      intro w; induction w using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂, add_smul, sub_add_sub_comm]
      | single u c => simp [F, hz u, smul_sub, augA_single]
    rw [hbdry x, hx, zero_smul, sub_zero]
  intro u
  rcases (Fin.le_last (u.val 0).1).lt_or_eq with hlt | heq
  · let w : StrictJoinSimplex p m 0 := mkStrictJoinZero (⟨(u.val 0).1.val, hlt⟩, (u.val 0).2)
    have hu_eq : Finsupp.single u (1 : ZMod p) = inclA p m 0 (Finsupp.single w 1) := by
      rw [inclA_single]; congr 1; refine Subtype.ext (funext fun r ↦ ?_); fin_cases r
      simp [w, mkStrictJoinZero, inclVJ]
    refine ⟨coneJoinLin p m 0 0 (Finsupp.single v₀ 1 - Finsupp.single w 1), ?_⟩
    rw [bdryA_coneJoinLin_zero, map_sub, map_sub, augA_single, augA_single,
      sub_self, zero_smul, zero_sub, neg_sub, hu_eq]
  · have hu_eq : u = lastVert p m (u.val 0).2 := Subtype.ext (funext fun r ↦ by
      fin_cases r; exact Prod.ext heq rfl)
    refine ⟨coneJoinLin p m 0 (u.val 0).2 (Finsupp.single v₀ 1), ?_⟩
    rw [bdryA_coneJoinLin_zero, augA_single, one_smul, ← hu_eq]

/-- Higher-dimensional acyclicity of `(ZMod p)^{*n}` in dimension `e + 1` whenever `e + 3 ≤ n`. -/
lemma acyclicA_succ {p : ℕ} [NeZero p] (e : ℕ) :
    ∀ {n : ℕ}, e + 3 ≤ n → ∀ x : ChainA p n (e + 1),
      bdryA p n e x = 0 → ∃ y : ChainA p n (e + 2), bdryA p n (e + 1) y = x := by
  induction e with
  | zero =>
    intro n hn (x : ChainA p n 1) (hx : bdryA p n 0 x = 0)
    change ∃ y : ChainA p n 2, bdryA p n 1 y = x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdec := decomp_chainA_succ (k := 0) x
    have haug : ∀ a : ZMod p, augA p m (projCone p m 0 a x) = 0 := fun a₀ ↦ by
      have h0 :
          FunLike.evalLinearMap (ZMod p) (ChainA p (m + 1) 0) (lastVert p m a₀)
            (bdryA p (m + 1) 0 x) = 0 := by
        rw [hx, map_zero]
      rw [hdec, map_add, map_sum, bdryA_inclA, map_add, lapply_lastVert_inclA, zero_add,
        map_sum, Fintype.sum_eq_single a₀] at h0
      · rw [bdryA_coneJoinLin_zero, map_sub, lapply_lastVert_inclA, sub_zero, map_smul] at h0
        simpa using h0
      · intro a ha
        rw [bdryA_coneJoinLin_zero, map_sub, lapply_lastVert_inclA, sub_zero, map_smul]
        have hne : lastVert p m a₀ ≠ lastVert p m a := fun h ↦
          ha (Prod.mk.inj (congrFun (congrArg Subtype.val h) (0 : Fin 1))).2.symm
        simp [Finsupp.single_eq_of_ne hne]
    choose z hz using fun a : ZMod p ↦ acyclicA_zero (by omega) (projCone p m 0 a x) (haug a)
    let y₁ : ChainA p (m + 1) 2 := ∑ a : ZMod p, coneJoinLin p m 1 a (z a)
    let x' : ChainA p (m + 1) 1 := x - bdryA p (m + 1) 1 y₁
    let w₀ : ChainA p m 1 := projIncl p m 1 x - ∑ a : ZMod p, z a
    have hx' : x' = inclA p m 1 w₀ := by
      have hy₁ : bdryA p (m + 1) 1 y₁ = ∑ a : ZMod p, coneJoinLin p m 0 a (projCone p m 0 a x) +
          inclA p m 1 (∑ a : ZMod p, z a) := by
        simp only [y₁, map_sum, bdryA_coneJoinLin_succ, hz, Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show (-1 : ZMod p) ^ (0 + 2) = 1 by ring, one_smul]
      simp only [x', w₀, hy₁, map_sub]; nth_rw 1 [hdec]; abel_nf
    have hbdry_x' : bdryA p (m + 1) 0 x' = 0 := by
      simp only [x', map_sub, hx, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun (simpBdry_comp_simpBdry p strictJoinPred_face 0) y₁
    have hbdry_w₀ : bdryA p m 0 w₀ = 0 := by
      have hcomm := bdryA_inclA w₀; rw [← hx', hbdry_x'] at hcomm
      simpa [projIncl_inclA] using congrArg (projIncl p m 0) hcomm.symm
    refine ⟨y₁ + coneJoinLin p m 1 0 w₀, ?_⟩
    rw [map_add, bdryA_coneJoinLin_succ, hbdry_w₀, map_zero, zero_add,
      show (-1 : ZMod p) ^ (0 + 2) = 1 by ring, one_smul, ← hx']; simp [x']
  | succ f ih =>
    intro n hn x hx; classical
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdec := decomp_chainA_succ x
    have hbdry_cone : ∀ a : ZMod p, bdryA p m f (projCone p m (f + 1) a x) = 0 := fun a₀ ↦ by
      have h0 : projCone p m f a₀ (bdryA p (m + 1) (f + 1) x) = 0 := by rw [hx, map_zero]
      rw [hdec, map_add, map_sum, bdryA_inclA, map_add, projCone_inclA, zero_add, map_sum,
        Fintype.sum_eq_single a₀] at h0
      · simpa [bdryA_coneJoinLin_succ, projCone_coneJoinLin, projCone_inclA] using h0
      · intro a ha; simp [bdryA_coneJoinLin_succ, projCone_coneJoinLin, ha, projCone_inclA]
    choose z hz using fun a : ZMod p ↦ ih (by omega) (projCone p m (f + 1) a x) (hbdry_cone a)
    let sgn : ZMod p := (-1 : ZMod p) ^ (f + 3)
    let y₁ : ChainA p (m + 1) (f + 3) := ∑ a : ZMod p, coneJoinLin p m (f + 2) a (z a)
    let x' : ChainA p (m + 1) (f + 2) := x - bdryA p (m + 1) (f + 2) y₁
    let w₀ : ChainA p m (f + 2) := projIncl p m (f + 2) x - sgn • ∑ a : ZMod p, z a
    have hx' : x' = inclA p m (f + 2) w₀ := by
      have hy₁ : bdryA p (m + 1) (f + 2) y₁ =
          ∑ a : ZMod p, coneJoinLin p m (f + 1) a (projCone p m (f + 1) a x) +
            sgn • inclA p m (f + 2) (∑ a : ZMod p, z a) := by
        simp only [y₁, sgn, map_sum, bdryA_coneJoinLin_succ, hz, Finset.sum_add_distrib,
          Finset.smul_sum]
      simp only [x', w₀, hy₁, map_sub, map_smul]; nth_rw 1 [hdec]; abel_nf
    have hbdry_x' : bdryA p (m + 1) (f + 1) x' = 0 := by
      simp only [x', map_sub, hx, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun (simpBdry_comp_simpBdry p strictJoinPred_face (f + 1)) y₁
    have hbdry_w₀ : bdryA p m (f + 1) w₀ = 0 := by
      have hcomm := bdryA_inclA w₀; rw [← hx', hbdry_x'] at hcomm
      simpa [projIncl_inclA] using congrArg (projIncl p m (f + 1)) hcomm.symm
    refine ⟨y₁ + sgn • coneJoinLin p m (f + 2) 0 w₀, ?_⟩
    have hsgn_sq : sgn * (-1 : ZMod p) ^ (f + 3) = 1 := by
      simp only [sgn, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [map_add, map_smul, bdryA_coneJoinLin_succ, hbdry_w₀, map_zero, zero_add,
      smul_smul, hsgn_sq, one_smul, ← hx']; simp [x']

end SourceJoin

/-! ### Barycentric Subdivision to Join-Poset Chains -/

section Subdivision

/-- Weakly increasing chains of faces in `ZMod.JoinPoset p n`. -/
@[expose] def JoinChainPred (p n k : ℕ) (u : Fin (k + 1) → JoinPoset p n) : Prop :=
  ∀ r s : Fin (k + 1), r ≤ s → (u r).val ⊆ (u s).val

/-- Face preservation for `ZMod.JoinChainPred`. -/
lemma joinChainPred_face {p n k : ℕ} (r : Fin (k + 2))
    {u : Fin (k + 2) → JoinPoset p n} (hu : JoinChainPred p n (k + 1) u) :
    JoinChainPred p n k (u ∘ r.succAbove) :=
  fun _ _ hab ↦ hu _ _ ((Fin.strictMono_succAbove r).monotone hab)

/-- `k`-simplices of the order complex of `ZMod.JoinPoset p n`. -/
abbrev JoinChainSimplex (p n k : ℕ) : Type := SimpTuple (JoinChainPred p n) k

/-- `k`-chains of the order complex of `ZMod.JoinPoset p n` with `ZMod p` coefficients. -/
abbrev ChainB (p n k : ℕ) : Type := SimpChain p (JoinChainPred p n) k

/-- Boundary map on `ZMod.ChainB`. -/
noncomputable def bdryB (p n k : ℕ) : ChainB p n (k + 1) →ₗ[ZMod p] ChainB p n k :=
  simpBdry p joinChainPred_face k

/-- Action of `ZMod.bdryB` on a single basis simplex. -/
lemma bdryB_single {p n k : ℕ} (u : JoinChainSimplex p n (k + 1)) (c : ZMod p) :
    bdryB p n k (Finsupp.single u c) =
      c • ∑ r : Fin (k + 2), (-1 : ZMod p) ^ (r : ℕ) •
        Finsupp.single (simpFace joinChainPred_face r u) 1 :=
  simpBdry_single joinChainPred_face u c

/-- Augmentation map on `ZMod.ChainB p n 0`. -/
noncomputable def augB (p n : ℕ) : ChainB p n 0 →ₗ[ZMod p] ZMod p :=
  simpAug p (JoinChainPred p n)

/-- Action of `ZMod.augB` on a single `0`-simplex. -/
@[simp, grind =]
lemma augB_single {p n : ℕ} (u : JoinChainSimplex p n 0) (c : ZMod p) :
    augB p n (Finsupp.single u c) = c :=
  simpAug_single u c

/-- Shift invariance of `ZMod.JoinChainPred`. -/
lemma joinChainPred_shift {p n k : ℕ} (g : ZMod p)
    {u : Fin (k + 1) → JoinPoset p n} (hu : JoinChainPred p n k u) :
    JoinChainPred p n k (shiftJoinPoset g ∘ u) :=
  fun r s hrs ↦ Finset.image_subset_image (hu r s hrs)

/-- `ZMod p`-shift action on `ZMod.ChainB p n k`. -/
noncomputable def shiftB {p n : ℕ} (g : ZMod p) (k : ℕ) :
    ChainB p n k →ₗ[ZMod p] ChainB p n k :=
  simpMap p (shiftJoinPoset g) (joinChainPred_shift g) k

/-- Action of `ZMod.shiftB` on a single basis simplex. -/
lemma shiftB_single {p n k : ℕ} (g : ZMod p) (u : JoinChainSimplex p n k) (c : ZMod p) :
    shiftB g k (Finsupp.single u c) =
      Finsupp.single ⟨shiftJoinPoset g ∘ u.val, joinChainPred_shift g u.property⟩ c :=
  simpMap_single (shiftJoinPoset g) (joinChainPred_shift g) u c

private def suppStrictJoin {p n k : ℕ} (u : StrictJoinSimplex p n k) : JoinPoset p n := by
  classical
  refine ⟨Finset.univ.image u.val,
    ⟨u.val 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
  rw [u.property.injective hxy]

private lemma suppStrictJoin_shift {p n k : ℕ} (g : ZMod p) (u : StrictJoinSimplex p n k) :
    suppStrictJoin ⟨shiftJoinVert g ∘ u.val, strictJoinPred_shift g u.property⟩ =
      shiftJoinPoset g (suppStrictJoin u) := by
  refine Subtype.ext ?_; ext x; simp [suppStrictJoin, shiftJoinPoset, Finset.image_image]

private lemma snocJoinChainPred {p n k : ℕ} {S : JoinPoset p n} {v : JoinChainSimplex p n k}
    (h : (v.val (Fin.last k)).val ⊆ S.val) : JoinChainPred p n (k + 1) (Fin.snoc v.val S) := by
  intro r s hrs; induction s using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]; induction r using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast r₀ => rw [Fin.snoc_castSucc]; exact (v.property r₀ (Fin.last k) (Fin.le_last r₀)).trans h
  | cast s₀ =>
    rcases Fin.exists_castSucc_eq.mpr (lt_of_le_of_lt hrs (Fin.castSucc_lt_last s₀)).ne with
      ⟨r₀, rfl⟩
    rw [Fin.snoc_castSucc,
      Fin.snoc_castSucc]; exact v.property r₀ s₀ (Fin.castSucc_le_castSucc_iff.mp hrs)

private noncomputable def coneB {p n k : ℕ} (S : JoinPoset p n) :
    ChainB p n k →ₗ[ZMod p] ChainB p n (k + 1) := by
  classical
  exact Finsupp.linearCombination (ZMod p) fun v ↦
    if h : (v.val (Fin.last k)).val ⊆ S.val then
      Finsupp.single ⟨Fin.snoc v.val S, snocJoinChainPred h⟩ 1
    else 0

private lemma coneB_single_of_le {p n k : ℕ} (S : JoinPoset p n) (v : JoinChainSimplex p n k)
    (h : (v.val (Fin.last k)).val ⊆ S.val) (c : ZMod p) :
    coneB S (Finsupp.single v c) = Finsupp.single ⟨Fin.snoc v.val S, snocJoinChainPred h⟩ c := by
  simp only [coneB, Finsupp.linearCombination_single, h, ↓reduceDIte, Finsupp.smul_single', mul_one]

private def allSubB {p n k : ℕ} (S : JoinPoset p n) (x : ChainB p n k) : Prop :=
  ∀ v ∈ x.support, (v.val (Fin.last k)).val ⊆ S.val

private lemma allSubB_zero {p n k : ℕ} (S : JoinPoset p n) : allSubB S (0 : ChainB p n k) :=
  fun _ hv ↦ absurd hv (by simp)

private lemma allSubB_add {p n k : ℕ} (S : JoinPoset p n) {x y : ChainB p n k}
    (hx : allSubB S x) (hy : allSubB S y) : allSubB S (x + y) := fun v hv ↦
  (Finset.mem_union.mp (Finsupp.support_add hv)).elim (hx v) (hy v)

private lemma allSubB_smul {p n k : ℕ} (S : JoinPoset p n) (c : ZMod p) {x : ChainB p n k}
    (hx : allSubB S x) : allSubB S (c • x) := fun v hv ↦ hx v (Finsupp.support_smul hv)

private lemma allSubB_mono {p n k : ℕ} {S₁ S₂ : JoinPoset p n} (hsub : S₁.val ⊆ S₂.val)
    {x : ChainB p n k} (hx : allSubB S₁ x) : allSubB S₂ x := fun v hv ↦ (hx v hv).trans hsub

private lemma allSubB_sum {p n k ι : ℕ} (S : JoinPoset p n) {s : Finset (Fin ι)}
    {f : Fin ι → ChainB p n k} (hf : ∀ i ∈ s, allSubB S (f i)) : allSubB S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [allSubB_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact allSubB_add S (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma allSubB_coneB {p n k : ℕ} (S : JoinPoset p n) {x : ChainB p n k}
    (hx : allSubB S x) : allSubB S (coneB S x) := by
  classical
  intro v hv
  have hsum : coneB S x = ∑ w ∈ x.support, x w • coneB S (Finsupp.single w 1) := by
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [← map_smul, Finsupp.smul_single', mul_one]
  rw [hsum] at hv
  have hex : ∃ w ∈ x.support, v ∈ (x w • coneB S (Finsupp.single w 1)).support := by
    by_contra hnone; push Not at hnone
    exact Finsupp.mem_support_iff.mp hv (by
      rw [sum_apply]
      exact Finset.sum_eq_zero fun w hw ↦ Finsupp.notMem_support_iff.mp (hnone w hw))
  rcases hex with ⟨w, hw, hvw⟩
  rw [coneB_single_of_le S w (hx w hw)] at hvw
  have hmem := Finsupp.support_single_subset (Finsupp.support_smul hvw)
  rw [Finset.mem_singleton] at hmem; rw [hmem]; simp

private lemma shiftB_coneB {p n k : ℕ} (g : ZMod p) (S : JoinPoset p n) (x : ChainB p n k) :
    shiftB g (k + 1) (coneB S x) = coneB (shiftJoinPoset g S) (shiftB g k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single v c =>
    by_cases h : (v.val (Fin.last k)).val ⊆ S.val
    · have h' : ((shiftJoinPoset g (v.val (Fin.last k))).val) ⊆ (shiftJoinPoset g S).val :=
        Finset.image_subset_image h
      rw [coneB_single_of_le S v h]; simp only [shiftB, simpMap_single]
      rw [coneB_single_of_le (shiftJoinPoset g S) _ h']
      congr 1; refine Subtype.ext (funext fun r ↦ ?_); induction r using Fin.lastCases <;> simp
    · have h' : ¬ ((shiftJoinPoset g (v.val (Fin.last k))).val) ⊆ (shiftJoinPoset g S).val := by
        intro himg; apply h; intro x hx
        rcases Finset.mem_image.mp (himg (Finset.mem_image_of_mem _ hx)) with ⟨y, hy, hyx⟩
        simp only [shiftJoinVert, Prod.mk.injEq] at hyx
        exact (Prod.ext hyx.1.symm (add_left_cancel hyx.2.symm)) ▸ hy
      have hc1 : coneB S (Finsupp.single v c) = 0 := by
        rw [coneB, Finsupp.linearCombination_single, dite_eq_right h, smul_zero]
      have h'' : ¬ ((⟨shiftJoinPoset g ∘ v.val, joinChainPred_shift g v.property⟩ :
          JoinChainSimplex p n k).val (Fin.last k)).val ⊆ (shiftJoinPoset g S).val := h'
      have hc2 : coneB (shiftJoinPoset g S) (Finsupp.single ⟨shiftJoinPoset g ∘ v.val,
          joinChainPred_shift g v.property⟩ c) = 0 := by
        rw [coneB, Finsupp.linearCombination_single, dite_eq_right h'', smul_zero]
      rw [hc1, map_zero, shiftB, simpMap_single, hc2]

private lemma bdryB_coneB_zero {p n : ℕ} (S : JoinPoset p n) {x : ChainB p n 0}
    (hx : allSubB S x) :
    bdryB p n 0 (coneB S x) = augB p n x • Finsupp.single
      ⟨fun _ ↦ S, fun _ _ _ ↦ Finset.Subset.rfl⟩ 1 - x := by
  classical
  have hsum : x = ∑ v ∈ x.support, Finsupp.single v (x v) := (Finsupp.sum_single x).symm
  have hterm : ∀ v ∈ x.support, bdryB p n 0 (coneB S (Finsupp.single v (x v))) =
      augB p n (Finsupp.single v (x v)) •
        Finsupp.single ⟨fun _ ↦ S, fun _ _ _ ↦ Finset.Subset.rfl⟩ 1 - Finsupp.single v (x v) := by
    intro v hv
    rw [coneB_single_of_le S v (hx v hv), bdryB_single, augB_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Finsupp.smul_single', mul_one, ← sub_eq_add_neg, smul_sub]
    congr 2; refine Subtype.ext (funext fun r ↦ ?_); fin_cases r; simp [simpFace]
  have h0 : bdryB p n 0 (coneB S x) =
      ∑ v ∈ x.support, bdryB p n 0 (coneB S (Finsupp.single v (x v))) := by
    conv_lhs => rw [hsum]; simp only [map_sum]
  rw [h0, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum, ← hsum]

private lemma bdryB_coneB_succ {p n e : ℕ} (S : JoinPoset p n) {x : ChainB p n (e + 1)}
    (hx : allSubB S x) :
    bdryB p n (e + 1) (coneB S x) = coneB S (bdryB p n e x) + (-1 : ZMod p) ^ (e + 2) • x := by
  classical
  have hsum : x = ∑ v ∈ x.support, Finsupp.single v (x v) := (Finsupp.sum_single x).symm
  have hterm : ∀ v ∈ x.support,
      bdryB p n (e + 1) (coneB S (Finsupp.single v (x v))) =
        coneB S (bdryB p n e (Finsupp.single v (x v))) +
          (-1 : ZMod p) ^ (e + 2) • Finsupp.single v (x v) := by
    intro v hv
    have hsub : (v.val (Fin.last (e + 1))).val ⊆ S.val := hx v hv
    rw [coneB_single_of_le S v hsub, bdryB_single, bdryB_single, map_smul, map_sum,
      Fin.sum_univ_castSucc, smul_add]
    congr 1
    · rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ((simpFace joinChainPred_face j v).val (Fin.last e)).val ⊆ S.val :=
        (v.property (j.succAbove (Fin.last e)) (Fin.last (e + 1)) (Fin.le_last _)).trans hsub
      rw [map_smul, coneB_single_of_le S _ hj, Fin.val_castSucc, smul_smul, smul_smul]
      congr 2; refine Subtype.ext (funext fun r ↦ ?_)
      induction r using Fin.lastCases with
      | last =>
        have hle : j.castSucc ≤ (Fin.last (e + 1)).castSucc := by
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]; omega
        simp only [simpFace, Function.comp_apply]
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      | cast r₀ =>
        by_cases hrj : r₀.castSucc < j
        · simp only [simpFace, Function.comp_apply]
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hrj)]
          simp only [Fin.snoc_castSucc, Function.comp_apply]
          rw [Fin.succAbove_of_castSucc_lt _ _ hrj]
        · have hle : j ≤ r₀.castSucc := Fin.not_lt.mp hrj
          simp only [simpFace, Function.comp_apply]
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle),
            ← Fin.castSucc_succ]
          simp only [Fin.snoc_castSucc, Function.comp_apply]
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
    · rw [Fin.val_last, smul_smul, Finsupp.smul_single', Finsupp.smul_single', mul_comm (x v),
        mul_one]
      congr 1; refine Subtype.ext (funext fun r ↦ ?_); simp [simpFace]
  have h0 : bdryB p n (e + 1) (coneB S x) =
      ∑ v ∈ x.support, bdryB p n (e + 1) (coneB S (Finsupp.single v (x v))) := by
    conv_lhs => rw [hsum, map_sum, map_sum]
  rw [h0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← map_sum, ← map_sum,
    ← Finset.smul_sum, ← hsum]

/-- Equivariant barycentric subdivision chain map from `ZMod.ChainA` to `ZMod.ChainB`. -/
noncomputable def sdA (p n : ℕ) : ∀ k : ℕ, ChainA p n k →ₗ[ZMod p] ChainB p n k
  | 0 => Finsupp.linearCombination (ZMod p) fun u ↦
      Finsupp.single ⟨fun _ ↦ suppStrictJoin u, fun _ _ _ ↦ Finset.Subset.rfl⟩ 1
  | k + 1 => Finsupp.linearCombination (ZMod p) fun u ↦
      (-1 : ZMod p) ^ (k + 1) •
        coneB (suppStrictJoin u) (sdA p n k (bdryA p n k (Finsupp.single u 1)))

private lemma sdA_single_succ {p n k : ℕ} (u : StrictJoinSimplex p n (k + 1)) (c : ZMod p) :
    sdA p n (k + 1) (Finsupp.single u c) =
      c • (-1 : ZMod p) ^ (k + 1) •
        coneB (suppStrictJoin u) (sdA p n k (bdryA p n k (Finsupp.single u 1))) := by
  simp [sdA]

private lemma sdA_allSubB {p n : ℕ} :
    ∀ (k : ℕ) (u : StrictJoinSimplex p n k),
      allSubB (suppStrictJoin u) (sdA p n k (Finsupp.single u 1))
  | 0, u => fun v hv ↦ by
    simp only [sdA, Finsupp.linearCombination_single, one_smul] at hv
    have hv' := Finsupp.support_single_subset hv; rw [Finset.mem_singleton] at hv'; rw [hv']
  | k + 1, u => by
    rw [sdA_single_succ, one_smul]; refine allSubB_smul _ _ (allSubB_coneB _ ?_)
    rw [bdryA_single, one_smul, map_sum]; refine allSubB_sum _ fun r _ ↦ ?_; rw [map_smul]
    refine allSubB_smul _ _ (allSubB_mono ?_ (sdA_allSubB k (simpFace strictJoinPred_face r u)))
    intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Barycentric subdivision `ZMod.sdA` preserves augmentation. -/
lemma augB_sdA {p n : ℕ} (x : ChainA p n 0) : augB p n (sdA p n 0 x) = augA p n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c => simp [sdA, augB_single, augA_single]

/-- Barycentric subdivision `ZMod.sdA` commutes with the boundary maps. -/
lemma bdryB_sdA {p n : ℕ} :
    ∀ (k : ℕ) (x : ChainA p n (k + 1)), bdryB p n k (sdA p n (k + 1) x) = sdA p n k (bdryA p n k x)
  | 0, x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | single u c =>
      have hbdry : bdryA p n 0 (Finsupp.single u 1) =
          Finsupp.single (simpFace strictJoinPred_face 0 u) 1 -
            Finsupp.single (simpFace strictJoinPred_face 1 u) 1 := by
        rw [bdryA_single, one_smul, Fin.sum_univ_two]; simp [sub_eq_add_neg]
      have hsub : allSubB (suppStrictJoin u) (sdA p n 0 (bdryA p n 0 (Finsupp.single u 1))) := by
        rw [bdryA_single, one_smul, map_sum]; refine allSubB_sum _ fun r _ ↦ ?_; rw [map_smul]
        refine allSubB_smul _ _ (allSubB_mono ?_ (sdA_allSubB 0 (simpFace strictJoinPred_face r u)))
        intro y hy; rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have haug0 : augB p n (sdA p n 0 (bdryA p n 0 (Finsupp.single u 1))) = 0 := by
        rw [augB_sdA, hbdry, map_sub, augA_single, augA_single, sub_self]
      rw [sdA_single_succ, map_smul, map_smul, pow_one, neg_one_smul,
        bdryB_coneB_zero (suppStrictJoin u) hsub, haug0, zero_smul, zero_sub, neg_neg,
        show Finsupp.single u c = c • Finsupp.single u 1 by simp, map_smul, map_smul]
  | k + 1, x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | single u c =>
      have hsub : allSubB (suppStrictJoin u)
          (sdA p n (k + 1) (bdryA p n (k + 1) (Finsupp.single u 1))) := by
        rw [bdryA_single, one_smul, map_sum]; refine allSubB_sum _ fun r _ ↦ ?_; rw [map_smul]
        refine allSubB_smul _ _ (allSubB_mono ?_
          (sdA_allSubB (k + 1) (simpFace strictJoinPred_face r u)))
        intro y hy; rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hbdry2 : bdryA p n k (bdryA p n (k + 1) (Finsupp.single u 1)) = 0 :=
        LinearMap.congr_fun (simpBdry_comp_simpBdry p strictJoinPred_face k) (Finsupp.single u 1)
      have hih := bdryB_sdA k (bdryA p n (k + 1) (Finsupp.single u 1))
      rw [hbdry2, map_zero] at hih
      have hsgn : (c * (-1 : ZMod p) ^ (k + 1 + 1)) * (-1 : ZMod p) ^ (k + 2) = c := by
        rw [mul_assoc, ← pow_add, show k + 1 + 1 + (k + 2) = 2 * (k + 2) by omega, pow_mul]
        norm_num
      rw [sdA_single_succ, map_smul, map_smul, bdryB_coneB_succ (suppStrictJoin u) hsub, hih,
        map_zero, zero_add, smul_smul, smul_smul, hsgn,
        show Finsupp.single u c = c • Finsupp.single u 1 by simp, map_smul, map_smul]

/-- Barycentric subdivision `ZMod.sdA` is `ZMod p`-equivariant. -/
lemma shiftB_sdA {p n : ℕ} (g : ZMod p) :
    ∀ (k : ℕ) (x : ChainA p n k), shiftB g k (sdA p n k x) = sdA p n k (shiftA g k x)
  | 0, x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | single u c =>
      simp only [sdA, Finsupp.linearCombination_single, shiftB, shiftA, simpMap_single,
        Finsupp.smul_single', mul_one]
      exact congrArg (fun z ↦ Finsupp.single z c)
        (Subtype.ext (funext fun _ ↦ (suppStrictJoin_shift g u).symm))
  | k + 1, x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | single u c =>
      have hcomm := LinearMap.congr_fun
        (simpBdry_comp_simpMap p strictJoinPred_face strictJoinPred_face (shiftJoinVert g)
          (strictJoinPred_shift g) k) (Finsupp.single u 1)
      change bdryA p n k (shiftA g (k + 1) (Finsupp.single u 1)) =
        shiftA g k (bdryA p n k (Finsupp.single u 1)) at hcomm
      have hs :
          (simpMap p (shiftJoinVert g) (strictJoinPred_shift g) (k + 1)) (Finsupp.single u c) =
            Finsupp.single ⟨shiftJoinVert g ∘ u.val, strictJoinPred_shift g u.property⟩ c :=
        simpMap_single (shiftJoinVert g) (strictJoinPred_shift g) u c
      rw [sdA_single_succ, map_smul, map_smul, shiftB_coneB, shiftB_sdA g k, ← hcomm,
        shiftA, simpMap_single, hs, sdA_single_succ, suppStrictJoin_shift g u]

end Subdivision

end ZMod

namespace PaperLib.Combinatorics.Hypergraph.SimplicialChain

/-! ### Canonical API for the `n`-Fold Join `(ZMod p)^{*n}` and Barycentric Subdivision -/

section CanonicalJoin

/-- Vertices of the `n`-fold join `(ZMod p)^{*n}`. -/
abbrev JoinVert (p n : ℕ) : Type := ZMod.JoinVert p n

/-- Free `ZMod p`-shift action on vertices of `(ZMod p)^{*n}`. -/
abbrev shiftJoinVert {p n : ℕ} (g : ZMod p) (v : JoinVert p n) : JoinVert p n :=
  ZMod.shiftJoinVert g v

/-- Simplex predicate for the `n`-fold join `(ZMod p)^{*n}`. -/
abbrev IsJoinSimplex {p n : ℕ} (S : Finset (JoinVert p n)) : Prop :=
  ZMod.IsJoinSimplex S

/-- Face poset of nonempty simplices of `(ZMod p)^{*n}`. -/
abbrev JoinPoset (p n : ℕ) : Type := ZMod.JoinPoset p n

/-- `ZMod p`-shift action on `JoinPoset p n`. -/
abbrev shiftJoinPoset {p n : ℕ} (g : ZMod p) (S : JoinPoset p n) : JoinPoset p n :=
  ZMod.shiftJoinPoset g S

/-- Ordered simplex predicate on `JoinVert p n` with strictly increasing coordinates. -/
abbrev StrictJoinPred (p n k : ℕ) (u : Fin (k + 1) → JoinVert p n) : Prop :=
  ZMod.StrictJoinPred p n k u

/-- Ordered `k`-simplices of the `n`-fold join `(ZMod p)^{*n}`. -/
abbrev StrictJoinSimplex (p n k : ℕ) : Type := ZMod.StrictJoinSimplex p n k

/-- `k`-chains of the `n`-fold join `(ZMod p)^{*n}` with `ZMod p` coefficients. -/
abbrev JoinChain (p n k : ℕ) : Type := ZMod.ChainA p n k

/-- Boundary map on `JoinChain`. -/
noncomputable abbrev joinBdry (p n k : ℕ) :
    JoinChain p n (k + 1) →ₗ[ZMod p] JoinChain p n k :=
  ZMod.bdryA p n k

/-- Action of `joinBdry` on a single basis simplex. -/
lemma joinBdry_single {p n k : ℕ} (u : StrictJoinSimplex p n (k + 1)) (c : ZMod p) :
    joinBdry p n k (Finsupp.single u c) =
      c • ∑ r : Fin (k + 2), (-1 : ZMod p) ^ (r : ℕ) •
        Finsupp.single (simpFace ZMod.strictJoinPred_face r u) 1 :=
  ZMod.bdryA_single u c

/-- Augmentation map on `JoinChain p n 0`. -/
noncomputable abbrev joinAug (p n : ℕ) : JoinChain p n 0 →ₗ[ZMod p] ZMod p :=
  ZMod.augA p n

/-- `ZMod p`-shift action on `JoinChain p n k`. -/
noncomputable abbrev joinShift {p n : ℕ} (g : ZMod p) (k : ℕ) :
    JoinChain p n k →ₗ[ZMod p] JoinChain p n k :=
  ZMod.shiftA g k

/-- Reduced `0`-dimensional acyclicity of `(ZMod p)^{*n}` for `n ≥ 2`. -/
lemma join_acyclic_zero {p n : ℕ} (hn : 2 ≤ n) (x : JoinChain p n 0) (hx : joinAug p n x = 0) :
    ∃ y : JoinChain p n 1, joinBdry p n 0 y = x :=
  ZMod.acyclicA_zero hn x hx

/-- Higher-dimensional acyclicity of `(ZMod p)^{*n}` in dimension `e + 1` whenever `e + 3 ≤ n`. -/
lemma join_acyclic_succ {p : ℕ} [NeZero p] (e : ℕ) {n : ℕ} (hn : e + 3 ≤ n)
    (x : JoinChain p n (e + 1)) (hx : joinBdry p n e x = 0) :
    ∃ y : JoinChain p n (e + 2), joinBdry p n (e + 1) y = x :=
  ZMod.acyclicA_succ e hn x hx

/-- Weakly increasing chains of faces in `JoinPoset p n`. -/
abbrev JoinChainPred (p n k : ℕ) (u : Fin (k + 1) → JoinPoset p n) : Prop :=
  ZMod.JoinChainPred p n k u

/-- `k`-simplices of the order complex of `JoinPoset p n`. -/
abbrev JoinChainSimplex (p n k : ℕ) : Type := ZMod.JoinChainSimplex p n k

/-- `k`-chains of the order complex of `JoinPoset p n` with `ZMod p` coefficients. -/
abbrev JoinOrderChain (p n k : ℕ) : Type := ZMod.ChainB p n k

/-- Boundary map on `JoinOrderChain`. -/
noncomputable abbrev joinOrderBdry (p n k : ℕ) :
    JoinOrderChain p n (k + 1) →ₗ[ZMod p] JoinOrderChain p n k :=
  ZMod.bdryB p n k

/-- Augmentation map on `JoinOrderChain p n 0`. -/
noncomputable abbrev joinOrderAug (p n : ℕ) : JoinOrderChain p n 0 →ₗ[ZMod p] ZMod p :=
  ZMod.augB p n

/-- `ZMod p`-shift action on `JoinOrderChain p n k`. -/
noncomputable abbrev joinOrderShift {p n : ℕ} (g : ZMod p) (k : ℕ) :
    JoinOrderChain p n k →ₗ[ZMod p] JoinOrderChain p n k :=
  ZMod.shiftB g k

/-- Equivariant barycentric subdivision chain map from `JoinChain` to `JoinOrderChain`. -/
noncomputable abbrev barycentricSubdiv (p n k : ℕ) :
    JoinChain p n k →ₗ[ZMod p] JoinOrderChain p n k :=
  ZMod.sdA p n k

/-- Barycentric subdivision preserves augmentation. -/
lemma joinOrderAug_barycentricSubdiv {p n : ℕ} (x : JoinChain p n 0) :
    joinOrderAug p n (barycentricSubdiv p n 0 x) = joinAug p n x :=
  ZMod.augB_sdA x

/-- Barycentric subdivision commutes with the boundary maps. -/
lemma joinOrderBdry_barycentricSubdiv {p n : ℕ} (k : ℕ) (x : JoinChain p n (k + 1)) :
    joinOrderBdry p n k (barycentricSubdiv p n (k + 1) x) =
      barycentricSubdiv p n k (joinBdry p n k x) :=
  ZMod.bdryB_sdA k x

/-- Barycentric subdivision is `ZMod p`-equivariant. -/
lemma joinOrderShift_barycentricSubdiv {p n : ℕ} (g : ZMod p) (k : ℕ) (x : JoinChain p n k) :
    joinOrderShift g k (barycentricSubdiv p n k x) = barycentricSubdiv p n k (joinShift g k x) :=
  ZMod.shiftB_sdA g k x

end CanonicalJoin

end PaperLib.Combinatorics.Hypergraph.SimplicialChain
