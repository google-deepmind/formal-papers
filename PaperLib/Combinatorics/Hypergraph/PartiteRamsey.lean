module

public import PaperLib.Combinatorics.Hypergraph.Uniform

import PaperLib.Combinatorics.HypergraphRegularity.CompletePartitePacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite Uniform Hypergraphs: Complete Partite Ramsey, Turán, and Supersaturation

This module extends `TauCeti.UniformHypergraph` (`PaperLib.Combinatorics.Hypergraph.Uniform`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with complete `h`-partite
`h`-uniform subhypergraphs, the `h`-partite Ramsey theorem, the Turán-type existence theorem for
balanced complete `h`-partite subhypergraphs `L_h(m)` in dense `h`-uniform hypergraphs,
Erdős–Simonovits hypergraph supersaturation, and a superset counting bound:

1. **Complete `h`-partite subhypergraph span predicate (`IsCompletePartiteSpan`)**:
   `IsCompletePartiteSpan H m S` asserts that `S : Finset V` decomposes as the disjoint union of
   `h` parts `B : Fin h → Finset V` of size `m` such that every transversal `Finset.univ.image f`
   (`∀ i, f i ∈ B i`) is an edge of `H`, together with its finite collection
   `completePartiteSpanFinset H m`.
2. **`h`-partite Ramsey theorem (`exists_monochromatic_complete_partite`)**:
   for positive `h, m, q`, every `q`-coloring of the `h`-fold product of sufficiently large vertex
   sets `A : Fin h → Finset V` admits a monochromatic complete `h`-partite product of parts of
   size `m`, together with the `Fin M` specialization
   `exists_monochromatic_complete_partite_fin`.
3. **Turán-type existence of `L_h(m)` in dense `h`-uniform hypergraphs
   (`exists_isCompletePartiteSpan_of_dense`)**:
   for every `α > 0`, there exists `N₀ ≥ h * m` such that every `h`-uniform hypergraph `H` on a
   finite vertex type `V` with `N₀ ≤ |V|` and `#H.edges ≥ α * |V|.choose h` contains a vertex
   subset `S` spanning `L_h(m)`, proved by averaging over `N₀`-element subsets and random
   balanced `h`-partitions (`Equiv.Perm`) into Erdős's `K_h(m)` theorem
   (`exists_complete_rpartite_of_dense`).
4. **Erdős–Simonovits hypergraph supersaturation (`exists_supersaturation_complete_partite`)**:
   averaging over `K`-element vertex subsets via `sum_card_edges_induce_powersetCard` yields a
   positive fraction `γ * |V| ^ (h * m)` of vertex sets spanning `L_h(m)`.
5. **Superset counting bound (`card_completePartiteSpanFinset_superset_le`)**:
   at most `|V| ^ (h * m - k)` members of `completePartiteSpanFinset H m` contain a given
   `k`-element subset `e`.

## Main declarations

- `PaperLib.UniformHypergraph.IsCompletePartiteSpan`,
  `PaperLib.UniformHypergraph.completePartiteSpanFinset`
- `PaperLib.UniformHypergraph.exists_monochromatic_complete_partite`,
  `PaperLib.UniformHypergraph.exists_monochromatic_complete_partite_fin`
- `PaperLib.UniformHypergraph.exists_isCompletePartiteSpan_of_dense`
- `PaperLib.UniformHypergraph.exists_supersaturation_complete_partite`
- `PaperLib.UniformHypergraph.card_completePartiteSpanFinset_superset_le`

## References

* Nóra Frankl, Attila Jung, István Tomon, *The Quantitative Fractional Helly theorem*,
  arXiv:2402.12268 (2024) (source licensed under CC BY 4.0).
-/

open Finset
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

namespace PaperLib.UniformHypergraph

/-! ### Complete `h`-partite `h`-uniform subhypergraphs -/

section CompletePartiteSpan

variable {h : ℕ} {V : Type*} [DecidableEq V]

/-- A finite vertex subset `S : Finset V` spans a **balanced complete `h`-partite `h`-uniform
subhypergraph** `L_h(m)` of `H` (`IsCompletePartiteSpan H m S`) if `S` is the disjoint union of
`h` parts `B : Fin h → Finset V` each of cardinality `m` such that every transversal
`Finset.univ.image f` (`∀ i, f i ∈ B i`) belongs to `H.edges`. -/
public def IsCompletePartiteSpan (H : UniformHypergraph h V) (m : ℕ) (S : Finset V) : Prop :=
  ∃ B : Fin h → Finset V,
    Pairwise (Function.onFun Disjoint B) ∧
    (∀ i, #(B i) = m) ∧
    univ.biUnion B = S ∧
    ∀ f : Fin h → V, (∀ i, f i ∈ B i) → univ.image f ∈ H.edges

/-- Definitional unfolding of `IsCompletePartiteSpan H m S`. -/
public lemma isCompletePartiteSpan_def (H : UniformHypergraph h V) (m : ℕ) (S : Finset V) :
    IsCompletePartiteSpan H m S =
      (∃ B : Fin h → Finset V,
        Pairwise (Function.onFun Disjoint B) ∧
        (∀ i, #(B i) = m) ∧
        univ.biUnion B = S ∧
        ∀ f : Fin h → V, (∀ i, f i ∈ B i) → univ.image f ∈ H.edges) := by
  rfl

/-- Characterization of `IsCompletePartiteSpan H m S`. -/
public lemma isCompletePartiteSpan_iff {H : UniformHypergraph h V} {m : ℕ}
    {S : Finset V} :
    IsCompletePartiteSpan H m S ↔
      ∃ B : Fin h → Finset V,
        Pairwise (Function.onFun Disjoint B) ∧
        (∀ i, #(B i) = m) ∧
        univ.biUnion B = S ∧
        ∀ f : Fin h → V, (∀ i, f i ∈ B i) → univ.image f ∈ H.edges :=
  Iff.rfl

/-- Every vertex set `S` satisfying `IsCompletePartiteSpan H m S` has cardinality `h * m`. -/
public lemma IsCompletePartiteSpan.card_eq {H : UniformHypergraph h V} {m : ℕ} {S : Finset V}
    (hS : IsCompletePartiteSpan H m S) : #S = h * m := by
  rcases hS with ⟨B, hdisj, hcard, rfl, -⟩
  rw [card_biUnion fun i _ j _ hij ↦ hdisj hij]
  simp [hcard]

/-- `IsCompletePartiteSpan` is monotone in the hyperedge set. -/
public lemma IsCompletePartiteSpan.mono_edges {H₁ H₂ : UniformHypergraph h V} {m : ℕ} {S : Finset V}
    (hS : IsCompletePartiteSpan H₁ m S) (hsub : H₁.edges ⊆ H₂.edges) :
    IsCompletePartiteSpan H₂ m S := by
  rcases hS with ⟨B, hdisj, hcard, hunion, hedges⟩
  exact ⟨B, hdisj, hcard, hunion, fun f hf ↦ hsub (hedges f hf)⟩

/-- If `S ⊆ U`, then `S` spans a complete `h`-partite `L_h(m)` in `H.induce U` iff it does in
`H`. -/
public lemma IsCompletePartiteSpan.subset_induce {H : UniformHypergraph h V} {m : ℕ}
    {S U : Finset V} (hSU : S ⊆ U) :
    IsCompletePartiteSpan (H.induce U) m S ↔ IsCompletePartiteSpan H m S := by
  refine ⟨fun h ↦ h.mono_edges (fun e he ↦ (mem_induce_edges_iff.mp he).1), fun h ↦ ?_⟩
  rcases h with ⟨B, hdisj, hcard, hunion, hedges⟩
  refine ⟨B, hdisj, hcard, hunion, fun f hf ↦ mem_induce_edges_iff.mpr ⟨hedges f hf, ?_⟩⟩
  intro v hv
  rcases mem_image.mp hv with ⟨i, _, rfl⟩
  exact hSU (hunion ▸ mem_biUnion.mpr ⟨i, mem_univ i, hf i⟩)

/-- The finite collection of all vertex subsets `S : Finset V` spanning a balanced complete
`h`-partite `h`-uniform subhypergraph `L_h(m)` in `H`. -/
public noncomputable def completePartiteSpanFinset [Fintype V] (H : UniformHypergraph h V)
    (m : ℕ) : Finset (Finset V) :=
  @Finset.filter (Finset V) (IsCompletePartiteSpan H m) (Classical.decPred _)
    (univ.powersetCard (h * m))

/-- Definitional unfolding of `completePartiteSpanFinset H m`. -/
public lemma completePartiteSpanFinset_def [Fintype V] (H : UniformHypergraph h V) (m : ℕ) :
    completePartiteSpanFinset H m =
      @Finset.filter (Finset V) (IsCompletePartiteSpan H m) (Classical.decPred _)
        (univ.powersetCard (h * m)) := by
  rfl

/-- Membership characterization of `completePartiteSpanFinset H m`. -/
@[simp, grind =] public lemma mem_completePartiteSpanFinset_iff [Fintype V]
    {H : UniformHypergraph h V} {m : ℕ} {S : Finset V} :
    S ∈ completePartiteSpanFinset H m ↔ IsCompletePartiteSpan H m S := by
  rw [completePartiteSpanFinset_def, @mem_filter _ _ (Classical.decPred _), mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨subset_univ S, h.card_eq⟩, h⟩⟩

end CompletePartiteSpan

/-! ### The `h`-partite Ramsey theorem -/

section PartiteRamsey

/-- **`h`-partite Ramsey theorem**: for positive integers `h`, `m`, and `q`, there exists `M ≥ 1`
such that for any type `V`, any `h`-tuple of finite vertex sets `A : Fin h → Finset V` each of
cardinality at least `M`, and any `q`-coloring `col : (Fin h → V) → Fin q`, there exist a color
`c : Fin q` and subsets `B i ⊆ A i` of cardinality `m` such that every transversal
`f : Fin h → V` with `∀ i, f i ∈ B i` receives color `c`. -/
public theorem exists_monochromatic_complete_partite.{u} {h m q : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hq : 1 ≤ q) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ {V : Type u} [DecidableEq V] (A : Fin h → Finset V) (col : (Fin h → V) → Fin q),
        (∀ i, M ≤ #(A i)) →
        ∃ (c : Fin q) (B : Fin h → Finset V),
          (∀ i, B i ⊆ A i) ∧
          (∀ i, #(B i) = m) ∧
          (∀ f : Fin h → V, (∀ i, f i ∈ B i) → col f = c) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨M, hM, hErd⟩ := exists_complete_rpartite_of_dense.{u} hh hm (div_pos one_pos hqpos)
  refine ⟨M, hM, fun {V} _ A col hA ↦ ?_⟩
  let P : Finset (Fin h → V) := Fintype.piFinset A
  let colorClass (c : Fin q) : Finset (Fin h → V) := P.filter fun f ↦ col f = c
  have hsum : ∑ c : Fin q, (#(colorClass c) : ℝ) = (#P : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    exact (card_eq_sum_card_fiberwise (f := col) (s := P) (t := univ) fun _ _ ↦ mem_univ _).symm
  have hsum_ge : ∑ _c : Fin q, (1 / (q : ℝ)) * (#P : ℝ) ≤ ∑ c : Fin q, (#(colorClass c) : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hqpos.ne', one_mul, hsum]
  have hqne : (univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le hqne hsum_ge
  have hPcard : (#P : ℝ) = ∏ i : Fin h, (#(A i) : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
  obtain ⟨g, hginj, hgmem, hgcol⟩ := hErd A (colorClass c) (filter_subset _ _) hA (hPcard ▸ hc)
  refine ⟨c, fun i ↦ univ.image (g i), fun i v hv ↦ ?_, fun i ↦ ?_, fun f hf ↦ ?_⟩
  · rcases mem_image.mp hv with ⟨j, _, rfl⟩
    exact hgmem i j
  · rw [card_image_of_injective _ (hginj i), card_univ, Fintype.card_fin]
  · have hσ : ∀ i : Fin h, ∃ j : Fin m, g i j = f i := fun i ↦ by
      rcases mem_image.mp (hf i) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let σ : Fin h → Fin m := fun i ↦ (hσ i).choose
    have hf_eq : f = fun i ↦ g i (σ i) := funext fun i ↦ (hσ i).choose_spec.symm
    rw [hf_eq]
    exact (mem_filter.mp (hgcol σ)).2

/-- `Fin M` specialization of `exists_monochromatic_complete_partite`: for positive `h, m, q`,
there exists `M ≥ 1` such that every `q`-coloring of `Fin h → Fin M` admits a color `c` and
subsets `B : Fin h → Finset (Fin M)` of cardinality `m` on whose product `col` is constant with
value `c`. -/
public theorem exists_monochromatic_complete_partite_fin {h m q : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hq : 1 ≤ q) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ col : (Fin h → Fin M) → Fin q,
        ∃ (c : Fin q) (B : Fin h → Finset (Fin M)),
          (∀ i, #(B i) = m) ∧
          (∀ f : Fin h → Fin M, (∀ i, f i ∈ B i) → col f = c) := by
  obtain ⟨M, hM, hR⟩ := exists_monochromatic_complete_partite.{0} hh hm hq
  refine ⟨M, hM, fun col ↦ ?_⟩
  obtain ⟨c, B, -, hcard, hcol⟩ := hR (fun _ ↦ univ) col (fun _ ↦ by simp)
  exact ⟨c, B, hcard, hcol⟩

end PartiteRamsey

/-! ### Turán-type existence of `L_h(m)` in dense `h`-uniform hypergraphs -/

section TuranPartite

private lemma exists_perm_image_eq_of_card_eq {V : Type*} [Finite V] [DecidableEq V]
    {e₁ e₂ : Finset V} (hcard : #e₁ = #e₂) :
    ∃ τ : Equiv.Perm V, e₁.image τ = e₂ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hc1 : Fintype.card {v : V // v ∈ e₁} = Fintype.card {v : V // v ∈ e₂} := by
    simpa only [Fintype.card_coe] using hcard
  have hc2 : Fintype.card {v : V // v ∉ e₁} = Fintype.card {v : V // v ∉ e₂} := by
    simpa only [Fintype.card_subtype_compl, Fintype.card_coe] using
      congrArg (Fintype.card V - ·) hcard
  let φ₁ : {v : V // v ∈ e₁} ≃ {v : V // v ∈ e₂} := Fintype.equivOfCardEq hc1
  let φ₂ : {v : V // v ∉ e₁} ≃ {v : V // v ∉ e₂} := Fintype.equivOfCardEq hc2
  let τ : Equiv.Perm V :=
    (Equiv.sumCompl (· ∈ e₁)).symm.trans ((Equiv.sumCongr φ₁ φ₂).trans (Equiv.sumCompl (· ∈ e₂)))
  refine ⟨τ, ?_⟩
  ext w
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change (Equiv.sumCompl (· ∈ e₂))
      ((Equiv.sumCongr φ₁ φ₂) ((Equiv.sumCompl (· ∈ e₁)).symm v)) ∈ e₂
    rw [Equiv.sumCompl_symm_apply_of_pos hv]
    exact (φ₁ ⟨v, hv⟩).property
  · intro hw
    refine ⟨(φ₁.symm ⟨w, hw⟩).val, (φ₁.symm ⟨w, hw⟩).property, ?_⟩
    change (Equiv.sumCompl (· ∈ e₂))
      ((Equiv.sumCongr φ₁ φ₂) ((Equiv.sumCompl (· ∈ e₁)).symm (φ₁.symm ⟨w, hw⟩).val)) = w
    rw [Equiv.sumCompl_symm_apply_of_pos (φ₁.symm ⟨w, hw⟩).property]
    simp

private lemma pairwise_disjoint_part {h t : ℕ} {V : Type*} [DecidableEq V]
    (e₀ : Fin h × Fin t ≃ V) (π : Equiv.Perm V) :
    Pairwise (Function.onFun Disjoint fun i : Fin h ↦
      univ.image fun j : Fin t ↦ π (e₀ (i, j))) := by
  intro i₁ i₂ hij
  change Disjoint _ _
  rw [disjoint_left]
  intro v hv₁ hv₂
  rcases mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
  rcases mem_image.mp hv₂ with ⟨j₂, _, hEq⟩
  exact hij (congrArg Prod.fst (e₀.injective (π.injective hEq))).symm

private lemma injOn_image_piFinset {h : ℕ} {V : Type*} [DecidableEq V]
    {A : Fin h → Finset V} (hdisj : Pairwise (Function.onFun Disjoint A)) :
    Set.InjOn (fun f : Fin h → V ↦ univ.image f) (Fintype.piFinset A) := by
  intro f₁ hf₁ f₂ hf₂ hEq
  have h1 := Fintype.mem_piFinset.mp hf₁
  have h2 := Fintype.mem_piFinset.mp hf₂
  ext i
  have hmem : f₁ i ∈ univ.image f₂ := by
    change univ.image f₁ = univ.image f₂ at hEq
    exact hEq ▸ mem_image_of_mem f₁ (mem_univ i)
  rcases mem_image.mp hmem with ⟨j, _, hj⟩
  have hij : j = i := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) (h2 j) (hj.symm ▸ h1 i)
  exact hj.symm.trans (by rw [hij])

private lemma card_perm_transversal_eq {h t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (e₀ : Fin h × Fin t ≃ V) (e : Finset V) (he : #e = h) :
    let part (π : Equiv.Perm V) (i : Fin h) : Finset V :=
      univ.image fun j : Fin t ↦ π (e₀ (i, j))
    let T (π : Equiv.Perm V) : Finset (Finset V) :=
      (Fintype.piFinset (part π)).image fun f ↦ univ.image f
    (#(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) : ℝ) * ((Fintype.card V).choose h : ℝ) =
      (Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h := by
  intro part T
  have hpart_disj : ∀ π : Equiv.Perm V, Pairwise (Function.onFun Disjoint (part π)) :=
    pairwise_disjoint_part e₀
  have hpart_card : ∀ π : Equiv.Perm V, ∀ i : Fin h, #(part π i) = t := fun π i ↦ by
    rw [card_image_of_injective _ fun j₁ j₂ hEq ↦
      congrArg Prod.snd (e₀.injective (π.injective hEq)), card_univ, Fintype.card_fin]
  have hT_sub : ∀ π : Equiv.Perm V, T π ⊆ univ.powersetCard h := by
    intro π s hs
    rcases mem_image.mp hs with ⟨f, hf, rfl⟩
    have hfmem := Fintype.mem_piFinset.mp hf
    have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦ by
      by_contra hne
      exact disjoint_left.mp (hpart_disj π hne) (hfmem i₁) (hEq ▸ hfmem i₂)
    exact mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]⟩
  have hT_card : ∀ π : Equiv.Perm V, #(T π) = t ^ h := fun π ↦ by
    rw [card_image_of_injOn (injOn_image_piFinset (hpart_disj π)), Fintype.card_piFinset]
    simp [hpart_card]
  have hmem_T_comp : ∀ (π τ : Equiv.Perm V) (s : Finset V),
      s.image τ ∈ T (τ * π) ↔ s ∈ T π := by
    intro π τ s
    simp only [T, mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨f, hf, hEq⟩
      refine ⟨fun i ↦ τ.symm (f i), fun i ↦ ?_, ?_⟩
      · rcases mem_image.mp (hf i) with ⟨j, _, hj⟩
        refine mem_image.mpr ⟨j, mem_univ j, ?_⟩
        dsimp only
        rw [← hj]
        simp [Equiv.Perm.mul_apply]
      · ext v
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hmem : f i ∈ s.image τ := hEq ▸ mem_image_of_mem f (mem_univ i)
          rcases mem_image.mp hmem with ⟨w, hw, hwf⟩
          rwa [← hwf, Equiv.symm_apply_apply]
        · intro hv
          have hmem : τ v ∈ univ.image f := hEq.symm ▸ mem_image_of_mem τ hv
          rcases mem_image.mp hmem with ⟨i, _, hi⟩
          exact ⟨i, by rw [hi, Equiv.symm_apply_apply]⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun i ↦ τ (f i), fun i ↦ ?_, by rw [image_image]; rfl⟩
      rcases mem_image.mp (hf i) with ⟨j, _, hj⟩
      exact mem_image.mpr ⟨j, mem_univ j, by simp [Equiv.Perm.mul_apply, hj]⟩
  have hconst : ∀ s ∈ (univ : Finset V).powersetCard h,
      #(univ.filter fun π : Equiv.Perm V ↦ s ∈ T π) =
        #(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := exists_perm_image_eq_of_card_eq (he.trans (mem_powersetCard.mp hs).2.symm)
    refine card_bij (fun π _ ↦ τ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hsπ : e.image τ ∈ T π := hτ.symm ▸ (mem_filter.mp hπ).2
      have hπ' : τ * (τ⁻¹ * π) = π := by simp
      exact (hmem_T_comp (τ⁻¹ * π) τ e).mp (hπ'.symm ▸ hsπ)
    · intro π₁ _ π₂ _ hEq
      exact mul_left_cancel hEq
    · intro π hπ
      refine ⟨τ * π, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rw [← hτ]
      exact (hmem_T_comp π τ e).mpr (mem_filter.mp hπ).2
  have hdc : ∑ s ∈ (univ : Finset V).powersetCard h,
      #(univ.filter fun π : Equiv.Perm V ↦ s ∈ T π) =
      ∑ π : Equiv.Perm V, #(T π) := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hT_sub π), ← card_eq_sum_ones]
  have hnat : #(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) * (Fintype.card V).choose h =
      Fintype.card (Equiv.Perm V) * t ^ h := by
    calc #(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) * (Fintype.card V).choose h
        = #((univ : Finset V).powersetCard h) *
            #(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) := by
          rw [card_powersetCard, card_univ, mul_comm]
      _ = ∑ s ∈ (univ : Finset V).powersetCard h,
            #(univ.filter fun π : Equiv.Perm V ↦ s ∈ T π) := by
          rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
      _ = ∑ π : Equiv.Perm V, #(T π) := hdc
      _ = Fintype.card (Equiv.Perm V) * t ^ h := by
          simp_rw [hT_card]
          rw [sum_const, card_univ, smul_eq_mul]
  exact_mod_cast hnat

private def restrictToFinset {h : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph h V) (U : Finset V) :
    UniformHypergraph h {v : V // v ∈ U} where
  edges := ((H.induce U).edges.attach).image fun e ↦
    e.val.attach.image fun x ↦ (⟨x.val,
        (mem_induce_edges_iff.mp e.property).2 x.property⟩ : {v : V // v ∈ U})
  edge_card e' he' := by
    rcases mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
    rw [card_image_of_injective _ fun ⟨a, _⟩ ⟨b, _⟩ hEq ↦ by
      simpa using congrArg Subtype.val hEq, card_attach]
    exact H.edge_card e (mem_induce_edges_iff.mp he).1

private lemma card_edges_restrictToFinset {h : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph h V) (U : Finset V) :
    #(restrictToFinset H U).edges = #(H.induce U).edges := by
  dsimp only [restrictToFinset]
  rw [card_image_of_injective, card_attach]
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
  dsimp only at hEq
  apply Subtype.ext
  ext v
  change v ∈ e₁ ↔ v ∈ e₂
  constructor
  · intro hv
    have hmem : (⟨v, (mem_induce_edges_iff.mp he₁).2 hv⟩ : {y : V // y ∈ U}) ∈
        e₂.attach.image fun x ↦ ⟨x.val, (mem_induce_edges_iff.mp he₂).2 x.property⟩ := by
      rw [← hEq]
      exact mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
    rcases mem_image.mp hmem with ⟨⟨w, hw⟩, _, hvw⟩
    have hwv : w = v := congrArg Subtype.val hvw
    exact hwv ▸ hw
  · intro hv
    have hmem : (⟨v, (mem_induce_edges_iff.mp he₂).2 hv⟩ : {y : V // y ∈ U}) ∈
        e₁.attach.image fun x ↦ ⟨x.val, (mem_induce_edges_iff.mp he₁).2 x.property⟩ := by
      rw [hEq]
      exact mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
    rcases mem_image.mp hmem with ⟨⟨w, hw⟩, _, hvw⟩
    have hwv : w = v := congrArg Subtype.val hvw
    exact hwv ▸ hw

private lemma isCompletePartiteSpan_of_restrictToFinset {h m : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph h V} {U : Finset V} {S' : Finset {v : V // v ∈ U}}
    (hS' : IsCompletePartiteSpan (restrictToFinset H U) m S') :
    ∃ S : Finset V, IsCompletePartiteSpan H m S ∧ S ⊆ U := by
  rcases hS' with ⟨B', hB'disj, hB'card, -, hB'edges⟩
  let B : Fin h → Finset V := fun i ↦ (B' i).image Subtype.val
  refine ⟨univ.biUnion B, ⟨B, ?_, ?_, rfl, ?_⟩, ?_⟩
  · intro i₁ i₂ hij
    change Disjoint (B i₁) (B i₂)
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_image.mp hv₂ with ⟨x₂, hx₂, hEq⟩
    exact disjoint_left.mp (hB'disj hij) hx₁ ((Subtype.ext hEq.symm) ▸ hx₂)
  · intro i
    rw [card_image_of_injective _ Subtype.val_injective, hB'card i]
  · intro f hf
    have hf' : ∀ i : Fin h, ∃ x ∈ B' i, x.val = f i := fun i ↦ by
      rcases mem_image.mp (hf i) with ⟨x, hx, hxf⟩
      exact ⟨x, hx, hxf⟩
    let f' : Fin h → {v : V // v ∈ U} := fun i ↦ (hf' i).choose
    have hf'_mem : ∀ i, f' i ∈ B' i := fun i ↦ (hf' i).choose_spec.1
    have hf'_val : ∀ i, (f' i).val = f i := fun i ↦ (hf' i).choose_spec.2
    have hedge' := hB'edges f' hf'_mem
    rcases mem_image.mp hedge' with ⟨⟨e, he⟩, _, heEq⟩
    have himg_eq : univ.image f = e := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : f' i ∈ e.attach.image fun x ↦
            (⟨x.val, (mem_induce_edges_iff.mp he).2 x.property⟩ : {y : V // y ∈ U}) := by
          rw [heEq]
          exact mem_image_of_mem f' (mem_univ i)
        rcases mem_image.mp hmem with ⟨⟨w, hw⟩, _, hEq⟩
        exact ((congrArg Subtype.val hEq).trans (hf'_val i)) ▸ hw
      · intro hv
        have hmem : (⟨v, (mem_induce_edges_iff.mp he).2 hv⟩ : {y : V // y ∈ U}) ∈
            univ.image f' := by
          rw [← heEq]
          exact mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
        rcases mem_image.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, (hf'_val i).symm.trans (congrArg Subtype.val hi)⟩
    rw [himg_eq]
    exact (mem_induce_edges_iff.mp he).1
  · intro v hv
    rcases mem_biUnion.mp hv with ⟨i, _, hvi⟩
    rcases mem_image.mp hvi with ⟨x, _, rfl⟩
    exact x.property

private lemma exists_isCompletePartiteSpan_of_dense_exact.{u} {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    {α : ℝ} (hα : 0 < α) :
    ∃ K : ℕ, h * m ≤ K ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph h V),
        Fintype.card V = K →
        α * (K.choose h : ℝ) ≤ (#H.edges : ℝ) →
        ∃ S : Finset V, IsCompletePartiteSpan H m S := by
  obtain ⟨N₀, hN₀, hErd⟩ := exists_complete_rpartite_of_dense.{u} hh hm hα
  let t : ℕ := max N₀ m
  have htN₀ : N₀ ≤ t := le_max_left N₀ m
  have htm : m ≤ t := le_max_right N₀ m
  have ht1 : 1 ≤ t := hN₀.trans htN₀
  refine ⟨h * t, Nat.mul_le_mul_left h htm, fun {V} _ _ H hcard hdens ↦ ?_⟩
  have hecard : Fintype.card (Fin h × Fin t) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard]
  let e₀ : Fin h × Fin t ≃ V := Fintype.equivOfCardEq hecard
  let part (π : Equiv.Perm V) (i : Fin h) : Finset V :=
    univ.image fun j : Fin t ↦ π (e₀ (i, j))
  let T (π : Equiv.Perm V) : Finset (Finset V) :=
    (Fintype.piFinset (part π)).image fun f ↦ univ.image f
  have hpart_disj : ∀ π : Equiv.Perm V, Pairwise (Function.onFun Disjoint (part π)) :=
    pairwise_disjoint_part e₀
  have hpart_card : ∀ π : Equiv.Perm V, ∀ i : Fin h, #(part π i) = t := fun π i ↦ by
    rw [card_image_of_injective _ fun j₁ j₂ hEq ↦
      congrArg Prod.snd (e₀.injective (π.injective hEq)), card_univ, Fintype.card_fin]
  have hchoose_pos : (0 : ℝ) < ((h * t).choose h : ℝ) := by
    have hle : h ≤ h * t := Nat.le_mul_of_pos_right h (by omega)
    exact_mod_cast Nat.choose_pos hle
  have hsum_eq :
      (∑ π : Equiv.Perm V, (#(H.edges ∩ T π) : ℝ)) * ((h * t).choose h : ℝ) =
        (#H.edges : ℝ) * (Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h := by
    have hdc : ∑ π : Equiv.Perm V, #(H.edges ∩ T π) =
        ∑ e ∈ H.edges, #(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) := by
      have h1 : ∀ π : Equiv.Perm V,
          #(H.edges ∩ T π) = ∑ e ∈ H.edges, if e ∈ T π then 1 else 0 := fun π ↦ by
        rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter]
      rw [sum_congr rfl fun π _ ↦ h1 π, sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← sum_filter, ← card_eq_sum_ones]
    rw [← Nat.cast_sum, hdc, Nat.cast_sum, sum_mul]
    have hterm : ∀ e ∈ H.edges,
        (#(univ.filter fun π : Equiv.Perm V ↦ e ∈ T π) : ℝ) * ((h * t).choose h : ℝ) =
          (Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h := fun e he ↦ by
      rw [← hcard]
      exact card_perm_transversal_eq e₀ e (H.edge_card e he)
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_assoc]
  have hsum_ge :
      ∑ _π : Equiv.Perm V, α * (t : ℝ) ^ h ≤ ∑ π : Equiv.Perm V, (#(H.edges ∩ T π) : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hmul : (Fintype.card (Equiv.Perm V) : ℝ) * (α * (t : ℝ) ^ h) * ((h * t).choose h : ℝ) ≤
        (∑ π : Equiv.Perm V, (#(H.edges ∩ T π) : ℝ)) * ((h * t).choose h : ℝ) := by
      rw [hsum_eq]
      have hnonneg : 0 ≤ (Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h := by positivity
      calc (Fintype.card (Equiv.Perm V) : ℝ) * (α * (t : ℝ) ^ h) * ((h * t).choose h : ℝ)
          = (α * ((h * t).choose h : ℝ)) * ((Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h) := by
            ring
        _ ≤ (#H.edges : ℝ) * ((Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h) :=
            mul_le_mul_of_nonneg_right hdens hnonneg
        _ = (#H.edges : ℝ) * (Fintype.card (Equiv.Perm V) : ℝ) * (t : ℝ) ^ h := by ring
    exact le_of_mul_le_mul_right hmul hchoose_pos
  obtain ⟨π, -, hπ⟩ := exists_le_of_sum_le (⟨Equiv.refl V, mem_univ _⟩ :
    (univ : Finset (Equiv.Perm V)).Nonempty) hsum_ge
  let E : Finset (Fin h → V) := (Fintype.piFinset (part π)).filter fun f ↦ univ.image f ∈ H.edges
  have hEcard : #E = #(H.edges ∩ T π) := by
    refine card_bij (fun f _ ↦ univ.image f) ?_ ?_ ?_
    · intro f hf
      rcases mem_filter.mp hf with ⟨hfp, hfe⟩
      exact mem_inter.mpr ⟨hfe, mem_image.mpr ⟨f, hfp, rfl⟩⟩
    · intro f₁ hf₁ f₂ hf₂ hEq
      exact injOn_image_piFinset (hpart_disj π)
        (mem_filter.mp hf₁).1 (mem_filter.mp hf₂).1 hEq
    · intro e he
      rcases mem_inter.mp he with ⟨heH, heT⟩
      rcases mem_image.mp heT with ⟨f, hfp, rfl⟩
      exact ⟨f, mem_filter.mpr ⟨hfp, heH⟩, rfl⟩
  have hE_dens : α * (∏ i : Fin h, (#(part π i) : ℝ)) ≤ (#E : ℝ) := by
    have hprod : ∏ i : Fin h, (#(part π i) : ℝ) = (t : ℝ) ^ h := by
      simp [hpart_card]
    rw [hprod, hEcard]
    exact hπ
  obtain ⟨g, hginj, hgmem, hgedge⟩ := hErd (part π) E (filter_subset _ _)
    (fun i ↦ by rw [hpart_card π i]; exact htN₀) hE_dens
  let B : Fin h → Finset V := fun i ↦ univ.image (g i)
  refine ⟨univ.biUnion B, B, ?_, ?_, rfl, ?_⟩
  · intro i₁ i₂ hij
    refine (hpart_disj π hij).mono ?_ ?_
    · intro v hv
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      exact hgmem i₁ j
    · intro v hv
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      exact hgmem i₂ j
  · intro i
    rw [card_image_of_injective _ (hginj i), card_univ, Fintype.card_fin]
  · intro f hf
    have hσ : ∀ i : Fin h, ∃ j : Fin m, g i j = f i := fun i ↦ by
      rcases mem_image.mp (hf i) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let σ : Fin h → Fin m := fun i ↦ (hσ i).choose
    have hf_eq : f = fun i ↦ g i (σ i) := funext fun i ↦ (hσ i).choose_spec.symm
    rw [hf_eq]
    exact (mem_filter.mp (hgedge σ)).2

/-- **Turán-type existence of `L_h(m)` in dense `h`-uniform hypergraphs**: for `1 ≤ h`, `1 ≤ m`,
and `0 < α`, there exists `N₀ ≥ h * m` such that every `h`-uniform hypergraph `H` on a finite
vertex type `V` with `N₀ ≤ |V|` and at least `α * |V|.choose h` edges contains a vertex subset
`S` satisfying `IsCompletePartiteSpan H m S`. -/
public theorem exists_isCompletePartiteSpan_of_dense.{u} {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, h * m ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph h V),
        N₀ ≤ Fintype.card V →
        α * ((Fintype.card V).choose h : ℝ) ≤ (#H.edges : ℝ) →
        ∃ S : Finset V, IsCompletePartiteSpan H m S := by
  obtain ⟨K, hhmK, hExact⟩ := exists_isCompletePartiteSpan_of_dense_exact.{u} hh hm hα
  have hhK : h ≤ K := (Nat.le_mul_of_pos_right h hm).trans hhmK
  refine ⟨K, hhmK, fun {V} _ _ H hKn hdens ↦ ?_⟩
  let n : ℕ := Fintype.card V
  let P : Finset (Finset V) := univ.powersetCard K
  have hsum_induce :
      ∑ U ∈ P, (#(H.induce U).edges : ℝ) =
        (#H.edges : ℝ) * ((n - h).choose (K - h) : ℝ) := by
    have hnat := H.sum_card_edges_induce_powersetCard univ hhK (by simpa [n] using hKn)
    rw [induce_univ, card_univ] at hnat
    exact_mod_cast hnat
  have hsum_ge :
      ∑ _U ∈ P, α * (K.choose h : ℝ) ≤ ∑ U ∈ P, (#(H.induce U).edges : ℝ) := by
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, hsum_induce]
    have hcast : (n.choose K : ℝ) * (K.choose h : ℝ) =
        (n.choose h : ℝ) * ((n - h).choose (K - h) : ℝ) := by
      exact_mod_cast Nat.choose_mul hhK
    have hnonneg : 0 ≤ ((n - h).choose (K - h) : ℝ) := by positivity
    calc (n.choose K : ℝ) * (α * (K.choose h : ℝ))
        = α * ((n.choose K : ℝ) * (K.choose h : ℝ)) := by ring
      _ = (α * (n.choose h : ℝ)) * ((n - h).choose (K - h) : ℝ) := by rw [hcast]; ring
      _ ≤ (#H.edges : ℝ) * ((n - h).choose (K - h) : ℝ) :=
          mul_le_mul_of_nonneg_right hdens hnonneg
  have hPne : P.Nonempty := powersetCard_nonempty.mpr (by simpa [n] using hKn)
  obtain ⟨U, hUP, hUdens⟩ := exists_le_of_sum_le hPne hsum_ge
  have hUcard : Fintype.card {v : V // v ∈ U} = K := by
    rw [Fintype.card_coe, (mem_powersetCard.mp hUP).2]
  obtain ⟨S', hS'⟩ := hExact (restrictToFinset H U) hUcard
    (by rwa [card_edges_restrictToFinset])
  obtain ⟨S, hSspan, -⟩ := isCompletePartiteSpan_of_restrictToFinset hS'
  exact ⟨S, hSspan⟩

end TuranPartite

/-! ### Erdős–Simonovits hypergraph supersaturation and superset counting -/

section Supersaturation

private lemma card_powersetCard_filter_subset {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℕ} (hab : a ≤ b) {e : Finset V} (he : #e = a) :
    #((univ.powersetCard b).filter (e ⊆ ·)) = (Fintype.card V - a).choose (b - a) := by
  have hbij : #((univ.powersetCard b).filter (e ⊆ ·)) =
      #((univ \ e).powersetCard (b - a)) := by
    refine card_bij (fun S _ ↦ S \ e) ?_ ?_ ?_
    · intro S hS
      rcases mem_filter.mp hS with ⟨hSb, heS⟩
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl, by
        rw [card_sdiff_of_subset heS, (mem_powersetCard.mp hSb).2, he]⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hS₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hS₂).2, hEq]
    · intro W hW
      rcases mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
      have hdisj : Disjoint e W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
      refine ⟨e ∪ W, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        subset_union_left⟩, union_sdiff_cancel_left hdisj⟩
      rw [card_union_of_disjoint hdisj, he, hWcard, Nat.add_sub_of_le hab]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ, he]

/-- **Erdős–Simonovits hypergraph supersaturation for `L_h(m)`**: for `1 ≤ h`, `1 ≤ m`, and
`0 < α`, there exist `γ > 0` and `N₀ ≥ h * m` such that every `h`-uniform hypergraph `H` on a
finite vertex type `V` with `N₀ ≤ |V|` and `#H.edges ≥ α * |V|.choose h` contains at least
`γ * |V| ^ (h * m)` vertex subsets `S` spanning a balanced complete `h`-partite `L_h(m)`. -/
public theorem exists_supersaturation_complete_partite.{u} {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    {α : ℝ} (hα : 0 < α) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ h * m ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph h V),
        N₀ ≤ Fintype.card V →
        α * ((Fintype.card V).choose h : ℝ) ≤ (#H.edges : ℝ) →
        γ * ((Fintype.card V : ℝ) ^ (h * m)) ≤ (#(completePartiteSpanFinset H m) : ℝ) := by
  have hα2 : 0 < α / 2 := half_pos hα
  obtain ⟨K, hhmK, hTuran⟩ := exists_isCompletePartiteSpan_of_dense.{u} hh hm hα2
  have hhK : h ≤ K := (Nat.le_mul_of_pos_right h hm).trans hhmK
  let s : ℕ := h * m
  have hsK : s ≤ K := hhmK
  let γ : ℝ := (α / 2) / (2 ^ s * ((K.choose s : ℕ) : ℝ) * ((s.factorial : ℕ) : ℝ))
  have hKchoose_pos : (0 : ℝ) < (K.choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hsK)
  have hsfact_pos : (0 : ℝ) < (s.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    positivity
  let N₀ : ℕ := max K (2 * s)
  refine ⟨γ, N₀, hγ_pos, hhmK.trans (le_max_left _ _), fun {V} _ _ H hn hdens ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hKn : K ≤ n := (le_max_left K (2 * s)).trans hn
  have h2sn : 2 * s ≤ n := (le_max_right K (2 * s)).trans hn
  have hsn : s ≤ n := (by omega : s ≤ 2 * s).trans h2sn
  let P : Finset (Finset V) := univ.powersetCard K
  let Good : Finset (Finset V) :=
    P.filter fun U ↦ (α / 2) * (K.choose h : ℝ) ≤ (#(H.induce U).edges : ℝ)
  have hsum_induce :
      ∑ U ∈ P, (#(H.induce U).edges : ℝ) =
        (#H.edges : ℝ) * ((n - h).choose (K - h) : ℝ) := by
    have hnat := H.sum_card_edges_induce_powersetCard univ hhK (by simpa [n] using hKn)
    rw [induce_univ, card_univ] at hnat
    exact_mod_cast hnat
  have hGood_lb : (α / 2) * (n.choose K : ℝ) ≤ (#Good : ℝ) := by
    have hsum_lb : α * (n.choose K : ℝ) * (K.choose h : ℝ) ≤
        ∑ U ∈ P, (#(H.induce U).edges : ℝ) := by
      rw [hsum_induce]
      have hcast : (n.choose K : ℝ) * (K.choose h : ℝ) =
          (n.choose h : ℝ) * ((n - h).choose (K - h) : ℝ) := by
        exact_mod_cast Nat.choose_mul hhK
      have hnonneg : 0 ≤ ((n - h).choose (K - h) : ℝ) := by positivity
      calc α * (n.choose K : ℝ) * (K.choose h : ℝ)
          = α * ((n.choose K : ℝ) * (K.choose h : ℝ)) := by ring
        _ = (α * (n.choose h : ℝ)) * ((n - h).choose (K - h) : ℝ) := by rw [hcast]; ring
        _ ≤ (#H.edges : ℝ) * ((n - h).choose (K - h) : ℝ) :=
            mul_le_mul_of_nonneg_right hdens hnonneg
    have hsum_ub : ∑ U ∈ P, (#(H.induce U).edges : ℝ) ≤
        (#Good : ℝ) * (K.choose h : ℝ) +
          (n.choose K : ℝ) * ((α / 2) * (K.choose h : ℝ)) := by
      have hterm : ∀ U ∈ P, (#(H.induce U).edges : ℝ) ≤
          (if U ∈ Good then (K.choose h : ℝ) else 0) + (α / 2) * (K.choose h : ℝ) := fun U hU ↦ by
        have hUcard : #U = K := (mem_powersetCard.mp hU).2
        split_ifs with hUG
        · have hle : #(H.induce U).edges ≤ K.choose h := by
            rw [edges_induce, ← hUcard]
            exact H.card_filter_edges_le U
          have hle' : (#(H.induce U).edges : ℝ) ≤ (K.choose h : ℝ) := by exact_mod_cast hle
          have : 0 ≤ (α / 2) * (K.choose h : ℝ) := by positivity
          linarith
        · have hlt : (#(H.induce U).edges : ℝ) < (α / 2) * (K.choose h : ℝ) :=
            not_le.mp fun hge ↦ hUG (mem_filter.mpr ⟨hU, hge⟩)
          linarith
      calc ∑ U ∈ P, (#(H.induce U).edges : ℝ)
          ≤ ∑ U ∈ P, ((if U ∈ Good then (K.choose h : ℝ) else 0) +
              (α / 2) * (K.choose h : ℝ)) := sum_le_sum hterm
        _ = (#Good : ℝ) * (K.choose h : ℝ) +
              (n.choose K : ℝ) * ((α / 2) * (K.choose h : ℝ)) := by
            rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _),
              sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_powersetCard, card_univ]
    have hKh_pos : (0 : ℝ) < (K.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hhK)
    nlinarith
  have hGood_has_span : ∀ U ∈ Good, ∃ S ∈ completePartiteSpanFinset H m, S ⊆ U := by
    intro U hU
    rcases mem_filter.mp hU with ⟨hUP, hUdens⟩
    have hUtype_card : Fintype.card {v : V // v ∈ U} = K := by
      rw [Fintype.card_coe, (mem_powersetCard.mp hUP).2]
    obtain ⟨S', hS'⟩ := hTuran (restrictToFinset H U) hUtype_card.ge
      (by rwa [card_edges_restrictToFinset, hUtype_card])
    obtain ⟨S, hSspan, hSU⟩ := isCompletePartiteSpan_of_restrictToFinset hS'
    exact ⟨S, mem_completePartiteSpanFinset_iff.mpr hSspan, hSU⟩
  have hGood_le : #Good ≤ #(completePartiteSpanFinset H m) * (n - s).choose (K - s) := by
    calc #Good
        = ∑ _U ∈ Good, 1 := by simp
      _ ≤ ∑ U ∈ Good, ∑ S ∈ completePartiteSpanFinset H m, if S ⊆ U then 1 else 0 := by
          refine sum_le_sum fun U hU ↦ ?_
          obtain ⟨S, hS, hSU⟩ := hGood_has_span U hU
          calc 1 = (if S ⊆ U then 1 else 0) := by simp [hSU]
            _ ≤ ∑ S' ∈ completePartiteSpanFinset H m, if S' ⊆ U then 1 else 0 :=
                single_le_sum (f := fun S' ↦ if S' ⊆ U then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) hS
      _ ≤ ∑ U ∈ P, ∑ S ∈ completePartiteSpanFinset H m, if S ⊆ U then 1 else 0 :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ S ∈ completePartiteSpanFinset H m, ∑ U ∈ P, if S ⊆ U then 1 else 0 := sum_comm
      _ = #(completePartiteSpanFinset H m) * (n - s).choose (K - s) := by
          have hfiber : ∀ S ∈ completePartiteSpanFinset H m,
              (∑ U ∈ P, if S ⊆ U then 1 else 0) = (n - s).choose (K - s) := fun S hS ↦ by
            rw [← sum_filter, ← card_eq_sum_ones]
            exact card_powersetCard_filter_subset hsK
              (mem_completePartiteSpanFinset_iff.mp hS).card_eq
          rw [sum_congr rfl hfiber, sum_const, smul_eq_mul]
  have hns_pos : (0 : ℝ) < ((n - s).choose (K - s) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hKn s))
  have hspan_choose :
      (α / 2) * (n.choose s : ℝ) ≤
        (#(completePartiteSpanFinset H m) : ℝ) * (K.choose s : ℝ) := by
    have h1 : (α / 2) * (n.choose K : ℝ) * (K.choose s : ℝ) ≤
        (#(completePartiteSpanFinset H m) : ℝ) * ((n - s).choose (K - s) : ℝ) *
          (K.choose s : ℝ) := by
      have hGood_le' : (#Good : ℝ) ≤
          (#(completePartiteSpanFinset H m) : ℝ) * ((n - s).choose (K - s) : ℝ) := by
        exact_mod_cast hGood_le
      exact mul_le_mul_of_nonneg_right (hGood_lb.trans hGood_le') hKchoose_pos.le
    have hcast : (n.choose K : ℝ) * (K.choose s : ℝ) =
        (n.choose s : ℝ) * ((n - s).choose (K - s) : ℝ) := by
      exact_mod_cast Nat.choose_mul hsK
    have h2 : (α / 2) * (n.choose s : ℝ) * ((n - s).choose (K - s) : ℝ) ≤
        (#(completePartiteSpanFinset H m) : ℝ) * (K.choose s : ℝ) *
          ((n - s).choose (K - s) : ℝ) := by
      calc (α / 2) * (n.choose s : ℝ) * ((n - s).choose (K - s) : ℝ)
          = (α / 2) * ((n.choose s : ℝ) * ((n - s).choose (K - s) : ℝ)) := by ring
        _ = (α / 2) * ((n.choose K : ℝ) * (K.choose s : ℝ)) := by rw [hcast]
        _ = (α / 2) * (n.choose K : ℝ) * (K.choose s : ℝ) := by ring
        _ ≤ (#(completePartiteSpanFinset H m) : ℝ) * ((n - s).choose (K - s) : ℝ) *
              (K.choose s : ℝ) := h1
        _ = (#(completePartiteSpanFinset H m) : ℝ) * (K.choose s : ℝ) *
              ((n - s).choose (K - s) : ℝ) := by ring
    exact le_of_mul_le_mul_right h2 hns_pos
  have hdesc_lb : (n : ℝ) ^ s ≤ (2 : ℝ) ^ s * ((n.descFactorial s : ℕ) : ℝ) := by
    have hnat : n ^ s ≤ 2 ^ s * n.descFactorial s := by
      rw [Nat.descFactorial_eq_prod_range]
      have hpow : n ^ s = ∏ _j ∈ range s, n := by rw [prod_const, card_range]
      have h2pow : 2 ^ s = ∏ _j ∈ range s, 2 := by rw [prod_const, card_range]
      rw [hpow, h2pow, ← prod_mul_distrib]
      refine prod_le_prod fun j hj ↦ ?_
      have hjlt : j < s := mem_range.mp hj
      omega
    exact_mod_cast hnat
  have hchoose_lb : (n : ℝ) ^ s ≤
      (2 : ℝ) ^ s * (s.factorial : ℝ) * (n.choose s : ℝ) := by
    have hfac : ((n.descFactorial s : ℕ) : ℝ) = (s.factorial : ℝ) * (n.choose s : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n s
    calc (n : ℝ) ^ s ≤ (2 : ℝ) ^ s * ((n.descFactorial s : ℕ) : ℝ) := hdesc_lb
      _ = (2 : ℝ) ^ s * (s.factorial : ℝ) * (n.choose s : ℝ) := by rw [hfac]; ring
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ s * (K.choose s : ℝ) * (s.factorial : ℝ) := by positivity
  calc γ * ((n : ℝ) ^ s)
      = ((α / 2) * (n : ℝ) ^ s) / ((2 : ℝ) ^ s * (K.choose s : ℝ) * (s.factorial : ℝ)) := by
        dsimp only [γ]; ring
    _ ≤ ((α / 2) * ((2 : ℝ) ^ s * (s.factorial : ℝ) * (n.choose s : ℝ))) /
          ((2 : ℝ) ^ s * (K.choose s : ℝ) * (s.factorial : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose_lb hα2.le) hden_pos.le
    _ = ((α / 2) * (n.choose s : ℝ)) / (K.choose s : ℝ) := by
        have h2s : ((2 : ℝ) ^ s * (s.factorial : ℝ)) ≠ 0 := by positivity
        field_simp [h2s, hKchoose_pos.ne']
    _ ≤ ((#(completePartiteSpanFinset H m) : ℝ) * (K.choose s : ℝ)) / (K.choose s : ℝ) :=
        div_le_div_of_nonneg_right hspan_choose hKchoose_pos.le
    _ = (#(completePartiteSpanFinset H m) : ℝ) := mul_div_cancel_right₀ _ hKchoose_pos.ne'

/-- **Superset counting bound for `completePartiteSpanFinset`**: for any `k ≤ h * m` and any
`k`-element vertex subset `e : Finset V`, at most `|V| ^ (h * m - k)` members of
`completePartiteSpanFinset H m` contain `e`. -/
public theorem card_completePartiteSpanFinset_superset_le {h m k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (H : UniformHypergraph h V) (hk : k ≤ h * m) {e : Finset V} (he : #e = k) :
    #((completePartiteSpanFinset H m).filter (e ⊆ ·)) ≤ (Fintype.card V) ^ (h * m - k) := by
  have hsub : (completePartiteSpanFinset H m).filter (e ⊆ ·) ⊆
      (univ.powersetCard (h * m)).filter (e ⊆ ·) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSm, heS⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ S, (mem_completePartiteSpanFinset_iff.mp hSm).card_eq⟩, heS⟩
  calc #((completePartiteSpanFinset H m).filter (e ⊆ ·))
      ≤ #((univ.powersetCard (h * m)).filter (e ⊆ ·)) := card_le_card hsub
    _ = (Fintype.card V - k).choose (h * m - k) := card_powersetCard_filter_subset hk he
    _ ≤ (Fintype.card V).choose (h * m - k) := Nat.choose_le_choose _ (Nat.sub_le _ _)
    _ ≤ (Fintype.card V).descFactorial (h * m - k) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (Fintype.card V) ^ (h * m - k) := Nat.descFactorial_le_pow _ _

end Supersaturation

/-! ### Non-vacuity and separation witnesses on `Fin 4` -/

section Witnesses

private theorem exists_nontrivial_isCompletePartiteSpan_witnesses :
    IsCompletePartiteSpan (complete 2 (Fin 4)) 2 univ ∧
      univ ∈ completePartiteSpanFinset (complete 2 (Fin 4)) 2 ∧
      ¬ IsCompletePartiteSpan (empty 2 (Fin 4)) 2 univ ∧
      completePartiteSpanFinset (empty 2 (Fin 4)) 2 = ∅ := by
  have hpos : IsCompletePartiteSpan (complete 2 (Fin 4)) 2 univ := by
    let B : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hij
      change Disjoint (B i₁) (B i₂)
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [B]
    · intro i
      fin_cases i <;> decide
    · ext x
      fin_cases x <;> simp [B]
    · intro f hf
      rw [mem_edges_complete]
      have hf0 : f 0 ∈ ({0, 1} : Finset (Fin 4)) := by simpa [B] using hf 0
      have hf1 : f 1 ∈ ({2, 3} : Finset (Fin 4)) := by simpa [B] using hf 1
      have hne : f 0 ≠ f 1 := fun hEq ↦ by
        have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
        exact disjoint_left.mp hdisj hf0 (hEq ▸ hf1)
      have hinj : Function.Injective f := fun i₁ i₂ hEq ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exact absurd hEq hne
        · exact absurd hEq.symm hne
        · rfl
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hneg : ∀ S : Finset (Fin 4), ¬ IsCompletePartiteSpan (empty 2 (Fin 4)) 2 S := by
    rintro S ⟨B, -, hcard, -, hedges⟩
    have hne : ∀ i : Fin 2, (B i).Nonempty := fun i ↦ card_pos.mp (by rw [hcard i]; omega)
    let f : Fin 2 → Fin 4 := fun i ↦ (hne i).choose
    have himg := hedges f fun i ↦ (hne i).choose_spec
    rw [edges_empty] at himg
    exact notMem_empty _ himg
  refine ⟨hpos, mem_completePartiteSpanFinset_iff.mpr hpos, hneg univ, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro S hS
  exact hneg S (mem_completePartiteSpanFinset_iff.mp hS)

end Witnesses

end PaperLib.UniformHypergraph
