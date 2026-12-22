module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Falling-Factorial Coloring Polynomials and Graphical Dobiński Identities

This module establishes the falling-factorial expansion of the proper $k$-coloring count
$|\mathrm{Col}(H, k)| = \mathrm{Nat.card}(H.\mathrm{Coloring}(\mathrm{Fin}\; k))$ in terms of
the graphical Stirling numbers $S(H, j)$, proves the graphical Dobiński identities for
$\sum_{k=0}^\infty |\mathrm{Col}(H, k)| / k!$ and
$\sum_{k=0}^\infty k\,|\mathrm{Col}(H, k)| / k!$, derives the antisymmetric cross-multiplied
Dobiński identity, and evaluates $|\mathrm{Col}(\cdot, k)|$ on disjoint sums, empty graphs,
complete graphs, trees, paths, and cycles.

## Main declarations

* `SimpleGraph.card_coloring_eq_sum_colorPartitionCount_mul_descFactorial`,
  `SimpleGraph.card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial`:
  falling-factorial expansion $|\mathrm{Col}(H, k)| = \sum_{j=0}^{|V|} S(H, j)\,k^{\underline{j}}$.
* `SimpleGraph.hasSum_descFactorial_div_factorial`,
  `SimpleGraph.hasSum_mul_descFactorial_div_factorial`: shifted exponential series
  $\sum_{k=0}^\infty k^{\underline{j}} / k! = e$ and
  $\sum_{k=0}^\infty k\,k^{\underline{j}} / k! = (j + 1) e$.
* `SimpleGraph.hasSum_card_coloring_div_factorial`,
  `SimpleGraph.summable_card_coloring_div_factorial`,
  `SimpleGraph.tsum_card_coloring_div_factorial`,
  `SimpleGraph.hasSum_mul_card_coloring_div_factorial`,
  `SimpleGraph.summable_mul_card_coloring_div_factorial`,
  `SimpleGraph.tsum_mul_card_coloring_div_factorial`: graphical Dobiński identities
  $\sum_{k=0}^\infty |\mathrm{Col}(H, k)| / k! = e\,\mathcal{B}(H)$ and
  $\sum_{k=0}^\infty k\,|\mathrm{Col}(H, k)| / k! = e\,(\mathcal{T}(H) + \mathcal{B}(H))$.
* `SimpleGraph.hasSum_prod_dobinski_cross`, `SimpleGraph.summable_prod_dobinski_cross`,
  `SimpleGraph.summable_dobinski_cross_row`, `SimpleGraph.summable_dobinski_cross`,
  `SimpleGraph.tsum_prod_dobinski_cross`, `SimpleGraph.tsum_dobinski_cross`:
  antisymmetric cross-multiplied Dobiński identity for
  $2e^2 (\mathcal{T}(G_1)\mathcal{B}(G_2) - \mathcal{T}(G_2)\mathcal{B}(G_1))$.
* `SimpleGraph.card_coloring_eq_sup_edge_add_mergeVertices`,
  `SimpleGraph.card_coloring_add_mergeVertices_eq_deleteEdges`: deletion-contraction laws for
  proper coloring counts.
* `SimpleGraph.card_coloring_sum`, `SimpleGraph.card_coloring_bot`,
  `SimpleGraph.card_coloring_top`, `SimpleGraph.IsTree.card_coloring_fin`,
  `SimpleGraph.card_coloring_pathGraph`, `SimpleGraph.card_coloring_cycleGraph`:
  exact proper coloring counts for disjoint sums, edgeless graphs, cliques, trees, paths, and
  cycles.

## Source correspondence

* `thm:sg_gb_chromatic_dobinski`:
  `SimpleGraph.card_coloring_eq_sum_colorPartitionCount_mul_descFactorial`,
  `SimpleGraph.card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial`,
  `SimpleGraph.hasSum_descFactorial_div_factorial`,
  `SimpleGraph.hasSum_mul_descFactorial_div_factorial`,
  `SimpleGraph.hasSum_card_coloring_div_factorial`,
  `SimpleGraph.summable_card_coloring_div_factorial`,
  `SimpleGraph.tsum_card_coloring_div_factorial`,
  `SimpleGraph.hasSum_mul_card_coloring_div_factorial`,
  `SimpleGraph.summable_mul_card_coloring_div_factorial`,
  `SimpleGraph.tsum_mul_card_coloring_div_factorial`,
  `SimpleGraph.hasSum_prod_dobinski_cross`,
  `SimpleGraph.tsum_dobinski_cross`.
* `thm:sg_gb_path_cycle_tail_inequalities` (auxiliary chromatic counts):
  `SimpleGraph.card_coloring_sum`, `SimpleGraph.card_coloring_bot`,
  `SimpleGraph.card_coloring_top`, `SimpleGraph.card_coloring_pathGraph`,
  `SimpleGraph.card_coloring_cycleGraph`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat Finset

namespace SimpleGraph

section FallingFactorialColoring

variable {V α : Type*}

private lemma part_nonempty_dobinski {G : SimpleGraph V} {P : G.Partition} {s : Set V}
    (hs : s ∈ P.parts) : s.Nonempty :=
  Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)

private lemma mem_toPartition_parts_iff {G : SimpleGraph V} (C : G.Coloring α) (s : Set V) :
    s ∈ C.toPartition.parts ↔ ∃ v : V, s = C.colorClass (C v) := by
  simp only [Coloring.toPartition_parts, Coloring.colorClasses, Setoid.classes,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, Set.ext fun x ↦ ?_⟩
    change C x = C v ↔ C x = C v
    rfl
  · rintro ⟨v, rfl⟩
    refine ⟨v, Set.ext fun x ↦ ?_⟩
    change C x = C v ↔ C x = C v
    rfl

private lemma eq_of_mem_toPartition_part {G : SimpleGraph V} (C : G.Coloring α)
    {s : Set V} (hs : s ∈ C.toPartition.parts) {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    C x = C y := by
  obtain ⟨v, rfl⟩ := (mem_toPartition_parts_iff C s).1 hs
  exact hx.trans hy.symm

private noncomputable def sigmaPartitionEmbeddingEquivColoring (G : SimpleGraph V) (α : Type*) :
    (Σ P : G.Partition, P.parts ↪ α) ≃ G.Coloring α :=
  Equiv.ofBijective
    (fun p ↦ Coloring.mk
      (fun v ↦ p.2 ⟨p.1.partOfVertex v, p.1.partOfVertex_mem v⟩)
      fun {v w} hvw ↦
        p.2.injective.ne (Subtype.coe_ne_coe.1 (p.1.partOfVertex_ne_of_adj hvw)))
    ⟨by
      rintro ⟨P₁, f₁⟩ ⟨P₂, f₂⟩ h
      have hfun : ∀ v : V,
          f₁ ⟨P₁.partOfVertex v, P₁.partOfVertex_mem v⟩ =
            f₂ ⟨P₂.partOfVertex v, P₂.partOfVertex_mem v⟩ :=
        fun v ↦ DFunLike.congr_fun h v
      have hpartOf : ∀ v : V, P₁.partOfVertex v = P₂.partOfVertex v := fun v ↦ by
        ext x
        rw [← Partition.partOfVertex_eq_iff, ← Partition.partOfVertex_eq_iff]
        constructor
        · intro hx
          have h1 : f₁ ⟨P₁.partOfVertex x, P₁.partOfVertex_mem x⟩ =
              f₁ ⟨P₁.partOfVertex v, P₁.partOfVertex_mem v⟩ :=
            congrArg f₁ (Subtype.ext hx)
          rw [hfun x, hfun v] at h1
          exact congrArg Subtype.val (f₂.injective h1)
        · intro hx
          have h2 : f₂ ⟨P₂.partOfVertex x, P₂.partOfVertex_mem x⟩ =
              f₂ ⟨P₂.partOfVertex v, P₂.partOfVertex_mem v⟩ :=
            congrArg f₂ (Subtype.ext hx)
          rw [← hfun x, ← hfun v] at h2
          exact congrArg Subtype.val (f₁.injective h2)
      have hP : P₁ = P₂ := by
        refine Partition.ext (Set.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩)
        · obtain ⟨v, hv⟩ := part_nonempty_dobinski hs
          rw [← Partition.partOfVertex_eq_of_mem hs hv, hpartOf v]
          exact P₂.partOfVertex_mem v
        · obtain ⟨v, hv⟩ := part_nonempty_dobinski hs
          rw [← Partition.partOfVertex_eq_of_mem hs hv, ← hpartOf v]
          exact P₁.partOfVertex_mem v
      subst hP
      refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun s ↦ ?_))
      obtain ⟨v, hv⟩ := part_nonempty_dobinski s.property
      have hs_eq : s = ⟨P₁.partOfVertex v, P₁.partOfVertex_mem v⟩ :=
        Subtype.ext (Partition.partOfVertex_eq_of_mem s.property hv).symm
      rw [hs_eq]
      exact hfun v,
     by
      intro C
      let P : G.Partition := C.toPartition
      let fFun : P.parts → α := fun s ↦ C (part_nonempty_dobinski s.property).some
      have hf_inj : Function.Injective fFun := fun s₁ s₂ h ↦ by
        let v₁ := (part_nonempty_dobinski s₁.property).some
        let v₂ := (part_nonempty_dobinski s₂.property).some
        have hv₁ : v₁ ∈ s₁.val := (part_nonempty_dobinski s₁.property).some_mem
        have hv₂ : v₂ ∈ s₂.val := (part_nonempty_dobinski s₂.property).some_mem
        obtain ⟨u₁, hu₁⟩ := (mem_toPartition_parts_iff C s₁.val).1 s₁.property
        obtain ⟨u₂, hu₂⟩ := (mem_toPartition_parts_iff C s₂.val).1 s₂.property
        have hcv₁ : C v₁ = C u₁ := by rw [hu₁] at hv₁; exact hv₁
        have hcv₂ : C v₂ = C u₂ := by rw [hu₂] at hv₂; exact hv₂
        have heq : C u₁ = C u₂ := hcv₁.symm.trans (h.trans hcv₂)
        exact Subtype.ext (hu₁.trans ((congrArg C.colorClass heq).trans hu₂.symm))
      refine ⟨⟨P, ⟨fFun, hf_inj⟩⟩, DFunLike.ext _ _ fun v ↦ ?_⟩
      exact eq_of_mem_toPartition_part C (P.partOfVertex_mem v)
        (part_nonempty_dobinski (P.partOfVertex_mem v)).some_mem (P.mem_partOfVertex v)⟩

/-- Falling-factorial expansion of proper `α`-colorings of a finite graph `H`:
$|\mathrm{Col}(H, \alpha)| = \sum_{j=0}^{|V|} S(H, j)\,|\alpha|^{\underline{j}}$. -/
theorem card_coloring_eq_sum_colorPartitionCount_mul_descFactorial [Finite V] [Finite α]
    (H : SimpleGraph V) :
    Nat.card (H.Coloring α) =
      ∑ j ∈ Finset.range (Nat.card V + 1),
        H.colorPartitionCount j * Nat.descFactorial (Nat.card α) j := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype α := Fintype.ofFinite α
  have : Fintype H.Partition := Fintype.ofFinite H.Partition
  have hsigma : Nat.card (H.Coloring α) =
      ∑ P : H.Partition, (Nat.card α).descFactorial (Nat.card P.parts) := by
    rw [← Nat.card_congr (sigmaPartitionEmbeddingEquivColoring H α), Nat.card_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have : Fintype P.parts := (Set.toFinite P.parts).fintype
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Nat.card_eq_fintype_card (α := α), Nat.card_eq_fintype_card (α := P.parts)]
  have hmaps : ∀ P ∈ (Finset.univ : Finset H.Partition),
      Nat.card P.parts ∈ Finset.range (Nat.card V + 1) := fun P _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [hsigma, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ P ∈ Finset.univ.filter (fun P : H.Partition ↦ Nat.card P.parts = j),
          (Nat.card α).descFactorial (Nat.card P.parts) =
        ∑ _P ∈ Finset.univ.filter (fun P : H.Partition ↦ Nat.card P.parts = j),
          (Nat.card α).descFactorial j :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.1 hP).2]
  have : Fintype {P : H.Partition // Nat.card P.parts = j} := Fintype.ofFinite _
  rw [hconst, Finset.sum_const, smul_eq_mul, colorPartitionCount_def,
    Nat.card_eq_fintype_card (α := {P : H.Partition // Nat.card P.parts = j}),
    Fintype.card_subtype]

/-- Falling-factorial expansion of proper `k`-colorings of a finite graph `H`:
$|\mathrm{Col}(H, k)| = \sum_{j=0}^{|V|} S(H, j)\,k^{\underline{j}}$. -/
theorem card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial [Finite V]
    (H : SimpleGraph V) (k : ℕ) :
    Nat.card (H.Coloring (Fin k)) =
      ∑ j ∈ Finset.range (Nat.card V + 1), H.colorPartitionCount j * Nat.descFactorial k j := by
  rw [card_coloring_eq_sum_colorPartitionCount_mul_descFactorial, Nat.card_fin]

end FallingFactorialColoring

section DobinskiIdentities

private lemma hasSum_one_div_factorial :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (m ! : ℝ)) (Real.exp 1) := by
  simpa only [Real.exp_eq_exp_ℝ, one_pow] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)

/-- Shifted exponential series for falling factorials:
$\sum_{k=0}^\infty \frac{k^{\underline{j}}}{k!} = e$ for every $j \in \mathbb{N}$. -/
theorem hasSum_descFactorial_div_factorial (j : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.descFactorial k j : ℝ) / (k ! : ℝ)) (Real.exp 1) := by
  rw [← hasSum_nat_add_iff' j]
  have hprefix : ∑ k ∈ Finset.range j, (Nat.descFactorial k j : ℝ) / (k ! : ℝ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk), Nat.cast_zero, zero_div]
  rw [hprefix, sub_zero]
  refine hasSum_one_div_factorial.congr_fun fun m ↦ ?_
  have hfac : ((m ! : ℝ) * ((m + j).descFactorial j : ℝ)) = (((m + j)! : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel] using
        Nat.factorial_mul_descFactorial (Nat.le_add_left j m))
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hmj_ne : (((m + j)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m + j))
  rw [eq_comm, eq_div_iff hmj_ne, ← hfac]
  field_simp [hm_ne]

/-- First-moment shifted exponential series for falling factorials:
$\sum_{k=0}^\infty \frac{k\,k^{\underline{j}}}{k!} = (j + 1) e$ for every $j \in \mathbb{N}$. -/
theorem hasSum_mul_descFactorial_div_factorial (j : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (Nat.descFactorial k j : ℝ) / (k ! : ℝ))
      (((j : ℝ) + 1) * Real.exp 1) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          (Nat.descFactorial k (j + 1) : ℝ) / (k ! : ℝ) +
            (j : ℝ) * ((Nat.descFactorial k j : ℝ) / (k ! : ℝ)))
        (Real.exp 1 + (j : ℝ) * Real.exp 1) :=
    (hasSum_descFactorial_div_factorial (j + 1)).add
      ((hasSum_descFactorial_div_factorial j).mul_left (j : ℝ))
  have htarget : Real.exp 1 + (j : ℝ) * Real.exp 1 = ((j : ℝ) + 1) * Real.exp 1 := by ring
  rw [htarget] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hnat : ((k.descFactorial j * k : ℕ) : ℝ) =
      ((k.descFactorial (j + 1) + j * k.descFactorial j : ℕ) : ℝ) :=
    congrArg Nat.cast (Nat.descFactorial_mul_self k j)
  push_cast at hnat
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  field_simp [hk_ne]
  linarith

variable {V : Type*}

/-- Graphical Dobiński identity (`HasSum` form):
$\sum_{k=0}^\infty |\mathrm{Col}(H, k)| / k! = e\,\mathcal{B}(H)$. -/
theorem hasSum_card_coloring_div_factorial [Finite V] (H : SimpleGraph V) :
    HasSum (fun k : ℕ ↦ (Nat.card (H.Coloring (Fin k)) : ℝ) / (k ! : ℝ))
      (Real.exp 1 * (H.graphicalBell : ℝ)) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ j ∈ Finset.range (Nat.card V + 1),
            (H.colorPartitionCount j : ℝ) * ((Nat.descFactorial k j : ℝ) / (k ! : ℝ)))
        (∑ j ∈ Finset.range (Nat.card V + 1), (H.colorPartitionCount j : ℝ) * Real.exp 1) :=
    hasSum_sum fun j _ ↦
      (hasSum_descFactorial_div_factorial j).mul_left (H.colorPartitionCount j : ℝ)
  have hrhs :
      ∑ j ∈ Finset.range (Nat.card V + 1), (H.colorPartitionCount j : ℝ) * Real.exp 1 =
        Real.exp 1 * (H.graphicalBell : ℝ) := by
    rw [← Finset.sum_mul, graphicalBell_eq_sum_colorPartitionCount, Nat.cast_sum, mul_comm]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, div_eq_mul_inv, mul_assoc]

/-- Summability of $\sum_{k=0}^\infty |\mathrm{Col}(H, k)| / k!$. -/
theorem summable_card_coloring_div_factorial [Finite V] (H : SimpleGraph V) :
    Summable fun k : ℕ ↦ (Nat.card (H.Coloring (Fin k)) : ℝ) / (k ! : ℝ) :=
  (hasSum_card_coloring_div_factorial H).summable

/-- Graphical Dobiński identity (`tsum` form):
$\sum_{k=0}^\infty |\mathrm{Col}(H, k)| / k! = e\,\mathcal{B}(H)$. -/
theorem tsum_card_coloring_div_factorial [Finite V] (H : SimpleGraph V) :
    ∑' k : ℕ, (Nat.card (H.Coloring (Fin k)) : ℝ) / (k ! : ℝ) =
      Real.exp 1 * (H.graphicalBell : ℝ) :=
  (hasSum_card_coloring_div_factorial H).tsum_eq

/-- First-moment graphical Dobiński identity (`HasSum` form):
$\sum_{k=0}^\infty k\,|\mathrm{Col}(H, k)| / k! = e\,(\mathcal{T}(H) + \mathcal{B}(H))$. -/
theorem hasSum_mul_card_coloring_div_factorial [Finite V] (H : SimpleGraph V) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (Nat.card (H.Coloring (Fin k)) : ℝ) / (k ! : ℝ))
      (Real.exp 1 * ((H.graphicalTwoBell : ℝ) + H.graphicalBell)) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ j ∈ Finset.range (Nat.card V + 1),
            (H.colorPartitionCount j : ℝ) *
              ((k : ℝ) * (Nat.descFactorial k j : ℝ) / (k ! : ℝ)))
        (∑ j ∈ Finset.range (Nat.card V + 1),
          (H.colorPartitionCount j : ℝ) * (((j : ℝ) + 1) * Real.exp 1)) :=
    hasSum_sum fun j _ ↦
      (hasSum_mul_descFactorial_div_factorial j).mul_left (H.colorPartitionCount j : ℝ)
  have hrhs :
      ∑ j ∈ Finset.range (Nat.card V + 1),
          (H.colorPartitionCount j : ℝ) * (((j : ℝ) + 1) * Real.exp 1) =
        Real.exp 1 * ((H.graphicalTwoBell : ℝ) + H.graphicalBell) := by
    have hsplit :
        ∑ j ∈ Finset.range (Nat.card V + 1),
            (H.colorPartitionCount j : ℝ) * (((j : ℝ) + 1) * Real.exp 1) =
          (∑ j ∈ Finset.range (Nat.card V + 1),
            (j : ℝ) * (H.colorPartitionCount j : ℝ) +
              ∑ j ∈ Finset.range (Nat.card V + 1), (H.colorPartitionCount j : ℝ)) *
            Real.exp 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, graphicalTwoBell_eq_sum_mul_colorPartitionCount,
      graphicalBell_eq_sum_colorPartitionCount]
    push_cast
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial, Nat.cast_sum,
    Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, div_eq_mul_inv]
  ring

/-- Summability of $\sum_{k=0}^\infty k\,|\mathrm{Col}(H, k)| / k!$. -/
theorem summable_mul_card_coloring_div_factorial [Finite V] (H : SimpleGraph V) :
    Summable fun k : ℕ ↦ (k : ℝ) * (Nat.card (H.Coloring (Fin k)) : ℝ) / (k ! : ℝ) :=
  (hasSum_mul_card_coloring_div_factorial H).summable

/-- First-moment graphical Dobiński identity (`tsum` form):
$\sum_{k=0}^\infty k\,|\mathrm{Col}(H, k)| / k! = e\,(\mathcal{T}(H) + \mathcal{B}(H))$. -/
theorem tsum_mul_card_coloring_div_factorial [Finite V] (H : SimpleGraph V) :
    ∑' k : ℕ, (k : ℝ) * (Nat.card (H.Coloring (Fin k)) : ℝ) / (k ! : ℝ) =
      Real.exp 1 * ((H.graphicalTwoBell : ℝ) + H.graphicalBell) :=
  (hasSum_mul_card_coloring_div_factorial H).tsum_eq

section CrossIdentity

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

/-- Antisymmetric cross-multiplied Dobiński identity over `ℕ × ℕ` (`HasSum` form):
the bivariate series of
$(k - l)(|\mathrm{Col}(G_1, k)|\,|\mathrm{Col}(G_2, l)| -
|\mathrm{Col}(G_2, k)|\,|\mathrm{Col}(G_1, l)|) / (k!\,l!)$
converges unconditionally to
$2 e^2 (\mathcal{T}(G_1)\mathcal{B}(G_2) - \mathcal{T}(G_2)\mathcal{B}(G_1))$. -/
theorem hasSum_prod_dobinski_cross :
    HasSum
      (fun p : ℕ × ℕ ↦
        ((p.1 : ℝ) - p.2) *
          ((Nat.card (G₁.Coloring (Fin p.1)) : ℝ) * Nat.card (G₂.Coloring (Fin p.2)) -
            (Nat.card (G₂.Coloring (Fin p.1)) : ℝ) * Nat.card (G₁.Coloring (Fin p.2))) /
          ((p.1 ! : ℝ) * (p.2 ! : ℝ)))
      (2 * Real.exp 1 ^ 2 *
        ((G₁.graphicalTwoBell : ℝ) * G₂.graphicalBell -
          (G₂.graphicalTwoBell : ℝ) * G₁.graphicalBell)) := by
  let a₁ : ℕ → ℝ := fun k ↦ (Nat.card (G₁.Coloring (Fin k)) : ℝ) / (k ! : ℝ)
  let b₁ : ℕ → ℝ := fun k ↦ (k : ℝ) * (Nat.card (G₁.Coloring (Fin k)) : ℝ) / (k ! : ℝ)
  let a₂ : ℕ → ℝ := fun k ↦ (Nat.card (G₂.Coloring (Fin k)) : ℝ) / (k ! : ℝ)
  let b₂ : ℕ → ℝ := fun k ↦ (k : ℝ) * (Nat.card (G₂.Coloring (Fin k)) : ℝ) / (k ! : ℝ)
  have ha₁ : HasSum a₁ (Real.exp 1 * (G₁.graphicalBell : ℝ)) :=
    hasSum_card_coloring_div_factorial G₁
  have hb₁ : HasSum b₁ (Real.exp 1 * ((G₁.graphicalTwoBell : ℝ) + G₁.graphicalBell)) :=
    hasSum_mul_card_coloring_div_factorial G₁
  have ha₂ : HasSum a₂ (Real.exp 1 * (G₂.graphicalBell : ℝ)) :=
    hasSum_card_coloring_div_factorial G₂
  have hb₂ : HasSum b₂ (Real.exp 1 * ((G₂.graphicalTwoBell : ℝ) + G₂.graphicalBell)) :=
    hasSum_mul_card_coloring_div_factorial G₂
  have ha₁_nonneg : 0 ≤ a₁ := fun _ ↦ by dsimp only [a₁]; positivity
  have hb₁_nonneg : 0 ≤ b₁ := fun _ ↦ by dsimp only [b₁]; positivity
  have ha₂_nonneg : 0 ≤ a₂ := fun _ ↦ by dsimp only [a₂]; positivity
  have hb₂_nonneg : 0 ≤ b₂ := fun _ ↦ by dsimp only [b₂]; positivity
  have h12 :
      HasSum (fun p : ℕ × ℕ ↦ b₁ p.1 * a₂ p.2)
        ((Real.exp 1 * ((G₁.graphicalTwoBell : ℝ) + G₁.graphicalBell)) *
          (Real.exp 1 * (G₂.graphicalBell : ℝ))) :=
    hb₁.mul ha₂ (hb₁.summable.mul_of_nonneg ha₂.summable hb₁_nonneg ha₂_nonneg)
  have h21 :
      HasSum (fun p : ℕ × ℕ ↦ b₂ p.1 * a₁ p.2)
        ((Real.exp 1 * ((G₂.graphicalTwoBell : ℝ) + G₂.graphicalBell)) *
          (Real.exp 1 * (G₁.graphicalBell : ℝ))) :=
    hb₂.mul ha₁ (hb₂.summable.mul_of_nonneg ha₁.summable hb₂_nonneg ha₁_nonneg)
  have h12_swap :
      HasSum (fun p : ℕ × ℕ ↦ b₁ p.2 * a₂ p.1)
        ((Real.exp 1 * ((G₁.graphicalTwoBell : ℝ) + G₁.graphicalBell)) *
          (Real.exp 1 * (G₂.graphicalBell : ℝ))) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h12
  have h21_swap :
      HasSum (fun p : ℕ × ℕ ↦ b₂ p.2 * a₁ p.1)
        ((Real.exp 1 * ((G₂.graphicalTwoBell : ℝ) + G₂.graphicalBell)) *
          (Real.exp 1 * (G₁.graphicalBell : ℝ))) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h21
  have hcomb := (h12.sub h21).add (h12_swap.sub h21_swap)
  have hrhs :
      (Real.exp 1 * ((G₁.graphicalTwoBell : ℝ) + G₁.graphicalBell)) *
            (Real.exp 1 * (G₂.graphicalBell : ℝ)) -
          (Real.exp 1 * ((G₂.graphicalTwoBell : ℝ) + G₂.graphicalBell)) *
            (Real.exp 1 * (G₁.graphicalBell : ℝ)) +
        ((Real.exp 1 * ((G₁.graphicalTwoBell : ℝ) + G₁.graphicalBell)) *
            (Real.exp 1 * (G₂.graphicalBell : ℝ)) -
          (Real.exp 1 * ((G₂.graphicalTwoBell : ℝ) + G₂.graphicalBell)) *
            (Real.exp 1 * (G₁.graphicalBell : ℝ))) =
        2 * Real.exp 1 ^ 2 *
          ((G₁.graphicalTwoBell : ℝ) * G₂.graphicalBell -
            (G₂.graphicalTwoBell : ℝ) * G₁.graphicalBell) := by
    ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun p ↦ ?_
  dsimp only [a₁, b₁, a₂, b₂]
  have hk_ne : (p.1 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p.1)
  have hl_ne : (p.2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p.2)
  field_simp [hk_ne, hl_ne]
  ring

/-- Summability of the bivariate antisymmetric cross-multiplied Dobiński series on `ℕ × ℕ`. -/
theorem summable_prod_dobinski_cross :
    Summable fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) - p.2) *
        ((Nat.card (G₁.Coloring (Fin p.1)) : ℝ) * Nat.card (G₂.Coloring (Fin p.2)) -
          (Nat.card (G₂.Coloring (Fin p.1)) : ℝ) * Nat.card (G₁.Coloring (Fin p.2))) /
        ((p.1 ! : ℝ) * (p.2 ! : ℝ)) :=
  (hasSum_prod_dobinski_cross G₁ G₂).summable

/-- Summability of each fixed-`k` row of the cross-multiplied Dobiński series. -/
theorem summable_dobinski_cross_row (k : ℕ) :
    Summable fun l : ℕ ↦
      ((k : ℝ) - l) *
        ((Nat.card (G₁.Coloring (Fin k)) : ℝ) * Nat.card (G₂.Coloring (Fin l)) -
          (Nat.card (G₂.Coloring (Fin k)) : ℝ) * Nat.card (G₁.Coloring (Fin l))) /
        ((k ! : ℝ) * (l ! : ℝ)) :=
  (summable_prod_dobinski_cross G₁ G₂).prod_factor k

/-- Summability of the outer sum over `k` of the row sums in the cross-multiplied Dobiński
identity. -/
theorem summable_dobinski_cross :
    Summable fun k : ℕ ↦
      ∑' l : ℕ,
        ((k : ℝ) - l) *
          ((Nat.card (G₁.Coloring (Fin k)) : ℝ) * Nat.card (G₂.Coloring (Fin l)) -
            (Nat.card (G₂.Coloring (Fin k)) : ℝ) * Nat.card (G₁.Coloring (Fin l))) /
          ((k ! : ℝ) * (l ! : ℝ)) :=
  (summable_prod_dobinski_cross G₁ G₂).prod

/-- Antisymmetric cross-multiplied Dobiński identity over `ℕ × ℕ` (`tsum` form). -/
theorem tsum_prod_dobinski_cross :
    2 * Real.exp 1 ^ 2 *
        ((G₁.graphicalTwoBell : ℝ) * G₂.graphicalBell -
          (G₂.graphicalTwoBell : ℝ) * G₁.graphicalBell) =
      ∑' p : ℕ × ℕ,
        ((p.1 : ℝ) - p.2) *
          ((Nat.card (G₁.Coloring (Fin p.1)) : ℝ) * Nat.card (G₂.Coloring (Fin p.2)) -
            (Nat.card (G₂.Coloring (Fin p.1)) : ℝ) * Nat.card (G₁.Coloring (Fin p.2))) /
          ((p.1 ! : ℝ) * (p.2 ! : ℝ)) :=
  (hasSum_prod_dobinski_cross G₁ G₂).tsum_eq.symm

/-- Antisymmetric cross-multiplied Dobiński identity (`tsum` over `k` and `l`):
$2 e^2 (\mathcal{T}(G_1)\mathcal{B}(G_2) - \mathcal{T}(G_2)\mathcal{B}(G_1)) =
\sum_{k=0}^\infty \sum_{l=0}^\infty
(k - l)(|\mathrm{Col}(G_1, k)|\,|\mathrm{Col}(G_2, l)| -
|\mathrm{Col}(G_2, k)|\,|\mathrm{Col}(G_1, l)|) / (k!\,l!)$. -/
theorem tsum_dobinski_cross :
    2 * Real.exp 1 ^ 2 *
        ((G₁.graphicalTwoBell : ℝ) * G₂.graphicalBell -
          (G₂.graphicalTwoBell : ℝ) * G₁.graphicalBell) =
      ∑' k : ℕ, ∑' l : ℕ,
        ((k : ℝ) - l) *
          ((Nat.card (G₁.Coloring (Fin k)) : ℝ) * Nat.card (G₂.Coloring (Fin l)) -
            (Nat.card (G₂.Coloring (Fin k)) : ℝ) * Nat.card (G₁.Coloring (Fin l))) /
          ((k ! : ℝ) * (l ! : ℝ)) :=
  (tsum_prod_dobinski_cross G₁ G₂).trans (summable_prod_dobinski_cross G₁ G₂).tsum_prod

end CrossIdentity

end DobinskiIdentities

section ColoringDeletionContraction

variable {V α : Type*}

private noncomputable def coloringSplitEquiv (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (α : Type*) :
    G.Coloring α ≃ (G ⊔ edge u v).Coloring α ⊕ (G.mergeVertices u v).Coloring α where
  toFun c :=
    @dite _ (c u = c v) (Classical.propDecidable _)
      (fun h ↦ Sum.inr <| Coloring.mk (fun x ↦ c x.val) fun {x y} hadj ↦ by
        rw [mergeVertices_adj] at hadj
        rcases hadj with ⟨_, ⟨hx, hxy⟩ | ⟨hy, hxy⟩ | ⟨_, _, hxy⟩⟩
        · rcases hxy with hu | hv
          · exact c.valid (hx ▸ hu)
          · exact (hx ▸ h).symm ▸ c.valid hv
        · rcases hxy with hu | hv
          · exact c.valid (hy ▸ hu)
          · rw [hy, h]
            exact c.valid hv
        · exact c.valid hxy)
      (fun h ↦ Sum.inl <| Coloring.mk c fun {x y} hadj ↦ by
        rcases (sup_adj ..).1 hadj with hG | hedge
        · exact c.valid hG
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact Ne.symm h)
  invFun := Sum.elim
    (fun c' ↦ Coloring.mk c' fun {x y} hadj ↦ c'.valid ((sup_adj ..).2 (.inl hadj)))
    (fun d ↦ Coloring.mk
      (fun x ↦ @dite _ (x = v) (Classical.propDecidable _)
        (fun _ ↦ d ⟨u, huv⟩) (fun hx ↦ d ⟨x, hx⟩))
      fun {x y} hadj ↦ by
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · exact False.elim (G.ne_of_adj hadj (hxv.trans hyv.symm))
        · simp only [hxv, hyv, ↓reduceDIte]
          have hyu : y ≠ u := fun hy ↦ hnadj ((hxv ▸ hy ▸ hadj).symm)
          exact d.valid ((mergeVertices_adj_left huv hyu).2 (Or.inr (hxv ▸ hadj)))
        · simp only [hxv, hyv, ↓reduceDIte]
          have hxu : x ≠ u := fun hx ↦ hnadj (hx ▸ hyv ▸ hadj)
          exact d.valid ((mergeVertices_adj_right huv hxu).2 (Or.inr (hyv ▸ hadj)))
        · simp only [hxv, hyv, ↓reduceDIte]
          by_cases hxu : x = u <;> by_cases hyu : y = u
          · exact False.elim (G.ne_of_adj hadj (hxu.trans hyu.symm))
          · have hsub : (⟨x, hxv⟩ : {z : V // z ≠ v}) = ⟨u, huv⟩ := Subtype.ext hxu
            rw [hsub]
            exact d.valid ((mergeVertices_adj_left huv hyu).2 (Or.inl (hxu ▸ hadj)))
          · have hsub : (⟨y, hyv⟩ : {z : V // z ≠ v}) = ⟨u, huv⟩ := Subtype.ext hyu
            rw [hsub]
            exact d.valid ((mergeVertices_adj_right huv hxu).2 (Or.inl (hyu ▸ hadj)))
          · exact d.valid ((mergeVertices_adj_of_ne hxu hyu).2 hadj))
  left_inv c := by
    classical
    dsimp only
    split_ifs with h
    · refine DFunLike.ext _ _ fun x ↦ ?_
      change (if hxv : x = v then c u else c x) = c x
      split_ifs with hxv
      · exact hxv ▸ h
      · rfl
    · exact DFunLike.ext _ _ fun _ ↦ rfl
  right_inv x := by
    classical
    rcases x with c' | d
    · have hne : c' u ≠ c' v :=
        c'.valid ((sup_adj ..).2 (.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)))
      dsimp only
      split_ifs with h
      · exact False.elim (hne h)
      · exact congrArg Sum.inl (DFunLike.ext _ _ fun _ ↦ rfl)
    · have heq :
          (if hx : u = v then d ⟨u, huv⟩ else d ⟨u, hx⟩) =
            if hx : v = v then d ⟨u, huv⟩ else d ⟨v, hx⟩ := by
        simp [huv]
      dsimp only
      split_ifs with h
      · refine congrArg Sum.inr (DFunLike.ext _ _ fun z ↦ ?_)
        change (if hz : z.val = v then d ⟨u, huv⟩ else d ⟨z.val, hz⟩) = d z
        rw [dite_eq_right (fun h ↦ False.elim (z.property h))]
      · exact False.elim (h heq)

/-- Non-edge deletion-contraction law for proper coloring counts:
when `u ≠ v` and `¬ G.Adj u v`,
$|\mathrm{Col}(G, \alpha)| = |\mathrm{Col}(G + uv, \alpha)| + |\mathrm{Col}(G_{|uv}, \alpha)|$. -/
theorem card_coloring_eq_sup_edge_add_mergeVertices [Finite V] [Finite α]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    Nat.card (G.Coloring α) =
      Nat.card ((G ⊔ edge u v).Coloring α) + Nat.card ((G.mergeVertices u v).Coloring α) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype α := Fintype.ofFinite α
  have : Finite ((G ⊔ edge u v).Coloring α) := inferInstance
  have : Finite ((G.mergeVertices u v).Coloring α) := inferInstance
  rw [Nat.card_congr (coloringSplitEquiv G huv hnadj α), Nat.card_sum]

/-- Edge deletion-contraction law for proper coloring counts:
when `G.Adj u v`,
$|\mathrm{Col}(G, \alpha)| + |\mathrm{Col}(G_{|uv}, \alpha)| = |\mathrm{Col}(G - uv, \alpha)|$. -/
theorem card_coloring_add_mergeVertices_eq_deleteEdges [Finite V] [Finite α]
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    Nat.card (G.Coloring α) + Nat.card ((G.mergeVertices u v).Coloring α) =
      Nat.card ((G.deleteEdges {s(u, v)}).Coloring α) := by
  have hnadj : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp
  have h := card_coloring_eq_sup_edge_add_mergeVertices
    (G.deleteEdges {s(u, v)}) (G.ne_of_adj hadj) hnadj (α := α)
  rw [deleteEdges_sup_edge_of_adj hadj, mergeVertices_deleteEdges_singleton] at h
  exact h.symm

end ColoringDeletionContraction

section ExactColoringCounts

variable {V W α : Type*}

/-- Multiplicativity of proper coloring counts under disjoint union:
$|\mathrm{Col}(G \oplus_g H, \alpha)| = |\mathrm{Col}(G, \alpha)| \, |\mathrm{Col}(H, \alpha)|$. -/
theorem card_coloring_sum (G : SimpleGraph V) (H : SimpleGraph W) (α : Type*) :
    Nat.card ((G ⊕g H).Coloring α) = Nat.card (G.Coloring α) * Nat.card (H.Coloring α) :=
  (Nat.card_congr Coloring.sumEquiv).trans (Nat.card_prod _ _)

/-- Proper `k`-coloring count of the edgeless graph:
$|\mathrm{Col}(\overline{K_p}, k)| = k^p$. -/
theorem card_coloring_bot [Finite W] (k : ℕ) :
    Nat.card ((⊥ : SimpleGraph W).Coloring (Fin k)) = k ^ Nat.card W := by
  simpa [Nat.card_fin] using card_bot_hom (V := W) (completeGraph (Fin k))

/-- Proper `k`-coloring count of the complete graph:
$|\mathrm{Col}(K_p, k)| = k^{\underline{p}}$. -/
theorem card_coloring_top [Finite W] (k : ℕ) :
    Nat.card ((⊤ : SimpleGraph W).Coloring (Fin k)) = Nat.descFactorial k (Nat.card W) := by
  rw [← card_injective_top_hom (V := W) (completeGraph (Fin k)), completeGraph_eq_top,
    card_injective_hom_top, Nat.card_fin]

/-- Proper `k`-coloring count of any finite tree `T`:
$|\mathrm{Col}(T, k)| = k(k - 1)^{|V| - 1}$. -/
theorem IsTree.card_coloring_fin [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ) :
    Nat.card (T.Coloring (Fin k)) = k * (k - 1) ^ (Nat.card V - 1) := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  rw [card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial,
    Finset.sum_range_succ' _ (Nat.card V), colorPartitionCount_zero_of_nonempty, zero_mul,
    add_zero]
  have hterm :
      ∑ i ∈ Finset.range (Nat.card V),
          T.colorPartitionCount (i + 1) * Nat.descFactorial k (i + 1) =
        ∑ i ∈ Finset.range (Nat.card V),
          (Nat.card V - 1).stirlingSecond i * Nat.descFactorial k (i + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hT.colorPartitionCount_eq (i + 1), ite_eq_right (Nat.succ_ne_zero i),
        Nat.add_sub_cancel]
  rw [hterm]
  cases k with
  | zero =>
    simp only [Nat.zero_descFactorial_succ, mul_zero, Finset.sum_const_zero, zero_mul]
  | succ m =>
    have hsucc :
        ∑ i ∈ Finset.range (Nat.card V),
            (Nat.card V - 1).stirlingSecond i * Nat.descFactorial (m + 1) (i + 1) =
          (m + 1) * ∑ i ∈ Finset.range (Nat.card V),
            (Nat.card V - 1).stirlingSecond i * Nat.descFactorial m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.succ_descFactorial_succ]
      ring
    have hrange : Finset.range (Nat.card V) = Finset.range ((Nat.card V - 1) + 1) :=
      congrArg Finset.range (by omega)
    rw [hsucc, hrange, ← Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m (Nat.card V - 1),
      Nat.add_sub_cancel]

/-- Proper `k`-coloring count of the path graph `pathGraph n` (`1 ≤ n`):
$|\mathrm{Col}(P_n, k)| = k(k - 1)^{n - 1}$. -/
theorem card_coloring_pathGraph {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Nat.card ((pathGraph n).Coloring (Fin k)) = k * (k - 1) ^ (n - 1) := by
  simpa [Nat.card_fin] using (isTree_pathGraph.2 (by omega)).card_coloring_fin k

private lemma cast_nat_mul_sub_one_pow (k r : ℕ) :
    ((k * (k - 1) ^ r : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) ^ r := by
  cases k with
  | zero => simp
  | succ m =>
    push_cast
    simp

private lemma card_coloring_cycleGraph_aux (k : ℕ) :
    ∀ m : ℕ,
      (Nat.card ((cycleGraph (m + 3)).Coloring (Fin k)) : ℤ) =
        ((k : ℤ) - 1) ^ (m + 3) + (-1 : ℤ) ^ (m + 3) * ((k : ℤ) - 1)
  | 0 => by
    have hadj : (cycleGraph 3).Adj 0 (Fin.last 2) := by decide
    have hdel := card_coloring_add_mergeVertices_eq_deleteEdges (cycleGraph 3) hadj (α := Fin k)
    have hiso :
        Nat.card (((cycleGraph 3).mergeVertices 0 (Fin.last 2)).Coloring (Fin k)) =
          Nat.card ((pathGraph 2).Coloring (Fin k)) :=
      Nat.card_congr (coloringCongr Iso.mergeVerticesCycleGraphThree (Equiv.refl (Fin k)))
    have hdel3 := deleteEdges_cycleGraph_zero_last 0
    change (cycleGraph 3).deleteEdges {s(0, Fin.last 2)} = pathGraph 3 at hdel3
    rw [hiso, hdel3, card_coloring_pathGraph (by omega) k,
      card_coloring_pathGraph (by omega) k] at hdel
    have hZ :
        (Nat.card ((cycleGraph 3).Coloring (Fin k)) : ℤ) =
          ((k * (k - 1) ^ (3 - 1) : ℕ) : ℤ) - ((k * (k - 1) ^ (2 - 1) : ℕ) : ℤ) := by
      omega
    rw [hZ, cast_nat_mul_sub_one_pow, cast_nat_mul_sub_one_pow]
    simp only [Nat.reduceSub, pow_one, zero_add]
    ring
  | m + 1 => by
    have hadj : (cycleGraph (m + 4)).Adj 0 (Fin.last (m + 3)) := by
      simp [cycleGraph_adj, Fin.ext_iff]
    have hdel :=
      card_coloring_add_mergeVertices_eq_deleteEdges (cycleGraph (m + 4)) hadj (α := Fin k)
    have hiso :
        Nat.card (((cycleGraph (m + 4)).mergeVertices 0 (Fin.last (m + 3))).Coloring (Fin k)) =
          Nat.card ((cycleGraph (m + 3)).Coloring (Fin k)) :=
      Nat.card_congr (coloringCongr (Iso.mergeVerticesCycleGraphSucc m) (Equiv.refl (Fin k)))
    have hdel4 :
        (cycleGraph (m + 4)).deleteEdges {s(0, Fin.last (m + 3))} = pathGraph (m + 4) := by
      convert deleteEdges_cycleGraph_zero_last (m + 1) using 1
    rw [hiso, hdel4, card_coloring_pathGraph (by omega) k] at hdel
    have ih := card_coloring_cycleGraph_aux k m
    have hZ :
        (Nat.card ((cycleGraph (m + 4)).Coloring (Fin k)) : ℤ) =
          ((k * (k - 1) ^ (m + 4 - 1) : ℕ) : ℤ) -
            (Nat.card ((cycleGraph (m + 3)).Coloring (Fin k)) : ℤ) := by
      omega
    rw [hZ, ih, cast_nat_mul_sub_one_pow, show m + 4 - 1 = m + 3 by omega,
      show m + 1 + 3 = m + 4 by omega, pow_succ ((k : ℤ) - 1) (m + 3),
      pow_succ (-1 : ℤ) (m + 3)]
    ring

/-- Proper `k`-coloring count of the cycle graph `cycleGraph n` (`3 ≤ n`):
$|\mathrm{Col}(C_n, k)| = (k - 1)^n + (-1)^n (k - 1)$ in $\mathbb{Z}$. -/
theorem card_coloring_cycleGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (Nat.card ((cycleGraph n).Coloring (Fin k)) : ℤ) =
      ((k : ℤ) - 1) ^ n + (-1 : ℤ) ^ n * ((k : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact card_coloring_cycleGraph_aux k m

end ExactColoringCounts

end SimpleGraph
