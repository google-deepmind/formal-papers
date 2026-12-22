module

public import PaperLib.Combinatorics.SimpleGraph.SimplicialChromatic
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mean Color Numbers and Dong's Comparison Invariant

This module develops the mean color number $\mu(G)$ and Dong's comparison invariant
$\tau(G_1, G_2, \lambda)$ for finite simple graphs on `SimpleGraph`:

1. **Mean color number (`SimpleGraph.meanColorNumber`)**: the rational average number of colors
   used across all proper $|V|$-colorings of `G` (equal to `0` on empty graphs), equivalence
   between `C.colorClasses.ncard` and `(Set.range C).ncard`, the falling-factorial sum ratio
   formula $\mu(G) = \frac{\sum_k k \alpha(G, k) (n)_k}{\sum_k \alpha(G, k) (n)_k}$, the
   Bartels–Welsh chromatic-polynomial ratio theorem $\mu(G) = n(1 - P(G, n-1) / P(G, n))$, and
   graph-isomorphism invariance (`SimpleGraph.Iso.meanColorNumber_eq`).
2. **Dong's comparison invariant (`SimpleGraph.dongInvariant`)**: the integer determinant
   $\tau(G_1, G_2, \lambda) = P(G_1, \lambda) P(G_2, \lambda - 1) -
     P(G_1, \lambda - 1) P(G_2, \lambda)$,
   antisymmetry, isomorphism invariance, the strict and non-strict comparison equivalences
   $\mu(G_1) < \mu(G_2) \iff \tau(G_1, G_2, n) < 0$ and
   $\mu(G_1) \le \mu(G_2) \iff \tau(G_1, G_2, n) \le 0$ for equal-order nonempty finite graphs,
   and transitivity of $\tau(\cdot, \cdot, n) < 0$.
3. **Pendant-edge comparison**: adding a single pendant edge to a graph obtained from `G₀` by
   attaching an isolated vertex strictly decreases $\tau$ and strictly increases the mean color
   number (`SimpleGraph.dongInvariant_sum_bot_sup_edge`,
   `SimpleGraph.dongInvariant_sum_bot_sup_edge_neg`,
   `SimpleGraph.meanColorNumber_sum_bot_lt_sup_edge`), together with an induced-subgraph formulation
   for removing all but one edge incident to a vertex.
4. **Concrete witnesses**: $\mu(K_n) = n$, $\mu(O_2) = 3/2 < 2 = \mu(K_2)$, and
   $\tau(O_2, K_2, 2) = -2$.

## Main declarations

* `SimpleGraph.meanColorNumber`, `SimpleGraph.meanColorNumber_def`,
  `SimpleGraph.ncard_colorClasses_eq_ncard_range`, `SimpleGraph.meanColorNumber_eq_sum_range`,
  `SimpleGraph.meanColorNumber_of_isEmpty`,
  `SimpleGraph.meanColorNumber_eq_sum_indepPartitionCount`,
  `SimpleGraph.meanColorNumber_eq_bartelsWelsh`,
  `SimpleGraph.meanColorNumber_eq_card_mul_one_sub_coloringCount`,
  `SimpleGraph.Iso.meanColorNumber_eq`.
* `SimpleGraph.dongInvariant`, `SimpleGraph.dongInvariant_def`, `SimpleGraph.dongInvariant_swap`,
  `SimpleGraph.Iso.dongInvariant_eq_left`, `SimpleGraph.Iso.dongInvariant_eq_right`,
  `SimpleGraph.meanColorNumber_sub_meanColorNumber_eq`,
  `SimpleGraph.meanColorNumber_lt_iff_dongInvariant_lt`,
  `SimpleGraph.meanColorNumber_le_iff_dongInvariant_le`, `SimpleGraph.dongInvariant_lt_of_lt`.
* `SimpleGraph.dongInvariant_sum_bot_sup_edge`,
  `SimpleGraph.dongInvariant_sum_bot_sup_edge_neg`,
  `SimpleGraph.meanColorNumber_sum_bot_lt_sup_edge`,
  `SimpleGraph.meanColorNumber_sum_bot_lt_of_neighborSet_eq_singleton`.
* `SimpleGraph.meanColorNumber_top`, `SimpleGraph.meanColorNumber_bot_fin2`,
  `SimpleGraph.meanColorNumber_bot_fin2_lt_top_fin2`, `SimpleGraph.dongInvariant_bot_top_fin2`.

## References

* Wushuang Zhai, Yan Yang, *Counterexamples to two conjectures on mean color numbers of graphs*,
  arXiv:2405.01890 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section MeanColorDef

variable {V W : Type*}

/-- The number of color classes of a proper coloring `C : G.Coloring α` equals the cardinality of
its color image `Set.range C`. -/
theorem ncard_colorClasses_eq_ncard_range {α : Type*} [Finite V] {G : SimpleGraph V}
    (C : G.Coloring α) :
    C.colorClasses.ncard = (Set.range C).ncard := by
  classical
  have hfinR : (Set.range C).Finite := Set.finite_range C
  have hfinC : C.colorClasses.Finite := by
    refine hfinR.image C.colorClass |>.subset ?_
    rintro B ⟨v, rfl⟩
    exact ⟨C v, ⟨v, rfl⟩, rfl⟩
  have : Fintype (Set.range C) := hfinR.fintype
  have : Fintype C.colorClasses := hfinC.fintype
  let f : Set.range C → C.colorClasses := fun c ↦
    ⟨C.colorClass c.val, by
      obtain ⟨v, hv⟩ := c.property
      exact ⟨v, hv ▸ rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, v₁, rfl⟩ ⟨c₂, v₂, rfl⟩ hEq
      have hsub : C.colorClass (C v₁) = C.colorClass (C v₂) := Subtype.ext_iff.mp hEq
      have hmem : v₁ ∈ C.colorClass (C v₂) := hsub ▸ C.mem_colorClass v₁
      exact Subtype.ext hmem
    · rintro ⟨B, v, rfl⟩
      exact ⟨⟨C v, v, rfl⟩, rfl⟩
  rw [← Nat.card_coe_set_eq C.colorClasses, ← Nat.card_coe_set_eq (Set.range C)]
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

/-- The *mean color number* $\mu(G) \in \mathbb{Q}$ of a finite simple graph `G`, defined as the
average number of colors used across all proper `|V|`-colorings of `G` (and equal to `0` when `V`
is empty). -/
@[expose] noncomputable def meanColorNumber [Fintype V] (G : SimpleGraph V) : ℚ :=
  (∑ C : G.Coloring (Fin (Fintype.card V)), (C.colorClasses.ncard : ℚ)) /
    (G.coloringCount (Fintype.card V) : ℚ)

/-- Definitional expansion of `SimpleGraph.meanColorNumber`. -/
lemma meanColorNumber_def [Fintype V] (G : SimpleGraph V) :
    G.meanColorNumber =
      (∑ C : G.Coloring (Fin (Fintype.card V)), (C.colorClasses.ncard : ℚ)) /
        (G.coloringCount (Fintype.card V) : ℚ) := rfl

/-- Expression for `SimpleGraph.meanColorNumber` using `Set.range C` in place of
`C.colorClasses`. -/
theorem meanColorNumber_eq_sum_range [Fintype V] (G : SimpleGraph V) :
    G.meanColorNumber =
      (∑ C : G.Coloring (Fin (Fintype.card V)), ((Set.range C).ncard : ℚ)) /
        (G.coloringCount (Fintype.card V) : ℚ) := by
  rw [meanColorNumber_def]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [ncard_colorClasses_eq_ncard_range]

/-- Every empty graph has mean color number `0`. -/
@[simp]
theorem meanColorNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.meanColorNumber = 0 := by
  rw [meanColorNumber_def]
  have hsum : (∑ C : G.Coloring (Fin (Fintype.card V)), (C.colorClasses.ncard : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    have hempty : C.colorClasses = ∅ := by
      ext B
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, _⟩
      exact isEmptyElim v
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
  rw [hsum, zero_div]

private lemma isIndepPartition_colorClasses {G : SimpleGraph V} {lam : ℕ}
    (C : G.Coloring (Fin lam)) : G.IsIndepPartition C.colorClasses := by
  refine ⟨C.colorClasses_isPartition, ?_⟩
  rintro B ⟨v, rfl⟩
  exact C.isIndepSet_colorClass (C v)

private lemma ncard_le_card_of_isPartition [Fintype V] {P : Set (Set V)}
    (hP : Setoid.IsPartition P) : P.ncard ≤ Fintype.card V := by
  let f : P → V := fun B ↦ (Setoid.nonempty_of_mem_partition hP B.property).some
  have hf : Function.Injective f := by
    intro B₁ B₂ hEq
    have h₁ : f B₁ ∈ B₁.val := (Setoid.nonempty_of_mem_partition hP B₁.property).some_mem
    have h₂ : f B₁ ∈ B₂.val := hEq ▸ (Setoid.nonempty_of_mem_partition hP B₂.property).some_mem
    exact Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 B₁.property h₁ B₂.property h₂)
  calc
    P.ncard = Nat.card P := (Nat.card_coe_set_eq P).symm
    _ ≤ Nat.card V := Nat.card_le_card_of_injective f hf
    _ = Fintype.card V := Nat.card_eq_fintype_card

private noncomputable def blockOfPartition {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (v : V) : P :=
  ⟨(hP.2 v).choose, (hP.2 v).choose_spec.1.1⟩

private lemma mem_blockOfPartition {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (v : V) : v ∈ (blockOfPartition hP v).val :=
  (hP.2 v).choose_spec.1.2

private lemma eq_blockOfPartition_of_mem {P : Set (Set V)}
    (hP : Setoid.IsPartition P) {v : V} {B : P} (hv : v ∈ B.val) :
    B = blockOfPartition hP v :=
  Subtype.ext ((hP.2 v).choose_spec.2 B.val ⟨B.property, hv⟩)

private noncomputable def colorClassesFiberEquiv (G : SimpleGraph V) (lam : ℕ)
    (P : {P : Set (Set V) // G.IsIndepPartition P}) :
    {C : G.Coloring (Fin lam) // C.colorClasses = P.val} ≃ (P.val ↪ Fin lam) where
  toFun C :=
    { toFun := fun B ↦ C.val (Setoid.nonempty_of_mem_partition P.property.1 B.property).some
      inj' := fun B₁ B₂ hEq ↦ by
        have h₁ : (Setoid.nonempty_of_mem_partition P.property.1 B₁.property).some ∈ B₁.val :=
          (Setoid.nonempty_of_mem_partition P.property.1 B₁.property).some_mem
        have h₂ : (Setoid.nonempty_of_mem_partition P.property.1 B₂.property).some ∈ B₂.val :=
          (Setoid.nonempty_of_mem_partition P.property.1 B₂.property).some_mem
        have hB₁ : B₁.val ∈ C.val.colorClasses := C.property.symm ▸ B₁.property
        rcases hB₁ with ⟨y, hy⟩
        have hcy : C.val (Setoid.nonempty_of_mem_partition P.property.1 B₁.property).some =
            C.val y := by
          simpa [hy] using h₁
        have h₂_in_B₁ :
            (Setoid.nonempty_of_mem_partition P.property.1 B₂.property).some ∈ B₁.val := by
          rw [hy]
          exact hEq.symm.trans hcy
        exact Subtype.ext (Setoid.eq_of_mem_eqv_class P.property.1.2 B₁.property h₂_in_B₁
            B₂.property h₂) }
  invFun f :=
    ⟨Coloring.mk (fun v ↦ f (blockOfPartition P.property.1 v)) fun {u v} hadj hEq ↦ by
        have hblk : blockOfPartition P.property.1 u = blockOfPartition P.property.1 v :=
          f.injective hEq
        have hu : u ∈ (blockOfPartition P.property.1 u).val := mem_blockOfPartition P.property.1 u
        have hv : v ∈ (blockOfPartition P.property.1 u).val :=
          hblk ▸ mem_blockOfPartition P.property.1 v
        exact P.property.2 _ (blockOfPartition P.property.1 u).property hu hv hadj.ne hadj,
      by
        ext B
        constructor
        · rintro ⟨y, rfl⟩
          have heq : {x : V | f (blockOfPartition P.property.1 x) =
              f (blockOfPartition P.property.1 y)} =
              (blockOfPartition P.property.1 y).val := by
            ext x
            simp only [Set.mem_ofPred_eq, f.injective.eq_iff]
            exact ⟨fun h ↦ h ▸ mem_blockOfPartition P.property.1 x,
              fun hx ↦ (eq_blockOfPartition_of_mem P.property.1 hx).symm⟩
          change {x : V | f (blockOfPartition P.property.1 x) =
              f (blockOfPartition P.property.1 y)} ∈ P.val
          rw [heq]
          exact (blockOfPartition P.property.1 y).property
        · intro hB
          obtain ⟨y, hy⟩ := Setoid.nonempty_of_mem_partition P.property.1 hB
          have hby : blockOfPartition P.property.1 y = ⟨B, hB⟩ :=
            (eq_blockOfPartition_of_mem P.property.1 (B := ⟨B, hB⟩) hy).symm
          refine ⟨y, ?_⟩
          change B = {x : V | f (blockOfPartition P.property.1 x) =
              f (blockOfPartition P.property.1 y)}
          ext x
          simp only [Set.mem_ofPred_eq, f.injective.eq_iff, hby]
          exact ⟨fun hx ↦ (eq_blockOfPartition_of_mem P.property.1 (B := ⟨B, hB⟩) hx).symm,
            fun hx ↦ by
              have hmem : x ∈ (blockOfPartition P.property.1 x).val :=
                mem_blockOfPartition P.property.1 x
              rwa [hx] at hmem⟩⟩
  left_inv := fun ⟨C, hC⟩ ↦ by
    apply Subtype.ext
    ext v
    apply congrArg Fin.val
    change C (Setoid.nonempty_of_mem_partition P.property.1
        (blockOfPartition P.property.1 v).property).some = C v
    have hB : (blockOfPartition P.property.1 v).val ∈ C.colorClasses :=
      hC.symm ▸ (blockOfPartition P.property.1 v).property
    rcases hB with ⟨y, hy⟩
    have hv : v ∈ (blockOfPartition P.property.1 v).val := mem_blockOfPartition P.property.1 v
    have hs : (Setoid.nonempty_of_mem_partition P.property.1
        (blockOfPartition P.property.1 v).property).some ∈
        (blockOfPartition P.property.1 v).val :=
      (Setoid.nonempty_of_mem_partition P.property.1
          (blockOfPartition P.property.1 v).property).some_mem
    have hcv : C v = C y := by simpa [hy] using hv
    have hcs : C (Setoid.nonempty_of_mem_partition P.property.1
        (blockOfPartition P.property.1 v).property).some =
        C y := by simpa [hy] using hs
    exact hcs.trans hcv.symm
  right_inv f := by
    ext B
    apply congrArg Fin.val
    change f (blockOfPartition P.property.1
        (Setoid.nonempty_of_mem_partition P.property.1 B.property).some) = f B
    rw [← eq_blockOfPartition_of_mem P.property.1
      (Setoid.nonempty_of_mem_partition P.property.1 B.property).some_mem]

private lemma sum_colorClasses_ncard_eq_sum_indepPartitionCount [Fintype V] (G : SimpleGraph V)
    (lam : ℕ) :
    ∑ C : G.Coloring (Fin lam), C.colorClasses.ncard =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        k * G.indepPartitionCount k * lam.descFactorial k := by
  classical
  let IP := {P : Set (Set V) // G.IsIndepPartition P}
  let φ : G.Coloring (Fin lam) → IP := fun C ↦ ⟨C.colorClasses, isIndepPartition_colorClasses C⟩
  have hsum_ip :
      ∑ C : G.Coloring (Fin lam), C.colorClasses.ncard =
        ∑ P : IP, P.val.ncard * lam.descFactorial P.val.ncard := by
    rw [← (Equiv.sigmaFiberEquiv φ).sum_comp fun C : G.Coloring (Fin lam) ↦ C.colorClasses.ncard,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hconst : ∀ y : {C : G.Coloring (Fin lam) // φ C = P},
        ((Equiv.sigmaFiberEquiv φ) ⟨P, y⟩).colorClasses.ncard = P.val.ncard := by
      rintro ⟨C, hC⟩
      exact congrArg (fun Q : IP ↦ Q.val.ncard) hC
    rw [Fintype.sum_congr _ _ hconst, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
    congr 1
    have hfib : {C : G.Coloring (Fin lam) // φ C = P} ≃
        {C : G.Coloring (Fin lam) // C.colorClasses = P.val} :=
      Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
    rw [Fintype.card_congr (hfib.trans (colorClassesFiberEquiv G lam P)),
      Fintype.card_embedding_eq, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  rw [hsum_ip]
  have hmaps : ∀ P ∈ (Finset.univ : Finset IP),
      P.val.ncard ∈ Finset.range (Fintype.card V + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (ncard_le_card_of_isPartition P.property.1))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ P ∈ Finset.univ.filter (fun P : IP ↦ P.val.ncard = k),
        P.val.ncard * lam.descFactorial P.val.ncard
      = ∑ _P ∈ Finset.univ.filter (fun P : IP ↦ P.val.ncard = k), k * lam.descFactorial k :=
        Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    _ = (Finset.univ.filter (fun P : IP ↦ P.val.ncard = k)).card * (k * lam.descFactorial k) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = k * G.indepPartitionCount k * lam.descFactorial k := by
        have hcnt : (Finset.univ.filter (fun P : IP ↦ P.val.ncard = k)).card =
            G.indepPartitionCount k := by
          rw [indepPartitionCount_def, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨P, hP⟩, hcard⟩ ↦ ⟨P, hP, hcard⟩
              invFun := fun ⟨P, hP, hcard⟩ ↦ ⟨⟨P, hP⟩, hcard⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcnt]
        ring

/-- Falling-factorial expansion of `SimpleGraph.meanColorNumber`: `G.meanColorNumber` equals the
weighted average of `k` over independent-set partitions of `G` with weights
`G.indepPartitionCount k * (Fintype.card V).descFactorial k`. -/
theorem meanColorNumber_eq_sum_indepPartitionCount [Fintype V] (G : SimpleGraph V) :
    G.meanColorNumber =
      (∑ k ∈ Finset.range (Fintype.card V + 1),
        (k : ℚ) * (G.indepPartitionCount k : ℚ) * ((Fintype.card V).descFactorial k : ℚ)) /
      (∑ k ∈ Finset.range (Fintype.card V + 1),
        (G.indepPartitionCount k : ℚ) * ((Fintype.card V).descFactorial k : ℚ)) := by
  rw [meanColorNumber_def, ← Nat.cast_sum, sum_colorClasses_ncard_eq_sum_indepPartitionCount,
    coloringCount_eq_sum_indepPartitionCount, Nat.card_eq_fintype_card]
  push_cast
  rfl

private lemma X_mul_descPochhammer_sub_comp_X_sub_one (k : ℕ) :
    (Polynomial.X : Polynomial ℤ) * descPochhammer ℤ k -
      Polynomial.X * (descPochhammer ℤ k).comp (Polynomial.X - 1) =
        (k : Polynomial ℤ) * descPochhammer ℤ k := by
  cases k with
  | zero =>
    simp [descPochhammer_zero]
  | succ k =>
    have hcomp : (descPochhammer ℤ (k + 1)).comp (Polynomial.X - 1) =
        (descPochhammer ℤ k).comp (Polynomial.X - 1) * (Polynomial.X - 1 - (k : Polynomial ℤ)) := by
      rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.natCast_comp]
    rw [hcomp, ← mul_assoc, ← descPochhammer_succ_left]
    push_cast
    ring

private lemma int_mul_descPochhammer_eval_sub (n : ℤ) (k : ℕ) :
    n * (descPochhammer ℤ k).eval n - n * (descPochhammer ℤ k).eval (n - 1) =
      (k : ℤ) * (descPochhammer ℤ k).eval n := by
  have h := congrArg (Polynomial.eval n) (X_mul_descPochhammer_sub_comp_X_sub_one k)
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_natCast] using h

/-- **Bartels–Welsh formula** for the mean color number: for every finite simple graph `G` on
`n = Fintype.card V` vertices (including `n = 0`),
`G.meanColorNumber = n * (1 - P(G, n - 1) / P(G, n))`. -/
theorem meanColorNumber_eq_bartelsWelsh [Fintype V] (G : SimpleGraph V) :
    G.meanColorNumber =
      (Fintype.card V : ℚ) *
        (1 - ((G.chromaticPoly.eval ((Fintype.card V : ℤ) - 1) : ℤ) : ℚ) /
          ((G.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ)) := by
  let n : ℕ := Fintype.card V
  have hpos_int : 0 < G.chromaticPoly.eval (n : ℤ) :=
    G.chromaticPoly_eval_pos_of_card_le (le_refl n)
  have hne : ((G.chromaticPoly.eval (n : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hpos_int.ne'
  have hnum_int :
      ∑ k ∈ Finset.range (n + 1),
          (k : ℤ) * (G.indepPartitionCount k : ℤ) * (n.descFactorial k : ℤ) =
        (n : ℤ) * G.chromaticPoly.eval (n : ℤ) -
          (n : ℤ) * G.chromaticPoly.eval ((n : ℤ) - 1) := by
    rw [chromaticPoly_def, Nat.card_eq_fintype_card]
    simp_rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_natCast]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hshift := int_mul_descPochhammer_eval_sub (n : ℤ) k
    rw [descPochhammer_eval_eq_descFactorial] at hshift
    calc
      (k : ℤ) * (G.indepPartitionCount k : ℤ) * (n.descFactorial k : ℤ)
        = (G.indepPartitionCount k : ℤ) * ((k : ℤ) * (n.descFactorial k : ℤ)) := by ring
      _ = (G.indepPartitionCount k : ℤ) *
            ((n : ℤ) * (n.descFactorial k : ℤ) -
              (n : ℤ) * (descPochhammer ℤ k).eval ((n : ℤ) - 1)) := by rw [← hshift]
      _ = (n : ℤ) * ((G.indepPartitionCount k : ℤ) * (descPochhammer ℤ k).eval (n : ℤ)) -
            (n : ℤ) * ((G.indepPartitionCount k : ℤ) *
              (descPochhammer ℤ k).eval ((n : ℤ) - 1)) := by
          rw [descPochhammer_eval_eq_descFactorial]
          ring
  have hden_int :
      (∑ k ∈ Finset.range (n + 1),
          (G.indepPartitionCount k : ℤ) * (n.descFactorial k : ℤ)) =
        G.chromaticPoly.eval (n : ℤ) := by
    rw [G.chromaticPoly_eval_natCast n, G.coloringCount_eq_sum_indepPartitionCount n,
      Nat.card_eq_fintype_card, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul]
  rw [meanColorNumber_eq_sum_indepPartitionCount]
  have hnum_rat :
      (∑ k ∈ Finset.range (n + 1),
          (k : ℚ) * (G.indepPartitionCount k : ℚ) * (n.descFactorial k : ℚ)) =
        (n : ℚ) * ((G.chromaticPoly.eval (n : ℤ) : ℤ) : ℚ) -
          (n : ℚ) * ((G.chromaticPoly.eval ((n : ℤ) - 1) : ℤ) : ℚ) := by
    exact_mod_cast hnum_int
  have hden_rat :
      (∑ k ∈ Finset.range (n + 1),
          (G.indepPartitionCount k : ℚ) * (n.descFactorial k : ℚ)) =
        ((G.chromaticPoly.eval (n : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast hden_int
  change _ / _ = (n : ℚ) * (1 - ((G.chromaticPoly.eval ((n : ℤ) - 1) : ℤ) : ℚ) /
    ((G.chromaticPoly.eval (n : ℤ) : ℤ) : ℚ))
  rw [hnum_rat, hden_rat]
  field_simp [hne]

/-- Coloring-count form of the Bartels–Welsh formula on nonempty finite graphs
(`1 ≤ Fintype.card V`). -/
theorem meanColorNumber_eq_card_mul_one_sub_coloringCount [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) :
    G.meanColorNumber =
      (Fintype.card V : ℚ) *
        (1 - (G.coloringCount (Fintype.card V - 1) : ℚ) /
          (G.coloringCount (Fintype.card V) : ℚ)) := by
  rw [G.meanColorNumber_eq_bartelsWelsh]
  have hsub : ((Fintype.card V : ℤ) - 1) = ((Fintype.card V - 1 : ℕ) : ℤ) := by omega
  rw [hsub, G.chromaticPoly_eval_natCast, G.chromaticPoly_eval_natCast]
  push_cast
  rfl

/-- Isomorphic finite simple graphs have equal mean color numbers. -/
theorem Iso.meanColorNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.meanColorNumber = H.meanColorNumber := by
  rw [G.meanColorNumber_eq_bartelsWelsh, H.meanColorNumber_eq_bartelsWelsh,
    Fintype.card_congr e.toEquiv, e.chromaticPoly_eq]

end MeanColorDef

section DongInvariant

variable {V W U : Type*}

/-- **Dong's comparison invariant**
$\tau(G_1, G_2, \lambda) := P(G_1, \lambda) P(G_2, \lambda - 1) -
P(G_1, \lambda - 1) P(G_2, \lambda) \in \mathbb{Z}$. -/
@[expose] noncomputable def dongInvariant [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (lam : ℤ) : ℤ :=
  G₁.chromaticPoly.eval lam * G₂.chromaticPoly.eval (lam - 1) -
    G₁.chromaticPoly.eval (lam - 1) * G₂.chromaticPoly.eval lam

/-- Definitional expansion of `SimpleGraph.dongInvariant`. -/
lemma dongInvariant_def [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (lam : ℤ) :
    G₁.dongInvariant G₂ lam =
      G₁.chromaticPoly.eval lam * G₂.chromaticPoly.eval (lam - 1) -
        G₁.chromaticPoly.eval (lam - 1) * G₂.chromaticPoly.eval lam := rfl

/-- Antisymmetry of Dong's comparison invariant under swapping the two graphs. -/
theorem dongInvariant_swap [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (lam : ℤ) :
    G₁.dongInvariant G₂ lam = -G₂.dongInvariant G₁ lam := by
  rw [dongInvariant_def, dongInvariant_def]
  ring

/-- Dong's comparison invariant is invariant under graph isomorphism in the first argument. -/
theorem Iso.dongInvariant_eq_left [Fintype V] [Fintype W] [Fintype U]
    {G₁ : SimpleGraph V} {H₁ : SimpleGraph U} (e : G₁ ≃g H₁) (G₂ : SimpleGraph W) (lam : ℤ) :
    G₁.dongInvariant G₂ lam = H₁.dongInvariant G₂ lam := by
  rw [dongInvariant_def, dongInvariant_def, e.chromaticPoly_eq]

/-- Dong's comparison invariant is invariant under graph isomorphism in the second argument. -/
theorem Iso.dongInvariant_eq_right [Fintype V] [Fintype W] [Fintype U]
    (G₁ : SimpleGraph V) {G₂ : SimpleGraph W} {H₂ : SimpleGraph U} (e : G₂ ≃g H₂) (lam : ℤ) :
    G₁.dongInvariant G₂ lam = G₁.dongInvariant H₂ lam := by
  rw [dongInvariant_def, dongInvariant_def, e.chromaticPoly_eq]

/-- Difference of mean color numbers of two equal-order finite graphs expressed via Dong's
comparison invariant:
$\mu(G_1) - \mu(G_2) = \frac{n \, \tau(G_1, G_2, n)}{P(G_1, n) P(G_2, n)}$. -/
theorem meanColorNumber_sub_meanColorNumber_eq [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (hcard : Fintype.card V = Fintype.card W) :
    G₁.meanColorNumber - G₂.meanColorNumber =
      (Fintype.card V : ℚ) * (G₁.dongInvariant G₂ (Fintype.card V : ℤ) : ℚ) /
        (((G₁.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) *
          ((G₂.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ)) := by
  have hpos₁ : 0 < ((G₁.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast G₁.chromaticPoly_eval_pos_of_card_le (le_refl (Fintype.card V))
  have hpos₂ : 0 < ((G₂.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast G₂.chromaticPoly_eval_pos_of_card_le (le_of_eq hcard.symm)
  rw [G₁.meanColorNumber_eq_bartelsWelsh, G₂.meanColorNumber_eq_bartelsWelsh, ← hcard,
    dongInvariant_def]
  simp only [Int.cast_sub, Int.cast_mul]
  field_simp [hpos₁.ne', hpos₂.ne']
  ring

/-- **Dong's strict comparison criterion**: for equal-order nonempty finite graphs `G₁` and `G₂`,
$\mu(G_1) < \mu(G_2) \iff \tau(G_1, G_2, n) < 0$. -/
theorem meanColorNumber_lt_iff_dongInvariant_lt [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (hn : 1 ≤ Fintype.card V) (hcard : Fintype.card V = Fintype.card W) :
    G₁.meanColorNumber < G₂.meanColorNumber ↔
      G₁.dongInvariant G₂ (Fintype.card V : ℤ) < 0 := by
  have hdiff := G₁.meanColorNumber_sub_meanColorNumber_eq G₂ hcard
  have hpos_n : (0 : ℚ) < Fintype.card V := by exact_mod_cast hn
  have hpos₁ : 0 < ((G₁.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast G₁.chromaticPoly_eval_pos_of_card_le (le_refl (Fintype.card V))
  have hpos₂ : 0 < ((G₂.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast G₂.chromaticPoly_eval_pos_of_card_le (le_of_eq hcard.symm)
  have hpos_den : 0 < ((G₁.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) *
      ((G₂.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := mul_pos hpos₁ hpos₂
  rw [← sub_lt_zero, hdiff, div_lt_iff₀ hpos_den, zero_mul]
  constructor
  · intro hmul
    have hq : (G₁.dongInvariant G₂ (Fintype.card V : ℤ) : ℚ) < 0 := by nlinarith
    exact_mod_cast hq
  · intro htau
    have hq : (G₁.dongInvariant G₂ (Fintype.card V : ℤ) : ℚ) < 0 := by exact_mod_cast htau
    exact mul_neg_of_pos_of_neg hpos_n hq

/-- **Dong's non-strict comparison criterion**: for equal-order nonempty finite graphs `G₁` and
`G₂`, $\mu(G_1) \le \mu(G_2) \iff \tau(G_1, G_2, n) \le 0$. -/
theorem meanColorNumber_le_iff_dongInvariant_le [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (hn : 1 ≤ Fintype.card V) (hcard : Fintype.card V = Fintype.card W) :
    G₁.meanColorNumber ≤ G₂.meanColorNumber ↔
      G₁.dongInvariant G₂ (Fintype.card V : ℤ) ≤ 0 := by
  have hdiff := G₁.meanColorNumber_sub_meanColorNumber_eq G₂ hcard
  have hpos_n : (0 : ℚ) < Fintype.card V := by exact_mod_cast hn
  have hpos₁ : 0 < ((G₁.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast G₁.chromaticPoly_eval_pos_of_card_le (le_refl (Fintype.card V))
  have hpos₂ : 0 < ((G₂.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast G₂.chromaticPoly_eval_pos_of_card_le (le_of_eq hcard.symm)
  have hpos_den : 0 < ((G₁.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) *
      ((G₂.chromaticPoly.eval (Fintype.card V : ℤ) : ℤ) : ℚ) := mul_pos hpos₁ hpos₂
  rw [← sub_nonpos, hdiff, div_le_iff₀ hpos_den, zero_mul]
  constructor
  · intro hmul
    have hq : (G₁.dongInvariant G₂ (Fintype.card V : ℤ) : ℚ) ≤ 0 := by nlinarith
    exact_mod_cast hq
  · intro htau
    have hq : (G₁.dongInvariant G₂ (Fintype.card V : ℤ) : ℚ) ≤ 0 := by exact_mod_cast htau
    exact mul_nonpos_of_nonneg_of_nonpos hpos_n.le hq

private lemma chromaticPoly_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    G.chromaticPoly = 1 := by
  refine chromaticPoly_eq_of_forall_ge_eval_natCast_eq (N := 0) fun lam _ ↦ ?_
  rw [Polynomial.eval_one, coloringCount_def]
  have : Unique (G.Coloring (Fin lam)) :=
    { default := Coloring.ofIsEmpty
      uniq := fun C ↦ by ext v; exact isEmptyElim v }
  rw [Nat.card_unique, Nat.cast_one]

/-- **Transitivity of Dong's comparison invariant**: for equal-order finite graphs `G₁`, `G₂`,
`G₃` on `n` vertices, $\tau(G_1, G_2, n) < 0$ and $\tau(G_2, G_3, n) < 0$ imply
$\tau(G_1, G_3, n) < 0$. -/
theorem dongInvariant_lt_of_lt [Fintype V] [Fintype W] [Fintype U]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h₁₂ : Fintype.card V = Fintype.card W) (h₂₃ : Fintype.card W = Fintype.card U)
    (htau₁₂ : G₁.dongInvariant G₂ (Fintype.card V : ℤ) < 0)
    (htau₂₃ : G₂.dongInvariant G₃ (Fintype.card V : ℤ) < 0) :
    G₁.dongInvariant G₃ (Fintype.card V : ℤ) < 0 := by
  by_cases hn : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp (h₁₂.symm.trans hn)
    rw [dongInvariant_def, hn, chromaticPoly_of_isEmpty G₁, chromaticPoly_of_isEmpty G₂] at htau₁₂
    simp at htau₁₂
  · have hpos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn
    have hμ₁₂ : G₁.meanColorNumber < G₂.meanColorNumber :=
      (G₁.meanColorNumber_lt_iff_dongInvariant_lt G₂ hpos h₁₂).mpr htau₁₂
    have hpos₂ : 1 ≤ Fintype.card W := h₁₂ ▸ hpos
    have hμ₂₃ : G₂.meanColorNumber < G₃.meanColorNumber :=
      (G₂.meanColorNumber_lt_iff_dongInvariant_lt G₃ hpos₂ h₂₃).mpr (by rwa [← h₁₂])
    exact (G₁.meanColorNumber_lt_iff_dongInvariant_lt G₃ hpos (h₁₂.trans h₂₃)).mp (hμ₁₂.trans hμ₂₃)

end DongInvariant

section PendantEdge

variable {V₀ W V : Type*}

private lemma neighborSet_sum_bot_sup_edge [Unique W] {G₀ : SimpleGraph V₀} {x : V₀} {w : W} :
    ((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w)).neighborSet (Sum.inr w) =
      {Sum.inl x} := by
  ext y
  rw [mem_neighborSet, Set.mem_singleton_iff]
  cases y with
  | inl y =>
    simp [sup_adj, edge_adj]
  | inr y =>
    have hy : y = w := Subsingleton.elim y w
    subst hy
    simp

private noncomputable def induceComplSumBotSupEdgeIso [Unique W]
    (G₀ : SimpleGraph V₀) (x : V₀) (w : W) :
    (((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w)).induce
      ({Sum.inr w}ᶜ : Set (V₀ ⊕ W))) ≃g G₀ where
  toFun v := match v with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr b, hb⟩ => False.elim (hb (congrArg Sum.inr (Subsingleton.elim b w)))
  invFun a := ⟨.inl a, by simp⟩
  left_inv := by
    rintro ⟨a | b, h⟩
    · rfl
    · exact False.elim (h (congrArg Sum.inr (Subsingleton.elim b w)))
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨a | a', ha⟩ ⟨b | b', hb⟩
    · simp [sup_adj, edge_adj]
    · exact False.elim (hb (congrArg Sum.inr (Subsingleton.elim b' w)))
    · exact False.elim (ha (congrArg Sum.inr (Subsingleton.elim a' w)))
    · exact False.elim (ha (congrArg Sum.inr (Subsingleton.elim a' w)))

/-- Exact formula for Dong's comparison invariant when attaching a single pendant edge to an
isolated vertex `w` added to `G₀`:
$\tau(G_0 + w, (G_0 + w) + wx, n) = -P(G_0, n) P(G_0, n - 1)$. -/
theorem dongInvariant_sum_bot_sup_edge [Fintype V₀] [Fintype W] [Unique W]
    (G₀ : SimpleGraph V₀) (x : V₀) (w : W) :
    (G₀ ⊕g (⊥ : SimpleGraph W)).dongInvariant
        ((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w))
        ((Fintype.card V₀ + 1 : ℕ) : ℤ) =
      -(G₀.chromaticPoly.eval ((Fintype.card V₀ + 1 : ℕ) : ℤ) *
        G₀.chromaticPoly.eval (Fintype.card V₀ : ℤ)) := by
  classical
  have hPG : (G₀ ⊕g (⊥ : SimpleGraph W)).chromaticPoly = Polynomial.X * G₀.chromaticPoly :=
    G₀.chromaticPoly_sum_bot_of_unique
  have hnb : (((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w)).neighborSet
      (Sum.inr w)).ncard = 1 := by
    rw [neighborSet_sum_bot_sup_edge, Set.ncard_singleton]
  have hPH : ((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w)).chromaticPoly =
      (Polynomial.X - 1) * G₀.chromaticPoly := by
    rw [SimpleGraph.chromaticPoly_eq_X_sub_one_mul_induce_of_ncard_eq_one _ (Sum.inr w) hnb,
      (induceComplSumBotSupEdgeIso G₀ x w).chromaticPoly_eq]
  let n : ℤ := ((Fintype.card V₀ + 1 : ℕ) : ℤ)
  have hn1 : n - 1 = (Fintype.card V₀ : ℤ) := by dsimp [n]; omega
  simp only [dongInvariant_def, hPG, hPH, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  change n * G₀.chromaticPoly.eval n * ((n - 1 - 1) * G₀.chromaticPoly.eval (n - 1)) -
      ((n - 1) * G₀.chromaticPoly.eval (n - 1)) * ((n - 1) * G₀.chromaticPoly.eval n) = _
  rw [hn1]
  have hn_add : n = (Fintype.card V₀ : ℤ) + 1 := Nat.cast_succ _
  have hcast : ((Fintype.card V₀ + 1 : ℕ) : ℤ) = n := rfl
  rw [hcast, hn_add]
  ring

/-- Strict negativity of Dong's comparison invariant under attaching a single pendant edge to an
isolated vertex added to a nonempty finite graph `G₀`. -/
theorem dongInvariant_sum_bot_sup_edge_neg [Fintype V₀] [Fintype W] [Unique W]
    (G₀ : SimpleGraph V₀) (x : V₀) (w : W) :
    (G₀ ⊕g (⊥ : SimpleGraph W)).dongInvariant
        ((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w))
        ((Fintype.card V₀ + 1 : ℕ) : ℤ) < 0 := by
  rw [dongInvariant_sum_bot_sup_edge]
  have hpos₁ : 0 < G₀.chromaticPoly.eval ((Fintype.card V₀ + 1 : ℕ) : ℤ) :=
    G₀.chromaticPoly_eval_pos_of_card_le (Nat.le_succ _)
  have hpos₂ : 0 < G₀.chromaticPoly.eval (Fintype.card V₀ : ℤ) :=
    G₀.chromaticPoly_eval_pos_of_card_le (le_refl _)
  exact neg_lt_zero.mpr (mul_pos hpos₁ hpos₂)

/-- Adding a single pendant edge from an added isolated vertex `w` to a vertex `x` of `G₀` strictly
increases the mean color number. -/
theorem meanColorNumber_sum_bot_lt_sup_edge [Fintype V₀] [Fintype W] [Unique W]
    (G₀ : SimpleGraph V₀) (x : V₀) (w : W) :
    (G₀ ⊕g (⊥ : SimpleGraph W)).meanColorNumber <
      ((G₀ ⊕g (⊥ : SimpleGraph W)) ⊔ edge (Sum.inl x) (Sum.inr w)).meanColorNumber := by
  have hcard1 : Fintype.card (V₀ ⊕ W) = Fintype.card V₀ + 1 := by
    rw [Fintype.card_sum, Fintype.card_unique (α := W)]
  have hpos : 1 ≤ Fintype.card (V₀ ⊕ W) := by omega
  rw [meanColorNumber_lt_iff_dongInvariant_lt _ _ hpos rfl, hcard1]
  exact dongInvariant_sum_bot_sup_edge_neg G₀ x w

/-- Induced-subgraph form of pendant-edge comparison: if a vertex `w` in a finite graph `H` has a
unique neighbor `x` (`H.neighborSet w = {x}`), then isolating `w` into `(H - w) + K₁` strictly
decreases the mean color number relative to `H`. -/
theorem meanColorNumber_sum_bot_lt_of_neighborSet_eq_singleton [Fintype V]
    (H : SimpleGraph V) (w x : V) [Fintype ({w}ᶜ : Set V)] (hnb : H.neighborSet w = {x}) :
    ((H.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber <
      H.meanColorNumber := by
  have hwx : H.Adj w x := by
    rw [← mem_neighborSet, hnb]
    exact Set.mem_singleton x
  have hxne : x ≠ w := (H.ne_of_adj hwx).symm
  let x' : ({w}ᶜ : Set V) := ⟨x, hxne⟩
  let G₀ := H.induce ({w}ᶜ : Set V)
  let H' := (G₀ ⊕g (⊥ : SimpleGraph Unit)) ⊔ edge (Sum.inl x') (Sum.inr ())
  have he : H' ≃g H :=
    { toFun := fun
        | .inl v => v.val
        | .inr () => w
      invFun := fun v ↦ by
        classical
        exact if hv : v = w then .inr () else .inl ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨⟩)
        · have hne : v ≠ w := hv
          simp [hne]
        · simp
      right_inv := fun v ↦ by
        dsimp
        by_cases hv : v = w <;> simp [hv]
      map_rel_iff' := by
        rintro (⟨a, ha⟩ | ⟨⟩) (⟨b, hb⟩ | ⟨⟩)
        · have ha' : a ≠ w := ha
          have hb' : b ≠ w := hb
          simp [H', sup_adj, edge_adj, G₀]
        · dsimp [H']
          rw [sup_adj, sum_adj, edge_adj]
          simp only [Sum.inl.injEq, and_false, false_or, reduceCtorEq, and_true,
            ne_eq, not_false_eq_true, Subtype.ext_iff, or_false]
          constructor
          · intro haw
            have ha_mem : a ∈ H.neighborSet w := H.adj_symm haw
            rw [hnb, Set.mem_singleton_iff] at ha_mem
            exact ha_mem
          · intro hax
            have hax' : a = x := hax
            rw [hax']
            exact H.adj_symm hwx
        · dsimp [H']
          rw [sup_adj, sum_adj, edge_adj]
          simp only [Sum.inl.injEq, and_false, false_or, reduceCtorEq, true_and,
            ne_eq, not_false_eq_true, Subtype.ext_iff, and_true]
          constructor
          · intro hwb
            have hb_mem : b ∈ H.neighborSet w := hwb
            rw [hnb, Set.mem_singleton_iff] at hb_mem
            exact hb_mem
          · intro hbx
            have hbx' : b = x := hbx
            rw [hbx']
            exact hwx
        · simp [H'] }
  rw [← he.meanColorNumber_eq]
  exact meanColorNumber_sum_bot_lt_sup_edge G₀ x' ()

end PendantEdge

section Witnesses

/-- Concrete witness: the complete graph `K_n` has mean color number `n`. -/
@[simp]
theorem meanColorNumber_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).meanColorNumber = Fintype.card V := by
  by_cases h : IsEmpty V
  · rw [meanColorNumber_of_isEmpty, Fintype.card_eq_zero, Nat.cast_zero]
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp h)
    rw [meanColorNumber_eq_bartelsWelsh, chromaticPoly_top (V := V), Nat.card_eq_fintype_card,
      descPochhammer_eval_eq_descFactorial]
    have heval_sub :
        (descPochhammer ℤ (Fintype.card V)).eval ((Fintype.card V : ℤ) - 1) = 0 := by
      have hcast : ((Fintype.card V : ℤ) - 1) = ((Fintype.card V - 1 : ℕ) : ℤ) := by omega
      rw [hcast, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_of_lt (by omega),
        Nat.cast_zero]
    rw [heval_sub]
    simp

/-- Concrete witness: the edgeless graph `O_2` on two vertices has mean color number `3 / 2`. -/
theorem meanColorNumber_bot_fin2 :
    (⊥ : SimpleGraph (Fin 2)).meanColorNumber = 3 / 2 := by
  rw [meanColorNumber_eq_bartelsWelsh, chromaticPoly_bot, Nat.card_fin, Fintype.card_fin]
  norm_num

/-- Concrete witness: Dong's comparison invariant between `O_2` and `K_2` at `2` equals `-2`. -/
theorem dongInvariant_bot_top_fin2 :
    (⊥ : SimpleGraph (Fin 2)).dongInvariant (⊤ : SimpleGraph (Fin 2)) 2 = -2 := by
  rw [dongInvariant_def, chromaticPoly_bot, chromaticPoly_top, Nat.card_fin]
  simp [descPochhammer_succ_right]

/-- Concrete witness: `O_2` has strictly smaller mean color number than `K_2` (`3 / 2 < 2`). -/
theorem meanColorNumber_bot_fin2_lt_top_fin2 :
    (⊥ : SimpleGraph (Fin 2)).meanColorNumber < (⊤ : SimpleGraph (Fin 2)).meanColorNumber := by
  rw [meanColorNumber_bot_fin2, meanColorNumber_top, Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
