module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Loeb Ultraproduct Spaces for Hypergraphons

This module constructs the ultraproduct Loeb space `PaperLib.UniformHypergraphon.LoebSpace n k`
over a fixed non-principal ultrafilter `PaperLib.UniformHypergraphon.freeUltrafilter` on `ℕ`
(backed by `LoebProduct.FullSpace`), together with internal sets, coordinate sub-σ-algebras
`loebSub` and `loebLower`, the Loeb probability measure `loebMeasure` (via
`LoebProduct.loebFullMeasure`), coordinate reindexing `reindexLoeb`, symmetric-difference
internal approximation `exists_internal_symmDiff_lt`, and internal inner approximation
`exists_internal_subset_of_ae_subset`:

1. **Ultrafilter and ultralimits (`freeUltrafilter`, `ultraLim`)**: a fixed non-principal
   ultrafilter extending `Filter.cofinite` and bounded-sequence ultralimits.
2. **Ultraproduct tuples and internal sets (`LoebSpace`, `internalSet`, `internalAlgebra`,
   `liftFinset`)**: finite-stage coordinate spaces backed by `LoebProduct.FullSpace`, boolean
   algebra operations, lifting `S ⊆ T`, and finite-level intersection/emptiness equivalences.
3. **Loeb measure, sub-σ-algebras, approximation, and reindexing (`loebSub`, `loebLower`,
   `loebMeasure`, `exists_internal_symmDiff_lt`, `exists_internal_subset_of_ae_subset`,
   `reindexLoeb`)**: pushforward probability measure from `LoebProduct.loebFullMeasure`,
   symmetric-difference and inner approximation of `loebSub`-measurable sets by internal sets, and
   coordinate reindexing along finite embeddings.

## Main definitions

* `PaperLib.UniformHypergraphon.freeUltrafilter`, `PaperLib.UniformHypergraphon.ultraLim`: fixed
  non-principal ultrafilter on `ℕ` extending `Filter.cofinite` and ultralimit of a real sequence.
* `PaperLib.UniformHypergraphon.LoebSpace`, `PaperLib.UniformHypergraphon.LoebSpace.coord`:
  `k`-tuples in the finite ultraproduct of `Fin (n m)` along `freeUltrafilter` and coordinate
  accessors.
* `PaperLib.UniformHypergraphon.internalSet`, `PaperLib.UniformHypergraphon.internalAlgebra`,
  `PaperLib.UniformHypergraphon.liftFinset`: internal subsets supported on `S : Finset (Fin k)` and
  finite-level coordinate lifting.
* `PaperLib.UniformHypergraphon.loebSub`, `PaperLib.UniformHypergraphon.loebLower`,
  `PaperLib.UniformHypergraphon.loebMeasure`: coordinate sub-σ-algebras and Loeb probability
  measure.
* `PaperLib.UniformHypergraphon.reindexLoeb`: pullback of Loeb tuples along `Fin s → Fin N`.

## Main results

* `PaperLib.UniformHypergraphon.freeUltrafilter_le_atTop`,
  `PaperLib.UniformHypergraphon.eventually_ge_freeUltrafilter`,
  `PaperLib.UniformHypergraphon.tendsto_ultraLim_of_bdd`,
  `PaperLib.UniformHypergraphon.ultraLim_const`, `PaperLib.UniformHypergraphon.ultraLim_congr`,
  `PaperLib.UniformHypergraphon.ultraLim_le_of_eventually_le`,
  `PaperLib.UniformHypergraphon.ultraLim_sum`, `PaperLib.UniformHypergraphon.ultraLim_const_mul`,
  `PaperLib.UniformHypergraphon.ultraLim_eq_of_tendsto_atTop`
* `PaperLib.UniformHypergraphon.internalSet_def`,
  `PaperLib.UniformHypergraphon.mem_internalSet_iff`,
  `PaperLib.UniformHypergraphon.mem_internalAlgebra_iff`,
  `PaperLib.UniformHypergraphon.internalSet_lift`,
  `PaperLib.UniformHypergraphon.biInter_internalSet_eq_sub`,
  `PaperLib.UniformHypergraphon.internalSet_subset_iff`,
  `PaperLib.UniformHypergraphon.internalSet_eq_iff`,
  `PaperLib.UniformHypergraphon.internalSet_eq_empty_iff`,
  `PaperLib.UniformHypergraphon.density_mem_Icc`
* `PaperLib.UniformHypergraphon.loebMeasure_internalSet`,
  `PaperLib.UniformHypergraphon.loebMeasure_real_internalSet`,
  `PaperLib.UniformHypergraphon.exists_internal_symmDiff_lt`,
  `PaperLib.UniformHypergraphon.exists_internal_subset_of_ae_subset`
* `PaperLib.UniformHypergraphon.reindexLoeb_refl`,
  `PaperLib.UniformHypergraphon.reindexLoeb_comp`,
  `PaperLib.UniformHypergraphon.reindexLoeb_preimage_internalSet`,
  `PaperLib.UniformHypergraphon.loebSub_univ`,
  `PaperLib.UniformHypergraphon.instMeasurableSpaceLoebSpace_eq_generateFrom`

## References

* P. A. Loeb, *Conversion from nonstandard to standard measure spaces and applications in
  probability theory*, Trans. Amer. Math. Soc. **211** (1975), 113–122,
  `doi:10.1090/s0002-9947-1975-0390154-8`.
* G. Elek and B. Szegedy, *A measure-theoretic approach to the theory of dense hypergraphs*,
  Adv. Math. **231** (2012), no. 3–4, 1731–1772, `doi:10.1016/j.aim.2012.06.022`.
* R. Goldblatt, *Lectures on the Hyperreals*, Graduate Texts in Mathematics **188**, Springer,
  1998, `doi:10.1007/978-1-4612-0615-6`.
* M. Di Nasso, I. Goldbring, and M. Lupini, *Nonstandard Methods in Ramsey Theory and
  Combinatorial Number Theory*, Springer, 2019, `doi:10.1007/978-3-030-17956-4`.
* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).

## Tags

Loeb measure, ultraproduct, internal set, hypergraphon, regularity
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace PaperLib.UniformHypergraphon

/-! ### Non-principal ultrafilter and ultralimits -/

section UltrafilterLim

/-- A fixed non-principal ultrafilter on `ℕ` extending the cofinite filter. -/
@[expose]
def freeUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of (Filter.cofinite : Filter ℕ)

/-- `freeUltrafilter` refines `Filter.cofinite`. -/
theorem freeUltrafilter_le_cofinite :
    (freeUltrafilter : Filter ℕ) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

/-- `freeUltrafilter` refines `Filter.atTop`. -/
theorem freeUltrafilter_le_atTop :
    (freeUltrafilter : Filter ℕ) ≤ Filter.atTop := by
  refine freeUltrafilter_le_cofinite.trans ?_
  intro s hs
  rcases Filter.mem_atTop_sets.mp hs with ⟨N, hN⟩
  refine (Set.finite_lt_nat N).subset fun m hm ↦ ?_
  by_contra hlt
  exact hm (hN m (not_lt.mp hlt))

/-- Every tail `{m | N ≤ m}` belongs to `freeUltrafilter`. -/
theorem eventually_ge_freeUltrafilter (N : ℕ) :
    ∀ᶠ m in (freeUltrafilter : Filter ℕ), N ≤ m :=
  freeUltrafilter_le_atTop (Filter.eventually_ge_atTop N)

/-- The ultralimit of a real sequence along `freeUltrafilter`. -/
@[expose]
def ultraLim (a : ℕ → ℝ) : ℝ :=
  LoebProduct.ultralimIcc freeUltrafilter a

/-- Any real sequence bounded in `[c, d]` along `freeUltrafilter` converges to its `ultraLim`. -/
theorem tendsto_ultraLim_of_bdd {a : ℕ → ℝ} {c d : ℝ}
    (hbdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ), a m ∈ Set.Icc c d) :
    Tendsto a (freeUltrafilter : Filter ℕ) (𝓝 (ultraLim a)) ∧ ultraLim a ∈ Set.Icc c d := by
  have hmem : Set.Icc c d ∈ (freeUltrafilter.map a : Filter ℝ) := hbdd
  rcases isCompact_Icc.ultrafilter_le_nhds (freeUltrafilter.map a) (le_principal_iff.mpr hmem) with
    ⟨L, hLmem, hLtend⟩
  have htend : Tendsto a (freeUltrafilter : Filter ℕ) (𝓝 L) := hLtend
  have heq : ultraLim a = L := htend.limUnder_eq
  rw [heq]
  exact ⟨htend, hLmem⟩

/-- `ultraLim` of a constant sequence. -/
@[simp]
theorem ultraLim_const (c : ℝ) : ultraLim (fun _ ↦ c) = c :=
  tendsto_const_nhds.limUnder_eq

/-- `ultraLim` agrees on sequences equal along `freeUltrafilter`. -/
theorem ultraLim_congr {a b : ℕ → ℝ}
    (hab : ∀ᶠ m in (freeUltrafilter : Filter ℕ), a m = b m) :
    ultraLim a = ultraLim b := by
  have ha : ultraLim a = Filter.limUnder (freeUltrafilter : Filter ℕ) a := rfl
  have hb : ultraLim b = Filter.limUnder (freeUltrafilter : Filter ℕ) b := rfl
  rw [ha, hb]
  dsimp only [limUnder]
  rw [Filter.map_congr hab]

/-- `ultraLim` is monotone on bounded sequences. -/
theorem ultraLim_le_of_eventually_le {a b : ℕ → ℝ} {c d : ℝ}
    (ha : ∀ᶠ m in (freeUltrafilter : Filter ℕ), a m ∈ Set.Icc c d)
    (hb : ∀ᶠ m in (freeUltrafilter : Filter ℕ), b m ∈ Set.Icc c d)
    (hle : ∀ᶠ m in (freeUltrafilter : Filter ℕ), a m ≤ b m) :
    ultraLim a ≤ ultraLim b :=
  le_of_tendsto_of_tendsto (tendsto_ultraLim_of_bdd ha).1 (tendsto_ultraLim_of_bdd hb).1 hle

/-- `ultraLim` preserves finite sums of bounded sequences. -/
theorem ultraLim_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {c d : ℝ}
    (hf : ∀ i ∈ s, ∀ᶠ m in (freeUltrafilter : Filter ℕ), f i m ∈ Set.Icc c d) :
    ultraLim (fun m ↦ ∑ i ∈ s, f i m) = ∑ i ∈ s, ultraLim (f i) := by
  classical
  have ht : Tendsto (fun m ↦ ∑ i ∈ s, f i m) (freeUltrafilter : Filter ℕ)
      (𝓝 (∑ i ∈ s, ultraLim (f i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (tendsto_ultraLim_of_bdd (hf a (Finset.mem_insert_self a t))).1.add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  exact ht.limUnder_eq

/-- `ultraLim` preserves scalar multiplication on bounded sequences. -/
theorem ultraLim_const_mul {a : ℕ → ℝ} {c d : ℝ} (r : ℝ)
    (ha : ∀ᶠ m in (freeUltrafilter : Filter ℕ), a m ∈ Set.Icc c d) :
    ultraLim (fun m ↦ r * a m) = r * ultraLim a :=
  ((tendsto_ultraLim_of_bdd ha).1.const_mul r).limUnder_eq

/-- `ultraLim` of a sequence converging along `atTop` equals its limit. -/
theorem ultraLim_eq_of_tendsto_atTop {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto a atTop (𝓝 L)) : ultraLim a = L :=
  (h.mono_left freeUltrafilter_le_atTop).limUnder_eq

end UltrafilterLim

/-! ### Ultraproduct tuple spaces, internal sets, and finite lifting -/

section InternalSets

/-- Space of `k`-tuples in the finite ultraproduct of `Fin (n m)` along `freeUltrafilter`,
backed by `LoebProduct.FullSpace`. -/
@[ext]
structure LoebSpace (n : ℕ → ℕ) (k : ℕ) : Type where
  /-- Underlying element of the full ultraproduct product space. -/
  toFull : LoebProduct.FullSpace (fun m (_ : Fin k) ↦ Fin (n m)) freeUltrafilter

/-- Stage-`m`, coordinate-`i` value of an element of `LoebSpace n k`. -/
@[expose]
def LoebSpace.coord {n : ℕ → ℕ} {k : ℕ} (x : LoebSpace n k) (m : ℕ) (i : Fin k) : Fin (n m) :=
  x.toFull.atStage m ⟨i, Finset.mem_univ i⟩

private def mkTuple {n : ℕ → ℕ} {k : ℕ} (y : ∀ m, Fin k → Fin (n m)) : LoebSpace n k :=
  ⟨⟨fun m i ↦ y m i.val⟩⟩

/-- Internal subset of `LoebSpace n k` cut out by finite sets `C m ⊆ (S → Fin (n m))`. -/
@[expose]
def internalSet {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) : Set (LoebSpace n k) :=
  {x | ∀ᶠ m in (freeUltrafilter : Filter ℕ), (fun i : S ↦ x.coord m i.val) ∈ C m}

/-- Definitional unfolding of `internalSet`. -/
theorem internalSet_def {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C =
      {x | ∀ᶠ m in (freeUltrafilter : Filter ℕ), (fun i : S ↦ x.coord m i.val) ∈ C m} :=
  rfl

/-- Membership characterization for `internalSet`. -/
theorem mem_internalSet_iff {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) (x : LoebSpace n k) :
    x ∈ internalSet S C ↔
      ∀ᶠ m in (freeUltrafilter : Filter ℕ), (fun i : S ↦ x.coord m i.val) ∈ C m :=
  Iff.rfl

/-- The algebra of internal sets supported on coordinates `S : Finset (Fin k)`. -/
@[expose]
def internalAlgebra (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) : Set (Set (LoebSpace n k)) :=
  {E | ∃ C : ∀ m, Finset (S → Fin (n m)), E = internalSet S C}

/-- Membership characterization for `internalAlgebra`. -/
theorem mem_internalAlgebra_iff {n : ℕ → ℕ} {k : ℕ} {S : Finset (Fin k)}
    {E : Set (LoebSpace n k)} :
    E ∈ internalAlgebra n k S ↔ ∃ C : ∀ m, Finset (S → Fin (n m)), E = internalSet S C :=
  Iff.rfl

/-- Lift a finite set of `S`-tuples to a finite set of `T`-tuples for `S ⊆ T`. -/
@[expose]
def liftFinset {k N : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T)
    (A : Finset (S → Fin N)) : Finset (T → Fin N) :=
  Finset.univ.filter fun g : T → Fin N ↦ (fun i : S ↦ g ⟨i.val, hST i.property⟩) ∈ A

/-- Membership characterization for `liftFinset`. -/
@[simp]
theorem mem_liftFinset {k N : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T)
    (A : Finset (S → Fin N)) (u : T → Fin N) :
    u ∈ liftFinset hST A ↔ (fun i : S ↦ u ⟨i.val, hST i.property⟩) ∈ A := by
  simp [liftFinset]

/-- Cardinality of a lifted finite set of tuples. -/
theorem card_liftFinset {k N : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T)
    (A : Finset (S → Fin N)) :
    #(liftFinset hST A) = #A * N ^ (#T - #S) := by
  let e : (T → Fin N) ≃ ({i : T // i.val ∈ S} → Fin N) × ({i : T // i.val ∉ S} → Fin N) :=
    Equiv.piEquivPiSubtypeProd (fun i : T ↦ i.val ∈ S) (fun _ ↦ Fin N)
  let e₁ : S ≃ {i : T // i.val ∈ S} :=
    { toFun := fun i ↦ ⟨⟨i.val, hST i.property⟩, i.property⟩
      invFun := fun i ↦ ⟨i.val.val, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : (T \ S : Finset (Fin k)) ≃ {i : T // i.val ∉ S} :=
    { toFun := fun i ↦ ⟨⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩,
        (Finset.mem_sdiff.mp i.property).2⟩
      invFun := fun i ↦ ⟨i.val.val, Finset.mem_sdiff.mpr ⟨i.val.property, i.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eFull : (T → Fin N) ≃ (S → Fin N) × ((T \ S : Finset (Fin k)) → Fin N) :=
    e.trans (Equiv.prodCongr (Equiv.arrowCongr e₁.symm (Equiv.refl _))
      (Equiv.arrowCongr e₂.symm (Equiv.refl _)))
  have hbij : #(liftFinset hST A) =
      #(A ×ˢ (Finset.univ : Finset ((T \ S : Finset (Fin k)) → Fin N))) := by
    refine Finset.card_bij (fun g _ ↦ eFull g) ?_ ?_ ?_
    · intro g hg
      have hg' : (fun i : S ↦ g ⟨i.val, hST i.property⟩) ∈ A := (Finset.mem_filter.mp hg).2
      exact Finset.mem_product.mpr ⟨hg', Finset.mem_univ _⟩
    · intro g₁ _ g₂ _ h
      exact eFull.injective h
    · intro p hp
      refine ⟨eFull.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eFull.apply_symm_apply p⟩
      have hp1 : p.1 ∈ A := (Finset.mem_product.mp hp).1
      have hfst : (fun i : S ↦ eFull.symm p ⟨i.val, hST i.property⟩) = p.1 :=
        congrArg Prod.fst (eFull.apply_symm_apply p)
      rwa [hfst]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Finset.card_sdiff_of_subset hST]

/-- Normalized density is invariant under lifting `S ⊆ T`. -/
theorem density_liftFinset {k N : ℕ} (hN : 0 < N) {S T : Finset (Fin k)} (hST : S ⊆ T)
    (A : Finset (S → Fin N)) :
    (#(liftFinset hST A) : ℝ) / (N : ℝ) ^ #T = (#A : ℝ) / (N : ℝ) ^ #S := by
  rw [card_liftFinset hST A]
  have hle : #S ≤ #T := Finset.card_le_card hST
  have hsplit : (N : ℝ) ^ #T = (N : ℝ) ^ #S * (N : ℝ) ^ (#T - #S) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hpos : (0 : ℝ) < (N : ℝ) ^ (#T - #S) := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, hsplit, mul_div_mul_right _ _ hpos.ne']

/-- Lifting coordinates does not change the associated `internalSet`. -/
theorem internalSet_lift {n : ℕ → ℕ} {k : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T)
    (C : ∀ m, Finset (S → Fin (n m))) :
    internalSet T (fun m ↦ liftFinset hST (C m)) = internalSet S C := by
  ext x
  simp only [internalSet, Set.mem_ofPred_eq, liftFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- `internalAlgebra` is monotone in `S : Finset (Fin k)`. -/
theorem internalAlgebra_mono {n : ℕ → ℕ} {k : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T) :
    internalAlgebra n k S ⊆ internalAlgebra n k T := by
  rintro E ⟨C, rfl⟩
  exact ⟨fun m ↦ liftFinset hST (C m), (internalSet_lift hST C).symm⟩

@[simp]
theorem internalSet_empty {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k)) :
    internalSet (n := n) S (fun _ ↦ ∅) = ∅ := by
  ext x
  simp only [internalSet, Set.mem_ofPred_eq, Finset.notMem_empty,
    Filter.eventually_false_iff_eq_bot, Set.mem_empty_iff_false, iff_false]
  exact Filter.NeBot.ne inferInstance

@[simp]
theorem internalSet_univ {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k)) :
    internalSet (n := n) S (fun _ ↦ Finset.univ) = Set.univ := by
  ext x
  simp [internalSet]

@[simp]
theorem internalSet_inter {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C₁ C₂ : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C₁ ∩ internalSet S C₂ = internalSet S (fun m ↦ C₁ m ∩ C₂ m) := by
  ext x
  simp only [Set.mem_inter_iff, internalSet, Set.mem_ofPred_eq, Finset.mem_inter,
    Filter.eventually_and]

@[simp]
theorem internalSet_union {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C₁ C₂ : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C₁ ∪ internalSet S C₂ = internalSet S (fun m ↦ C₁ m ∪ C₂ m) := by
  ext x
  simp only [Set.mem_union, internalSet, Set.mem_ofPred_eq, Finset.mem_union,
    Ultrafilter.eventually_or]

@[simp]
theorem internalSet_compl {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) :
    (internalSet S C)ᶜ = internalSet S (fun m ↦ (C m)ᶜ) := by
  ext x
  simp only [Set.mem_compl_iff, internalSet, Set.mem_ofPred_eq, Finset.mem_compl,
    Ultrafilter.eventually_not]

@[simp]
theorem internalSet_sdiff {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C₁ C₂ : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C₁ \ internalSet S C₂ = internalSet S (fun m ↦ C₁ m \ C₂ m) := by
  ext x
  simp only [Set.mem_sdiff, internalSet, Set.mem_ofPred_eq, Finset.mem_sdiff,
    Filter.eventually_and, Ultrafilter.eventually_not]

/-- Finite union of internal sets on `S`. -/
theorem internalSet_biUnion {ι : Type*} {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (I : Finset ι) (C : ι → ∀ m, Finset (S → Fin (n m))) :
    (⋃ i ∈ I, internalSet S (C i)) = internalSet S (fun m ↦ I.biUnion fun i ↦ C i m) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s _ha ih =>
    rw [Finset.set_biUnion_insert, ih, internalSet_union]
    congr 1; ext m; simp [Finset.biUnion_insert]

/-- Finite intersection of internal sets on `S`. -/
theorem internalSet_biInter {ι : Type*} {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (I : Finset ι) (C : ι → ∀ m, Finset (S → Fin (n m))) :
    (⋂ i ∈ I, internalSet S (C i)) =
      internalSet S (fun m ↦ Finset.univ.filter fun u ↦ ∀ i ∈ I, u ∈ C i m) := by
  ext x
  simp only [Set.mem_iInter, internalSet, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, Filter.eventually_all_finset]

/-- Finite intersection of internal sets supported on subsets `T i ⊆ S` as an internal set on
`S`. -/
theorem biInter_internalSet_eq_sub {ι : Type*} {n : ℕ → ℕ} {k : ℕ}
    (I : Finset ι) (S : Finset (Fin k)) (T : ι → Finset (Fin k)) (hTS : ∀ i ∈ I, T i ⊆ S)
    (C : ∀ i, ∀ m, Finset (T i → Fin (n m))) :
    ∃ D : ∀ m, Finset (S → Fin (n m)),
      (⋂ i ∈ I, internalSet (T i) (C i)) = internalSet S D ∧
      ∀ m (u : S → Fin (n m)),
        u ∈ D m ↔ ∀ i (hi : i ∈ I), (fun j : T i ↦ u ⟨j.val, hTS i hi j.property⟩) ∈ C i m := by
  classical
  let D : ∀ m, Finset (S → Fin (n m)) := fun m ↦
    Finset.univ.filter fun u ↦ ∀ i (hi : i ∈ I),
        (fun j : T i ↦ u ⟨j.val, hTS i hi j.property⟩) ∈ C i m
  refine ⟨D, ?_, fun m u ↦ by simp [D]⟩
  have hEq : (⋂ i ∈ I, internalSet (T i) (C i)) =
      ⋂ i ∈ I, internalSet S (fun m ↦ if h : i ∈ I then liftFinset (hTS i h) (C i m) else ∅) := by
    refine Set.iInter₂_congr fun i hi ↦ ?_
    simp only [hi, ↓reduceDIte]
    exact (internalSet_lift (hTS i hi) (C i)).symm
  rw [hEq, internalSet_biInter]
  congr 1
  ext m u
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    have := h i hi
    simpa only [hi, ↓reduceDIte, mem_liftFinset] using this
  · intro h i hi
    simpa only [hi, ↓reduceDIte, mem_liftFinset] using h i hi

/-- Inclusion of internal sets is equivalent to `freeUltrafilter`-eventual inclusion. -/
theorem internalSet_subset_iff {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (S : Finset (Fin k))
    (C₁ C₂ : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C₁ ⊆ internalSet S C₂ ↔
      ∀ᶠ m in (freeUltrafilter : Filter ℕ), C₁ m ⊆ C₂ m := by
  constructor
  · intro hsub
    by_contra hnot
    have hev : ∀ᶠ m in (freeUltrafilter : Filter ℕ), ¬ (C₁ m ⊆ C₂ m) :=
      Ultrafilter.eventually_not.mpr hnot
    have hex : ∀ m, ¬ (C₁ m ⊆ C₂ m) → ∃ u : S → Fin (n m), u ∈ C₁ m ∧ u ∉ C₂ m := fun m hm ↦ by
      rw [Finset.subset_iff] at hm
      push Not at hm
      exact hm
    let y : ∀ m, Fin k → Fin (n m) := fun m i ↦
      if h : ¬ (C₁ m ⊆ C₂ m) then
        if hi : i ∈ S then (Classical.choose (hex m h)) ⟨i, hi⟩ else ⟨0, hn m⟩
      else ⟨0, hn m⟩
    have h1 : mkTuple y ∈ internalSet S C₁ := by
      rw [mem_internalSet_iff]
      filter_upwards [hev] with m hm
      have hfun : (fun i : S ↦ (mkTuple y).coord m i.val) = Classical.choose (hex m hm) :=
        funext fun i ↦ by simp [mkTuple, LoebSpace.coord, y, hm, i.property]
      rw [hfun]
      exact (Classical.choose_spec (hex m hm)).1
    have h2 : mkTuple y ∉ internalSet S C₂ := by
      rw [mem_internalSet_iff, ← Ultrafilter.eventually_not]
      filter_upwards [hev] with m hm
      have hfun : (fun i : S ↦ (mkTuple y).coord m i.val) = Classical.choose (hex m hm) :=
        funext fun i ↦ by simp [mkTuple, LoebSpace.coord, y, hm, i.property]
      rw [hfun]
      exact (Classical.choose_spec (hex m hm)).2
    exact h2 (hsub h1)
  · intro h x hx
    filter_upwards [h, hx] with m hm hxm
    exact hm hxm

/-- Equality of internal sets is equivalent to `freeUltrafilter`-eventual equality. -/
theorem internalSet_eq_iff {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (S : Finset (Fin k))
    (C₁ C₂ : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C₁ = internalSet S C₂ ↔
      ∀ᶠ m in (freeUltrafilter : Filter ℕ), C₁ m = C₂ m := by
  rw [Set.Subset.antisymm_iff, internalSet_subset_iff hn, internalSet_subset_iff hn,
    ← Filter.eventually_and]
  exact Filter.eventually_congr (Eventually.of_forall fun m ↦ Finset.Subset.antisymm_iff.symm)

/-- Emptiness of an internal set is equivalent to `freeUltrafilter`-eventual emptiness. -/
theorem internalSet_eq_empty_iff {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) :
    internalSet S C = ∅ ↔ ∀ᶠ m in (freeUltrafilter : Filter ℕ), C m = ∅ := by
  simpa only [internalSet_empty] using internalSet_eq_iff hn S C (fun _ ↦ ∅)

/-- `internalAlgebra n k S` is a π-system. -/
theorem isPiSystem_internalAlgebra (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    IsPiSystem (internalAlgebra n k S) := by
  rintro _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩ _
  exact ⟨fun m ↦ C₁ m ∩ C₂ m, internalSet_inter S C₁ C₂⟩

/-- Normalized density of a finite set of `S`-tuples lies in `[0, 1]`. -/
theorem density_mem_Icc {k N : ℕ} (hN : 0 < N) (S : Finset (Fin k))
    (A : Finset (S → Fin N)) :
    (#A : ℝ) / (N : ℝ) ^ #S ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ #S := by positivity
  constructor
  · positivity
  · rw [div_le_one hpos]
    have hcard : #A ≤ Fintype.card (S → Fin N) := Finset.card_le_univ A
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
    exact_mod_cast hcard

end InternalSets

/-! ### Loeb sub-σ-algebras, probability measure, approximation, and reindexing -/

section LoebMeasureAndReindex

/-- The ambient Loeb σ-algebra on `LoebSpace n k`, generated by all internal sets. -/
instance instMeasurableSpaceLoebSpace (n : ℕ → ℕ) (k : ℕ) :
    MeasurableSpace (LoebSpace n k) :=
  MeasurableSpace.generateFrom (internalAlgebra n k Finset.univ)

/-- The Loeb sub-σ-algebra generated by internal sets supported on `S : Finset (Fin k)`. -/
@[expose, instance_reducible]
def loebSub (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) : MeasurableSpace (LoebSpace n k) :=
  MeasurableSpace.generateFrom (internalAlgebra n k S)

/-- Definitional equation for `loebSub`. -/
theorem loebSub_eq (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    loebSub n k S = MeasurableSpace.generateFrom (internalAlgebra n k S) :=
  rfl

/-- `loebSub n k S` is monotone in `S : Finset (Fin k)`. -/
theorem loebSub_mono {n : ℕ → ℕ} {k : ℕ} {S T : Finset (Fin k)} (hST : S ⊆ T) :
    loebSub n k S ≤ loebSub n k T :=
  MeasurableSpace.generateFrom_mono (internalAlgebra_mono hST)

/-- Every `loebSub n k S` is coarser than the ambient Loeb σ-algebra. -/
theorem loebSub_le (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    loebSub n k S ≤ (inferInstance : MeasurableSpace (LoebSpace n k)) :=
  loebSub_mono (Finset.subset_univ S)

/-- `loebSub n k Finset.univ` coincides with the ambient Loeb σ-algebra on `LoebSpace n k`. -/
@[simp]
theorem loebSub_univ (n : ℕ → ℕ) (k : ℕ) :
    loebSub n k Finset.univ = (inferInstance : MeasurableSpace (LoebSpace n k)) :=
  rfl

/-- Every internal set supported on `S` is `loebSub n k S`-measurable. -/
theorem measurableSet_loebSub_internalSet {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) :
    MeasurableSet[loebSub n k S] (internalSet S C) :=
  MeasurableSpace.measurableSet_generateFrom ⟨C, rfl⟩

/-- The lower-order Loeb σ-algebra `ℬ_S = ⨆_{T ⊂ S} loebSub n k T`. -/
@[expose, instance_reducible]
def loebLower (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) : MeasurableSpace (LoebSpace n k) :=
  ⨆ T ∈ S.powerset.erase S, loebSub n k T

/-- Characterization of `loebLower` as a supremum over strict subsets `S.ssubsets`. -/
theorem loebLower_eq (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    loebLower n k S = ⨆ T ∈ S.ssubsets, loebSub n k T := by
  have hEq : S.powerset.erase S = S.ssubsets := by
    ext T
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_ssubsets,
      Finset.ssubset_iff_subset_ne, and_comm]
  change (⨆ T ∈ S.powerset.erase S, loebSub n k T) = _
  rw [hEq]

/-- For any strict subset `T ⊂ S`, `loebSub n k T ≤ loebLower n k S`. -/
theorem loebSub_le_loebLower {n : ℕ → ℕ} {k : ℕ} {S T : Finset (Fin k)} (hTS : T ⊂ S) :
    loebSub n k T ≤ loebLower n k S := by
  refine le_iSup₂_of_le T ?_ le_rfl
  exact Finset.mem_erase.mpr ⟨hTS.ne, Finset.mem_powerset.mpr hTS.subset⟩

/-- `loebLower n k S` is coarser than `loebSub n k S`. -/
theorem loebLower_le_loebSub (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    loebLower n k S ≤ loebSub n k S := by
  refine iSup₂_le fun T hT ↦ ?_
  exact loebSub_mono (Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2)

/-- `loebLower n k S` is coarser than the ambient Loeb σ-algebra. -/
theorem loebLower_le (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    loebLower n k S ≤ (inferInstance : MeasurableSpace (LoebSpace n k)) :=
  (loebLower_le_loebSub n k S).trans (loebSub_le n k S)

private lemma measurable_mkLoeb (n : ℕ → ℕ) (hn : ∀ m, 0 < n m) (k : ℕ) :
    @Measurable (LoebProduct.FullSpace (fun m (_ : Fin k) ↦ Fin (n m)) freeUltrafilter)
      (LoebSpace n k)
      (@LoebProduct.instMeasurableSpaceSpace k (fun m _ ↦ Fin (n m)) inferInstance
        (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter Finset.univ)
      (instMeasurableSpaceLoebSpace n k) LoebSpace.mk := by
  refine @measurable_generateFrom _ _
    (@LoebProduct.instMeasurableSpaceSpace k (fun m _ ↦ Fin (n m)) inferInstance
      (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter Finset.univ) _ _ ?_
  rintro _ ⟨C, rfl⟩
  have hpre : LoebSpace.mk ⁻¹' internalSet (n := n) Finset.univ C =
      LoebProduct.intSet (fun m (_ : Fin k) ↦ Fin (n m)) freeUltrafilter Finset.univ
        (fun m ↦ (C m : Set (↥(Finset.univ : Finset (Fin k)) → Fin (n m)))) := rfl
  rw [hpre]
  exact @LoebProduct.measurableSet_of_isInternal k (fun m _ ↦ Fin (n m)) inferInstance
    (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter Finset.univ _
    (LoebProduct.isInternal_intSet _ _ _ _)

/-- The Loeb probability measure on `LoebSpace n k`, pushed forward from
`LoebProduct.loebFullMeasure`. -/
def loebMeasure (n : ℕ → ℕ) (hn : ∀ m, 0 < n m) (k : ℕ) : Measure (LoebSpace n k) :=
  @Measure.map _ _
    (@LoebProduct.instMeasurableSpaceSpace k (fun m _ ↦ Fin (n m)) inferInstance
      (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter Finset.univ)
    (instMeasurableSpaceLoebSpace n k) LoebSpace.mk
    (@LoebProduct.loebFullMeasure k (fun m (_ : Fin k) ↦ Fin (n m)) inferInstance
      (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter freeUltrafilter_le_atTop)

/-- `loebMeasure n hn k` is a probability measure. -/
instance isProbabilityMeasure_loebMeasure (n : ℕ → ℕ) (hn : ∀ m, 0 < n m) (k : ℕ) :
    IsProbabilityMeasure (loebMeasure n hn k) := by
  let : ∀ m (_ : Fin k), Nonempty (Fin (n m)) := fun m _ ↦ ⟨⟨0, hn m⟩⟩
  refine ⟨?_⟩
  rw [loebMeasure, Measure.map_apply (measurable_mkLoeb n hn k) MeasurableSet.univ,
    Set.preimage_univ]
  exact @measure_univ _
    (@LoebProduct.instMeasurableSpaceSpace k (fun m _ ↦ Fin (n m)) inferInstance
      (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter Finset.univ)
    (@LoebProduct.loebFullMeasure k (fun m (_ : Fin k) ↦ Fin (n m)) inferInstance
      (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter freeUltrafilter_le_atTop)
    (@LoebProduct.instIsProbabilityMeasureLoeb k (fun m (_ : Fin k) ↦ Fin (n m)) inferInstance
      (fun m _ ↦ ⟨⟨0, hn m⟩⟩) freeUltrafilter freeUltrafilter_le_atTop Finset.univ)

/-- The Loeb measure of an internal set `internalSet S C` equals its ultralimit density. -/
theorem loebMeasure_internalSet {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (C : ∀ m, Finset (S → Fin (n m))) :
    loebMeasure n hn k (internalSet S C) =
      ENNReal.ofReal (ultraLim fun m ↦ (#(C m) : ℝ) / (n m : ℝ) ^ #S) := by
  let : ∀ m (_ : Fin k), Nonempty (Fin (n m)) := fun m _ ↦ ⟨⟨0, hn m⟩⟩
  let V : ℕ → Fin k → Type := fun m _ ↦ Fin (n m)
  let D : ∀ m, Finset (↥(Finset.univ : Finset (Fin k)) → Fin (n m)) :=
    fun m ↦ liftFinset (Finset.subset_univ S) (C m)
  have hmeas : MeasurableSet (internalSet Finset.univ D) :=
    loebSub_le n k Finset.univ _ (measurableSet_loebSub_internalSet Finset.univ D)
  have hpre : LoebSpace.mk ⁻¹' internalSet (n := n) Finset.univ D =
      LoebProduct.intSet V freeUltrafilter Finset.univ (fun m ↦ (D m : Set _)) := rfl
  rw [← internalSet_lift (Finset.subset_univ S) C, loebMeasure,
    Measure.map_apply (measurable_mkLoeb n hn k) hmeas, hpre]
  rw [@LoebProduct.loebMeasure_intSet k V inferInstance (fun m _ ↦ ⟨⟨0, hn m⟩⟩)
    freeUltrafilter freeUltrafilter_le_atTop Finset.univ]
  congr 1
  change ultraLim (fun m ↦ LoebProduct.finProb V Finset.univ m (D m : Set _)) = _
  refine ultraLim_congr (Eventually.of_forall fun m ↦ ?_)
  have hcardU : Fintype.card (LoebProduct.Coord V Finset.univ m) =
      (n m) ^ #(Finset.univ : Finset (Fin k)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [LoebProduct.finProb_eq_div, Set.ncard_coe_finset, hcardU, Nat.cast_pow]
  exact density_liftFinset (hn m) (Finset.subset_univ S) (C m)

/-- Real-valued Loeb measure of an internal set `internalSet S C`. -/
theorem loebMeasure_real_internalSet {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (C : ∀ m, Finset (S → Fin (n m))) :
    (loebMeasure n hn k).real (internalSet S C) =
      ultraLim fun m ↦ (#(C m) : ℝ) / (n m : ℝ) ^ #S := by
  rw [Measure.real_def, loebMeasure_internalSet, ENNReal.toReal_ofReal]
  exact (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
    density_mem_Icc (hn m) S (C m))).2.1

private lemma isSetRing_internalAlgebra (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    IsSetRing (internalAlgebra n k S) where
  empty_mem := ⟨fun _ ↦ ∅, (internalSet_empty S).symm⟩
  union_mem := by
    rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩
    exact ⟨fun m ↦ C₁ m ∪ C₂ m, internalSet_union S C₁ C₂⟩
  sdiff_mem := by
    rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩
    exact ⟨fun m ↦ C₁ m \ C₂ m, internalSet_sdiff S C₁ C₂⟩

private lemma internalSet_saturation {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (C : ∀ m, Finset (S → Fin (n m)))
    (D : ℕ → ∀ m, Finset (S → Fin (n m)))
    (hcov : internalSet S C ⊆ ⋃ i : ℕ, internalSet S (D i)) :
    ∃ N : ℕ, internalSet S C ⊆ ⋃ i ∈ Finset.range N, internalSet S (D i) := by
  classical
  by_contra hnot
  push Not at hnot
  let B : ℕ → ∀ m, Finset (S → Fin (n m)) :=
    fun N m ↦ C m \ (Finset.range N).biUnion (fun i ↦ D i m)
  let A : ℕ → Set ℕ := fun N ↦ {m | N ≤ m ∧ (B N m).Nonempty}
  have hAmem : ∀ N, A N ∈ (freeUltrafilter : Filter ℕ) := fun N ↦ by
    have hdiff_ne : internalSet S (B N) ≠ ∅ := by
      intro hemp
      apply hnot N
      rw [internalSet_biUnion]
      intro x hx
      by_contra hxnot
      have hmem : x ∈ internalSet S (B N) := by
        rw [← internalSet_sdiff]
        exact ⟨hx, hxnot⟩
      rw [hemp] at hmem
      exact hmem
    have hev_ne : ∀ᶠ m in (freeUltrafilter : Filter ℕ), (B N m).Nonempty := by
      have hne' : ¬ ∀ᶠ m in (freeUltrafilter : Filter ℕ), B N m = ∅ :=
        fun h ↦ hdiff_ne ((internalSet_eq_empty_iff hn S (B N)).mpr h)
      filter_upwards [Ultrafilter.eventually_not.mpr hne'] with m hm
      exact Finset.ne_empty_iff_nonempty.mp hm
    exact Filter.inter_mem (eventually_ge_freeUltrafilter N) hev_ne
  have hA_anti : ∀ {N₁ N₂}, N₁ ≤ N₂ → A N₂ ⊆ A N₁ := fun {N₁ N₂} hle m ⟨hm1, hm2⟩ ↦ by
    refine ⟨hle.trans hm1, hm2.mono ?_⟩
    exact Finset.sdiff_subset_sdiff Finset.Subset.rfl
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hle))
  let cand : ℕ → Finset ℕ := fun m ↦ (Finset.range (m + 1)).filter (fun N ↦ m ∈ A N)
  let Nmax : ℕ → ℕ := fun m ↦
    if h : m ∈ A 0 then
      (cand m).max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), h⟩⟩
    else 0
  have hNmax_mem : ∀ m, m ∈ A 0 → m ∈ A (Nmax m) := fun m hm0 ↦ by
    simp only [Nmax, hm0, ↓reduceDIte]
    have hmem := Finset.max'_mem (cand m)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), hm0⟩⟩
    exact (Finset.mem_filter.mp hmem).2
  have hNmax_ge : ∀ m N, m ∈ A N → N ≤ Nmax m := fun m N hmN ↦ by
    have hm0 : m ∈ A 0 := hA_anti (Nat.zero_le N) hmN
    simp only [Nmax, hm0, ↓reduceDIte]
    exact Finset.le_max' (cand m) N (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmN.1), hmN⟩)
  let y : ∀ m, Fin k → Fin (n m) := fun m j ↦
    if hm : m ∈ A 0 then
      if hj : j ∈ S then
        (Classical.choose (hNmax_mem m hm).2) ⟨j, hj⟩
      else ⟨0, hn m⟩
    else ⟨0, hn m⟩
  have hxC : mkTuple y ∈ internalSet S C := by
    rw [mem_internalSet_iff]
    filter_upwards [hAmem 0] with m hm0
    have hfun : (fun j : S ↦ (mkTuple y).coord m j.val) = Classical.choose (hNmax_mem m hm0).2 :=
      funext fun j ↦ by simp [mkTuple, LoebSpace.coord, y, hm0, j.property]
    rw [hfun]
    exact (Finset.mem_sdiff.mp (Classical.choose_spec (hNmax_mem m hm0).2)).1
  rcases Set.mem_iUnion.mp (hcov hxC) with ⟨i, hxi⟩
  have hnoti : mkTuple y ∉ internalSet S (D i) := by
    rw [mem_internalSet_iff, ← Ultrafilter.eventually_not]
    filter_upwards [hAmem (i + 1)] with m hmi1
    have hm0 : m ∈ A 0 := hA_anti (Nat.zero_le _) hmi1
    have hi_lt : i < Nmax m := Nat.lt_of_succ_le (hNmax_ge m (i + 1) hmi1)
    have hfun : (fun j : S ↦ (mkTuple y).coord m j.val) = Classical.choose (hNmax_mem m hm0).2 :=
      funext fun j ↦ by simp [mkTuple, LoebSpace.coord, y, hm0, j.property]
    rw [hfun]
    have hnotmem := (Finset.mem_sdiff.mp (Classical.choose_spec (hNmax_mem m hm0).2)).2
    intro hmem
    exact hnotmem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, hmem⟩)
  exact hnoti hxi

private def rawInternalDensity {n : ℕ → ℕ} {k : ℕ}
    (S : Finset (Fin k)) (E : Set (LoebSpace n k)) : ℝ :=
  @dite _ (E ∈ internalAlgebra n k S) (Classical.propDecidable _)
    (fun h ↦ ultraLim fun m ↦ (#(Classical.choose h m) : ℝ) / (n m : ℝ) ^ #S)
    (fun _ ↦ 0)

private lemma rawInternalDensity_internalSet {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (C : ∀ m, Finset (S → Fin (n m))) :
    rawInternalDensity S (internalSet S C) =
      ultraLim fun m ↦ (#(C m) : ℝ) / (n m : ℝ) ^ #S := by
  have hmem : internalSet S C ∈ internalAlgebra n k S := ⟨C, rfl⟩
  simp only [rawInternalDensity, hmem, ↓reduceDIte]
  have heq : ∀ᶠ m in (freeUltrafilter : Filter ℕ), Classical.choose hmem m = C m :=
    (internalSet_eq_iff hn S (Classical.choose hmem) C).mp (Classical.choose_spec hmem).symm
  refine ultraLim_congr ?_
  filter_upwards [heq] with m hm
  rw [hm]

private lemma rawInternalDensity_mem_Icc {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (E : Set (LoebSpace n k)) :
    rawInternalDensity S E ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : E ∈ internalAlgebra n k S
  · rcases h with ⟨C, rfl⟩
    rw [rawInternalDensity_internalSet hn S C]
    exact (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
      density_mem_Icc (hn m) S (C m))).2
  · simp only [rawInternalDensity, h, ↓reduceDIte]
    exact ⟨le_rfl, zero_le_one⟩

private def internalContent (n : ℕ → ℕ) (hn : ∀ m, 0 < n m) (k : ℕ)
    (S : Finset (Fin k)) : AddContent ℝ≥0∞ (internalAlgebra n k S) where
  toFun E := ENNReal.ofReal (rawInternalDensity S E)
  empty' := by
    rw [← internalSet_empty S, rawInternalDensity_internalSet hn]
    simp
  sUnion' I hI hdisj _ := by
    classical
    have hrep : ∀ u : I, ∃ C : ∀ m, Finset (S → Fin (n m)), u.val = internalSet S C :=
      fun u ↦ hI u.property
    choose C hC using hrep
    have hU : ⋃₀ (I : Set (Set (LoebSpace n k))) =
        internalSet S (fun m ↦ (Finset.univ : Finset I).biUnion fun u ↦ C u m) := by
      rw [← internalSet_biUnion]
      ext x
      constructor
      · rintro ⟨u, huI, hxu⟩
        refine Set.mem_biUnion (Finset.mem_univ (⟨u, huI⟩ : I)) ?_
        have heq := hC ⟨u, huI⟩
        dsimp only at heq
        rwa [← heq]
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨u, hu⟩
        rcases Set.mem_iUnion.mp hu with ⟨_, hxu⟩
        refine ⟨u.val, u.property, ?_⟩
        rwa [hC u]
    have hpw : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        (Set.univ : Set I).PairwiseDisjoint (fun u ↦ C u m) := by
      have hpair : ∀ p : I × I,
          ∀ᶠ m in (freeUltrafilter : Filter ℕ), p.1 ≠ p.2 → Disjoint (C p.1 m) (C p.2 m) := by
        intro ⟨u₁, u₂⟩
        by_cases hne : u₁ ≠ u₂
        · have hd : Disjoint u₁.val u₂.val :=
            hdisj u₁.property u₂.property (fun h ↦ hne (Subtype.ext h))
          have hinter : internalSet S (fun m ↦ C u₁ m ∩ C u₂ m) = ∅ := by
            rw [← internalSet_inter, ← hC u₁, ← hC u₂]
            exact Set.disjoint_iff_inter_eq_empty.mp hd
          have hev := (internalSet_eq_empty_iff hn S _).mp hinter
          filter_upwards [hev] with m hm _
          exact Finset.disjoint_iff_inter_eq_empty.mpr hm
        · exact Eventually.of_forall fun _ h ↦ (hne h).elim
      have hall := Filter.eventually_all.mpr hpair
      filter_upwards [hall] with m hm u₁ _ u₂ _ hne
      exact hm (u₁, u₂) hne
    have hsum_real : rawInternalDensity S (⋃₀ (I : Set (Set (LoebSpace n k)))) =
        ∑ u ∈ I, rawInternalDensity S u := by
      rw [hU, rawInternalDensity_internalSet hn]
      have hcongr : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
          (#((Finset.univ : Finset I).biUnion fun u ↦ C u m) : ℝ) / (n m : ℝ) ^ #S =
            ∑ u : I, (#(C u m) : ℝ) / (n m : ℝ) ^ #S := by
        filter_upwards [hpw] with m hm
        rw [Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ hm (Set.mem_univ u₁) (Set.mem_univ u₂) hne),
          Nat.cast_sum, Finset.sum_div]
      rw [ultraLim_congr hcongr, ultraLim_sum Finset.univ (fun u _ ↦
        Eventually.of_forall fun m ↦ density_mem_Icc (hn m) S (C u m))]
      rw [← Finset.sum_attach I (fun u ↦ rawInternalDensity S u)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hC u, rawInternalDensity_internalSet hn]
    rw [hsum_real, ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ (rawInternalDensity_mem_Icc hn S u).1)]

private lemma internalContent_isSigmaSubadditive (n : ℕ → ℕ) (hn : ∀ m, 0 < n m) (k : ℕ)
    (S : Finset (Fin k)) : (internalContent n hn k S).IsSigmaSubadditive := by
  intro f hf hfU
  rcases hfU with ⟨C, hC⟩
  choose D hD using hf
  have hcov : internalSet S C ⊆ ⋃ i : ℕ, internalSet S (D i) := by
    rw [← hC]
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, hD i ▸ hxi⟩
  obtain ⟨N, hN⟩ := internalSet_saturation hn S C D hcov
  have hring := isSetRing_internalAlgebra n k S
  have hsub : (⋃ i, f i) ⊆ ⋃ i ∈ Finset.range N, f i := by
    rw [hC]
    intro x hx
    rcases Set.mem_iUnion.mp (hN hx) with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hiN, hxi⟩
    exact Set.mem_biUnion hiN (hD i ▸ hxi)
  have hUnion_eq : (⋃ i, f i) = ⋃ i ∈ Finset.range N, f i :=
    Set.Subset.antisymm hsub (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
  rw [hUnion_eq]
  calc internalContent n hn k S (⋃ i ∈ Finset.range N, f i)
      ≤ ∑ i ∈ Finset.range N, internalContent n hn k S (f i) :=
        addContent_biUnion_le hring (fun i _ ↦ ⟨D i, hD i⟩)
    _ ≤ ∑' i, internalContent n hn k S (f i) := sum_le_tsum _

private lemma loebMeasure_eq_subOuterMeasure {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) {G : Set (LoebSpace n k)} (hG : MeasurableSet[loebSub n k S] G) :
    loebMeasure n hn k G =
      inducedOuterMeasure (fun x _ ↦ internalContent n hn k S x)
        (isSetRing_internalAlgebra n k S).empty_mem addContent_empty G := by
  let mS := internalContent n hn k S
  let hRing := isSetRing_internalAlgebra n k S
  let hSig := internalContent_isSigmaSubadditive n hn k S
  let μS : @Measure (LoebSpace n k) (loebSub n k S) :=
    AddContent.measure (mα := loebSub n k S) mS hRing.isSetSemiring le_rfl hSig
  have hagree : ∀ E ∈ internalAlgebra n k S,
      (loebMeasure n hn k).trim (loebSub_le n k S) E = μS E := by
    rintro E ⟨C, rfl⟩
    rw [trim_measurableSet_eq (loebSub_le n k S) (measurableSet_loebSub_internalSet S C),
      loebMeasure_internalSet]
    have hmem : internalSet S C ∈ internalAlgebra n k S := ⟨C, rfl⟩
    have hμS : μS (internalSet S C) = mS (internalSet S C) :=
      AddContent.measure_eq (mα := loebSub n k S) mS hRing.isSetSemiring rfl hSig hmem
    rw [hμS]
    change ENNReal.ofReal _ = ENNReal.ofReal (rawInternalDensity S (internalSet S C))
    rw [rawInternalDensity_internalSet hn]
  have huniv : (loebMeasure n hn k).trim (loebSub_le n k S) Set.univ = μS Set.univ := by
    have hmem : (Set.univ : Set (LoebSpace n k)) ∈ internalAlgebra n k S :=
      ⟨fun _ ↦ Finset.univ, (internalSet_univ S).symm⟩
    exact hagree Set.univ hmem
  have hfin : @IsFiniteMeasure (LoebSpace n k) (loebSub n k S)
      ((loebMeasure n hn k).trim (loebSub_le n k S)) :=
    ⟨by rw [trim_measurableSet_eq (loebSub_le n k S) MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hEq : (loebMeasure n hn k).trim (loebSub_le n k S) = μS :=
    @ext_of_generate_finite (LoebSpace n k) (loebSub n k S) _ _ (internalAlgebra n k S) rfl
      (isPiSystem_internalAlgebra n k S) hfin hagree huniv
  have h1 : loebMeasure n hn k G = μS G := by
    rw [← hEq, trim_measurableSet_eq (loebSub_le n k S) hG]
  rw [h1]
  exact @trim_measurableSet_eq (LoebSpace n k) (loebSub n k S)
    (inducedOuterMeasure (fun x _ ↦ mS x) hRing.empty_mem addContent_empty).caratheodory
    (mS.measureCaratheodory hRing.isSetSemiring hSig) G
    (fun s a ↦ AddContent.isCaratheodory_inducedOuterMeasure hRing.isSetSemiring mS s a) hG

private lemma exists_internal_cover {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) {G : Set (LoebSpace n k)} (hG : MeasurableSet[loebSub n k S] G)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → ∀ m, Finset (S → Fin (n m)),
      G ⊆ ⋃ i : ℕ, internalSet S (D i) ∧
      ∑' i : ℕ, loebMeasure n hn k (internalSet S (D i)) <
        loebMeasure n hn k G + ENNReal.ofReal η := by
  let extM : Set (LoebSpace n k) → ℝ≥0∞ :=
    extend (P := fun x ↦ x ∈ internalAlgebra n k S) (fun x _ ↦ internalContent n hn k S x)
  have hlt : inducedOuterMeasure (fun x _ ↦ internalContent n hn k S x)
      (isSetRing_internalAlgebra n k S).empty_mem addContent_empty G <
      loebMeasure n hn k G + ENNReal.ofReal η := by
    rw [← loebMeasure_eq_subOuterMeasure hn S hG]
    exact ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hη).ne'
  rw [inducedOuterMeasure, OuterMeasure.ofFunction_apply] at hlt
  rcases iInf_lt_iff.mp hlt with ⟨f, hlt1⟩
  rcases iInf_lt_iff.mp hlt1 with ⟨hcov, hsum⟩
  have htop : loebMeasure n hn k G + ENNReal.ofReal η < ∞ :=
    ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩
  have hfin : ∀ i, f i ∈ internalAlgebra n k S := fun i ↦ by
    by_contra hnot
    have hext : extM (f i) = ∞ := by
      dsimp only [extM]
      simp [extend, hnot]
    have hle : ∞ ≤ ∑' j, extM (f j) := by
      rw [← hext]
      exact le_tsum (fun j ↦ extM (f j)) i
    exact not_lt.mpr hle (hsum.trans htop)
  choose D hD using hfin
  refine ⟨D, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, hD i ▸ hxi⟩
  · refine lt_of_eq_of_lt ?_ hsum
    refine tsum_congr fun i ↦ ?_
    change loebMeasure n hn k (internalSet S (D i)) = extM (f i)
    dsimp only [extM]
    have hmem : f i ∈ internalAlgebra n k S := ⟨D i, hD i⟩
    rw [extend_eq _ hmem, hD i, loebMeasure_internalSet]
    change ENNReal.ofReal _ = ENNReal.ofReal (rawInternalDensity S (internalSet S (D i)))
    rw [rawInternalDensity_internalSet hn]

/-- **Internal Inner Approximation**: if `F` is a `loebSub n k S`-measurable set covering
`internalSet S C` up to a Loeb-null set, then for every `η > 0` there is an internal subset
`internalSet S C' ⊆ F` with `C' m ⊆ C m` for all `m` and difference density `< η` along
`freeUltrafilter`. -/
theorem exists_internal_subset_of_ae_subset {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (C : ∀ m, Finset (S → Fin (n m)))
    {F : Set (LoebSpace n k)} (hF : MeasurableSet[loebSub n k S] F)
    (hnull : loebMeasure n hn k (internalSet S C \ F) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C' : ∀ m, Finset (S → Fin (n m)),
      (∀ m, C' m ⊆ C m) ∧
      internalSet S C' ⊆ F ∧
      ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        (#(C m \ C' m) : ℝ) / (n m : ℝ) ^ #S < η := by
  classical
  have hGmeas : MeasurableSet[loebSub n k S] (internalSet S C \ F) :=
    (measurableSet_loebSub_internalSet S C).diff hF
  obtain ⟨D, hcov, hsum⟩ := exists_internal_cover hn S hGmeas hη
  rw [hnull, zero_add] at hsum
  let B : ℕ → ∀ m, Finset (S → Fin (n m)) :=
    fun N m ↦ C m \ (Finset.range N).biUnion (fun i ↦ D i m)
  let A : ℕ → Set ℕ :=
    fun N ↦ {m | N ≤ m ∧ (#(C m \ B N m) : ℝ) / (n m : ℝ) ^ #S < η}
  have hAmem : ∀ N, A N ∈ (freeUltrafilter : Filter ℕ) := fun N ↦ by
    have hdiff_sub : internalSet S (fun m ↦ C m \ B N m) ⊆
        ⋃ i ∈ Finset.range N, internalSet S (D i) := by
      rw [internalSet_biUnion, internalSet_subset_iff hn]
      exact Eventually.of_forall fun m u hu ↦ by
        simp only [B, Finset.mem_sdiff] at hu
        by_contra hnot
        exact hu.2 ⟨hu.1, hnot⟩
    have hmeas_lt : loebMeasure n hn k (internalSet S (fun m ↦ C m \ B N m)) <
        ENNReal.ofReal η := by
      calc loebMeasure n hn k (internalSet S (fun m ↦ C m \ B N m))
          ≤ loebMeasure n hn k (⋃ i ∈ Finset.range N, internalSet S (D i)) :=
            measure_mono hdiff_sub
        _ ≤ ∑ i ∈ Finset.range N, loebMeasure n hn k (internalSet S (D i)) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑' i : ℕ, loebMeasure n hn k (internalSet S (D i)) := sum_le_tsum _
        _ < ENNReal.ofReal η := hsum
    have hlim_lt : ultraLim (fun m ↦ (#(C m \ B N m) : ℝ) / (n m : ℝ) ^ #S) < η := by
      have hreal : (loebMeasure n hn k).real (internalSet S (fun m ↦ C m \ B N m)) < η := by
        rw [Measure.real_def]
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmeas_lt
        rwa [ENNReal.toReal_ofReal hη.le] at this
      rwa [loebMeasure_real_internalSet] at hreal
    have htend := (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
      density_mem_Icc (hn m) S (C m \ B N m))).1
    have hev_lt : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        (#(C m \ B N m) : ℝ) / (n m : ℝ) ^ #S < η :=
      htend.eventually (Iio_mem_nhds hlim_lt)
    exact Filter.inter_mem (eventually_ge_freeUltrafilter N) hev_lt
  have hA_anti : ∀ {N₁ N₂}, N₁ ≤ N₂ → A N₂ ⊆ A N₁ := fun {N₁ N₂} hle m ⟨hm1, hm2⟩ ↦ by
    refine ⟨hle.trans hm1, lt_of_le_of_lt ?_ hm2⟩
    have hpos : (0 : ℝ) < (n m : ℝ) ^ #S := by have := hn m; positivity
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hBsub : B N₂ m ⊆ B N₁ m := Finset.sdiff_subset_sdiff Finset.Subset.rfl
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hle))
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hBsub)
  let cand : ℕ → Finset ℕ := fun m ↦ (Finset.range (m + 1)).filter (fun N ↦ m ∈ A N)
  let Nmax : ℕ → ℕ := fun m ↦
    if h : m ∈ A 0 then
      (cand m).max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), h⟩⟩
    else 0
  have hNmax_mem : ∀ m, m ∈ A 0 → m ∈ A (Nmax m) := fun m hm0 ↦ by
    simp only [Nmax, hm0, ↓reduceDIte]
    have hmem := Finset.max'_mem (cand m)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), hm0⟩⟩
    exact (Finset.mem_filter.mp hmem).2
  have hNmax_ge : ∀ m N, m ∈ A N → N ≤ Nmax m := fun m N hmN ↦ by
    have hm0 : m ∈ A 0 := hA_anti (Nat.zero_le N) hmN
    simp only [Nmax, hm0, ↓reduceDIte]
    exact Finset.le_max' (cand m) N (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmN.1), hmN⟩)
  let C' : ∀ m, Finset (S → Fin (n m)) := fun m ↦
    if m ∈ A 0 then B (Nmax m) m else ∅
  refine ⟨C', fun m ↦ ?_, ?_, ?_⟩
  · by_cases hm : m ∈ A 0
    · simp only [C', hm, ↓reduceIte, B]
      exact Finset.sdiff_subset
    · simp [C', hm]
  · intro x hx
    have hxC : x ∈ internalSet S C := by
      refine (internalSet_subset_iff hn S C' C).mpr (Eventually.of_forall fun m ↦ ?_) hx
      by_cases hm : m ∈ A 0
      · simp only [C', hm, ↓reduceIte, B]; exact Finset.sdiff_subset
      · simp [C', hm]
    by_contra hxnotF
    rcases Set.mem_iUnion.mp (hcov ⟨hxC, hxnotF⟩) with ⟨i, hxi⟩
    have hdisj : internalSet S C' ∩ internalSet S (D i) = ∅ := by
      rw [internalSet_inter, internalSet_eq_empty_iff hn]
      filter_upwards [hAmem (i + 1)] with m hmi1
      have hm0 : m ∈ A 0 := hA_anti (Nat.zero_le _) hmi1
      have hi_lt : i < Nmax m := Nat.lt_of_succ_le (hNmax_ge m (i + 1) hmi1)
      ext u
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and, C', hm0, ↓reduceIte, B,
        Finset.mem_sdiff]
      intro hu huD
      exact hu.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, huD⟩)
    have hmem : x ∈ internalSet S C' ∩ internalSet S (D i) := ⟨hx, hxi⟩
    rw [hdisj] at hmem
    exact hmem
  · filter_upwards [hAmem 0] with m hm0
    simpa only [C', hm0, ↓reduceIte] using (hNmax_mem m hm0).2

private lemma exists_internal_symmDiff_iUnion {n : ℕ → ℕ} {k : ℕ}
    (μ : Measure (LoebSpace n k)) [IsProbabilityMeasure μ]
    (S : Finset (Fin k)) (f : ℕ → Set (LoebSpace n k))
    (hfm : ∀ i, MeasurableSet[loebSub n k S] (f i))
    (hfa : ∀ i (η : ℝ), 0 < η → ∃ C : ∀ m, Finset (S → Fin (n m)),
      μ.real (f i \ internalSet S C) + μ.real (internalSet S C \ f i) < η)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ∀ m, Finset (S → Fin (n m)),
      μ.real ((⋃ i, f i) \ internalSet S C) + μ.real (internalSet S C \ ⋃ i, f i) < η := by
  classical
  let U : Set (LoebSpace n k) := ⋃ i, f i
  have hU_amb : MeasurableSet U :=
    loebSub_le n k S U ((loebSub n k S).measurableSet_iUnion f hfm)
  have hf_amb : ∀ i, MeasurableSet (f i) := fun i ↦ loebSub_le n k S (f i) (hfm i)
  let r : ℕ → Set (LoebSpace n k) := fun N ↦ U \ (⋃ i ∈ Finset.range N, f i)
  have hr_meas : ∀ N, NullMeasurableSet (r N) μ := fun N ↦
    (hU_amb.diff (MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun i _ ↦
      hf_amb i)).nullMeasurableSet
  have hr_anti : Antitone r := fun a b hab ↦ Set.sdiff_subset_sdiff_right
    (Set.biUnion_subset_biUnion_left fun i hi ↦
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hab))
  have hr_inter : (⋂ N, r N) = ∅ := by
    ext x
    simp only [r, U, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion,
      Finset.mem_range, not_exists, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨i, hi⟩ := (hx 0).1
    exact (hx (i + 1)).2 i (Nat.lt_succ_self i) hi
  have hr_tend : Tendsto (fun N ↦ μ (r N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hr_meas hr_anti ⟨0, measure_ne_top μ _⟩
    rwa [hr_inter, measure_empty] at h
  have hr_real : Tendsto (fun N ↦ μ.real (r N)) atTop (𝓝 0) := by
    have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.trans_eq (by simp)
    exact htoReal.comp hr_tend
  obtain ⟨N, hN⟩ := (hr_real.eventually (Iio_mem_nhds (half_pos hη))).exists
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ ↦ ∅, ?_⟩
    have hr0 : r 0 = U := by
      simp only [r, Finset.range_zero, Finset.notMem_empty, Set.iUnion_false,
        Set.iUnion_empty, Set.sdiff_empty]
    rw [internalSet_empty, Set.sdiff_empty, Set.empty_sdiff, measureReal_empty, add_zero]
    change μ.real U < η
    rw [← hr0]
    exact hN.trans (half_lt_self hη)
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hstep : ∀ i : Fin N, ∃ C : ∀ m, Finset (S → Fin (n m)),
        μ.real (f i.val \ internalSet S C) + μ.real (internalSet S C \ f i.val) <
          η / (2 * (N : ℝ)) :=
      fun i ↦ hfa i.val (η / (2 * (N : ℝ))) (by positivity)
    choose C hC using hstep
    refine ⟨fun m ↦ (Finset.univ : Finset (Fin N)).biUnion fun i ↦ C i m, ?_⟩
    rw [← internalSet_biUnion]
    let A : Set (LoebSpace n k) := ⋃ i ∈ (Finset.univ : Finset (Fin N)), internalSet S (C i)
    have hsub1 : U \ A ⊆ r N ∪ ⋃ i : Fin N, (f i.val \ internalSet S (C i)) := by
      intro x ⟨hxU, hxA⟩
      by_cases hUN : x ∈ ⋃ i ∈ Finset.range N, f i
      · right
        rcases Set.mem_iUnion₂.mp hUN with ⟨i, hiN, hxi⟩
        refine Set.mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hiN⟩, hxi, fun hmem ↦ hxA ?_⟩
        exact Set.mem_iUnion₂.mpr ⟨⟨i, Finset.mem_range.mp hiN⟩, Finset.mem_univ _, hmem⟩
      · left
        exact ⟨hxU, hUN⟩
    have hsub2 : A \ U ⊆ ⋃ i : Fin N, (internalSet S (C i) \ f i.val) := by
      intro x ⟨hxA, hxU⟩
      rcases Set.mem_iUnion₂.mp hxA with ⟨i, _, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, hxi, fun hmem ↦ hxU (Set.mem_iUnion.mpr ⟨i.val, hmem⟩)⟩
    have h1 : μ.real (U \ A) ≤
        μ.real (r N) + ∑ i : Fin N, μ.real (f i.val \ internalSet S (C i)) := by
      have hm : μ (U \ A) ≤
          μ (r N) + ∑ i : Fin N, μ (f i.val \ internalSet S (C i)) := by
        calc μ (U \ A)
            ≤ μ (r N ∪ ⋃ i : Fin N, (f i.val \ internalSet S (C i))) := measure_mono hsub1
          _ ≤ μ (r N) + μ (⋃ i : Fin N, (f i.val \ internalSet S (C i))) :=
              measure_union_le _ _
          _ ≤ μ (r N) + ∑ i : Fin N, μ (f i.val \ internalSet S (C i)) :=
              add_le_add le_rfl (measure_iUnion_fintype_le μ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _⟩) hm
      rw [ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
      exact htr
    have h2 : μ.real (A \ U) ≤ ∑ i : Fin N, μ.real (internalSet S (C i) \ f i.val) := by
      have hm : μ (A \ U) ≤ ∑ i : Fin N, μ (internalSet S (C i) \ f i.val) :=
        (measure_mono hsub2).trans (measure_iUnion_fintype_le μ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm
      rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
    have hsum_lt : (∑ i : Fin N, (μ.real (f i.val \ internalSet S (C i)) +
        μ.real (internalSet S (C i) \ f i.val))) < η / 2 := by
      calc (∑ i : Fin N, (μ.real (f i.val \ internalSet S (C i)) +
            μ.real (internalSet S (C i) \ f i.val)))
          < ∑ _i : Fin N, (η / (2 * (N : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNpos⟩⟩) fun i _ ↦ hC i
        _ = η / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    rw [Finset.sum_add_distrib] at hsum_lt
    change μ.real (U \ A) + μ.real (A \ U) < η
    have htot : μ.real (U \ A) + μ.real (A \ U) ≤ μ.real (r N) +
        ((∑ i : Fin N, μ.real (f i.val \ internalSet S (C i))) +
          ∑ i : Fin N, μ.real (internalSet S (C i) \ f i.val)) := by linarith only [h1, h2]
    linarith only [htot, hN, hsum_lt]

private lemma exists_internal_symmDiff_lt_aux {n : ℕ → ℕ} {k : ℕ}
    (μ : Measure (LoebSpace n k)) [IsProbabilityMeasure μ]
    (S : Finset (Fin k)) {F : Set (LoebSpace n k)} (hF : MeasurableSet[loebSub n k S] F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ∀ m, Finset (S → Fin (n m)),
      μ.real (F \ internalSet S C) + μ.real (internalSet S C \ F) < δ := by
  classical
  let Approx : Set (LoebSpace n k) → Prop := fun G ↦
    MeasurableSet[loebSub n k S] G ∧
      ∀ η : ℝ, 0 < η → ∃ C : ∀ m, Finset (S → Fin (n m)),
        μ.real (G \ internalSet S C) + μ.real (internalSet S C \ G) < η
  let mApprox : MeasurableSpace (LoebSpace n k) :=
    { MeasurableSet' := Approx
      measurableSet_empty := ⟨(loebSub n k S).measurableSet_empty, fun η hη ↦
        ⟨fun _ ↦ ∅, by
          rw [internalSet_empty, Set.sdiff_empty, measureReal_empty, add_zero]
          exact hη⟩⟩
      measurableSet_compl := fun G ⟨hGm, hGa⟩ ↦
        ⟨(loebSub n k S).measurableSet_compl G hGm, fun η hη ↦ by
        obtain ⟨C, hC⟩ := hGa η hη
        refine ⟨fun m ↦ (C m)ᶜ, ?_⟩
        have h1 : Gᶜ \ (internalSet S C)ᶜ = internalSet S C \ G := by
          ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff]; tauto
        have h2 : (internalSet S C)ᶜ \ Gᶜ = G \ internalSet S C := by
          ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff]; tauto
        rw [← internalSet_compl, h1, h2, add_comm]
        exact hC⟩
      measurableSet_iUnion := fun f hf ↦
        ⟨(loebSub n k S).measurableSet_iUnion f (fun i ↦ (hf i).1), fun _ hη ↦
          exists_internal_symmDiff_iUnion μ S f (fun i ↦ (hf i).1) (fun i ↦ (hf i).2) hη⟩ }
  have hle : loebSub n k S ≤ mApprox := by
    rw [loebSub_eq]
    refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
    rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
    refine ⟨measurableSet_loebSub_internalSet S C, fun η hη ↦ ⟨C, ?_⟩⟩
    rw [Set.sdiff_self, measureReal_empty, add_zero]
    exact hη
  exact (hle F hF).2 δ hδ

/-- Every `loebSub n k S`-measurable set can be approximated within any `δ > 0` in symmetric
difference by an internal set on `S`. -/
theorem exists_internal_symmDiff_lt {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) {F : Set (LoebSpace n k)} (hF : MeasurableSet[loebSub n k S] F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ∀ m, Finset (S → Fin (n m)),
      (loebMeasure n hn k).real (F \ internalSet S C) +
        (loebMeasure n hn k).real (internalSet S C \ F) < δ :=
  exists_internal_symmDiff_lt_aux (loebMeasure n hn k) S hF hδ

/-- Reindex a Loeb ultraproduct tuple along a coordinate map `f : Fin s → Fin N`. -/
@[expose]
def reindexLoeb {n : ℕ → ℕ} {s N : ℕ} (f : Fin s → Fin N) (x : LoebSpace n N) :
    LoebSpace n s :=
  ⟨⟨fun m i ↦ x.coord m (f i.val)⟩⟩

/-- Reindexing along `id : Fin s → Fin s` is the identity. -/
@[simp]
theorem reindexLoeb_refl {n : ℕ → ℕ} {s : ℕ} (x : LoebSpace n s) :
    reindexLoeb (id : Fin s → Fin s) x = x := by
  ext m i
  rfl

/-- Contravariant functoriality of `reindexLoeb` under function composition. -/
theorem reindexLoeb_comp {n : ℕ → ℕ} {s r N : ℕ} (g : Fin r → Fin N) (f : Fin s → Fin r)
    (x : LoebSpace n N) :
    reindexLoeb (g ∘ f) x = reindexLoeb f (reindexLoeb g x) :=
  rfl

/-- Preimage of an internal set on `T : Finset (Fin s)` under `reindexLoeb ι` for an injective
embedding `ι : Fin s ↪ Fin N`. -/
theorem reindexLoeb_preimage_internalSet {n : ℕ → ℕ} {s N : ℕ} (ι : Fin s ↪ Fin N)
    (T : Finset (Fin s)) (C : ∀ m, Finset (T → Fin (n m))) :
    reindexLoeb ι ⁻¹' internalSet T C =
      internalSet (T.map ι) (fun m ↦
        (C m).map ⟨fun u w ↦ u ⟨(Finset.mem_map.mp w.property).choose,
            (Finset.mem_map.mp w.property).choose_spec.1⟩,
          fun u₁ u₂ hEq ↦ funext fun t ↦ by
            have ht : ι t.val ∈ T.map ι := Finset.mem_map.mpr ⟨t.val, t.property, rfl⟩
            have hch : (Finset.mem_map.mp ht).choose = t.val :=
              ι.injective (Finset.mem_map.mp ht).choose_spec.2
            have h1 := congrFun hEq ⟨ι t.val, ht⟩
            change u₁ ⟨(Finset.mem_map.mp ht).choose, (Finset.mem_map.mp ht).choose_spec.1⟩ =
              u₂ ⟨(Finset.mem_map.mp ht).choose, (Finset.mem_map.mp ht).choose_spec.1⟩ at h1
            have hsub : (⟨(Finset.mem_map.mp ht).choose,
                (Finset.mem_map.mp ht).choose_spec.1⟩ : T) = t := Subtype.ext hch
            rwa [hsub] at h1⟩) := by
  ext x
  simp only [Set.mem_preimage, mem_internalSet_iff, Finset.mem_map]
  refine ⟨fun h ↦ Filter.mem_of_superset h fun m hm ↦ ?_,
    fun h ↦ Filter.mem_of_superset h fun m hm ↦ ?_⟩
  · refine ⟨fun t : T ↦ (reindexLoeb ι x).coord m t.val, hm, funext fun w ↦ ?_⟩
    change (reindexLoeb ι x).coord m (Finset.mem_map.mp w.property).choose = x.coord m w.val
    change x.coord m (ι (Finset.mem_map.mp w.property).choose) = x.coord m w.val
    rw [(Finset.mem_map.mp w.property).choose_spec.2]
  · rcases hm with ⟨u, hu, hEq⟩
    have hfun : (fun t : T ↦ (reindexLoeb ι x).coord m t.val) = u := funext fun t ↦ by
      have ht : ι t.val ∈ T.map ι := Finset.mem_map.mpr ⟨t.val, t.property, rfl⟩
      have hch : (Finset.mem_map.mp ht).choose = t.val :=
        ι.injective (Finset.mem_map.mp ht).choose_spec.2
      have h1 := congrFun hEq ⟨ι t.val, ht⟩
      change u ⟨(Finset.mem_map.mp ht).choose, (Finset.mem_map.mp ht).choose_spec.1⟩ =
        x.coord m (ι t.val) at h1
      have hsub : (⟨(Finset.mem_map.mp ht).choose,
          (Finset.mem_map.mp ht).choose_spec.1⟩ : T) = t := Subtype.ext hch
      rw [hsub] at h1
      exact h1.symm
    change (fun t : T ↦ (reindexLoeb ι x).coord m t.val) ∈ C m
    rwa [hfun]

/-- The ambient Loeb σ-algebra on `LoebSpace n k` is generated by all internal sets across all
coordinate subsets `T : Finset (Fin k)`. -/
theorem instMeasurableSpaceLoebSpace_eq_generateFrom (n : ℕ → ℕ) (k : ℕ) :
    (inferInstance : MeasurableSpace (LoebSpace n k)) =
      MeasurableSpace.generateFrom
        {E : Set (LoebSpace n k) |
          ∃ (T : Finset (Fin k)) (C : ∀ m, Finset (T → Fin (n m))), E = internalSet T C} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
    rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨Finset.univ, C, rfl⟩
  · rintro _ ⟨T, C, rfl⟩
    exact loebSub_le n k T _ (measurableSet_loebSub_internalSet T C)

end LoebMeasureAndReindex

end PaperLib.UniformHypergraphon
