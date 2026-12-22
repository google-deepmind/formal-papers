module

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Topology.Algebra.BetaSemigroup.PartialSemigroup
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Topology.Algebra.Semigroup

/-!
# Ordered Finite Products and Stone--Čech Compactifications of Partial Semigroups

Building on the canonical `PartialSemigroup` and `PartialSemigroup.IsAdequate` API from
`PaperLib.Topology.Algebra.BetaSemigroup.PartialSemigroup`, this module develops ordered finite
semigroup products, the scoped partial semigroup extension on the entire Stone--Čech
compactification `Ultrafilter S` together with its compact Hausdorff right topological subsemigroup
`Hindman.deltaSet S`, and unique-representation finite product partial semigroups:

1. **Ordered finite semigroup products (`List.semigroupProd`, `Finset.sortedSemigroupProd`)**:
   left-to-right products and sums of nonempty lists and nonempty linearly indexed finsets in
   arbitrary semigroups, with concatenation, commutativity, and `Finset.prod` / `ℕ+` bridges.
2. **Stone--Čech compactification of discrete partial semigroups
   (`Hindman.deltaSet`, `Hindman.UltrafilterPartialSemigroup`)**: the closed subsemigroup
   $\delta S = \bigcap_{x \in S} \overline{\phi(x)} = \bigcap_H \overline{\sigma(H)}$,
   the scoped partial semigroup `Hindman.UltrafilterPartialSemigroup.instPartialSemigroup` on
   `Ultrafilter S`, Hindman--McCutcheon Lemma 2.4
   (`Hindman.UltrafilterPartialSemigroup.pmul_pure_eq_some` and
   `Hindman.UltrafilterPartialSemigroup.pmul_eq_some_of_mem_deltaSet`), the compact Hausdorff right
   topological semigroup structure on `Hindman.deltaSet S`, and existence of idempotents and minimal
   idempotents in `Hindman.deltaSet S` (Hindman--McCutcheon Theorem 2.6).
3. **Unique-product finite product semigroups and separating witnesses (`Hindman.FinProdSet`)**:
   `Hindman.finProdPartialSemigroup`, `Hindman.isAdequate_finProdSet`, binary-power uniqueness
   `Hindman.two_pow_sum_injective`, and `Hindman.exists_nontrivial_partialSemigroup_witnesses`
   combining `PartialSemigroup.instOfSemigroup ℕ+`, `PartialSemigroup.RectMatrix ℤ`, and
   `Hindman.FinProdSet`.

## Main declarations

- `List.semigroupProd`, `List.addSemigroupSum`, `Finset.sortedSemigroupProd`,
  `Finset.sortedAddSemigroupSum`, `PNat.coe_sortedAddSemigroupSum`.
- `Hindman.deltaSet`, `Hindman.deltaSet_eq_iInter_closure_phi`,
  `Hindman.deltaSet_eq_iInter_closure_sigma`, `Hindman.isClosed_deltaSet`,
  `Hindman.deltaSet_nonempty`, `Hindman.deltaSet_instOfSemigroup_eq_univ`.
- `Hindman.UltrafilterPartialSemigroup.instPartialSemigroup`,
  `Hindman.UltrafilterPartialSemigroup.pmul_pure_eq_some`,
  `Hindman.UltrafilterPartialSemigroup.pmul_eq_some_of_mem_deltaSet`,
  `Hindman.UltrafilterPartialSemigroup.pmul_mem_deltaSet`,
  `Hindman.UltrafilterPartialSemigroup.instSemigroupDeltaSet`,
  `Hindman.UltrafilterPartialSemigroup.instCompactSpaceDeltaSet`,
  `Hindman.UltrafilterPartialSemigroup.instIsRightTopologicalSemigroupDeltaSet`,
  `Hindman.UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet`,
  `Hindman.UltrafilterPartialSemigroup.exists_isMinimalIdempotentElem_deltaSet`.
- `Hindman.FinProdSet`, `Hindman.finProdMul`, `Hindman.finProdPartialSemigroup`,
  `Hindman.finProdPartialSemigroup_mem_phi_iff`, `Hindman.isAdequate_finProdSet`,
  `Hindman.two_pow_sum_injective`, `Hindman.exists_nontrivial_partialSemigroup_witnesses`.

## References

* Pintu Debnath, Sayan Goswami, Chunlin Liu, *The Interplay between Additive and Multiplicative
  Central Sets Theorems*, arXiv:2506.00369 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open PaperLib (PartialSemigroup)

/-! ### 1. Ordered Finite Semigroup Products and Sums -/

section OrderedProducts

/-- Left-to-right product of a nonempty list `(x :: xs)` in a multiplicative carrier `S`. -/
@[to_additive
  /-- Left-to-right sum of a nonempty list `(x :: xs)` in an additive carrier `S`. -/]
def List.semigroupProd {S : Type*} [Mul S] (x : S) (xs : List S) : S :=
  xs.foldl (· * ·) x

@[to_additive (attr := simp)]
theorem List.semigroupProd_nil {S : Type*} [Mul S] (x : S) :
    List.semigroupProd x [] = x := rfl

@[to_additive]
theorem List.semigroupProd_cons {S : Type*} [Mul S] (x y : S) (ys : List S) :
    List.semigroupProd x (y :: ys) = List.semigroupProd (x * y) ys := rfl

@[to_additive]
private lemma foldl_mul_left_assoc {S : Type*} [Semigroup S] (ys : List S) (a b : S) :
    ys.foldl (· * ·) (a * b) = a * ys.foldl (· * ·) b := by
  induction ys generalizing b with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons, mul_assoc]
    exact ih (b * z)

/-- Associative splitting of `List.semigroupProd` across list concatenation. -/
@[to_additive
  /-- Associative splitting of `List.addSemigroupSum` across list concatenation. -/]
theorem List.semigroupProd_append_cons {S : Type*} [Semigroup S]
    (x y : S) (xs ys : List S) :
    List.semigroupProd x (xs ++ y :: ys) =
      List.semigroupProd x xs * List.semigroupProd y ys := by
  induction xs generalizing x with
  | nil => exact foldl_mul_left_assoc ys x y
  | cons z zs ih => simpa only [List.cons_append, List.semigroupProd_cons] using ih (x * z)

private lemma finset_sort_ne_nil {ι : Type*} [LinearOrder ι] {K : Finset ι} (hK : K.Nonempty) :
    K.sort (· ≤ ·) ≠ [] := by
  intro heq
  have hl := Finset.length_sort (· ≤ ·) (s := K)
  rw [heq] at hl
  exact hK.card_pos.ne' hl.symm

/-- Product of `f` over a nonempty linearly ordered `Finset ι` taken in strictly increasing order
of indices in an arbitrary multiplicative semigroup. -/
@[to_additive
  /-- Sum of `f` over a nonempty linearly ordered `Finset ι` taken in strictly increasing order
  of indices in an arbitrary additive semigroup. -/]
def Finset.sortedSemigroupProd {S ι : Type*} [Mul S] [LinearOrder ι]
    (K : Finset ι) (hK : K.Nonempty) (f : ι → S) : S :=
  match h : K.sort (· ≤ ·) with
  | [] =>
    False.elim <| hK.card_pos.ne' <| by
      have hl := Finset.length_sort (· ≤ ·) (s := K)
      rw [h] at hl
      exact hl.symm
  | t :: ts => List.semigroupProd (f t) (ts.map f)

@[to_additive]
private lemma sortedSemigroupProd_eq_of_sort {S ι : Type*} [Mul S] [LinearOrder ι]
    {K : Finset ι} (hK : K.Nonempty) (f : ι → S) {t : ι} {ts : List ι}
    (hs : K.sort (· ≤ ·) = t :: ts) :
    Finset.sortedSemigroupProd K hK f = List.semigroupProd (f t) (ts.map f) := by
  unfold Finset.sortedSemigroupProd
  split
  · next h => rw [hs] at h; cases h
  · next t' ts' h =>
    rw [hs] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

@[to_additive (attr := simp)]
theorem Finset.sortedSemigroupProd_singleton {S ι : Type*} [Mul S] [LinearOrder ι]
    (t : ι) (f : ι → S) :
    Finset.sortedSemigroupProd {t} (Finset.singleton_nonempty t) f = f t := by
  rw [sortedSemigroupProd_eq_of_sort _ f (Finset.sort_singleton _ t), List.map_nil,
    List.semigroupProd_nil]

private lemma sort_union_of_lt {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    {K₁ K₂ : Finset ι} (hlt : ∀ a ∈ K₁, ∀ b ∈ K₂, a < b) :
    (K₁ ∪ K₂).sort (· ≤ ·) = K₁.sort (· ≤ ·) ++ K₂.sort (· ≤ ·) := by
  have hnd : (K₁.sort (· ≤ ·) ++ K₂.sort (· ≤ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
    intro a ha₁ b hb₂ hab
    rw [Finset.mem_sort] at ha₁ hb₂
    exact absurd hab (hlt a ha₁ b hb₂).ne
  have hfin : (K₁.sort (· ≤ ·) ++ K₂.sort (· ≤ ·)).toFinset = K₁ ∪ K₂ := by
    ext x; simp
  have hpair : (K₁.sort (· ≤ ·) ++ K₂.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    rw [Finset.mem_sort] at ha hb
    exact (hlt a ha b hb).le
  rw [← hfin]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpair

/-- Multiplicativity of `Finset.sortedSemigroupProd` when every element of `K₁` strictly precedes
every element of `K₂`. -/
@[to_additive
  /-- Additivity of `Finset.sortedAddSemigroupSum` when every element of `K₁` strictly precedes
  every element of `K₂`. -/]
theorem Finset.sortedSemigroupProd_union_of_lt {S ι : Type*} [Semigroup S] [LinearOrder ι]
    [DecidableEq ι] {K₁ K₂ : Finset ι} (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty)
    (hlt : ∀ a ∈ K₁, ∀ b ∈ K₂, a < b) (f : ι → S) :
    Finset.sortedSemigroupProd (K₁ ∪ K₂) (h₁.mono Finset.subset_union_left) f =
      Finset.sortedSemigroupProd K₁ h₁ f * Finset.sortedSemigroupProd K₂ h₂ f := by
  obtain ⟨t₁, ts₁, h₁eq⟩ := List.exists_cons_of_ne_nil (finset_sort_ne_nil h₁)
  obtain ⟨t₂, ts₂, h₂eq⟩ := List.exists_cons_of_ne_nil (finset_sort_ne_nil h₂)
  have hunion : (K₁ ∪ K₂).sort (· ≤ ·) = t₁ :: (ts₁ ++ t₂ :: ts₂) := by
    rw [sort_union_of_lt hlt, h₁eq, h₂eq, List.cons_append]
  rw [sortedSemigroupProd_eq_of_sort _ f hunion, sortedSemigroupProd_eq_of_sort h₁ f h₁eq,
    sortedSemigroupProd_eq_of_sort h₂ f h₂eq, List.map_append, List.map_cons,
    List.semigroupProd_append_cons]

/-- In a commutative monoid, `Finset.sortedSemigroupProd` agrees with `Finset.prod`. -/
@[to_additive
  /-- In an additive commutative monoid, `Finset.sortedAddSemigroupSum` agrees with
  `Finset.sum`. -/]
theorem Finset.sortedSemigroupProd_eq_prod {S ι : Type*} [CommMonoid S] [LinearOrder ι]
    (K : Finset ι) (hK : K.Nonempty) (f : ι → S) :
    Finset.sortedSemigroupProd K hK f = ∏ t ∈ K, f t := by
  have hfold : ∀ (x : S) (xs : List S), List.semigroupProd x xs = x * xs.prod := by
    intro x xs
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih => simp [List.semigroupProd_cons, ih (x * y), mul_assoc]
  obtain ⟨t, ts, h⟩ := List.exists_cons_of_ne_nil (finset_sort_ne_nil hK)
  rw [sortedSemigroupProd_eq_of_sort hK f h, hfold, ← List.prod_cons, ← List.map_cons, ← h]
  change ((K.sort (· ≤ ·)).map f).prod = ∏ x ∈ K, f x
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- In a commutative semigroup, `Finset.sortedSemigroupProd` is multiplicative on disjoint
nonempty finsets. -/
@[to_additive
  /-- In an additive commutative semigroup, `Finset.sortedAddSemigroupSum` is additive on disjoint
  nonempty finsets. -/]
theorem Finset.sortedSemigroupProd_union_of_disjoint {S ι : Type*} [CommSemigroup S]
    [LinearOrder ι] [DecidableEq ι] {K₁ K₂ : Finset ι} (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) (f : ι → S) :
    Finset.sortedSemigroupProd (K₁ ∪ K₂) (h₁.mono Finset.subset_union_left) f =
      Finset.sortedSemigroupProd K₁ h₁ f * Finset.sortedSemigroupProd K₂ h₂ f := by
  obtain ⟨t₁, ts₁, h₁eq⟩ := List.exists_cons_of_ne_nil (finset_sort_ne_nil h₁)
  obtain ⟨t₂, ts₂, h₂eq⟩ := List.exists_cons_of_ne_nil (finset_sort_ne_nil h₂)
  obtain ⟨tU, tsU, hUeq⟩ := List.exists_cons_of_ne_nil
    (finset_sort_ne_nil (h₁.mono Finset.subset_union_left))
  have hperm_idx : List.Perm ((K₁ ∪ K₂).sort (· ≤ ·)) (K₁.sort (· ≤ ·) ++ K₂.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Finset.sort_eq, Finset.sort_eq, Finset.sort_eq,
      ← Finset.disjUnion_eq_union K₁ K₂ hdisj, Finset.disjUnion_val]
  have hcat : K₁.sort (· ≤ ·) ++ K₂.sort (· ≤ ·) = t₁ :: (ts₁ ++ t₂ :: ts₂) := by
    rw [h₁eq, h₂eq, List.cons_append]
  have hperm_vals : List.Perm (((K₁ ∪ K₂).sort (· ≤ ·)).map f)
      ((t₁ :: (ts₁ ++ t₂ :: ts₂)).map f) := by
    rw [← hcat]
    exact hperm_idx.map f
  have hperm_fold : ∀ (a : S) (as : List S) (b : S) (bs : List S),
      (a :: as).Perm (b :: bs) → List.semigroupProd a as = List.semigroupProd b bs := by
    intro a as b bs hp
    have heq_opt : ∀ l : List S, ∀ x : S,
        WithOne.coe (List.semigroupProd x l) = WithOne.coe x * (l.map WithOne.coe).prod := by
      intro l x
      induction l generalizing x with
      | nil => simp
      | cons y ys ih => simp [List.semigroupProd_cons, ih (x * y), mul_assoc]
    have hc : (WithOne.coe a * (as.map WithOne.coe).prod : WithOne S) =
        WithOne.coe b * (bs.map WithOne.coe).prod := by
      rw [← List.prod_cons, ← List.map_cons, ← List.prod_cons, ← List.map_cons]
      exact (hp.map WithOne.coe).prod_eq
    rw [← heq_opt as a, ← heq_opt bs b] at hc
    exact WithOne.coe_inj.mp hc
  rw [sortedSemigroupProd_eq_of_sort _ f hUeq, sortedSemigroupProd_eq_of_sort h₁ f h₁eq,
    sortedSemigroupProd_eq_of_sort h₂ f h₂eq, ← List.semigroupProd_append_cons, ← List.map_cons,
    ← List.map_append]
  refine hperm_fold _ _ _ _ ?_
  simpa [hUeq, List.map_cons, List.map_append] using hperm_vals

/-- Coercing `Finset.sortedAddSemigroupSum` on `ℕ+` to `ℕ` yields the standard `Finset.sum`. -/
theorem PNat.coe_sortedAddSemigroupSum {ι : Type*} [LinearOrder ι]
    (K : Finset ι) (hK : K.Nonempty) (f : ι → ℕ+) :
    ((Finset.sortedAddSemigroupSum K hK f : ℕ+) : ℕ) = ∑ t ∈ K, (f t : ℕ) := by
  have hhom : ∀ (x : ℕ+) (xs : List ℕ+),
      ((List.addSemigroupSum x xs : ℕ+) : ℕ) =
        List.addSemigroupSum (x : ℕ) (xs.map PNat.val) := by
    intro x xs
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simpa [List.addSemigroupSum_cons] using ih (x + y)
  obtain ⟨t, ts, h⟩ := List.exists_cons_of_ne_nil (finset_sort_ne_nil hK)
  rw [sortedAddSemigroupSum_eq_of_sort hK f h, hhom, List.map_map]
  have hNat : Finset.sortedAddSemigroupSum K hK (PNat.val ∘ f) =
      List.addSemigroupSum (f t : ℕ) (ts.map (PNat.val ∘ f)) :=
    sortedAddSemigroupSum_eq_of_sort hK (PNat.val ∘ f) h
  rw [← hNat, Finset.sortedAddSemigroupSum_eq_sum]
  rfl

end OrderedProducts

namespace Hindman

/-! ### 2. Stone--Čech Compactification of Discrete Partial Semigroups -/

section DeltaSet

variable (S : Type*) [PartialSemigroup S]

/-- The ultrafilter subsemigroup $\delta S = \bigcap_{x \in S} \overline{\phi(x)}$ inside
`Ultrafilter S` for a partial semigroup `S`. -/
def deltaSet : Set (Ultrafilter S) := {q : Ultrafilter S | ∀ x : S, PartialSemigroup.phi x ∈ q}

/-- Definitional formula for `Hindman.deltaSet`. -/
theorem deltaSet_def :
    deltaSet S = {q : Ultrafilter S | ∀ x : S, PartialSemigroup.phi x ∈ q} := rfl

/-- Membership characterization for `Hindman.deltaSet`. -/
@[simp, grind =]
theorem mem_deltaSet_iff {q : Ultrafilter S} :
    q ∈ deltaSet S ↔ ∀ x : S, PartialSemigroup.phi x ∈ q := Iff.rfl

private lemma closure_pure_image_eq {α : Type*} (A : Set α) :
    closure ((pure : α → Ultrafilter α) '' A) = {q : Ultrafilter α | A ∈ q} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun _ ⟨x, hx, hpx⟩ ↦ hpx ▸ Ultrafilter.mem_pure.mpr hx)
      (ultrafilter_isClosed_basic A)
  · intro q hq
    refine mem_closure_iff.mpr fun U hUo hqU ↦ ?_
    obtain ⟨_, ⟨hqUA, hAx⟩, x, rfl⟩ :=
      mem_closure_iff.mp (denseRange_pure q) (U ∩ {r : Ultrafilter α | A ∈ r})
        (hUo.inter (ultrafilter_isOpen_basic A)) ⟨hqU, hq⟩
    exact ⟨pure x, hqUA, x, hAx, rfl⟩

/-- Characterization $\delta S = \bigcap_{x \in S} \overline{\eta(\phi(x))}$. -/
theorem deltaSet_eq_iInter_closure_phi :
    deltaSet S = ⋂ x : S, closure ((pure : S → Ultrafilter S) '' PartialSemigroup.phi x) := by
  ext q
  simp only [mem_deltaSet_iff, Set.mem_iInter, closure_pure_image_eq, Set.mem_ofPred_eq]

/-- Characterization $\delta S = \bigcap_{H \in \mathcal{P}_f(S)} \overline{\eta(\sigma(H))}$. -/
theorem deltaSet_eq_iInter_closure_sigma :
    deltaSet S =
      ⋂ H : Finset S, closure ((pure : S → Ultrafilter S) '' PartialSemigroup.sigma H) := by
  ext q
  simp only [mem_deltaSet_iff, Set.mem_iInter, closure_pure_image_eq, Set.mem_ofPred_eq,
    PartialSemigroup.sigma_def]
  refine ⟨fun h H ↦ (Filter.biInter_finset_mem H).mpr fun s _ ↦ h s, fun h x ↦ ?_⟩
  simpa using h {x}

/-- `deltaSet S` is closed (and hence compact) in `Ultrafilter S`. -/
theorem isClosed_deltaSet : IsClosed (deltaSet S) := by
  rw [deltaSet_eq_iInter_closure_phi]
  exact isClosed_iInter fun _ ↦ isClosed_closure

/-- For any adequate partial semigroup `S`, `deltaSet S` is nonempty. -/
theorem deltaSet_nonempty [PartialSemigroup.IsAdequate S] : (deltaSet S).Nonempty := by
  classical
  let ℱ : Set (Set S) := Set.range (PartialSemigroup.phi (S := S))
  have hfip : ∀ T : Finset (Set S), (T : Set (Set S)) ⊆ ℱ → (⋂₀ (T : Set (Set S))).Nonempty := by
    intro T hT
    have _ : Nonempty S := PartialSemigroup.IsAdequate.nonempty S
    let H : Finset S := T.image fun B ↦
      if hB : B ∈ ℱ then Classical.choose hB else Classical.arbitrary S
    obtain ⟨y, hy⟩ := PartialSemigroup.IsAdequate.sigma_nonempty H
    refine ⟨y, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
    have hB : B ∈ ℱ := hT hBT
    let x := if h : B ∈ ℱ then Classical.choose h else Classical.arbitrary S
    have hxH : x ∈ H := Finset.mem_image.mpr ⟨B, hBT, rfl⟩
    have hyx : y ∈ PartialSemigroup.phi x := PartialSemigroup.mem_sigma_iff.mp hy x hxH
    have hxspec : PartialSemigroup.phi x = B := by
      dsimp only [x]
      split_ifs
      exact Classical.choose_spec hB
    rwa [← hxspec]
  obtain ⟨q, hq⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty ℱ hfip
  exact ⟨q, fun x ↦ hq ⟨x, rfl⟩⟩

end DeltaSet

/-- For any total semigroup `S`, `deltaSet` of `PartialSemigroup.instOfSemigroup S` is
`Set.univ`. -/
theorem deltaSet_instOfSemigroup_eq_univ (S : Type*) [Semigroup S] :
    @deltaSet S (PartialSemigroup.instOfSemigroup S) = Set.univ := by
  let _ := PartialSemigroup.instOfSemigroup S
  ext q
  simp only [mem_deltaSet_iff, Set.mem_univ, iff_true]
  intro x
  have huniv : PartialSemigroup.phi x = Set.univ := by
    ext y; exact iff_of_true rfl trivial
  rw [huniv]
  exact Filter.univ_mem

private lemma option_bind_dite_none {α β : Type*} (P : Prop) [Decidable P]
    (a : P → α) (f : α → Option β) :
    Option.bind (if h : P then some (a h) else none) f =
      if h : P then f (a h) else none := by
  split_ifs <;> rfl

namespace UltrafilterPartialSemigroup

open PaperLib.PartialSemigroup

/-- Auxiliary ultrafilter construction for `p *? q` on `Ultrafilter S`. -/
noncomputable def mulAux {S : Type*} [PartialSemigroup S] (p q : Ultrafilter S)
    (hp : {x : S | phi x ∈ q} ∈ p) : Ultrafilter S :=
  let F : Filter S :=
    { sets := {A : Set S | {x : S | leftPreimage x A ∈ q} ∈ p}
      univ_sets := by
        change {x : S | leftPreimage x Set.univ ∈ q} ∈ p
        simp only [leftPreimage_univ]
        exact hp
      sets_of_superset := fun {A B} hA hAB ↦
        Filter.mem_of_superset hA fun x hx ↦
          Filter.mem_of_superset hx (leftPreimage_mono x hAB)
      inter_sets := fun {A B} hA hB ↦ by
        have hinter : {x : S | leftPreimage x (A ∩ B) ∈ q} =
            {x : S | leftPreimage x A ∈ q} ∩ {x : S | leftPreimage x B ∈ q} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, leftPreimage_inter]
          exact Filter.inter_mem_iff
        change {x : S | leftPreimage x (A ∩ B) ∈ q} ∈ p
        rw [hinter]
        exact Filter.inter_mem hA hB }
  Ultrafilter.ofComplNotMemIff F fun A ↦ by
    change ({x : S | leftPreimage x Aᶜ ∈ q} ∉ p) ↔
      ({x : S | leftPreimage x A ∈ q} ∈ p)
    constructor
    · intro hnot
      have hnot' : ({x : S | leftPreimage x Aᶜ ∈ q})ᶜ ∈ p :=
        Ultrafilter.compl_mem_iff_notMem.mpr hnot
      refine Filter.mem_of_superset (Filter.inter_mem hp hnot') fun x ⟨hxd, hxnot⟩ ↦ ?_
      rw [Set.mem_ofPred_eq]
      by_contra hA_not
      apply hxnot
      rw [Set.mem_ofPred_eq, leftPreimage_compl]
      exact Filter.sdiff_mem hxd (Ultrafilter.compl_mem_iff_notMem.mpr hA_not)
    · intro hA hAc
      obtain ⟨x, hxA, hxAc⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hA hAc)
      rw [Set.mem_ofPred_eq, leftPreimage_compl] at hxAc
      have hxnot : leftPreimage x A ∉ q :=
        Ultrafilter.compl_mem_iff_notMem.mp (Filter.inter_mem_iff.mp hxAc).2
      exact hxnot hxA

private lemma mem_mulAux_iff {S : Type*} [PartialSemigroup S] (p q : Ultrafilter S)
    (hp : {x : S | phi x ∈ q} ∈ p) (A : Set S) :
    A ∈ mulAux p q hp ↔ {x : S | leftPreimage x A ∈ q} ∈ p :=
  Iff.rfl

private lemma exists_pmul_phi_iff_leftPreimage {S : Type*} [PartialSemigroup S]
    (r : Ultrafilter S) (x y : S) :
    (∃ xy : S, pmul x y = some xy ∧ phi xy ∈ r) ↔
      leftPreimage y (phi x) ∈ r := by
  constructor
  · rintro ⟨xy, hxy, hdom⟩
    rwa [← phi_pmul_eq hxy]
  · intro hmem
    obtain ⟨xy, hxy⟩ := mem_phi_iff_exists.mp
      (mem_phi_of_nonempty_leftPreimage_leftPreimage
        (by rw [← leftPreimage_univ x] at hmem; exact Ultrafilter.nonempty_of_mem hmem))
    exact ⟨xy, hxy, by rwa [phi_pmul_eq hxy]⟩

private lemma exists_pmul_leftPreimage_iff {S : Type*} [PartialSemigroup S]
    (r : Ultrafilter S) (A : Set S) (x y : S) :
    (∃ xy : S, pmul x y = some xy ∧ leftPreimage xy A ∈ r) ↔
      leftPreimage y (leftPreimage x A) ∈ r := by
  constructor
  · rintro ⟨xy, hxy, hmem⟩
    rwa [← leftPreimage_pmul hxy]
  · intro hmem
    obtain ⟨xy, hxy⟩ := mem_phi_iff_exists.mp
      (mem_phi_of_nonempty_leftPreimage_leftPreimage (Ultrafilter.nonempty_of_mem hmem))
    exact ⟨xy, hxy, by rwa [leftPreimage_pmul hxy]⟩

private lemma mem_mulAux_phi_iff {S : Type*} [PartialSemigroup S] (p q r : Ultrafilter S)
    (hp : {x : S | phi x ∈ q} ∈ p) :
    {z : S | phi z ∈ r} ∈ mulAux p q hp ↔
      {x : S | {y : S | leftPreimage y (phi x) ∈ r} ∈ q} ∈ p := by
  rw [mem_mulAux_iff]
  have heq : {x : S | leftPreimage x {z : S | phi z ∈ r} ∈ q} =
      {x : S | {y : S | leftPreimage y (phi x) ∈ r} ∈ q} := by
    ext x
    have hset : leftPreimage x {z : S | phi z ∈ r} =
        {y : S | leftPreimage y (phi x) ∈ r} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      rw [← exists_pmul_phi_iff_leftPreimage r x y, mem_leftPreimage_iff_exists]
      exact exists_congr fun _ ↦ and_comm
    simp only [Set.mem_ofPred_eq, hset]
  rw [heq]

private lemma phi_mem_of_mem_leftPreimage {S : Type*} [PartialSemigroup S]
    (q r : Ultrafilter S) (x₀ : S)
    (hx₀ : {y : S | leftPreimage y (phi x₀) ∈ r} ∈ q) :
    {y : S | phi y ∈ r} ∈ q := by
  refine Filter.mem_of_superset hx₀ fun y hy ↦ ?_
  obtain ⟨xy, hxy, hdom⟩ := (exists_pmul_phi_iff_leftPreimage r x₀ y).mpr hy
  exact Filter.mem_of_superset hdom (phi_pmul_subset hxy)

/-- Scoped partial semigroup instance on `Ultrafilter S` extending a partial semigroup `S`:
`p *? q` is defined iff `{x : S | phi x ∈ q} ∈ p`, in which case
`A ∈ p *? q ↔ {x : S | leftPreimage x A ∈ q} ∈ p`. -/
noncomputable scoped instance instPartialSemigroup {S : Type*} [PartialSemigroup S] :
    PartialSemigroup (Ultrafilter S) where
  pmul p q := by
    classical
    exact if hp : {x : S | phi x ∈ q} ∈ p then some (mulAux p q hp) else none
  pmul_assoc p q r := by
    classical
    rw [option_bind_dite_none, option_bind_dite_none]
    split_ifs with hp hpqr hq hp_qr hq' hp_qr' hq'' hp_qr''
    · congr 1
      ext A
      rw [mem_mulAux_iff, mem_mulAux_iff, mem_mulAux_iff]
      have heq : {x : S | leftPreimage x {z : S | leftPreimage z A ∈ r} ∈ q} =
          {x : S | {y : S | leftPreimage y (leftPreimage x A) ∈ r} ∈ q} := by
        ext x
        have hsub : leftPreimage x {z : S | leftPreimage z A ∈ r} =
            {y : S | leftPreimage y (leftPreimage x A) ∈ r} := by
          ext y
          simp only [Set.mem_ofPred_eq]
          rw [← exists_pmul_leftPreimage_iff r A x y, mem_leftPreimage_iff_exists]
          exact exists_congr fun _ ↦ and_comm
        simp only [Set.mem_ofPred_eq, hsub]
      change ({x : S | leftPreimage x {z : S | leftPreimage z A ∈ r} ∈ q} ∈ p) ↔
        ({x : S | {y : S | leftPreimage y (leftPreimage x A) ∈ r} ∈ q} ∈ p)
      rw [heq]
    · exfalso
      exact hp_qr (by simpa only [Set.mem_ofPred_eq, mem_mulAux_iff] using
        (mem_mulAux_phi_iff p q r hp).mp hpqr)
    · exfalso
      obtain ⟨x₀, hx₀⟩ := Ultrafilter.nonempty_of_mem ((mem_mulAux_phi_iff p q r hp).mp hpqr)
      exact hq (phi_mem_of_mem_leftPreimage q r x₀ hx₀)
    · exfalso
      exact hpqr ((mem_mulAux_phi_iff p q r hp).mpr hp_qr')
    · rfl
    · rfl
    · exfalso
      apply hp
      refine Filter.mem_of_superset hp_qr'' fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq, mem_mulAux_iff] at hx
      refine Filter.mem_of_superset hx fun y hy ↦ ?_
      obtain ⟨xy, hxy, _⟩ := (exists_pmul_phi_iff_leftPreimage r x y).mpr hy
      exact mem_phi_iff_exists.mpr ⟨xy, hxy⟩
    · rfl
    · rfl

/-- Exact domain condition for `pmul` on `Ultrafilter S`. -/
theorem pmul_isSome_iff {S : Type*} [PartialSemigroup S] (p q : Ultrafilter S) :
    (pmul p q).isSome ↔ {x : S | phi x ∈ q} ∈ p := by
  classical
  change (if hp : {x : S | phi x ∈ q} ∈ p then some (mulAux p q hp) else none).isSome ↔ _
  split_ifs with hp <;> simp [hp]

/-- Membership formula for defined partial products in `Ultrafilter S`. -/
theorem mem_of_pmul_eq_some {S : Type*} [PartialSemigroup S] {p q r : Ultrafilter S}
    (hpq : pmul p q = some r) {A : Set S} :
    A ∈ r ↔ {x : S | leftPreimage x A ∈ q} ∈ p := by
  classical
  change (if hp : {x : S | phi x ∈ q} ∈ p then some (mulAux p q hp) else none) = some r at hpq
  split_ifs at hpq with hp
  obtain rfl := Option.some.inj hpq
  rfl

/-- **Hindman--McCutcheon Lemma 2.4(a)**: for `x : S` and `q : Ultrafilter S` with `phi x ∈ q`
(equivalently `q ∈ closure (pure '' phi x)`), `pmul (pure x) q` is defined and
`A ∈ r ↔ leftPreimage x A ∈ q`. -/
theorem pmul_pure_eq_some {S : Type*} [PartialSemigroup S] {x : S} {q : Ultrafilter S}
    (hq : phi x ∈ q) :
    ∃ r : Ultrafilter S, pmul (pure x : Ultrafilter S) q = some r ∧
      ∀ A : Set S, A ∈ r ↔ leftPreimage x A ∈ q := by
  have hdef : (pmul (pure x : Ultrafilter S) q).isSome := by
    rw [pmul_isSome_iff]
    exact Ultrafilter.mem_pure.mpr hq
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hdef
  refine ⟨r, hr, fun A ↦ ?_⟩
  rw [mem_of_pmul_eq_some hr]
  exact Ultrafilter.mem_pure

/-- **Hindman--McCutcheon Lemma 2.4(b)**: for any `p : Ultrafilter S` and `q ∈ deltaSet S`,
`pmul p q` is defined and `A ∈ r ↔ {x : S | leftPreimage x A ∈ q} ∈ p`. -/
theorem pmul_eq_some_of_mem_deltaSet {S : Type*} [PartialSemigroup S] (p : Ultrafilter S)
    {q : Ultrafilter S} (hq : q ∈ deltaSet S) :
    ∃ r : Ultrafilter S, pmul p q = some r ∧
      ∀ A : Set S, A ∈ r ↔ {x : S | leftPreimage x A ∈ q} ∈ p := by
  have hdef : (pmul p q).isSome := by
    rw [pmul_isSome_iff]
    exact Filter.mem_of_superset Filter.univ_mem fun x _ ↦ hq x
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hdef
  exact ⟨r, hr, fun _ ↦ mem_of_pmul_eq_some hr⟩

/-- `deltaSet S` is closed under defined partial products in `Ultrafilter S`. -/
theorem pmul_mem_deltaSet {S : Type*} [PartialSemigroup S] {p q r : Ultrafilter S}
    (hp : p ∈ deltaSet S) (hq : q ∈ deltaSet S) (hpqr : pmul p q = some r) :
    r ∈ deltaSet S := by
  intro z
  rw [mem_of_pmul_eq_some hpqr]
  refine Filter.mem_of_superset (hp z) fun x hx ↦ ?_
  obtain ⟨zx, hzx⟩ := mem_phi_iff_exists.mp hx
  rw [Set.mem_ofPred_eq, ← phi_pmul_eq hzx]
  exact hq zx

/-- Multiplication on the subtype `deltaSet S` induced by `UltrafilterPartialSemigroup`. -/
noncomputable def deltaMul {S : Type*} [PartialSemigroup S]
    (p q : deltaSet S) : deltaSet S :=
  let h := pmul_eq_some_of_mem_deltaSet p.val q.property
  ⟨Classical.choose h, pmul_mem_deltaSet p.property q.property (Classical.choose_spec h).1⟩

private lemma deltaMul_coe_eq {S : Type*} [PartialSemigroup S] (p q : deltaSet S) :
    pmul p.val q.val = some (deltaMul p q).val :=
  (Classical.choose_spec (pmul_eq_some_of_mem_deltaSet p.val q.property)).1

/-- Scoped `Semigroup` instance on the subtype `deltaSet S` of `Ultrafilter S`. -/
noncomputable scoped instance instSemigroupDeltaSet {S : Type*} [PartialSemigroup S] :
    Semigroup (deltaSet S) where
  mul := deltaMul
  mul_assoc p q r := by
    apply Subtype.ext
    have hassoc := pmul_assoc p.val q.val r.val
    rw [deltaMul_coe_eq p q, deltaMul_coe_eq q r] at hassoc
    change pmul (deltaMul p q).val r.val = pmul p.val (deltaMul q r).val at hassoc
    rw [deltaMul_coe_eq (deltaMul p q) r, deltaMul_coe_eq p (deltaMul q r)] at hassoc
    exact Option.some.inj hassoc

/-- Membership characterization for multiplication in `deltaSet S`. -/
theorem mem_deltaSet_mul_iff {S : Type*} [PartialSemigroup S] (p q : deltaSet S) (A : Set S) :
    A ∈ (p * q : deltaSet S).val ↔ {x : S | leftPreimage x A ∈ q.val} ∈ p.val :=
  mem_of_pmul_eq_some (deltaMul_coe_eq p q)

/-- Compactness of `deltaSet S` as a subspace of `Ultrafilter S`. -/
scoped instance instCompactSpaceDeltaSet {S : Type*} [PartialSemigroup S] :
    CompactSpace (deltaSet S) :=
  isCompact_iff_compactSpace.mp (isClosed_deltaSet S).isCompact

/-- Right topological semigroup structure on `deltaSet S`. -/
scoped instance instIsRightTopologicalSemigroupDeltaSet {S : Type*} [PartialSemigroup S] :
    IsRightTopologicalSemigroup (deltaSet S) where
  continuous_mul_right q := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun A ↦ ?_
    have hpre : (Subtype.val ∘ fun p : deltaSet S ↦ p * q) ⁻¹' {u : Ultrafilter S | A ∈ u} =
        Subtype.val ⁻¹' {p : Ultrafilter S | {x : S | leftPreimage x A ∈ q.val} ∈ p} := by
      ext p
      exact mem_deltaSet_mul_iff p q A
    rw [hpre]
    exact (ultrafilter_isOpen_basic _).preimage continuous_subtypeVal

/-- **Hindman--McCutcheon Theorem 2.6**: if `S` is an adequate partial semigroup, then
`deltaSet S` contains an idempotent ultrafilter `p` with `pmul p p = some p`. -/
theorem exists_isIdempotentElem_deltaSet (S : Type*) [PartialSemigroup S] [IsAdequate S] :
    ∃ p ∈ deltaSet S, pmul p p = some p := by
  have hne : Nonempty (deltaSet S) := (deltaSet_nonempty S).to_subtype
  obtain ⟨p, hp⟩ := Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup
    (S := deltaSet S)
  refine ⟨p.val, p.property, ?_⟩
  have hmul : (deltaMul p p).val = p.val := congrArg Subtype.val hp.eq
  have hcoe := deltaMul_coe_eq p p
  rwa [hmul] at hcoe

/-- **Existence of minimal idempotents in `deltaSet S`**: if `S` is an adequate partial semigroup,
then `deltaSet S` contains a minimal idempotent in the compact right topological semigroup
`deltaSet S`. -/
theorem exists_isMinimalIdempotentElem_deltaSet (S : Type*) [PartialSemigroup S] [IsAdequate S] :
    ∃ p : deltaSet S, Semigroup.IsMinimalIdempotentElem p := by
  have hne : Nonempty (deltaSet S) := (deltaSet_nonempty S).to_subtype
  exact Semigroup.exists_isMinimalIdempotentElem (S := deltaSet S)

end UltrafilterPartialSemigroup

/-! ### 3. Unique-Product Finite Product Semigroups and Separating Witnesses -/

section FinProd

/-- The set $FP(\langle x_n \rangle)$ of finite nonempty ordered products of a sequence `x` in a
semigroup `S`. -/
def FinProdSet {S : Type*} [Semigroup S] (x : ℕ+ → S) : Set S :=
  {y : S | ∃ F : Finset ℕ+, ∃ hF : F.Nonempty, Finset.sortedSemigroupProd F hF x = y}

theorem mem_finProdSet_iff {S : Type*} [Semigroup S] (x : ℕ+ → S) {y : S} :
    y ∈ FinProdSet x ↔ ∃ F : Finset ℕ+, ∃ hF : F.Nonempty, Finset.sortedSemigroupProd F hF x = y :=
  Iff.rfl

/-- Chosen finite index set representing an element of `FinProdSet x`. -/
noncomputable def finProdRep {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (y : FinProdSet x) : Finset ℕ+ :=
  Classical.choose y.property

/-- Nonemptiness of `finProdRep x y`. -/
theorem finProdRep_nonempty {S : Type*} [Semigroup S] (x : ℕ+ → S) (y : FinProdSet x) :
    (finProdRep x y).Nonempty :=
  Classical.choose (Classical.choose_spec y.property)

/-- Specification of `finProdRep x y`. -/
theorem finProdRep_spec {S : Type*} [Semigroup S] (x : ℕ+ → S) (y : FinProdSet x) :
    Finset.sortedSemigroupProd (finProdRep x y) (finProdRep_nonempty x y) x = y.val :=
  Classical.choose_spec (Classical.choose_spec y.property)

private lemma finProdRep_eq_of_inj {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hinj : ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ x = Finset.sortedSemigroupProd F₂ h₂ x → F₁ = F₂)
    {y : FinProdSet x} {F : Finset ℕ+} (hF : F.Nonempty)
    (hFeq : Finset.sortedSemigroupProd F hF x = y.val) :
    finProdRep x y = F :=
  hinj _ (finProdRep_nonempty x y) F hF ((finProdRep_spec x y).trans hFeq.symm)

private lemma max_union_eq_of_max_lt_min {K₁ K₂ : Finset ℕ+} (h₁ : K₁.Nonempty)
    (h₂ : K₂.Nonempty) (hlt : K₁.max' h₁ < K₂.min' h₂) :
    (K₁ ∪ K₂).max' (h₁.mono Finset.subset_union_left) = K₂.max' h₂ := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun a ha ↦ ?_
    rcases Finset.mem_union.mp ha with ha₁ | ha₂
    · exact ((Finset.le_max' K₁ a ha₁).trans_lt hlt).le.trans
        (Finset.min'_le K₂ (K₂.max' h₂) (Finset.max'_mem K₂ h₂))
    · exact Finset.le_max' K₂ a ha₂
  · exact Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.max'_mem K₂ h₂))

private lemma min_union_eq_of_max_lt_min {K₁ K₂ : Finset ℕ+} (h₁ : K₁.Nonempty)
    (h₂ : K₂.Nonempty) (hlt : K₁.max' h₁ < K₂.min' h₂) :
    (K₁ ∪ K₂).min' (h₁.mono Finset.subset_union_left) = K₁.min' h₁ := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.min'_mem K₁ h₁))
  · refine Finset.le_min' _ _ _ fun a ha ↦ ?_
    rcases Finset.mem_union.mp ha with ha₁ | ha₂
    · exact Finset.min'_le K₁ a ha₁
    · exact (Finset.min'_le K₁ (K₁.max' h₁) (Finset.max'_mem K₁ h₁)).trans
        (hlt.le.trans (Finset.min'_le K₂ a ha₂))

private lemma finProdRep_max_eq_of_eq {S : Type*} [Semigroup S] (x : ℕ+ → S)
    {y : FinProdSet x} {F : Finset ℕ+} (hF : F.Nonempty) (heq : finProdRep x y = F) :
    (finProdRep x y).max' (finProdRep_nonempty x y) = F.max' hF := by
  subst heq; rfl

private lemma finProdRep_min_eq_of_eq {S : Type*} [Semigroup S] (x : ℕ+ → S)
    {y : FinProdSet x} {F : Finset ℕ+} (hF : F.Nonempty) (heq : finProdRep x y = F) :
    (finProdRep x y).min' (finProdRep_nonempty x y) = F.min' hF := by
  subst heq; rfl

/-- Auxiliary partial product element in `FinProdSet x` when `max (rep a) < min (rep b)`. -/
noncomputable def finProdMul {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (a b : FinProdSet x)
    (hlt : (finProdRep x a).max' (finProdRep_nonempty x a) <
      (finProdRep x b).min' (finProdRep_nonempty x b)) : FinProdSet x :=
  ⟨a.val * b.val, finProdRep x a ∪ finProdRep x b,
    (finProdRep_nonempty x a).mono Finset.subset_union_left, by
      rw [Finset.sortedSemigroupProd_union_of_lt (finProdRep_nonempty x a)
        (finProdRep_nonempty x b) fun u hu v hv ↦
          (Finset.le_max' _ u hu).trans_lt (hlt.trans_le (Finset.min'_le _ v hv)),
        finProdRep_spec x a, finProdRep_spec x b]⟩

private lemma finProdRep_mul {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hinj : ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ x = Finset.sortedSemigroupProd F₂ h₂ x → F₁ = F₂)
    (a b : FinProdSet x)
    (hlt : (finProdRep x a).max' (finProdRep_nonempty x a) <
      (finProdRep x b).min' (finProdRep_nonempty x b)) :
    finProdRep x (finProdMul x a b hlt) = finProdRep x a ∪ finProdRep x b := by
  refine finProdRep_eq_of_inj x hinj ((finProdRep_nonempty x a).mono Finset.subset_union_left) ?_
  rw [Finset.sortedSemigroupProd_union_of_lt (finProdRep_nonempty x a)
      (finProdRep_nonempty x b) fun u hu v hv ↦
        (Finset.le_max' _ u hu).trans_lt (hlt.trans_le (Finset.min'_le _ v hv)),
    finProdRep_spec x a, finProdRep_spec x b]
  rfl

private lemma option_dite_pos {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → Option α) (b : ¬ P → Option α) :
    (if h' : P then a h' else b h') = a h := by split_ifs; rfl

private lemma option_dite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → Option α) (b : ¬ P → Option α) :
    (if h' : P then a h' else b h') = b h := by split_ifs; rfl

/-- When finite ordered products of `x` are pairwise distinct, `FinProdSet x` forms a
`PartialSemigroup` with `(∏_F x) * (∏_G x) = ∏_{F ∪ G} x` whenever `max F < min G`. -/
@[instance_reducible]
noncomputable def finProdPartialSemigroup {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hinj : ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ x = Finset.sortedSemigroupProd F₂ h₂ x → F₁ = F₂) :
    PartialSemigroup (FinProdSet x) where
  pmul a b := by
    classical
    exact if hlt : (finProdRep x a).max' (finProdRep_nonempty x a) <
        (finProdRep x b).min' (finProdRep_nonempty x b) then
      some (finProdMul x a b hlt)
    else none
  pmul_assoc a b c := by
    classical
    by_cases hab : (finProdRep x a).max' (finProdRep_nonempty x a) <
        (finProdRep x b).min' (finProdRep_nonempty x b) <;>
      by_cases hbc : (finProdRep x b).max' (finProdRep_nonempty x b) <
        (finProdRep x c).min' (finProdRep_nonempty x c)
    · have habc : (finProdRep x (finProdMul x a b hab)).max'
          (finProdRep_nonempty x (finProdMul x a b hab)) <
          (finProdRep x c).min' (finProdRep_nonempty x c) := by
        rw [finProdRep_max_eq_of_eq x ((finProdRep_nonempty x a).mono Finset.subset_union_left)
            (finProdRep_mul x hinj a b hab),
          max_union_eq_of_max_lt_min (finProdRep_nonempty x a) (finProdRep_nonempty x b) hab]
        exact hbc
      have ha_bc : (finProdRep x a).max' (finProdRep_nonempty x a) <
          (finProdRep x (finProdMul x b c hbc)).min'
            (finProdRep_nonempty x (finProdMul x b c hbc)) := by
        rw [finProdRep_min_eq_of_eq x ((finProdRep_nonempty x b).mono Finset.subset_union_left)
            (finProdRep_mul x hinj b c hbc),
          min_union_eq_of_max_lt_min (finProdRep_nonempty x b) (finProdRep_nonempty x c) hbc]
        exact hab
      rw [option_dite_pos hab, option_dite_pos hbc, Option.bind_some, Option.bind_some,
        option_dite_pos habc, option_dite_pos ha_bc]
      congr 1; apply Subtype.ext; exact mul_assoc a.val b.val c.val
    · have hnot : ¬ ((finProdRep x (finProdMul x a b hab)).max'
          (finProdRep_nonempty x (finProdMul x a b hab)) <
          (finProdRep x c).min' (finProdRep_nonempty x c)) := by
        rw [finProdRep_max_eq_of_eq x ((finProdRep_nonempty x a).mono Finset.subset_union_left)
            (finProdRep_mul x hinj a b hab),
          max_union_eq_of_max_lt_min (finProdRep_nonempty x a) (finProdRep_nonempty x b) hab]
        exact hbc
      rw [option_dite_pos hab, option_dite_neg hbc, Option.bind_some, Option.bind_none,
        option_dite_neg hnot]
    · have hnot : ¬ ((finProdRep x a).max' (finProdRep_nonempty x a) <
          (finProdRep x (finProdMul x b c hbc)).min'
            (finProdRep_nonempty x (finProdMul x b c hbc))) := by
        rw [finProdRep_min_eq_of_eq x ((finProdRep_nonempty x b).mono Finset.subset_union_left)
            (finProdRep_mul x hinj b c hbc),
          min_union_eq_of_max_lt_min (finProdRep_nonempty x b) (finProdRep_nonempty x c) hbc]
        exact hab
      rw [option_dite_neg hab, option_dite_pos hbc, Option.bind_none, Option.bind_some,
        option_dite_neg hnot]
    · rw [option_dite_neg hab, option_dite_neg hbc, Option.bind_none, Option.bind_none]

/-- Domain characterization for `finProdPartialSemigroup x hinj`. -/
theorem finProdPartialSemigroup_mem_phi_iff {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hinj : ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ x = Finset.sortedSemigroupProd F₂ h₂ x → F₁ = F₂)
    {a b : FinProdSet x} :
    b ∈ @PartialSemigroup.phi (FinProdSet x) (finProdPartialSemigroup x hinj) a ↔
      (finProdRep x a).max' (finProdRep_nonempty x a) <
        (finProdRep x b).min' (finProdRep_nonempty x b) := by
  classical
  change (if hlt : (finProdRep x a).max' (finProdRep_nonempty x a) <
      (finProdRep x b).min' (finProdRep_nonempty x b) then
    some (finProdMul x a b hlt) else none).isSome ↔ _
  split_ifs with h <;> simp [h]

/-- When finite ordered products of `x` are pairwise distinct, `finProdPartialSemigroup x hinj`
is an adequate partial semigroup. -/
theorem isAdequate_finProdSet {S : Type*} [Semigroup S] (x : ℕ+ → S)
    (hinj : ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ x = Finset.sortedSemigroupProd F₂ h₂ x → F₁ = F₂) :
    @PartialSemigroup.IsAdequate (FinProdSet x) (finProdPartialSemigroup x hinj) := by
  let _ := finProdPartialSemigroup x hinj
  refine ⟨fun H ↦ ?_⟩
  let m : ℕ+ := H.sup fun y ↦ (finProdRep x y).max' (finProdRep_nonempty x y)
  let n : ℕ+ := m + 1
  let z : FinProdSet x :=
    ⟨x n, {n}, Finset.singleton_nonempty n, Finset.sortedSemigroupProd_singleton n x⟩
  have hz_rep : finProdRep x z = {n} :=
    finProdRep_eq_of_inj x hinj (Finset.singleton_nonempty n)
      (Finset.sortedSemigroupProd_singleton n x)
  refine ⟨z, PartialSemigroup.mem_sigma_iff.mpr fun y hyH ↦ ?_⟩
  rw [finProdPartialSemigroup_mem_phi_iff x hinj]
  have hy_le : (finProdRep x y).max' (finProdRep_nonempty x y) ≤ m :=
    Finset.le_sup (f := fun w ↦ (finProdRep x w).max' (finProdRep_nonempty x w)) hyH
  rw [finProdRep_min_eq_of_eq x (Finset.singleton_nonempty n) hz_rep, Finset.min'_singleton]
  exact lt_of_le_of_lt hy_le (PNat.lt_add_right m 1)

private lemma sum_two_pow_lt_two_pow (m : ℕ) : ∀ F : Finset ℕ, (∀ k ∈ F, k < m) →
    ∑ k ∈ F, 2 ^ k < 2 ^ m := by
  have hrange : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  intro F hF
  have hsub : F ⊆ Finset.range m := fun k hk ↦ Finset.mem_range.mpr (hF k hk)
  have hle : ∑ k ∈ F, 2 ^ k ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
    Finset.sum_le_sum_of_subset hsub
  have := hrange m
  omega

/-- Injectivity of finite nonempty binary-power sums `F ↦ ∑ n ∈ F, 2 ^ (n : ℕ)` on `ℕ+`. -/
theorem two_pow_sum_injective :
    ∀ F₁ (h₁ : F₁.Nonempty) F₂ (h₂ : F₂.Nonempty),
      Finset.sortedSemigroupProd F₁ h₁ (fun n : ℕ+ ↦ Multiplicative.ofAdd (2 ^ (n : ℕ))) =
        Finset.sortedSemigroupProd F₂ h₂ (fun n : ℕ+ ↦ Multiplicative.ofAdd (2 ^ (n : ℕ))) →
      F₁ = F₂ := by
  intro F₁ h₁ F₂ h₂ heq
  rw [Finset.sortedSemigroupProd_eq_prod, Finset.sortedSemigroupProd_eq_prod] at heq
  have hsum : ∑ n ∈ F₁, 2 ^ (n : ℕ) = ∑ n ∈ F₂, 2 ^ (n : ℕ) := by
    have h1 := congrArg Multiplicative.toAdd heq
    simpa [toAdd_prod] using h1
  by_contra hne
  have hsd : (symmDiff F₁ F₂).Nonempty := Finset.symmDiff_nonempty.mpr hne
  let m := (symmDiff F₁ F₂).max' hsd
  have hm_mem : m ∈ symmDiff F₁ F₂ := Finset.max'_mem _ hsd
  have hgt_iff : ∀ k : ℕ+, m < k → (k ∈ F₁ ↔ k ∈ F₂) := by
    intro k hk
    by_contra hnot
    have hk_sd : k ∈ symmDiff F₁ F₂ := by
      rw [Finset.mem_symmDiff]
      tauto
    exact absurd (Finset.le_max' _ k hk_sd) hk.not_ge
  have hgt_sum : ∑ n ∈ F₁.filter (m < ·), 2 ^ (n : ℕ) =
      ∑ n ∈ F₂.filter (m < ·), 2 ^ (n : ℕ) := by
    have hfeq : F₁.filter (m < ·) = F₂.filter (m < ·) := by
      ext k; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hk1, hmk⟩ ↦ ⟨(hgt_iff k hmk).mp hk1, hmk⟩,
        fun ⟨hk2, hmk⟩ ↦ ⟨(hgt_iff k hmk).mpr hk2, hmk⟩⟩
    rw [hfeq]
  have hsplit : ∀ F : Finset ℕ+,
      ∑ n ∈ F, 2 ^ (n : ℕ) =
        ∑ n ∈ F.filter (· ≤ m), 2 ^ (n : ℕ) + ∑ n ∈ F.filter (m < ·), 2 ^ (n : ℕ) := by
    intro F
    have hnot : ∀ n : ℕ+, ¬ (m < n) ↔ n ≤ m := fun n ↦ not_lt
    simpa [hnot] using
      (Finset.sum_filter_add_sum_filter_not F (m < ·) (fun n ↦ 2 ^ (n : ℕ))).symm.trans
        (Nat.add_comm _ _)
  have hle_sum : ∑ n ∈ F₁.filter (· ≤ m), 2 ^ (n : ℕ) =
      ∑ n ∈ F₂.filter (· ≤ m), 2 ^ (n : ℕ) := by
    rw [hsplit F₁, hsplit F₂, hgt_sum] at hsum
    omega
  have hbound : ∀ {A B : Finset ℕ+}, m ∈ A → m ∉ B →
      ∑ n ∈ A.filter (· ≤ m), 2 ^ (n : ℕ) = ∑ n ∈ B.filter (· ≤ m), 2 ^ (n : ℕ) → False := by
    intro A B hmA hmB hAB
    have hge : 2 ^ (m : ℕ) ≤ ∑ n ∈ A.filter (· ≤ m), 2 ^ (n : ℕ) :=
      Finset.single_le_sum (f := fun n : ℕ+ ↦ 2 ^ (n : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hmA, le_rfl⟩)
    have hlt : ∑ n ∈ B.filter (· ≤ m), 2 ^ (n : ℕ) < 2 ^ (m : ℕ) := by
      have himg : ∑ n ∈ B.filter (· ≤ m), 2 ^ (n : ℕ) =
          ∑ k ∈ (B.filter (· ≤ m)).image PNat.val, 2 ^ k := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact PNat.coe_inj.mp hab
      rw [himg]
      refine sum_two_pow_lt_two_pow m ((B.filter (· ≤ m)).image PNat.val) fun k hk ↦ ?_
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter] at hn
      have hne_nm : n ≠ m := fun hnm ↦ hmB (hnm ▸ hn.1)
      exact lt_of_le_of_ne hn.2 (fun hval ↦ hne_nm (PNat.coe_inj.mp hval))
    omega
  rcases Finset.mem_symmDiff.mp hm_mem with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
  · exact hbound hm1 hm2 hle_sum
  · exact hbound hm2 hm1 hle_sum.symm

end FinProd

section Witnesses

/-- Concrete `[Nontrivial]` witnesses for total, non-adequate, and adequate partial semigroups:
1. `PartialSemigroup.instOfSemigroup ℕ+` is adequate with `Hindman.deltaSet = Set.univ`.
2. `PartialSemigroup.RectMatrix ℤ` is a nontrivial partial semigroup that is not adequate.
3. `Hindman.FinProdSet` on `n ↦ Multiplicative.ofAdd (2 ^ (n : ℕ))` is an adequate partial
   semigroup. -/
theorem exists_nontrivial_partialSemigroup_witnesses :
    (@PartialSemigroup.IsAdequate ℕ+ (PartialSemigroup.instOfSemigroup ℕ+) ∧
      @deltaSet ℕ+ (PartialSemigroup.instOfSemigroup ℕ+) = Set.univ) ∧
      (Nontrivial (PartialSemigroup.RectMatrix ℤ) ∧
        ¬ PartialSemigroup.IsAdequate (PartialSemigroup.RectMatrix ℤ)) ∧
      @PartialSemigroup.IsAdequate
        (FinProdSet (fun n : ℕ+ ↦ Multiplicative.ofAdd (2 ^ (n : ℕ))))
        (finProdPartialSemigroup (fun n : ℕ+ ↦ Multiplicative.ofAdd (2 ^ (n : ℕ)))
          two_pow_sum_injective) :=
  ⟨⟨PartialSemigroup.instIsAdequateOfSemigroup ℕ+, deltaSet_instOfSemigroup_eq_univ ℕ+⟩,
    ⟨⟨⟨1, 1, 0⟩, ⟨1, 2, 0⟩, fun h ↦ by cases h⟩, PartialSemigroup.not_isAdequate_rectMatrix ℤ⟩,
    isAdequate_finProdSet _ two_pow_sum_injective⟩

end Witnesses

end Hindman
