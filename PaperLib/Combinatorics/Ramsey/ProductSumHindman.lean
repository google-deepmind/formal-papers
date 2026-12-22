module

public import PaperLib.Combinatorics.Ramsey.StoneCechSemigroup
public import Mathlib.Algebra.BigOperators.Finprod

import PaperLib.Combinatorics.Ramsey.Folkman
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Nth

/-!
# Product-of-Sums Hindman Theorems, IP*_r van der Waerden, and Moreira's Theorem

This module builds reusable multiplicative and additive Ramsey infrastructure on `(ℕ, +)`,
`(ℕ+, +)`, and `(ℕ+, *)` atop the Stone--Čech ultrafilter semigroup framework
(`PaperLib.Combinatorics.Ramsey.StoneCechSemigroup`), finitary Folkman's theorem
(`PaperLib.Combinatorics.Ramsey.Folkman`), and finitary Hales--Jewett
(`PaperLib.Combinatorics.Ramsey.VanDerWaerden`):

1. **Finite subset products, finite subset sums, and products of sums**: `Finset.nonemptyProds`
   paired via `@[to_additive]` with `Finset.nonemptySums`, positive-integer subset sums
   `Finset.pnatNonemptySums`, and the blockwise product-of-sums operator `Combinatorics.prodOfSums`.
2. **Minimal left-ideal tails and finite sums in multiplicatively piecewise syndetic sets**:
   tail membership `Ultrafilter.mem_Ioi_of_isMinimalMulLeftIdeal` and Folkman-driven large
   finite-sum sets inside every multiplicatively piecewise syndetic subset of `ℕ+`.
3. **$\mathrm{IP}^*_r$ van der Waerden theorem**: Hales--Jewett proof on `(ℕ, +)` and `(ℕ+, +)`.
4. **Product-of-sums Hindman theorems and equal sum-product corollary**:
   two-ultrafilter dichotomy inside minimal multiplicative left ideals, central-set and
   monochromatic product-of-sums theorems, and simultaneous equal sum-product configurations.
5. **Moreira step-chain algebra and Moreira's theorem**: reusable step-chain propagation and the
   monochromatic polynomial-linear Ramsey theorem (`Combinatorics.exists_mono_moreira_config`).
6. **`[Nontrivial]` separation and sharpness witnesses**: positive/negative witnesses for
   `Finset.nonemptyProds`, `Finset.nonemptySums`, `Finset.pnatNonemptySums`,
   `Combinatorics.prodOfSums`, and sharpness of `F.Nonempty` for central product-of-sums.

## Main declarations

- `Finset.nonemptyProds`, `Finset.nonemptySums`, `Finset.pnatNonemptySums`,
  `Combinatorics.prodOfSums`, `Combinatorics.prodOfSums_eq_prod`,
  `Combinatorics.prodOfSums_eq_sum_of_subset`, `Combinatorics.prodOfSums_union_of_disjoint`,
  `Combinatorics.prodOfSums_biUnion`: finite subset products, subset sums, and products of sums.
- `Ultrafilter.mem_Ioi_of_isMinimalMulLeftIdeal`,
  `Set.IsSemigroupPiecewiseSyndetic.exists_finset_pnatNonemptySums_subset_gt`,
  `Set.IsSemigroupPiecewiseSyndetic.exists_finset_pnatNonemptySums_subset`: left-ideal tails and
  large finite-sum sets in multiplicatively piecewise syndetic sets.
- `Set.IsAddSemigroupPiecewiseSyndetic.exists_ip_vdw_nat`,
  `Set.IsAddSemigroupPiecewiseSyndetic.exists_ip_vdw_pnat`: $\mathrm{IP}^*_r$ van der Waerden.
- `Ultrafilter.IsMinimalMulLeftIdeal.exists_prodOfSums_dichotomy_gt`,
  `Ultrafilter.IsMinimalMulLeftIdeal.exists_prodOfSums_dichotomy`,
  `Set.IsSemigroupCentral.exists_prodOfSums_subset_gt`,
  `Set.IsSemigroupCentral.exists_prodOfSums_subset`,
  `Combinatorics.exists_mono_prodOfSums`, `Set.IsSemigroupCentral.exists_finset_sum_eq_prod`:
  product-of-sums Hindman theorems and equal sum-product configurations.
- `Combinatorics.moreira_config_mem_of_step_chain`, `Combinatorics.exists_mono_moreira_config`:
  Moreira step-chain algebra and Moreira's theorem.

## References

* Matt Bowen, *Monochromatic products and sums in 2-colorings of N*, arXiv:2205.12921 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set

/-! ### 1. Finite Subset Products, Finite Subset Sums, and Products of Sums -/

namespace Finset

section NonemptyProdsAndSums

variable {M : Type*} [CommMonoid M]

/-- The set of products of nonempty subsets of `S : Finset M` in a commutative monoid `M`. -/
@[to_additive nonemptySums
  /-- The set of sums of nonempty subsets of `S : Finset M` in a commutative additive monoid `M`.
-/]
def nonemptyProds (S : Finset M) : Set M :=
  {x | ∃ F : Finset M, F.Nonempty ∧ F ⊆ S ∧ ∏ s ∈ F, s = x}

/-- Definitional unfolding of `Finset.nonemptyProds`. -/
@[to_additive nonemptySums_def /-- Definitional unfolding of `Finset.nonemptySums`. -/]
lemma nonemptyProds_def (S : Finset M) :
    S.nonemptyProds = {x | ∃ F : Finset M, F.Nonempty ∧ F ⊆ S ∧ ∏ s ∈ F, s = x} := by rfl

/-- Membership characterization for `Finset.nonemptyProds`. -/
@[to_additive (attr := simp, grind =) mem_nonemptySums_iff
  /-- Membership characterization for `Finset.nonemptySums`. -/]
lemma mem_nonemptyProds_iff {S : Finset M} {x : M} :
    x ∈ S.nonemptyProds ↔ ∃ F : Finset M, F.Nonempty ∧ F ⊆ S ∧ ∏ s ∈ F, s = x := Iff.rfl

/-- The empty finset has no nonempty subset products. -/
@[to_additive (attr := simp) nonemptySums_empty
  /-- The empty finset has no nonempty subset sums. -/]
lemma nonemptyProds_empty : (∅ : Finset M).nonemptyProds = ∅ := by
  ext x; simp only [mem_nonemptyProds_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun F hFne hFsub _ ↦ absurd (Finset.subset_empty.mp hFsub) hFne.ne_empty

/-- The nonempty subset products of a singleton `{a}` form `{a}`. -/
@[to_additive (attr := simp) nonemptySums_singleton
  /-- The nonempty subset sums of a singleton `{a}` form `{a}`. -/]
lemma nonemptyProds_singleton (a : M) : ({a} : Finset M).nonemptyProds = {a} := by
  ext x; simp only [mem_nonemptyProds_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨F, hFne, hFsub, rfl⟩
    rw [(Finset.subset_singleton_iff.mp hFsub).resolve_left hFne.ne_empty, Finset.prod_singleton]
  · rintro rfl
    exact ⟨{x}, Finset.singleton_nonempty x, Subset.rfl, Finset.prod_singleton _ _⟩

/-- Every element of `S` belongs to `S.nonemptyProds`. -/
@[to_additive mem_nonemptySums_of_mem
  /-- Every element of `S` belongs to `S.nonemptySums`. -/]
lemma mem_nonemptyProds_of_mem {S : Finset M} {a : M} (ha : a ∈ S) : a ∈ S.nonemptyProds :=
  ⟨{a}, Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr ha, Finset.prod_singleton _ _⟩

/-- Monotonicity of `Finset.nonemptyProds` under finset inclusion. -/
@[to_additive nonemptySums_mono
  /-- Monotonicity of `Finset.nonemptySums` under finset inclusion. -/]
lemma nonemptyProds_mono {S T : Finset M} (hST : S ⊆ T) : S.nonemptyProds ⊆ T.nonemptyProds :=
  fun _ ⟨F, hFne, hFS, hF⟩ ↦ ⟨F, hFne, hFS.trans hST, hF⟩

/-- For every `S : Finset M`, the set `S.nonemptyProds` is finite. -/
@[to_additive nonemptySums_finite
  /-- For every `S : Finset M`, the set `S.nonemptySums` is finite. -/]
lemma nonemptyProds_finite (S : Finset M) : S.nonemptyProds.Finite :=
  ((S.powerset.finite_toSet).image (fun F : Finset M ↦ ∏ s ∈ F, s)).subset
    fun _ ⟨F, _, hFS, hF⟩ ↦ ⟨F, Finset.mem_powerset.mpr hFS, hF⟩

end NonemptyProdsAndSums

section PNatNonemptySums

/-- The set of positive-integer sums of nonempty subsets of `S : Finset ℕ+`. -/
def pnatNonemptySums (S : Finset ℕ+) : Set ℕ+ :=
  {x : ℕ+ | ∃ F : Finset ℕ+, F.Nonempty ∧ F ⊆ S ∧ (x : ℕ) = ∑ s ∈ F, (s : ℕ)}

/-- Definitional unfolding of `Finset.pnatNonemptySums`. -/
lemma pnatNonemptySums_def (S : Finset ℕ+) :
    S.pnatNonemptySums =
      {x : ℕ+ | ∃ F : Finset ℕ+, F.Nonempty ∧ F ⊆ S ∧ (x : ℕ) = ∑ s ∈ F, (s : ℕ)} := by rfl

/-- Membership characterization for `Finset.pnatNonemptySums`. -/
@[simp, grind =]
lemma mem_pnatNonemptySums_iff {S : Finset ℕ+} {x : ℕ+} :
    x ∈ S.pnatNonemptySums ↔
      ∃ F : Finset ℕ+, F.Nonempty ∧ F ⊆ S ∧ (x : ℕ) = ∑ s ∈ F, (s : ℕ) := Iff.rfl

/-- The empty finset in `ℕ+` has no nonempty subset sums. -/
@[simp]
lemma pnatNonemptySums_empty : (∅ : Finset ℕ+).pnatNonemptySums = ∅ := by
  ext x
  simp only [mem_pnatNonemptySums_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun F hFne hFsub _ ↦ absurd (Finset.subset_empty.mp hFsub) hFne.ne_empty

/-- The nonempty subset sums of a singleton `{a} : Finset ℕ+` form `{a}`. -/
@[simp]
lemma pnatNonemptySums_singleton (a : ℕ+) : ({a} : Finset ℕ+).pnatNonemptySums = {a} := by
  ext x; simp only [mem_pnatNonemptySums_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨F, hFne, hFsub, hxF⟩
    rw [(Finset.subset_singleton_iff.mp hFsub).resolve_left hFne.ne_empty, sum_singleton] at hxF
    exact PNat.eq hxF
  · rintro rfl
    exact ⟨{x}, Finset.singleton_nonempty x, Subset.rfl, (sum_singleton _ _).symm⟩

/-- Every element of `S : Finset ℕ+` belongs to `S.pnatNonemptySums`. -/
lemma mem_pnatNonemptySums_of_mem {S : Finset ℕ+} {a : ℕ+} (ha : a ∈ S) :
    a ∈ S.pnatNonemptySums :=
  ⟨{a}, Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr ha, (sum_singleton _ _).symm⟩

/-- Monotonicity of `Finset.pnatNonemptySums` under finset inclusion. -/
lemma pnatNonemptySums_mono {S T : Finset ℕ+} (hST : S ⊆ T) :
    S.pnatNonemptySums ⊆ T.pnatNonemptySums :=
  fun _ ⟨F, hFne, hFS, hF⟩ ↦ ⟨F, hFne, hFS.trans hST, hF⟩

private lemma filter_image_eq_of_subset_image {α β : Type*} [DecidableEq β]
    {f : α → β} {S : Finset α} {G : Finset β} (hGS : G ⊆ S.image f) :
    (S.filter fun s ↦ f s ∈ G).image f = G := by
  ext y; simp only [mem_image, mem_filter]
  exact ⟨fun ⟨_, ⟨_, h⟩, hy⟩ ↦ hy ▸ h, fun hy ↦
    let ⟨s, hsS, hsy⟩ := mem_image.mp (hGS hy); ⟨s, ⟨hsS, hsy.symm ▸ hy⟩, hsy⟩⟩

/-- Image of `Finset.pnatNonemptySums` along `PNat.val : ℕ+ → ℕ` equals the natural-number nonempty
subset sums of `S.image PNat.val`. -/
theorem image_val_pnatNonemptySums (S : Finset ℕ+) :
    (PNat.val : ℕ+ → ℕ) '' S.pnatNonemptySums = (S.image PNat.val).nonemptySums := by
  ext n; simp only [Set.mem_image, mem_pnatNonemptySums_iff, mem_nonemptySums_iff]
  constructor
  · rintro ⟨x, ⟨F, hFne, hFS, hxF⟩, rfl⟩
    refine ⟨F.image PNat.val, hFne.image _, image_subset_image hFS, ?_⟩
    rw [sum_image (fun _ _ _ _ h ↦ PNat.coe_injective h), hxF]
  · rintro ⟨G, ⟨m, hmG⟩, hGS, hGn⟩
    let F : Finset ℕ+ := S.filter fun s ↦ (s : ℕ) ∈ G
    have hFimg : F.image PNat.val = G := filter_image_eq_of_subset_image hGS
    have hFne : F.Nonempty := by
      obtain ⟨s, hsF, _⟩ := mem_image.mp (hFimg.symm ▸ hmG); exact ⟨s, hsF⟩
    have hsum : ∑ s ∈ F, (s : ℕ) = n := by
      rw [← hGn, ← hFimg, sum_image (fun _ _ _ _ h ↦ PNat.coe_injective h)]
    exact ⟨⟨n, hsum ▸ sum_pos (fun s _ ↦ s.pos) hFne⟩, ⟨F, hFne, filter_subset _ S, hsum.symm⟩, rfl⟩

/-- For every `S : Finset ℕ+`, the set `S.pnatNonemptySums` is finite. -/
lemma pnatNonemptySums_finite (S : Finset ℕ+) : S.pnatNonemptySums.Finite :=
  ((S.image PNat.val).nonemptySums_finite.preimage PNat.coe_injective.injOn).subset fun x hx ↦ by
    rw [Set.mem_preimage, ← image_val_pnatNonemptySums]; exact Set.mem_image_of_mem _ hx

/-- Left multiplication by `a : ℕ+` commutes with `Finset.pnatNonemptySums`. -/
theorem pnatNonemptySums_image_mul_left (a : ℕ+) (S : Finset ℕ+) :
    (S.image (a * ·)).pnatNonemptySums = (a * ·) '' S.pnatNonemptySums := by
  have hinj : Function.Injective (a * · : ℕ+ → ℕ+) := fun _ _ h ↦ mul_left_cancel h
  ext x; simp only [mem_pnatNonemptySums_iff, Set.mem_image]
  constructor
  · rintro ⟨G, ⟨t, htG⟩, hGS, hxG⟩
    let F : Finset ℕ+ := S.filter fun s ↦ a * s ∈ G
    have hFimg : F.image (a * ·) = G := filter_image_eq_of_subset_image hGS
    have hFne : F.Nonempty := by
      obtain ⟨s, hsF, _⟩ := mem_image.mp (hFimg.symm ▸ htG); exact ⟨s, hsF⟩
    let y : ℕ+ := ⟨∑ s ∈ F, (s : ℕ), sum_pos (fun s _ ↦ s.pos) hFne⟩
    refine ⟨y, ⟨F, hFne, filter_subset _ S, rfl⟩, PNat.eq ?_⟩
    rw [hxG, ← hFimg, sum_image (fun _ _ _ _ h ↦ hinj h), PNat.mul_coe]
    change (a : ℕ) * ∑ s ∈ F, (s : ℕ) = ∑ s ∈ F, ((a * s : ℕ+) : ℕ)
    rw [mul_sum]
    exact sum_congr rfl fun s _ ↦ (PNat.mul_coe a s).symm
  · rintro ⟨y, ⟨F, hFne, hFS, hyF⟩, rfl⟩
    refine ⟨F.image (a * ·), hFne.image _, image_subset_image hFS, ?_⟩
    rw [sum_image (fun _ _ _ _ h ↦ hinj h), PNat.mul_coe, hyF, mul_sum]
    exact sum_congr rfl fun s _ ↦ (PNat.mul_coe a s).symm

/-- If every element of `S : Finset ℕ+` strictly exceeds `M`, then every element of
`S.pnatNonemptySums` strictly exceeds `M`. -/
theorem lt_of_mem_pnatNonemptySums {S : Finset ℕ+} {M : ℕ} (hS : ∀ s ∈ S, M < (s : ℕ))
    {x : ℕ+} (hx : x ∈ S.pnatNonemptySums) : M < (x : ℕ) := by
  obtain ⟨F, ⟨s₀, hs₀⟩, hFS, hxF⟩ := mem_pnatNonemptySums_iff.mp hx
  exact hxF ▸ lt_of_lt_of_le (hS s₀ (hFS hs₀))
    (single_le_sum (f := PNat.val) (fun _ _ ↦ Nat.zero_le _) hs₀)

/-- Every element of `S.pnatNonemptySums` is bounded above by `∑ s ∈ S, (s : ℕ)`. -/
theorem le_sum_of_mem_pnatNonemptySums {S : Finset ℕ+} {x : ℕ+} (hx : x ∈ S.pnatNonemptySums) :
    (x : ℕ) ≤ ∑ s ∈ S, (s : ℕ) := by
  obtain ⟨F, _, hFS, hxF⟩ := mem_pnatNonemptySums_iff.mp hx
  exact hxF ▸ sum_le_sum_of_subset hFS

end PNatNonemptySums

end Finset

namespace Combinatorics

section ProdOfSums

private lemma val_prod_pnat {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  rw [← PNat.coe_coeMonoidHom, map_prod]

/-- Given a family `S : ℕ → Finset ℕ+` of blocks and a finite set `F : Finset ℕ+`, the blockwise
product of sums `∏ᶠ i, (∑ s ∈ S i ∩ F, s)` over all blocks `S i` intersecting `F`. -/
noncomputable def prodOfSums (S : ℕ → Finset ℕ+) (F : Finset ℕ+) : ℕ+ :=
  ∏ᶠ i : ℕ, if h : (S i ∩ F).Nonempty then
    Nat.toPNat (∑ s ∈ S i ∩ F, (s : ℕ)) (Finset.sum_pos (fun s _ ↦ s.pos) h)
  else 1

/-- Definitional unfolding of `Combinatorics.prodOfSums`. -/
lemma prodOfSums_def (S : ℕ → Finset ℕ+) (F : Finset ℕ+) :
    prodOfSums S F =
      ∏ᶠ i : ℕ, if h : (S i ∩ F).Nonempty then
        Nat.toPNat (∑ s ∈ S i ∩ F, (s : ℕ)) (Finset.sum_pos (fun s _ ↦ s.pos) h)
      else 1 := by rfl

/-- The blockwise product of sums of the empty set is `1`. -/
@[simp]
lemma prodOfSums_empty (S : ℕ → Finset ℕ+) : prodOfSums S ∅ = 1 := by
  rw [prodOfSums_def]
  exact (finprod_congr fun i ↦ by simp only [Finset.inter_empty, Finset.not_nonempty_empty,
    ↓reduceDIte]).trans finprod_one

private lemma hasFiniteMulSupport_prodOfSums_term {S : ℕ → Finset ℕ+}
    (hdis : Pairwise (Disjoint on S)) (F : Finset ℕ+) :
    Function.HasFiniteMulSupport (fun i : ℕ ↦ if h : (S i ∩ F).Nonempty then
      Nat.toPNat (∑ s ∈ S i ∩ F, (s : ℕ)) (Finset.sum_pos (fun s _ ↦ s.pos) h) else 1) := by
  have hfin : {i : ℕ | (S i ∩ F).Nonempty}.Finite := by
    have hsub : {i : ℕ | (S i ∩ F).Nonempty} ⊆ ⋃ s ∈ (F : Set ℕ+), {i : ℕ | s ∈ S i} := by
      intro i ⟨s, hs⟩; rw [Finset.mem_inter] at hs; exact Set.mem_iUnion₂.mpr ⟨s, hs.2, hs.1⟩
    refine (F.finite_toSet.biUnion fun s _ ↦ ?_).subset hsub
    exact Set.Subsingleton.finite fun i hi j hj ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hdis hne) hi hj
  refine hfin.subset fun i hi ↦ ?_
  rw [Function.mem_mulSupport] at hi
  by_contra hne
  change ¬ (S i ∩ F).Nonempty at hne
  exact hi (by simp only [hne, ↓reduceDIte])

/-- If a finite index set `I : Finset ℕ` contains all indices `i` for which `S i ∩ F` is nonempty,
then `Combinatorics.prodOfSums S F` reduces to the finite product over `I`. -/
theorem prodOfSums_eq_prod {S : ℕ → Finset ℕ+} {F : Finset ℕ+} {I : Finset ℕ}
    (hI : ∀ i : ℕ, (S i ∩ F).Nonempty → i ∈ I) :
    prodOfSums S F =
      ∏ i ∈ I, if h : (S i ∩ F).Nonempty then
        Nat.toPNat (∑ s ∈ S i ∩ F, (s : ℕ)) (Finset.sum_pos (fun s _ ↦ s.pos) h)
      else 1 := by
  rw [prodOfSums_def]
  refine finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_
  rw [Function.mem_mulSupport] at hi
  by_contra hnot
  have hne : ¬ (S i ∩ F).Nonempty := fun hne ↦ hnot (hI i hne)
  exact hi (by simp only [hne, ↓reduceDIte])

/-- For pairwise disjoint blocks `S` and a nonempty subset `F ⊆ S i`, `Combinatorics.prodOfSums S F`
reduces to the single block sum `∑ s ∈ F, (s : ℕ)`. -/
theorem prodOfSums_eq_sum_of_subset {S : ℕ → Finset ℕ+} (hdis : Pairwise (Disjoint on S))
    {i : ℕ} {F : Finset ℕ+} (hF : F.Nonempty) (hFS : F ⊆ S i) :
    (prodOfSums S F : ℕ) = ∑ s ∈ F, (s : ℕ) := by
  have hI : ∀ j : ℕ, (S j ∩ F).Nonempty → j ∈ ({i} : Finset ℕ) := fun j ⟨s, hs⟩ ↦ by
    rw [Finset.mem_inter] at hs; rw [Finset.mem_singleton]
    by_contra hji; exact Finset.disjoint_left.mp (hdis hji) hs.1 (hFS hs.2)
  have hinter : S i ∩ F = F := Finset.inter_eq_right.mpr hFS
  rw [prodOfSums_eq_prod hI, Finset.prod_singleton]
  split_ifs with h
  · simp [Nat.toPNat, hinter]
  · exact absurd (hinter.symm ▸ hF) h

/-- Multiplicativity of `Combinatorics.prodOfSums` across two finite sets touching disjoint sets of
blocks from a pairwise disjoint family `S`. -/
theorem prodOfSums_union_of_disjoint {S : ℕ → Finset ℕ+} (hdis : Pairwise (Disjoint on S))
    {F₁ F₂ : Finset ℕ+} (hsep : ∀ i : ℕ, ¬ ((S i ∩ F₁).Nonempty ∧ (S i ∩ F₂).Nonempty)) :
    prodOfSums S (F₁ ∪ F₂) = prodOfSums S F₁ * prodOfSums S F₂ := by
  rw [prodOfSums_def, prodOfSums_def, prodOfSums_def,
    ← finprod_mul_distrib (hasFiniteMulSupport_prodOfSums_term hdis F₁)
      (hasFiniteMulSupport_prodOfSums_term hdis F₂)]
  refine finprod_congr fun i ↦ ?_
  have hunion : S i ∩ (F₁ ∪ F₂) = (S i ∩ F₁) ∪ (S i ∩ F₂) := Finset.inter_union_distrib_left _ _ _
  by_cases h1 : (S i ∩ F₁).Nonempty
  · have h2 : ¬ (S i ∩ F₂).Nonempty := fun h2 ↦ hsep i ⟨h1, h2⟩
    have h2e : S i ∩ F₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
    have h12 : S i ∩ (F₁ ∪ F₂) = S i ∩ F₁ := by rw [hunion, h2e, Finset.union_empty]
    have h12ne : (S i ∩ (F₁ ∪ F₂)).Nonempty := h12.symm ▸ h1
    simp only [h12ne, h1, h2, ↓reduceDIte, mul_one]
    exact PNat.eq (by simp [Nat.toPNat, h12])
  · by_cases h2 : (S i ∩ F₂).Nonempty
    · have h1e : S i ∩ F₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      have h12 : S i ∩ (F₁ ∪ F₂) = S i ∩ F₂ := by rw [hunion, h1e, Finset.empty_union]
      have h12ne : (S i ∩ (F₁ ∪ F₂)).Nonempty := h12.symm ▸ h2
      simp only [h12ne, h1, h2, ↓reduceDIte, one_mul]
      exact PNat.eq (by simp [Nat.toPNat, h12])
    · have h1e : S i ∩ F₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      have h2e : S i ∩ F₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
      have h12ne : ¬ (S i ∩ (F₁ ∪ F₂)).Nonempty := by
        rw [hunion, h1e, h2e, Finset.empty_union]; exact Finset.not_nonempty_empty
      simp only [h12ne, h1, h2, ↓reduceDIte, mul_one]

/-- Exact evaluation of `Combinatorics.prodOfSums` on an indexed union `I.biUnion H` of nonempty
sub-blocks `H i ⊆ S i` inside a pairwise disjoint family `S`. -/
theorem prodOfSums_biUnion {S : ℕ → Finset ℕ+} (hdis : Pairwise (Disjoint on S))
    (I : Finset ℕ) (H : ℕ → Finset ℕ+) (hH : ∀ i ∈ I, (H i).Nonempty ∧ H i ⊆ S i) :
    prodOfSums S (I.biUnion H) =
      ∏ i ∈ I.attach,
        Nat.toPNat (∑ s ∈ H i.val, (s : ℕ)) (Finset.sum_pos (fun s _ ↦ s.pos)
            (hH i.val i.property).1) := by
  have hI : ∀ i : ℕ, (S i ∩ I.biUnion H).Nonempty → i ∈ I := fun i ⟨s, hs⟩ ↦ by
    rw [Finset.mem_inter, Finset.mem_biUnion] at hs
    obtain ⟨hsSi, j, hjI, hsHj⟩ := hs
    by_contra hiI
    exact Finset.disjoint_left.mp (hdis fun (h : i = j) ↦ hiI (h ▸ hjI)) hsSi ((hH j hjI).2 hsHj)
  rw [prodOfSums_eq_prod hI, ← Finset.prod_attach I]
  refine Finset.prod_congr rfl fun ⟨i, hiI⟩ _ ↦ ?_
  have hinter : S i ∩ I.biUnion H = H i := by
    ext s; simp only [Finset.mem_inter, Finset.mem_biUnion]
    refine ⟨fun ⟨hsSi, j, hjI, hsHj⟩ ↦ ?_, fun hsHi ↦ ⟨(hH i hiI).2 hsHi, i, hiI, hsHi⟩⟩
    by_cases hij : i = j
    · exact hij ▸ hsHj
    · exact absurd ((hH j hjI).2 hsHj) (Finset.disjoint_left.mp (hdis hij) hsSi)
  split_ifs with h
  · exact PNat.eq (by simp [Nat.toPNat, hinter])
  · exact absurd (hinter.symm ▸ (hH i hiI).1) h

/-- Natural-number value of `Combinatorics.prodOfSums` on an indexed union `I.biUnion H` of
nonempty sub-blocks `H i ⊆ S i`. -/
theorem val_prodOfSums_biUnion {S : ℕ → Finset ℕ+} (hdis : Pairwise (Disjoint on S))
    (I : Finset ℕ) (H : ℕ → Finset ℕ+) (hH : ∀ i ∈ I, (H i).Nonempty ∧ H i ⊆ S i) :
    (prodOfSums S (I.biUnion H) : ℕ) = ∏ i ∈ I, ∑ s ∈ H i, (s : ℕ) := by
  rw [prodOfSums_biUnion hdis I H hH, val_prod_pnat]
  exact Finset.prod_attach I fun i ↦ ∑ s ∈ H i, (s : ℕ)

end ProdOfSums

end Combinatorics

/-! ### 2. Minimal Multiplicative Left-Ideal Tails and Finite Sums in Piecewise Syndetic Sets -/

namespace Ultrafilter

/-- Every ultrafilter `p` belonging to a minimal multiplicative left ideal `L` of `Ultrafilter ℕ+`
contains the upper tail `{n : ℕ+ | M < n}` for every `M : ℕ+`. -/
theorem mem_Ioi_of_isMinimalMulLeftIdeal {L : Set (Ultrafilter ℕ+)}
    (hL : Ultrafilter.IsMinimalMulLeftIdeal L) {p : Ultrafilter ℕ+} (hp : p ∈ L) (M : ℕ+) :
    {n : ℕ+ | M < n} ∈ p := by
  let J : Set (Ultrafilter ℕ+) := basicSet {n : ℕ+ | M < n}
  have hJ : IsMulLeftIdeal J := isMulLeftIdeal_iff.mpr <| by
    refine ⟨⟨pure (M + 1), mem_basicSet_iff.mpr (by change M < M + 1; exact PNat.lt_add_right M 1)⟩,
      fun q r hr ↦ ?_⟩
    rw [mem_basicSet_iff] at hr ⊢; rw [mem_betaMul]
    have hu : {x : ℕ+ | {y : ℕ+ | x * y ∈ {n : ℕ+ | M < n}} ∈ r} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Filter.mem_of_superset hr fun y hy ↦
        (PNat.coe_lt_coe M (x * y)).mp (lt_of_lt_of_le ((PNat.coe_lt_coe M y).mpr hy)
          (Nat.le_mul_of_pos_left (y : ℕ) x.pos))
    rw [hu]; exact Filter.univ_mem
  have hLJ : IsMulLeftIdeal (L ∩ J) := isMulLeftIdeal_iff.mpr <| by
    refine ⟨⟨betaMul (pure (M + 1)) p, hL.betaMul_mem (pure (M + 1)) hp, ?_⟩,
      fun q r hr ↦ ⟨hL.betaMul_mem q hr.1, hJ.betaMul_mem q hr.2⟩⟩
    rw [mem_basicSet_iff, betaMul_pure_left, Ultrafilter.mem_map]
    have hu : ((M + 1) * ·) ⁻¹' {n : ℕ+ | M < n} = Set.univ := Set.eq_univ_of_forall fun y ↦
      (PNat.coe_lt_coe M ((M + 1) * y)).mp (lt_of_lt_of_le (Nat.lt_succ_self (M : ℕ))
        (Nat.le_mul_of_pos_right ((M : ℕ) + 1) y.pos))
    rw [hu]; exact Filter.univ_mem
  exact mem_basicSet_iff.mp ((hL.eq_of_subset Set.inter_subset_left hLJ ▸ hp).2)

end Ultrafilter

namespace Set

/-- Every multiplicatively piecewise syndetic subset `C ⊆ ℕ+` contains all nonempty subset sums of
a `k`-element finset `S : Finset ℕ+` whose elements all strictly exceed `M`. -/
theorem IsSemigroupPiecewiseSyndetic.exists_finset_pnatNonemptySums_subset_gt {C : Set ℕ+}
    (hC : Set.IsSemigroupPiecewiseSyndetic C) (k M : ℕ) :
    ∃ S : Finset ℕ+, S.card = k ∧ (∀ s ∈ S, M < (s : ℕ)) ∧ S.pnatNonemptySums ⊆ C := by
  classical
  let B : Set ℕ+ := {n : ℕ+ | (n : ℕ) ≤ M}
  have hC' : IsSemigroupPiecewiseSyndetic (C \ B) :=
    hC.diff_finite ((Set.finite_Iic M).preimage PNat.coe_injective.injOn)
  obtain ⟨F, hT⟩ := isSemigroupPiecewiseSyndetic_iff.mp hC'
  have hFne : F.Nonempty := by
    by_contra hFe
    rw [Finset.not_nonempty_iff_eq_empty.mp hFe] at hT
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hT
    exact not_isThickSet_empty hT
  obtain ⟨t₀, ht₀⟩ := hFne
  obtain ⟨N, _, hFolk⟩ := Combinatorics.exists_folkman_bound_fin (κ := F) k
  obtain ⟨a, ha⟩ := isThickSet_iff.mp hT ((Finset.range N).image Nat.succPNat)
  have hcover : ∀ (m : ℕ) (hm1 : 1 ≤ m), m ≤ N →
      ∃ t : F, t.val * (Nat.toPNat m hm1 * a) ∈ C \ B := fun m hm1 hmN ↦ by
    have hmH : Nat.toPNat m hm1 ∈ (Finset.range N).image Nat.succPNat :=
      Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
        PNat.eq (by change m - 1 + 1 = m; omega)⟩
    obtain ⟨t, htF, hta⟩ := Set.mem_iUnion₂.mp (ha (Nat.toPNat m hm1) hmH)
    exact ⟨⟨t, htF⟩, mem_leftPreimageSet_iff.mp hta⟩
  let col : ℕ → F := fun m ↦
    if hm : 1 ≤ m ∧ m ≤ N then (hcover m hm.1 hm.2).choose else ⟨t₀, ht₀⟩
  obtain ⟨t, x, hx_pos, hx_mono, hsum⟩ := hFolk col
  let g : Fin k → ℕ+ := fun j ↦ Nat.toPNat (x j) (hx_pos j) * (t.val * a)
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦
    hx_mono.injective (congrArg PNat.val (mul_right_cancel heq))
  let S : Finset ℕ+ := Finset.univ.image g
  have hSsub : S.pnatNonemptySums ⊆ C \ B := by
    intro y hy
    obtain ⟨G, ⟨s₀, hs₀G⟩, hGS, hyG⟩ := Finset.mem_pnatNonemptySums_iff.mp hy
    let I : Finset (Fin k) := Finset.univ.filter fun j ↦ g j ∈ G
    have hIimg : I.image g = G := by
      ext s; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hjG, h⟩ ↦ h ▸ hjG, fun hsG ↦
        let ⟨j, _, hj⟩ := Finset.mem_image.mp (hGS hsG); ⟨j, hj.symm ▸ hsG, hj⟩⟩
    have hIne : I.Nonempty := by
      obtain ⟨j, hjI, _⟩ := Finset.mem_image.mp (hIimg.symm ▸ hs₀G); exact ⟨j, hjI⟩
    set m : ℕ := ∑ j ∈ I, x j
    have hm1 : 1 ≤ m := Finset.sum_pos (fun j _ ↦ hx_pos j) hIne
    obtain ⟨hmN, hcm⟩ := hsum I hIne
    have hspec : t.val * (Nat.toPNat m hm1 * a) ∈ C \ B := by
      have hmN' : m ≤ N := hmN
      have h := (hcover m hm1 hmN').choose_spec
      have hcol : col m = (hcover m hm1 hmN').choose := by simp [col, hm1, hmN']
      rwa [← hcol, hcm] at h
    have hyeq : y = t.val * (Nat.toPNat m hm1 * a) := PNat.eq <| by
      rw [hyG, ← hIimg, Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h), PNat.mul_coe, PNat.mul_coe]
      have hg_val : ∀ j ∈ I, (g j : ℕ) = x j * ((t.val : ℕ) * (a : ℕ)) := fun j _ ↦ by
        dsimp only [g]; rw [PNat.mul_coe, PNat.mul_coe]; rfl
      rw [Finset.sum_congr rfl hg_val, ← Finset.sum_mul]
      change m * ((t.val : ℕ) * (a : ℕ)) = (t.val : ℕ) * (m * (a : ℕ))
      ring
    exact hyeq ▸ hspec
  refine ⟨S, by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin],
    fun s hs ↦ ?_, hSsub.trans Set.sdiff_subset⟩
  have hsB : ¬ ((s : ℕ) ≤ M) := (hSsub (Finset.mem_pnatNonemptySums_of_mem hs)).2
  omega

/-- Every multiplicatively piecewise syndetic subset `C ⊆ ℕ+` contains all nonempty subset sums of
a `k`-element finset `S : Finset ℕ+`. -/
theorem IsSemigroupPiecewiseSyndetic.exists_finset_pnatNonemptySums_subset {C : Set ℕ+}
    (hC : Set.IsSemigroupPiecewiseSyndetic C) (k : ℕ) :
    ∃ S : Finset ℕ+, S.card = k ∧ S.pnatNonemptySums ⊆ C :=
  let ⟨S, hcard, _, hsub⟩ := hC.exists_finset_pnatNonemptySums_subset_gt k 0; ⟨S, hcard, hsub⟩

end Set

/-! ### 3. $\mathrm{IP}^*_r$ van der Waerden Theorem -/

namespace Set

/-- **$\mathrm{IP}^*_r$ van der Waerden theorem on `ℕ`**: for every additively piecewise syndetic
set `A ⊆ ℕ` and every `k : ℕ`, there exists `n : ℕ` such that every `S : Finset ℕ` of size at least
`n` contains a nonempty subset sum `d ∈ S.nonemptySums` for which
`⋂ i ∈ Finset.range (k + 1), Set.leftAddPreimageSet (i * d) A` remains additively piecewise
syndetic. -/
theorem IsAddSemigroupPiecewiseSyndetic.exists_ip_vdw_nat {A : Set ℕ}
    (hA : Set.IsAddSemigroupPiecewiseSyndetic A) (k : ℕ) :
    ∃ n : ℕ, ∀ S : Finset ℕ, n ≤ S.card →
      ∃ d ∈ S.nonemptySums,
        Set.IsAddSemigroupPiecewiseSyndetic
          (⋂ i ∈ Finset.range (k + 1), Set.leftAddPreimageSet (i * d) A) := by
  classical
  obtain ⟨F, hT⟩ := isAddSemigroupPiecewiseSyndetic_iff.mp hA
  set T : Set ℕ := ⋃ t ∈ F, leftAddPreimageSet t A
  obtain ⟨n, hHJ⟩ := Combinatorics.Line.exists_fin_mono_line (Fin (k + 1)) F
  refine ⟨n, fun S hnS ↦ ?_⟩
  let g : Fin n → ℕ := fun j ↦ (S.equivFin.symm (Fin.castLE hnS j)).val
  have hg_mem : ∀ j : Fin n, g j ∈ S := fun j ↦ (S.equivFin.symm (Fin.castLE hnS j)).property
  have hg_inj : Function.Injective g :=
    Subtype.val_injective.comp (S.equivFin.symm.injective.comp (Fin.castLE_injective hnS))
  let φ : (Fin n → Fin (k + 1)) → ℕ := fun w ↦ ∑ j : Fin n, (w j).val * g j
  let T' : Set ℕ := ⋂ w : Fin n → Fin (k + 1), leftAddPreimageSet (φ w) T
  have hT'_thick : IsAddThickSet T' := by
    obtain ⟨L, hL, hLT⟩ := isAddThickSet_iff_exists_isMinimalAddLeftIdeal_subset.mp hT
    refine isAddThickSet_iff_exists_isMinimalAddLeftIdeal_subset.mpr ⟨L, hL, fun p hpL ↦
      Filter.iInter_mem.mpr fun w ↦ ?_⟩
    have hTw := hLT _ (hL.ultraAdd_mem (pure (φ w)) hpL)
    rwa [Ultrafilter.ultraAdd_pure_left, Ultrafilter.mem_map, ← leftAddPreimageSet_eq_preimage]
      at hTw
  have : Finite (Combinatorics.Line (Fin (k + 1)) (Fin n)) :=
    Finite.of_injective Combinatorics.Line.idxFun fun l₁ l₂ h ↦ by cases l₁; cases l₂; cases h; rfl
  let : Fintype (F × Combinatorics.Line (Fin (k + 1)) (Fin n)) := Fintype.ofFinite _
  let active : Combinatorics.Line (Fin (k + 1)) (Fin n) → Finset (Fin n) :=
    fun l ↦ Finset.univ.filter fun j ↦ l.idxFun j = none
  let aLine : Combinatorics.Line (Fin (k + 1)) (Fin n) → ℕ :=
    fun l ↦ ∑ j ∈ (active l)ᶜ, ((l.idxFun j).map Fin.val).getD 0 * g j
  let dLine : Combinatorics.Line (Fin (k + 1)) (Fin n) → ℕ := fun l ↦ ∑ j ∈ active l, g j
  have hphi_line : ∀ (l : Combinatorics.Line (Fin (k + 1)) (Fin n)) (u : Fin (k + 1)),
      φ (l u) = aLine l + u.val * dLine l := fun l u ↦ by
    change ∑ j : Fin n, (l u j).val * g j = aLine l + u.val * dLine l
    rw [← Finset.sum_add_sum_compl (active l), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists.mp (by simpa [active] using hj)
      simp [← hv]
    · rw [Finset.sum_congr rfl fun j hj ↦ by rw [l.apply_none u j (Finset.mem_filter.mp hj).2],
        ← Finset.mul_sum]
  have hcov : T' ⊆ ⋃ p ∈ (Finset.univ : Finset (F × Combinatorics.Line (Fin (k + 1)) (Fin n))),
      leftAddPreimageSet (p.1.val + aLine p.2)
        (⋂ i ∈ Finset.range (k + 1), leftAddPreimageSet (i * dLine p.2) A) := fun x hx ↦ by
    have hex : ∀ w : Fin n → Fin (k + 1), ∃ t : F, t.val + (φ w + x) ∈ A := fun w ↦ by
      obtain ⟨t, htF, htx⟩ := Set.mem_iUnion₂.mp
        (mem_leftAddPreimageSet_iff.mp (Set.mem_iInter.mp hx w))
      exact ⟨⟨t, htF⟩, mem_leftAddPreimageSet_iff.mp htx⟩
    choose C hC using hex
    obtain ⟨l, t, hlt⟩ := hHJ C
    refine Set.mem_iUnion₂.mpr ⟨(t, l), Finset.mem_univ _, ?_⟩
    rw [mem_leftAddPreimageSet_iff, Set.mem_iInter₂]
    intro i hi
    have hmem := hC (l ⟨i, Finset.mem_range.mp hi⟩)
    rw [hlt _, hphi_line] at hmem
    rw [mem_leftAddPreimageSet_iff]
    exact (show i * dLine l + (t.val + aLine l + x) =
        t.val + (aLine l + i * dLine l + x) by omega) ▸
      hmem
  obtain ⟨⟨t, l⟩, _, hps⟩ :=
    exists_isAddSemigroupPiecewiseSyndetic_of_biUnion_eq
      hT'_thick.isAddSemigroupPiecewiseSyndetic hcov
  refine ⟨dLine l, Finset.mem_nonemptySums_iff.mpr ⟨(active l).image g, ?_, ?_,
    Finset.sum_image fun _ _ _ _ h ↦ hg_inj h⟩,
    (hps.mono Set.inter_subset_right).of_leftAddPreimageSet⟩
  · obtain ⟨j₀, hj₀⟩ := l.proper
    exact Finset.Nonempty.image ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩ g
  · intro s hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hg_mem j

/-- **$\mathrm{IP}^*_r$ van der Waerden theorem on `ℕ+`**: for every additively piecewise syndetic
set `A ⊆ ℕ+` and every `k : ℕ`, there exists `n : ℕ` such that every `S : Finset ℕ+` of size at
least `n` contains a nonempty subset sum `d ∈ S.pnatNonemptySums` for which
`A ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ k), Set.leftAddPreimageSet (i * d) A` remains additively piecewise
syndetic. -/
theorem IsAddSemigroupPiecewiseSyndetic.exists_ip_vdw_pnat {A : Set ℕ+}
    (hA : Set.IsAddSemigroupPiecewiseSyndetic A) (k : ℕ) :
    ∃ n : ℕ, ∀ S : Finset ℕ+, n ≤ S.card →
      ∃ d ∈ S.pnatNonemptySums,
        Set.IsAddSemigroupPiecewiseSyndetic
          (A ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ k), Set.leftAddPreimageSet (i * d) A) := by
  classical
  obtain ⟨n, hn⟩ := (isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val.mp hA).exists_ip_vdw_nat k
  refine ⟨n, fun S hnS ↦ ?_⟩
  obtain ⟨d₀, hd₀, hps⟩ := hn (S.image PNat.val)
    (by rwa [Finset.card_image_of_injective S PNat.coe_injective])
  rw [← Finset.image_val_pnatNonemptySums] at hd₀
  obtain ⟨d, hdS, rfl⟩ := hd₀
  have hpre : (PNat.val : ℕ+ → ℕ) ⁻¹'
      (⋂ i ∈ Finset.range (k + 1), leftAddPreimageSet (i * (d : ℕ)) ((PNat.val : ℕ+ → ℕ) '' A)) =
      A ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ k), leftAddPreimageSet (i * d) A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, Finset.mem_range, mem_leftAddPreimageSet_iff,
      Set.mem_inter_iff]
    refine ⟨fun hx ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨hxA, hxi⟩ i hi ↦ ?_⟩
    · obtain ⟨y, hyA, hyx⟩ := hx 0 (Nat.succ_pos k)
      exact PNat.coe_injective (by simpa using hyx) ▸ hyA
    · obtain ⟨y, hyA, hyx⟩ := hx (i : ℕ) (Nat.lt_succ_of_le hi)
      exact (PNat.eq hyx : y = i * d + x) ▸ hyA
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact ⟨x, hxA, by simp⟩
      · exact ⟨Nat.toPNat i hipos * d + x, hxi (Nat.toPNat i hipos) (Nat.le_of_lt_succ hi), rfl⟩
  exact ⟨d, hdS, hpre ▸ isAddSemigroupPiecewiseSyndetic_preimage_val_pnat_iff.mpr hps⟩

end Set

/-! ### 4. Product-of-Sums Hindman Theorems and Equal Sum-Product -/

namespace Ultrafilter

private lemma prodOfSums_dichotomy_step {L : Set (Ultrafilter ℕ+)}
    (hL : Ultrafilter.IsMinimalMulLeftIdeal L) {e : Ultrafilter ℕ+} (heL : e ∈ L)
    (he : Ultrafilter.IsUltraMulIdempotent e) {A B : Set ℕ+} (hBe : B ∈ e)
    {k M Bnd : ℕ} {PA PB : Finset ℕ+} (hMBnd : M ≤ Bnd)
    (hPA : ∀ u ∈ PA, u ∈ A ∧ Set.leftPreimageSet u A ∈ e)
    (hPB : ∀ u ∈ PB, u ∈ B ∧ Set.leftPreimageSet u B ∈ e) :
    ∃ st' : Finset ℕ+ × Finset ℕ+ × Finset ℕ+ × ℕ,
      (st'.1.card = k ∧ (∀ s ∈ st'.1, M < (s : ℕ)) ∧ M ≤ st'.2.2.2 ∧
        (∑ s ∈ st'.1, (s : ℕ)) ≤ st'.2.2.2 ∧
        (∀ u ∈ st'.2.1, u ∈ A ∧ Set.leftPreimageSet u A ∈ e) ∧
        (∀ u ∈ st'.2.2.1, u ∈ B ∧ Set.leftPreimageSet u B ∈ e)) ∧
      (∀ s ∈ st'.1, Bnd < (s : ℕ)) ∧ Bnd ≤ st'.2.2.2 ∧ PA ⊆ st'.2.1 ∧
      (∀ u ∈ PA, ∀ y ∈ st'.1.pnatNonemptySums, u * y ∈ st'.2.1) ∧ PB ⊆ st'.2.2.1 ∧
      (∀ y ∈ st'.1.pnatNonemptySums, y ∈ st'.2.2.1) ∧
      (∀ u ∈ PB, ∀ y ∈ st'.1.pnatNonemptySums, u * y ∈ st'.2.2.1) := by
  classical
  let E : Set ℕ+ := B ∩ (⋂ u ∈ PA, Set.leftPreimageSet u A) ∩ (⋂ u ∈ PB, Set.leftPreimageSet u B)
  have hEe : E ∈ e := Filter.inter_mem
    (Filter.inter_mem hBe ((Filter.biInter_finset_mem PA).mpr fun u hu ↦ (hPA u hu).2))
    ((Filter.biInter_finset_mem PB).mpr fun u hu ↦ (hPB u hu).2)
  have hps := Set.isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL heL
    (Filter.inter_mem hEe (he.mem_setOf_leftPreimageSet_mem hEe))
  obtain ⟨S', hcard', hgt', hsub'⟩ := hps.exists_finset_pnatNonemptySums_subset_gt k Bnd
  let D : Finset ℕ+ := S'.pnatNonemptySums_finite.toFinset
  let hmemD := fun y ↦ S'.pnatNonemptySums_finite.mem_toFinset (a := y)
  have hmul_pre : ∀ (u y : ℕ+) (X : Set ℕ+),
      Set.leftPreimageSet y (Set.leftPreimageSet u X) = Set.leftPreimageSet (u * y) X :=
    fun u y X ↦ by ext z; simp [Set.mem_leftPreimageSet_iff, mul_assoc]
  refine ⟨(S', PA ∪ (PA ×ˢ D).image (fun q ↦ q.1 * q.2),
      PB ∪ D ∪ (PB ×ˢ D).image (fun q ↦ q.1 * q.2), max Bnd (∑ s ∈ S', (s : ℕ))),
    ⟨hcard', fun s hs ↦ lt_of_le_of_lt hMBnd (hgt' s hs),
      le_trans hMBnd (le_max_left _ _), le_max_right _ _, ?_, ?_⟩,
    hgt', le_max_left _ _, Finset.subset_union_left,
    fun u hu y hy ↦ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, y), Finset.mem_product.mpr ⟨hu, (hmemD y).mpr hy⟩, rfl⟩),
    Finset.subset_union_left.trans Finset.subset_union_left,
    fun y hy ↦ Finset.mem_union_left _ (Finset.mem_union_right _ ((hmemD y).mpr hy)),
    fun u hu y hy ↦ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, y), Finset.mem_product.mpr ⟨hu, (hmemD y).mpr hy⟩, rfl⟩)⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with hwPA | hwImg
    · exact hPA w hwPA
    · obtain ⟨⟨u, y⟩, huy, rfl⟩ := Finset.mem_image.mp hwImg
      obtain ⟨huPA, hyD⟩ := Finset.mem_product.mp huy
      obtain ⟨hyE, hyEe⟩ := hsub' ((hmemD y).mp hyD)
      exact ⟨Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hyE.1.2 u huPA),
        hmul_pre u y A ▸ Filter.mem_of_superset hyEe fun z hz ↦
          Set.mem_iInter₂.mp (Set.mem_leftPreimageSet_iff.mp hz).1.2 u huPA⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hwImg
    · rcases Finset.mem_union.mp hw1 with hwPB | hwD
      · exact hPB w hwPB
      · obtain ⟨hyE, hyEe⟩ := hsub' ((hmemD w).mp hwD)
        exact ⟨hyE.1.1, Filter.mem_of_superset hyEe fun z hz ↦
          (Set.mem_leftPreimageSet_iff.mp hz).1.1⟩
    · obtain ⟨⟨u, y⟩, huy, rfl⟩ := Finset.mem_image.mp hwImg
      obtain ⟨huPB, hyD⟩ := Finset.mem_product.mp huy
      obtain ⟨hyE, hyEe⟩ := hsub' ((hmemD y).mp hyD)
      exact ⟨Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hyE.2 u huPB),
        hmul_pre u y B ▸ Filter.mem_of_superset hyEe fun z hz ↦
          Set.mem_iInter₂.mp (Set.mem_leftPreimageSet_iff.mp hz).2 u huPB⟩

/-- **Two-ultrafilter minimal-left-ideal product-of-sums dichotomy**: given a minimal multiplicative
left ideal `L` of `Ultrafilter ℕ+`, a multiplicative idempotent `e ∈ L`, an ultrafilter `p ∈ L`,
sets `A ∈ p` and `B ∈ e`, a block-size sequence `f : ℕ → ℕ`, and a lower bound `M : ℕ`, there
exists a strictly separated sequence `S : ℕ → Finset ℕ+` with `(S i).card = f i` and all elements
strictly exceeding `M` such that every nonempty `F ⊆ ⋃ i, S i` satisfies `prodOfSums S F ∈ A` when
`S 0 ∩ F` is nonempty and `prodOfSums S F ∈ B` when `S 0` and `F` are disjoint. -/
theorem IsMinimalMulLeftIdeal.exists_prodOfSums_dichotomy_gt {L : Set (Ultrafilter ℕ+)}
    (hL : Ultrafilter.IsMinimalMulLeftIdeal L) {e p : Ultrafilter ℕ+} (heL : e ∈ L)
    (he : Ultrafilter.IsUltraMulIdempotent e) (hpL : p ∈ L) {A B : Set ℕ+} (hAp : A ∈ p)
    (hBe : B ∈ e) (f : ℕ → ℕ) (M : ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      (∀ i, (S i).card = f i) ∧
      (∀ i, ∀ s ∈ S i, M < (s : ℕ)) ∧
      (∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ y ∈ S j, x < y) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ A) ∧
        (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ B) := by
  classical
  have hpe : betaMul p e = p := betaMul_eq_self_of_mem_isMinimalMulLeftIdeal hL hpL heL he
  let Good (n : ℕ) (st : Finset ℕ+ × Finset ℕ+ × Finset ℕ+ × ℕ) : Prop :=
    st.1.card = f n ∧ (∀ s ∈ st.1, M < (s : ℕ)) ∧ M ≤ st.2.2.2 ∧
    (∑ s ∈ st.1, (s : ℕ)) ≤ st.2.2.2 ∧
    (∀ u ∈ st.2.1, u ∈ A ∧ Set.leftPreimageSet u A ∈ e) ∧
    (∀ u ∈ st.2.2.1, u ∈ B ∧ Set.leftPreimageSet u B ∈ e)
  have hbase_ex : ∃ st : Finset ℕ+ × Finset ℕ+ × Finset ℕ+ × ℕ,
      Good 0 st ∧ ∀ x ∈ st.1.pnatNonemptySums, x ∈ st.2.1 := by
    have hps := Set.isSemigroupPiecewiseSyndetic_of_mem_of_isMinimalMulLeftIdeal hL hpL
      (Filter.inter_mem hAp (mem_setOf_leftPreimageSet_mem_of_betaMul_eq hpe hAp))
    obtain ⟨S₀, hcard₀, hgt₀, hsub₀⟩ := hps.exists_finset_pnatNonemptySums_subset_gt (f 0) M
    refine ⟨(S₀, S₀.pnatNonemptySums_finite.toFinset, ∅, max M (∑ s ∈ S₀, (s : ℕ))),
      ⟨hcard₀, hgt₀, le_max_left _ _, le_max_right _ _,
        fun u hu ↦ hsub₀ (S₀.pnatNonemptySums_finite.mem_toFinset.mp hu), by simp⟩,
      fun x hx ↦ S₀.pnatNonemptySums_finite.mem_toFinset.mpr hx⟩
  have hstep_ex : ∀ (n : ℕ) (st : Finset ℕ+ × Finset ℕ+ × Finset ℕ+ × ℕ), Good n st →
      ∃ st' : Finset ℕ+ × Finset ℕ+ × Finset ℕ+ × ℕ, Good (n + 1) st' ∧
        (∀ s ∈ st'.1, st.2.2.2 < (s : ℕ)) ∧ st.2.2.2 ≤ st'.2.2.2 ∧ st.2.1 ⊆ st'.2.1 ∧
        (∀ u ∈ st.2.1, ∀ y ∈ st'.1.pnatNonemptySums, u * y ∈ st'.2.1) ∧ st.2.2.1 ⊆ st'.2.2.1 ∧
        (∀ y ∈ st'.1.pnatNonemptySums, y ∈ st'.2.2.1) ∧
        (∀ u ∈ st.2.2.1, ∀ y ∈ st'.1.pnatNonemptySums, u * y ∈ st'.2.2.1) :=
    fun n ⟨_, _, _, _⟩ ⟨_, _, hMBnd, _, hPA, hPB⟩ ↦
      prodOfSums_dichotomy_step hL heL he hBe (k := f (n + 1)) hMBnd hPA hPB
  let seq : (n : ℕ) → {st : Finset ℕ+ × Finset ℕ+ × Finset ℕ+ × ℕ // Good n st} :=
    Nat.rec ⟨hbase_ex.choose, hbase_ex.choose_spec.1⟩ fun n ih ↦
      ⟨(hstep_ex n ih.val ih.property).choose, (hstep_ex n ih.val ih.property).choose_spec.1⟩
  let S : ℕ → Finset ℕ+ := fun n ↦ (seq n).val.1
  let PA : ℕ → Finset ℕ+ := fun n ↦ (seq n).val.2.1
  let PB : ℕ → Finset ℕ+ := fun n ↦ (seq n).val.2.2.1
  let Bnd : ℕ → ℕ := fun n ↦ (seq n).val.2.2.2
  have hrel : ∀ n : ℕ, (∀ s ∈ S (n + 1), Bnd n < (s : ℕ)) ∧ Bnd n ≤ Bnd (n + 1) ∧
      PA n ⊆ PA (n + 1) ∧ (∀ u ∈ PA n, ∀ y ∈ (S (n + 1)).pnatNonemptySums, u * y ∈ PA (n + 1)) ∧
      PB n ⊆ PB (n + 1) ∧ (∀ y ∈ (S (n + 1)).pnatNonemptySums, y ∈ PB (n + 1)) ∧
      (∀ u ∈ PB n, ∀ y ∈ (S (n + 1)).pnatNonemptySums, u * y ∈ PB (n + 1)) :=
    fun n ↦ (hstep_ex n (seq n).val (seq n).property).choose_spec.2
  have hBnd_mono : Monotone Bnd := monotone_nat_of_le_succ fun n ↦ (hrel n).2.1
  have hord : ∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ y ∈ S j, x < y := by
    intro i j hij x hx y hy
    have hj : j = (j - 1) + 1 := by omega
    have hxle : (x : ℕ) ≤ Bnd i :=
      le_trans (Finset.le_sum_of_mem_pnatNonemptySums hx) (seq i).property.2.2.2.1
    exact (PNat.coe_lt_coe x y).mp
      (lt_of_le_of_lt (le_trans hxle (hBnd_mono (by omega))) ((hrel (j - 1)).1 y (hj ▸ hy)))
  have hdis : Pairwise (Disjoint on S) := fun i j hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro s hsi hsj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hord i j hlt s (Finset.mem_pnatNonemptySums_of_mem hsi) s hsj).false
    · exact (hord j i hgt s (Finset.mem_pnatNonemptySums_of_mem hsj) s hsi).false
  have hind : ∀ (n : ℕ) (F : Finset ℕ+), F.Nonempty → (∀ s ∈ F, ∃ i ≤ n, s ∈ S i) →
      ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ PA n) ∧
      (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ PB n) := by
    intro n; induction n with
    | zero =>
      intro F hFne hFcov
      have hFS0 : F ⊆ S 0 := fun s hs ↦
        let ⟨i, hi0, hsi⟩ := hFcov s hs; Nat.eq_zero_of_le_zero hi0 ▸ hsi
      refine ⟨fun _ ↦ hbase_ex.choose_spec.2 _ (Finset.mem_pnatNonemptySums_iff.mpr
        ⟨F, hFne, hFS0, Combinatorics.prodOfSums_eq_sum_of_subset hdis hFne hFS0⟩),
        fun hd0 ↦ let ⟨s, hs⟩ := hFne; absurd hs (Finset.disjoint_left.mp hd0 (hFS0 hs))⟩
    | succ n ih =>
      intro F hFne hFcov
      let F₁ : Finset ℕ+ := F \ S (n + 1); let F₂ : Finset ℕ+ := S (n + 1) ∩ F
      have hFu : F = F₁ ∪ F₂ := by
        ext s; simp only [F₁, F₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hF₁c : ∀ s ∈ F₁, ∃ i ≤ n, s ∈ S i := fun s hs ↦ by
        obtain ⟨hsF, hsnot⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨i, hin, hsi⟩ := hFcov s hsF
        have hine : i ≠ n + 1 := fun h ↦ hsnot (h ▸ hsi)
        exact ⟨i, by omega, hsi⟩
      have hS0 : S 0 ∩ F = S 0 ∩ F₁ := by
        ext s; simp only [F₁, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨h0, hF⟩ ↦ ⟨h0, hF, Finset.disjoint_left.mp (hdis (Nat.succ_ne_zero n).symm) h0⟩,
          fun ⟨h0, hF, _⟩ ↦ ⟨h0, hF⟩⟩
      have hsep : ∀ i : ℕ, ¬ ((S i ∩ F₁).Nonempty ∧ (S i ∩ F₂).Nonempty) := by
        rintro i ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩; rw [Finset.mem_inter] at hs₁ hs₂
        by_cases hi : i = n + 1
        · exact (Finset.mem_sdiff.mp hs₁.2).2 (hi ▸ hs₁.1)
        · exact Finset.disjoint_left.mp (hdis hi) hs₂.1 (Finset.inter_subset_left hs₂.2)
      rcases F₂.eq_empty_or_nonempty with hF₂e | hF₂ne
      · have hFeq : F = F₁ := by rw [hFu, hF₂e, Finset.union_empty]
        obtain ⟨hA1, hB1⟩ := ih F₁ (hFeq ▸ hFne) hF₁c
        exact ⟨fun h0 ↦ hFeq ▸ (hrel n).2.2.1 (hA1 (hFeq ▸ h0)),
          fun hd0 ↦ hFeq ▸ (hrel n).2.2.2.2.1 (hB1 (hFeq ▸ hd0))⟩
      · have hpos2 : Combinatorics.prodOfSums S F₂ ∈ (S (n + 1)).pnatNonemptySums :=
          Finset.mem_pnatNonemptySums_iff.mpr ⟨F₂, hF₂ne, Finset.inter_subset_left,
            Combinatorics.prodOfSums_eq_sum_of_subset hdis hF₂ne Finset.inter_subset_left⟩
        rcases F₁.eq_empty_or_nonempty with hF₁e | hF₁ne
        · have hFeq : F = F₂ := by rw [hFu, hF₁e, Finset.empty_union]
          refine ⟨fun h0 ↦ ?_, fun _ ↦ hFeq ▸ (hrel n).2.2.2.2.2.1 _ hpos2⟩
          rw [hS0, hF₁e, Finset.inter_empty] at h0; exact absurd h0 Finset.not_nonempty_empty
        · have hmul : Combinatorics.prodOfSums S F =
              Combinatorics.prodOfSums S F₁ * Combinatorics.prodOfSums S F₂ :=
            hFu ▸ Combinatorics.prodOfSums_union_of_disjoint hdis hsep
          obtain ⟨hA1, hB1⟩ := ih F₁ hF₁ne hF₁c
          refine ⟨fun h0 ↦ hmul ▸ (hrel n).2.2.2.1 _ (hA1 (hS0 ▸ h0)) _ hpos2, fun hd0 ↦ ?_⟩
          have hd0' : Disjoint (S 0) F₁ := by
            rwa [Finset.disjoint_iff_inter_eq_empty, ← hS0, ← Finset.disjoint_iff_inter_eq_empty]
          exact hmul ▸ (hrel n).2.2.2.2.2.2 _ (hB1 hd0') _ hpos2
  refine ⟨S, fun i ↦ (seq i).property.1, fun i ↦
      (seq i).property.2.1, hord, hdis, fun F hFne hFsub ↦ ?_⟩
  have hex : ∀ s : F, ∃ i : ℕ, s.val ∈ S i := fun s ↦ by
    simpa only [Set.mem_iUnion, Finset.mem_coe] using hFsub s.property
  choose idx hidx using hex
  let N : ℕ := Finset.univ.sup idx
  obtain ⟨hAm, hBm⟩ := hind N F hFne fun s hs ↦
    ⟨idx ⟨s, hs⟩, Finset.le_sup (f := idx) (Finset.mem_univ (⟨s, hs⟩ : F)), hidx ⟨s, hs⟩⟩
  exact ⟨fun h0 ↦ ((seq N).property.2.2.2.2.1 _ (hAm h0)).1,
    fun hd0 ↦ ((seq N).property.2.2.2.2.2 _ (hBm hd0)).1⟩

/-- Unbounded convenience form of `Ultrafilter.IsMinimalMulLeftIdeal.exists_prodOfSums_dichotomy_gt`
with lower bound `M = 0`. -/
theorem IsMinimalMulLeftIdeal.exists_prodOfSums_dichotomy {L : Set (Ultrafilter ℕ+)}
    (hL : Ultrafilter.IsMinimalMulLeftIdeal L) {e p : Ultrafilter ℕ+} (heL : e ∈ L)
    (he : Ultrafilter.IsUltraMulIdempotent e) (hpL : p ∈ L) {A B : Set ℕ+} (hAp : A ∈ p)
    (hBe : B ∈ e) (f : ℕ → ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      (∀ i, (S i).card = f i) ∧
      (∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ y ∈ S j, x < y) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ A) ∧
        (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ B) :=
  let ⟨S, hcard, _, hord, hdis, hmem⟩ :=
    hL.exists_prodOfSums_dichotomy_gt heL he hpL hAp hBe f 0
  ⟨S, hcard, hord, hdis, hmem⟩

end Ultrafilter

namespace Set

/-- **Central product-of-sums Hindman theorem with lower bound `M`**: every multiplicatively
central set `A ⊆ ℕ+` contains all blockwise products of sums of a strictly separated block sequence
`S : ℕ → Finset ℕ+` with `(S i).card = f i` and all elements strictly exceeding `M`. -/
theorem IsSemigroupCentral.exists_prodOfSums_subset_gt {A : Set ℕ+} (hA : Set.IsSemigroupCentral A)
    (f : ℕ → ℕ) (M : ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      (∀ i, (S i).card = f i) ∧
      (∀ i, ∀ s ∈ S i, M < (s : ℕ)) ∧
      (∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ y ∈ S j, x < y) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        Combinatorics.prodOfSums S F ∈ A := by
  obtain ⟨e, he_min, hAe⟩ := isSemigroupCentral_iff.mp hA
  obtain ⟨L, hL, heL, he⟩ := Ultrafilter.isMinimalUltraMulIdempotent_iff.mp he_min
  obtain ⟨S, hcard, hgt, hord, hdis, hmem⟩ :=
    hL.exists_prodOfSums_dichotomy_gt heL he heL hAe hAe f M
  refine ⟨S, hcard, hgt, hord, hdis, fun F hFne hFsub ↦ ?_⟩
  by_cases h0 : (S 0 ∩ F).Nonempty
  · exact (hmem F hFne hFsub).1 h0
  · exact (hmem F hFne hFsub).2
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h0))

/-- **Central product-of-sums Hindman theorem**: every multiplicatively central set `A ⊆ ℕ+`
contains all blockwise products of sums of a pairwise disjoint block sequence `S : ℕ → Finset ℕ+`
with `(S i).card = f i`. -/
theorem IsSemigroupCentral.exists_prodOfSums_subset {A : Set ℕ+} (hA : Set.IsSemigroupCentral A)
    (f : ℕ → ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      (∀ i, (S i).card = f i) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        Combinatorics.prodOfSums S F ∈ A :=
  let ⟨S, hcard, _, _, hdis, hmem⟩ := hA.exists_prodOfSums_subset_gt f 0
  ⟨S, hcard, hdis, hmem⟩

/-- **Equal sum-product configuration in central sets**: every multiplicatively central set
`A ⊆ ℕ+` contains finite sets `F` of size `m ≥ 1` and `G` of size `n ≥ 1` such that
`F.pnatNonemptySums ⊆ A`, `G.nonemptyProds ⊆ A`, and `∑ s ∈ F, (s : ℕ) = ((∏ g ∈ G, g : ℕ+) : ℕ)`.
-/
theorem IsSemigroupCentral.exists_finset_sum_eq_prod {A : Set ℕ+} (hA : Set.IsSemigroupCentral A)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ F G : Finset ℕ+, F.card = m ∧ G.card = n ∧
      F.pnatNonemptySums ⊆ A ∧ G.nonemptyProds ⊆ A ∧
      ∑ s ∈ F, (s : ℕ) = ((∏ g ∈ G, g : ℕ+) : ℕ) := by
  classical
  let f : ℕ → ℕ := fun i ↦ if i = 0 then m else 1
  obtain ⟨S, hcard, _, hord, hdis, hmem⟩ := hA.exists_prodOfSums_subset_gt f 0
  have hSne : ∀ i : ℕ, (S i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hcard i]; by_cases hi : i = 0 <;> simp [f, hi]; omega)
  let b : ℕ → ℕ+ := fun i ↦ ⟨∑ s ∈ S i, (s : ℕ), Finset.sum_pos (fun s _ ↦ s.pos) (hSne i)⟩
  have hb_mono : StrictMono b := fun i j hij ↦ by
    have hj0 : j ≠ 0 := by omega
    have hcj : (S j).card = 1 := by simp [hcard j, f, hj0]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcj
    have hbj : b j ∈ S j := by
      have : b j = c := PNat.eq (by simp [b, hc])
      rw [this, hc]; exact Finset.mem_singleton_self c
    exact hord i j hij (b i) (Finset.mem_pnatNonemptySums_iff.mpr ⟨S i, hSne i, Subset.rfl, rfl⟩)
      (b j) hbj
  let P : ℕ+ := ∏ i ∈ Finset.Ico 1 n, b i
  let F : Finset ℕ+ := (S 0).image (P * ·)
  let G : Finset ℕ+ := (Finset.range n).image b
  have hP_inj : Function.Injective (P * · : ℕ+ → ℕ+) := fun _ _ h ↦ mul_left_cancel h
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  refine ⟨F, G, by rw [Finset.card_image_of_injective _ hP_inj, hcard 0]; simp [f],
    by rw [Finset.card_image_of_injective _ hb_mono.injective, Finset.card_range], ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.pnatNonemptySums_image_mul_left] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨H, hHne, hHS, huH⟩ := Finset.mem_pnatNonemptySums_iff.mp hu
    let H' : ℕ → Finset ℕ+ := fun i ↦ if i = 0 then H else S i
    have hH' : ∀ i ∈ Finset.range n, (H' i).Nonempty ∧ H' i ⊆ S i := fun i _ ↦ by
      by_cases hi : i = 0
      · subst hi; exact ⟨hHne, hHS⟩
      · simp [H', hi, hSne i]
    let K : Finset ℕ+ := (Finset.range n).biUnion H'
    have hKne : K.Nonempty := let ⟨s, hs⟩ := hHne;
      ⟨s, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hn, by simpa [H'] using hs⟩⟩
    have hKsub : (K : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) := fun s hs ↦ by
      obtain ⟨i, hi, hsHi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hs)
      exact Set.mem_iUnion.mpr ⟨i, (hH' i hi).2 hsHi⟩
    have hval : Combinatorics.prodOfSums S K = P * u := PNat.eq <| by
      rw [Combinatorics.val_prodOfSums_biUnion hdis (Finset.range n) H' hH', hrange,
        Finset.prod_insert (by simp), PNat.mul_coe, ← PNat.coe_coeMonoidHom, map_prod]
      simp only [PNat.coe_coeMonoidHom, H', ite_true, ← huH]
      rw [Nat.mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [hi0, b]
    change P * u ∈ A
    exact hval ▸ hmem K hKne hKsub
  · intro x hx
    obtain ⟨G', ⟨g₀, hg₀⟩, hG'G, rfl⟩ := Finset.mem_nonemptyProds_iff.mp hx
    let J : Finset ℕ := (Finset.range n).filter fun i ↦ b i ∈ G'
    have hJimg : J.image b = G' := by
      ext g; simp only [J, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, h⟩, hg⟩ ↦ hg ▸ h, fun hg ↦
        let ⟨i, hi, hig⟩ := Finset.mem_image.mp (hG'G hg); ⟨i, ⟨hi, hig.symm ▸ hg⟩, hig⟩⟩
    have hKne : (J.biUnion S).Nonempty := by
      obtain ⟨i, hiJ, _⟩ := Finset.mem_image.mp (hJimg.symm ▸ hg₀)
      obtain ⟨s, hs⟩ := hSne i; exact ⟨s, Finset.mem_biUnion.mpr ⟨i, hiJ, hs⟩⟩
    have hKsub : ((J.biUnion S : Finset ℕ+) : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) := fun s hs ↦ by
      obtain ⟨i, _, hsSi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hs)
      exact Set.mem_iUnion.mpr ⟨i, hsSi⟩
    have hval : Combinatorics.prodOfSums S (J.biUnion S) = ∏ g ∈ G', g := PNat.eq <| by
      rw [Combinatorics.val_prodOfSums_biUnion hdis J S (fun i _ ↦ ⟨hSne i, Subset.rfl⟩),
        ← hJimg, Finset.prod_image (fun _ _ _ _ h ↦ hb_mono.injective h),
        ← PNat.coe_coeMonoidHom, map_prod]
      rfl
    exact hval ▸ hmem (J.biUnion S) hKne hKsub
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hP_inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hb_mono.injective h), hrange,
      Finset.prod_insert (by simp), PNat.mul_coe, Nat.mul_comm]
    change ∑ s ∈ S 0, ((P * s : ℕ+) : ℕ) = (P : ℕ) * ∑ s ∈ S 0, (s : ℕ)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ PNat.mul_coe P s

end Set

namespace Combinatorics

/-- **Monochromatic product-of-sums Hindman theorem**: for every finite coloring
`c : ℕ+ → κ` and block-size sequence `f : ℕ → ℕ`, there exist a color `col : κ` and a pairwise
disjoint block sequence `S : ℕ → Finset ℕ+` with `(S i).card = f i` such that
`Combinatorics.prodOfSums S F` receives color `col` for every nonempty finite `F ⊆ ⋃ i, S i`. -/
theorem exists_mono_prodOfSums {κ : Type*} [Finite κ] (c : ℕ+ → κ) (f : ℕ → ℕ) :
    ∃ (col : κ) (S : ℕ → Finset ℕ+),
      (∀ i, (S i).card = f i) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        c (Combinatorics.prodOfSums S F) = col := by
  obtain ⟨col, hcol⟩ := Set.exists_isSemigroupCentral_of_finite_cover c
  obtain ⟨S, hcard, hdis, hmem⟩ := hcol.exists_prodOfSums_subset f
  exact ⟨col, S, hcard, hdis, hmem⟩

/-! ### 5. Shared Moreira Step-Chain Algebra and Moreira's Theorem -/

section Moreira

private lemma step_chain_down {k m : ℕ} {A : ℕ → Set ℕ+} {y : ℕ → ℕ+}
    (hstep : A (m + 1) ⊆ (y m * ·) '' (A m ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ j ∈ Finset.range m, (y j : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y m) (A m)))
    {z : ℕ+} (hz : y m * z ∈ A (m + 1)) (f : ℕ)
    (hf : f ≤ k * ∏ j ∈ Finset.range m, (y j : ℕ) ^ 2) :
    (⟨(z : ℕ) + f * (y m : ℕ), Nat.add_pos_left z.pos _⟩ : ℕ+) ∈ A m := by
  obtain ⟨z', hz', hmul⟩ := hstep hz
  rw [mul_left_cancel hmul] at hz'
  rcases Nat.eq_zero_or_pos f with rfl | hfpos
  · exact (PNat.eq (by simp) : z = ⟨(z : ℕ) + 0 * (y m : ℕ), Nat.add_pos_left z.pos _⟩) ▸ hz'.1
  · let fp : ℕ+ := ⟨f, hfpos⟩
    have hmem : fp * y m + z ∈ A m :=
      Set.mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp hz'.2 fp hf)
    have heq : fp * y m + z = ⟨(z : ℕ) + f * (y m : ℕ), Nat.add_pos_left z.pos _⟩ :=
      PNat.eq (Nat.add_comm _ _)
    exact heq ▸ hmem

private lemma prod_Ico_le_prod_range (y : ℕ → ℕ+) (a m : ℕ) :
    ∏ s ∈ Finset.Ico a m, (y s : ℕ) ≤ ∏ s ∈ Finset.range m, (y s : ℕ) :=
  Finset.prod_le_prod_of_subset_of_one_le
    (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) (fun s _ _ ↦ (y s).pos)

/-- **Moreira step-chain propagation algebra**: given a step-chain `(A, y)` satisfying the
multiplicative-dilation and bounded-shift inclusion `hstep`, a strictly increasing index map
`c : Fin n → ℕ` (`1 ≤ n`), and a top-level witness
`x0 * ∏_{s ∈ [c 0, c (n - 1))} y s ∈ A (c (n - 1))`, every Moreira linear-multiplicative
combination for `i : Fin n` and `d : Fin n → ℕ` bounded by `k` belongs to `A (c i)`. -/
theorem moreira_config_mem_of_step_chain {k : ℕ} {A : ℕ → Set ℕ+} {y : ℕ → ℕ+}
    (hstep : ∀ m : ℕ, A (m + 1) ⊆ (y m * ·) '' (A m ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ j ∈ Finset.range m, (y j : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y m) (A m)))
    {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc : StrictMono c) {x0 : ℕ+}
    (hx0 : x0 * (∏ s ∈ Finset.Ico (c ⟨0, hn⟩)
      (c ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩), y s) ∈
        A (c ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩))
    (i : Fin n) (d : Fin n → ℕ) (hd : ∀ j, d j ≤ k) :
    let x : Fin n → ℕ+ := fun r ↦
      if r.val = 0 then x0
      else ∏ s ∈ Finset.Ico (c ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.isLt⟩) (c r), y s
    ⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
        ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ),
      Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ ∈ A (c i) := by
  intro x
  let zero : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hprefix : ∀ r : Fin n,
      ∏ j ∈ Finset.univ.filter (· ≤ r), x j = x0 * ∏ s ∈ Finset.Ico (c zero) (c r), y s := by
    rintro ⟨r, hr⟩; induction r with
    | zero =>
      have hf : Finset.univ.filter (· ≤ (⟨0, hr⟩ : Fin n)) = {zero} := by
        ext ⟨j, hj⟩; simp [Fin.le_def, Fin.ext_iff, zero]
      rw [hf, Finset.prod_singleton, Finset.Ico_self, Finset.prod_empty, mul_one]; simp [x, zero]
    | succ r ih =>
      let r0 : Fin n := ⟨r, Nat.lt_of_succ_lt hr⟩; let r1 : Fin n := ⟨r + 1, hr⟩
      have hf : Finset.univ.filter (· ≤ r1) = insert r1 (Finset.univ.filter (· ≤ r0)) := by
        ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, r0, r1]; omega
      rw [hf, Finset.prod_insert (by simp [Fin.le_def, r0, r1]), ih r0.isLt]
      have hxr1 : x r1 = ∏ s ∈ Finset.Ico (c r0) (c r1), y s := by simp [x, r0, r1]
      rw [hxr1, mul_comm (∏ s ∈ Finset.Ico (c r0) (c r1), y s), mul_assoc,
        Finset.prod_Ico_consecutive y (hc.monotone (show zero ≤ r0 from Nat.zero_le _))
          (hc.monotone (show r0 ≤ r1 from Nat.le_succ _))]
  let P : ℕ → ℕ → ℕ := fun a b ↦ ∏ s ∈ Finset.Ico a b, (y s : ℕ)
  have hP_pos : ∀ a b : ℕ, 0 < P a b := fun a b ↦ Finset.prod_pos fun s _ ↦ (y s).pos
  let W : ℕ → ℕ+ := fun m ↦
    ⟨(x0 : ℕ) * P (c zero) m +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < c j), d j * P (c i) m * (x j : ℕ),
      Nat.add_pos_left (Nat.mul_pos x0.pos (hP_pos (c zero) m)) _⟩
  have hcilast : c i ≤ c last := hc.monotone (show i ≤ last by change i.val ≤ n - 1; omega)
  have hczero : c zero ≤ c i := hc.monotone (show zero ≤ i from Nat.zero_le _)
  have hind : ∀ t : ℕ, t ≤ c last - c i → W (c last - t) ∈ A (c last - t) := by
    intro t; induction t with
    | zero =>
      intro _; simp only [Nat.sub_zero]
      have hemp : Finset.univ.filter (fun j : Fin n ↦ c last < c j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        exact hc.monotone (show j ≤ last by change j.val ≤ n - 1; omega)
      have heq : x0 * ∏ s ∈ Finset.Ico (c zero) (c last), y s = W (c last) := PNat.eq <| by
        change ((x0 * ∏ s ∈ Finset.Ico (c zero) (c last), y s : ℕ+) : ℕ) =
          (x0 : ℕ) * P (c zero) (c last) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ c last < c j),
              d j * P (c i) (c last) * (x j : ℕ)
        rw [hemp, Finset.sum_empty, Nat.add_zero, PNat.mul_coe, val_prod_pnat]
      exact heq ▸ hx0
    | succ t iht =>
      intro ht
      set m : ℕ := c last - (t + 1)
      have hm_succ : m + 1 = c last - t := by omega
      have hci_m : c i ≤ m := by omega
      have hcz_m : c zero ≤ m := le_trans hczero hci_m
      have hWm1 : W (m + 1) ∈ A (m + 1) := hm_succ ▸ iht (by omega)
      have hP_succ : ∀ a : ℕ, a ≤ m → P a (m + 1) = P a m * (y m : ℕ) :=
        fun a ham ↦ Finset.prod_Ico_succ_top ham fun s ↦ (y s : ℕ)
      have hmul_sum : ∀ S : Finset (Fin n),
          (y m : ℕ) * ((x0 : ℕ) * P (c zero) m + ∑ j ∈ S, d j * P (c i) m * (x j : ℕ)) =
          (x0 : ℕ) * P (c zero) (m + 1) + ∑ j ∈ S, d j * P (c i) (m + 1) * (x j : ℕ) := fun S ↦ by
        rw [Nat.mul_add, Finset.mul_sum, hP_succ (c zero) hcz_m, hP_succ (c i) hci_m]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
      by_cases hex : ∃ j₀ : Fin n, c j₀ = m + 1
      · obtain ⟨j₀, hj₀⟩ := hex
        have hj₀_ne : j₀.val ≠ 0 := by have : i.val < j₀.val := hc.lt_iff_lt.mp (by omega); omega
        let j₀' : Fin n := ⟨j₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j₀.isLt⟩
        have hcj₀'_le : c j₀' ≤ m := by
          have : c j₀' < c j₀ := hc (show j₀' < j₀ by change j₀.val - 1 < j₀.val; omega); omega
        have hxj₀ : (x j₀ : ℕ) = P (c j₀') m * (y m : ℕ) := by
          change ((if j₀.val = 0 then x0 else ∏ s ∈ Finset.Ico (c j₀') (c j₀), y s : ℕ+) : ℕ) = _
          simp only [hj₀_ne, ite_false, val_prod_pnat, hj₀]
          exact hP_succ (c j₀') hcj₀'_le
        have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ m < c j) =
            insert j₀ (Finset.univ.filter (fun j : Fin n ↦ m + 1 < c j)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hmj
            rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmj) with heq | hlt
            · exact Or.inl (hc.injective (heq.symm.trans hj₀.symm))
            · exact Or.inr hlt
          · rintro (rfl | hlt) <;> omega
        let Z : ℕ+ := ⟨(x0 : ℕ) * P (c zero) m +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 < c j),
              d j * P (c i) m * (x j : ℕ),
          Nat.add_pos_left (Nat.mul_pos x0.pos (hP_pos (c zero) m)) _⟩
        have hmulZ : y m * Z = W (m + 1) := PNat.eq (by rw [PNat.mul_coe]; exact hmul_sum _)
        let f : ℕ := d j₀ * P (c i) m * P (c j₀') m
        have hf : f ≤ k * ∏ s ∈ Finset.range m, (y s : ℕ) ^ 2 := by
          have hsq : (∏ s ∈ Finset.range m, (y s : ℕ)) * (∏ s ∈ Finset.range m, (y s : ℕ)) =
              ∏ s ∈ Finset.range m, (y s : ℕ) ^ 2 := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun s _ ↦ (sq _).symm
          calc f = d j₀ * (P (c i) m * P (c j₀') m) := Nat.mul_assoc _ _ _
            _ ≤ k * ((∏ s ∈ Finset.range m, (y s : ℕ)) * (∏ s ∈ Finset.range m, (y s : ℕ))) :=
              Nat.mul_le_mul (hd j₀) (Nat.mul_le_mul (prod_Ico_le_prod_range y (c i) m)
                (prod_Ico_le_prod_range y (c j₀') m))
            _ = k * ∏ s ∈ Finset.range m, (y s : ℕ) ^ 2 := by rw [hsq]
        have heqW : (⟨(Z : ℕ) + f * (y m : ℕ), Nat.add_pos_left Z.pos _⟩ : ℕ+) = W m :=
            PNat.eq <| by
          change (x0 : ℕ) * P (c zero) m +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 < c j),
                d j * P (c i) m * (x j : ℕ) + f * (y m : ℕ) =
            (x0 : ℕ) * P (c zero) m +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < c j), d j * P (c i) m * (x j : ℕ)
          rw [hfilt_eq, Finset.sum_insert (by simp [hj₀]), hxj₀]; simp only [f]; ring
        exact heqW ▸ step_chain_down (hstep m) (hmulZ ▸ hWm1) f hf
      · have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ m < c j) =
            Finset.univ.filter (fun j : Fin n ↦ m + 1 < c j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hmj ↦ (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmj)).resolve_left
            fun h ↦ hex ⟨j, h.symm⟩, fun h ↦ by omega⟩
        have hmulW : y m * W m = W (m + 1) := PNat.eq <| by
          rw [PNat.mul_coe]; change (y m : ℕ) * ((x0 : ℕ) * P (c zero) m +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m < c j), d j * P (c i) m * (x j : ℕ)) = _
          rw [hfilt_eq]; exact hmul_sum _
        have heqW : (⟨(W m : ℕ) + 0 * (y m : ℕ), Nat.add_pos_left (W m).pos _⟩ : ℕ+) = W m :=
          PNat.eq (by simp)
        exact heqW ▸ step_chain_down (hstep m) (hmulW ▸ hWm1) 0 (Nat.zero_le _)
  have hci_mem : W (c i) ∈ A (c i) := by
    have hsub : c last - (c last - c i) = c i := Nat.sub_sub_self hcilast
    simpa only [hsub] using hind (c last - c i) le_rfl
  have hfinal : W (c i) = ⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
      ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ),
      Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ := PNat.eq <| by
    have hgt : Finset.univ.filter (fun j : Fin n ↦ c i < c j) = Finset.univ.filter (i < ·) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc.lt_iff_lt]
    change (x0 : ℕ) * P (c zero) (c i) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ c i < c j), d j * P (c i) (c i) * (x j : ℕ) =
      ((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
        ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ)
    rw [hprefix i, PNat.mul_coe, val_prod_pnat, hgt]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [P]
  exact hfinal ▸ hci_mem

private lemma exists_mul_prod_Ico_eq_of_step_chain {A : ℕ → Set ℕ+} {y : ℕ → ℕ+}
    (hdiv : ∀ m : ℕ, A (m + 1) ⊆ (y m * ·) '' A m) {a b : ℕ} (hab : a ≤ b) {u : ℕ+}
    (hu : u ∈ A b) : ∃ x0 : ℕ+, x0 * ∏ s ∈ Finset.Ico a b, y s = u := by
  induction b generalizing u with
  | zero => exact ⟨u, by rw [Nat.eq_zero_of_le_zero hab]; simp⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨u, by simp⟩
    · obtain ⟨v, hv, rfl⟩ := hdiv b hu
      obtain ⟨x0, hx0⟩ := ih (Nat.le_of_lt_succ hlt) hv
      refine ⟨x0, ?_⟩
      rw [Finset.prod_Ico_succ_top (Nat.le_of_lt_succ hlt), ← mul_assoc, hx0, mul_comm]

/-- **Moreira's theorem**: for every finite coloring `c : ℕ+ → κ`, length `n ≥ 1`, coefficient bound
`k : ℕ`, and lower bound `M : ℕ`, there exist a color `col : κ` and an injective tuple
`x : Fin n → ℕ+` with `M < (x i : ℕ)` for all `i` such that every Moreira combination
`(∏_{j ≤ i} x j) + ∑_{j > i} d j * x j` with `∀ j, d j ≤ k` receives color `col`. -/
theorem exists_mono_moreira_config {κ : Type*} [Finite κ] (c : ℕ+ → κ) {n : ℕ} (hn : 1 ≤ n)
    (k M : ℕ) :
    ∃ (col : κ) (x : Fin n → ℕ+),
      Function.Injective x ∧
      (∀ i, M < (x i : ℕ)) ∧
      ∀ (i : Fin n) (d : Fin n → ℕ), (∀ j, d j ≤ k) →
        c ⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ = col := by
  classical
  have hbase_ex : ∃ st : Set ℕ+ × κ × ℕ,
      Set.IsAddSemigroupPiecewiseSyndetic st.1 ∧ (∀ z ∈ st.1, c z = st.2.1) ∧ st.2.2 = 1 :=
    let ⟨col₀, hcol₀⟩ := Set.exists_isAddSemigroupPiecewiseSyndetic_of_finite_cover c
    ⟨({z : ℕ+ | c z = col₀}, col₀, 1), hcol₀, fun _ hz ↦ hz, rfl⟩
  have hstep_ex : ∀ (A : Set ℕ+), Set.IsAddSemigroupPiecewiseSyndetic A → ∀ P : ℕ,
      ∃ q : ℕ+ × Set ℕ+ × κ, max M P < (q.1 : ℕ) ∧ Set.IsAddSemigroupPiecewiseSyndetic q.2.1 ∧
        (∀ z ∈ q.2.1, c z = q.2.2) ∧ q.2.1 ⊆ (q.1 * ·) '' (A ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * P ^ 2), Set.leftAddPreimageSet (f * q.1) A) := by
    intro A hA P
    obtain ⟨N, hN⟩ := hA.exists_ip_vdw_pnat (k * P ^ 2)
    let L : ℕ := max M P
    let fS : ℕ → ℕ+ := fun t ↦ Nat.toPNat (L + 1 + t) (Nat.add_pos_left (Nat.succ_pos L) t)
    have hfS_inj : Function.Injective fS := fun t₁ t₂ h ↦ by
      have hval : L + 1 + t₁ = L + 1 + t₂ := congrArg PNat.val h
      omega
    obtain ⟨ym, hymS, hBps⟩ := hN ((Finset.range N).image fS)
      (by rw [Finset.card_image_of_injective _ hfS_inj, Finset.card_range])
    have hym_gt : L < (ym : ℕ) := Finset.lt_of_mem_pnatNonemptySums (fun s hs ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      change L < L + 1 + t; omega) hymS
    obtain ⟨col', hA'ps⟩ := Set.exists_isAddSemigroupPiecewiseSyndetic_inter_of_finite_cover
      ((Set.isAddSemigroupPiecewiseSyndetic_pnat_image_mul_left_iff ym).mpr hBps) c
    exact ⟨(ym, _, col'), hym_gt, hA'ps, fun _ hz ↦ hz.2, Set.inter_subset_left⟩
  let seq : ℕ → {st : Set ℕ+ × κ × ℕ //
      Set.IsAddSemigroupPiecewiseSyndetic st.1 ∧ ∀ z ∈ st.1, c z = st.2.1} :=
    Nat.rec ⟨hbase_ex.choose, hbase_ex.choose_spec.1, hbase_ex.choose_spec.2.1⟩ fun _ ih ↦
      let q := hstep_ex ih.val.1 ih.property.1 ih.val.2.2
      ⟨(q.choose.2.1, q.choose.2.2, ih.val.2.2 * (q.choose.1 : ℕ)),
        q.choose_spec.2.1, q.choose_spec.2.2.1⟩
  let A : ℕ → Set ℕ+ := fun m ↦ (seq m).val.1
  let colSeq : ℕ → κ := fun m ↦ (seq m).val.2.1
  let Pseq : ℕ → ℕ := fun m ↦ (seq m).val.2.2
  let y : ℕ → ℕ+ := fun m ↦ (hstep_ex (seq m).val.1 (seq m).property.1 (seq m).val.2.2).choose.1
  have hPseq : ∀ m : ℕ, Pseq m = ∏ j ∈ Finset.range m, (y j : ℕ) := by
    intro m; induction m with
    | zero => exact hbase_ex.choose_spec.2.2
    | succ m ih => rw [Finset.prod_range_succ, ← ih]
  have hy_gt : ∀ m : ℕ, max M (∏ j ∈ Finset.range m, (y j : ℕ)) < (y m : ℕ) := fun m ↦ by
    rw [← hPseq m]; exact (hstep_ex (seq m).val.1 (seq m).property.1 (seq m).val.2.2).choose_spec.1
  have hstep : ∀ m : ℕ, A (m + 1) ⊆ (y m * ·) '' (A m ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ j ∈ Finset.range m, (y j : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y m) (A m)) := fun m ↦ by
    have hsq : ∏ j ∈ Finset.range m, (y j : ℕ) ^ 2 = Pseq m ^ 2 := by
      rw [hPseq m, Finset.prod_pow]
    rw [hsq]
    exact (hstep_ex (seq m).val.1 (seq m).property.1 (seq m).val.2.2).choose_spec.2.2.2
  obtain ⟨col, hcol_ps⟩ := Set.exists_isAddSemigroupPiecewiseSyndetic_of_finite_cover colSeq
  have hcol_inf : {m : ℕ | colSeq m = col}.Infinite := hcol_ps.infinite
  let idx : Fin n → ℕ := fun r ↦ Nat.nth (fun m ↦ colSeq m = col) r.val
  have hidx_mono : StrictMono idx := fun _ _ hlt ↦ Nat.nth_strictMono hcol_inf hlt
  have hidx_col : ∀ r : Fin n, colSeq (idx r) = col :=
      fun r ↦ Nat.nth_mem_of_infinite hcol_inf r.val
  let zero : Fin n := ⟨0, hn⟩; let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let Ptop : ℕ+ := ∏ s ∈ Finset.Ico (idx zero) (idx last), y s
  let tailVal : Fin n → ℕ := fun r ↦ if r.val = 0 then 0 else
    ((∏ s ∈ Finset.Ico (idx ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.isLt⟩) (idx r),
      y s : ℕ+) : ℕ)
  let Bmax : ℕ := max M (Finset.univ.sup tailVal)
  have hAlast_inf : (A (idx last)).Infinite :=
    ((Set.isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val.mp
      (seq (idx last)).property.1).infinite).of_image PNat.val
  obtain ⟨u, huA, hu_not⟩ := (hAlast_inf.sdiff
    ((Set.finite_Iic (Bmax * (Ptop : ℕ))).preimage PNat.coe_injective.injOn)).nonempty
  obtain ⟨x0, hx0_eq⟩ := exists_mul_prod_Ico_eq_of_step_chain
    (fun m ↦ (hstep m).trans (Set.image_mono Set.inter_subset_left))
    (hidx_mono.monotone (show zero ≤ last from Nat.zero_le _)) huA
  have hx0_gt : Bmax < (x0 : ℕ) := by
    have hu_gt : Bmax * (Ptop : ℕ) < (u : ℕ) := by
      change ¬ ((u : ℕ) ≤ Bmax * (Ptop : ℕ)) at hu_not; omega
    have hval : (x0 : ℕ) * (Ptop : ℕ) = (u : ℕ) := by
      rw [← PNat.mul_coe]; exact congrArg PNat.val hx0_eq
    exact Nat.lt_of_mul_lt_mul_right (hval ▸ hu_gt)
  let x : Fin n → ℕ+ := fun r ↦ if r.val = 0 then x0 else
    ∏ s ∈ Finset.Ico (idx ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.isLt⟩) (idx r), y s
  have hx_lt_of_pos : ∀ {r₁ r₂ : Fin n}, r₁.val ≠ 0 → r₁ < r₂ → (x r₁ : ℕ) < (x r₂ : ℕ) := by
    intro r₁ r₂ hr₁ h12
    have hr₂ : r₂.val ≠ 0 := by have : r₁.val < r₂.val := h12; omega
    let r₁' : Fin n := ⟨r₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r₁.isLt⟩
    let r₂' : Fin n := ⟨r₂.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r₂.isLt⟩
    have hlt₂ : idx r₂' < idx r₂ := hidx_mono (show r₂' < r₂ by change r₂.val - 1 < r₂.val; omega)
    set m₂ : ℕ := idx r₂ - 1
    have hle1 : (x r₁ : ℕ) ≤ ∏ s ∈ Finset.range m₂, (y s : ℕ) := by
      change ((if r₁.val = 0 then x0 else ∏ s ∈ Finset.Ico (idx r₁') (idx r₁), y s : ℕ+) : ℕ) ≤ _
      simp only [hr₁, ite_false, val_prod_pnat]
      refine Finset.prod_le_prod_of_subset_of_one_le (fun s hs ↦ ?_) (fun s _ _ ↦ (y s).pos)
      have hs1 : s < idx r₁ := (Finset.mem_Ico.mp hs).2
      have h12' : idx r₁ ≤ idx r₂' := hidx_mono.monotone
        (by change r₁.val ≤ r₂.val - 1; have : r₁.val < r₂.val := h12; omega)
      exact Finset.mem_range.mpr (by omega)
    have hle2 : (y m₂ : ℕ) ≤ (x r₂ : ℕ) := by
      change _ ≤ ((if r₂.val = 0 then x0 else ∏ s ∈ Finset.Ico (idx r₂') (idx r₂), y s : ℕ+) : ℕ)
      simp only [hr₂, ite_false, val_prod_pnat]
      exact Finset.single_le_prod (f := fun s ↦ (y s : ℕ)) (fun s _ ↦ (y s).pos)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (hy_gt m₂)) hle2)
  have hx_inj : Function.Injective x := fun r₁ r₂ heq ↦ by
    by_contra hne; have hval : (x r₁ : ℕ) = (x r₂ : ℕ) := congrArg PNat.val heq
    by_cases h1 : r₁.val = 0
    · have h2 : r₂.val ≠ 0 := fun h2 ↦ hne (Fin.ext (h1.trans h2.symm))
      have hx1 : (x r₁ : ℕ) = (x0 : ℕ) := by simp [x, h1]
      have hx2 : (x r₂ : ℕ) ≤ Bmax := le_trans
        (by simpa [x, tailVal, h2] using Finset.le_sup (f := tailVal) (Finset.mem_univ r₂))
        (le_max_right _ _)
      omega
    · by_cases h2 : r₂.val = 0
      · have hx2 : (x r₂ : ℕ) = (x0 : ℕ) := by simp [x, h2]
        have hx1 : (x r₁ : ℕ) ≤ Bmax := le_trans
          (by simpa [x, tailVal, h1] using Finset.le_sup (f := tailVal) (Finset.mem_univ r₁))
          (le_max_right _ _)
        omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hx_lt_of_pos h1 hlt).ne hval
        · exact (hx_lt_of_pos h2 hgt).ne hval.symm
  refine ⟨col, x, hx_inj, fun r ↦ ?_, fun i d hd ↦
    ((seq (idx i)).property.2 _
      (moreira_config_mem_of_step_chain hstep hn hidx_mono (hx0_eq ▸ huA) i d hd)).trans
      (hidx_col i)⟩
  by_cases hr : r.val = 0
  · simp only [x, hr, ite_true]; exact lt_of_le_of_lt (le_max_left _ _) hx0_gt
  · let r' : Fin n := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.isLt⟩
    have hlt : idx r' < idx r := hidx_mono (show r' < r by change r.val - 1 < r.val; omega)
    change M < ((if r.val = 0 then x0 else ∏ s ∈ Finset.Ico (idx r') (idx r), y s : ℕ+) : ℕ)
    simp only [hr, ite_false, val_prod_pnat]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (hy_gt (idx r')))
      (Finset.single_le_prod (f := fun s ↦ (y s : ℕ)) (fun s _ ↦ (y s).pos)
        (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩))

end Moreira

end Combinatorics

/-! ### 6. `[Nontrivial]` Positive and Negative Separation Witnesses -/

section NonVacuityWitnesses

namespace Finset

/-- Positive and negative separation witnesses for `Finset.nonemptyProds` on `ℕ`: for `S = {2, 3}`,
`6 ∈ S.nonemptyProds` while neither the empty product `1` nor `5` lies in `S.nonemptyProds`. -/
theorem exists_nontrivial_nonemptyProds_witness :
    (6 : ℕ) ∈ ({2, 3} : Finset ℕ).nonemptyProds ∧
      (1 : ℕ) ∉ ({2, 3} : Finset ℕ).nonemptyProds ∧
      (5 : ℕ) ∉ ({2, 3} : Finset ℕ).nonemptyProds := by
  have hcases : ∀ F : Finset ℕ, F.Nonempty → F ⊆ ({2, 3} : Finset ℕ) →
      F = {2} ∨ F = {3} ∨ F = {2, 3} := by
    intro F hFne hFsub
    by_cases h2 : (2 : ℕ) ∈ F <;> by_cases h3 : (3 : ℕ) ∈ F
    · right; right; ext s; simp only [mem_insert, mem_singleton]
      exact ⟨fun hs ↦ by simpa using hFsub hs, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    · left; ext s; simp only [mem_singleton]
      exact ⟨fun hs ↦ (by simpa using hFsub hs : s = 2 ∨ s = 3).resolve_right (fun h ↦ h3 (h ▸ hs)),
        fun h ↦ h ▸ h2⟩
    · right; left; ext s; simp only [mem_singleton]
      exact ⟨fun hs ↦ (by simpa using hFsub hs : s = 2 ∨ s = 3).resolve_left (fun h ↦ h2 (h ▸ hs)),
        fun h ↦ h ▸ h3⟩
    · obtain ⟨s, hs⟩ := hFne; have := hFsub hs
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
  refine ⟨⟨{2, 3}, by simp, Subset.rfl, by decide⟩, ?_, ?_⟩
  · rintro ⟨F, hFne, hFsub, hFprod⟩
    rcases hcases F hFne hFsub with rfl | rfl | rfl <;> simp at hFprod
  · rintro ⟨F, hFne, hFsub, hFprod⟩
    rcases hcases F hFne hFsub with rfl | rfl | rfl <;> simp at hFprod

/-- Positive and negative separation witnesses for `Finset.nonemptySums` on `ℕ`: for `S = {2, 3}`,
`5 ∈ S.nonemptySums` while neither the empty sum `0` nor `6` lies in `S.nonemptySums`. -/
theorem exists_nontrivial_nonemptySums_witness :
    (5 : ℕ) ∈ ({2, 3} : Finset ℕ).nonemptySums ∧
      (0 : ℕ) ∉ ({2, 3} : Finset ℕ).nonemptySums ∧
      (6 : ℕ) ∉ ({2, 3} : Finset ℕ).nonemptySums := by
  refine ⟨⟨{2, 3}, by simp, Subset.rfl, by decide⟩, ?_, ?_⟩
  · rintro ⟨F, ⟨s₀, hs₀⟩, hFsub, hFsum⟩
    have hle : s₀ ≤ ∑ s ∈ F, s := single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hs₀
    have := hFsub hs₀; simp only [mem_insert, mem_singleton] at this; omega
  · rintro ⟨F, _, hFsub, hFsum⟩
    have hle : ∑ s ∈ F, s ≤ ∑ s ∈ ({2, 3} : Finset ℕ), s := sum_le_sum_of_subset hFsub
    have h23 : ∑ s ∈ ({2, 3} : Finset ℕ), s = 5 := by decide
    omega

/-- Positive and negative separation witnesses for `Finset.pnatNonemptySums` on `ℕ+`: for
`S = {2, 3}`, `5 ∈ S.pnatNonemptySums` while neither `1` nor `6` lies in `S.pnatNonemptySums`. -/
theorem exists_nontrivial_pnatNonemptySums_witness :
    (5 : ℕ+) ∈ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+).pnatNonemptySums ∧
      (1 : ℕ+) ∉ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+).pnatNonemptySums ∧
      (6 : ℕ+) ∉ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+).pnatNonemptySums := by
  refine ⟨⟨{(2 : ℕ+), (3 : ℕ+)}, by simp, Subset.rfl, by decide⟩, ?_, ?_⟩
  · intro h1
    have hlt : 1 < ((1 : ℕ+) : ℕ) := lt_of_mem_pnatNonemptySums (fun s hs ↦ by
      simp only [mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl <;> decide) h1
    exact absurd hlt (by decide)
  · intro h6
    have hle : ((6 : ℕ+) : ℕ) ≤ ∑ s ∈ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+), (s : ℕ) :=
      le_sum_of_mem_pnatNonemptySums h6
    have h23 : ∑ s ∈ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+), (s : ℕ) = 5 := by decide
    change 6 ≤ _ at hle; omega

end Finset

namespace Combinatorics

/-- Concrete evaluation and separation witnesses for `Combinatorics.prodOfSums`: on the two-block
family `S 0 = {2, 3}`, `S 1 = {5}`, `S (i + 2) = ∅`, we have `prodOfSums S {2, 3, 5} = 25` (distinct
from the full product `30`) and `prodOfSums S ∅ = 1`. -/
theorem exists_nontrivial_prodOfSums_witness :
    let S : ℕ → Finset ℕ+ := fun i ↦
      if i = 0 then {(2 : ℕ+), (3 : ℕ+)} else if i = 1 then {(5 : ℕ+)} else ∅
    Pairwise (Disjoint on S) ∧
      prodOfSums S {(2 : ℕ+), (3 : ℕ+), (5 : ℕ+)} = (25 : ℕ+) ∧
      prodOfSums S {(2 : ℕ+), (3 : ℕ+), (5 : ℕ+)} ≠ (30 : ℕ+) ∧
      prodOfSums S ∅ = (1 : ℕ+) := by
  intro S
  have hdis : Pairwise (Disjoint on S) := fun i j hij ↦ by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact absurd rfl hij
    · decide
    · simp [Function.onFun, S]
    · decide
    · exact absurd rfl hij
    · simp [Function.onFun, S]
    · simp [Function.onFun, S]
    · simp [Function.onFun, S]
    · simp [Function.onFun, S]
  have hval : prodOfSums S {(2 : ℕ+), (3 : ℕ+), (5 : ℕ+)} = (25 : ℕ+) := by
    have hF : ({(2 : ℕ+), (3 : ℕ+), (5 : ℕ+)} : Finset ℕ+) = ({0, 1} : Finset ℕ).biUnion S := by
      ext s; simp [S]
    rw [hF]; apply PNat.eq
    rw [val_prodOfSums_biUnion hdis {0, 1} S (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [S]), Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    change (∑ s ∈ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+), (s : ℕ)) *
      (∑ s ∈ ({(5 : ℕ+)} : Finset ℕ+), (s : ℕ)) = 25
    decide
  exact ⟨hdis, hval, by rw [hval]; decide, prodOfSums_empty S⟩

/-- Sharpness of `F.Nonempty` in `IsSemigroupCentral.exists_prodOfSums_subset`: the even integers
`2ℕ+` form a multiplicatively central set, yet `Combinatorics.prodOfSums S ∅ = 1 ∉ 2ℕ+` for every
block sequence `S : ℕ → Finset ℕ+`. -/
theorem isSemigroupCentral_even_pnat_not_mem_prodOfSums_empty :
    Set.IsSemigroupCentral {n : ℕ+ | 2 ∣ (n : ℕ)} ∧
      ∀ S : ℕ → Finset ℕ+, prodOfSums S ∅ ∉ {n : ℕ+ | 2 ∣ (n : ℕ)} :=
  ⟨Set.isSemigroupCentral_even_pnat_and_not_singleton.1.1, fun S ↦ by simp⟩

end Combinatorics

end NonVacuityWitnesses
