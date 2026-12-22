module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-!
# Combinatorial f-Vectors, h-Vectors, h-Polynomials, and Dehn–Sommerville Symmetry

This module develops combinatorial face-cardinality strata, $f$-vectors, unreduced and reduced
Euler characteristics, $f$-polynomials, $h$-polynomials, $h$-vectors, and Dehn–Sommerville
palindromic symmetry for finite downward-closed families
$\Delta : \mathrm{LowerSet}(\mathrm{Finset}\,V)$ on a finite vertex type $V$.

Indexing face counts by face cardinality $k \in \mathbb{N}$ via `LowerSet.faceCount Δ k`
($\lvert\mathcal{F}_k(\Delta)\rvert = f_{k-1}(\Delta)$, so `k = 0` counts $\emptyset$ and
`k = i + 1` counts $i$-dimensional faces) avoids $\mathbb{N}$-subtraction truncation on dimension
indices while keeping every face stratum total without `[DecidableEq V]` binders.

## Main declarations

- `LowerSet.facesFinset`, `LowerSet.facesOfCard`, `LowerSet.faceCount`: finite set of faces,
  cardinality-$k$ face stratum, and cardinality-$k$ face number $f_{k-1}(\Delta)$, with
  simplex/boundary closed forms (`LowerSet.faceCount_top`, `LowerSet.faceCount_Iic`,
  `LowerSet.faceCount_Iio_of_lt`, `LowerSet.faceCount_Iio_self`) and fiberwise summation
  (`LowerSet.sum_faceCount`).
- `LowerSet.reducedEulerChar`, `LowerSet.eulerChar`: reduced and unreduced combinatorial Euler
  characteristics $\tilde{\chi}(\Delta)$ and $\chi(\Delta)$, alternating $f$-vector expansions
  (`LowerSet.reducedEulerChar_eq_sum_faceCount`), the bridge
  `LowerSet.eulerChar_eq_reducedEulerChar_add_faceCount_zero`, and closed forms on simplices
  (`LowerSet.reducedEulerChar_Iic_of_nonempty`, `LowerSet.eulerChar_Iic_of_nonempty`) and boundary
  spheres (`LowerSet.reducedEulerChar_Iio`).
- `LowerSet.fPolynomial`, `LowerSet.hPolynomial`, `LowerSet.hVector`: target-rank-$r$
  $f$-polynomial $F_\Delta(X; r)$ and $h$-polynomial $H_\Delta(X; r)$ in $\mathbb{Z}[X]$,
  $h$-vector entries $h_j(\Delta; r) = [X^{r-j}] H_\Delta(X; r)$, shift equivalences
  (`LowerSet.hPolynomial_eq_fPolynomial_comp`, `LowerSet.hPolynomial_comp_X_add_one`), binomial
  conversion identities (`LowerSet.hVector_eq_sum_faceCount`, `LowerSet.faceCount_eq_sum_hVector`),
  special evaluations (`LowerSet.eval_one_hPolynomial`, `LowerSet.eval_zero_hPolynomial`,
  `LowerSet.hVector_self_eq_reducedEulerChar_of_card_le`, `LowerSet.sum_hVector_eq_faceCount_self`),
  and simplex/sphere closed forms (`LowerSet.fPolynomial_Iic`, `LowerSet.hPolynomial_Iic`,
  `LowerSet.hPolynomial_Iio`, `LowerSet.hVector_Iio`).
- `LowerSet.IsDehnSommerville`, `LowerSet.isDehnSommerville_Iio`,
  `LowerSet.isDehnSommerville_Iio_univ_fin_three`, `LowerSet.not_isDehnSommerville_top_fin_three`:
  palindromic Dehn–Sommerville symmetry $h_j(\Delta; r) = h_{r-j}(\Delta; r)$ for all $j \le r$,
  general simplex-boundary sphere theorem, Euler-characteristic obstruction, and concrete positive
  and negative witnesses on `Fin 3`.

## References

* Jan Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank II:
  Generalizing Linusson's count to sumsets of f-vectors*, arXiv:2610.14985 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace LowerSet

/-! ### Face Cardinality Strata and Face Numbers -/

section EmptyMemFinset

variable {V : Type*}

/-- The empty finset `∅` belongs to `Δ : LowerSet (Finset V)` if and only if `Δ ≠ ⊥`. -/
@[simp, grind =] theorem empty_mem_finset_iff_ne_bot {Δ : LowerSet (Finset V)} :
    (∅ : Finset V) ∈ Δ ↔ Δ ≠ ⊥ := by
  refine ⟨fun h hbot ↦ LowerSet.notMem_bot (hbot ▸ h), fun h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := LowerSet.coe_nonempty.mpr h
  exact Δ.lower (Finset.empty_subset σ) hσ

/-- `LowerSet (Finset V)` is nontrivial on every vertex type `V`, since `∅ ∈ ⊤` whereas `∅ ∉ ⊥`. -/
instance instNontrivialFinset : Nontrivial (LowerSet (Finset V)) :=
  ⟨⟨⊥, ⊤, fun h ↦ LowerSet.notMem_bot (a := (∅ : Finset V)) (h ▸ LowerSet.mem_top)⟩⟩

end EmptyMemFinset

section FaceCounts

variable {V : Type*} [Fintype V]

/-- Finite set of all faces of `Δ : LowerSet (Finset V)` on a finite vertex type `V`. -/
noncomputable def facesFinset (Δ : LowerSet (Finset V)) : Finset (Finset V) :=
  have := Classical.decPred (· ∈ Δ)
  Finset.univ.filter (· ∈ Δ)

/-- Definitional formula for `LowerSet.facesFinset`. -/
lemma facesFinset_def (Δ : LowerSet (Finset V)) :
    Δ.facesFinset = (have := Classical.decPred (· ∈ Δ); Finset.univ.filter (· ∈ Δ)) := (rfl)

/-- Membership in `Δ.facesFinset` coincides with membership in `Δ`. -/
@[simp, grind =] lemma mem_facesFinset {Δ : LowerSet (Finset V)} {σ : Finset V} :
    σ ∈ Δ.facesFinset ↔ σ ∈ Δ := by classical simp [facesFinset_def]

/-- Coercion of `Δ.facesFinset` to `Set (Finset V)` equals the carrier of `Δ`. -/
@[simp] lemma coe_facesFinset (Δ : LowerSet (Finset V)) :
    (Δ.facesFinset : Set (Finset V)) = (Δ : Set (Finset V)) := by ext σ; simp

/-- `LowerSet.facesFinset` is monotone with respect to inclusion of lower sets. -/
theorem facesFinset_mono {Δ Γ : LowerSet (Finset V)} (h : Δ ≤ Γ) :
    Δ.facesFinset ⊆ Γ.facesFinset := fun _ hσ ↦ mem_facesFinset.mpr (h (mem_facesFinset.mp hσ))

/-- Inclusion of `facesFinset` characterizes inclusion of lower sets. -/
@[simp, grind =] theorem facesFinset_subset_facesFinset_iff {Δ Γ : LowerSet (Finset V)} :
    Δ.facesFinset ⊆ Γ.facesFinset ↔ Δ ≤ Γ :=
  ⟨fun h _ hσ ↦ mem_facesFinset.mp (h (mem_facesFinset.mpr hσ)), facesFinset_mono⟩

/-- `LowerSet.facesFinset` is injective. -/
@[simp, grind =] theorem facesFinset_inj {Δ Γ : LowerSet (Finset V)} :
    Δ.facesFinset = Γ.facesFinset ↔ Δ = Γ :=
  ⟨fun h ↦ le_antisymm (facesFinset_subset_facesFinset_iff.mp h.subset)
    (facesFinset_subset_facesFinset_iff.mp h.superset), fun h ↦ h ▸ rfl⟩

/-- The empty lower set `⊥` has empty `facesFinset`. -/
@[simp, grind =] theorem facesFinset_bot :
    (⊥ : LowerSet (Finset V)).facesFinset = ∅ := by ext σ; simp

/-- The full lower set `⊤` has `facesFinset = Finset.univ`. -/
@[simp, grind =] theorem facesFinset_top :
    (⊤ : LowerSet (Finset V)).facesFinset = Finset.univ := by ext σ; simp

/-- `LowerSet.facesFinset` sends binary suprema to finset unions. -/
@[simp] theorem facesFinset_sup [DecidableEq V] (Δ Γ : LowerSet (Finset V)) :
    (Δ ⊔ Γ).facesFinset = Δ.facesFinset ∪ Γ.facesFinset := by ext σ; simp

/-- `LowerSet.facesFinset` sends binary infima to finset intersections. -/
@[simp] theorem facesFinset_inf [DecidableEq V] (Δ Γ : LowerSet (Finset V)) :
    (Δ ⊓ Γ).facesFinset = Δ.facesFinset ∩ Γ.facesFinset := by ext σ; simp

/-- The faces of the principal simplex `LowerSet.Iic σ` form `σ.powerset`. -/
@[simp, grind =] theorem facesFinset_Iic (σ : Finset V) :
    (LowerSet.Iic σ).facesFinset = σ.powerset := by ext τ; simp

/-- Finite set of faces of `Δ : LowerSet (Finset V)` having cardinality `k`, representing the
`(k - 1)`-dimensional faces of `Δ` (with `k = 0` corresponding to `∅`). -/
noncomputable def facesOfCard (Δ : LowerSet (Finset V)) (k : ℕ) : Finset (Finset V) :=
  Δ.facesFinset.filter (fun σ ↦ σ.card = k)

/-- Definitional formula for `LowerSet.facesOfCard`. -/
lemma facesOfCard_def (Δ : LowerSet (Finset V)) (k : ℕ) :
    Δ.facesOfCard k = Δ.facesFinset.filter (fun σ ↦ σ.card = k) := (rfl)

/-- Membership in `Δ.facesOfCard k`: `σ ∈ Δ` and `σ.card = k`. -/
@[simp, grind =] lemma mem_facesOfCard {Δ : LowerSet (Finset V)} {k : ℕ} {σ : Finset V} :
    σ ∈ Δ.facesOfCard k ↔ σ ∈ Δ ∧ σ.card = k := by simp [facesOfCard_def]

/-- Inclusion of `Δ` in `Γ` induces inclusion on every cardinality-`k` face stratum. -/
theorem facesOfCard_mono {Δ Γ : LowerSet (Finset V)} (h : Δ ≤ Γ) (k : ℕ) :
    Δ.facesOfCard k ⊆ Γ.facesOfCard k := fun _ hσ ↦ by
  rw [mem_facesOfCard] at hσ ⊢; exact ⟨h hσ.1, hσ.2⟩

/-- Distinct face-cardinality strata `Δ.facesOfCard k` are pairwise disjoint. -/
theorem pairwiseDisjoint_facesOfCard (Δ : LowerSet (Finset V)) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) Δ.facesOfCard := fun _ _ _ _ hij ↦
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ hij ((mem_facesOfCard.mp h1).2.symm.trans
    (mem_facesOfCard.mp h2).2)

/-- The empty lower set `⊥` has no faces of cardinality `k`. -/
@[simp, grind =] theorem facesOfCard_bot (k : ℕ) :
    (⊥ : LowerSet (Finset V)).facesOfCard k = ∅ := by ext σ; simp

/-- Cardinality-`k` faces of `⊤` are all `k`-element subsets of `Finset.univ`. -/
@[simp, grind =] theorem facesOfCard_top (k : ℕ) :
    (⊤ : LowerSet (Finset V)).facesOfCard k = (Finset.univ : Finset V).powersetCard k := by
  ext σ; simp [Finset.mem_powersetCard]

/-- Cardinality-`k` faces of `LowerSet.Iic σ` are `σ.powersetCard k`. -/
@[simp, grind =] theorem facesOfCard_Iic (σ : Finset V) (k : ℕ) :
    (LowerSet.Iic σ).facesOfCard k = σ.powersetCard k := by
  ext τ; simp [Finset.mem_powersetCard]

/-- For `k < σ.card`, `(LowerSet.Iio σ).facesOfCard k` coincides with `σ.powersetCard k`. -/
theorem facesOfCard_Iio_of_lt {σ : Finset V} {k : ℕ} (hk : k < σ.card) :
    (LowerSet.Iio σ).facesOfCard k = σ.powersetCard k := by
  ext τ; rw [mem_facesOfCard, LowerSet.mem_Iio_iff, Finset.mem_powersetCard]
  exact ⟨fun ⟨hτ, hcard⟩ ↦ ⟨hτ.subset, hcard⟩, fun ⟨hτ, hcard⟩ ↦
    ⟨lt_of_le_of_ne hτ fun heq ↦ hk.ne (hcard ▸ congrArg Finset.card heq), hcard⟩⟩

/-- When `σ.card ≤ k`, the boundary `LowerSet.Iio σ` has no faces of cardinality `k`. -/
theorem facesOfCard_Iio_of_ge {σ : Finset V} {k : ℕ} (hk : σ.card ≤ k) :
    (LowerSet.Iio σ).facesOfCard k = ∅ := by
  ext τ; simp only [mem_facesOfCard, LowerSet.mem_Iio_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun hτ hcard ↦ absurd (Finset.card_lt_card hτ) (by omega)

/-- At `k = 0`, `Δ.facesOfCard 0` is `{∅}` when `Δ ≠ ⊥`. -/
theorem facesOfCard_zero_of_ne_bot {Δ : LowerSet (Finset V)} (hΔ : Δ ≠ ⊥) :
    Δ.facesOfCard 0 = {∅} := by
  ext σ; rw [mem_facesOfCard, Finset.mem_singleton, Finset.card_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ empty_mem_finset_iff_ne_bot.mpr hΔ, h⟩⟩

/-- If every face of `Δ` has cardinality at most `r`, then `Δ.facesOfCard k = ∅` for `r < k`. -/
theorem facesOfCard_eq_empty_of_gt {Δ : LowerSet (Finset V)} {r k : ℕ}
    (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) (hk : r < k) : Δ.facesOfCard k = ∅ := by
  ext σ; simp only [mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
  exact fun hσ hcard ↦ absurd (hΔ σ hσ) (by omega)

/-- Number of faces of cardinality `k` in `Δ : LowerSet (Finset V)`, indexing the combinatorial
`f`-vector by face cardinality (`Δ.faceCount 0 = f_{-1}(Δ)` and `Δ.faceCount (i + 1) = f_i(Δ)`). -/
noncomputable def faceCount (Δ : LowerSet (Finset V)) (k : ℕ) : ℕ := (Δ.facesOfCard k).card

/-- Definitional formula for `LowerSet.faceCount`. -/
lemma faceCount_def (Δ : LowerSet (Finset V)) (k : ℕ) :
    Δ.faceCount k = (Δ.facesOfCard k).card := (rfl)

/-- `LowerSet.faceCount` is monotone with respect to inclusion of lower sets. -/
theorem faceCount_mono {Δ Γ : LowerSet (Finset V)} (h : Δ ≤ Γ) (k : ℕ) :
    Δ.faceCount k ≤ Γ.faceCount k := Finset.card_le_card (facesOfCard_mono h k)

/-- The empty lower set `⊥` has zero faces of every cardinality `k`. -/
@[simp, grind =] theorem faceCount_bot (k : ℕ) :
    (⊥ : LowerSet (Finset V)).faceCount k = 0 := by simp [faceCount_def]

/-- On the empty complex `⊥`, `faceCount 0 = 0`. -/
theorem faceCount_zero_bot : (⊥ : LowerSet (Finset V)).faceCount 0 = 0 := faceCount_bot 0

/-- For any nonempty downward-closed family `Δ ≠ ⊥`, `Δ.faceCount 0 = 1` (accounting for `∅`). -/
theorem faceCount_zero_of_ne_bot {Δ : LowerSet (Finset V)} (hΔ : Δ ≠ ⊥) :
    Δ.faceCount 0 = 1 := by
  rw [faceCount_def, facesOfCard_zero_of_ne_bot hΔ, Finset.card_singleton]

/-- `Δ.faceCount 0 = 0` iff `Δ = ⊥`. -/
@[simp, grind =] theorem faceCount_zero_eq_zero_iff {Δ : LowerSet (Finset V)} :
    Δ.faceCount 0 = 0 ↔ Δ = ⊥ := by by_cases hΔ : Δ = ⊥ <;> simp [hΔ, faceCount_zero_of_ne_bot]

/-- `Δ.faceCount 0 = 1` iff `Δ ≠ ⊥`. -/
@[simp, grind =] theorem faceCount_zero_eq_one_iff {Δ : LowerSet (Finset V)} :
    Δ.faceCount 0 = 1 ↔ Δ ≠ ⊥ := by by_cases hΔ : Δ = ⊥ <;> simp [hΔ, faceCount_zero_of_ne_bot]

/-- On the full simplex `⊤ : LowerSet (Finset V)`, `faceCount k = (Fintype.card V).choose k`. -/
@[simp, grind =] theorem faceCount_top (k : ℕ) :
    (⊤ : LowerSet (Finset V)).faceCount k = (Fintype.card V).choose k := by simp [faceCount_def]

/-- On the principal simplex `LowerSet.Iic σ`, `faceCount k = σ.card.choose k`. -/
@[simp, grind =] theorem faceCount_Iic (σ : Finset V) (k : ℕ) :
    (LowerSet.Iic σ).faceCount k = σ.card.choose k := by simp [faceCount_def]

/-- On the simplex boundary `LowerSet.Iio σ`, `faceCount k = σ.card.choose k` for `k < σ.card`. -/
theorem faceCount_Iio_of_lt {σ : Finset V} {k : ℕ} (hk : k < σ.card) :
    (LowerSet.Iio σ).faceCount k = σ.card.choose k := by
  rw [faceCount_def, facesOfCard_Iio_of_lt hk, Finset.card_powersetCard]

/-- On the simplex boundary `LowerSet.Iio σ`, `faceCount k = 0` for `σ.card ≤ k`. -/
theorem faceCount_Iio_of_ge {σ : Finset V} {k : ℕ} (hk : σ.card ≤ k) :
    (LowerSet.Iio σ).faceCount k = 0 := by
  rw [faceCount_def, facesOfCard_Iio_of_ge hk, Finset.card_empty]

/-- On the simplex boundary `LowerSet.Iio σ`, the missing top face gives `faceCount σ.card = 0`. -/
@[simp, grind =] theorem faceCount_Iio_self (σ : Finset V) :
    (LowerSet.Iio σ).faceCount σ.card = 0 := faceCount_Iio_of_ge le_rfl

/-- If every face of `Δ` has cardinality at most `r`, then `Δ.faceCount k = 0` for `r < k`. -/
theorem faceCount_eq_zero_of_gt {Δ : LowerSet (Finset V)} {r k : ℕ}
    (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) (hk : r < k) : Δ.faceCount k = 0 := by
  rw [faceCount_def, facesOfCard_eq_empty_of_gt hΔ hk, Finset.card_empty]

/-- No face on `V` has cardinality above `Fintype.card V`, so `Δ.faceCount k = 0` for
`Fintype.card V < k`. -/
theorem faceCount_eq_zero_of_gt_card {Δ : LowerSet (Finset V)} {k : ℕ}
    (hk : Fintype.card V < k) : Δ.faceCount k = 0 :=
  faceCount_eq_zero_of_gt (fun σ _ ↦ σ.card_le_univ) hk

/-- Inclusion-exclusion for `LowerSet.faceCount` across binary suprema and infima. -/
theorem faceCount_sup_add_faceCount_inf (Δ Γ : LowerSet (Finset V)) (k : ℕ) :
    (Δ ⊔ Γ).faceCount k + (Δ ⊓ Γ).faceCount k = Δ.faceCount k + Γ.faceCount k := by
  classical
  have h1 : (Δ ⊔ Γ).facesOfCard k = Δ.facesOfCard k ∪ Γ.facesOfCard k := by
    ext σ; simp only [mem_facesOfCard, LowerSet.mem_sup_iff, Finset.mem_union]; tauto
  have h2 : (Δ ⊓ Γ).facesOfCard k = Δ.facesOfCard k ∩ Γ.facesOfCard k := by
    ext σ; simp only [mem_facesOfCard, LowerSet.mem_inf_iff, Finset.mem_inter]; tauto
  rw [faceCount_def, faceCount_def, h1, h2, Finset.card_union_add_card_inter,
    ← faceCount_def, ← faceCount_def]

/-- Fiberwise weighted sum over `Δ.facesFinset` grouped by face cardinality up to `r`, valid
whenever every face of `Δ` has cardinality at most `r`. -/
theorem sum_facesFinset_eq_sum_range_of_card_le {M : Type*} [AddCommMonoid M]
    {Δ : LowerSet (Finset V)} {r : ℕ} (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) (g : ℕ → M) :
    ∑ σ ∈ Δ.facesFinset, g σ.card = ∑ k ∈ Finset.range (r + 1), Δ.faceCount k • g k := by
  classical
  have hbi : (Finset.range (r + 1)).biUnion Δ.facesOfCard = Δ.facesFinset := by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_range, mem_facesOfCard, mem_facesFinset]
    exact ⟨fun ⟨_, _, hσ, _⟩ ↦ hσ, fun hσ ↦ ⟨σ.card, Nat.lt_succ_of_le (hΔ σ hσ), hσ, rfl⟩⟩
  rw [← hbi, Finset.sum_biUnion (Δ.pairwiseDisjoint_facesOfCard.subset (Set.subset_univ _))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ σ ∈ Δ.facesOfCard k, g σ.card = ∑ _σ ∈ Δ.facesOfCard k, g k :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(mem_facesOfCard.mp hσ).2]
    _ = Δ.faceCount k • g k := by rw [Finset.sum_const, faceCount_def]

/-- Fiberwise face-count partition up to `r` whenever all faces of `Δ` have cardinality `≤ r`. -/
theorem sum_faceCount_of_card_le {Δ : LowerSet (Finset V)} {r : ℕ} (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    ∑ k ∈ Finset.range (r + 1), Δ.faceCount k = Δ.facesFinset.card := by
  simpa using (sum_facesFinset_eq_sum_range_of_card_le hΔ (fun _ ↦ (1 : ℕ))).symm

/-- Total face cardinality partitioned by face size:
`∑ k ∈ Finset.range (Fintype.card V + 1), Δ.faceCount k = Δ.facesFinset.card`. -/
theorem sum_faceCount (Δ : LowerSet (Finset V)) :
    ∑ k ∈ Finset.range (Fintype.card V + 1), Δ.faceCount k = Δ.facesFinset.card :=
  sum_faceCount_of_card_le (fun σ _ ↦ σ.card_le_univ)

end FaceCounts

/-! ### Unreduced and Reduced Euler Characteristic -/

section EulerCharacteristic

variable {V : Type*} [Fintype V]

/-- Reduced combinatorial Euler characteristic `χ̃(Δ) = ∑_{σ ∈ Δ} (-1)^{|σ| + 1}` of `Δ`. -/
noncomputable def reducedEulerChar (Δ : LowerSet (Finset V)) : ℤ :=
  ∑ σ ∈ Δ.facesFinset, (-1 : ℤ) ^ (σ.card + 1)

/-- Definitional formula for `LowerSet.reducedEulerChar`. -/
lemma reducedEulerChar_def (Δ : LowerSet (Finset V)) :
    Δ.reducedEulerChar = ∑ σ ∈ Δ.facesFinset, (-1 : ℤ) ^ (σ.card + 1) := (rfl)

/-- Unreduced combinatorial Euler characteristic `χ(Δ) = ∑_{∅ ≠ σ ∈ Δ} (-1)^{|σ| + 1}` of `Δ`. -/
noncomputable def eulerChar (Δ : LowerSet (Finset V)) : ℤ :=
  ∑ σ ∈ Δ.facesFinset.filter Finset.Nonempty, (-1 : ℤ) ^ (σ.card + 1)

/-- Definitional formula for `LowerSet.eulerChar`. -/
lemma eulerChar_def (Δ : LowerSet (Finset V)) :
    Δ.eulerChar = ∑ σ ∈ Δ.facesFinset.filter Finset.Nonempty, (-1 : ℤ) ^ (σ.card + 1) := (rfl)

/-- Truncated alternating `f`-vector formula for `reducedEulerChar` when all faces of `Δ` have
cardinality at most `r`. -/
theorem reducedEulerChar_eq_sum_faceCount_of_card_le {Δ : LowerSet (Finset V)} {r : ℕ}
    (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    Δ.reducedEulerChar =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * (Δ.faceCount k : ℤ) := by
  rw [reducedEulerChar_def, sum_facesFinset_eq_sum_range_of_card_le hΔ (fun k ↦ (-1 : ℤ) ^ (k + 1))]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul, mul_comm]

/-- Alternating `f`-vector formula for the reduced Euler characteristic:
`Δ.reducedEulerChar = ∑ k ∈ Finset.range (Fintype.card V + 1), (-1) ^ (k + 1) * Δ.faceCount k`. -/
theorem reducedEulerChar_eq_sum_faceCount (Δ : LowerSet (Finset V)) :
    Δ.reducedEulerChar =
      ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ (k + 1) * (Δ.faceCount k : ℤ) :=
  reducedEulerChar_eq_sum_faceCount_of_card_le (fun σ _ ↦ σ.card_le_univ)

/-- Fundamental bridge between unreduced and reduced Euler characteristics:
`χ(Δ) = χ̃(Δ) + f_{-1}(Δ) = Δ.reducedEulerChar + Δ.faceCount 0`. -/
theorem eulerChar_eq_reducedEulerChar_add_faceCount_zero (Δ : LowerSet (Finset V)) :
    Δ.eulerChar = Δ.reducedEulerChar + Δ.faceCount 0 := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not Δ.facesFinset Finset.Nonempty
    (fun σ ↦ (-1 : ℤ) ^ (σ.card + 1))
  have hnot : Δ.facesFinset.filter (fun σ ↦ ¬ σ.Nonempty) = Δ.facesOfCard 0 := by
    ext σ; simp [Finset.not_nonempty_iff_eq_empty, Finset.card_eq_zero]
  have hsum0 : ∑ σ ∈ Δ.facesOfCard 0, (-1 : ℤ) ^ (σ.card + 1) = -(Δ.faceCount 0 : ℤ) := by
    calc
      ∑ σ ∈ Δ.facesOfCard 0, (-1 : ℤ) ^ (σ.card + 1) = ∑ _σ ∈ Δ.facesOfCard 0, (-1 : ℤ) :=
        Finset.sum_congr rfl fun σ hσ ↦ by simp [(mem_facesOfCard.mp hσ).2]
      _ = -(Δ.faceCount 0 : ℤ) := by simp [faceCount_def]
  rw [hnot, hsum0, ← eulerChar_def, ← reducedEulerChar_def] at hpart; linarith

/-- For any nonempty complex `Δ ≠ ⊥`, `Δ.eulerChar = Δ.reducedEulerChar + 1`. -/
theorem eulerChar_eq_reducedEulerChar_add_one_of_ne_bot {Δ : LowerSet (Finset V)} (hΔ : Δ ≠ ⊥) :
    Δ.eulerChar = Δ.reducedEulerChar + 1 := by
  rw [eulerChar_eq_reducedEulerChar_add_faceCount_zero, faceCount_zero_of_ne_bot hΔ, Nat.cast_one]

/-- Unreduced Euler characteristic as the alternating sum over nonempty face strata `k = i + 1`. -/
theorem eulerChar_eq_sum_faceCount_succ (Δ : LowerSet (Finset V)) :
    Δ.eulerChar =
      ∑ i ∈ Finset.range (Fintype.card V), (-1 : ℤ) ^ i * (Δ.faceCount (i + 1) : ℤ) := by
  rw [eulerChar_eq_reducedEulerChar_add_faceCount_zero, reducedEulerChar_eq_sum_faceCount,
    Finset.sum_range_succ']
  have hpow : ∀ i : ℕ, (-1 : ℤ) ^ (i + 1 + 1) = (-1 : ℤ) ^ i := fun i ↦ by
    rw [pow_succ, pow_succ]; ring
  simp_rw [hpow]; ring

/-- The empty lower set `⊥` has reduced Euler characteristic `0`. -/
@[simp, grind =] theorem reducedEulerChar_bot :
    (⊥ : LowerSet (Finset V)).reducedEulerChar = 0 := by simp [reducedEulerChar_def]

/-- The empty lower set `⊥` has unreduced Euler characteristic `0`. -/
@[simp, grind =] theorem eulerChar_bot :
    (⊥ : LowerSet (Finset V)).eulerChar = 0 := by simp [eulerChar_def]

/-- The void complex `LowerSet.Iic ∅` has reduced Euler characteristic `-1`. -/
@[simp, grind =] theorem reducedEulerChar_Iic_empty :
    (LowerSet.Iic (∅ : Finset V)).reducedEulerChar = -1 := by simp [reducedEulerChar_def]

/-- Closed-form reduced Euler characteristic of any principal simplex `LowerSet.Iic σ`:
`0` if `σ.Nonempty` and `-1` otherwise. -/
theorem reducedEulerChar_Iic (σ : Finset V) :
    (LowerSet.Iic σ).reducedEulerChar = if σ.Nonempty then 0 else -1 := by
  classical
  rw [reducedEulerChar_def, facesFinset_Iic]
  calc
    ∑ τ ∈ σ.powerset, (-1 : ℤ) ^ (τ.card + 1) = -(∑ τ ∈ σ.powerset, (-1 : ℤ) ^ τ.card) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun τ _ ↦ by rw [pow_succ]; ring
    _ = if σ.Nonempty then 0 else -1 := by
      rw [Finset.sum_powerset_neg_one_pow_card]
      by_cases hσ : σ.Nonempty
      · simp [hσ, hσ.ne_empty]
      · rw [Finset.not_nonempty_iff_eq_empty] at hσ; subst hσ; simp

/-- Every nonempty simplex `LowerSet.Iic σ` has `(LowerSet.Iic σ).reducedEulerChar = 0`. -/
theorem reducedEulerChar_Iic_of_nonempty {σ : Finset V} (hσ : σ.Nonempty) :
    (LowerSet.Iic σ).reducedEulerChar = 0 := by rw [reducedEulerChar_Iic, ite_eq_left hσ]

/-- Every nonempty simplex `LowerSet.Iic σ` has unreduced Euler characteristic `1`. -/
theorem eulerChar_Iic_of_nonempty {σ : Finset V} (hσ : σ.Nonempty) :
    (LowerSet.Iic σ).eulerChar = 1 := by
  rw [eulerChar_eq_reducedEulerChar_add_one_of_ne_bot LowerSet.Iic_ne_bot,
    reducedEulerChar_Iic_of_nonempty hσ, zero_add]

/-- For a nonempty finset `σ`, the boundary sphere `LowerSet.Iio σ` (topologically `S^{|σ|-2}`)
has reduced Euler characteristic `(-1) ^ σ.card = (-1) ^ (|σ| - 2)`. -/
theorem reducedEulerChar_Iio {σ : Finset V} (hσ : σ.Nonempty) :
    (LowerSet.Iio σ).reducedEulerChar = (-1 : ℤ) ^ σ.card := by
  classical
  have hins : insert σ (LowerSet.Iio σ).facesFinset = (LowerSet.Iic σ).facesFinset := by
    ext τ
    simp only [Finset.mem_insert, mem_facesFinset, LowerSet.mem_Iio_iff, LowerSet.mem_Iic_iff]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq.le) le_of_lt,
      fun h ↦ eq_or_lt_of_le h |>.imp_right fun hlt ↦ hlt⟩
  have hsum : (-1 : ℤ) ^ (σ.card + 1) + (LowerSet.Iio σ).reducedEulerChar =
      (LowerSet.Iic σ).reducedEulerChar := by
    rw [reducedEulerChar_def, reducedEulerChar_def, ← hins, Finset.sum_insert (by simp)]
  rw [reducedEulerChar_Iic_of_nonempty hσ, pow_succ] at hsum; linarith

end EulerCharacteristic

/-! ### The f-Polynomial, h-Polynomial, and h-Vector at Target Rank r -/

section PolynomialsAndHVector

variable {V : Type*} [Fintype V]

/-- The combinatorial `f`-polynomial of `Δ : LowerSet (Finset V)` at target rank `r : ℕ`,
defined in `Polynomial ℤ` by `F_Δ(X; r) = ∑_{k=0}^r faceCount(Δ, k) X^{r - k}`. -/
noncomputable def fPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1), Polynomial.C (Δ.faceCount k : ℤ) * Polynomial.X ^ (r - k)

/-- Definitional formula for `LowerSet.fPolynomial`. -/
lemma fPolynomial_def (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.fPolynomial r =
      ∑ k ∈ Finset.range (r + 1), Polynomial.C (Δ.faceCount k : ℤ) * Polynomial.X ^ (r - k) := (rfl)

/-- The combinatorial `h`-polynomial of `Δ : LowerSet (Finset V)` at target rank `r : ℕ`,
defined in `Polynomial ℤ` by `H_Δ(X; r) = ∑_{k=0}^r faceCount(Δ, k) (X - 1)^{r - k}`. -/
noncomputable def hPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1), Polynomial.C (Δ.faceCount k : ℤ) * (Polynomial.X - 1) ^ (r - k)

/-- Definitional formula for `LowerSet.hPolynomial`. -/
lemma hPolynomial_def (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.hPolynomial r =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (Δ.faceCount k : ℤ) * (Polynomial.X - 1) ^ (r - k) := (rfl)

/-- The `j`-th entry `h_j(Δ; r)` of the combinatorial `h`-vector at target rank `r : ℕ`, defined
as the coefficient of `X^{r - j}` in `Δ.hPolynomial r` (so `H_Δ(X; r) = ∑_{j=0}^r h_j X^{r - j}`).
Note that `ℕ` subtraction clamps `(Δ.hPolynomial r).coeff (r - j)` to `(Δ.hPolynomial r).coeff 0`
when `r < j`; meaningful `h`-vector indices satisfy `j ≤ r`. -/
noncomputable def hVector (Δ : LowerSet (Finset V)) (r j : ℕ) : ℤ :=
  (Δ.hPolynomial r).coeff (r - j)

/-- Definitional formula for `LowerSet.hVector`. -/
lemma hVector_def (Δ : LowerSet (Finset V)) (r j : ℕ) :
    Δ.hVector r j = (Δ.hPolynomial r).coeff (r - j) := (rfl)

/-- The `f`-polynomial of the empty lower set `⊥` vanishes. -/
@[simp, grind =] theorem fPolynomial_bot (r : ℕ) :
    (⊥ : LowerSet (Finset V)).fPolynomial r = 0 := by simp [fPolynomial_def]

/-- The `h`-polynomial of the empty lower set `⊥` vanishes. -/
@[simp, grind =] theorem hPolynomial_bot (r : ℕ) :
    (⊥ : LowerSet (Finset V)).hPolynomial r = 0 := by simp [hPolynomial_def]

/-- Every `h`-vector entry of the empty lower set `⊥` vanishes. -/
@[simp, grind =] theorem hVector_bot (r j : ℕ) :
    (⊥ : LowerSet (Finset V)).hVector r j = 0 := by simp [hVector_def]

/-- At target rank `0`, `Δ.fPolynomial 0` is the constant polynomial `C (Δ.faceCount 0)`. -/
@[simp, grind =] theorem fPolynomial_zero (Δ : LowerSet (Finset V)) :
    Δ.fPolynomial 0 = Polynomial.C (Δ.faceCount 0 : ℤ) := by simp [fPolynomial_def]

/-- At target rank `0`, `Δ.hPolynomial 0` is the constant polynomial `C (Δ.faceCount 0)`. -/
@[simp, grind =] theorem hPolynomial_zero (Δ : LowerSet (Finset V)) :
    Δ.hPolynomial 0 = Polynomial.C (Δ.faceCount 0 : ℤ) := by simp [hPolynomial_def]

/-- Polynomial shift identity: `Δ.hPolynomial r = (Δ.fPolynomial r).comp (X - 1)`. -/
theorem hPolynomial_eq_fPolynomial_comp (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.hPolynomial r = (Δ.fPolynomial r).comp (Polynomial.X - 1) := by
  simp [hPolynomial_def, fPolynomial_def]

/-- Inverse polynomial shift identity: `(Δ.hPolynomial r).comp (X + 1) = Δ.fPolynomial r`. -/
theorem hPolynomial_comp_X_add_one (Δ : LowerSet (Finset V)) (r : ℕ) :
    (Δ.hPolynomial r).comp (Polynomial.X + 1) = Δ.fPolynomial r := by
  have hsub : (Polynomial.X - 1 : Polynomial ℤ).comp (Polynomial.X + 1) = Polynomial.X := by
    rw [sub_eq_add_neg, Polynomial.add_comp, Polynomial.X_comp, ← Polynomial.C_1,
      ← Polynomial.C_neg, Polynomial.C_comp, Polynomial.C_neg, Polynomial.C_1, add_neg_cancel_right]
  rw [hPolynomial_eq_fPolynomial_comp, Polynomial.comp_assoc, hsub, Polynomial.comp_X]

/-- Coefficient extraction on `Δ.fPolynomial r`: for `k ≤ r`, the `(r - k)`-th coefficient
recovers `(Δ.faceCount k : ℤ)`. -/
theorem coeff_fPolynomial_sub {Δ : LowerSet (Finset V)} {r k : ℕ} (hk : k ≤ r) :
    (Δ.fPolynomial r).coeff (r - k) = Δ.faceCount k := by
  rw [fPolynomial_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro m hm hmk
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub_ne : r - k ≠ r - m := by omega
    simp [Polynomial.coeff_X_pow, hsub_ne]
  · exact fun hk_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_not

private lemma natDegree_X_sub_one_le : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
  rw [show (1 : Polynomial ℤ) = Polynomial.C 1 from Polynomial.C_1.symm,
    Polynomial.natDegree_sub_C, Polynomial.natDegree_X]

private lemma natDegree_X_add_one_le : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 := by
  rw [show (1 : Polynomial ℤ) = Polynomial.C 1 from Polynomial.C_1.symm,
    Polynomial.natDegree_add_C, Polynomial.natDegree_X]

private lemma coeff_X_sub_one_pow_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ m).coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt <|
    (Polynomial.natDegree_pow_le_of_le m natDegree_X_sub_one_le).trans_lt (by omega)

private lemma coeff_X_add_one_pow_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt <|
    (Polynomial.natDegree_pow_le_of_le m natDegree_X_add_one_le).trans_lt (by omega)

private lemma coeff_X_sub_one_pow_of_le {m n : ℕ} (hnm : n ≤ m) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ m).coeff n = (-1 : ℤ) ^ (m - n) * m.choose n := by
  rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · have hterm : (Polynomial.X : Polynomial ℤ) ^ n * (-1) ^ (m - n) * (m.choose n : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ (m - n) * (m.choose n : ℤ)) * Polynomial.X ^ n := by
      simp [mul_assoc, mul_comm]
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro i _ hin
    have hterm : (Polynomial.X : Polynomial ℤ) ^ i * (-1) ^ (m - i) * (m.choose i : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ (m - i) * (m.choose i : ℤ)) * Polynomial.X ^ i := by
      simp [mul_assoc, mul_comm]
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hin.symm, mul_zero]
  · exact fun hn_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm)) hn_not

private lemma coeff_X_add_one_pow_of_le {m n : ℕ} (hnm : n ≤ m) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ m).coeff n = m.choose n := by
  rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro i _ hin
    have hterm : (Polynomial.X : Polynomial ℤ) ^ i * 1 ^ (m - i) * (m.choose i : Polynomial ℤ) =
        Polynomial.C (m.choose i : ℤ) * Polynomial.X ^ i := by simp [mul_comm]
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hin.symm, mul_zero]
  · exact fun hn_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm)) hn_not

/-- Every coefficient of `Δ.hPolynomial r` above degree `r` vanishes. -/
theorem coeff_hPolynomial_eq_zero_of_gt {Δ : LowerSet (Finset V)} {r n : ℕ} (hn : r < n) :
    (Δ.hPolynomial r).coeff n = 0 := by
  rw [hPolynomial_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow_eq_zero_of_lt (by omega), mul_zero]

/-- Expansion of `Δ.hPolynomial r` in the `h`-vector basis:
`Δ.hPolynomial r = ∑ j ∈ Finset.range (r + 1), C (Δ.hVector r j) * X ^ (r - j)`. -/
theorem hPolynomial_eq_sum_hVector (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.hPolynomial r =
      ∑ j ∈ Finset.range (r + 1), Polynomial.C (Δ.hVector r j) * Polynomial.X ^ (r - j) := by
  ext n; rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ≤ r
  · rw [Finset.sum_eq_single (r - n)]
    · have hsub : r - (r - n) = n := by omega
      simp [hVector_def, hsub]
    · intro j hj hjn
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : n ≠ r - j := by omega
      simp [Polynomial.coeff_X_pow, hne]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [coeff_hPolynomial_eq_zero_of_gt (by omega), Finset.sum_eq_zero]
    intro j _
    have hne : n ≠ r - j := by omega
    simp [Polynomial.coeff_X_pow, hne]

/-- Explicit conversion from the `f`-vector to the `h`-vector: for `j ≤ r`,
`Δ.hVector r j = ∑ k ∈ range (j + 1), (-1) ^ (j - k) * (r - k).choose (j - k) * Δ.faceCount k`. -/
theorem hVector_eq_sum_faceCount {Δ : LowerSet (Finset V)} {r j : ℕ} (hj : j ≤ r) :
    Δ.hVector r j = ∑ k ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j - k) * ((r - k).choose (j - k) : ℤ) * (Δ.faceCount k : ℤ) := by
  have hsplit : r + 1 = (j + 1) + (r - j) := by omega
  rw [hVector_def, hPolynomial_def, Polynomial.finsetSum_coeff, hsplit, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (r - j),
      (Polynomial.C (Δ.faceCount (j + 1 + x) : ℤ) *
        (Polynomial.X - 1) ^ (r - (j + 1 + x))).coeff (r - j) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hxr : x < r - j := Finset.mem_range.mp hx
      rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow_eq_zero_of_lt (by omega), mul_zero]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hle : r - j ≤ r - k := by omega
  have hsub : r - k - (r - j) = j - k := by omega
  rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow_of_le hle, hsub, ← Nat.choose_symm hle, hsub]
  ring

/-- Explicit inverse conversion from the `h`-vector to the `f`-vector: for `k ≤ r`,
`(Δ.faceCount k : ℤ) = ∑ j ∈ Finset.range (k + 1), (r - j).choose (k - j) * Δ.hVector r j`. -/
theorem faceCount_eq_sum_hVector {Δ : LowerSet (Finset V)} {r k : ℕ} (hk : k ≤ r) :
    (Δ.faceCount k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), ((r - j).choose (k - j) : ℤ) * Δ.hVector r j := by
  have hcoeff := coeff_fPolynomial_sub (Δ := Δ) hk
  rw [← hPolynomial_comp_X_add_one, hPolynomial_eq_sum_hVector, Polynomial.sum_comp] at hcoeff
  simp only [Polynomial.C_mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcoeff
  have hsplit : r + 1 = (k + 1) + (r - k) := by omega
  rw [Polynomial.finsetSum_coeff, hsplit, Finset.sum_range_add] at hcoeff
  have htail : ∑ x ∈ Finset.range (r - k),
      (Polynomial.C (Δ.hVector r (k + 1 + x)) *
        (Polynomial.X + 1) ^ (r - (k + 1 + x))).coeff (r - k) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hxr : x < r - k := Finset.mem_range.mp hx
      rw [Polynomial.coeff_C_mul, coeff_X_add_one_pow_eq_zero_of_lt (by omega), mul_zero]
  rw [htail, add_zero] at hcoeff; rw [← hcoeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle : r - k ≤ r - j := by omega
  have hsub : r - j - (r - k) = k - j := by omega
  rw [Polynomial.coeff_C_mul, coeff_X_add_one_pow_of_le hle, ← Nat.choose_symm hle, hsub, mul_comm]

/-- Evaluating `Δ.fPolynomial r` at `0` recovers `Δ.faceCount r`. -/
@[simp, grind =] theorem eval_zero_fPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) :
    (Δ.fPolynomial r).eval 0 = Δ.faceCount r := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Nat.sub_self r, coeff_fPolynomial_sub le_rfl]

/-- Evaluating `Δ.hPolynomial r` at `1` recovers `Δ.faceCount r` (the number of `(r - 1)`-faces). -/
@[simp, grind =] theorem eval_one_hPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) :
    (Δ.hPolynomial r).eval 1 = Δ.faceCount r := by
  rw [hPolynomial_eq_fPolynomial_comp, Polynomial.eval_comp]; simp [eval_zero_fPolynomial]

/-- Evaluating `Δ.fPolynomial r` at `-1` yields the alternating `f`-vector sum
`∑ k ∈ Finset.range (r + 1), Δ.faceCount k * (-1) ^ (r - k)`. -/
theorem eval_neg_one_fPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) :
    (Δ.fPolynomial r).eval (-1) =
      ∑ k ∈ Finset.range (r + 1), (Δ.faceCount k : ℤ) * (-1) ^ (r - k) := by
  simp [fPolynomial_def, Polynomial.eval_finsetSum]

/-- Evaluating `Δ.hPolynomial r` at `0` yields the alternating `f`-vector sum
`∑ k ∈ Finset.range (r + 1), Δ.faceCount k * (-1) ^ (r - k)`. -/
theorem eval_zero_hPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) :
    (Δ.hPolynomial r).eval 0 =
      ∑ k ∈ Finset.range (r + 1), (Δ.faceCount k : ℤ) * (-1) ^ (r - k) := by
  rw [hPolynomial_eq_fPolynomial_comp, Polynomial.eval_comp]
  simpa using eval_neg_one_fPolynomial Δ r

/-- The leading `h`-vector entry `h_0(Δ; r)` equals `Δ.faceCount 0`
(`1` when `Δ ≠ ⊥` and `0` when `Δ = ⊥`). -/
@[simp, grind =] theorem hVector_zero (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.hVector r 0 = Δ.faceCount 0 := by
  simpa using hVector_eq_sum_faceCount (Δ := Δ) (Nat.zero_le r)

/-- For any nonempty complex `Δ ≠ ⊥`, `Δ.hVector r 0 = 1`. -/
theorem hVector_zero_of_ne_bot {Δ : LowerSet (Finset V)} (hΔ : Δ ≠ ⊥) (r : ℕ) :
    Δ.hVector r 0 = 1 := by rw [hVector_zero, faceCount_zero_of_ne_bot hΔ, Nat.cast_one]

/-- When `1 ≤ r`, `h_1(Δ; r) = Δ.faceCount 1 - r * Δ.faceCount 0` (i.e. `f_0 - r` for `Δ ≠ ⊥`). -/
theorem hVector_one {Δ : LowerSet (Finset V)} {r : ℕ} (hr : 1 ≤ r) :
    Δ.hVector r 1 = (Δ.faceCount 1 : ℤ) - (r : ℤ) * (Δ.faceCount 0 : ℤ) := by
  rw [hVector_eq_sum_faceCount hr, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.choose_one_right]; ring

/-- The top `h`-vector entry `h_r(Δ; r)` equals `(Δ.hPolynomial r).eval 0`. -/
theorem hVector_self_eq_eval_zero_hPolynomial (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.hVector r r = (Δ.hPolynomial r).eval 0 := by
  rw [hVector_def, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]

/-- When every face of `Δ` has cardinality at most `r`, evaluating `Δ.hPolynomial r` at `0`
computes the signed reduced Euler characteristic `(-1) ^ (r + 1) * Δ.reducedEulerChar`. -/
theorem eval_zero_hPolynomial_eq_reducedEulerChar_of_card_le {Δ : LowerSet (Finset V)} {r : ℕ}
    (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    (Δ.hPolynomial r).eval 0 = (-1 : ℤ) ^ (r + 1) * Δ.reducedEulerChar := by
  rw [eval_zero_hPolynomial, reducedEulerChar_eq_sum_faceCount_of_card_le hΔ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ (r - k) := by
    rw [← pow_add, show r + 1 + (k + 1) = (r - k) + 2 * (k + 1) by omega,
      pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  rw [← mul_assoc, hpow, mul_comm]

/-- When every face of `Δ` has cardinality at most `r` (so `dim Δ ≤ r - 1`), the top `h`-number
satisfies `h_r(Δ; r) = (-1) ^ (r + 1) * Δ.reducedEulerChar = (-1) ^ (r - 1) * χ̃(Δ)`. -/
theorem hVector_self_eq_reducedEulerChar_of_card_le {Δ : LowerSet (Finset V)} {r : ℕ}
    (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    Δ.hVector r r = (-1 : ℤ) ^ (r + 1) * Δ.reducedEulerChar := by
  rw [hVector_self_eq_eval_zero_hPolynomial,
    eval_zero_hPolynomial_eq_reducedEulerChar_of_card_le hΔ]

/-- Summing all `h`-vector entries `h_0, …, h_r` recovers `(Δ.hPolynomial r).eval 1`, which
equals `Δ.faceCount r`. -/
theorem sum_hVector_eq_faceCount_self (Δ : LowerSet (Finset V)) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), Δ.hVector r j = Δ.faceCount r := by
  have heval := eval_one_hPolynomial Δ r
  rw [hPolynomial_eq_sum_hVector, Polynomial.eval_finsetSum] at heval
  simpa using heval

/-- Full simplex `f`-polynomial: for `σ : Finset V` with `σ.card = r`,
`(LowerSet.Iic σ).fPolynomial r = (X + 1) ^ r`. -/
theorem fPolynomial_Iic {σ : Finset V} {r : ℕ} (hσ : σ.card = r) :
    (LowerSet.Iic σ).fPolynomial r = (Polynomial.X + 1) ^ r := by
  subst hσ; rw [fPolynomial_def, add_comm (Polynomial.X : Polynomial ℤ) 1, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [faceCount_Iic, one_pow, one_mul, mul_comm, Polynomial.C_eq_natCast]

/-- Full simplex `h`-polynomial: for `σ : Finset V` with `σ.card = r`,
`(LowerSet.Iic σ).hPolynomial r = X ^ r`. -/
theorem hPolynomial_Iic {σ : Finset V} {r : ℕ} (hσ : σ.card = r) :
    (LowerSet.Iic σ).hPolynomial r = Polynomial.X ^ r := by
  rw [hPolynomial_eq_fPolynomial_comp, fPolynomial_Iic hσ, Polynomial.pow_comp,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]

/-- Full simplex `h`-vector at `j = 0`: `(LowerSet.Iic σ).hVector r 0 = 1` when `σ.card = r`. -/
theorem hVector_Iic_zero {σ : Finset V} {r : ℕ} (hσ : σ.card = r) :
    (LowerSet.Iic σ).hVector r 0 = 1 := by
  rw [hVector_def, hPolynomial_Iic hσ, Nat.sub_zero, Polynomial.coeff_X_pow_self]

/-- Full simplex `h`-vector for `0 < j`: `(LowerSet.Iic σ).hVector r j = 0` when `σ.card = r`
and `0 < j ≤ r`. -/
theorem hVector_Iic_eq_zero_of_pos {σ : Finset V} {r j : ℕ} (hσ : σ.card = r)
    (hj0 : 0 < j) (hjr : j ≤ r) : (LowerSet.Iic σ).hVector r j = 0 := by
  have hne : r - j ≠ r := by omega
  rw [hVector_def, hPolynomial_Iic hσ, Polynomial.coeff_X_pow, ite_eq_right hne]

/-- Unified closed form for `(LowerSet.Iic σ).hVector r j` across `j ≤ r` when `σ.card = r`. -/
theorem hVector_Iic_of_le {σ : Finset V} {r j : ℕ} (hσ : σ.card = r) (hjr : j ≤ r) :
    (LowerSet.Iic σ).hVector r j = if j = 0 then 1 else 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
  · simp [hVector_Iic_zero hσ]
  · simp [hj0.ne', hVector_Iic_eq_zero_of_pos hσ hj0 hjr]

/-- Simplex boundary `f`-polynomial identity: for `σ : Finset V` with `σ.card = r + 1`,
`X * (LowerSet.Iio σ).fPolynomial r + 1 = (X + 1) ^ (r + 1)`. -/
theorem X_mul_fPolynomial_Iio_add_one {σ : Finset V} {r : ℕ} (hσ : σ.card = r + 1) :
    Polynomial.X * (LowerSet.Iio σ).fPolynomial r + 1 = (Polynomial.X + 1) ^ (r + 1) := by
  rw [← fPolynomial_Iic hσ, fPolynomial_def (LowerSet.Iic σ) (r + 1),
    Finset.sum_range_succ, faceCount_Iic, hσ, Nat.choose_self, Nat.cast_one, map_one,
    Nat.sub_self, pow_zero, mul_one]
  congr 1; rw [fPolynomial_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_lt : k < σ.card := by omega
  have hsub : r + 1 - k = (r - k) + 1 := by omega
  rw [faceCount_Iio_of_lt hk_lt, faceCount_Iic, hσ, hsub, pow_succ']; ring

/-- Simplex boundary `h`-polynomial functional identity: for `σ : Finset V` with `σ.card = r + 1`,
`(X - 1) * (LowerSet.Iio σ).hPolynomial r + 1 = X ^ (r + 1)`. -/
theorem X_sub_one_mul_hPolynomial_Iio_add_one {σ : Finset V} {r : ℕ} (hσ : σ.card = r + 1) :
    (Polynomial.X - 1) * (LowerSet.Iio σ).hPolynomial r + 1 = Polynomial.X ^ (r + 1) := by
  have hcomp := congrArg (fun p : Polynomial ℤ ↦ p.comp (Polynomial.X - 1))
    (X_mul_fPolynomial_Iio_add_one hσ)
  simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    hPolynomial_eq_fPolynomial_comp, sub_add_cancel] using hcomp

/-- Simplex boundary `h`-polynomial closed form: for `σ : Finset V` with `σ.card = r + 1`
(the `(r - 1)`-sphere `∂Δ^r`),
`(LowerSet.Iio σ).hPolynomial r = ∑ j ∈ Finset.range (r + 1), X ^ j`. -/
theorem hPolynomial_Iio {σ : Finset V} {r : ℕ} (hσ : σ.card = r + 1) :
    (LowerSet.Iio σ).hPolynomial r = ∑ j ∈ Finset.range (r + 1), Polynomial.X ^ j := by
  have hmonic : (Polynomial.X - 1 : Polynomial ℤ).Monic := by
    rw [show (1 : Polynomial ℤ) = Polynomial.C 1 from Polynomial.C_1.symm]
    exact Polynomial.monic_X_sub_C (1 : ℤ)
  have h1 : (Polynomial.X - 1) * (LowerSet.Iio σ).hPolynomial r = Polynomial.X ^ (r + 1) - 1 :=
    eq_sub_of_add_eq (X_sub_one_mul_hPolynomial_Iio_add_one hσ)
  have h2 : (Polynomial.X - 1 : Polynomial ℤ) * ∑ j ∈ Finset.range (r + 1), Polynomial.X ^ j =
      Polynomial.X ^ (r + 1) - 1 := by rw [mul_comm, geom_sum_mul]
  have hdiff : (Polynomial.X - 1 : Polynomial ℤ) *
      ((LowerSet.Iio σ).hPolynomial r - ∑ j ∈ Finset.range (r + 1), Polynomial.X ^ j) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  exact sub_eq_zero.mp (hmonic.mul_right_eq_zero_iff.mp hdiff)

/-- Every `h`-vector entry of the simplex boundary `LowerSet.Iio σ` at rank `r` (when
`σ.card = r + 1`) equals `1`: `(1, 1, …, 1)`. -/
theorem hVector_Iio {σ : Finset V} {r j : ℕ} (hσ : σ.card = r + 1) (hj : j ≤ r) :
    (LowerSet.Iio σ).hVector r j = 1 := by
  rw [hVector_def, hPolynomial_Iio hσ, Polynomial.finsetSum_coeff, Finset.sum_eq_single (r - j)]
  · exact Polynomial.coeff_X_pow_self (r - j)
  · exact fun i _ hij ↦ by rw [Polynomial.coeff_X_pow, ite_eq_right hij.symm]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

end PolynomialsAndHVector

/-! ### Dehn–Sommerville Palindromic Symmetry and Concrete Fin 3 Witnesses -/

section DehnSommerville

variable {V : Type*} [Fintype V]

/-- A finite simplicial complex `Δ : LowerSet (Finset V)` satisfies the **Dehn–Sommerville
equations** at target rank `r : ℕ` if its `h`-vector is palindromic:
`h_j(Δ; r) = h_{r - j}(Δ; r)` for every `j ≤ r`. -/
def IsDehnSommerville (Δ : LowerSet (Finset V)) (r : ℕ) : Prop :=
  ∀ j ≤ r, Δ.hVector r j = Δ.hVector r (r - j)

/-- Definitional formula for `LowerSet.IsDehnSommerville`. -/
lemma isDehnSommerville_def (Δ : LowerSet (Finset V)) (r : ℕ) :
    Δ.IsDehnSommerville r = (∀ j ≤ r, Δ.hVector r j = Δ.hVector r (r - j)) := (rfl)

/-- Unfolding `LowerSet.IsDehnSommerville` to palindromic `h`-vector symmetry. -/
@[simp, grind =] lemma isDehnSommerville_iff {Δ : LowerSet (Finset V)} {r : ℕ} :
    Δ.IsDehnSommerville r ↔ ∀ j ≤ r, Δ.hVector r j = Δ.hVector r (r - j) := Iff.rfl

/-- Coefficient-level characterization of Dehn–Sommerville symmetry on `Δ.hPolynomial r`:
`Δ.IsDehnSommerville r ↔ ∀ i ≤ r, (Δ.hPolynomial r).coeff i = (Δ.hPolynomial r).coeff (r - i)`. -/
theorem isDehnSommerville_iff_coeff_hPolynomial {Δ : LowerSet (Finset V)} {r : ℕ} :
    Δ.IsDehnSommerville r ↔
      ∀ i ≤ r, (Δ.hPolynomial r).coeff i = (Δ.hPolynomial r).coeff (r - i) := by
  rw [isDehnSommerville_iff]
  refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
  · have hsub : r - (r - i) = i := by omega
    simpa [hVector_def, hsub] using h (r - i) (Nat.sub_le r i)
  · have hsub : r - (r - j) = j := by omega
    simpa [hVector_def, hsub] using (h j hj).symm

/-- At rank `r = 0`, every downward-closed family is trivially Dehn–Sommerville symmetric. -/
theorem isDehnSommerville_zero (Δ : LowerSet (Finset V)) :
    Δ.IsDehnSommerville 0 := fun j hj ↦ by obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl

/-- The empty family `⊥` is vacuously Dehn–Sommerville symmetric at every rank `r`. -/
theorem isDehnSommerville_bot (r : ℕ) :
    (⊥ : LowerSet (Finset V)).IsDehnSommerville r := fun _ _ ↦ by simp

/-- Necessary Euler-characteristic consequence of Dehn–Sommerville symmetry: if all faces of
`Δ` have cardinality at most `r` and `Δ.IsDehnSommerville r`, then
`(-1) ^ (r + 1) * Δ.reducedEulerChar = Δ.faceCount 0` (the classical sphere Euler relation
`χ̃(Δ) = (-1)^{r - 1}` whenever `Δ ≠ ⊥`). -/
theorem reducedEulerChar_of_isDehnSommerville {Δ : LowerSet (Finset V)} {r : ℕ}
    (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) (hDS : Δ.IsDehnSommerville r) :
    (-1 : ℤ) ^ (r + 1) * Δ.reducedEulerChar = Δ.faceCount 0 := by
  have h0 := hDS 0 (Nat.zero_le r)
  rw [Nat.sub_zero, hVector_zero, hVector_self_eq_reducedEulerChar_of_card_le hΔ] at h0
  exact h0.symm

/-- For `1 ≤ r`, no contractible nonempty simplex `LowerSet.Iic σ` with `σ.card = r` satisfies
`IsDehnSommerville` at rank `r` (since `h_0 = 1 ≠ 0 = h_r`). -/
theorem not_isDehnSommerville_Iic_of_pos {σ : Finset V} {r : ℕ}
    (hσ : σ.card = r) (hr : 1 ≤ r) : ¬ (LowerSet.Iic σ).IsDehnSommerville r := by
  intro hDS
  have h0 := hDS 0 (Nat.zero_le r)
  rw [Nat.sub_zero, hVector_Iic_zero hσ, hVector_Iic_eq_zero_of_pos hσ hr le_rfl] at h0
  exact one_ne_zero h0

/-- **Dehn–Sommerville theorem for simplex boundaries**: for every `σ : Finset V` with
`σ.card = r + 1`, the boundary sphere `LowerSet.Iio σ` satisfies `IsDehnSommerville` at rank `r`. -/
theorem isDehnSommerville_Iio {σ : Finset V} {r : ℕ} (hσ : σ.card = r + 1) :
    (LowerSet.Iio σ).IsDehnSommerville r := fun j hj ↦ by
  rw [hVector_Iio hσ hj, hVector_Iio hσ (Nat.sub_le r j)]

end DehnSommerville

section FinThreeWitnesses

/-- The boundary `∂Δ^2 = LowerSet.Iio Finset.univ` of the `2`-simplex on `Fin 3` (`1`-sphere
`S^1`, cycle of length `3`) has `h`-polynomial `1 + X + X^2` at rank `r = 2`. -/
theorem hPolynomial_Iio_univ_fin_three :
    (LowerSet.Iio (Finset.univ : Finset (Fin 3))).hPolynomial 2 =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [hPolynomial_Iio (by simp : (Finset.univ : Finset (Fin 3)).card = 2 + 1),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-- Positive Dehn–Sommerville witness on `Fin 3`: the hollow triangle
`LowerSet.Iio (Finset.univ : Finset (Fin 3))` is Dehn–Sommerville symmetric at rank `r = 2`. -/
theorem isDehnSommerville_Iio_univ_fin_three :
    (LowerSet.Iio (Finset.univ : Finset (Fin 3))).IsDehnSommerville 2 :=
  isDehnSommerville_Iio (by simp : (Finset.univ : Finset (Fin 3)).card = 2 + 1)

/-- Negative Dehn–Sommerville witness on `Fin 3`: the solid `2`-simplex
`⊤ : LowerSet (Finset (Fin 3))` is **not** Dehn–Sommerville symmetric at rank `r = 3`
(`h = (1, 0, 0, 0)`, so `h_0 = 1 ≠ 0 = h_3`). -/
theorem not_isDehnSommerville_top_fin_three :
    ¬ (⊤ : LowerSet (Finset (Fin 3))).IsDehnSommerville 3 := by
  have htop : (⊤ : LowerSet (Finset (Fin 3))) = LowerSet.Iic (Finset.univ : Finset (Fin 3)) := by
    ext σ; simp
  rw [htop]; exact not_isDehnSommerville_Iic_of_pos (by simp) (by decide)

/-- Non-vacuity witness: there exists a nonempty Dehn–Sommerville complex of rank `2` on `Fin 3`. -/
theorem exists_ne_bot_isDehnSommerville_fin_three :
    ∃ Δ : LowerSet (Finset (Fin 3)), Δ ≠ ⊥ ∧ Δ.IsDehnSommerville 2 :=
  ⟨LowerSet.Iio Finset.univ,
    empty_mem_finset_iff_ne_bot.mp
      (LowerSet.mem_Iio_iff.mpr (Finset.empty_ssubset.mpr Finset.univ_nonempty)),
    isDehnSommerville_Iio_univ_fin_three⟩

/-- Non-tautology witness: there exists a nonempty complex on `Fin 3` failing Dehn–Sommerville
symmetry at rank `3`. -/
theorem exists_ne_bot_not_isDehnSommerville_fin_three :
    ∃ Δ : LowerSet (Finset (Fin 3)), Δ ≠ ⊥ ∧ ¬ Δ.IsDehnSommerville 3 :=
  ⟨⊤, top_ne_bot, not_isDehnSommerville_top_fin_three⟩

end FinThreeWitnesses

end LowerSet
