module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Hall.Basic

/-!
# Hall's Marriage Theorem with Multiplicities

Given an indexed family of finite sets `E : ι → Finset α` and a multiplicity (demand) function
`ℓ : ι → ℕ`, a pairwise disjoint family of subsets `V : ι → Finset α` satisfying `V i ⊆ E i` and
`#(V i) = ℓ i` for every `i : ι` exists if and only if for every finite subset `T : Finset ι` of
indices, the total demand `∑ i ∈ T, ℓ i` does not exceed the cardinality `#(T.biUnion E)` of the
union of the available sets over `T`.

We prove this characterization for arbitrary (possibly infinite) index types `ι` by reducing the
multiplicity system to a standard system of distinct representatives over the cloned index type
`Σ i : ι, Fin (ℓ i)` and applying Mathlib's infinite Hall theorem
(`Finset.all_card_le_biUnion_card_iff_exists_injective`). From the global theorem we derive
lower-bound (`ℓ i ≤ #(V i)`) characterizations, relativizations to a finite index subset
`S : Finset ι` via `Set.PairwiseDisjoint`, specializations to uniform demand `k : ℕ`, demand/set
monotonicity without decidable equality, and concrete positive and negative witnesses on
`Fin 3 → Finset (Fin 5)`.

## Main declarations

- `Finset.exists_disjoint_subset_card_eq_iff_exists_sigma_injective`: equivalence between pairwise
  disjoint subfamilies `V i ⊆ E i` of exact cardinalities `#(V i) = ℓ i` and injective cloned
  transversals `(Σ i : ι, Fin (ℓ i)) → α`.
- `Finset.all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq`: Hall's marriage theorem with
  multiplicities on an arbitrary index type `ι`.
- `Finset.all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq`: Hall's marriage
  theorem with multiplicities relativized to `S : Finset ι`.
- `Finset.exists_pairwiseDisjoint_subset_card_eq_of_sum_le`: sufficient Hall sum condition on
  `S : Finset ι` yielding pairwise disjoint subsets of prescribed cardinalities.
- `Finset.all_mul_card_le_biUnion_card_iff_exists_disjoint_subset_card_eq`: uniform-multiplicity
  Hall characterization (`#(V i) = k`).
- `Finset.exists_disjoint_subset_card_eq_mono`: monotonicity of pairwise disjoint subfamily
  existence under shrinking demands and enlarging ambient sets.
- `Finset.hallMultiplicityExample`: concrete family on `Fin 3 → Finset (Fin 5)` witnessing both
  feasibility (`![2, 2, 1]`) and infeasibility (`fun _ ↦ 2`).
-/

@[expose] public section

namespace Finset

section ClonedTransversalAndMonotonicity

variable {ι α : Type*}

/-- For any family of finite sets $E : \iota \to \mathrm{Finset}\,\alpha$ and demand function
$\ell : \iota \to \mathbb{N}$ over arbitrary types $\iota$ and $\alpha$, there exists a pairwise
disjoint family $V : \iota \to \mathrm{Finset}\,\alpha$ satisfying $V_i \subseteq E_i$ and
$|V_i| = \ell(i)$ for all $i : \iota$ if and only if there exists an injective choice map
$f : (\Sigma i : \iota, \mathrm{Fin}\,(\ell(i))) \to \alpha$ with $f(i, r) \in E_i$ for every pair
$(i, r)$. -/
theorem exists_disjoint_subset_card_eq_iff_exists_sigma_injective
    (E : ι → Finset α) (ℓ : ι → ℕ) :
    (∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E i) ∧ ∀ i, #(V i) = ℓ i) ↔
      ∃ f : (Σ i : ι, Fin (ℓ i)) → α, Function.Injective f ∧ ∀ p, f p ∈ E p.1 := by
  classical
  constructor
  · rintro ⟨V, hdisj, hsub, hcard⟩
    let e : ∀ i, V i ≃ Fin (ℓ i) := fun i ↦ (V i).equivFinOfCardEq (hcard i)
    refine ⟨fun p ↦ ((e p.1).symm p.2 : α), ?_, fun p ↦ hsub p.1 ((e p.1).symm p.2).property⟩
    rintro ⟨i, r⟩ ⟨j, s⟩ hij
    by_cases h : i = j
    · subst h
      have hrs : (e i).symm r = (e i).symm s := Subtype.ext hij
      exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq ((e i).symm.injective hrs)⟩
    · dsimp only at hij
      have haj : ((e i).symm r : α) ∈ V j := by
        rw [hij]
        exact ((e j).symm s).property
      exact False.elim (disjoint_left.mp (hdisj h) ((e i).symm r).property haj)
  · rintro ⟨f, hf, hmem⟩
    let emb : ∀ i, Fin (ℓ i) ↪ α := fun i ↦
      ⟨fun r ↦ f ⟨i, r⟩, fun r s hrs ↦ by
        simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hf hrs⟩
    refine ⟨fun i ↦ univ.map (emb i), ?_, ?_, ?_⟩
    · intro i j hij
      rw [Function.onFun, disjoint_left]
      intro a hai haj
      obtain ⟨r, -, rfl⟩ := mem_map.mp hai
      obtain ⟨s, -, hs⟩ := mem_map.mp haj
      exact hij (congr_arg Sigma.fst (hf hs.symm))
    · intro i a ha
      obtain ⟨r, -, rfl⟩ := mem_map.mp ha
      exact hmem ⟨i, r⟩
    · intro i
      rw [card_map, card_univ, Fintype.card_fin]

/-- Monotonicity of pairwise disjoint subfamily selection on a subset $S \subseteq \iota$: if a
family $V$ is pairwise disjoint on $S$ with $V_i \subseteq E_{1, i}$ and $|V_i| = \ell_2(i)$ for
all $i \in S$, and if $E_{1, i} \subseteq E_{2, i}$ and $\ell_1(i) \le \ell_2(i)$ for all $i \in S$,
then there exists a family $W$ pairwise disjoint on $S$ with $W_i \subseteq E_{2, i}$ and
$|W_i| = \ell_1(i)$ for all $i \in S$. -/
theorem exists_pairwiseDisjoint_subset_card_eq_mono {S : Set ι} {E₁ E₂ : ι → Finset α}
    {ℓ₁ ℓ₂ : ι → ℕ} (hE : ∀ i ∈ S, E₁ i ⊆ E₂ i) (hℓ : ∀ i ∈ S, ℓ₁ i ≤ ℓ₂ i)
    (h : ∃ V : ι → Finset α, S.PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E₁ i) ∧ ∀ i ∈ S, #(V i) = ℓ₂ i) :
    ∃ W : ι → Finset α, S.PairwiseDisjoint W ∧
      (∀ i ∈ S, W i ⊆ E₂ i) ∧ ∀ i ∈ S, #(W i) = ℓ₁ i := by
  classical
  obtain ⟨V, hdisj, hsub, hcard⟩ := h
  have hsub_ex : ∀ i ∈ S, ∃ t ⊆ V i, #t = ℓ₁ i := fun i hi ↦
    exists_subset_card_eq ((hℓ i hi).trans_eq (hcard i hi).symm)
  let W : ι → Finset α := fun i ↦ if hi : i ∈ S then (hsub_ex i hi).choose else ∅
  have hWV : ∀ i (hi : i ∈ S), W i ⊆ V i := by
    intro i hi
    simpa only [W, hi, ↓reduceDIte] using (hsub_ex i hi).choose_spec.1
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact (hdisj hi hj hij).mono (hWV i hi) (hWV j hj)
  · intro i hi
    exact (hWV i hi).trans ((hsub i hi).trans (hE i hi))
  · intro i hi
    simpa only [W, hi, ↓reduceDIte] using (hsub_ex i hi).choose_spec.2

/-- Monotonicity of pairwise disjoint subfamily selection: if there exists a pairwise disjoint
family $V$ satisfying $V_i \subseteq E_{1, i}$ and $|V_i| = \ell_2(i)$ for all $i : \iota$, and if
$E_{1, i} \subseteq E_{2, i}$ and $\ell_1(i) \le \ell_2(i)$ for all $i : \iota$, then there exists
a pairwise disjoint family $W$ satisfying $W_i \subseteq E_{2, i}$ and $|W_i| = \ell_1(i)$ for all
$i : \iota$. -/
theorem exists_disjoint_subset_card_eq_mono {E₁ E₂ : ι → Finset α} {ℓ₁ ℓ₂ : ι → ℕ}
    (hE : ∀ i, E₁ i ⊆ E₂ i) (hℓ : ∀ i, ℓ₁ i ≤ ℓ₂ i)
    (h : ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E₁ i) ∧ ∀ i, #(V i) = ℓ₂ i) :
    ∃ W : ι → Finset α, Pairwise (Function.onFun Disjoint W) ∧
      (∀ i, W i ⊆ E₂ i) ∧ ∀ i, #(W i) = ℓ₁ i := by
  obtain ⟨V, hdisj, hsub, hcard⟩ := h
  obtain ⟨W, hWdisj, hWsub, hWcard⟩ :=
    exists_pairwiseDisjoint_subset_card_eq_mono (S := Set.univ)
      (fun i _ ↦ hE i) (fun i _ ↦ hℓ i)
      ⟨V, fun i _ j _ hij ↦ hdisj hij, fun i _ ↦ hsub i, fun i _ ↦ hcard i⟩
  exact ⟨W, fun i j hij ↦ hWdisj (Set.mem_univ i) (Set.mem_univ j) hij,
    fun i ↦ hWsub i (Set.mem_univ i), fun i ↦ hWcard i (Set.mem_univ i)⟩

end ClonedTransversalAndMonotonicity

section MultiplicityHall

variable {ι α : Type*} [DecidableEq α]

/-- Hall's marriage theorem with multiplicities on an arbitrary (possibly infinite) index type
$\iota$: for a family of finite sets $E : \iota \to \mathrm{Finset}\,\alpha$ and a demand function
$\ell : \iota \to \mathbb{N}$, there exists a pairwise disjoint family
$V : \iota \to \mathrm{Finset}\,\alpha$ with $V_i \subseteq E_i$ and $|V_i| = \ell(i)$ for all
$i : \iota$ if and only if $\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ for every finite
subset $T \subseteq \iota$. -/
theorem all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq
    (E : ι → Finset α) (ℓ : ι → ℕ) :
    (∀ T : Finset ι, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
        (∀ i, V i ⊆ E i) ∧ ∀ i, #(V i) = ℓ i := by
  classical
  rw [exists_disjoint_subset_card_eq_iff_exists_sigma_injective,
    ← all_card_le_biUnion_card_iff_exists_injective (fun p : Σ i : ι, Fin (ℓ i) ↦ E p.1)]
  constructor
  · intro h U
    let T : Finset ι := U.image Sigma.fst
    have hU : U ⊆ T.sigma fun i ↦ (univ : Finset (Fin (ℓ i))) := by
      intro p hp
      exact mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst hp, mem_univ p.2⟩
    calc
      #U ≤ #(T.sigma fun i ↦ (univ : Finset (Fin (ℓ i)))) := card_le_card hU
      _ = ∑ i ∈ T, ℓ i := by simp only [card_sigma, card_univ, Fintype.card_fin]
      _ ≤ #(T.biUnion E) := h T
      _ = #(U.biUnion fun p ↦ E p.1) := by dsimp only [T]; rw [image_biUnion]
  · intro h T
    let U : Finset (Σ i : ι, Fin (ℓ i)) := T.sigma fun _ ↦ univ
    have hsub : U.biUnion (fun p ↦ E p.1) ⊆ T.biUnion E := by
      intro a ha
      obtain ⟨p, hp, haE⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨p.1, (mem_sigma.mp hp).1, haE⟩
    calc
      ∑ i ∈ T, ℓ i = #U := by simp only [U, card_sigma, card_univ, Fintype.card_fin]
      _ ≤ #(U.biUnion fun p ↦ E p.1) := h U
      _ ≤ #(T.biUnion E) := card_le_card hsub

/-- Sufficient Hall sum condition for pairwise disjoint subfamily selection on an arbitrary index
type $\iota$: if $\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ holds for every finite subset
$T \subseteq \iota$, then there exists a pairwise disjoint family $V$ with $V_i \subseteq E_i$ and
$|V_i| = \ell(i)$ for all $i : \iota$. -/
theorem exists_disjoint_subset_card_eq_of_sum_le {E : ι → Finset α} {ℓ : ι → ℕ}
    (h : ∀ T : Finset ι, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) :
    ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E i) ∧ ∀ i, #(V i) = ℓ i :=
  (all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq E ℓ).mp h

/-- Lower-bound form of Hall's marriage theorem with multiplicities: the Hall sum condition
$\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ holds for every finite subset
$T \subseteq \iota$ if and only if there exists a pairwise disjoint family
$V : \iota \to \mathrm{Finset}\,\alpha$ satisfying $V_i \subseteq E_i$ and $\ell(i) \le |V_i|$ for
all $i : \iota$. -/
theorem all_sum_le_biUnion_card_iff_exists_disjoint_subset_le_card
    (E : ι → Finset α) (ℓ : ι → ℕ) :
    (∀ T : Finset ι, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
        (∀ i, V i ⊆ E i) ∧ ∀ i, ℓ i ≤ #(V i) := by
  rw [all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq]
  constructor
  · rintro ⟨V, hdisj, hsub, hcard⟩
    exact ⟨V, hdisj, hsub, fun i ↦ (hcard i).ge⟩
  · rintro ⟨V, hdisj, hsub, hle⟩
    exact exists_disjoint_subset_card_eq_mono (fun _ ↦ Subset.rfl) hle
      ⟨V, hdisj, hsub, fun _ ↦ rfl⟩

/-- If $\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ holds for every finite subset
$T \subseteq \iota$, then there exists a pairwise disjoint family $V$ with $V_i \subseteq E_i$ and
$\ell(i) \le |V_i|$ for all $i : \iota$. -/
theorem exists_disjoint_subset_le_card_of_sum_le {E : ι → Finset α} {ℓ : ι → ℕ}
    (h : ∀ T : Finset ι, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) :
    ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E i) ∧ ∀ i, ℓ i ≤ #(V i) :=
  (all_sum_le_biUnion_card_iff_exists_disjoint_subset_le_card E ℓ).mp h

/-- Hall's marriage theorem with multiplicities relativized to a finite index set
$S \subseteq \iota$: there exists a family $V : \iota \to \mathrm{Finset}\,\alpha$ that is pairwise
disjoint on $S$ and satisfies $V_i \subseteq E_i$ and $|V_i| = \ell(i)$ for all $i \in S$ if and
only if $\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ for every subset $T \subseteq S$. -/
theorem all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq {S : Finset ι}
    (E : ι → Finset α) (ℓ : ι → ℕ) :
    (∀ T ⊆ S, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
        (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(V i) = ℓ i := by
  classical
  constructor
  · intro h
    let ℓ' : ι → ℕ := fun i ↦ if i ∈ S then ℓ i else 0
    have hglobal : ∀ T : Finset ι, ∑ i ∈ T, ℓ' i ≤ #(T.biUnion E) := by
      intro T
      calc
        ∑ i ∈ T, ℓ' i = ∑ i ∈ T ∩ S, ℓ i := by
          dsimp only [ℓ']; rw [← sum_filter, filter_mem_eq_inter]
        _ ≤ #((T ∩ S).biUnion E) := h (T ∩ S) inter_subset_right
        _ ≤ #(T.biUnion E) :=
          card_le_card (biUnion_subset_biUnion_of_subset_left E inter_subset_left)
    obtain ⟨V, hdisj, hsub, hcard⟩ := exists_disjoint_subset_card_eq_of_sum_le hglobal
    refine ⟨V, fun i _ j _ hij ↦ hdisj hij, fun i _ ↦ hsub i, fun i hi ↦ ?_⟩
    simpa only [ℓ', hi, ↓reduceIte] using hcard i
  · rintro ⟨V, hdisj, hsub, hcard⟩ T hTS
    calc
      ∑ i ∈ T, ℓ i = ∑ i ∈ T, #(V i) :=
        sum_congr rfl fun i hi ↦ (hcard i (hTS hi)).symm
      _ = #(T.biUnion V) := (card_biUnion (hdisj.subset (coe_subset.mpr hTS))).symm
      _ ≤ #(T.biUnion E) :=
        card_le_card (biUnion_mono fun i hi ↦ hsub i (hTS hi))

/-- Sufficient Hall sum condition relativized to a finite index set $S \subseteq \iota$: if
$\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ holds for every subset $T \subseteq S$, then
there exists a family $V : \iota \to \mathrm{Finset}\,\alpha$ that is pairwise disjoint on $S$ and
satisfies $V_i \subseteq E_i$ and $|V_i| = \ell(i)$ for all $i \in S$. -/
theorem exists_pairwiseDisjoint_subset_card_eq_of_sum_le {S : Finset ι}
    {E : ι → Finset α} {ℓ : ι → ℕ} (h : ∀ T ⊆ S, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(V i) = ℓ i :=
  (all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq E ℓ).mp h

/-- Lower-bound form of Hall's marriage theorem with multiplicities on a finite index set
$S \subseteq \iota$: the sum condition $\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ holds
for every $T \subseteq S$ if and only if there exists a family $V$ pairwise disjoint on $S$ with
$V_i \subseteq E_i$ and $\ell(i) \le |V_i|$ for all $i \in S$. -/
theorem all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_le_card {S : Finset ι}
    (E : ι → Finset α) (ℓ : ι → ℕ) :
    (∀ T ⊆ S, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
        (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, ℓ i ≤ #(V i) := by
  rw [all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq]
  constructor
  · rintro ⟨V, hdisj, hsub, hcard⟩
    exact ⟨V, hdisj, hsub, fun i hi ↦ (hcard i hi).ge⟩
  · rintro ⟨V, hdisj, hsub, hle⟩
    exact exists_pairwiseDisjoint_subset_card_eq_mono (fun _ _ ↦ Subset.rfl) hle
      ⟨V, hdisj, hsub, fun _ _ ↦ rfl⟩

/-- If $\sum_{i \in T} \ell(i) \le |\bigcup_{i \in T} E_i|$ holds for every subset $T \subseteq S$,
then there exists a family $V$ pairwise disjoint on $S$ with $V_i \subseteq E_i$ and
$\ell(i) \le |V_i|$ for all $i \in S$. -/
theorem exists_pairwiseDisjoint_subset_le_card_of_sum_le {S : Finset ι}
    {E : ι → Finset α} {ℓ : ι → ℕ} (h : ∀ T ⊆ S, ∑ i ∈ T, ℓ i ≤ #(T.biUnion E)) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, ℓ i ≤ #(V i) :=
  (all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_le_card E ℓ).mp h

/-- Uniform-multiplicity Hall characterization on an arbitrary index type $\iota$: for
$k \in \mathbb{N}$, there exists a pairwise disjoint family $V : \iota \to \mathrm{Finset}\,\alpha$
with $V_i \subseteq E_i$ and $|V_i| = k$ for all $i : \iota$ if and only if
$k \cdot |T| \le |\bigcup_{i \in T} E_i|$ for every finite subset $T \subseteq \iota$. -/
theorem all_mul_card_le_biUnion_card_iff_exists_disjoint_subset_card_eq
    (E : ι → Finset α) (k : ℕ) :
    (∀ T : Finset ι, k * #T ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
        (∀ i, V i ⊆ E i) ∧ ∀ i, #(V i) = k := by
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_comm] using
    all_sum_le_biUnion_card_iff_exists_disjoint_subset_card_eq E (fun _ ↦ k)

/-- If $k \cdot |T| \le |\bigcup_{i \in T} E_i|$ holds for every finite subset $T \subseteq \iota$,
then there exists a pairwise disjoint family $V$ with $V_i \subseteq E_i$ and $|V_i| = k$ for all
$i : \iota$. -/
theorem exists_disjoint_subset_card_eq_of_mul_card_le {E : ι → Finset α} {k : ℕ}
    (h : ∀ T : Finset ι, k * #T ≤ #(T.biUnion E)) :
    ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ E i) ∧ ∀ i, #(V i) = k :=
  (all_mul_card_le_biUnion_card_iff_exists_disjoint_subset_card_eq E k).mp h

/-- Lower-bound form of the uniform-multiplicity Hall characterization on an arbitrary index type
$\iota$: for $k \in \mathbb{N}$, the expansion bound $k \cdot |T| \le |\bigcup_{i \in T} E_i|$
holds for every finite subset $T \subseteq \iota$ if and only if there exists a pairwise disjoint
family $V : \iota \to \mathrm{Finset}\,\alpha$ with $V_i \subseteq E_i$ and $k \le |V_i|$ for all
$i : \iota$. -/
theorem all_mul_card_le_biUnion_card_iff_exists_disjoint_subset_le_card
    (E : ι → Finset α) (k : ℕ) :
    (∀ T : Finset ι, k * #T ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, Pairwise (Function.onFun Disjoint V) ∧
        (∀ i, V i ⊆ E i) ∧ ∀ i, k ≤ #(V i) := by
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_comm] using
    all_sum_le_biUnion_card_iff_exists_disjoint_subset_le_card E (fun _ ↦ k)

/-- Uniform-multiplicity Hall characterization relativized to a finite index set
$S \subseteq \iota$: for $k \in \mathbb{N}$, there exists a family $V$ pairwise disjoint on $S$ with
$V_i \subseteq E_i$ and $|V_i| = k$ for all $i \in S$ if and only if
$k \cdot |T| \le |\bigcup_{i \in T} E_i|$ for every subset $T \subseteq S$. -/
theorem all_mul_card_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq {S : Finset ι}
    (E : ι → Finset α) (k : ℕ) :
    (∀ T ⊆ S, k * #T ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
        (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(V i) = k := by
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_comm] using
    all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq (S := S) E (fun _ ↦ k)

/-- If $k \cdot |T| \le |\bigcup_{i \in T} E_i|$ holds for every subset $T \subseteq S$, then there
exists a family $V$ pairwise disjoint on $S$ with $V_i \subseteq E_i$ and $|V_i| = k$ for all
$i \in S$. -/
theorem exists_pairwiseDisjoint_subset_card_eq_of_mul_card_le {S : Finset ι}
    {E : ι → Finset α} {k : ℕ} (h : ∀ T ⊆ S, k * #T ≤ #(T.biUnion E)) :
    ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
      (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, #(V i) = k :=
  (all_mul_card_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq E k).mp h

/-- Lower-bound form of the uniform-multiplicity Hall characterization relativized to a finite
index set $S \subseteq \iota$: for $k \in \mathbb{N}$, the expansion bound
$k \cdot |T| \le |\bigcup_{i \in T} E_i|$ holds for every subset $T \subseteq S$ if and only if
there exists a family $V$ pairwise disjoint on $S$ with $V_i \subseteq E_i$ and $k \le |V_i|$ for
all $i \in S$. -/
theorem all_mul_card_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_le_card {S : Finset ι}
    (E : ι → Finset α) (k : ℕ) :
    (∀ T ⊆ S, k * #T ≤ #(T.biUnion E)) ↔
      ∃ V : ι → Finset α, (S : Set ι).PairwiseDisjoint V ∧
        (∀ i ∈ S, V i ⊆ E i) ∧ ∀ i ∈ S, k ≤ #(V i) := by
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_comm] using
    all_sum_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_le_card (S := S) E (fun _ ↦ k)

end MultiplicityHall

section Witnesses

/-- Concrete three-set family $(\{0, 1, 2, 3\}, \{0, 1, 2, 3\}, \{3, 4\})$ of subsets of
$\mathrm{Fin}\,5$ used to witness both feasibility and infeasibility of Hall's multiplicity
condition. -/
def hallMultiplicityExample : Fin 3 → Finset (Fin 5) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 3}, {3, 4}]

/-- Definitional expansion of `Finset.hallMultiplicityExample`. -/
theorem hallMultiplicityExample_def :
    hallMultiplicityExample = ![{0, 1, 2, 3}, {0, 1, 2, 3}, {3, 4}] :=
  rfl

/-- Evaluation of `Finset.hallMultiplicityExample` at index $0$. -/
@[simp, grind =]
theorem hallMultiplicityExample_zero : hallMultiplicityExample 0 = {0, 1, 2, 3} :=
  rfl

/-- Evaluation of `Finset.hallMultiplicityExample` at index $1$. -/
@[simp, grind =]
theorem hallMultiplicityExample_one : hallMultiplicityExample 1 = {0, 1, 2, 3} :=
  rfl

/-- Evaluation of `Finset.hallMultiplicityExample` at index $2$. -/
@[simp, grind =]
theorem hallMultiplicityExample_two : hallMultiplicityExample 2 = {3, 4} :=
  rfl

/-- Positive non-vacuity witness: the family `Finset.hallMultiplicityExample` admits pairwise
disjoint subsets of exact demands $(2, 2, 1)$. -/
theorem exists_disjoint_subset_hallMultiplicityExample :
    ∃ V : Fin 3 → Finset (Fin 5), Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ hallMultiplicityExample i) ∧
      ∀ i, #(V i) = (![2, 2, 1] : Fin 3 → ℕ) i :=
  exists_disjoint_subset_card_eq_of_sum_le (by decide)

/-- Explicit Hall sum violation on the full index set: for `Finset.hallMultiplicityExample`, the
union of all three sets has cardinality $5$, which is strictly less than the uniform demand sum
$\sum_{i \in \mathrm{Fin}\,3} 2 = 6$. -/
theorem card_biUnion_univ_lt_sum_two_hallMultiplicityExample :
    #(univ.biUnion hallMultiplicityExample) < ∑ _i : Fin 3, 2 := by
  decide

/-- Stronger negative witness: the family `Finset.hallMultiplicityExample` admits no pairwise
disjoint subsets each of cardinality at least $2$. -/
theorem not_exists_disjoint_subset_two_le_hallMultiplicityExample :
    ¬ ∃ V : Fin 3 → Finset (Fin 5), Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ hallMultiplicityExample i) ∧ ∀ i, 2 ≤ #(V i) := by
  rw [← all_sum_le_biUnion_card_iff_exists_disjoint_subset_le_card]
  intro h
  exact (h univ).not_gt card_biUnion_univ_lt_sum_two_hallMultiplicityExample

/-- Negative witness: the family `Finset.hallMultiplicityExample` admits no pairwise disjoint
subsets of uniform cardinality $2$, since $2 \cdot 3 = 6 > 5 = |\mathrm{Fin}\,5|$. -/
theorem not_exists_disjoint_subset_two_hallMultiplicityExample :
    ¬ ∃ V : Fin 3 → Finset (Fin 5), Pairwise (Function.onFun Disjoint V) ∧
      (∀ i, V i ⊆ hallMultiplicityExample i) ∧ ∀ i, #(V i) = 2 := by
  rintro ⟨V, hdisj, hsub, hcard⟩
  exact not_exists_disjoint_subset_two_le_hallMultiplicityExample
    ⟨V, hdisj, hsub, fun i ↦ (hcard i).ge⟩

end Witnesses

end Finset
