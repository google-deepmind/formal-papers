module

public import PaperLib.Combinatorics.SimpleGraph.CoprimeLabeling
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Odd Prime Labelings of Finite Simple Graphs and Related Open Conjectures

This module develops odd prime labelings (Prajapati and Shah, *Int. J. Res. Anal. Rev.* **5**
(2018), 284–294; Youssef and Almoreed, *Open J. Discrete Appl. Math.* **3** (2020), 33–40) on
canonical Mathlib `SimpleGraph` carriers under standard Lean axioms, building on the classical
prime labeling definitions (`SimpleGraph.IsPrimeLabeling`, `SimpleGraph.IsPrimeLabeled`) in
`PaperLib.Combinatorics.SimpleGraph.CoprimeLabeling`, together with canonical open conjecture
predicates from the graph labeling literature.

## Main declarations

* **Odd prime labelings and odd prime graphs**:
  `SimpleGraph.oddLabelSet`, `SimpleGraph.IsOddPrimeLabeling`, `SimpleGraph.IsOddPrime`,
  bijection/equivalence characterizations (`SimpleGraph.IsOddPrimeLabeling.bijOn`,
  `SimpleGraph.isOddPrimeLabeling_of_equiv`, `SimpleGraph.IsOddPrimeLabeling.exists_equiv`),
  spanning-subgraph monotonicity (`SimpleGraph.IsOddPrimeLabeling.of_le`,
  `SimpleGraph.IsOddPrime.of_le`), and isomorphism invariance (`SimpleGraph.IsOddPrime.of_iso`,
  `SimpleGraph.Iso.isOddPrime_iff`).
* **Edgeless graphs**:
  `SimpleGraph.isOddPrime_bot` showing that every finite edgeless graph is odd prime.
* **Open conjectures**:
  `SimpleGraph.AllTreesPrimeConjecture`, `SimpleGraph.AllTreesOddPrimeConjecture`,
  `SimpleGraph.PrimeImpliesOddPrimeConjecture`,
  `SimpleGraph.GeneralizedPetersenOddPrimeConjecture`, and
  `SimpleGraph.StackedPrismOddPrimeConjecture`, together with finite-carrier equivalences.

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Odd Prime Labelings and Odd Prime Graphs -/

section OddLabelSet

/-- The finite set of the first `n` positive odd integers `{1, 3, ..., 2n - 1}`. -/
def oddLabelSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i ↦ 2 * i + 1)

/-- Definitional unfolding of `SimpleGraph.oddLabelSet`. -/
theorem oddLabelSet_def (n : ℕ) :
    oddLabelSet n = (Finset.range n).image (fun i ↦ 2 * i + 1) := by rfl

@[simp, grind =]
theorem mem_oddLabelSet_iff {n m : ℕ} : m ∈ oddLabelSet n ↔ Odd m ∧ m < 2 * n := by
  rw [oddLabelSet_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact ⟨⟨i, rfl⟩, by omega⟩
  · rintro ⟨⟨i, rfl⟩, hm⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

@[simp]
theorem card_oddLabelSet (n : ℕ) : (oddLabelSet n).card = n := by
  rw [oddLabelSet_def, Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro a b h
    dsimp only at h
    omega

end OddLabelSet

section OddPrimeLabeling

variable {V W : Type*}

/-- An *odd prime labeling* of a finite simple graph `G` is an injective assignment
`ℓ : V → ℕ` taking values in the first `|V|` positive odd integers `{1, 3, ..., 2|V| - 1}`
such that adjacent vertices receive coprime labels. -/
def IsOddPrimeLabeling [Fintype V] (G : SimpleGraph V) (ℓ : V → ℕ) : Prop :=
  Function.Injective ℓ ∧
  (∀ v, ℓ v ∈ oddLabelSet (Fintype.card V)) ∧
  ∀ ⦃u v⦄, G.Adj u v → Nat.Coprime (ℓ u) (ℓ v)

/-- Definitional unfolding of `SimpleGraph.IsOddPrimeLabeling`. -/
theorem isOddPrimeLabeling_def [Fintype V] (G : SimpleGraph V) (ℓ : V → ℕ) :
    G.IsOddPrimeLabeling ℓ =
      (Function.Injective ℓ ∧
        (∀ v, ℓ v ∈ oddLabelSet (Fintype.card V)) ∧
        ∀ ⦃u v⦄, G.Adj u v → Nat.Coprime (ℓ u) (ℓ v)) := by rfl

theorem isOddPrimeLabeling_iff [Fintype V] {G : SimpleGraph V} {ℓ : V → ℕ} :
    G.IsOddPrimeLabeling ℓ ↔
      Function.Injective ℓ ∧
      (∀ v, ℓ v ∈ oddLabelSet (Fintype.card V)) ∧
      ∀ ⦃u v⦄, G.Adj u v → Nat.Coprime (ℓ u) (ℓ v) := by rfl

/-- Every vertex label under an odd prime labeling is odd. -/
theorem IsOddPrimeLabeling.odd [Fintype V] {G : SimpleGraph V} {ℓ : V → ℕ}
    (hℓ : G.IsOddPrimeLabeling ℓ) (v : V) : Odd (ℓ v) :=
  (mem_oddLabelSet_iff.mp (hℓ.2.1 v)).1

/-- Every vertex label under an odd prime labeling is strictly less than `2 * Fintype.card V`. -/
theorem IsOddPrimeLabeling.lt_two_mul_card [Fintype V] {G : SimpleGraph V} {ℓ : V → ℕ}
    (hℓ : G.IsOddPrimeLabeling ℓ) (v : V) : ℓ v < 2 * Fintype.card V :=
  (mem_oddLabelSet_iff.mp (hℓ.2.1 v)).2

/-- An odd prime labeling defines a bijection from `Set.univ : Set V` onto
`(oddLabelSet (Fintype.card V) : Set ℕ)`. -/
theorem IsOddPrimeLabeling.bijOn [Fintype V] {G : SimpleGraph V} {ℓ : V → ℕ}
    (hℓ : G.IsOddPrimeLabeling ℓ) :
    Set.BijOn ℓ Set.univ (oddLabelSet (Fintype.card V) : Set ℕ) := by
  classical
  have hmaps : Set.MapsTo ℓ Set.univ (oddLabelSet (Fintype.card V) : Set ℕ) :=
    fun v _ ↦ Finset.mem_coe.mpr (hℓ.2.1 v)
  have hinj : Set.InjOn ℓ Set.univ := hℓ.1.injOn
  have hsub : Finset.univ.image ℓ ⊆ oddLabelSet (Fintype.card V) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨v, _, rfl⟩
    exact hℓ.2.1 v
  have hcard : (Finset.univ.image ℓ).card = (oddLabelSet (Fintype.card V)).card := by
    rw [Finset.card_image_of_injective _ hℓ.1, Finset.card_univ, card_oddLabelSet]
  have heq : Finset.univ.image ℓ = oddLabelSet (Fintype.card V) :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  refine ⟨hmaps, hinj, fun m hm ↦ ?_⟩
  have hm' : m ∈ Finset.univ.image ℓ := by
    rw [heq]
    exact Finset.mem_coe.mp hm
  rcases Finset.mem_image.mp hm' with ⟨v, _, rfl⟩
  exact ⟨v, Set.mem_univ v, rfl⟩

/-- Constructing an odd prime labeling from a bijection `e : V ≃ Fin (Fintype.card V)`
sending adjacent vertices `u, v` to coprime odd integers `2 * e u + 1` and `2 * e v + 1`. -/
theorem isOddPrimeLabeling_of_equiv [Fintype V] {G : SimpleGraph V}
    (e : V ≃ Fin (Fintype.card V))
    (hcop : ∀ ⦃u v⦄, G.Adj u v → Nat.Coprime (2 * (e u : ℕ) + 1) (2 * (e v : ℕ) + 1)) :
    G.IsOddPrimeLabeling (fun v ↦ 2 * (e v : ℕ) + 1) := by
  refine ⟨?_, ?_, hcop⟩
  · intro u v h
    dsimp only at h
    exact e.injective (Fin.ext (by omega))
  · intro v
    exact mem_oddLabelSet_iff.mpr ⟨⟨(e v : ℕ), rfl⟩, by dsimp only; have := (e v).isLt; omega⟩

/-- Every odd prime labeling arises from a bijection `e : V ≃ Fin (Fintype.card V)` via
`ℓ v = 2 * e v + 1`. -/
theorem IsOddPrimeLabeling.exists_equiv [Fintype V] {G : SimpleGraph V} {ℓ : V → ℕ}
    (hℓ : G.IsOddPrimeLabeling ℓ) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ v, ℓ v = 2 * (e v : ℕ) + 1 := by
  have hlt : ∀ v, ℓ v / 2 < Fintype.card V := fun v ↦ by
    have := hℓ.lt_two_mul_card v
    omega
  have hval : ∀ v, ℓ v = 2 * (ℓ v / 2) + 1 := fun v ↦ by
    rcases hℓ.odd v with ⟨k, hk⟩
    omega
  let f : V → Fin (Fintype.card V) := fun v ↦ ⟨ℓ v / 2, hlt v⟩
  have hf : Function.Injective f := by
    intro u v huv
    have hdiv : ℓ u / 2 = ℓ v / 2 := congrArg Fin.val huv
    exact hℓ.1 (by rw [hval u, hval v, hdiv])
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, (Fintype.card_fin _).symm⟩
  exact ⟨Equiv.ofBijective f hbij, fun v ↦ hval v⟩

/-- An odd prime labeling of `H` restricts to an odd prime labeling of any spanning subgraph
`G ≤ H`. -/
theorem IsOddPrimeLabeling.of_le [Fintype V] {G H : SimpleGraph V} {ℓ : V → ℕ}
    (hℓ : H.IsOddPrimeLabeling ℓ) (hle : G ≤ H) : G.IsOddPrimeLabeling ℓ :=
  ⟨hℓ.1, hℓ.2.1, fun _ _ hadj ↦ hℓ.2.2 (hle hadj)⟩

/-- A finite simple graph `G` is *odd prime* if it admits an odd prime labeling. -/
def IsOddPrime [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ ℓ : V → ℕ, G.IsOddPrimeLabeling ℓ

/-- Definitional unfolding of `SimpleGraph.IsOddPrime`. -/
theorem isOddPrime_def [Fintype V] (G : SimpleGraph V) :
    G.IsOddPrime = (∃ ℓ : V → ℕ, G.IsOddPrimeLabeling ℓ) := by rfl

theorem isOddPrime_iff [Fintype V] {G : SimpleGraph V} :
    G.IsOddPrime ↔ ∃ ℓ : V → ℕ, G.IsOddPrimeLabeling ℓ := by rfl

/-- Transporting odd primality along a graph isomorphism. -/
theorem IsOddPrime.of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsOddPrime) : H.IsOddPrime := by
  rcases hG with ⟨ℓ, hinj, hmem, hcop⟩
  refine ⟨ℓ ∘ e.symm, hinj.comp e.symm.injective, ?_, ?_⟩
  · intro w
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
    simpa [hcard] using hmem (e.symm w)
  · intro u v hadj
    exact hcop (e.symm.map_adj_iff.mpr hadj)

/-- Graph isomorphisms preserve odd primality. -/
theorem Iso.isOddPrime_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsOddPrime ↔ H.IsOddPrime :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every spanning subgraph `G ≤ H` of an odd prime graph `H` is odd prime. -/
theorem IsOddPrime.of_le [Fintype V] {G H : SimpleGraph V}
    (hH : H.IsOddPrime) (hle : G ≤ H) : G.IsOddPrime := by
  rcases hH with ⟨ℓ, hℓ⟩
  exact ⟨ℓ, hℓ.of_le hle⟩

end OddPrimeLabeling

/-! ### 2. Edgeless Graphs -/

section Edgeless

variable {V : Type*}

/-- Every finite edgeless graph `(⊥ : SimpleGraph V)` admits an odd prime labeling. -/
theorem isOddPrime_bot [Fintype V] : (⊥ : SimpleGraph V).IsOddPrime :=
  ⟨_, isOddPrimeLabeling_of_equiv (Fintype.equivFin V) fun _ _ h ↦ False.elim h⟩

end Edgeless

/-! ### 3. Open Conjectures on Prime and Odd Prime Labelings -/

section OpenConjectures

private lemma forall_fintype_iff_fin.{u} (P : ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop)
    (P' : ∀ (n : ℕ), SimpleGraph (Fin n) → Prop)
    (h_iso_to_fin : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}
      {H : SimpleGraph (Fin (Fintype.card V))},
      G ≃g H → (P G ↔ P' (Fintype.card V) H))
    (h_iso_ulift : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (ULift.{u} (Fin n))},
      H ≃g G → (P H ↔ P' n G)) :
    (∀ n (G : SimpleGraph (Fin n)), P' n G) ↔
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V), P G) := by
  constructor
  · intro h V _ G
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    have iso : G ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [H] }
    exact (h_iso_to_fin iso).mpr (h (Fintype.card V) H)
  · intro h n G
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let H : SimpleGraph (ULift.{u} (Fin n)) := G.comap e
    have iso : H ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact (h_iso_ulift iso).mp (h H)

/-- **Entringer–Tout Tree Prime Labeling Conjecture** (Tout, Dabboucy, and Howalla, 1982):
every finite tree admits a prime labeling. -/
def AllTreesPrimeConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → G.IsPrimeLabeled

/-- Definitional unfolding of `SimpleGraph.AllTreesPrimeConjecture`. -/
theorem allTreesPrimeConjecture_def :
    AllTreesPrimeConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → G.IsPrimeLabeled) := by rfl

theorem allTreesPrimeConjecture_iff :
    AllTreesPrimeConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → G.IsPrimeLabeled := by rfl

/-- `AllTreesPrimeConjecture` is equivalent to asserting that every finite tree on any vertex
type `V : Type u` admits a prime labeling. -/
theorem allTreesPrimeConjecture_iff_forall_fintype.{u} :
    AllTreesPrimeConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsTree → G.IsPrimeLabeled := by
  rw [allTreesPrimeConjecture_iff]
  exact forall_fintype_iff_fin
    (P := fun G ↦ G.IsTree → G.IsPrimeLabeled)
    (P' := fun _ G ↦ G.IsTree → G.IsPrimeLabeled)
    (fun iso ↦ imp_congr iso.isTree_iff iso.isPrimeLabeled_iff)
    (fun iso ↦ imp_congr iso.isTree_iff iso.isPrimeLabeled_iff)

/-- **Odd Prime Tree Labeling Conjecture**: every finite tree admits an odd prime labeling. -/
def AllTreesOddPrimeConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → G.IsOddPrime

/-- Definitional unfolding of `SimpleGraph.AllTreesOddPrimeConjecture`. -/
theorem allTreesOddPrimeConjecture_def :
    AllTreesOddPrimeConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → G.IsOddPrime) := by rfl

theorem allTreesOddPrimeConjecture_iff :
    AllTreesOddPrimeConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → G.IsOddPrime := by rfl

/-- `AllTreesOddPrimeConjecture` is equivalent to asserting that every finite tree on any vertex
type `V : Type u` is odd prime. -/
theorem allTreesOddPrimeConjecture_iff_forall_fintype.{u} :
    AllTreesOddPrimeConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsTree → G.IsOddPrime := by
  rw [allTreesOddPrimeConjecture_iff]
  exact forall_fintype_iff_fin
    (P := fun G ↦ G.IsTree → G.IsOddPrime)
    (P' := fun _ G ↦ G.IsTree → G.IsOddPrime)
    (fun iso ↦ imp_congr iso.isTree_iff iso.isOddPrime_iff)
    (fun iso ↦ imp_congr iso.isTree_iff iso.isOddPrime_iff)

/-- **Prime-Implies-Odd-Prime Conjecture** (Prajapati and Shah, 2018; Youssef and Almoreed,
2020): every finite prime-labeled graph admits an odd prime labeling. -/
def PrimeImpliesOddPrimeConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsPrimeLabeled → G.IsOddPrime

/-- Definitional unfolding of `SimpleGraph.PrimeImpliesOddPrimeConjecture`. -/
theorem primeImpliesOddPrimeConjecture_def :
    PrimeImpliesOddPrimeConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsPrimeLabeled → G.IsOddPrime) := by rfl

theorem primeImpliesOddPrimeConjecture_iff :
    PrimeImpliesOddPrimeConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsPrimeLabeled → G.IsOddPrime := by rfl

/-- `PrimeImpliesOddPrimeConjecture` is equivalent to asserting that every finite prime-labeled
graph on any vertex type `V : Type u` is odd prime. -/
theorem primeImpliesOddPrimeConjecture_iff_forall_fintype.{u} :
    PrimeImpliesOddPrimeConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsPrimeLabeled → G.IsOddPrime := by
  rw [primeImpliesOddPrimeConjecture_iff]
  exact forall_fintype_iff_fin
    (P := fun G ↦ G.IsPrimeLabeled → G.IsOddPrime)
    (P' := fun _ G ↦ G.IsPrimeLabeled → G.IsOddPrime)
    (fun iso ↦ imp_congr iso.isPrimeLabeled_iff iso.isOddPrime_iff)
    (fun iso ↦ imp_congr iso.isPrimeLabeled_iff iso.isOddPrime_iff)

/-- **Generalized Petersen Odd Prime Conjecture** (Prajapati and Shah, 2018): every generalized
Petersen graph $\mathrm{GP}(n, k)$ with $n \ge 3$, $k \ge 1$, and $2k < n$ is odd prime. -/
def GeneralizedPetersenOddPrimeConjecture : Prop :=
  ∀ (n k : ℕ) [NeZero n], 3 ≤ n → 1 ≤ k → 2 * k < n →
    (generalizedPetersenGraph n k).IsOddPrime

/-- Definitional unfolding of `SimpleGraph.GeneralizedPetersenOddPrimeConjecture`. -/
theorem generalizedPetersenOddPrimeConjecture_def :
    GeneralizedPetersenOddPrimeConjecture =
      (∀ (n k : ℕ) [NeZero n], 3 ≤ n → 1 ≤ k → 2 * k < n →
        (generalizedPetersenGraph n k).IsOddPrime) := by rfl

theorem generalizedPetersenOddPrimeConjecture_iff :
    GeneralizedPetersenOddPrimeConjecture ↔
      ∀ (n k : ℕ) [NeZero n], 3 ≤ n → 1 ≤ k → 2 * k < n →
        (generalizedPetersenGraph n k).IsOddPrime := by rfl

/-- **Stacked Prism Odd Prime Conjecture**: every Cartesian prism product
$C_k \mathbin{\square} P_n$ with $k \ge 3$ and $n \ge 1$ admits an odd prime labeling. -/
def StackedPrismOddPrimeConjecture : Prop :=
  ∀ (k n : ℕ), 3 ≤ k → 1 ≤ n → (cycleGraph k □ pathGraph n).IsOddPrime

/-- Definitional unfolding of `SimpleGraph.StackedPrismOddPrimeConjecture`. -/
theorem stackedPrismOddPrimeConjecture_def :
    StackedPrismOddPrimeConjecture =
      (∀ (k n : ℕ), 3 ≤ k → 1 ≤ n → (cycleGraph k □ pathGraph n).IsOddPrime) := by rfl

theorem stackedPrismOddPrimeConjecture_iff :
    StackedPrismOddPrimeConjecture ↔
      ∀ (k n : ℕ), 3 ≤ k → 1 ≤ n → (cycleGraph k □ pathGraph n).IsOddPrime := by rfl

end OpenConjectures

end SimpleGraph
