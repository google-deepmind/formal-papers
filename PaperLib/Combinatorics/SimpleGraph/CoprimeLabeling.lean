module

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Data.PNat.Prime
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Prime, Coprime, and Neighborhood-Prime Graph Labelings

This module develops classical multiplicative vertex labelings of undirected simple graphs
`G : SimpleGraph V` with positive-integer labels in `ℕ+`:

1. **Coprime, bounded coprime, prime, and neighborhood-prime labelings**:
   - `SimpleGraph.IsCoprimeLabeling` (injective vertex maps `V → ℕ+` assigning coprime labels to
     adjacent vertices), `SimpleGraph.IsBoundedCoprimeLabeling` (coprime labelings into
     `{1, ..., k}` with `Nat.card V ≤ k`, Berliner et al. 2016), `SimpleGraph.IsPrimeLabeling` and
     `SimpleGraph.IsPrimeLabeled` (Entringer / Tout–Dabboucy–Howalla 1982 bijections onto
     `{1, ..., Nat.card V}` with coprime adjacent labels), and
     `SimpleGraph.IsNeighborhoodPrimeLabeling` / `SimpleGraph.IsNeighborhoodPrimeGraph`
     (Patel–Shrimali 2015 bijections onto `{1, ..., Nat.card V}` whose open neighborhoods of size
     at least `2` have greatest common divisor `1`).
   - Functoriality under spanning subgraphs, graph embeddings, and graph isomorphisms, finite
     pigeonhole characterizations (`SimpleGraph.isPrimeLabeling_iff_injective_and_le`,
     `SimpleGraph.isNeighborhoodPrimeLabeling_iff_injective_and_le`), and the finite neighborhood
     `Finset.gcd` characterization (`SimpleGraph.forall_dvd_neighborSet_eq_one_iff_gcd_eq_one`,
     `SimpleGraph.isNeighborhoodPrimeLabeling_iff_finset_gcd`).
2. **Prime enumeration, universal coprime labelings, and minimum coprime label**:
   - `SimpleGraph.nthPrimePNat` enumerating the primes in `ℕ+`, universal existence
     `SimpleGraph.exists_isCoprimeLabeling` on finite graphs, and the minimum coprime label
     `SimpleGraph.minimumCoprimeLabel` ($\mathfrak{pr}(G)$), proving attainability
     `SimpleGraph.isLeast_minimumCoprimeLabel`, the lower bound
     `SimpleGraph.card_le_minimumCoprimeLabel`, and the exact prime-labeling criterion
     `SimpleGraph.isPrimeLabeled_iff_minimumCoprimeLabel_eq_card`.
3. **Canonical graph families, exact evaluations, and logical independence**:
   - Path graphs `SimpleGraph.pathGraph n` (`SimpleGraph.pathPrimeLabeling`,
     `SimpleGraph.isPrimeLabeling_pathPrimeLabeling`,
     `SimpleGraph.isNeighborhoodPrimeLabeling_pathPrimeLabeling_iff`,
     `SimpleGraph.pathNeighborhoodPrimeLabeling`,
     `SimpleGraph.isNeighborhoodPrimeLabeling_pathNeighborhoodPrimeLabeling`) and cycle graphs
     `SimpleGraph.cycleGraph n` (`SimpleGraph.cyclePrimeLabeling`,
     `SimpleGraph.isPrimeLabeling_cyclePrimeLabeling`).
   - Wheel graphs `SimpleGraph.wheelGraph n` (`SimpleGraph.wheelCoprimeLabeling`,
     `SimpleGraph.isCoprimeLabeling_wheelCoprimeLabeling`), the complete-graph obstruction
     `SimpleGraph.not_isPrimeLabeled_top_of_four_le` and exact classification
     `SimpleGraph.isPrimeLabeled_top_fin_iff`, the isomorphism
     `SimpleGraph.wheelGraphThreeIsoTopFinFour`, exact evaluations
     `SimpleGraph.minimumCoprimeLabel_top_fin_four` and
     `SimpleGraph.minimumCoprimeLabel_wheelGraph_three`, and neighborhood-primality of $K_4$ and
     $W_3$ establishing logical independence of prime and neighborhood-prime labelings.
   - Parity-separated disjoint-prime coprime labelings for finite `2`-colored / bipartite graphs
     (`SimpleGraph.twoColoringCoprimeLabeling`, `SimpleGraph.bipartiteCoprimeLabeling`) and binary
     hypercubes (`SimpleGraph.hypercubeCoprimeLabeling`).

## Main declarations

* `SimpleGraph.IsCoprimeLabeling`, `SimpleGraph.IsBoundedCoprimeLabeling`,
  `SimpleGraph.IsPrimeLabeling`, `SimpleGraph.IsPrimeLabeled`,
  `SimpleGraph.IsNeighborhoodPrimeLabeling`, `SimpleGraph.IsNeighborhoodPrimeGraph`.
* `SimpleGraph.isPrimeLabeling_iff_injective_and_le`,
  `SimpleGraph.isBoundedCoprimeLabeling_card_iff_isPrimeLabeling`,
  `SimpleGraph.exists_isBoundedCoprimeLabeling_iff_exists_isCoprimeLabeling`,
  `SimpleGraph.forall_dvd_neighborSet_eq_one_iff_gcd_eq_one`,
  `SimpleGraph.isNeighborhoodPrimeLabeling_iff_finset_gcd`.
* `SimpleGraph.nthPrimePNat`, `SimpleGraph.exists_isCoprimeLabeling`,
  `SimpleGraph.minimumCoprimeLabel`, `SimpleGraph.isLeast_minimumCoprimeLabel`,
  `SimpleGraph.card_le_minimumCoprimeLabel`,
  `SimpleGraph.isPrimeLabeled_iff_minimumCoprimeLabel_eq_card`.
* `SimpleGraph.pathPrimeLabeling`, `SimpleGraph.pathNeighborhoodPrimeLabeling`,
  `SimpleGraph.cyclePrimeLabeling`, `SimpleGraph.wheelCoprimeLabeling`,
  `SimpleGraph.wheelGraphThreeIsoTopFinFour`, `SimpleGraph.twoColoringCoprimeLabeling`,
  `SimpleGraph.bipartiteCoprimeLabeling`, `SimpleGraph.hypercubeCoprimeLabeling`.

## References

* Anushka Tonapi, Dana Paquin, *On Coprime-Preserving Transformations and Dynamic Coprime
  Labeling*, arXiv:2603.22552 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Coprime, Bounded Coprime, Prime, and Neighborhood-Prime Labelings -/

section Labelings

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- A map `f : V → ℕ+` is a coprime labeling of `G` if `f` is injective and assigns coprime
positive integers to every pair of adjacent vertices. -/
def IsCoprimeLabeling (G : SimpleGraph V) (f : V → ℕ+) : Prop :=
  Function.Injective f ∧ ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v)

/-- Definitional expansion of `SimpleGraph.IsCoprimeLabeling`. -/
theorem isCoprimeLabeling_def (G : SimpleGraph V) (f : V → ℕ+) :
    G.IsCoprimeLabeling f =
      (Function.Injective f ∧ ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v)) := rfl

@[simp, grind =] theorem isCoprimeLabeling_iff {f : V → ℕ+} :
    G.IsCoprimeLabeling f ↔
      Function.Injective f ∧ ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v) := Iff.rfl

/-- Every coprime labeling is injective. -/
theorem IsCoprimeLabeling.injective {f : V → ℕ+} (hf : G.IsCoprimeLabeling f) :
    Function.Injective f := hf.1

/-- Adjacent vertices carry coprime `ℕ+` labels under a coprime labeling. -/
theorem IsCoprimeLabeling.coprime {f : V → ℕ+} (hf : G.IsCoprimeLabeling f) ⦃u v : V⦄
    (hadj : G.Adj u v) : (f u).Coprime (f v) := hf.2 hadj

/-- Adjacent vertices carry `Nat.Coprime` labels under a coprime labeling. -/
theorem IsCoprimeLabeling.nat_coprime {f : V → ℕ+} (hf : G.IsCoprimeLabeling f) ⦃u v : V⦄
    (hadj : G.Adj u v) : Nat.Coprime (f u : ℕ) (f v : ℕ) :=
  PNat.coprime_coe.mpr (hf.coprime hadj)

/-- Anti-monotonicity of coprime labelings along spanning subgraphs `G ≤ G'`. -/
theorem IsCoprimeLabeling.mono {f : V → ℕ+} (hle : G ≤ G') (hf : G'.IsCoprimeLabeling f) :
    G.IsCoprimeLabeling f :=
  ⟨hf.injective, fun _ _ hadj ↦ hf.coprime (hle hadj)⟩

/-- Pulling back a coprime labeling along a graph embedding `e : H ↪g G` yields a coprime labeling
of `H`. -/
theorem IsCoprimeLabeling.comp_embedding (e : H ↪g G) {f : V → ℕ+} (hf : G.IsCoprimeLabeling f) :
    H.IsCoprimeLabeling (f ∘ e) :=
  ⟨hf.injective.comp e.injective, fun _ _ hadj ↦ hf.coprime (e.map_adj_iff.mpr hadj)⟩

/-- Graph isomorphisms preserve and reflect coprime labelings under composition. -/
theorem isCoprimeLabeling_comp_iso_iff (e : H ≃g G) {f : V → ℕ+} :
    H.IsCoprimeLabeling (f ∘ e) ↔ G.IsCoprimeLabeling f :=
  ⟨fun hf ↦ by simpa [Function.comp_def] using hf.comp_embedding e.symm.toEmbedding,
    fun hf ↦ hf.comp_embedding e.toEmbedding⟩

/-- On an edgeless graph `⊥`, coprime labelings are precisely injective maps `V → ℕ+`. -/
theorem isCoprimeLabeling_bot_iff {f : V → ℕ+} :
    (⊥ : SimpleGraph V).IsCoprimeLabeling f ↔ Function.Injective f :=
  ⟨IsCoprimeLabeling.injective, fun hinj ↦ ⟨hinj, fun _ _ h ↦ False.elim h⟩⟩

/-- A map `f : V → ℕ+` is a `k`-bounded coprime labeling of `G` (Berliner et al., 2016) if
`Nat.card V ≤ k`, `f` is injective, `(f v : ℕ) ≤ k` for every `v`, and adjacent labels are
coprime. -/
def IsBoundedCoprimeLabeling (G : SimpleGraph V) (k : ℕ) (f : V → ℕ+) : Prop :=
  Nat.card V ≤ k ∧ Function.Injective f ∧ (∀ v : V, (f v : ℕ) ≤ k) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v)

/-- Definitional expansion of `SimpleGraph.IsBoundedCoprimeLabeling`. -/
theorem isBoundedCoprimeLabeling_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ+) :
    G.IsBoundedCoprimeLabeling k f =
      (Nat.card V ≤ k ∧ Function.Injective f ∧ (∀ v : V, (f v : ℕ) ≤ k) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v)) := rfl

@[simp, grind =] theorem isBoundedCoprimeLabeling_iff {k : ℕ} {f : V → ℕ+} :
    G.IsBoundedCoprimeLabeling k f ↔
      Nat.card V ≤ k ∧ Function.Injective f ∧ (∀ v : V, (f v : ℕ) ≤ k) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v) := Iff.rfl

/-- Every `k`-bounded coprime labeling satisfies `Nat.card V ≤ k`. -/
theorem IsBoundedCoprimeLabeling.card_le {k : ℕ} {f : V → ℕ+}
    (hf : G.IsBoundedCoprimeLabeling k f) : Nat.card V ≤ k := hf.1

/-- Every `k`-bounded coprime labeling is injective. -/
theorem IsBoundedCoprimeLabeling.injective {k : ℕ} {f : V → ℕ+}
    (hf : G.IsBoundedCoprimeLabeling k f) : Function.Injective f := hf.2.1

/-- Every vertex label under a `k`-bounded coprime labeling is at most `k`. -/
theorem IsBoundedCoprimeLabeling.le {k : ℕ} {f : V → ℕ+} (hf : G.IsBoundedCoprimeLabeling k f)
    (v : V) : (f v : ℕ) ≤ k := hf.2.2.1 v

/-- Adjacent vertices carry coprime labels under a `k`-bounded coprime labeling. -/
theorem IsBoundedCoprimeLabeling.coprime {k : ℕ} {f : V → ℕ+}
    (hf : G.IsBoundedCoprimeLabeling k f) ⦃u v : V⦄ (hadj : G.Adj u v) : (f u).Coprime (f v) :=
  hf.2.2.2 hadj

/-- Every `k`-bounded coprime labeling is a coprime labeling. -/
theorem IsBoundedCoprimeLabeling.isCoprimeLabeling {k : ℕ} {f : V → ℕ+}
    (hf : G.IsBoundedCoprimeLabeling k f) : G.IsCoprimeLabeling f :=
  ⟨hf.injective, hf.coprime⟩

/-- Any graph admitting a `k`-bounded coprime labeling has a finite vertex type. -/
theorem IsBoundedCoprimeLabeling.finite {k : ℕ} {f : V → ℕ+}
    (hf : G.IsBoundedCoprimeLabeling k f) : Finite V := by
  let toFin : V → Fin k := fun v ↦ ⟨(f v : ℕ) - 1, by have := (f v).pos; have := hf.le v; omega⟩
  refine Finite.of_injective toFin fun u v huv ↦ ?_
  have hsub : (f u : ℕ) - 1 = (f v : ℕ) - 1 := congrArg Fin.val huv
  have hu := (f u).pos; have hv := (f v).pos
  exact hf.injective (PNat.eq (by omega))

/-- Anti-monotonicity of `k`-bounded coprime labelings along spanning subgraphs `G ≤ G'`. -/
theorem IsBoundedCoprimeLabeling.anti_left {k : ℕ} {f : V → ℕ+} (hle : G ≤ G')
    (hf : G'.IsBoundedCoprimeLabeling k f) : G.IsBoundedCoprimeLabeling k f :=
  ⟨hf.card_le, hf.injective, hf.le, fun _ _ hadj ↦ hf.coprime (hle hadj)⟩

/-- Upward monotonicity of `k`-bounded coprime labelings in the label bound `k`. -/
theorem IsBoundedCoprimeLabeling.mono_right {k k' : ℕ} {f : V → ℕ+} (hk : k ≤ k')
    (hf : G.IsBoundedCoprimeLabeling k f) : G.IsBoundedCoprimeLabeling k' f :=
  ⟨hf.card_le.trans hk, hf.injective, fun v ↦ (hf.le v).trans hk, hf.coprime⟩

/-- Graph isomorphisms preserve and reflect `k`-bounded coprime labelings under composition. -/
theorem isBoundedCoprimeLabeling_comp_iso_iff (e : H ≃g G) {k : ℕ} {f : V → ℕ+} :
    H.IsBoundedCoprimeLabeling k (f ∘ e) ↔ G.IsBoundedCoprimeLabeling k f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hcop := (isCoprimeLabeling_comp_iso_iff e).mp hf.isCoprimeLabeling
    exact ⟨(Nat.card_congr e.toEquiv).symm ▸ hf.card_le, hcop.injective,
      fun v ↦ by simpa [Function.comp_apply] using hf.le (e.symm v), hcop.coprime⟩
  · exact ⟨(Nat.card_congr e.toEquiv) ▸ hf.card_le, hf.injective.comp e.injective,
      fun w ↦ hf.le (e w), fun _ _ hadj ↦ hf.coprime (e.map_adj_iff.mpr hadj)⟩

/-- On a finite vertex type, `G` admits a `k`-bounded coprime labeling for some `k` if and only if
`G` admits a coprime labeling. -/
theorem exists_isBoundedCoprimeLabeling_iff_exists_isCoprimeLabeling [Finite V] :
    (∃ k f, G.IsBoundedCoprimeLabeling k f) ↔ ∃ f, G.IsCoprimeLabeling f := by
  refine ⟨fun ⟨_, f, hf⟩ ↦ ⟨f, hf.isCoprimeLabeling⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  cases nonempty_fintype V
  refine ⟨Nat.card V + ∑ v : V, (f v : ℕ), f, Nat.le_add_right _ _, hf.injective, fun v ↦ ?_,
    hf.coprime⟩
  exact (Finset.single_le_sum (fun u _ ↦ Nat.zero_le (f u : ℕ)) (Finset.mem_univ v)).trans
    (Nat.le_add_left _ _)

private lemma bijOn_univ_of_injective_of_le_card {f : V → ℕ+} (hinj : Function.Injective f)
    (hle : ∀ v : V, (f v : ℕ) ≤ Nat.card V) :
    Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} := by
  let toFin : V → Fin (Nat.card V) := fun v ↦
    ⟨(f v : ℕ) - 1, by have := (f v).pos; have := hle v; omega⟩
  have htoFin_inj : Function.Injective toFin := fun u v huv ↦ by
    have hsub : (f u : ℕ) - 1 = (f v : ℕ) - 1 := congrArg Fin.val huv
    have hu := (f u).pos; have hv := (f v).pos
    exact hinj (PNat.eq (by omega))
  have hsurj : Function.Surjective toFin :=
    (htoFin_inj.bijective_of_nat_card_le (by rw [Nat.card_fin])).2
  refine ⟨fun v _ ↦ hle v, hinj.injOn, fun m hm ↦ ?_⟩
  have hm_lt : (m : ℕ) - 1 < Nat.card V := by
    have := m.pos; have : (m : ℕ) ≤ Nat.card V := hm; omega
  obtain ⟨v, hv⟩ := hsurj ⟨(m : ℕ) - 1, hm_lt⟩
  refine ⟨v, Set.mem_univ v, PNat.eq ?_⟩
  have hval : (f v : ℕ) - 1 = (m : ℕ) - 1 := congrArg Fin.val hv
  have hfv := (f v).pos; have hmpos := m.pos
  omega

/-- A map `f : V → ℕ+` is a prime labeling of `G` (Entringer; Tout–Dabboucy–Howalla, 1982) if `f`
maps `Set.univ` bijectively onto `{m : ℕ+ | (m : ℕ) ≤ Nat.card V}` and assigns coprime labels to
adjacent vertices. -/
def IsPrimeLabeling (G : SimpleGraph V) (f : V → ℕ+) : Prop :=
  Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v)

/-- Definitional expansion of `SimpleGraph.IsPrimeLabeling`. -/
theorem isPrimeLabeling_def (G : SimpleGraph V) (f : V → ℕ+) :
    G.IsPrimeLabeling f =
      (Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v)) := rfl

@[simp, grind =] theorem isPrimeLabeling_iff {f : V → ℕ+} :
    G.IsPrimeLabeling f ↔
      Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v) := Iff.rfl

/-- Bijection component of a prime labeling onto `{1, ..., Nat.card V}`. -/
theorem IsPrimeLabeling.bijOn {f : V → ℕ+} (hf : G.IsPrimeLabeling f) :
    Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} := hf.1

/-- Edge-coprimality component of a prime labeling. -/
theorem IsPrimeLabeling.coprime {f : V → ℕ+} (hf : G.IsPrimeLabeling f) ⦃u v : V⦄
    (hadj : G.Adj u v) : (f u).Coprime (f v) := hf.2 hadj

/-- Every prime labeling is injective. -/
theorem IsPrimeLabeling.injective {f : V → ℕ+} (hf : G.IsPrimeLabeling f) :
    Function.Injective f := Set.injOn_univ.mp hf.bijOn.injOn

/-- Every label under a prime labeling is at most `Nat.card V`. -/
theorem IsPrimeLabeling.le_card {f : V → ℕ+} (hf : G.IsPrimeLabeling f) (v : V) :
    (f v : ℕ) ≤ Nat.card V := hf.bijOn.mapsTo (Set.mem_univ v)

/-- Every positive integer `m ≤ Nat.card V` appears as a vertex label under a prime labeling. -/
theorem IsPrimeLabeling.exists_eq_of_le {f : V → ℕ+} (hf : G.IsPrimeLabeling f) {m : ℕ+}
    (hm : (m : ℕ) ≤ Nat.card V) : ∃ v : V, f v = m := by
  obtain ⟨v, -, rfl⟩ := hf.bijOn.surjOn hm; exact ⟨v, rfl⟩

/-- Every prime labeling is a `Nat.card V`-bounded coprime labeling. -/
theorem IsPrimeLabeling.isBoundedCoprimeLabeling {f : V → ℕ+} (hf : G.IsPrimeLabeling f) :
    G.IsBoundedCoprimeLabeling (Nat.card V) f :=
  ⟨le_rfl, hf.injective, hf.le_card, hf.coprime⟩

/-- Every prime labeling is a coprime labeling. -/
theorem IsPrimeLabeling.isCoprimeLabeling {f : V → ℕ+} (hf : G.IsPrimeLabeling f) :
    G.IsCoprimeLabeling f :=
  hf.isBoundedCoprimeLabeling.isCoprimeLabeling

/-- Pigeonhole characterization of prime labelings: `f : V → ℕ+` is a prime labeling of `G` if and
only if `f` is injective, bounded above by `Nat.card V`, and coprime on adjacent vertices. -/
theorem isPrimeLabeling_iff_injective_and_le {f : V → ℕ+} :
    G.IsPrimeLabeling f ↔
      Function.Injective f ∧ (∀ v : V, (f v : ℕ) ≤ Nat.card V) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u).Coprime (f v) :=
  ⟨fun hf ↦ ⟨hf.injective, hf.le_card, hf.coprime⟩,
    fun ⟨hinj, hle, hcop⟩ ↦ ⟨bijOn_univ_of_injective_of_le_card hinj hle, hcop⟩⟩

/-- A `Nat.card V`-bounded coprime labeling is equivalent to a prime labeling. -/
theorem isBoundedCoprimeLabeling_card_iff_isPrimeLabeling {f : V → ℕ+} :
    G.IsBoundedCoprimeLabeling (Nat.card V) f ↔ G.IsPrimeLabeling f := by
  rw [isBoundedCoprimeLabeling_iff, isPrimeLabeling_iff_injective_and_le, and_iff_right le_rfl]

/-- Anti-monotonicity of prime labelings along spanning subgraphs `G ≤ G'`. -/
theorem IsPrimeLabeling.mono {f : V → ℕ+} (hle : G ≤ G') (hf : G'.IsPrimeLabeling f) :
    G.IsPrimeLabeling f :=
  ⟨hf.bijOn, fun _ _ hadj ↦ hf.coprime (hle hadj)⟩

/-- Graph isomorphisms preserve and reflect prime labelings under composition. -/
theorem isPrimeLabeling_comp_iso_iff (e : H ≃g G) {f : V → ℕ+} :
    H.IsPrimeLabeling (f ∘ e) ↔ G.IsPrimeLabeling f := by
  rw [← isBoundedCoprimeLabeling_card_iff_isPrimeLabeling,
    ← isBoundedCoprimeLabeling_card_iff_isPrimeLabeling, Nat.card_congr e.toEquiv,
    isBoundedCoprimeLabeling_comp_iso_iff]

/-- A simple graph `G` is prime-labeled if it admits a prime labeling `f : V → ℕ+`. -/
def IsPrimeLabeled (G : SimpleGraph V) : Prop := ∃ f, G.IsPrimeLabeling f

/-- Definitional expansion of `SimpleGraph.IsPrimeLabeled`. -/
theorem isPrimeLabeled_def (G : SimpleGraph V) :
    G.IsPrimeLabeled = ∃ f, G.IsPrimeLabeling f := rfl

@[simp, grind =] theorem isPrimeLabeled_iff :
    G.IsPrimeLabeled ↔ ∃ f, G.IsPrimeLabeling f := Iff.rfl

/-- Anti-monotonicity of `IsPrimeLabeled` along spanning subgraphs `G ≤ G'`. -/
theorem IsPrimeLabeled.mono (hle : G ≤ G') (hG' : G'.IsPrimeLabeled) : G.IsPrimeLabeled :=
  let ⟨f, hf⟩ := hG'; ⟨f, hf.mono hle⟩

/-- Being prime-labeled is invariant under graph isomorphism. -/
theorem Iso.isPrimeLabeled_iff (e : G ≃g H) : G.IsPrimeLabeled ↔ H.IsPrimeLabeled :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (isPrimeLabeling_comp_iso_iff e.symm).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (isPrimeLabeling_comp_iso_iff e).mpr hf⟩⟩

/-- Every edgeless graph `⊥` on a finite vertex type is prime-labeled. -/
theorem isPrimeLabeled_bot [Finite V] : (⊥ : SimpleGraph V).IsPrimeLabeled := by
  let e := Finite.equivFin V
  refine ⟨fun v ↦ ⟨(e v).val + 1, Nat.succ_pos _⟩,
    isPrimeLabeling_iff_injective_and_le.mpr ⟨fun u v huv ↦ ?_, fun v ↦ (e v).isLt,
      fun _ _ h ↦ h.elim⟩⟩
  exact e.injective (Fin.ext (Nat.succ_inj.mp (congrArg PNat.val huv)))

/-- A map `f : V → ℕ+` is a neighborhood-prime labeling of `G` (Patel–Shrimali, 2015) if `f` maps
`Set.univ` bijectively onto `{m : ℕ+ | (m : ℕ) ≤ Nat.card V}` and, for every vertex `v` whose open
neighborhood `G.neighborSet v` has cardinality at least `2`, the only common divisor `d : ℕ` of
`{(f u : ℕ) | u ∈ G.neighborSet v}` is `1`. -/
def IsNeighborhoodPrimeLabeling (G : SimpleGraph V) (f : V → ℕ+) : Prop :=
  Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} ∧
    ∀ v : V, 2 ≤ (G.neighborSet v).ncard →
      ∀ d : ℕ, (∀ u ∈ G.neighborSet v, d ∣ (f u : ℕ)) → d = 1

/-- Definitional expansion of `SimpleGraph.IsNeighborhoodPrimeLabeling`. -/
theorem isNeighborhoodPrimeLabeling_def (G : SimpleGraph V) (f : V → ℕ+) :
    G.IsNeighborhoodPrimeLabeling f =
      (Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} ∧
        ∀ v : V, 2 ≤ (G.neighborSet v).ncard →
          ∀ d : ℕ, (∀ u ∈ G.neighborSet v, d ∣ (f u : ℕ)) → d = 1) := rfl

@[simp, grind =] theorem isNeighborhoodPrimeLabeling_iff {f : V → ℕ+} :
    G.IsNeighborhoodPrimeLabeling f ↔
      Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} ∧
        ∀ v : V, 2 ≤ (G.neighborSet v).ncard →
          ∀ d : ℕ, (∀ u ∈ G.neighborSet v, d ∣ (f u : ℕ)) → d = 1 := Iff.rfl

/-- Bijection component of a neighborhood-prime labeling. -/
theorem IsNeighborhoodPrimeLabeling.bijOn {f : V → ℕ+} (hf : G.IsNeighborhoodPrimeLabeling f) :
    Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} := hf.1

/-- Every neighborhood-prime labeling is injective. -/
theorem IsNeighborhoodPrimeLabeling.injective {f : V → ℕ+} (hf : G.IsNeighborhoodPrimeLabeling f) :
    Function.Injective f := Set.injOn_univ.mp hf.bijOn.injOn

/-- Every label under a neighborhood-prime labeling is at most `Nat.card V`. -/
theorem IsNeighborhoodPrimeLabeling.le_card {f : V → ℕ+} (hf : G.IsNeighborhoodPrimeLabeling f)
    (v : V) : (f v : ℕ) ≤ Nat.card V := hf.bijOn.mapsTo (Set.mem_univ v)

/-- Pigeonhole characterization of neighborhood-prime labelings via injectivity and upper bound
`Nat.card V`. -/
theorem isNeighborhoodPrimeLabeling_iff_injective_and_le {f : V → ℕ+} :
    G.IsNeighborhoodPrimeLabeling f ↔
      Function.Injective f ∧ (∀ v : V, (f v : ℕ) ≤ Nat.card V) ∧
        ∀ v : V, 2 ≤ (G.neighborSet v).ncard →
          ∀ d : ℕ, (∀ u ∈ G.neighborSet v, d ∣ (f u : ℕ)) → d = 1 :=
  ⟨fun hf ↦ ⟨hf.injective, hf.le_card, hf.2⟩,
    fun ⟨hinj, hle, hnbhd⟩ ↦ ⟨bijOn_univ_of_injective_of_le_card hinj hle, hnbhd⟩⟩

/-- At any locally finite vertex `v`, every common divisor of `{(f u : ℕ) | u ∈ G.neighborSet v}`
equals `1` if and only if `(G.neighborFinset v).gcd (fun u ↦ (f u : ℕ)) = 1`. -/
theorem forall_dvd_neighborSet_eq_one_iff_gcd_eq_one (v : V) [Fintype (G.neighborSet v)]
    (f : V → ℕ+) :
    (∀ d : ℕ, (∀ u ∈ G.neighborSet v, d ∣ (f u : ℕ)) → d = 1) ↔
      (G.neighborFinset v).gcd (fun u ↦ (f u : ℕ)) = 1 :=
  ⟨fun h ↦ h _ fun u hu ↦ Finset.gcd_dvd ((G.mem_neighborFinset v u).mpr hu),
    fun hgcd d hd ↦ Nat.eq_one_of_dvd_one
      (hgcd ▸ Finset.dvd_gcd fun u hu ↦ hd u ((G.mem_neighborFinset v u).mp hu) : d ∣ 1)⟩

/-- Finite `Finset.gcd` characterization of `SimpleGraph.IsNeighborhoodPrimeLabeling`. -/
theorem isNeighborhoodPrimeLabeling_iff_finset_gcd [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ+} :
    G.IsNeighborhoodPrimeLabeling f ↔
      Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Fintype.card V} ∧
        ∀ v : V, 2 ≤ (G.neighborFinset v).card →
          (G.neighborFinset v).gcd (fun u ↦ (f u : ℕ)) = 1 := by
  rw [isNeighborhoodPrimeLabeling_iff, Nat.card_eq_fintype_card]
  refine and_congr_right' (forall_congr' fun v ↦ ?_)
  have hcard : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
    simpa only [G.coe_neighborFinset v] using Set.ncard_coe_finset (G.neighborFinset v)
  rw [hcard, forall_dvd_neighborSet_eq_one_iff_gcd_eq_one]

/-- A simple graph `G` is a neighborhood-prime graph (Patel–Shrimali, 2015) if it admits a
neighborhood-prime labeling. -/
def IsNeighborhoodPrimeGraph (G : SimpleGraph V) : Prop :=
  ∃ f, G.IsNeighborhoodPrimeLabeling f

/-- Definitional expansion of `SimpleGraph.IsNeighborhoodPrimeGraph`. -/
theorem isNeighborhoodPrimeGraph_def (G : SimpleGraph V) :
    G.IsNeighborhoodPrimeGraph = ∃ f, G.IsNeighborhoodPrimeLabeling f := rfl

@[simp, grind =] theorem isNeighborhoodPrimeGraph_iff :
    G.IsNeighborhoodPrimeGraph ↔ ∃ f, G.IsNeighborhoodPrimeLabeling f := Iff.rfl

/-- Graph isomorphisms preserve and reflect neighborhood-prime labelings under composition. -/
theorem isNeighborhoodPrimeLabeling_comp_iso_iff (e : H ≃g G) {f : V → ℕ+} :
    H.IsNeighborhoodPrimeLabeling (f ∘ e) ↔ G.IsNeighborhoodPrimeLabeling f := by
  have hbij : Set.BijOn (f ∘ e) Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card W} ↔
      Set.BijOn f Set.univ {m : ℕ+ | (m : ℕ) ≤ Nat.card V} := by
    rw [Nat.card_congr e.toEquiv]
    refine ⟨fun h ↦ ⟨fun v _ ↦ by simpa using h.mapsTo (Set.mem_univ (e.symm v)),
        fun u _ v _ huv ↦ e.apply_symm_apply u ▸ e.apply_symm_apply v ▸
          congrArg e (h.injOn trivial trivial (by simpa [Function.comp_apply] using huv)),
        fun m hm ↦ by obtain ⟨w, -, rfl⟩ := h.surjOn hm; exact ⟨e w, Set.mem_univ _, rfl⟩⟩,
      fun h ↦ ⟨fun w _ ↦ h.mapsTo (Set.mem_univ (e w)),
        (Set.injOn_univ.mp h.injOn |>.comp e.injective).injOn,
        fun m hm ↦ by
          obtain ⟨v, -, rfl⟩ := h.surjOn hm
          exact ⟨e.symm v, Set.mem_univ _, by simp⟩⟩⟩
  have hnbhd (w : W) : e '' H.neighborSet w = G.neighborSet (e w) := by
    ext v; simp only [Set.mem_image, mem_neighborSet]
    refine ⟨?_, fun hv ↦ ⟨e.symm v, e.map_adj_iff.mp (by simpa using hv), e.apply_symm_apply v⟩⟩
    rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu
  refine and_congr hbij ⟨fun h v hv d hd ↦ ?_, fun h w hw d hd ↦ ?_⟩
  · have hncard : (H.neighborSet (e.symm v)).ncard = (G.neighborSet v).ncard := by
      rw [← Set.ncard_image_of_injective _ e.injective, hnbhd (e.symm v), e.apply_symm_apply]
    exact h (e.symm v) (hncard.symm ▸ hv) d fun u hu ↦ by
      simpa [Function.comp_apply] using hd (e u) (by
        have := e.map_adj_iff.mpr hu; simpa using this)
  · have hncard : (G.neighborSet (e w)).ncard = (H.neighborSet w).ncard := by
      rw [← hnbhd w, Set.ncard_image_of_injective _ e.injective]
    exact h (e w) (hncard.symm ▸ hw) d fun v hv ↦ by
      have hw' : H.Adj w (e.symm v) := e.map_adj_iff.mp (by simpa using hv)
      simpa [Function.comp_apply] using hd (e.symm v) hw'

/-- Being a neighborhood-prime graph is invariant under graph isomorphism. -/
theorem Iso.isNeighborhoodPrimeGraph_iff (e : G ≃g H) :
    G.IsNeighborhoodPrimeGraph ↔ H.IsNeighborhoodPrimeGraph :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (isNeighborhoodPrimeLabeling_comp_iso_iff e.symm).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (isNeighborhoodPrimeLabeling_comp_iso_iff e).mpr hf⟩⟩

/-- Every edgeless graph `⊥` on a finite vertex type is a neighborhood-prime graph. -/
theorem isNeighborhoodPrimeGraph_bot [Finite V] :
    (⊥ : SimpleGraph V).IsNeighborhoodPrimeGraph := by
  obtain ⟨f, hf⟩ := isPrimeLabeled_bot (V := V)
  exact ⟨f, hf.bijOn, fun v hv ↦ by simp at hv⟩

end Labelings

/-! ### 2. Prime Enumeration, Universal Coprime Labeling, and Minimum Coprime Label -/

section MinimumCoprimeLabel

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- The `i`-th prime number (`0`-indexed: `2, 3, 5, ...`) packaged as an element of `ℕ+`. -/
noncomputable def nthPrimePNat (i : ℕ) : ℕ+ :=
  ⟨Nat.nth Nat.Prime i, (Nat.prime_nth_prime i).pos⟩

/-- Definitional expansion of `SimpleGraph.nthPrimePNat`. -/
theorem nthPrimePNat_def (i : ℕ) :
    nthPrimePNat i = ⟨Nat.nth Nat.Prime i, (Nat.prime_nth_prime i).pos⟩ := rfl

@[simp, grind =] theorem coe_nthPrimePNat (i : ℕ) :
    (nthPrimePNat i : ℕ) = Nat.nth Nat.Prime i := rfl

/-- Every `nthPrimePNat i` is prime in `ℕ+`. -/
theorem prime_nthPrimePNat (i : ℕ) : (nthPrimePNat i).Prime := Nat.prime_nth_prime i

/-- Every `nthPrimePNat i` is at least `2`. -/
theorem two_le_coe_nthPrimePNat (i : ℕ) : 2 ≤ (nthPrimePNat i : ℕ) :=
  (Nat.prime_nth_prime i).two_le

/-- Every `nthPrimePNat i` is at least `i + 2`. -/
theorem add_two_le_coe_nthPrimePNat (i : ℕ) : i + 2 ≤ (nthPrimePNat i : ℕ) := by
  induction i with
  | zero => exact two_le_coe_nthPrimePNat 0
  | succ i ih =>
    have hlt : (nthPrimePNat i : ℕ) < (nthPrimePNat (i + 1) : ℕ) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    omega

/-- `nthPrimePNat` is strictly monotone. -/
theorem nthPrimePNat_strictMono : StrictMono nthPrimePNat := fun _ _ hij ↦
  Nat.nth_strictMono Nat.infinite_setOfPred_prime hij

/-- `nthPrimePNat` is injective. -/
theorem nthPrimePNat_injective : Function.Injective nthPrimePNat :=
  nthPrimePNat_strictMono.injective

@[simp, grind =] theorem nthPrimePNat_inj {i j : ℕ} :
    nthPrimePNat i = nthPrimePNat j ↔ i = j := nthPrimePNat_injective.eq_iff

/-- Two indexed primes `nthPrimePNat i` and `nthPrimePNat j` are coprime if and only if `i ≠ j`. -/
@[simp, grind =] theorem coprime_nthPrimePNat_iff {i j : ℕ} :
    (nthPrimePNat i).Coprime (nthPrimePNat j) ↔ i ≠ j := by
  rw [← PNat.coprime_coe, coe_nthPrimePNat, coe_nthPrimePNat,
    (Nat.prime_nth_prime i).coprime_iff_not_dvd,
    Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i) (Nat.prime_nth_prime j),
    (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff]

/-- Every simple graph on a finite vertex type admits a coprime labeling, obtained by enumerating
vertices injectively into `nthPrimePNat`. -/
theorem exists_isCoprimeLabeling [Finite V] (G : SimpleGraph V) :
    ∃ f, G.IsCoprimeLabeling f := by
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ nthPrimePNat (e v).val,
    nthPrimePNat_injective.comp (Fin.val_injective.comp e.injective), fun u v hadj ↦ ?_⟩
  exact coprime_nthPrimePNat_iff.mpr (Fin.val_ne_of_ne (e.injective.ne (G.ne_of_adj hadj)))

/-- Every simple graph on a finite vertex type admits a `k`-bounded coprime labeling for some
`k : ℕ`. -/
theorem exists_isBoundedCoprimeLabeling [Finite V] (G : SimpleGraph V) :
    ∃ k f, G.IsBoundedCoprimeLabeling k f :=
  exists_isBoundedCoprimeLabeling_iff_exists_isCoprimeLabeling.mpr (exists_isCoprimeLabeling G)

/-- The minimum coprime label $\mathfrak{pr}(G)$ of a simple graph `G` (Berliner et al., 2016):
the infimum of all bounds `k : ℕ` for which `G` admits a `k`-bounded coprime labeling. On finite
vertex types the defining set of bounds is nonempty and attains its least element at
`G.minimumCoprimeLabel` (defaulting to `0` if `V` is infinite, where no bounded coprime labeling
exists). -/
noncomputable def minimumCoprimeLabel (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f, G.IsBoundedCoprimeLabeling k f}

/-- Definitional expansion of `SimpleGraph.minimumCoprimeLabel`. -/
theorem minimumCoprimeLabel_def (G : SimpleGraph V) :
    G.minimumCoprimeLabel = sInf {k : ℕ | ∃ f, G.IsBoundedCoprimeLabeling k f} := rfl

/-- On a finite vertex type, `G.minimumCoprimeLabel` is the least `k : ℕ` for which `G` admits a
`k`-bounded coprime labeling. -/
theorem isLeast_minimumCoprimeLabel [Finite V] (G : SimpleGraph V) :
    IsLeast {k : ℕ | ∃ f, G.IsBoundedCoprimeLabeling k f} G.minimumCoprimeLabel :=
  ⟨Nat.sInf_mem (let ⟨k, f, hf⟩ := exists_isBoundedCoprimeLabeling G; ⟨k, f, hf⟩),
    fun _ hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type, `G` admits a `G.minimumCoprimeLabel`-bounded coprime labeling. -/
theorem exists_isBoundedCoprimeLabeling_minimumCoprimeLabel [Finite V] (G : SimpleGraph V) :
    ∃ f, G.IsBoundedCoprimeLabeling G.minimumCoprimeLabel f :=
  (isLeast_minimumCoprimeLabel G).1

/-- Any `k`-bounded coprime labeling of `G` witnesses `G.minimumCoprimeLabel ≤ k`. -/
theorem minimumCoprimeLabel_le_of_isBoundedCoprimeLabeling {k : ℕ} {f : V → ℕ+}
    (hf : G.IsBoundedCoprimeLabeling k f) : G.minimumCoprimeLabel ≤ k :=
  Nat.sInf_le ⟨f, hf⟩

/-- On a finite vertex type, `G.minimumCoprimeLabel ≤ k` holds if and only if `G` admits a
`k`-bounded coprime labeling. -/
theorem minimumCoprimeLabel_le_iff [Finite V] {k : ℕ} :
    G.minimumCoprimeLabel ≤ k ↔ ∃ f, G.IsBoundedCoprimeLabeling k f :=
  ⟨fun hle ↦ let ⟨f, hf⟩ := exists_isBoundedCoprimeLabeling_minimumCoprimeLabel G
      ⟨f, hf.mono_right hle⟩,
    fun ⟨_, hf⟩ ↦ minimumCoprimeLabel_le_of_isBoundedCoprimeLabeling hf⟩

/-- On a finite vertex type, `Nat.card V ≤ G.minimumCoprimeLabel`. -/
theorem card_le_minimumCoprimeLabel [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.minimumCoprimeLabel :=
  let ⟨_, hf⟩ := exists_isBoundedCoprimeLabeling_minimumCoprimeLabel G; hf.card_le

/-- Monotonicity of `minimumCoprimeLabel` along spanning subgraphs `G ≤ G'` on a finite vertex
type. -/
theorem minimumCoprimeLabel_mono [Finite V] (hle : G ≤ G') :
    G.minimumCoprimeLabel ≤ G'.minimumCoprimeLabel :=
  let ⟨_, hf⟩ := exists_isBoundedCoprimeLabeling_minimumCoprimeLabel G'
  minimumCoprimeLabel_le_of_isBoundedCoprimeLabeling (hf.anti_left hle)

/-- Graph isomorphisms preserve `minimumCoprimeLabel`. -/
theorem Iso.minimumCoprimeLabel_eq (e : G ≃g H) :
    G.minimumCoprimeLabel = H.minimumCoprimeLabel := by
  rw [minimumCoprimeLabel_def, minimumCoprimeLabel_def]
  congr 1; ext k
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (isBoundedCoprimeLabeling_comp_iso_iff e.symm).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (isBoundedCoprimeLabeling_comp_iso_iff e).mpr hf⟩⟩

/-- A finite simple graph `G` is prime-labeled if and only if
`G.minimumCoprimeLabel = Nat.card V`. -/
theorem isPrimeLabeled_iff_minimumCoprimeLabel_eq_card [Finite V] :
    G.IsPrimeLabeled ↔ G.minimumCoprimeLabel = Nat.card V := by
  refine ⟨fun ⟨f, hf⟩ ↦ le_antisymm
      (minimumCoprimeLabel_le_of_isBoundedCoprimeLabeling hf.isBoundedCoprimeLabeling)
      (card_le_minimumCoprimeLabel G),
    fun heq ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_isBoundedCoprimeLabeling_minimumCoprimeLabel G
  exact ⟨f, isBoundedCoprimeLabeling_card_iff_isPrimeLabeling.mp (heq ▸ hf)⟩

/-- Every edgeless graph `⊥` on a finite vertex type has `minimumCoprimeLabel` equal to
`Nat.card V`. -/
@[simp] theorem minimumCoprimeLabel_bot [Finite V] :
    (⊥ : SimpleGraph V).minimumCoprimeLabel = Nat.card V :=
  isPrimeLabeled_iff_minimumCoprimeLabel_eq_card.mp isPrimeLabeled_bot

end MinimumCoprimeLabel

/-! ### 3. Paths and Cycles: Prime Labelings and Parity-Interleaved Neighborhood Labelings -/

section PathsAndCycles

/-- Sequential positive-integer labeling `i ↦ i + 1` of `Fin n` for `pathGraph n`. -/
def pathPrimeLabeling (n : ℕ) (i : Fin n) : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩

/-- Definitional expansion of `SimpleGraph.pathPrimeLabeling`. -/
theorem pathPrimeLabeling_def (n : ℕ) (i : Fin n) :
    pathPrimeLabeling n i = ⟨i.val + 1, Nat.succ_pos _⟩ := rfl

@[simp, grind =] theorem coe_pathPrimeLabeling (n : ℕ) (i : Fin n) :
    (pathPrimeLabeling n i : ℕ) = i.val + 1 := rfl

private lemma pathPrimeLabeling_injective (n : ℕ) : Function.Injective (pathPrimeLabeling n) :=
  fun _ _ h ↦ Fin.ext (Nat.succ_inj.mp (congrArg PNat.val h))

/-- For every `n : ℕ`, `pathPrimeLabeling n` is a prime labeling of `pathGraph n`. -/
theorem isPrimeLabeling_pathPrimeLabeling (n : ℕ) :
    (pathGraph n).IsPrimeLabeling (pathPrimeLabeling n) := by
  refine isPrimeLabeling_iff_injective_and_le.mpr
    ⟨pathPrimeLabeling_injective n, fun i ↦ by simp, fun i j hadj ↦ ?_⟩
  rw [← PNat.coprime_coe, coe_pathPrimeLabeling, coe_pathPrimeLabeling]
  rcases pathGraph_adj.mp hadj with hij | hji
  · rw [← hij, show i.val + 1 + 1 = (i.val + 1) + 1 from rfl]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  · rw [← hji, show j.val + 1 + 1 = (j.val + 1) + 1 from rfl]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm

/-- Every path graph `pathGraph n` is prime-labeled. -/
theorem isPrimeLabeled_pathGraph (n : ℕ) : (pathGraph n).IsPrimeLabeled :=
  ⟨pathPrimeLabeling n, isPrimeLabeling_pathPrimeLabeling n⟩

/-- Every path graph `pathGraph n` has minimum coprime label `n`. -/
@[simp] theorem minimumCoprimeLabel_pathGraph (n : ℕ) :
    (pathGraph n).minimumCoprimeLabel = n := by
  simpa [Nat.card_fin] using
    isPrimeLabeled_iff_minimumCoprimeLabel_eq_card.mp (isPrimeLabeled_pathGraph n)

private lemma interior_of_two_le_ncard_neighborSet_pathGraph {n : ℕ} {v : Fin n}
    (hv : 2 ≤ ((pathGraph n).neighborSet v).ncard) : 0 < v.val ∧ v.val + 1 < n := by
  by_contra h
  have hsub : ((pathGraph n).neighborSet v).Subsingleton := fun u₁ hu₁ u₂ hu₂ ↦ by
    have hvlt := v.isLt; have hu₁lt := u₁.isLt; have hu₂lt := u₂.isLt
    rcases pathGraph_adj.mp hu₁ with h1 | h1 <;>
      rcases pathGraph_adj.mp hu₂ with h2 | h2 <;>
      exact Fin.ext (by omega)
  have hle1 := Set.ncard_le_one_iff_subsingleton.mpr hsub
  omega

/-- For `4 ≤ n`, the sequential prime labeling `pathPrimeLabeling n` is not a neighborhood-prime
labeling of `pathGraph n`: vertex `2` has open neighborhood `{1, 3}` with labels `2` and `4`. -/
theorem not_isNeighborhoodPrimeLabeling_pathPrimeLabeling_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (pathGraph n).IsNeighborhoodPrimeLabeling (pathPrimeLabeling n) := by
  intro h
  let v : Fin n := ⟨2, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  let u₂ : Fin n := ⟨3, by omega⟩
  have hsub : ({u₁, u₂} : Set (Fin n)) ⊆ (pathGraph n).neighborSet v := by
    rintro x (rfl | rfl)
    · exact pathGraph_adj.mpr (Or.inr rfl)
    · exact pathGraph_adj.mpr (Or.inl rfl)
  have h2 : 2 ≤ ((pathGraph n).neighborSet v).ncard := by
    have hpair : ({u₁, u₂} : Set (Fin n)).ncard = 2 :=
      Set.ncard_pair fun h13 ↦ by have : (1 : ℕ) = 3 := congrArg Fin.val h13; omega
    exact hpair ▸ Set.ncard_le_ncard hsub
  have hd := h.2 v h2 2 fun u hu ↦ by
    rw [coe_pathPrimeLabeling]
    rcases pathGraph_adj.mp hu with hvu | huv
    · dsimp [v] at hvu; omega
    · dsimp [v] at huv; omega
  omega

/-- The sequential labeling `pathPrimeLabeling n` is a neighborhood-prime labeling of
`pathGraph n` if and only if `n ≤ 3`. -/
theorem isNeighborhoodPrimeLabeling_pathPrimeLabeling_iff {n : ℕ} :
    (pathGraph n).IsNeighborhoodPrimeLabeling (pathPrimeLabeling n) ↔ n ≤ 3 := by
  refine ⟨fun h ↦ by_contra fun hn ↦
    not_isNeighborhoodPrimeLabeling_pathPrimeLabeling_of_four_le (by omega) h, fun hn ↦ ?_⟩
  refine ⟨(isPrimeLabeling_pathPrimeLabeling n).bijOn, fun v hv d hd ↦ ?_⟩
  obtain ⟨hv_pos, hv_lt⟩ := interior_of_two_le_ncard_neighborSet_pathGraph hv
  obtain ⟨rfl, hv1⟩ : n = 3 ∧ v.val = 1 := by omega
  have hd1 : d ∣ 1 := by
    simpa using hd ⟨0, by decide⟩ (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
  exact Nat.eq_one_of_dvd_one hd1

/-- Patel–Shrimali (2015) parity-interleaved labeling of `pathGraph n`, mapping even indices to
`1, ..., (n + 1) / 2` and odd indices to `(n + 1) / 2 + 1, ..., n`. -/
def pathNeighborhoodPrimeLabeling (n : ℕ) (i : Fin n) : ℕ+ :=
  ⟨if i.val % 2 = 0 then i.val / 2 + 1 else (n + 1) / 2 + i.val / 2 + 1, by
    split_ifs <;> exact Nat.succ_pos _⟩

/-- Definitional expansion of `SimpleGraph.pathNeighborhoodPrimeLabeling`. -/
theorem pathNeighborhoodPrimeLabeling_def (n : ℕ) (i : Fin n) :
    pathNeighborhoodPrimeLabeling n i =
      ⟨if i.val % 2 = 0 then i.val / 2 + 1 else (n + 1) / 2 + i.val / 2 + 1, by
        split_ifs <;> exact Nat.succ_pos _⟩ := rfl

@[simp, grind =] theorem coe_pathNeighborhoodPrimeLabeling (n : ℕ) (i : Fin n) :
    (pathNeighborhoodPrimeLabeling n i : ℕ) =
      if i.val % 2 = 0 then i.val / 2 + 1 else (n + 1) / 2 + i.val / 2 + 1 := rfl

/-- For every `n : ℕ`, `pathNeighborhoodPrimeLabeling n` is a neighborhood-prime labeling of
`pathGraph n`. -/
theorem isNeighborhoodPrimeLabeling_pathNeighborhoodPrimeLabeling (n : ℕ) :
    (pathGraph n).IsNeighborhoodPrimeLabeling (pathNeighborhoodPrimeLabeling n) := by
  refine isNeighborhoodPrimeLabeling_iff_injective_and_le.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_,
    fun v hv d hd ↦ ?_⟩
  · have hval : (pathNeighborhoodPrimeLabeling n i : ℕ) =
        (pathNeighborhoodPrimeLabeling n j : ℕ) := congrArg PNat.val hij
    simp only [coe_pathNeighborhoodPrimeLabeling] at hval
    have hi := i.isLt; have hj := j.isLt
    split_ifs at hval <;> exact Fin.ext (by omega)
  · simp only [coe_pathNeighborhoodPrimeLabeling, Nat.card_fin]
    have hi := i.isLt; split_ifs <;> omega
  · obtain ⟨hv_pos, hv_lt⟩ := interior_of_two_le_ncard_neighborSet_pathGraph hv
    let u₁ : Fin n := ⟨v.val - 1, by omega⟩
    let u₂ : Fin n := ⟨v.val + 1, by omega⟩
    have hd₁ : d ∣ (pathNeighborhoodPrimeLabeling n u₁ : ℕ) :=
      hd u₁ (pathGraph_adj.mpr (Or.inr (by dsimp [u₁]; omega)))
    have hd₂ : d ∣ (pathNeighborhoodPrimeLabeling n u₂ : ℕ) :=
      hd u₂ (pathGraph_adj.mpr (Or.inl rfl))
    have hconsec : (pathNeighborhoodPrimeLabeling n u₂ : ℕ) =
        (pathNeighborhoodPrimeLabeling n u₁ : ℕ) + 1 := by
      simp only [coe_pathNeighborhoodPrimeLabeling, u₁, u₂]; split_ifs <;> omega
    rw [hconsec] at hd₂
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd₁).mp hd₂)

/-- Every path graph `pathGraph n` is a neighborhood-prime graph (Patel–Shrimali, 2015). -/
theorem isNeighborhoodPrimeGraph_pathGraph (n : ℕ) :
    (pathGraph n).IsNeighborhoodPrimeGraph :=
  ⟨pathNeighborhoodPrimeLabeling n, isNeighborhoodPrimeLabeling_pathNeighborhoodPrimeLabeling n⟩

/-- Sequential positive-integer labeling `i ↦ i + 1` of `Fin n` for `cycleGraph n`. -/
def cyclePrimeLabeling (n : ℕ) (i : Fin n) : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩

/-- Definitional expansion of `SimpleGraph.cyclePrimeLabeling`. -/
theorem cyclePrimeLabeling_def (n : ℕ) (i : Fin n) :
    cyclePrimeLabeling n i = ⟨i.val + 1, Nat.succ_pos _⟩ := rfl

@[simp, grind =] theorem coe_cyclePrimeLabeling (n : ℕ) (i : Fin n) :
    (cyclePrimeLabeling n i : ℕ) = i.val + 1 := rfl

private lemma coprime_of_sub_val_eq_one {n : ℕ} {u v : Fin n} (h : (u - v).val = 1) :
    (cyclePrimeLabeling n u).Coprime (cyclePrimeLabeling n v) := by
  rw [← PNat.coprime_coe, coe_cyclePrimeLabeling, coe_cyclePrimeLabeling]
  rcases le_or_gt v u with hle | hlt
  · rw [Fin.sub_val_of_le hle] at h
    have hu : u.val + 1 = (v.val + 1) + 1 := by omega
    rw [hu]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  · have hmod : (n - v.val + u.val) % n = 1 := h
    rw [Nat.mod_eq_of_lt (by have := v.isLt; omega)] at hmod
    have hu0 : u.val = 0 := by have := v.isLt; omega
    rw [hu0]
    exact Nat.coprime_one_left _

/-- For every `n : ℕ`, `cyclePrimeLabeling n` is a prime labeling of `cycleGraph n`. -/
theorem isPrimeLabeling_cyclePrimeLabeling (n : ℕ) :
    (cycleGraph n).IsPrimeLabeling (cyclePrimeLabeling n) := by
  refine isPrimeLabeling_iff_injective_and_le.mpr
    ⟨pathPrimeLabeling_injective n, fun i ↦ by simp, fun u v hadj ↦ ?_⟩
  rcases cycleGraph_adj'.mp hadj with huv | hvu
  · exact coprime_of_sub_val_eq_one huv
  · exact (coprime_of_sub_val_eq_one hvu).symm

/-- Every cycle graph `cycleGraph n` is prime-labeled. -/
theorem isPrimeLabeled_cycleGraph (n : ℕ) : (cycleGraph n).IsPrimeLabeled :=
  ⟨cyclePrimeLabeling n, isPrimeLabeling_cyclePrimeLabeling n⟩

/-- Every cycle graph `cycleGraph n` has minimum coprime label `n`. -/
@[simp] theorem minimumCoprimeLabel_cycleGraph (n : ℕ) :
    (cycleGraph n).minimumCoprimeLabel = n := by
  simpa [Nat.card_fin] using
    isPrimeLabeled_iff_minimumCoprimeLabel_eq_card.mp (isPrimeLabeled_cycleGraph n)

end PathsAndCycles

/-! ### 4. Wheel Graphs, Complete-Graph Obstructions, and Logical Independence on $K_4$ and $W_3$ -/

section WheelsAndCompleteGraphs

/-- Hub-and-prime coprime labeling of `wheelGraph n` on `Option (Fin n)`, sending the hub `none`
to `1` and rim vertex `some i` to `nthPrimePNat i.val`. -/
noncomputable def wheelCoprimeLabeling (n : ℕ) : Option (Fin n) → ℕ+
  | none => 1
  | some i => nthPrimePNat i.val

/-- Definitional expansion of `SimpleGraph.wheelCoprimeLabeling`. -/
theorem wheelCoprimeLabeling_def (n : ℕ) (x : Option (Fin n)) :
    wheelCoprimeLabeling n x = match x with | none => 1 | some i => nthPrimePNat i.val := rfl

@[simp, grind =] theorem wheelCoprimeLabeling_none (n : ℕ) : wheelCoprimeLabeling n none = 1 := rfl

@[simp, grind =] theorem wheelCoprimeLabeling_some (n : ℕ) (i : Fin n) :
    wheelCoprimeLabeling n (some i) = nthPrimePNat i.val := rfl

/-- For every `n : ℕ`, `wheelCoprimeLabeling n` is a coprime labeling of `wheelGraph n`. -/
theorem isCoprimeLabeling_wheelCoprimeLabeling (n : ℕ) :
    (wheelGraph n).IsCoprimeLabeling (wheelCoprimeLabeling n) := by
  refine ⟨fun u v huv ↦ ?_, fun u v hadj ↦ ?_⟩
  · cases u with
    | none =>
      cases v with
      | none => rfl
      | some j =>
        have hlt := two_le_coe_nthPrimePNat j.val
        have heq : (1 : ℕ) = (nthPrimePNat j.val : ℕ) := congrArg PNat.val huv
        omega
    | some i =>
      cases v with
      | none =>
        have hlt := two_le_coe_nthPrimePNat i.val
        have heq : (nthPrimePNat i.val : ℕ) = 1 := congrArg PNat.val huv
        omega
      | some j => exact congrArg some (Fin.ext (nthPrimePNat_injective huv))
  · cases u with
    | none =>
      cases v with
      | none => exact False.elim hadj
      | some _ => exact PNat.one_coprime
    | some i =>
      cases v with
      | none => exact PNat.coprime_one
      | some j =>
        exact coprime_nthPrimePNat_iff.mpr (Fin.val_ne_of_ne ((cycleGraph n).ne_of_adj hadj))

/-- No complete graph `⊤` on a vertex type with `4 ≤ Nat.card V` is prime-labeled, since
`{1, ..., Nat.card V}` contains both `2` and `4` with `gcd(2, 4) = 2 ≠ 1`. -/
theorem not_isPrimeLabeled_top_of_four_le {V : Type*} (hV : 4 ≤ Nat.card V) :
    ¬ (⊤ : SimpleGraph V).IsPrimeLabeled := by
  rintro ⟨f, hf⟩
  obtain ⟨u, hu⟩ := hf.exists_eq_of_le (m := 2) (by simpa using le_trans (by decide : 2 ≤ 4) hV)
  obtain ⟨v, hv⟩ := hf.exists_eq_of_le (m := 4) (by simpa using hV)
  have huv : u ≠ v := fun h ↦ by
    have : (2 : ℕ+) = 4 := hu.symm.trans (h ▸ hv)
    exact absurd (congrArg PNat.val this) (by decide)
  have hcop : Nat.Coprime 2 4 := by
    have := PNat.coprime_coe.mpr (hf.coprime huv)
    rwa [hu, hv] at this
  exact absurd hcop (by decide)

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) is not prime-labeled. -/
theorem not_isPrimeLabeled_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsPrimeLabeled :=
  not_isPrimeLabeled_top_of_four_le (by simp)

/-- For `n : ℕ`, the complete graph `⊤ : SimpleGraph (Fin n)` is prime-labeled if and only if
`n ≤ 3`. -/
theorem isPrimeLabeled_top_fin_iff {n : ℕ} :
    (⊤ : SimpleGraph (Fin n)).IsPrimeLabeled ↔ n ≤ 3 := by
  refine ⟨fun h ↦ by_contra fun hn ↦
    not_isPrimeLabeled_top_of_four_le (by rw [Nat.card_fin]; omega) h, fun hn ↦ ?_⟩
  refine ⟨pathPrimeLabeling n, isPrimeLabeling_iff_injective_and_le.mpr
    ⟨pathPrimeLabeling_injective n, fun i ↦ by simp, fun i j hadj ↦ ?_⟩⟩
  rw [← PNat.coprime_coe, coe_pathPrimeLabeling, coe_pathPrimeLabeling]
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hadj
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  dsimp at hne ⊢
  have hiv : iv < 3 := lt_of_lt_of_le hi hn
  have hjv : jv < 3 := lt_of_lt_of_le hj hn
  interval_cases iv <;> interval_cases jv <;> first | contradiction | decide

/-- Canonical graph isomorphism `wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4))`, sending the hub `none`
to `0` and rim vertex `some i` to `i.succ`. -/
def wheelGraphThreeIsoTopFinFour : wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv x := by refine Fin.cases ?_ ?_ x <;> simp
  map_rel_iff' {u v} := by
    cases u with
    | none =>
      cases v with
      | none => simp
      | some j => simp [(Fin.succ_ne_zero j).symm]
    | some i =>
      cases v with
      | none => simp
      | some j => simp [wheelGraph_adj, cycleGraph_three_eq_top]

/-- Definitional expansion of `SimpleGraph.wheelGraphThreeIsoTopFinFour`. -/
theorem wheelGraphThreeIsoTopFinFour_def :
    (wheelGraphThreeIsoTopFinFour : Option (Fin 3) → Fin 4) =
      fun x ↦ match x with | none => 0 | some i => i.succ := rfl

@[simp, grind =] theorem wheelGraphThreeIsoTopFinFour_none :
    wheelGraphThreeIsoTopFinFour none = 0 := rfl

@[simp, grind =] theorem wheelGraphThreeIsoTopFinFour_some (i : Fin 3) :
    wheelGraphThreeIsoTopFinFour (some i) = i.succ := rfl

/-- The wheel graph $W_3$ (`wheelGraph 3`) is not prime-labeled. -/
theorem not_isPrimeLabeled_wheelGraph_three : ¬ (wheelGraph 3).IsPrimeLabeled :=
  wheelGraphThreeIsoTopFinFour.isPrimeLabeled_iff.not.mpr not_isPrimeLabeled_top_fin_four

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has minimum coprime label `5`, achieved
by the label tuple `(1, 2, 3, 5)`. -/
@[simp] theorem minimumCoprimeLabel_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).minimumCoprimeLabel = 5 := by
  refine le_antisymm ?_ ?_
  · let f : Fin 4 → ℕ+ := ![1, 2, 3, 5]
    refine minimumCoprimeLabel_le_of_isBoundedCoprimeLabeling (f := f)
      ⟨by simp, fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hadj ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [f]
    · fin_cases i <;> decide
    · have hne : i ≠ j := hadj
      rw [← PNat.coprime_coe]
      fin_cases i <;> fin_cases j <;> first | contradiction | decide
  · have hge4 : 4 ≤ (⊤ : SimpleGraph (Fin 4)).minimumCoprimeLabel := by
      simpa using card_le_minimumCoprimeLabel (⊤ : SimpleGraph (Fin 4))
    have hne4 : (⊤ : SimpleGraph (Fin 4)).minimumCoprimeLabel ≠ 4 := fun h4 ↦
      not_isPrimeLabeled_top_fin_four
        (isPrimeLabeled_iff_minimumCoprimeLabel_eq_card.mpr (by simpa using h4))
    omega

/-- The wheel graph $W_3$ (`wheelGraph 3`) has minimum coprime label `5`. -/
@[simp] theorem minimumCoprimeLabel_wheelGraph_three :
    (wheelGraph 3).minimumCoprimeLabel = 5 :=
  wheelGraphThreeIsoTopFinFour.minimumCoprimeLabel_eq.trans minimumCoprimeLabel_top_fin_four

/-- The sequential map `pathPrimeLabeling 4` (`i ↦ i + 1`) is a neighborhood-prime labeling of
$K_4$ (`⊤ : SimpleGraph (Fin 4)`). -/
theorem isNeighborhoodPrimeLabeling_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsNeighborhoodPrimeLabeling (pathPrimeLabeling 4) := by
  refine ⟨(isPrimeLabeling_pathPrimeLabeling 4).bijOn, fun v _ d hd ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    have hd2 : d ∣ 2 := by simpa using hd 1 (by decide : (0 : Fin 4) ≠ 1)
    have hd3 : d ∣ 3 := by simpa using hd 2 (by decide : (0 : Fin 4) ≠ 2)
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp (show d ∣ 2 + 1 from hd3))
  · exact Nat.eq_one_of_dvd_one (by simpa using hd 0 hv0)

/-- The complete graph $K_4$ is a neighborhood-prime graph (despite not being prime-labeled). -/
theorem isNeighborhoodPrimeGraph_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsNeighborhoodPrimeGraph :=
  ⟨pathPrimeLabeling 4, isNeighborhoodPrimeLabeling_top_fin_four⟩

/-- The wheel graph $W_3$ is a neighborhood-prime graph (despite not being prime-labeled). -/
theorem isNeighborhoodPrimeGraph_wheelGraph_three :
    (wheelGraph 3).IsNeighborhoodPrimeGraph :=
  wheelGraphThreeIsoTopFinFour.isNeighborhoodPrimeGraph_iff.mpr
    isNeighborhoodPrimeGraph_top_fin_four

end WheelsAndCompleteGraphs

/-! ### 5. Disjoint-Prime Coprime Labelings of Bipartite Graphs and Binary Hypercubes -/

section BipartiteAndHypercube

/-- Explicit parity-separated prime coprime labeling associated to a finite `2`-coloring
`c : G.Coloring (Fin 2)`, assigning even-indexed primes `nthPrimePNat (2 * k)` to color `0` and
odd-indexed primes `nthPrimePNat (2 * k + 1)` to color `1`. -/
noncomputable def twoColoringCoprimeLabeling {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (v : V) : ℕ+ :=
  nthPrimePNat (2 * (Finite.equivFin V v).val + (c v).val)

/-- Definitional expansion of `SimpleGraph.twoColoringCoprimeLabeling`. -/
theorem twoColoringCoprimeLabeling_def {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (v : V) :
    twoColoringCoprimeLabeling c v =
      nthPrimePNat (2 * (Finite.equivFin V v).val + (c v).val) := rfl

/-- For every proper `2`-coloring `c : G.Coloring (Fin 2)` on a finite graph `G`,
`twoColoringCoprimeLabeling c` is a coprime labeling of `G`. -/
theorem isCoprimeLabeling_twoColoringCoprimeLabeling {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    G.IsCoprimeLabeling (twoColoringCoprimeLabeling c) := by
  refine ⟨fun u v huv ↦ ?_, fun u v hadj ↦ ?_⟩
  · have hidx := nthPrimePNat_injective huv
    have hcu := (c u).isLt; have hcv := (c v).isLt
    exact (Finite.equivFin V).injective (Fin.ext (by omega))
  · rw [twoColoringCoprimeLabeling_def, twoColoringCoprimeLabeling_def, coprime_nthPrimePNat_iff]
    have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid hadj)
    have hcu := (c u).isLt; have hcv := (c v).isLt
    omega

/-- Disjoint-prime coprime labeling of a finite bipartite graph `G`, constructed from its witness
`2`-coloring via `twoColoringCoprimeLabeling`. -/
noncomputable def bipartiteCoprimeLabeling {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) : V → ℕ+ :=
  twoColoringCoprimeLabeling hbip.some

/-- Definitional expansion of `SimpleGraph.bipartiteCoprimeLabeling`. -/
theorem bipartiteCoprimeLabeling_def {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    bipartiteCoprimeLabeling hbip = twoColoringCoprimeLabeling hbip.some := rfl

/-- For every finite bipartite graph `G`, `bipartiteCoprimeLabeling hbip` is a coprime labeling of
`G`. -/
theorem isCoprimeLabeling_bipartiteCoprimeLabeling {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    G.IsCoprimeLabeling (bipartiteCoprimeLabeling hbip) :=
  isCoprimeLabeling_twoColoringCoprimeLabeling hbip.some

/-- Binary rank $\sum_{j = 0}^{n - 1} x_j 2^j$ of a Boolean bitstring `x : Fin n → Bool`. -/
def hypercubeBitRank (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, (x j).toNat * 2 ^ j.val

/-- Definitional expansion of `SimpleGraph.hypercubeBitRank`. -/
theorem hypercubeBitRank_def (n : ℕ) (x : Fin n → Bool) :
    hypercubeBitRank n x = ∑ j : Fin n, (x j).toNat * 2 ^ j.val := rfl

private lemma hypercubeBitRank_succ {m : ℕ} (x : Fin (m + 1) → Bool) :
    hypercubeBitRank (m + 1) x = (x 0).toNat + 2 * hypercubeBitRank m (x ∘ Fin.succ) := by
  rw [hypercubeBitRank_def, Fin.sum_univ_succ, hypercubeBitRank_def, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Function.comp_apply, Fin.val_succ]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring

/-- Binary rank `hypercubeBitRank n` is injective on `Fin n → Bool`. -/
theorem hypercubeBitRank_injective (n : ℕ) : Function.Injective (hypercubeBitRank n) := by
  induction n with
  | zero => intro x y _; exact funext fun i ↦ i.elim0
  | succ m ih =>
    intro x y hxy
    rw [hypercubeBitRank_succ, hypercubeBitRank_succ] at hxy
    have hx0 : (x 0).toNat < 2 := Bool.toNat_lt (x 0)
    have hy0 : (y 0).toNat < 2 := Bool.toNat_lt (y 0)
    have h0 : (x 0).toNat = (y 0).toNat := by omega
    have htail : x ∘ Fin.succ = y ∘ Fin.succ := ih (by omega)
    refine funext (Fin.cases ?_ fun j ↦ congrFun htail j)
    cases hx : x 0 <;> cases hy : y 0 <;> simp_all

/-- Coordinate-sum parity `({j | x j = true}).card % 2` of a bitstring `x : Fin n → Bool`. -/
def hypercubeBitParity (n : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j = true).card % 2

/-- Definitional expansion of `SimpleGraph.hypercubeBitParity`. -/
theorem hypercubeBitParity_def (n : ℕ) (x : Fin n → Bool) :
    hypercubeBitParity n x = (Finset.univ.filter fun j : Fin n ↦ x j = true).card % 2 := rfl

private lemma hypercubeBitParity_lt_two (n : ℕ) (x : Fin n → Bool) :
    hypercubeBitParity n x < 2 := Nat.mod_lt _ (by decide)

private lemma hypercubeBitParity_ne_of_adj {n : ℕ} {x y : Fin n → Bool}
    (hadj : (hypercubeGraph n).Adj x y) :
    hypercubeBitParity n x ≠ hypercubeBitParity n y := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  rw [hypercubeBitParity_def, hypercubeBitParity_def]
  cases hxi : x i
  · simp only [Bool.not_false]
    have hins : (Finset.univ.filter fun j : Fin n ↦ Function.update x i true j = true) =
        insert i (Finset.univ.filter fun j : Fin n ↦ x j = true) := by
      ext j; by_cases hji : j = i <;> simp_all
    have hnotmem : i ∉ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
    rw [hins, Finset.card_insert_of_notMem hnotmem]
    omega
  · simp only [Bool.not_true]
    have herase : (Finset.univ.filter fun j : Fin n ↦ Function.update x i false j = true) =
        (Finset.univ.filter fun j : Fin n ↦ x j = true).erase i := by
      ext j; by_cases hji : j = i <;> simp_all
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j = true := by simp [hxi]
    have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n ↦ x j = true).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    rw [herase, Finset.card_erase_of_mem hmem]
    omega

/-- Explicit concrete coprime labeling of the binary hypercube `hypercubeGraph n` using binary rank
and parity of `true` coordinates. -/
noncomputable def hypercubeCoprimeLabeling (n : ℕ) (x : Fin n → Bool) : ℕ+ :=
  nthPrimePNat (2 * hypercubeBitRank n x + hypercubeBitParity n x)

/-- Definitional expansion of `SimpleGraph.hypercubeCoprimeLabeling`. -/
theorem hypercubeCoprimeLabeling_def (n : ℕ) (x : Fin n → Bool) :
    hypercubeCoprimeLabeling n x =
      nthPrimePNat (2 * hypercubeBitRank n x + hypercubeBitParity n x) := rfl

@[simp, grind =] theorem coe_hypercubeCoprimeLabeling (n : ℕ) (x : Fin n → Bool) :
    (hypercubeCoprimeLabeling n x : ℕ) =
      Nat.nth Nat.Prime (2 * hypercubeBitRank n x + hypercubeBitParity n x) := rfl

/-- For every `n : ℕ`, `hypercubeCoprimeLabeling n` is a coprime labeling of `hypercubeGraph n`. -/
theorem isCoprimeLabeling_hypercubeCoprimeLabeling (n : ℕ) :
    (hypercubeGraph n).IsCoprimeLabeling (hypercubeCoprimeLabeling n) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hadj ↦ ?_⟩
  · have hidx := nthPrimePNat_injective hxy
    have hpx := hypercubeBitParity_lt_two n x
    have hpy := hypercubeBitParity_lt_two n y
    exact hypercubeBitRank_injective n (by omega)
  · rw [hypercubeCoprimeLabeling_def, hypercubeCoprimeLabeling_def, coprime_nthPrimePNat_iff]
    have hne := hypercubeBitParity_ne_of_adj hadj
    have hpx := hypercubeBitParity_lt_two n x
    have hpy := hypercubeBitParity_lt_two n y
    omega

end BipartiteAndHypercube

end SimpleGraph
