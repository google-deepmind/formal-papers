module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Data.Finset.Sort

/-!
# Multipartite and Bipartite Canonical Ramsey Theory

This module develops the multipartite and bipartite Erdős–Rado canonization theorems:
1. The product uniform hypergraph Ramsey lemma (`PaperLib.Finset.exists_product_isUniformMono`),
   asserting that any finite coloring of $d$-tuples of $r$-element subsets of $[N]$ admits
   $k$-element coordinate subsets $M_1, \dots, M_d$ whose product of $r$-subsets is monochromatic.
2. Rado's $d$-partite canonical box predicates (`PaperLib.Finset.IsCanonicalBox`,
   `PaperLib.Nat.IsMultipartiteErdosRado`), functoriality, polymorphic palette equivalence, the
   $[n] = \mathrm{Finset.Icc}\ 1\ n$ interval bridge, and Rado's $d$-partite canonization theorem
   (`PaperLib.Nat.exists_isMultipartiteErdosRado`) together with threshold characterizations of
   `PaperLib.Nat.multipartiteErdosRado`.
3. The bipartite specialization (`d = 2`), classifying canonical $K_{m,m}$ patterns into
   monochromatic, left-colored, right-colored, and rainbow bicliques
   (`PaperLib.Finset.IsCanonicalBiclique`), proving `PaperLib.Nat.exists_isBipartiteErdosRado`,
   exact base values and strict lower bounds (`PaperLib.Nat.bipartiteErdosRado_one`,
   `PaperLib.Nat.add_one_le_bipartiteErdosRado`), and bridging edge labelings of
   `completeBipartiteGraph` to product colorings via `PaperLib.SimpleGraph.bipartiteEdgemk`.

## Main declarations

- `PaperLib.Finset.exists_product_isUniformMono`: product uniform hypergraph Ramsey lemma on $d$
  coordinates.
- `PaperLib.Finset.IsCanonicalBox`: canonical box pattern indexed by $J \subseteq \mathrm{Fin}\ d$
  for a $d$-partite coloring $\Delta : (\mathrm{Fin}\ d \to V) \to \alpha$.
- `PaperLib.Nat.IsMultipartiteErdosRado`, `PaperLib.Nat.multipartiteErdosRado`: $d$-partite
  canonical Ramsey arrow predicate and extremal threshold function.
- `PaperLib.Nat.exists_isMultipartiteErdosRado`: Rado's $d$-partite canonization theorem.
- `PaperLib.Finset.IsMonoBiclique`, `PaperLib.Finset.IsLeftColoredBiclique`,
  `PaperLib.Finset.IsRightColoredBiclique`, `PaperLib.Finset.IsRainbowBiclique`,
  `PaperLib.Finset.IsCanonicalBiclique`: the four canonical biclique patterns.
- `PaperLib.Nat.IsBipartiteErdosRado`, `PaperLib.Nat.bipartiteErdosRado`,
  `PaperLib.Nat.exists_isBipartiteErdosRado`, `PaperLib.Nat.bipartiteErdosRado_one`,
  `PaperLib.Nat.add_one_le_bipartiteErdosRado`: bipartite canonization predicate, threshold number,
  existence, exact value at $m = 1$, and strict lower bound $m + 1$.
- `PaperLib.SimpleGraph.bipartiteEdgemk`, `PaperLib.SimpleGraph.bipartiteEdgeEquiv`,
  `PaperLib.SimpleGraph.bipartiteEdgeLabelingEquiv`,
  `PaperLib.Nat.isBipartiteErdosRado_iff_edgeLabeling`: canonical edge constructor and equivalences
  for `completeBipartiteGraph` edge labelings.

## References

- R. Rado, *Direct Decomposition of Partitions*, J. London Math. Soc. **29** (1954), 71–83,
  doi:10.1112/jlms/s1-29.1.71.
- P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. **25** (1950), 249–255,
  doi:10.1112/jlms/s1-25.4.249.
- H. Lefmann and V. Rödl, *On Canonical Ramsey Numbers for Complete Graphs versus Paths*,
  J. Combin. Theory Ser. B **58** (1993), 1–13, doi:10.1006/jctb.1993.1025.
- R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., Wiley, 1990,
  ISBN 0-471-50046-1.
* Dániel Dobák, Eion Mulrenin, *Sharp exponents for bipartite Erd\H{o}s-Rado numbers*,
  arXiv:2410.08982 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Product Uniform Hypergraph Ramsey Theorem -/

namespace PaperLib.Finset

open _root_.Finset

private lemma exists_preimage_of_subset_map {α β : Type*}
    {f : α ↪ β} {S : Finset α} {r : ℕ} {e : {e : Finset β // e.card = r}}
    (hsub : e.val ⊆ S.map f) :
    ∃ e' : {e' : Finset α // e'.card = r},
      e'.val ⊆ S ∧ (⟨e'.val.map f, (card_map f).trans e'.property⟩ : {u : Finset β // u.card =
          r}) = e := by
  classical
  let s : Finset α := S.filter (fun x ↦ f x ∈ e.val)
  have hs_map : s.map f = e.val := by
    ext y
    simp only [s, mem_map, mem_filter]
    refine ⟨fun ⟨_, ⟨_, hfx⟩, hy⟩ ↦ hy ▸ hfx, fun hy ↦ ?_⟩
    obtain ⟨x, hxS, rfl⟩ := mem_map.mp (hsub hy)
    exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  have hs_card : s.card = r := by rw [← card_map f, hs_map, e.property]
  exact ⟨⟨s, hs_card⟩, filter_subset _ S, Subtype.ext hs_map⟩

/-- Product uniform hypergraph Ramsey lemma: for every dimension `d`, arity `r`, target size `k`,
and finite palette `κ`, there exists `N ≥ 1` such that every `κ`-coloring of `d`-tuples of
`r`-element subsets of `Fin N` is constant on all `d`-tuples of `r`-subsets drawn from some family
`M : Fin d → Finset (Fin N)` of `k`-element subsets. -/
theorem exists_product_isUniformMono (d r k : ℕ) (κ : Type*) [Finite κ] :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ c : (Fin d → {e : Finset (Fin N) // e.card = r}) → κ,
        ∃ (M : Fin d → Finset (Fin N)) (γ : κ),
          (∀ i, (M i).card = k) ∧
            ∀ E : Fin d → {e : Finset (Fin N) // e.card = r},
              (∀ i, (E i).val ⊆ M i) → c E = γ := by
  induction d with
  | zero =>
    refine ⟨1, le_rfl, fun c ↦ ⟨Fin.elim0, c Fin.elim0, fun i ↦ Fin.elim0 i, fun E _ ↦ ?_⟩⟩
    rw [Subsingleton.elim E Fin.elim0]
  | succ d ih =>
    obtain ⟨N₀, hN₀_pos, hIH⟩ := ih
    let H₀ := {e : Finset (Fin N₀) // e.card = r}
    let κ' := (Fin d → H₀) → κ
    obtain ⟨N_last, hN_last⟩ := exists_isHypergraphRamsey r (fun _ : κ' ↦ k)
    let N := max N₀ N_last
    let emb₀ : Fin N₀ ↪ Fin N := Fin.castLEEmb (le_max_left N₀ N_last)
    let emb_last : Fin N_last ↪ Fin N := Fin.castLEEmb (le_max_right N₀ N_last)
    refine ⟨N, hN₀_pos.trans (le_max_left N₀ N_last), fun c ↦ ?_⟩
    let c_last : {e : Finset (Fin N_last) // e.card = r} → κ' := fun e_last E₀ ↦
      c (Fin.snoc
        (fun j : Fin d ↦ ⟨(E₀ j).val.map emb₀, (card_map emb₀).trans (E₀ j).property⟩)
        ⟨e_last.val.map emb_last, (card_map emb_last).trans e_last.property⟩)
    obtain ⟨f₀, S_last, hS_card, hS_mono⟩ := isHypergraphRamsey_iff.mp hN_last c_last
    obtain ⟨M₀, γ, hM₀_card, hM₀_mono⟩ := hIH f₀
    let M : Fin (d + 1) → Finset (Fin N) :=
      Fin.snoc (fun j : Fin d ↦ (M₀ j).map emb₀) (S_last.map emb_last)
    refine ⟨M, γ, fun i ↦ Fin.lastCases (by simp only [M, Fin.snoc_last, card_map, hS_card])
      (fun j ↦ by simp only [M, Fin.snoc_castSucc, card_map, hM₀_card]) i, fun E hE ↦ ?_⟩
    have hpre₀ : ∀ j : Fin d, ∃ e' : H₀, e'.val ⊆ M₀ j ∧
        (⟨e'.val.map emb₀, (card_map emb₀).trans e'.property⟩ :
          {u : Finset (Fin N) // u.card = r}) = E j.castSucc := fun j ↦
      exists_preimage_of_subset_map (by simpa only [M, Fin.snoc_castSucc] using hE j.castSucc)
    choose E₀ hE₀_sub hE₀_eq using hpre₀
    obtain ⟨e_last, he_last_sub, he_last_eq⟩ := exists_preimage_of_subset_map
      (by simpa only [M, Fin.snoc_last] using hE (Fin.last d) :
        (E (Fin.last d)).val ⊆ S_last.map emb_last)
    have hsnoc : Fin.snoc
        (fun j : Fin d ↦ (⟨(E₀ j).val.map emb₀, (card_map emb₀).trans (E₀ j).property⟩ :
          {u : Finset (Fin N) // u.card = r}))
        ⟨e_last.val.map emb_last, (card_map emb_last).trans e_last.property⟩ = E := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, he_last_eq]
      · simp only [Fin.snoc_castSucc, hE₀_eq]
    have hc_eq : c E = c_last e_last E₀ := by simpa only [c_last] using congrArg c hsnoc.symm
    have hf₀_eq : c_last e_last = f₀ :=
        isUniformMono_iff.mp hS_mono e_last.val e_last.property he_last_sub
    rw [hc_eq, hf₀_eq]
    exact hM₀_mono E₀ hE₀_sub

/-! ### 2. Canonical Boxes and Rado's Multipartite Canonization Theorem -/

section CanonicalBox

/-- A family of finite coordinate sets `A : Fin d → Finset V` forms a `J`-canonical box under a
`d`-partite coloring `Δ : (Fin d → V) → α` (for `J : Finset (Fin d)`) if for all `a, b` in the
Cartesian box `∏ᵢ A i`, `Δ a = Δ b` holds if and only if `a i = b i` for every `i ∈ J`. -/
def IsCanonicalBox {d : ℕ} {V α : Type*} (J : Finset (Fin d)) (Δ : (Fin d → V) → α)
    (A : Fin d → Finset V) : Prop :=
  ∀ ⦃a b : Fin d → V⦄, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) →
    (Δ a = Δ b ↔ ∀ i ∈ J, a i = b i)

/-- Definitional equality for `PaperLib.Finset.IsCanonicalBox`. -/
lemma isCanonicalBox_def {d : ℕ} {V α : Type*} (J : Finset (Fin d)) (Δ : (Fin d → V) → α)
    (A : Fin d → Finset V) :
    IsCanonicalBox J Δ A =
      (∀ ⦃a b : Fin d → V⦄, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) →
        (Δ a = Δ b ↔ ∀ i ∈ J, a i = b i)) := by rfl

/-- Unfolding characterization of `PaperLib.Finset.IsCanonicalBox`. -/
@[grind =]
lemma isCanonicalBox_iff {d : ℕ} {V α : Type*} {J : Finset (Fin d)} {Δ : (Fin d → V) → α}
    {A : Fin d → Finset V} :
    IsCanonicalBox J Δ A ↔
      ∀ ⦃a b : Fin d → V⦄, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) →
        (Δ a = Δ b ↔ ∀ i ∈ J, a i = b i) := by rfl

/-- Coordinatewise subset closure of `PaperLib.Finset.IsCanonicalBox`. -/
theorem IsCanonicalBox.subset {d : ℕ} {V α : Type*} {J : Finset (Fin d)} {Δ : (Fin d → V) → α}
    {A B : Fin d → Finset V} (hA : IsCanonicalBox J Δ A) (hBA : ∀ i, B i ⊆ A i) :
    IsCanonicalBox J Δ B :=
  fun _ _ ha hb ↦ hA (fun i ↦ hBA i (ha i)) (fun i ↦ hBA i (hb i))


/-- Pullback of `PaperLib.Finset.IsCanonicalBox` along coordinate embeddings `f : Fin d → (V' ↪ V)`.
-/
theorem IsCanonicalBox.map {d : ℕ} {V V' α : Type*} {J : Finset (Fin d)} {Δ : (Fin d → V) → α}
    {A : Fin d → Finset V'} (f : Fin d → (V' ↪ V))
    (h : IsCanonicalBox J Δ (fun i ↦ (A i).map (f i))) :
    IsCanonicalBox J (fun x ↦ Δ (fun i ↦ f i (x i))) A := by
  intro a b ha hb
  rw [h (fun i ↦ mem_map_of_mem (f i) (ha i)) (fun i ↦ mem_map_of_mem (f i) (hb i))]
  exact forall₂_congr fun i _ ↦ (f i).injective.eq_iff

/-- Pushforward of `PaperLib.Finset.IsCanonicalBox` along coordinate embeddings `f : Fin d → (V' ↪
V)`. -/
theorem IsCanonicalBox.of_map {d : ℕ} {V V' α : Type*} {J : Finset (Fin d)} {Δ : (Fin d → V) → α}
    {A : Fin d → Finset V'} (f : Fin d → (V' ↪ V))
    (h : IsCanonicalBox J (fun x ↦ Δ (fun i ↦ f i (x i))) A) :
    IsCanonicalBox J Δ (fun i ↦ (A i).map (f i)) := by
  intro u v hu hv
  choose a ha hfa using fun i ↦ mem_map.mp (hu i)
  choose b hb hfb using fun i ↦ mem_map.mp (hv i)
  have hu_eq : u = fun i ↦ f i (a i) := funext fun i ↦ (hfa i).symm
  have hv_eq : v = fun i ↦ f i (b i) := funext fun i ↦ (hfb i).symm
  rw [hu_eq, hv_eq, h ha hb]
  exact forall₂_congr fun i _ ↦ (f i).injective.eq_iff.symm

/-- Equivalence between `PaperLib.Finset.IsCanonicalBox` on mapped coordinate sets and the
pulled-back coloring along `f : Fin d → (V' ↪ V)`. -/
theorem isCanonicalBox_map_iff {d : ℕ} {V V' α : Type*} {J : Finset (Fin d)} {Δ : (Fin d → V) → α}
    {A : Fin d → Finset V'} (f : Fin d → (V' ↪ V)) :
    IsCanonicalBox J Δ (fun i ↦ (A i).map (f i)) ↔
      IsCanonicalBox J (fun x ↦ Δ (fun i ↦ f i (x i))) A :=
  ⟨IsCanonicalBox.map f, IsCanonicalBox.of_map f⟩

/-- Invariance of `PaperLib.Finset.IsCanonicalBox` under post-composition with an injective map on
colors. -/
theorem isCanonicalBox_comp_iff {d : ℕ} {V α β : Type*} {J : Finset (Fin d)}
    {Δ : (Fin d → V) → α} {A : Fin d → Finset V} {g : α → β} (hg : Function.Injective g) :
    IsCanonicalBox J (g ∘ Δ) A ↔ IsCanonicalBox J Δ A := by
  simp only [isCanonicalBox_iff, Function.comp_apply, hg.eq_iff]

/-- For `J = ∅`, `PaperLib.Finset.IsCanonicalBox` characterizes monochromatic boxes. -/
theorem isCanonicalBox_empty_iff {d : ℕ} {V α : Type*} {Δ : (Fin d → V) → α}
    {A : Fin d → Finset V} :
    IsCanonicalBox ∅ Δ A ↔
      ∀ ⦃a b : Fin d → V⦄, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) → Δ a = Δ b := by
  simp only [isCanonicalBox_iff, notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]

/-- For `J = Finset.univ`, `PaperLib.Finset.IsCanonicalBox` characterizes rainbow (injectively
colored) boxes. -/
theorem isCanonicalBox_univ_iff {d : ℕ} {V α : Type*} {Δ : (Fin d → V) → α}
    {A : Fin d → Finset V} :
    IsCanonicalBox univ Δ A ↔
      ∀ ⦃a b : Fin d → V⦄, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) → (Δ a = Δ b ↔ a = b) := by
  simp only [isCanonicalBox_iff, mem_univ, forall_true_left, funext_iff]

/-- Uniqueness of the canonical coordinate set `J`: when every side `A i` has cardinality at least
`2`, the canonical index set `J` of `A` under `Δ` is uniquely determined. -/
theorem IsCanonicalBox.eq_of_two_le_card {d : ℕ} {V α : Type*} {J₁ J₂ : Finset (Fin d)}
    {Δ : (Fin d → V) → α} {A : Fin d → Finset V}
    (h₁ : IsCanonicalBox J₁ Δ A) (h₂ : IsCanonicalBox J₂ Δ A) (hcard : ∀ i, 2 ≤ (A i).card) :
    J₁ = J₂ := by
  classical
  have hpair : ∀ i, ∃ x y : V, x ∈ A i ∧ y ∈ A i ∧ x ≠ y := fun i ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_card (s := A i)).mp (by have := hcard i; omega)
    exact ⟨x, y, hx, hy, hxy⟩
  choose x y hx hy hxy using hpair
  ext i₀
  have hy' : ∀ i, Function.update x i₀ (y i₀) i ∈ A i := fun i ↦ by
    by_cases h : i = i₀
    · subst h; simpa only [Function.update_self] using hy i
    · simpa only [Function.update_of_ne h] using hx i
  have heq := (h₁ hx hy').symm.trans (h₂ hx hy')
  have hiff : ∀ J : Finset (Fin d),
      (∀ i ∈ J, x i = Function.update x i₀ (y i₀) i) ↔ i₀ ∉ J := fun J ↦
    ⟨fun h hi₀ ↦ hxy i₀ (by simpa only [Function.update_self] using h i₀ hi₀),
      fun hni₀ i hi ↦ by
        have hne : i ≠ i₀ := fun h ↦ hni₀ (h ▸ hi)
        simp only [Function.update_of_ne hne]⟩
  rw [hiff J₁, hiff J₂] at heq
  exact not_iff_not.mp heq

end CanonicalBox

end PaperLib.Finset

namespace PaperLib.Nat

open _root_.Nat

section MultipartiteErdosRado

/-- Rado's `d`-partite canonical Ramsey arrow predicate: `IsMultipartiteErdosRado d n m` asserts
that every coloring `Δ : (Fin d → Fin n) → ℕ` admits `m`-element coordinate subsets
`A : Fin d → Finset (Fin n)` and a canonical coordinate set `J : Finset (Fin d)` forming a
`J`-canonical box. -/
def IsMultipartiteErdosRado (d n m : ℕ) : Prop :=
  ∀ Δ : (Fin d → Fin n) → ℕ,
    ∃ (A : Fin d → Finset (Fin n)) (J : Finset (Fin d)),
      (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A

/-- Definitional equality for `PaperLib.Nat.IsMultipartiteErdosRado`. -/
lemma isMultipartiteErdosRado_def (d n m : ℕ) :
    IsMultipartiteErdosRado d n m =
      (∀ Δ : (Fin d → Fin n) → ℕ,
        ∃ (A : Fin d → Finset (Fin n)) (J : Finset (Fin d)),
          (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A) := by rfl

/-- Unfolding characterization of `PaperLib.Nat.IsMultipartiteErdosRado`. -/
@[grind =]
lemma isMultipartiteErdosRado_iff {d n m : ℕ} :
    IsMultipartiteErdosRado d n m ↔
      ∀ Δ : (Fin d → Fin n) → ℕ,
        ∃ (A : Fin d → Finset (Fin n)) (J : Finset (Fin d)),
          (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A := by rfl

/-- Simultaneous upward monotonicity in host size `n` and downward monotonicity in target size `m`
for `PaperLib.Nat.IsMultipartiteErdosRado`. -/
theorem IsMultipartiteErdosRado.mono {d n n' m m' : ℕ}
    (h : IsMultipartiteErdosRado d n m) (hn : n ≤ n') (hm : m' ≤ m) :
    IsMultipartiteErdosRado d n' m' := by
  intro Δ
  let emb : Fin n ↪ Fin n' := Fin.castLEEmb hn
  obtain ⟨A₀, J, hA₀_card, hA₀_box⟩ := h (fun x ↦ Δ (fun i ↦ emb (x i)))
  let A₁ : Fin d → Finset (Fin n') := fun i ↦ (A₀ i).map emb
  have hA₁_box : Finset.IsCanonicalBox J Δ A₁ := hA₀_box.of_map (fun _ ↦ emb)
  choose B hB_sub hB_card using fun i ↦
    Finset.exists_subset_card_eq (s := A₁ i)
      (hm.trans_eq ((hA₀_card i).symm.trans (Finset.card_map emb).symm))
  exact ⟨B, J, hB_card, hA₁_box.subset hB_sub⟩

/-- Upward monotonicity of `PaperLib.Nat.IsMultipartiteErdosRado` in the host size `n`. -/
theorem IsMultipartiteErdosRado.mono_left {d n n' m : ℕ}
    (h : IsMultipartiteErdosRado d n m) (hn : n ≤ n') :
    IsMultipartiteErdosRado d n' m :=
  h.mono hn le_rfl

/-- Downward monotonicity of `PaperLib.Nat.IsMultipartiteErdosRado` in the target size `m`. -/
theorem IsMultipartiteErdosRado.mono_right {d n m m' : ℕ}
    (h : IsMultipartiteErdosRado d n m) (hm : m' ≤ m) :
    IsMultipartiteErdosRado d n m' :=
  h.mono le_rfl hm

/-- Polymorphic palette transfer: if `IsMultipartiteErdosRado d n m` holds, then every coloring
`Δ : (Fin d → Fin n) → α` into an arbitrary color type `α` admits a canonical `m`-box. -/
theorem IsMultipartiteErdosRado.exists_isCanonicalBox {d n m : ℕ} {α : Type*}
    (h : IsMultipartiteErdosRado d n m) (Δ : (Fin d → Fin n) → α) :
    ∃ (A : Fin d → Finset (Fin n)) (J : Finset (Fin d)),
      (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A := by
  classical
  let e : (Fin d → Fin n) ≃ Fin (Fintype.card (Fin d → Fin n)) := Fintype.equivFin _
  let zOf : (Fin d → Fin n) → {z : α // ∃ y, Δ y = z} := fun x ↦ ⟨Δ x, x, rfl⟩
  let Δ_nat : (Fin d → Fin n) → ℕ := fun x ↦ (e (zOf x).property.choose).val
  have hiff : ∀ a b : Fin d → Fin n, Δ_nat a = Δ_nat b ↔ Δ a = Δ b := fun a b ↦ by
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have hchoose : (zOf a).property.choose = (zOf b).property.choose := e.injective (Fin.ext hab)
      exact (zOf a).property.choose_spec.symm.trans ((congrArg Δ hchoose).trans
          (zOf b).property.choose_spec)
    · exact congrArg (fun z : {z : α // ∃ y, Δ y = z} ↦ (e z.property.choose).val) (Subtype.ext hab)
  obtain ⟨A, J, hA_card, hA_box⟩ := h Δ_nat
  exact ⟨A, J, hA_card, fun a b ha hb ↦ (hiff a b).symm.trans (hA_box ha hb)⟩

/-- General host-set transfer: if `IsMultipartiteErdosRado d n m` holds and `S : Fin d → Finset V`
satisfies `n ≤ (S i).card` for every `i`, then every coloring `Δ : (Fin d → V) → α` admits subsets
`A i ⊆ S i` of cardinality `m` forming a canonical box. -/
theorem IsMultipartiteErdosRado.exists_subset_isCanonicalBox {d n m : ℕ} {V α : Type*}
    (h : IsMultipartiteErdosRado d n m) {S : Fin d → Finset V} (hS : ∀ i, n ≤ (S i).card)
    (Δ : (Fin d → V) → α) :
    ∃ (A : Fin d → Finset V) (J : Finset (Fin d)),
      (∀ i, A i ⊆ S i) ∧ (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A := by
  classical
  choose T hTS hTcard using fun i ↦ Finset.exists_subset_card_eq (hS i)
  have hcard_coe : ∀ i, Fintype.card (T i) = n := fun i ↦
    (Fintype.card_coe (T i)).trans (hTcard i)
  let eT : ∀ i, Fin n ≃ T i := fun i ↦ (Fintype.equivFinOfCardEq (hcard_coe i)).symm
  let f : Fin d → (Fin n ↪ V) := fun i ↦ (eT i).toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨A₀, J, hA₀_card, hA₀_box⟩ :=
    h.exists_isCanonicalBox (fun x ↦ Δ (fun i ↦ f i (x i)))
  refine ⟨fun i ↦ (A₀ i).map (f i), J, fun i y hy ↦ ?_,
    fun i ↦ (Finset.card_map (f i)).trans (hA₀_card i), hA₀_box.of_map f⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hy
  exact hTS i ((eT i x).property)

/-- Equivalence of `PaperLib.Nat.IsMultipartiteErdosRado` with canonization for colorings into any
infinite palette `α`. -/
theorem isMultipartiteErdosRado_iff_forall_palette (α : Type*) [Infinite α] {d n m : ℕ} :
    IsMultipartiteErdosRado d n m ↔
      ∀ Δ : (Fin d → Fin n) → α,
        ∃ (A : Fin d → Finset (Fin n)) (J : Finset (Fin d)),
          (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A := by
  refine ⟨fun h Δ ↦ h.exists_isCanonicalBox Δ, fun h Δ ↦ ?_⟩
  let emb : ℕ ↪ α := Infinite.natEmbedding α
  obtain ⟨A, J, hA_card, hA_box⟩ := h (emb ∘ Δ)
  exact ⟨A, J, hA_card, (Finset.isCanonicalBox_comp_iff emb.injective).mp hA_box⟩

/-- Bridge between `PaperLib.Nat.IsMultipartiteErdosRado` on `Fin n` and canonization on the
discrete interval `[n] = Finset.Icc 1 n ⊆ ℕ`. -/
theorem isMultipartiteErdosRado_iff_Icc {d n m : ℕ} :
    IsMultipartiteErdosRado d n m ↔
      ∀ Δ : (Fin d → ℕ) → ℕ,
        ∃ (A : Fin d → Finset ℕ) (J : Finset (Fin d)),
          (∀ i, A i ⊆ Finset.Icc 1 n) ∧ (∀ i, (A i).card = m) ∧ Finset.IsCanonicalBox J Δ A := by
  refine ⟨fun h Δ ↦ h.exists_subset_isCanonicalBox
    (fun _ ↦ by rw [Nat.card_Icc]; omega) Δ, fun h Δ₀ ↦ ?_⟩
  classical
  let emb : Fin n ↪ ℕ := ⟨fun x ↦ x.val + 1, fun a b hab ↦ Fin.ext (Nat.add_right_cancel hab)⟩
  have hemb : ∀ x : Fin n, emb x = x.val + 1 := fun _ ↦ rfl
  have hmap_univ : (Finset.univ : Finset (Fin n)).map emb = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc, hemb]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨by omega, by have := x.isLt; omega⟩,
      fun ⟨_, _⟩ ↦ ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩⟩
  let Δ : (Fin d → ℕ) → ℕ := fun y ↦
    if hy : ∀ i, 1 ≤ y i ∧ y i ≤ n then Δ₀ (fun i ↦ ⟨y i - 1, by have := hy i; omega⟩) else 0
  have hΔ_emb : ∀ x : Fin d → Fin n, Δ (fun i ↦ emb (x i)) = Δ₀ x := fun x ↦ by
    have hx : ∀ i, 1 ≤ emb (x i) ∧ emb (x i) ≤ n := fun i ↦ by
      have := (x i).isLt; rw [hemb]; omega
    dsimp only [Δ]
    split_ifs
    congr 1
  obtain ⟨A, J, hA_sub, hA_card, hA_box⟩ := h Δ
  let A₀ : Fin d → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun x ↦ emb x ∈ A i)
  have hA₀_map : ∀ i, (A₀ i).map emb = A i := fun i ↦ by
    ext k
    simp only [A₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hx, hxk⟩ ↦ hxk ▸ hx, fun hk ↦ ?_⟩
    have hk_univ : k ∈ (Finset.univ : Finset (Fin n)).map emb := by
      rw [hmap_univ]; exact hA_sub i hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hk_univ
    exact ⟨x, hk, rfl⟩
  have hA₀_card : ∀ i, (A₀ i).card = m := fun i ↦ by
    rw [← Finset.card_map emb, hA₀_map i, hA_card i]
  have hbox_map : Finset.IsCanonicalBox J Δ (fun i ↦ (A₀ i).map emb) := by
    simpa only [funext hA₀_map] using hA_box
  have hbox₀ : Finset.IsCanonicalBox J (fun x ↦ Δ (fun i ↦ emb (x i))) A₀ :=
    hbox_map.map (fun _ ↦ emb)
  rw [funext hΔ_emb] at hbox₀
  exact ⟨A₀, J, hA₀_card, hbox₀⟩

/-- Necessary host-size bound: when `1 ≤ d`, `IsMultipartiteErdosRado d n m` implies `m ≤ n`. -/
theorem le_of_isMultipartiteErdosRado {d n m : ℕ} (hd : 1 ≤ d)
    (h : IsMultipartiteErdosRado d n m) : m ≤ n := by
  obtain ⟨A, -, hA_card, -⟩ := h (fun _ ↦ 0)
  have hle := Finset.card_le_univ (A ⟨0, hd⟩)
  simpa only [hA_card ⟨0, hd⟩, Fintype.card_fin] using hle

/-- Non-vacuity at `n = 0`: when `1 ≤ d` and `1 ≤ m`, `IsMultipartiteErdosRado d 0 m` fails. -/
theorem not_isMultipartiteErdosRado_zero {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ¬ IsMultipartiteErdosRado d 0 m := by
  intro h
  have hle := le_of_isMultipartiteErdosRado hd h
  omega

private lemma fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma orderEmbOfFin_pair {N : ℕ} {u v : Fin N} (huv : u < v) :
    let hcard : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair huv.ne
    (({u, v} : Finset (Fin N)).orderEmbOfFin hcard 0 = u) ∧
      (({u, v} : Finset (Fin N)).orderEmbOfFin hcard 1 = v) := by
  intro hcard
  set f := ({u, v} : Finset (Fin N)).orderEmbOfFin hcard
  have hf0 : f 0 = u ∨ f 0 = v := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.orderEmbOfFin_mem _ hcard 0
  have hf1 : f 1 = u ∨ f 1 = v := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.orderEmbOfFin_mem _ hcard 1
  have hlt : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
  rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
  · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl u)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt; exact absurd hlt (lt_asymm huv)
  · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl v)

private lemma exists_superset_card_two {N : ℕ} {M : Finset (Fin N)} (hM : 2 ≤ M.card)
    {a b : Fin N} (ha : a ∈ M) (hb : b ∈ M) :
    ∃ e : {e : Finset (Fin N) // e.card = 2}, e.val ⊆ M ∧ a ∈ e.val ∧ b ∈ e.val := by
  classical
  let s : Finset (Fin N) := {a, b}
  have hsM : s ⊆ M := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hs_le : s.card ≤ 2 := Finset.card_insert_le a {b}
  have hsdiff : 2 - s.card ≤ (M \ s).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsM]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint s t :=
    Finset.disjoint_left.mpr fun x hxs hxt ↦ (Finset.mem_sdiff.mp (ht_sub hxt)).2 hxs
  have hcard : (s ∪ t).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj, ht_card]; omega
  refine ⟨⟨s ∪ t, hcard⟩, Finset.union_subset hsM (ht_sub.trans Finset.sdiff_subset), ?_, ?_⟩
  · exact Finset.mem_union_left t (Finset.mem_insert_self a {b})
  · exact Finset.mem_union_left t (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))

private lemma bool_cube_single_of_update {d : ℕ} {P : (Fin d → Fin 2) → (Fin d → Fin 2) → Bool}
    (hupd : ∀ (j : Fin d) (ε η : Fin d → Fin 2),
      P (Function.update ε j 1) (Function.update η j 1) =
        P (Function.update ε j 0) (Function.update η j 0))
    (i₀ : Fin d) {α β : Fin d → Fin 2} (hα0 : α i₀ = 0) (hβ1 : β i₀ = 1)
    (hagree : ∀ j, j ≠ i₀ → α j = β j) :
    P α β = P 0 (Pi.single i₀ 1) := by
  let zeroOut (S : Finset (Fin d)) (γ : Fin d → Fin 2) : Fin d → Fin 2 :=
    fun j ↦ if j ∈ S then 0 else γ j
  have hstep : ∀ S : Finset (Fin d), i₀ ∉ S → P (zeroOut S α) (zeroOut S β) = P α β := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rfl
    | insert j S hjS ih =>
      intro hi₀
      have hji₀ : j ≠ i₀ := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self j S)
      have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_insert_of_mem h)
      have hj_eq : α j = β j := hagree j hji₀
      rcases fin_two_eq_zero_or_one (α j) with hαj | hαj
      · have hβj : β j = 0 := hj_eq.symm.trans hαj
        have hza : zeroOut (insert j S) α = zeroOut S α := by
          funext t
          by_cases htj : t = j
          · subst htj; simp only [zeroOut, Finset.mem_insert_self, ↓reduceIte, hjS, hαj]
          · simp only [zeroOut, Finset.mem_insert, htj, false_or]
        have hzb : zeroOut (insert j S) β = zeroOut S β := by
          funext t
          by_cases htj : t = j
          · subst htj; simp only [zeroOut, Finset.mem_insert_self, ↓reduceIte, hjS, hβj]
          · simp only [zeroOut, Finset.mem_insert, htj, false_or]
        rw [hza, hzb, ih hi₀S]
      · have hβj : β j = 1 := hj_eq.symm.trans hαj
        have hza0 : zeroOut (insert j S) α = Function.update (zeroOut S α) j 0 := by
          funext t
          by_cases htj : t = j
          · subst htj; simp only [zeroOut, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
          · simp only [zeroOut, Finset.mem_insert, htj, false_or, Function.update_of_ne htj]
        have hzb0 : zeroOut (insert j S) β = Function.update (zeroOut S β) j 0 := by
          funext t
          by_cases htj : t = j
          · subst htj; simp only [zeroOut, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
          · simp only [zeroOut, Finset.mem_insert, htj, false_or, Function.update_of_ne htj]
        have hza1 : zeroOut S α = Function.update (zeroOut S α) j 1 := by
          funext t
          by_cases htj : t = j
          · subst htj; simp only [zeroOut, hjS, ↓reduceIte, Function.update_self, hαj]
          · simp only [Function.update_of_ne htj]
        have hzb1 : zeroOut S β = Function.update (zeroOut S β) j 1 := by
          funext t
          by_cases htj : t = j
          · subst htj; simp only [zeroOut, hjS, ↓reduceIte, Function.update_self, hβj]
          · simp only [Function.update_of_ne htj]
        rw [hza0, hzb0, ← hupd j, ← hza1, ← hzb1, ih hi₀S]
  have hcompl := hstep (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ)
  have hza_end : zeroOut (Finset.univ.erase i₀) α = 0 := by
    funext j
    by_cases hji₀ : j = i₀
    · subst hji₀; simp only [zeroOut, Finset.notMem_erase, ↓reduceIte, hα0, Pi.zero_apply]
    · have hj : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩
      simp only [zeroOut, hj, ↓reduceIte, Pi.zero_apply]
  have hzb_end : zeroOut (Finset.univ.erase i₀) β = Pi.single i₀ 1 := by
    funext j
    by_cases hji₀ : j = i₀
    · subst hji₀; simp only [zeroOut, Finset.notMem_erase, ↓reduceIte, hβ1, Pi.single_eq_same]
    · have hj : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩
      simp only [zeroOut, hj, ↓reduceIte, Pi.single_eq_of_ne hji₀]
  rw [hza_end, hzb_end] at hcompl
  exact hcompl.symm

private lemma exists_finset_iff_of_bool_cube {d : ℕ}
    {P : (Fin d → Fin 2) → (Fin d → Fin 2) → Bool}
    (hrefl : ∀ ε, P ε ε = true)
    (hsymm : ∀ {ε η}, P ε η = true → P η ε = true)
    (htrans : ∀ {ε₁ ε₂ ε₃}, P ε₁ ε₂ = true → P ε₂ ε₃ = true → P ε₁ ε₃ = true)
    (hupd : ∀ (j : Fin d) (ε η : Fin d → Fin 2),
      P (Function.update ε j 1) (Function.update η j 1) =
        P (Function.update ε j 0) (Function.update η j 0))
    (hdown : ∀ {ε η : Fin d → Fin 2} {i₀ : Fin d},
      P ε η = true → ε i₀ = 0 → η i₀ = 1 →
        P (Function.update η i₀ 0) (Function.update η i₀ 1) = true) :
    ∃ J : Finset (Fin d), ∀ ε η : Fin d → Fin 2, P ε η = true ↔ ∀ i ∈ J, ε i = η i := by
  classical
  let I : Finset (Fin d) := Finset.univ.filter (fun i ↦ P 0 (Pi.single i 1) = true)
  let J : Finset (Fin d) := Finset.univ \ I
  have hdown_single : ∀ {ε η : Fin d → Fin 2} {i₀ : Fin d},
      P ε η = true → ε i₀ = 0 → η i₀ = 1 → P 0 (Pi.single i₀ 1) = true := by
    intro ε η i₀ hεη hε0 hη1
    have hP_η := hdown hεη hε0 hη1
    rwa [bool_cube_single_of_update hupd i₀ (Function.update_self i₀ 0 η)
      (Function.update_self i₀ 1 η) (fun j hj ↦ by simp only [Function.update_of_ne hj])] at hP_η
  refine ⟨J, fun ε η ↦ ⟨fun hεη i₀ hi₀J ↦ ?_, fun hJ ↦ ?_⟩⟩
  · by_contra hne
    have hi₀_notI : P 0 (Pi.single i₀ 1) ≠ true := by
      simpa only [J, I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] using hi₀J
    rcases fin_two_eq_zero_or_one (ε i₀) with hε | hε <;>
      rcases fin_two_eq_zero_or_one (η i₀) with hη | hη
    · exact hne (hε.trans hη.symm)
    · exact hi₀_notI (hdown_single hεη hε hη)
    · exact hi₀_notI (hdown_single (hsymm hεη) hη hε)
    · exact hne (hε.trans hη.symm)
  · let D : Finset (Fin d) := Finset.univ.filter (fun i ↦ ε i ≠ η i)
    let interp (S : Finset (Fin d)) : Fin d → Fin 2 := fun j ↦ if j ∈ S then η j else ε j
    have hD_sub : ∀ i ∈ D, P 0 (Pi.single i 1) = true := by
      intro i hiD
      have hne : ε i ≠ η i := (Finset.mem_filter.mp hiD).2
      by_contra hnot
      have hiJ : i ∈ J := by
        simp only [J, I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
        exact hnot
      exact hne (hJ i hiJ)
    have hind : ∀ S : Finset (Fin d), S ⊆ D → P ε (interp S) = true := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact hrefl ε
      | insert i₀ S hi₀S ih =>
        intro hS_sub
        have hi₀D : i₀ ∈ D := hS_sub (Finset.mem_insert_self i₀ S)
        have h1 : P ε (interp S) = true := ih ((Finset.subset_insert i₀ S).trans hS_sub)
        have hi₀I : P 0 (Pi.single i₀ 1) = true := hD_sub i₀ hi₀D
        have hne : ε i₀ ≠ η i₀ := (Finset.mem_filter.mp hi₀D).2
        have hagree : ∀ j, j ≠ i₀ → interp S j = interp (insert i₀ S) j := fun j hj ↦ by
          simp only [interp, Finset.mem_insert, hj, false_or]
        have hS_i₀ : interp S i₀ = ε i₀ := by simp only [interp, hi₀S, ↓reduceIte]
        have hins_i₀ : interp (insert i₀ S) i₀ = η i₀ := by
          simp only [interp, Finset.mem_insert_self, ↓reduceIte]
        have hstep : P (interp S) (interp (insert i₀ S)) = true := by
          rcases fin_two_eq_zero_or_one (ε i₀) with hε | hε <;>
            rcases fin_two_eq_zero_or_one (η i₀) with hη | hη
          · exact (hne (hε.trans hη.symm)).elim
          · rw [bool_cube_single_of_update hupd i₀ (hS_i₀.trans hε) (hins_i₀.trans hη) hagree]
            exact hi₀I
          · apply hsymm
            rw [bool_cube_single_of_update hupd i₀ (hins_i₀.trans hη) (hS_i₀.trans hε)
              (fun j hj ↦ (hagree j hj).symm)]
            exact hi₀I
          · exact (hne (hε.trans hη.symm)).elim
        exact htrans h1 hstep
    have hinterpD : interp D = η := by
      funext j
      dsimp only [interp]
      split_ifs with hj
      · rfl
      · by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simpa only [hinterpD] using hind D Finset.Subset.rfl

/-- Rado's `d`-partite canonization theorem: for every dimension `d : ℕ` and target size `m : ℕ`,
there exists `n ≥ 1` such that `IsMultipartiteErdosRado d n m` holds. -/
theorem exists_isMultipartiteErdosRado (d m : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ IsMultipartiteErdosRado d n m := by
  classical
  let κ := (Fin d → Fin 2) → (Fin d → Fin 2) → Bool
  let k := max m 3
  obtain ⟨N, hN_pos, hRamsey⟩ := Finset.exists_product_isUniformMono d 2 k κ
  refine ⟨N, hN_pos, fun Δ ↦ ?_⟩
  let emb (E : Fin d → {e : Finset (Fin N) // e.card = 2}) (i : Fin d) : Fin 2 ↪o Fin N :=
    (E i).val.orderEmbOfFin (E i).property
  let c : (Fin d → {e : Finset (Fin N) // e.card = 2}) → κ := fun E ε η ↦
    decide (Δ (fun i ↦ emb E i (ε i)) = Δ (fun i ↦ emb E i (η i)))
  obtain ⟨M, P, hM_card, hP⟩ := hRamsey c
  have hk3 : ∀ i, 3 ≤ (M i).card := fun i ↦ by rw [hM_card i]; exact le_max_right m 3
  choose T hTM hT_card using fun _ ↦ Finset.exists_subset_card_eq (hk3 _)
  let x : Fin d → (Fin 3 ↪o Fin N) := fun i ↦ (T i).orderEmbOfFin (hT_card i)
  have hx_mem : ∀ (i : Fin d) (j : Fin 3), x i j ∈ M i := fun i j ↦
    hTM i (Finset.orderEmbOfFin_mem (T i) (hT_card i) j)
  have hP_lt : ∀ (u v : Fin d → Fin N), (∀ i, u i ∈ M i) → (∀ i, v i ∈ M i) →
      (∀ i, u i < v i) → ∀ ε η : Fin d → Fin 2,
        (P ε η = true ↔
          Δ (fun i ↦ if ε i = 0 then u i else v i) =
            Δ (fun i ↦ if η i = 0 then u i else v i)) := by
    intro u v hu hv huv ε η
    let E : Fin d → {e : Finset (Fin N) // e.card = 2} := fun i ↦
      ⟨{u i, v i}, Finset.card_pair (huv i).ne⟩
    have hEM : ∀ i, (E i).val ⊆ M i := fun i ↦
      Finset.insert_subset_iff.mpr ⟨hu i, Finset.singleton_subset_iff.mpr (hv i)⟩
    have hcE : c E ε η = P ε η := by rw [hP E hEM]
    have hemb_eval : ∀ (γ : Fin d → Fin 2) (i : Fin d),
        emb E i (γ i) = if γ i = 0 then u i else v i := fun γ i ↦ by
      obtain ⟨h0, h1⟩ := orderEmbOfFin_pair (huv i)
      rcases fin_two_eq_zero_or_one (γ i) with hγ | hγ
      · rw [hγ]; simpa only [↓reduceIte] using h0
      · rw [hγ]; simpa only [one_ne_zero, ↓reduceIte] using h1
    rw [← hcE]
    simp only [c, decide_eq_true_iff, hemb_eval]
  have hx01 : ∀ i, x i 0 < x i 1 := fun i ↦ (x i).strictMono (by decide : (0 : Fin 3) < 1)
  have hP_base := hP_lt (fun i ↦ x i 0) (fun i ↦ x i 1) (fun i ↦ hx_mem i 0)
    (fun i ↦ hx_mem i 1) hx01
  obtain ⟨J, hP_iff⟩ := exists_finset_iff_of_bool_cube
    (fun ε ↦ (hP_base ε ε).mpr rfl)
    (fun {ε η} h ↦ (hP_base η ε).mpr ((hP_base ε η).mp h).symm)
    (fun {ε₁ ε₂ ε₃} h12 h23 ↦ (hP_base ε₁ ε₃).mpr (((hP_base ε₁ ε₂).mp h12).trans
      ((hP_base ε₂ ε₃).mp h23)))
    (fun i₀ ε η ↦ by
      apply Bool.eq_iff_iff.mpr
      let u₂ : Fin d → Fin N := fun i ↦ if i = i₀ then x i 1 else x i 0
      let v₂ : Fin d → Fin N := fun i ↦ if i = i₀ then x i 2 else x i 1
      have hu₂ : ∀ i, u₂ i ∈ M i := fun i ↦ by
        by_cases h : i = i₀ <;> simp only [u₂, h, ↓reduceIte, hx_mem]
      have hv₂ : ∀ i, v₂ i ∈ M i := fun i ↦ by
        by_cases h : i = i₀ <;> simp only [v₂, h, ↓reduceIte, hx_mem]
      have huv₂ : ∀ i, u₂ i < v₂ i := fun i ↦ by
        by_cases h : i = i₀
        · subst h
          simp only [u₂, v₂, ↓reduceIte]
          exact (x i).strictMono (by decide : (1 : Fin 3) < 2)
        · simp only [u₂, v₂, h, ↓reduceIte]; exact hx01 i
      rw [hP_base, hP_lt u₂ v₂ hu₂ hv₂ huv₂]
      have hpt : ∀ γ : Fin d → Fin 2,
          (fun i ↦ if Function.update γ i₀ 1 i = 0 then x i 0 else x i 1) =
            (fun i ↦ if Function.update γ i₀ 0 i = 0 then u₂ i else v₂ i) := fun γ ↦ by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self, one_ne_zero, ↓reduceIte, u₂]
        · simp only [Function.update_of_ne hi, u₂, v₂, hi, ↓reduceIte]
      rw [hpt ε, hpt η])
    (fun {ε η i₀} hεη hε0 hη1 ↦ by
      let v₂ : Fin d → Fin N := fun j ↦ if j = i₀ then x j 2 else x j 1
      have hv₂ : ∀ j, v₂ j ∈ M j := fun j ↦ by
        by_cases hj : j = i₀ <;> simp only [v₂, hj, ↓reduceIte, hx_mem]
      have huv₂ : ∀ j, x j 0 < v₂ j := fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simp only [v₂, ↓reduceIte]; exact (x j).strictMono (by decide : (0 : Fin 3) < 2)
        · simp only [v₂, hj, ↓reduceIte]; exact hx01 j
      have h1 := (hP_base ε η).mp hεη
      have h2 := (hP_lt (fun j ↦ x j 0) v₂ (fun j ↦ hx_mem j 0) hv₂ huv₂ ε η).mp hεη
      have hε_same : (fun j ↦ if ε j = 0 then x j 0 else v₂ j) =
          (fun j ↦ if ε j = 0 then x j 0 else x j 1) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp only [hε0, ↓reduceIte]
        · simp only [v₂, hj, ↓reduceIte]
      rw [hε_same] at h2
      have hq := h1.symm.trans h2
      let u₃ : Fin d → Fin N := fun j ↦ if j = i₀ then x j 1 else x j 0
      have hu₃ : ∀ j, u₃ j ∈ M j := fun j ↦ by
        by_cases hj : j = i₀ <;> simp only [u₃, hj, ↓reduceIte, hx_mem]
      have huv₃ : ∀ j, u₃ j < v₂ j := fun j ↦ by
        by_cases hj : j = i₀
        · subst hj
          simp only [u₃, v₂, ↓reduceIte]
          exact (x j).strictMono (by decide : (1 : Fin 3) < 2)
        · simp only [u₃, v₂, hj, ↓reduceIte]; exact hx01 j
      have hq1 : (fun j ↦ if η j = 0 then x j 0 else x j 1) =
          (fun j ↦ if Function.update η i₀ 0 j = 0 then u₃ j else v₂ j) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp only [hη1, one_ne_zero, ↓reduceIte, Function.update_self, u₃]
        · simp only [Function.update_of_ne hj, u₃, v₂, hj, ↓reduceIte]
      have hq2 : (fun j ↦ if η j = 0 then x j 0 else v₂ j) =
          (fun j ↦ if Function.update η i₀ 1 j = 0 then u₃ j else v₂ j) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp only [hη1, one_ne_zero, ↓reduceIte, Function.update_self]
        · simp only [Function.update_of_ne hj, u₃, hj, ↓reduceIte]
      rw [hq1, hq2] at hq
      exact (hP_lt u₃ v₂ hu₃ hv₂ huv₃ _ _).mpr hq)
  have hM_box : Finset.IsCanonicalBox J Δ M := by
    intro a b ha hb
    choose E hEM haE hbE using fun i ↦
      exists_superset_card_two (by have := hk3 i; omega) (ha i) (hb i)
    choose ε hε_eq using fun i ↦
      (by rw [Finset.range_orderEmbOfFin]; exact haE i : a i ∈ Set.range (emb E i))
    choose η hη_eq using fun i ↦
      (by rw [Finset.range_orderEmbOfFin]; exact hbE i : b i ∈ Set.range (emb E i))
    have hc_eq : c E ε η = P ε η := by rw [hP E hEM]
    have hΔ_iff : Δ a = Δ b ↔ P ε η = true := by
      rw [← hc_eq]; simp only [c, funext hε_eq, funext hη_eq, decide_eq_true_iff]
    rw [hΔ_iff, hP_iff ε η]
    refine forall₂_congr fun i _ ↦ ?_
    rw [← (emb E i).injective.eq_iff, hε_eq i, hη_eq i]
  choose A hAM hA_card using fun i ↦
    Finset.exists_subset_card_eq (s := M i) (by simpa only [hM_card i] using le_max_left m 3)
  exact ⟨A, J, hA_card, hM_box.subset hAM⟩

/-- Extremal `d`-partite canonical Ramsey number `multipartiteErdosRado d m`, defined as the least
positive integer `n ≥ 1` such that `IsMultipartiteErdosRado d n m` holds. -/
noncomputable def multipartiteErdosRado (d m : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ IsMultipartiteErdosRado d n m}

/-- Definitional equality for `PaperLib.Nat.multipartiteErdosRado`. -/
lemma multipartiteErdosRado_def (d m : ℕ) :
    multipartiteErdosRado d m = sInf {n : ℕ | 1 ≤ n ∧ IsMultipartiteErdosRado d n m} := by rfl

/-- `PaperLib.Nat.multipartiteErdosRado d m` is the least element of
`{n : ℕ | 1 ≤ n ∧ IsMultipartiteErdosRado d n m}` for all `d, m : ℕ`. -/
theorem isLeast_pos_multipartiteErdosRado (d m : ℕ) :
    IsLeast {n : ℕ | 1 ≤ n ∧ IsMultipartiteErdosRado d n m} (multipartiteErdosRado d m) := by
  rw [multipartiteErdosRado_def]
  exact ⟨Nat.sInf_mem (exists_isMultipartiteErdosRado d m), fun _ hn ↦ Nat.sInf_le hn⟩

/-- When `1 ≤ d` and `1 ≤ m`, `n = 0` cannot satisfy `IsMultipartiteErdosRado d n m`, so
`PaperLib.Nat.multipartiteErdosRado d m` is unconditionally the least element of
`{n : ℕ | IsMultipartiteErdosRado d n m}`. -/
theorem isLeast_multipartiteErdosRado {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    IsLeast {n : ℕ | IsMultipartiteErdosRado d n m} (multipartiteErdosRado d m) := by
  obtain ⟨⟨_, hmem⟩, hle⟩ := isLeast_pos_multipartiteErdosRado d m
  refine ⟨hmem, fun n hn ↦ hle ⟨?_, hn⟩⟩
  have hmn := le_of_isMultipartiteErdosRado hd hn
  omega

/-- Threshold characterization of `PaperLib.Nat.multipartiteErdosRado` for `1 ≤ d` and `1 ≤ m`. -/
theorem multipartiteErdosRado_le_iff {d n m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    multipartiteErdosRado d m ≤ n ↔ IsMultipartiteErdosRado d n m := by
  obtain ⟨hmem, hleast⟩ := isLeast_multipartiteErdosRado hd hm
  exact ⟨fun hle ↦ hmem.mono_left hle, fun hn ↦ hleast hn⟩

/-- Threshold characterization of `PaperLib.Nat.multipartiteErdosRado` for positive host sizes `1 ≤
n`. -/
theorem multipartiteErdosRado_le_iff_of_one_le {d n m : ℕ} (hn : 1 ≤ n) :
    multipartiteErdosRado d m ≤ n ↔ IsMultipartiteErdosRado d n m := by
  obtain ⟨⟨_, hmem⟩, hleast⟩ := isLeast_pos_multipartiteErdosRado d m
  exact ⟨fun hle ↦ hmem.mono_left hle, fun h ↦ hleast ⟨hn, h⟩⟩

/-- Trivial lower bound: when `1 ≤ d`, `m ≤ multipartiteErdosRado d m`. -/
theorem le_multipartiteErdosRado {d m : ℕ} (hd : 1 ≤ d) :
    m ≤ multipartiteErdosRado d m :=
  le_of_isMultipartiteErdosRado hd (isLeast_pos_multipartiteErdosRado d m).1.2

/-- Exact value at target size `m = 1`: `multipartiteErdosRado d 1 = 1` for every `d : ℕ`. -/
@[simp]
theorem multipartiteErdosRado_one_right (d : ℕ) :
    multipartiteErdosRado d 1 = 1 := by
  obtain ⟨⟨hpos, -⟩, hleast⟩ := isLeast_pos_multipartiteErdosRado d 1
  refine le_antisymm (hleast ⟨le_rfl, fun Δ ↦ ?_⟩) hpos
  refine ⟨fun _ ↦ Finset.univ, ∅, fun _ ↦ by simp, ?_⟩
  rw [Finset.isCanonicalBox_empty_iff]
  intro a b _ _
  rw [Subsingleton.elim a b]

end MultipartiteErdosRado

end PaperLib.Nat

/-! ### 3. Bipartite Canonical Ramsey Theory (`d = 2`) and Complete Bipartite Graph Bridge -/

namespace PaperLib.Finset

open _root_.Finset

section BicliquePatterns

/-- A biclique `A × B` is monochromatic under `Δ : U × V → α` if `Δ` is constant on `A × B`. -/
def IsMonoBiclique {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) : Prop :=
  ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
    a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → Δ (a₁, b₁) = Δ (a₂, b₂)

/-- Definitional equality for `PaperLib.Finset.IsMonoBiclique`. -/
lemma isMonoBiclique_def {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) :
    IsMonoBiclique Δ A B =
      (∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → Δ (a₁, b₁) = Δ (a₂, b₂)) := by rfl

/-- Unfolding characterization of `PaperLib.Finset.IsMonoBiclique`. -/
@[grind =]
lemma isMonoBiclique_iff {U V α : Type*} {Δ : U × V → α} {A : Finset U} {B : Finset V} :
    IsMonoBiclique Δ A B ↔
      ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → Δ (a₁, b₁) = Δ (a₂, b₂) := by rfl

/-- Subset closure of `PaperLib.Finset.IsMonoBiclique`. -/
theorem IsMonoBiclique.subset {U V α : Type*} {Δ : U × V → α} {A A' : Finset U} {B B' : Finset V}
    (h : IsMonoBiclique Δ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsMonoBiclique Δ A' B' :=
  fun _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h (hA ha₁) (hB hb₁) (hA ha₂) (hB hb₂)

/-- Swap symmetry of `PaperLib.Finset.IsMonoBiclique` along `Prod.swap`. -/
theorem isMonoBiclique_swap_iff {U V α : Type*} {Δ : U × V → α} {A : Finset U} {B : Finset V} :
    IsMonoBiclique (Δ ∘ Prod.swap) B A ↔ IsMonoBiclique Δ A B :=
  ⟨fun h _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h hb₁ ha₁ hb₂ ha₂,
    fun h _ _ _ _ hb₁ ha₁ hb₂ ha₂ ↦ h ha₁ hb₁ ha₂ hb₂⟩

/-- A biclique `A × B` is left-colored under `Δ : U × V → α` if two pairs in `A × B` share a color
if and only if they share their left coordinate. -/
def IsLeftColoredBiclique {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) : Prop :=
  ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
    a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ a₁ = a₂)

/-- Definitional equality for `PaperLib.Finset.IsLeftColoredBiclique`. -/
lemma isLeftColoredBiclique_def {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) :
    IsLeftColoredBiclique Δ A B =
      (∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ a₁ = a₂)) := by rfl

/-- Unfolding characterization of `PaperLib.Finset.IsLeftColoredBiclique`. -/
@[grind =]
lemma isLeftColoredBiclique_iff {U V α : Type*} {Δ : U × V → α} {A : Finset U} {B : Finset V} :
    IsLeftColoredBiclique Δ A B ↔
      ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ a₁ = a₂) := by rfl

/-- Subset closure of `PaperLib.Finset.IsLeftColoredBiclique`. -/
theorem IsLeftColoredBiclique.subset {U V α : Type*} {Δ : U × V → α}
    {A A' : Finset U} {B B' : Finset V}
    (h : IsLeftColoredBiclique Δ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsLeftColoredBiclique Δ A' B' :=
  fun _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h (hA ha₁) (hB hb₁) (hA ha₂) (hB hb₂)

/-- A biclique `A × B` is right-colored under `Δ : U × V → α` if two pairs in `A × B` share a color
if and only if they share their right coordinate. -/
def IsRightColoredBiclique {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) : Prop :=
  ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
    a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ b₁ = b₂)

/-- Definitional equality for `PaperLib.Finset.IsRightColoredBiclique`. -/
lemma isRightColoredBiclique_def {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) :
    IsRightColoredBiclique Δ A B =
      (∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ b₁ = b₂)) := by rfl

/-- Unfolding characterization of `PaperLib.Finset.IsRightColoredBiclique`. -/
@[grind =]
lemma isRightColoredBiclique_iff {U V α : Type*} {Δ : U × V → α} {A : Finset U} {B : Finset V} :
    IsRightColoredBiclique Δ A B ↔
      ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ b₁ = b₂) := by rfl

/-- Subset closure of `PaperLib.Finset.IsRightColoredBiclique`. -/
theorem IsRightColoredBiclique.subset {U V α : Type*} {Δ : U × V → α}
    {A A' : Finset U} {B B' : Finset V}
    (h : IsRightColoredBiclique Δ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsRightColoredBiclique Δ A' B' :=
  fun _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h (hA ha₁) (hB hb₁) (hA ha₂) (hB hb₂)

/-- Swap duality between `PaperLib.Finset.IsRightColoredBiclique` and
`PaperLib.Finset.IsLeftColoredBiclique` along `Prod.swap`. -/
theorem isRightColoredBiclique_swap_iff {U V α : Type*} {Δ : U × V → α}
    {A : Finset U} {B : Finset V} :
    IsRightColoredBiclique (Δ ∘ Prod.swap) B A ↔ IsLeftColoredBiclique Δ A B :=
  ⟨fun h _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h hb₁ ha₁ hb₂ ha₂,
    fun h _ _ _ _ hb₁ ha₁ hb₂ ha₂ ↦ h ha₁ hb₁ ha₂ hb₂⟩

/-- Swap duality between `PaperLib.Finset.IsLeftColoredBiclique` and
`PaperLib.Finset.IsRightColoredBiclique` along `Prod.swap`. -/
theorem isLeftColoredBiclique_swap_iff {U V α : Type*} {Δ : U × V → α}
    {A : Finset U} {B : Finset V} :
    IsLeftColoredBiclique (Δ ∘ Prod.swap) B A ↔ IsRightColoredBiclique Δ A B :=
  ⟨fun h _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h hb₁ ha₁ hb₂ ha₂,
    fun h _ _ _ _ hb₁ ha₁ hb₂ ha₂ ↦ h ha₁ hb₁ ha₂ hb₂⟩

/-- A biclique `A × B` is rainbow under `Δ : U × V → α` if `Δ` is injective on `A × B`. -/
def IsRainbowBiclique {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) : Prop :=
  ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
    a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ a₁ = a₂ ∧ b₁ = b₂)

/-- Definitional equality for `PaperLib.Finset.IsRainbowBiclique`. -/
lemma isRainbowBiclique_def {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) :
    IsRainbowBiclique Δ A B =
      (∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B →
          (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ a₁ = a₂ ∧ b₁ = b₂)) := by rfl

/-- Unfolding characterization of `PaperLib.Finset.IsRainbowBiclique`. -/
@[grind =]
lemma isRainbowBiclique_iff {U V α : Type*} {Δ : U × V → α} {A : Finset U} {B : Finset V} :
    IsRainbowBiclique Δ A B ↔
      ∀ ⦃a₁ a₂ : U⦄ ⦃b₁ b₂ : V⦄,
        a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B →
          (Δ (a₁, b₁) = Δ (a₂, b₂) ↔ a₁ = a₂ ∧ b₁ = b₂) := by rfl

/-- Subset closure of `PaperLib.Finset.IsRainbowBiclique`. -/
theorem IsRainbowBiclique.subset {U V α : Type*} {Δ : U × V → α}
    {A A' : Finset U} {B B' : Finset V}
    (h : IsRainbowBiclique Δ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsRainbowBiclique Δ A' B' :=
  fun _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ h (hA ha₁) (hB hb₁) (hA ha₂) (hB hb₂)

/-- Swap symmetry of `PaperLib.Finset.IsRainbowBiclique` along `Prod.swap`. -/
theorem isRainbowBiclique_swap_iff {U V α : Type*} {Δ : U × V → α}
    {A : Finset U} {B : Finset V} :
    IsRainbowBiclique (Δ ∘ Prod.swap) B A ↔ IsRainbowBiclique Δ A B :=
  ⟨fun h _ _ _ _ ha₁ hb₁ ha₂ hb₂ ↦ (h hb₁ ha₁ hb₂ ha₂).trans and_comm,
    fun h _ _ _ _ hb₁ ha₁ hb₂ ha₂ ↦ (h ha₁ hb₁ ha₂ hb₂).trans and_comm⟩

/-- A biclique `A × B` is canonical under `Δ : U × V → α` if it is monochromatic, left-colored,
right-colored, or rainbow. -/
def IsCanonicalBiclique {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) : Prop :=
  IsMonoBiclique Δ A B ∨ IsLeftColoredBiclique Δ A B ∨
    IsRightColoredBiclique Δ A B ∨ IsRainbowBiclique Δ A B

/-- Definitional equality for `PaperLib.Finset.IsCanonicalBiclique`. -/
lemma isCanonicalBiclique_def {U V α : Type*} (Δ : U × V → α) (A : Finset U) (B : Finset V) :
    IsCanonicalBiclique Δ A B =
      (IsMonoBiclique Δ A B ∨ IsLeftColoredBiclique Δ A B ∨
        IsRightColoredBiclique Δ A B ∨ IsRainbowBiclique Δ A B) := by rfl

/-- Unfolding characterization of `PaperLib.Finset.IsCanonicalBiclique`. -/
@[simp, grind =]
lemma isCanonicalBiclique_iff {U V α : Type*} {Δ : U × V → α} {A : Finset U} {B : Finset V} :
    IsCanonicalBiclique Δ A B ↔
      IsMonoBiclique Δ A B ∨ IsLeftColoredBiclique Δ A B ∨
        IsRightColoredBiclique Δ A B ∨ IsRainbowBiclique Δ A B := by rfl

/-- Subset closure of `PaperLib.Finset.IsCanonicalBiclique`. -/
theorem IsCanonicalBiclique.subset {U V α : Type*} {Δ : U × V → α}
    {A A' : Finset U} {B B' : Finset V}
    (h : IsCanonicalBiclique Δ A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsCanonicalBiclique Δ A' B' := by
  rcases h with h | h | h | h
  · exact Or.inl (h.subset hA hB)
  · exact Or.inr (Or.inl (h.subset hA hB))
  · exact Or.inr (Or.inr (Or.inl (h.subset hA hB)))
  · exact Or.inr (Or.inr (Or.inr (h.subset hA hB)))

/-- Swap symmetry of `PaperLib.Finset.IsCanonicalBiclique` along `Prod.swap`. -/
theorem isCanonicalBiclique_swap_iff {U V α : Type*} {Δ : U × V → α}
    {A : Finset U} {B : Finset V} :
    IsCanonicalBiclique (Δ ∘ Prod.swap) B A ↔ IsCanonicalBiclique Δ A B := by
  simp only [isCanonicalBiclique_iff, isMonoBiclique_swap_iff, isLeftColoredBiclique_swap_iff,
    isRightColoredBiclique_swap_iff, isRainbowBiclique_swap_iff]
  tauto

private lemma forall_mem_cons_two {V : Type*} {A B : Finset V} {x : Fin 2 → V} :
    (∀ i, x i ∈ (Fin.cons A (Fin.cons B Fin.elim0) : Fin 2 → Finset V) i) ↔
      x 0 ∈ A ∧ x 1 ∈ B := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1

/-- Equivalence between `PaperLib.Finset.IsCanonicalBox` at `J = ∅` in dimension `2` and
`PaperLib.Finset.IsMonoBiclique`. -/
theorem isCanonicalBox_empty_fin_two_iff {V α : Type*} {Δ : V × V → α} {A B : Finset V} :
    IsCanonicalBox ∅ (fun x : Fin 2 → V ↦ Δ (x 0, x 1))
      (Fin.cons A (Fin.cons B Fin.elim0)) ↔ IsMonoBiclique Δ A B := by
  rw [isCanonicalBox_empty_iff, isMonoBiclique_iff]
  exact ⟨fun h a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂ ↦
      @h (Fin.cons a₁ (Fin.cons b₁ Fin.elim0)) (Fin.cons a₂ (Fin.cons b₂ Fin.elim0))
        (forall_mem_cons_two.mpr ⟨ha₁, hb₁⟩) (forall_mem_cons_two.mpr ⟨ha₂, hb₂⟩),
    fun h _ _ hx hy ↦ h (hx 0) (hx 1) (hy 0) (hy 1)⟩

/-- Equivalence between `PaperLib.Finset.IsCanonicalBox` at `J = {0}` in dimension `2` and
`PaperLib.Finset.IsLeftColoredBiclique`. -/
theorem isCanonicalBox_singleton_zero_fin_two_iff {V α : Type*} {Δ : V × V → α}
    {A B : Finset V} :
    IsCanonicalBox {0} (fun x : Fin 2 → V ↦ Δ (x 0, x 1))
      (Fin.cons A (Fin.cons B Fin.elim0)) ↔ IsLeftColoredBiclique Δ A B := by
  simp only [isCanonicalBox_iff, mem_singleton, forall_eq, isLeftColoredBiclique_iff]
  exact ⟨fun h a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂ ↦
      @h (Fin.cons a₁ (Fin.cons b₁ Fin.elim0)) (Fin.cons a₂ (Fin.cons b₂ Fin.elim0))
        (forall_mem_cons_two.mpr ⟨ha₁, hb₁⟩) (forall_mem_cons_two.mpr ⟨ha₂, hb₂⟩),
    fun h _ _ hx hy ↦ h (hx 0) (hx 1) (hy 0) (hy 1)⟩

/-- Equivalence between `PaperLib.Finset.IsCanonicalBox` at `J = {1}` in dimension `2` and
`PaperLib.Finset.IsRightColoredBiclique`. -/
theorem isCanonicalBox_singleton_one_fin_two_iff {V α : Type*} {Δ : V × V → α}
    {A B : Finset V} :
    IsCanonicalBox {1} (fun x : Fin 2 → V ↦ Δ (x 0, x 1))
      (Fin.cons A (Fin.cons B Fin.elim0)) ↔ IsRightColoredBiclique Δ A B := by
  simp only [isCanonicalBox_iff, mem_singleton, forall_eq, isRightColoredBiclique_iff]
  exact ⟨fun h a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂ ↦
      @h (Fin.cons a₁ (Fin.cons b₁ Fin.elim0)) (Fin.cons a₂ (Fin.cons b₂ Fin.elim0))
        (forall_mem_cons_two.mpr ⟨ha₁, hb₁⟩) (forall_mem_cons_two.mpr ⟨ha₂, hb₂⟩),
    fun h _ _ hx hy ↦ h (hx 0) (hx 1) (hy 0) (hy 1)⟩

/-- Equivalence between `PaperLib.Finset.IsCanonicalBox` at `J = Finset.univ` in dimension `2` and
`PaperLib.Finset.IsRainbowBiclique`. -/
theorem isCanonicalBox_univ_fin_two_iff {V α : Type*} {Δ : V × V → α} {A B : Finset V} :
    IsCanonicalBox univ (fun x : Fin 2 → V ↦ Δ (x 0, x 1))
      (Fin.cons A (Fin.cons B Fin.elim0)) ↔ IsRainbowBiclique Δ A B := by
  simp only [isCanonicalBox_iff, mem_univ, forall_true_left, isRainbowBiclique_iff]
  have hfin2 : ∀ {x y : Fin 2 → V}, (∀ i : Fin 2, x i = y i) ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    intro x y
    refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
    fin_cases i
    · exact h0
    · exact h1
  exact ⟨fun h a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂ ↦
      (@h (Fin.cons a₁ (Fin.cons b₁ Fin.elim0)) (Fin.cons a₂ (Fin.cons b₂ Fin.elim0))
        (forall_mem_cons_two.mpr ⟨ha₁, hb₁⟩) (forall_mem_cons_two.mpr ⟨ha₂, hb₂⟩)).trans hfin2,
    fun h _ _ hx hy ↦ (h (hx 0) (hx 1) (hy 0) (hy 1)).trans hfin2.symm⟩

/-- Exact correspondence between `PaperLib.Finset.IsCanonicalBiclique` and `2`-dimensional
`PaperLib.Finset.IsCanonicalBox` over the four subsets `J ⊆ {0, 1}`. -/
theorem isCanonicalBiclique_iff_exists_isCanonicalBox {V α : Type*} {Δ : V × V → α}
    {A B : Finset V} :
    IsCanonicalBiclique Δ A B ↔
      ∃ J : Finset (Fin 2),
        IsCanonicalBox J (fun x : Fin 2 → V ↦ Δ (x 0, x 1))
          (Fin.cons A (Fin.cons B Fin.elim0)) := by
  rw [isCanonicalBiclique_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h | h)
    · exact ⟨∅, isCanonicalBox_empty_fin_two_iff.mpr h⟩
    · exact ⟨{0}, isCanonicalBox_singleton_zero_fin_two_iff.mpr h⟩
    · exact ⟨{1}, isCanonicalBox_singleton_one_fin_two_iff.mpr h⟩
    · exact ⟨univ, isCanonicalBox_univ_fin_two_iff.mpr h⟩
  · rintro ⟨J, hJ⟩
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · have hJ_eq : J = univ := by
        ext i
        rcases Nat.fin_two_eq_zero_or_one i with rfl | rfl
        · simp only [mem_univ, iff_true]; exact h0
        · simp only [mem_univ, iff_true]; exact h1
      rw [hJ_eq] at hJ
      exact Or.inr (Or.inr (Or.inr (isCanonicalBox_univ_fin_two_iff.mp hJ)))
    · have hJ_eq : J = {0} := by
        ext i
        rcases Nat.fin_two_eq_zero_or_one i with rfl | rfl
        · simp only [mem_singleton, iff_true]; exact h0
        · simp only [mem_singleton, h01_ne.symm, iff_false]; exact h1
      rw [hJ_eq] at hJ
      exact Or.inr (Or.inl (isCanonicalBox_singleton_zero_fin_two_iff.mp hJ))
    · have hJ_eq : J = {1} := by
        ext i
        rcases Nat.fin_two_eq_zero_or_one i with rfl | rfl
        · simp only [mem_singleton, h01_ne, iff_false]; exact h0
        · simp only [mem_singleton, iff_true]; exact h1
      rw [hJ_eq] at hJ
      exact Or.inr (Or.inr (Or.inl (isCanonicalBox_singleton_one_fin_two_iff.mp hJ)))
    · have hJ_eq : J = ∅ := by
        ext i
        rcases Nat.fin_two_eq_zero_or_one i with rfl | rfl
        · simp only [notMem_empty, iff_false]; exact h0
        · simp only [notMem_empty, iff_false]; exact h1
      rw [hJ_eq] at hJ
      exact Or.inl (isCanonicalBox_empty_fin_two_iff.mp hJ)

end BicliquePatterns

end PaperLib.Finset

namespace PaperLib.Nat

open _root_.Nat

section BipartiteErdosRado

/-- Bipartite Erdős–Rado canonical Ramsey predicate: every coloring `Δ : Fin n × Fin n → ℕ` admits
`m`-element subsets `A, B ⊆ Fin n` forming a canonical biclique. -/
def IsBipartiteErdosRado (n m : ℕ) : Prop :=
  ∀ Δ : Fin n × Fin n → ℕ,
    ∃ A B : Finset (Fin n), A.card = m ∧ B.card = m ∧ Finset.IsCanonicalBiclique Δ A B

/-- Definitional equality for `PaperLib.Nat.IsBipartiteErdosRado`. -/
lemma isBipartiteErdosRado_def (n m : ℕ) :
    IsBipartiteErdosRado n m =
      (∀ Δ : Fin n × Fin n → ℕ,
        ∃ A B : Finset (Fin n), A.card = m ∧ B.card = m ∧ Finset.IsCanonicalBiclique Δ A B) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsBipartiteErdosRado`. -/
@[grind =]
lemma isBipartiteErdosRado_iff {n m : ℕ} :
    IsBipartiteErdosRado n m ↔
      ∀ Δ : Fin n × Fin n → ℕ,
        ∃ A B : Finset (Fin n), A.card = m ∧ B.card = m ∧ Finset.IsCanonicalBiclique Δ A B := by
  rfl

/-- Exact equivalence between `PaperLib.Nat.IsBipartiteErdosRado` and
`PaperLib.Nat.IsMultipartiteErdosRado` at `d = 2`. -/
theorem isBipartiteErdosRado_iff_isMultipartiteErdosRado_two {n m : ℕ} :
    IsBipartiteErdosRado n m ↔ IsMultipartiteErdosRado 2 n m := by
  rw [isBipartiteErdosRado_iff, isMultipartiteErdosRado_iff]
  refine ⟨fun h Δ' ↦ ?_, fun h Δ ↦ ?_⟩
  · let Δ : Fin n × Fin n → ℕ := fun p ↦ Δ' (Fin.cons p.1 (Fin.cons p.2 Fin.elim0))
    have hΔ_eq : (fun x : Fin 2 → Fin n ↦ Δ (x 0, x 1)) = Δ' := by
      funext x
      refine congrArg Δ' (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    obtain ⟨A, B, hA, hB, hAB⟩ := h Δ
    obtain ⟨J, hJ⟩ := Finset.isCanonicalBiclique_iff_exists_isCanonicalBox.mp hAB
    rw [hΔ_eq] at hJ
    refine ⟨Fin.cons A (Fin.cons B Fin.elim0), J, fun i ↦ ?_, hJ⟩
    fin_cases i
    · exact hA
    · exact hB
  · obtain ⟨M, J, hM_card, hM_box⟩ := h (fun x : Fin 2 → Fin n ↦ Δ (x 0, x 1))
    have hM_eq : M = Fin.cons (M 0) (Fin.cons (M 1) Fin.elim0) := by
      funext i; fin_cases i <;> rfl
    rw [hM_eq] at hM_box
    exact ⟨M 0, M 1, hM_card 0, hM_card 1,
      Finset.isCanonicalBiclique_iff_exists_isCanonicalBox.mpr ⟨J, hM_box⟩⟩

/-- Monotonicity of `PaperLib.Nat.IsBipartiteErdosRado` upward in `n` and downward in `m`. -/
theorem IsBipartiteErdosRado.mono {n n' m m' : ℕ}
    (h : IsBipartiteErdosRado n m) (hn : n ≤ n') (hm : m' ≤ m) :
    IsBipartiteErdosRado n' m' := by
  rw [isBipartiteErdosRado_iff_isMultipartiteErdosRado_two] at h ⊢
  exact h.mono hn hm

/-- Polymorphic palette transfer for `PaperLib.Nat.IsBipartiteErdosRado`. -/
theorem IsBipartiteErdosRado.exists_isCanonicalBiclique {n m : ℕ} {α : Type*}
    (h : IsBipartiteErdosRado n m) (Δ : Fin n × Fin n → α) :
    ∃ A B : Finset (Fin n), A.card = m ∧ B.card = m ∧ Finset.IsCanonicalBiclique Δ A B := by
  have h2 := isBipartiteErdosRado_iff_isMultipartiteErdosRado_two.mp h
  obtain ⟨M, J, hM_card, hM_box⟩ :=
    h2.exists_isCanonicalBox (fun x : Fin 2 → Fin n ↦ Δ (x 0, x 1))
  have hM_eq : M = Fin.cons (M 0) (Fin.cons (M 1) Fin.elim0) := by
    funext i; fin_cases i <;> rfl
  rw [hM_eq] at hM_box
  exact ⟨M 0, M 1, hM_card 0, hM_card 1,
    Finset.isCanonicalBiclique_iff_exists_isCanonicalBox.mpr ⟨J, hM_box⟩⟩

/-- Bridge between `PaperLib.Nat.IsBipartiteErdosRado` and canonization on `[n] × [n]` with
`[n] = Finset.Icc 1 n`. -/
theorem isBipartiteErdosRado_iff_Icc {n m : ℕ} :
    IsBipartiteErdosRado n m ↔
      ∀ Δ : ℕ × ℕ → ℕ,
        ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ B ⊆ Finset.Icc 1 n ∧
          A.card = m ∧ B.card = m ∧ Finset.IsCanonicalBiclique Δ A B := by
  rw [isBipartiteErdosRado_iff_isMultipartiteErdosRado_two, isMultipartiteErdosRado_iff_Icc]
  refine ⟨fun h Δ ↦ ?_, fun h Δ' ↦ ?_⟩
  · obtain ⟨M, J, hM_sub, hM_card, hM_box⟩ := h (fun x : Fin 2 → ℕ ↦ Δ (x 0, x 1))
    have hM_eq : M = Fin.cons (M 0) (Fin.cons (M 1) Fin.elim0) := by
      funext i; fin_cases i <;> rfl
    rw [hM_eq] at hM_box
    exact ⟨M 0, M 1, hM_sub 0, hM_sub 1, hM_card 0, hM_card 1,
      Finset.isCanonicalBiclique_iff_exists_isCanonicalBox.mpr ⟨J, hM_box⟩⟩
  · let Δ : ℕ × ℕ → ℕ := fun p ↦ Δ' (Fin.cons p.1 (Fin.cons p.2 Fin.elim0))
    have hΔ_eq : (fun x : Fin 2 → ℕ ↦ Δ (x 0, x 1)) = Δ' := by
      funext x
      refine congrArg Δ' (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    obtain ⟨A, B, hA_sub, hB_sub, hA_card, hB_card, hAB⟩ := h Δ
    obtain ⟨J, hJ⟩ := Finset.isCanonicalBiclique_iff_exists_isCanonicalBox.mp hAB
    rw [hΔ_eq] at hJ
    refine ⟨Fin.cons A (Fin.cons B Fin.elim0), J, fun i ↦ ?_, fun i ↦ ?_, hJ⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption

/-- Bipartite canonical Ramsey theorem: for every `m : ℕ`, there exists `n ≥ 1` such that
`IsBipartiteErdosRado n m` holds. -/
theorem exists_isBipartiteErdosRado (m : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ IsBipartiteErdosRado n m := by
  obtain ⟨n, hn_pos, hn⟩ := exists_isMultipartiteErdosRado 2 m
  exact ⟨n, hn_pos, isBipartiteErdosRado_iff_isMultipartiteErdosRado_two.mpr hn⟩

/-- Extremal bipartite canonical Ramsey number `bipartiteErdosRado m`, defined as the least `n : ℕ`
such that `IsBipartiteErdosRado n m` holds. -/
noncomputable def bipartiteErdosRado (m : ℕ) : ℕ :=
  sInf {n : ℕ | IsBipartiteErdosRado n m}

/-- Definitional equality for `PaperLib.Nat.bipartiteErdosRado`. -/
lemma bipartiteErdosRado_def (m : ℕ) :
    bipartiteErdosRado m = sInf {n : ℕ | IsBipartiteErdosRado n m} := by rfl

/-- `PaperLib.Nat.bipartiteErdosRado m` is the least element of `{n : ℕ | IsBipartiteErdosRado n
m}`. -/
theorem isLeast_bipartiteErdosRado (m : ℕ) :
    IsLeast {n : ℕ | IsBipartiteErdosRado n m} (bipartiteErdosRado m) := by
  rw [bipartiteErdosRado_def]
  obtain ⟨n, -, hn⟩ := exists_isBipartiteErdosRado m
  exact ⟨Nat.sInf_mem ⟨n, hn⟩, fun _ hk ↦ Nat.sInf_le hk⟩

/-- When `1 ≤ m`, `PaperLib.Nat.bipartiteErdosRado m` is the least positive integer `n ≥ 1`
satisfying `IsBipartiteErdosRado n m`. -/
theorem isLeast_pos_bipartiteErdosRado {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {n : ℕ | 1 ≤ n ∧ IsBipartiteErdosRado n m} (bipartiteErdosRado m) := by
  obtain ⟨hmem, hleast⟩ := isLeast_bipartiteErdosRado m
  have hm_le : m ≤ bipartiteErdosRado m :=
    le_of_isMultipartiteErdosRado (by decide : 1 ≤ 2)
      (isBipartiteErdosRado_iff_isMultipartiteErdosRado_two.mp hmem)
  exact ⟨⟨hm.trans hm_le, hmem⟩, fun _ hn ↦ hleast hn.2⟩

/-- Threshold characterization of `PaperLib.Nat.bipartiteErdosRado`: `bipartiteErdosRado m ≤ n`
holds if and only if `IsBipartiteErdosRado n m`. -/
@[simp, grind =]
theorem bipartiteErdosRado_le_iff {n m : ℕ} :
    bipartiteErdosRado m ≤ n ↔ IsBipartiteErdosRado n m := by
  obtain ⟨hmem, hleast⟩ := isLeast_bipartiteErdosRado m
  exact ⟨fun hle ↦ hmem.mono hle le_rfl, fun hn ↦ hleast hn⟩

/-- Consistency between `PaperLib.Nat.bipartiteErdosRado` and `PaperLib.Nat.multipartiteErdosRado`
at `d = 2` for `1 ≤ m`. -/
theorem bipartiteErdosRado_eq_multipartiteErdosRado_two {m : ℕ} (hm : 1 ≤ m) :
    bipartiteErdosRado m = multipartiteErdosRado 2 m := by
  have h1 := isLeast_pos_bipartiteErdosRado hm
  have h2 := isLeast_pos_multipartiteErdosRado 2 m
  have hset : {n : ℕ | 1 ≤ n ∧ IsBipartiteErdosRado n m} =
      {n : ℕ | 1 ≤ n ∧ IsMultipartiteErdosRado 2 n m} := by
    ext n
    exact and_congr_right' isBipartiteErdosRado_iff_isMultipartiteErdosRado_two
  rw [hset] at h1
  exact h1.unique h2

/-- Degenerate value at `m = 0`: `bipartiteErdosRado 0 = 0`. -/
@[simp]
theorem bipartiteErdosRado_zero : bipartiteErdosRado 0 = 0 := by
  apply Nat.le_zero.mp
  rw [bipartiteErdosRado_le_iff]
  exact fun Δ ↦ ⟨∅, ∅, rfl, rfl, Or.inl fun _ _ _ _ ha ↦ (Finset.notMem_empty _ ha).elim⟩

/-- Exact value at `m = 1`: `bipartiteErdosRado 1 = 1`. -/
@[simp]
theorem bipartiteErdosRado_one : bipartiteErdosRado 1 = 1 := by
  rw [bipartiteErdosRado_eq_multipartiteErdosRado_two le_rfl, multipartiteErdosRado_one_right]

/-- Diagonal obstruction: for `2 ≤ m`, `Fin m × Fin m` admits a coloring with no canonical `m × m`
biclique. -/
theorem not_isBipartiteErdosRado_self {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsBipartiteErdosRado m m := by
  intro h
  let u₀ : Fin m := ⟨0, by omega⟩
  let u₁ : Fin m := ⟨1, by omega⟩
  have hu_ne : u₀ ≠ u₁ := fun heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp only [u₀, u₁] at hval
    omega
  let Δ : Fin m × Fin m → ℕ := fun p ↦
    if p.1 = u₀ ∧ (p.2 = u₀ ∨ p.2 = u₁) then 0
    else if p.1 = u₁ ∧ p.2 = u₀ then 1
    else 2
  obtain ⟨A, B, hA_card, hB_card, hAB⟩ := h Δ
  have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA_card)
  have hB_univ : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hB_card)
  have hu₀A : u₀ ∈ A := hA_univ ▸ Finset.mem_univ u₀
  have hu₁A : u₁ ∈ A := hA_univ ▸ Finset.mem_univ u₁
  have hu₀B : u₀ ∈ B := hB_univ ▸ Finset.mem_univ u₀
  have hu₁B : u₁ ∈ B := hB_univ ▸ Finset.mem_univ u₁
  have h00 : Δ (u₀, u₀) = 0 := by simp [Δ]
  have h01 : Δ (u₀, u₁) = 0 := by simp [Δ]
  have h10 : Δ (u₁, u₀) = 1 := by simp [Δ, hu_ne.symm]
  have h11 : Δ (u₁, u₁) = 2 := by simp [Δ, hu_ne.symm]
  rcases hAB with hmono | hleft | hright | hrain
  · have heq := hmono hu₀A hu₀B hu₁A hu₀B
    omega
  · have heq := (hleft hu₁A hu₀B hu₁A hu₁B).mpr rfl
    omega
  · exact hu_ne ((hright hu₀A hu₀B hu₀A hu₁B).mp (h00.trans h01.symm))
  · exact hu_ne ((hrain hu₀A hu₀B hu₀A hu₁B).mp (h00.trans h01.symm)).2

/-- Strict nontrivial lower bound: for `2 ≤ m`, `m + 1 ≤ bipartiteErdosRado m`. -/
theorem add_one_le_bipartiteErdosRado {m : ℕ} (hm : 2 ≤ m) :
    m + 1 ≤ bipartiteErdosRado m := by
  by_contra! hlt
  have hle : bipartiteErdosRado m ≤ m := by omega
  exact not_isBipartiteErdosRado_self hm (bipartiteErdosRado_le_iff.mp hle)

end BipartiteErdosRado

end PaperLib.Nat

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section BipartiteEdgeBridge

/-- Canonical constructor for an edge of `completeBipartiteGraph U V` joining `Sum.inl u` on the
left to `Sum.inr v` on the right. -/
def bipartiteEdgemk {U V : Type*} (u : U) (v : V) : (completeBipartiteGraph U V).edgeSet :=
  ⟨s(Sum.inl u, Sum.inr v), by simp⟩

/-- Definitional equality for `PaperLib.SimpleGraph.bipartiteEdgemk`. -/
lemma bipartiteEdgemk_def {U V : Type*} (u : U) (v : V) :
    bipartiteEdgemk u v = ⟨s(Sum.inl u, Sum.inr v), by simp⟩ := by rfl

/-- Underlying unordered pair of `PaperLib.SimpleGraph.bipartiteEdgemk u v`. -/
@[simp, grind =]
lemma coe_bipartiteEdgemk {U V : Type*} (u : U) (v : V) :
    (bipartiteEdgemk u v : Sym2 (U ⊕ V)) = s(Sum.inl u, Sum.inr v) := by rfl

/-- Injectivity characterization for `PaperLib.SimpleGraph.bipartiteEdgemk`. -/
@[simp, grind =]
theorem bipartiteEdgemk_inj {U V : Type*} {u₁ u₂ : U} {v₁ v₂ : V} :
    bipartiteEdgemk u₁ v₁ = bipartiteEdgemk u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  simp only [bipartiteEdgemk, Subtype.mk.injEq, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, and_false, or_false]

private def bipartiteEdgeCoords {U V : Type*} :
    ∀ (x y : U ⊕ V), (completeBipartiteGraph U V).Adj x y → U × V
  | Sum.inl u, Sum.inr v, _ => (u, v)
  | Sum.inr v, Sum.inl u, _ => (u, v)
  | Sum.inl _, Sum.inl _, h => (by simp at h : False).elim
  | Sum.inr _, Sum.inr _, h => (by simp at h : False).elim

private lemma bipartiteEdgeCoords_symm {U V : Type*} (x y : U ⊕ V)
    (h : (completeBipartiteGraph U V).Adj x y) :
    bipartiteEdgeCoords x y h = bipartiteEdgeCoords y x h.symm := by
  cases x <;> cases y <;> rfl

/-- Canonical equivalence between vertex pairs `U × V` and the edge set of
`completeBipartiteGraph U V`. -/
def bipartiteEdgeEquiv (U V : Type*) : U × V ≃ (completeBipartiteGraph U V).edgeSet where
  toFun p := bipartiteEdgemk p.1 p.2
  invFun e := e.val.fromRelNdrec (sym := (completeBipartiteGraph U V).symm) e.property
    bipartiteEdgeCoords bipartiteEdgeCoords_symm
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := by
    rintro ⟨z, hz⟩
    induction z using Sym2.inductionOn with
    | _ x y =>
      cases x <;> cases y
      · exfalso; simp at hz
      · exact Subtype.ext rfl
      · exact Subtype.ext Sym2.eq_swap
      · exfalso; simp at hz

/-- Evaluation of `PaperLib.SimpleGraph.bipartiteEdgeEquiv` on a pair `p : U × V`. -/
@[simp, grind =]
lemma bipartiteEdgeEquiv_apply {U V : Type*} (p : U × V) :
    bipartiteEdgeEquiv U V p = bipartiteEdgemk p.1 p.2 := by rfl

/-- Evaluation of `(PaperLib.SimpleGraph.bipartiteEdgeEquiv U V).symm` on `bipartiteEdgemk u v`. -/
@[simp, grind =]
lemma bipartiteEdgeEquiv_symm_bipartiteEdgemk {U V : Type*} (u : U) (v : V) :
    (bipartiteEdgeEquiv U V).symm (bipartiteEdgemk u v) = (u, v) := by rfl

/-- Canonical equivalence between edge labelings of `completeBipartiteGraph U V` in palette `K`
and product colorings `U × V → K`. -/
def bipartiteEdgeLabelingEquiv (U V K : Type*) :
    (completeBipartiteGraph U V).EdgeLabeling K ≃ (U × V → K) :=
  Equiv.arrowCongr (bipartiteEdgeEquiv U V).symm (Equiv.refl K)

/-- Evaluation of `PaperLib.SimpleGraph.bipartiteEdgeLabelingEquiv` on an edge labeling `C` and pair
`p`. -/
@[simp, grind =]
lemma bipartiteEdgeLabelingEquiv_apply {U V K : Type*}
    (C : (completeBipartiteGraph U V).EdgeLabeling K) (p : U × V) :
    bipartiteEdgeLabelingEquiv U V K C p = C (bipartiteEdgemk p.1 p.2) := by rfl

/-- Evaluation of `(PaperLib.SimpleGraph.bipartiteEdgeLabelingEquiv U V K).symm` on `bipartiteEdgemk
u v`. -/
@[simp, grind =]
lemma bipartiteEdgeLabelingEquiv_symm_bipartiteEdgemk {U V K : Type*}
    (Δ : U × V → K) (u : U) (v : V) :
    (bipartiteEdgeLabelingEquiv U V K).symm Δ (bipartiteEdgemk u v) = Δ (u, v) := by
  change Δ ((bipartiteEdgeEquiv U V).symm (bipartiteEdgemk u v)) = Δ (u, v)
  rfl

/-- Every edge labeling `C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling K` on a host of
size satisfying `PaperLib.Nat.IsBipartiteErdosRado n m` admits a canonical `m × m` biclique. -/
theorem exists_isCanonicalBiclique_of_edgeLabeling {n m : ℕ} {K : Type*}
    (h : Nat.IsBipartiteErdosRado n m)
    (C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling K) :
    ∃ A B : Finset (Fin n), A.card = m ∧ B.card = m ∧
      Finset.IsCanonicalBiclique (fun p ↦ C (bipartiteEdgemk p.1 p.2)) A B :=
  h.exists_isCanonicalBiclique (bipartiteEdgeLabelingEquiv (Fin n) (Fin n) K C)

end BipartiteEdgeBridge

end PaperLib.SimpleGraph

namespace PaperLib.Nat

open _root_.Nat

/-- Equivalence between `PaperLib.Nat.IsBipartiteErdosRado n m` on product functions `Fin n × Fin n
→ ℕ` and canonical biclique existence for all edge labelings `C : (completeBipartiteGraph (Fin
n) (Fin n)).EdgeLabeling ℕ`. -/
theorem isBipartiteErdosRado_iff_edgeLabeling {n m : ℕ} :
    IsBipartiteErdosRado n m ↔
      ∀ C : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling ℕ,
        ∃ A B : Finset (Fin n), A.card = m ∧ B.card = m ∧
          Finset.IsCanonicalBiclique
            (fun p ↦ C (SimpleGraph.bipartiteEdgemk p.1 p.2)) A B := by
  rw [isBipartiteErdosRado_iff]
  exact (SimpleGraph.bipartiteEdgeLabelingEquiv (Fin n) (Fin n) ℕ).symm.forall_congr_left

end PaperLib.Nat
