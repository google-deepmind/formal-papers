module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Additive Colorings, Lucky Labelings, and Lucky Choosability

Reusable Layer-3 theory of neighborhood-sum vertex labelings, additive colorings (also known as
*lucky labelings*), the additive chromatic number $\eta(G)$ (or lucky number), and list additive
colorings (lucky choosability) with the lucky choice number $\eta_\ell(G)$ on canonical Mathlib
`SimpleGraph` carriers.

## Main declarations

- **Neighborhood sums**: `SimpleGraph.neighborSum`, `SimpleGraph.neighborSum_def`,
  `SimpleGraph.neighborSum_congr_decidable`, `SimpleGraph.neighborSum_bot`,
  `SimpleGraph.neighborSum_zero`, `SimpleGraph.neighborSum_add`, `SimpleGraph.neighborSum_const`,
  `SimpleGraph.neighborSum_top_add_self`, `SimpleGraph.neighborSum_top_eq_sub`,
  `SimpleGraph.Iso.neighborSum_comp`.
- **Proper neighbor-sum labelings & additive colorings**: `SimpleGraph.IsProperNeighborSum`,
  `SimpleGraph.isProperNeighborSum_def`, `SimpleGraph.isProperNeighborSum_iff`,
  `SimpleGraph.isProperNeighborSum_congr_decidable`, `SimpleGraph.Iso.isProperNeighborSum_iff`,
  `SimpleGraph.isProperNeighborSum_bot`, `SimpleGraph.isProperNeighborSum_top_iff_injective`,
  `SimpleGraph.IsAdditiveColoring`, `SimpleGraph.isAdditiveColoring_def`,
  `SimpleGraph.isAdditiveColoring_iff`, `SimpleGraph.IsAdditiveColoring.one_le`,
  `SimpleGraph.IsAdditiveColoring.pos`, `SimpleGraph.IsAdditiveColoring.isProperNeighborSum`,
  `SimpleGraph.IsAdditiveColoring.neighborSum_ne`, `SimpleGraph.isAdditiveColoring_congr_decidable`,
  `SimpleGraph.Iso.isAdditiveColoring_iff`, `SimpleGraph.isAdditiveColoring_bot_iff`,
  `SimpleGraph.isAdditiveColoring_top_iff`.
- **`k`-additive-colorability & additive chromatic number $\eta(G)$**:
  `SimpleGraph.AdditiveColorable`, `SimpleGraph.additiveColorable_def`,
  `SimpleGraph.additiveColorable_iff`, `SimpleGraph.AdditiveColorable.mono`,
  `SimpleGraph.additiveColorable_of_isEmpty`,
  `SimpleGraph.not_additiveColorable_zero_of_nonempty`, `SimpleGraph.Iso.additiveColorable_iff`,
  `SimpleGraph.additiveColorable_pow_two_card`, `SimpleGraph.additiveColorable_top_iff`,
  `SimpleGraph.additiveColorable_iff_forall_connectedComponent`,
  `SimpleGraph.additiveChromaticNumber`, `SimpleGraph.additiveChromaticNumber_def`,
  `SimpleGraph.additiveChromaticNumber_spec`, `SimpleGraph.additiveChromaticNumber_le`,
  `SimpleGraph.additiveChromaticNumber_le_iff`, `SimpleGraph.le_additiveChromaticNumber_iff`,
  `SimpleGraph.additiveChromaticNumber_eq_zero_iff`, `SimpleGraph.one_le_additiveChromaticNumber`,
  `SimpleGraph.additiveChromaticNumber_eq_sInf_pos`, `SimpleGraph.Iso.additiveChromaticNumber_eq`,
  `SimpleGraph.additiveChromaticNumber_bot_of_nonempty`, `SimpleGraph.additiveChromaticNumber_top`,
  `SimpleGraph.additiveChromaticNumber_top_fin`.
- **List additive colorings & lucky choice number $\eta_\ell(G)$**:
  `SimpleGraph.AdditiveChoosable`, `SimpleGraph.additiveChoosable_def`,
  `SimpleGraph.additiveChoosable_iff`, `SimpleGraph.AdditiveChoosable.additiveColorable`,
  `SimpleGraph.AdditiveChoosable.mono`, `SimpleGraph.additiveChoosable_of_isEmpty`,
  `SimpleGraph.not_additiveChoosable_zero_of_nonempty`, `SimpleGraph.Iso.additiveChoosable_iff`,
  `SimpleGraph.additiveChoosable_card_edgeFinset_add_one`, `SimpleGraph.additiveChoosable_top_iff`,
  `SimpleGraph.luckyChoiceNumber`, `SimpleGraph.luckyChoiceNumber_def`,
  `SimpleGraph.luckyChoiceNumber_spec`, `SimpleGraph.luckyChoiceNumber_le`,
  `SimpleGraph.luckyChoiceNumber_le_iff`, `SimpleGraph.le_luckyChoiceNumber_iff`,
  `SimpleGraph.additiveChromaticNumber_le_luckyChoiceNumber`,
  `SimpleGraph.Iso.luckyChoiceNumber_eq`, `SimpleGraph.luckyChoiceNumber_eq_zero_iff`,
  `SimpleGraph.one_le_luckyChoiceNumber`, `SimpleGraph.luckyChoiceNumber_eq_sInf_pos`,
  `SimpleGraph.luckyChoiceNumber_bot_of_nonempty`, `SimpleGraph.luckyChoiceNumber_top`,
  `SimpleGraph.luckyChoiceNumber_top_fin`.
- **Concrete `[Nontrivial]` witnesses**: positive, negative, and separation witnesses on `Fin 2`
  and `Fin 3`.

## References

* Alex Koutsoutis, Joseph Koutsoutis, *An elementary proof of a tight $Δ+1$ bound for the
  additive chromatic number*, arXiv:2610.30174 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Neighborhood Sums -/

section NeighborhoodSums
variable {V W : Type*}

/-- The sum of a vertex labeling `f : V → M` over the open neighborhood `G.neighborFinset v` of
`v` in `G`. -/
def neighborSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*} [AddCommMonoid M]
    (f : V → M) (v : V) : M :=
  ∑ w ∈ G.neighborFinset v, f w

lemma neighborSum_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) (v : V) :
    G.neighborSum f v = ∑ w ∈ G.neighborFinset v, f w := rfl

/-- `SimpleGraph.neighborSum` is independent of the `DecidableRel G.Adj` instance. -/
theorem neighborSum_congr_decidable (G : SimpleGraph V) [Fintype V] {M : Type*} [AddCommMonoid M]
    (f : V → M) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @neighborSum V G _ d₁ M _ f v = @neighborSum V G _ d₂ M _ f v := by
  cases Subsingleton.elim d₁ d₂; rfl

@[simp] lemma neighborSum_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) (v : V) :
    (⊥ : SimpleGraph V).neighborSum f v = 0 := by
  simp [neighborSum_def]

@[simp] lemma neighborSum_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (v : V) :
    G.neighborSum (0 : V → M) v = 0 := by
  simp [neighborSum_def]

/-- `SimpleGraph.neighborSum` is additive in the vertex labeling. -/
theorem neighborSum_add (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (f g : V → M) (v : V) :
    G.neighborSum (f + g) v = G.neighborSum f v + G.neighborSum g v := by
  simp [neighborSum_def, Finset.sum_add_distrib]

/-- The neighborhood sum of a constant vertex labeling `c` at `v` equals `G.degree v • c`. -/
theorem neighborSum_const (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (c : M) (v : V) :
    G.neighborSum (fun _ ↦ c) v = G.degree v • c := by
  simp [neighborSum_def, G.card_neighborFinset_eq_degree]

/-- In the complete graph `⊤`, adding `f v` to the neighborhood sum at `v` equals the total sum
of `f` over all vertices. -/
theorem neighborSum_top_add_self [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) (v : V) :
    (⊤ : SimpleGraph V).neighborSum f v + f v = ∑ w : V, f w := by
  classical
  have hN : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [neighborSum_def, hN, Finset.sum_erase_add _ _ (Finset.mem_univ v)]

/-- In the complete graph `⊤` with values in an additive commutative group, the neighborhood sum
at `v` equals the total sum of `f` minus `f v`. -/
theorem neighborSum_top_eq_sub [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] {M : Type*}
    [AddCommGroup M] (f : V → M) (v : V) :
    (⊤ : SimpleGraph V).neighborSum f v = (∑ w : V, f w) - f v :=
  eq_sub_of_add_eq (neighborSum_top_add_self f v)

/-- Graph isomorphisms intertwine `SimpleGraph.neighborSum` with pullback of vertex labelings. -/
theorem Iso.neighborSum_comp {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] {M : Type*} [AddCommMonoid M]
    (e : G ≃g H) (f : W → M) (v : V) :
    G.neighborSum (f ∘ e) v = H.neighborSum f (e v) :=
  e.sum_neighborFinset_comp v f

end NeighborhoodSums

/-! ### 2. Proper Neighbor-Sum Labelings and Additive Colorings -/

section AdditiveColoringDefs
variable {V W : Type*}

/-- A vertex labeling `f : V → M` is a *proper neighbor-sum labeling* of `G` if every pair of
adjacent vertices in `G` has distinct neighborhood sums. -/
def IsProperNeighborSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → G.neighborSum f u ≠ G.neighborSum f v

lemma isProperNeighborSum_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) :
    G.IsProperNeighborSum f =
      (∀ ⦃u v : V⦄, G.Adj u v → G.neighborSum f u ≠ G.neighborSum f v) := rfl

@[simp, grind =] lemma isProperNeighborSum_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {M : Type*} [AddCommMonoid M] {f : V → M} :
    G.IsProperNeighborSum f ↔
      ∀ ⦃u v : V⦄, G.Adj u v → G.neighborSum f u ≠ G.neighborSum f v := Iff.rfl

/-- `SimpleGraph.IsProperNeighborSum` is independent of the `DecidableRel G.Adj` instance. -/
theorem isProperNeighborSum_congr_decidable (G : SimpleGraph V) [Fintype V] {M : Type*}
    [AddCommMonoid M] (f : V → M) (d₁ d₂ : DecidableRel G.Adj) :
    @IsProperNeighborSum V G _ d₁ M _ f ↔ @IsProperNeighborSum V G _ d₂ M _ f := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsProperNeighborSum`. -/
theorem Iso.isProperNeighborSum_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V]
    [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] {M : Type*} [AddCommMonoid M]
    (e : G ≃g H) (f : W → M) :
    G.IsProperNeighborSum (f ∘ e) ↔ H.IsProperNeighborSum f := by
  refine ⟨fun hG u v huv ↦ ?_, fun hH u v huv ↦ ?_⟩
  · have h := hG (e.symm.map_adj_iff.mpr huv)
    simpa only [e.neighborSum_comp, e.apply_symm_apply] using h
  · simpa only [e.neighborSum_comp] using hH (e.map_adj_iff.mpr huv)

-- `@[simp]` omitted here since `isProperNeighborSum_iff` + `bot_adj` already simplifies to `True`.
/-- Every vertex labeling is a proper neighbor-sum labeling of the edgeless graph `⊥`. -/
theorem isProperNeighborSum_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) :
    (⊥ : SimpleGraph V).IsProperNeighborSum f :=
  fun _ _ h ↦ False.elim h

/-- For a cancellative additive commutative monoid `M`, a vertex labeling of the complete graph
`⊤` is a proper neighbor-sum labeling if and only if it is injective. -/
theorem isProperNeighborSum_top_iff_injective [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {M : Type*} [AddCancelCommMonoid M] {f : V → M} :
    (⊤ : SimpleGraph V).IsProperNeighborSum f ↔ Function.Injective f := by
  refine ⟨fun h u v huv ↦ by_contra fun hne ↦ h hne ?_, fun hinj u v huv hsum ↦ huv ?_⟩
  · apply add_right_cancel (b := f u)
    rw [neighborSum_top_add_self, huv, neighborSum_top_add_self]
  · apply hinj
    apply add_left_cancel (a := (⊤ : SimpleGraph V).neighborSum f u)
    rw [neighborSum_top_add_self, hsum, neighborSum_top_add_self]

/-- An *additive coloring* (or *lucky labeling*) of `G` is a positive-integer vertex labeling
`f : V → ℕ` (`1 ≤ f v` for every `v`) whose open-neighborhood sums form a proper vertex coloring
of `G`. -/
def IsAdditiveColoring (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  (∀ v, 1 ≤ f v) ∧ G.IsProperNeighborSum f

lemma isAdditiveColoring_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) :
    G.IsAdditiveColoring f = ((∀ v, 1 ≤ f v) ∧ G.IsProperNeighborSum f) := rfl

@[simp, grind =] lemma isAdditiveColoring_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} :
    G.IsAdditiveColoring f ↔ (∀ v, 1 ≤ f v) ∧ G.IsProperNeighborSum f := Iff.rfl

lemma IsAdditiveColoring.one_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsAdditiveColoring f) (v : V) : 1 ≤ f v := hf.1 v

lemma IsAdditiveColoring.pos {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsAdditiveColoring f) (v : V) : 0 < f v := hf.1 v

lemma IsAdditiveColoring.isProperNeighborSum {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsAdditiveColoring f) :
    G.IsProperNeighborSum f := hf.2

lemma IsAdditiveColoring.neighborSum_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsAdditiveColoring f) {u v : V} (huv : G.Adj u v) :
    G.neighborSum f u ≠ G.neighborSum f v := hf.2 huv

/-- `SimpleGraph.IsAdditiveColoring` is independent of the `DecidableRel G.Adj` instance. -/
theorem isAdditiveColoring_congr_decidable (G : SimpleGraph V) [Fintype V] (f : V → ℕ)
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsAdditiveColoring V G _ d₁ f ↔ @IsAdditiveColoring V G _ d₂ f := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isAdditiveColoring_congr_inst (G : SimpleGraph V) (f : V → ℕ)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsAdditiveColoring V G f₁ d₁ f ↔ @IsAdditiveColoring V G f₂ d₂ f := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsAdditiveColoring`. -/
theorem Iso.isAdditiveColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V]
    [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (f : W → ℕ) :
    G.IsAdditiveColoring (f ∘ e) ↔ H.IsAdditiveColoring f := by
  rw [SimpleGraph.isAdditiveColoring_iff, SimpleGraph.isAdditiveColoring_iff,
    e.isProperNeighborSum_iff]
  exact and_congr_left' ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩

/-- On the edgeless graph `⊥`, a vertex labeling `f : V → ℕ` is an additive coloring if and only if
every vertex receives weight at least `1`. -/
theorem isAdditiveColoring_bot_iff [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    {f : V → ℕ} :
    (⊥ : SimpleGraph V).IsAdditiveColoring f ↔ ∀ v, 1 ≤ f v := by
  simp [isAdditiveColoring_iff]

/-- On the complete graph `⊤`, a vertex labeling `f : V → ℕ` is an additive coloring if and only if
every vertex receives weight at least `1` and `f` is injective. -/
theorem isAdditiveColoring_top_iff [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj]
    {f : V → ℕ} :
    (⊤ : SimpleGraph V).IsAdditiveColoring f ↔ (∀ v, 1 ≤ f v) ∧ Function.Injective f := by
  rw [isAdditiveColoring_iff, isProperNeighborSum_top_iff_injective]

end AdditiveColoringDefs

/-! ### 3. `k`-Additive-Colorability and the Additive Chromatic Number $\eta(G)$ -/

section AdditiveChromaticNumber
variable {V W : Type*}

/-- A finite simple graph `G` is *additively `k`-colorable* (or *`k`-lucky-labelable*) if it admits
an additive coloring taking values in `{1, ..., k}` (independent of `Fintype` and `DecidableRel`
instances). -/
def AdditiveColorable (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ f : V → ℕ, G.IsAdditiveColoring f ∧ ∀ v, f v ≤ k

lemma additiveColorable_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.AdditiveColorable k = (let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ f : V → ℕ, G.IsAdditiveColoring f ∧ ∀ v, f v ≤ k) := rfl

/-- Characterization of `SimpleGraph.AdditiveColorable` with respect to any `Fintype V` and
`DecidableRel G.Adj`. -/
theorem additiveColorable_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ} :
    G.AdditiveColorable k ↔ ∃ f : V → ℕ, G.IsAdditiveColoring f ∧ ∀ v, f v ≤ k := by
  rw [additiveColorable_def]
  exact exists_congr fun f ↦ and_congr_left' (isAdditiveColoring_congr_inst G f _ _ _ _)

/-- Monotonicity of `SimpleGraph.AdditiveColorable` in the upper bound `k`. -/
theorem AdditiveColorable.mono {G : SimpleGraph V} [Finite V] {k l : ℕ}
    (hk : G.AdditiveColorable k) (hkl : k ≤ l) : G.AdditiveColorable l := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨f, hf, hle⟩ := additiveColorable_iff.mp hk
  exact additiveColorable_iff.mpr ⟨f, hf, fun v ↦ (hle v).trans hkl⟩

/-- Every simple graph on an empty vertex type is additively `k`-colorable for every `k : ℕ`. -/
theorem additiveColorable_of_isEmpty (G : SimpleGraph V) [Finite V] [IsEmpty V] (k : ℕ) :
    G.AdditiveColorable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  exact additiveColorable_iff.mpr
    ⟨isEmptyElim, ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩, fun v ↦ isEmptyElim v⟩

/-- No simple graph on a nonempty finite vertex type is additively `0`-colorable. -/
theorem not_additiveColorable_zero_of_nonempty (G : SimpleGraph V) [Finite V] [Nonempty V] :
    ¬ G.AdditiveColorable 0 := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  intro h
  obtain ⟨f, hf, hle⟩ := additiveColorable_iff.mp h
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := hf.one_le v; have h0 := hle v; omega

/-- Graph isomorphisms preserve and reflect `SimpleGraph.AdditiveColorable`. -/
theorem Iso.additiveColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) (k : ℕ) : G.AdditiveColorable k ↔ H.AdditiveColorable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [G.additiveColorable_iff, H.additiveColorable_iff]
  refine ⟨fun ⟨f, hf, hle⟩ ↦ ⟨f ∘ e.symm, (e.isAdditiveColoring_iff (f ∘ e.symm)).mp ?_,
    fun w ↦ hle (e.symm w)⟩, fun ⟨f, hf, hle⟩ ↦ ⟨f ∘ e, (e.isAdditiveColoring_iff f).mpr hf,
    fun v ↦ hle (e v)⟩⟩
  convert hf using 1; ext v; simp

private lemma sum_range_two_pow_lt (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_two_pow_ne_of_mem_notMem {s t : Finset ℕ} {m : ℕ}
    (hms : m ∈ s) (hmt : m ∉ t)
    (heq : ∑ i ∈ s.filter (fun x ↦ ¬ m < x), 2 ^ i =
      ∑ i ∈ t.filter (fun x ↦ ¬ m < x), 2 ^ i) : False := by
  have hge : 2 ^ m ≤ ∑ i ∈ s.filter (fun x ↦ ¬ m < x), 2 ^ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hms, not_lt.mpr le_rfl⟩)
  have hsub : t.filter (fun x ↦ ¬ m < x) ⊆ Finset.range m := fun x hx ↦ by
    obtain ⟨hxt, hxm⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_range.mpr (lt_of_le_of_ne (not_lt.mp hxm) fun h ↦ hmt (h ▸ hxt))
  have hlt : ∑ i ∈ t.filter (fun x ↦ ¬ m < x), 2 ^ i < 2 ^ m :=
    (Finset.sum_le_sum_of_subset hsub).trans_lt (sum_range_two_pow_lt m)
  omega

private lemma sum_two_pow_injective {s t : Finset ℕ}
    (h : ∑ i ∈ s, 2 ^ i = ∑ i ∈ t, 2 ^ i) : s = t := by
  by_contra hne
  have hsd : (symmDiff s t).Nonempty := Finset.symmDiff_nonempty.mpr hne
  set m := (symmDiff s t).max' hsd
  have hgt : ∀ x, m < x → (x ∈ s ↔ x ∈ t) := fun x hx ↦ by
    by_contra hiff
    exact absurd (Finset.le_max' _ x (by rw [Finset.mem_symmDiff]; tauto)) (not_le_of_gt hx)
  have hfilter_gt : s.filter (fun x ↦ m < x) = t.filter (fun x ↦ m < x) := by
    ext x; simp only [Finset.mem_filter]; exact and_congr_left (hgt x)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x ↦ m < x),
    ← Finset.sum_filter_add_sum_filter_not t (fun x ↦ m < x), hfilter_gt] at h
  have hle_eq := add_left_cancel h
  rcases Finset.mem_symmDiff.mp (Finset.max'_mem _ hsd) with ⟨hms, hmt⟩ | ⟨hmt, hms⟩
  · exact sum_two_pow_ne_of_mem_notMem hms hmt hle_eq
  · exact sum_two_pow_ne_of_mem_notMem hmt hms hle_eq.symm

/-- Every finite simple graph on `V` is additively `2 ^ Fintype.card V`-colorable, via binary
weights `v ↦ 2 ^ (Fintype.equivFin V v).1`. -/
theorem additiveColorable_pow_two_card (G : SimpleGraph V) [Fintype V] :
    G.AdditiveColorable (2 ^ Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let g : V → ℕ := fun v ↦ (e v).val
  have hginj : Function.Injective g := Fin.val_injective.comp e.injective
  refine additiveColorable_iff.mpr ⟨fun v ↦ 2 ^ g v, ⟨fun _ ↦ Nat.one_le_two_pow, ?_⟩, ?_⟩
  · intro u v huv heq
    rw [neighborSum_def, neighborSum_def,
      ← Finset.sum_image (f := fun i ↦ 2 ^ i) (g := g) (fun _ _ _ _ h ↦ hginj h),
      ← Finset.sum_image (f := fun i ↦ 2 ^ i) (g := g) (fun _ _ _ _ h ↦ hginj h)] at heq
    have himg := sum_two_pow_injective heq
    have hmem : g v ∈ (G.neighborFinset v).image g :=
      himg ▸ Finset.mem_image_of_mem g ((G.mem_neighborFinset u v).mpr huv)
    obtain ⟨w, hw, hgw⟩ := Finset.mem_image.mp hmem
    exact G.loopless.irrefl v ((hginj hgw) ▸ (G.mem_neighborFinset v w).mp hw)
  · intro v
    exact Nat.pow_le_pow_right (by decide) (le_of_lt (e v).isLt)

/-- The complete graph `⊤` on a finite type `V` is additively `k`-colorable if and only if
`Fintype.card V ≤ k`. -/
theorem additiveColorable_top_iff [Fintype V] {k : ℕ} :
    (⊤ : SimpleGraph V).AdditiveColorable k ↔ Fintype.card V ≤ k := by
  classical
  rw [additiveColorable_iff]
  refine ⟨fun ⟨f, hf, hle⟩ ↦ ?_, fun hk ↦ ?_⟩
  · rw [isAdditiveColoring_top_iff] at hf
    let g : V → Fin k := fun v ↦ ⟨f v - 1, by have := hf.1 v; have := hle v; omega⟩
    have hginj : Function.Injective g := fun u v huv ↦ by
      have hsub : f u - 1 = f v - 1 := congrArg Fin.val huv
      have := hf.1 u; have := hf.1 v
      exact hf.2 (by omega)
    simpa using Fintype.card_le_of_injective g hginj
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨fun v ↦ (e v).val + 1, isAdditiveColoring_top_iff.mpr ⟨fun _ ↦ by omega, ?_⟩, ?_⟩
    · intro u v huv; dsimp only at huv; exact e.injective (Fin.ext (by omega))
    · intro v; dsimp only; have := (e v).isLt; omega

private lemma connectedComponent_induce_neighborSum {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {M : Type*} [AddCommMonoid M] (comp : G.ConnectedComponent)
    [Fintype {v : V | G.connectedComponentMk v = comp}]
    (f₁ : V → M) (f₂ : {v : V | G.connectedComponentMk v = comp} → M)
    (hagree : ∀ x, f₂ x = f₁ x.val) (x : {v : V | G.connectedComponentMk v = comp}) :
    (G.induce {v : V | G.connectedComponentMk v = comp}).neighborSum f₂ x =
      G.neighborSum f₁ x.val := by
  have hmapN : G.neighborFinset x.val =
      ((G.induce {v : V | G.connectedComponentMk v = comp}).neighborFinset x).map
        (Function.Embedding.subtype _) := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun hadj ↦ ⟨u, (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans x.property,
      hadj,
      rfl⟩, fun ⟨_, _, hadj, hu⟩ ↦ hu ▸ hadj⟩
  rw [neighborSum_def, neighborSum_def, hmapN, Finset.sum_map]
  exact Finset.sum_congr rfl fun y _ ↦ hagree y

/-- A finite simple graph is additively `k`-colorable if and only if each of its connected
components is additively `k`-colorable. -/
theorem additiveColorable_iff_forall_connectedComponent (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.AdditiveColorable k ↔
      ∀ c : G.ConnectedComponent,
        (G.induce {v : V | G.connectedComponentMk v = c}).AdditiveColorable k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG comp ↦ ?_, fun hcomps ↦ ?_⟩
  · obtain ⟨f, hf, hle⟩ := additiveColorable_iff.mp hG
    refine additiveColorable_iff.mpr ⟨fun x ↦ f x.val, ⟨fun x ↦ hf.one_le x.val, ?_⟩,
      fun x ↦ hle x.val⟩
    intro x y hxy
    rw [connectedComponent_induce_neighborSum comp f (fun z ↦ f z.val) (fun _ ↦ rfl) x,
      connectedComponent_induce_neighborSum comp f (fun z ↦ f z.val) (fun _ ↦ rfl) y]
    exact hf.neighborSum_ne hxy
  · choose f hf hle using fun comp ↦ additiveColorable_iff.mp (hcomps comp)
    have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) (v : V)
        (hv : G.connectedComponentMk v = c₁), f c₁ ⟨v, hv⟩ = f c₂ ⟨v, hv.trans hc⟩ := by
      rintro c _ rfl _ _; rfl
    refine additiveColorable_iff.mpr ⟨fun v ↦ f (G.connectedComponentMk v) ⟨v, rfl⟩,
      ⟨fun v ↦ (hf (G.connectedComponentMk v)).one_le ⟨v, rfl⟩, ?_⟩,
      fun v ↦ hle (G.connectedComponentMk v) ⟨v, rfl⟩⟩
    intro u v huv
    set comp := G.connectedComponentMk u
    have hvcomp : G.connectedComponentMk v = comp :=
      ConnectedComponent.sound (Adj.reachable huv.symm)
    have hagree : ∀ x : {w : V | G.connectedComponentMk w = comp},
        f comp x = f (G.connectedComponentMk x.val) ⟨x.val, rfl⟩ :=
      fun ⟨w, hw⟩ ↦ (hcast hw w rfl).symm
    rw [← connectedComponent_induce_neighborSum comp
        (fun w ↦ f (G.connectedComponentMk w) ⟨w, rfl⟩) (f comp) hagree ⟨u, rfl⟩,
      ← connectedComponent_induce_neighborSum comp
        (fun w ↦ f (G.connectedComponentMk w) ⟨w, rfl⟩) (f comp) hagree ⟨v, hvcomp⟩]
    exact (hf comp).neighborSum_ne (u := ⟨u, rfl⟩) (v := ⟨v, hvcomp⟩) huv

/-- The *additive chromatic number* (or *lucky number*) $\eta(G)$ of a finite simple graph `G`:
the smallest natural number `k` for which `G` is additively `k`-colorable. By convention,
$\eta(G) = 0$ when `V` is empty and $\eta(G) \ge 1$ when `V` is nonempty. -/
noncomputable def additiveChromaticNumber (G : SimpleGraph V) [Finite V] : ℕ :=
  sInf {k : ℕ | G.AdditiveColorable k}

lemma additiveChromaticNumber_def (G : SimpleGraph V) [Finite V] :
    G.additiveChromaticNumber = sInf {k : ℕ | G.AdditiveColorable k} := rfl

/-- Every finite simple graph `G` is additively `G.additiveChromaticNumber`-colorable. -/
theorem additiveChromaticNumber_spec (G : SimpleGraph V) [Finite V] :
    G.AdditiveColorable G.additiveChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k : ℕ | G.AdditiveColorable k})
    ⟨2 ^ Fintype.card V, G.additiveColorable_pow_two_card⟩

/-- If `G` is additively `k`-colorable, then `G.additiveChromaticNumber ≤ k`. -/
theorem additiveChromaticNumber_le {G : SimpleGraph V} [Finite V] {k : ℕ}
    (hk : G.AdditiveColorable k) : G.additiveChromaticNumber ≤ k :=
  Nat.sInf_le hk

/-- `G.additiveChromaticNumber ≤ k` if and only if `G` is additively `k`-colorable. -/
theorem additiveChromaticNumber_le_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    G.additiveChromaticNumber ≤ k ↔ G.AdditiveColorable k :=
  ⟨fun h ↦ G.additiveChromaticNumber_spec.mono h, additiveChromaticNumber_le⟩

/-- `k ≤ G.additiveChromaticNumber` if and only if `G` is not additively `l`-colorable for any
`l < k`. -/
theorem le_additiveChromaticNumber_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    k ≤ G.additiveChromaticNumber ↔ ∀ l < k, ¬ G.AdditiveColorable l :=
  ⟨fun hk _ hlt hl ↦ absurd (additiveChromaticNumber_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt G.additiveChromaticNumber_spec⟩

/-- The additive chromatic number of a finite simple graph vanishes if and only if its vertex type
is empty. -/
theorem additiveChromaticNumber_eq_zero_iff (G : SimpleGraph V) [Finite V] :
    G.additiveChromaticNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero
    (additiveChromaticNumber_le (G.additiveColorable_of_isEmpty 0))⟩
  by_contra hne
  have _ : Nonempty V := not_isEmpty_iff.mp hne
  exact G.not_additiveColorable_zero_of_nonempty (h0 ▸ G.additiveChromaticNumber_spec)

/-- Every finite simple graph on a nonempty vertex type has additive chromatic number at least
`1`. -/
theorem one_le_additiveChromaticNumber (G : SimpleGraph V) [Finite V] [Nonempty V] :
    1 ≤ G.additiveChromaticNumber :=
  Nat.pos_of_ne_zero (mt G.additiveChromaticNumber_eq_zero_iff.mp (not_isEmpty_of_nonempty V))

/-- On a nonempty finite vertex type, `G.additiveChromaticNumber` coincides with the infimum over
positive integers `k > 0` for which `G` is additively `k`-colorable. -/
theorem additiveChromaticNumber_eq_sInf_pos (G : SimpleGraph V) [Finite V] [Nonempty V] :
    G.additiveChromaticNumber = sInf {k : ℕ | 0 < k ∧ G.AdditiveColorable k} := by
  rw [additiveChromaticNumber_def]; congr 1; ext k
  exact ⟨fun hk ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦
    G.not_additiveColorable_zero_of_nonempty (h0 ▸ hk), hk⟩, fun hk ↦ hk.2⟩

/-- Graph isomorphisms preserve `SimpleGraph.additiveChromaticNumber`. -/
theorem Iso.additiveChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    [Finite W] (e : G ≃g H) : G.additiveChromaticNumber = H.additiveChromaticNumber := by
  simp only [additiveChromaticNumber_def]; congr 1; ext k; exact e.additiveColorable_iff k

/-- The edgeless graph `⊥` on any nonempty finite vertex type has additive chromatic number `1`. -/
theorem additiveChromaticNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).additiveChromaticNumber = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  refine le_antisymm (additiveChromaticNumber_le ?_) (one_le_additiveChromaticNumber ⊥)
  exact additiveColorable_iff.mpr
    ⟨fun _ ↦ 1, isAdditiveColoring_bot_iff.mpr fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- The complete graph `⊤` on a finite type `V` has additive chromatic number `Fintype.card V`. -/
theorem additiveChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).additiveChromaticNumber = Fintype.card V :=
  le_antisymm
    (additiveChromaticNumber_le (additiveColorable_top_iff.mpr le_rfl))
    (additiveColorable_top_iff.mp (⊤ : SimpleGraph V).additiveChromaticNumber_spec)

/-- The complete graph $K_n$ on `Fin n` has additive chromatic number `n`. -/
theorem additiveChromaticNumber_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).additiveChromaticNumber = n := by
  simpa using additiveChromaticNumber_top (V := Fin n)

end AdditiveChromaticNumber

/-! ### 4. List Additive Colorings and the Lucky Choice Number $\eta_\ell(G)$ -/

section LuckyChoosability
variable {V W : Type*}

/-- A finite simple graph `G` is *additively `k`-choosable* (or *`k`-lucky-choosable*) if for every
assignment `L : V → Finset ℕ` of `k`-element lists of positive integers, there exists an additive
coloring `f` of `G` with `f v ∈ L v` for all `v` (independent of `Fintype` and `DecidableRel`
instances). -/
def AdditiveChoosable (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → (∀ v, ∀ c ∈ L v, 1 ≤ c) →
    ∃ f : V → ℕ, G.IsAdditiveColoring f ∧ ∀ v, f v ∈ L v

lemma additiveChoosable_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.AdditiveChoosable k = (let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → (∀ v, ∀ c ∈ L v, 1 ≤ c) →
        ∃ f : V → ℕ, G.IsAdditiveColoring f ∧ ∀ v, f v ∈ L v) := rfl

/-- Characterization of `SimpleGraph.AdditiveChoosable` with respect to any `Fintype V` and
`DecidableRel G.Adj`. -/
theorem additiveChoosable_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ} :
    G.AdditiveChoosable k ↔
      ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → (∀ v, ∀ c ∈ L v, 1 ≤ c) →
        ∃ f : V → ℕ, G.IsAdditiveColoring f ∧ ∀ v, f v ∈ L v := by
  rw [additiveChoosable_def]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun f ↦ and_congr_left' (isAdditiveColoring_congr_inst G f _ _ _ _)

/-- Every additively `k`-choosable finite simple graph is additively `k`-colorable. -/
theorem AdditiveChoosable.additiveColorable {G : SimpleGraph V} [Finite V] {k : ℕ}
    (hk : G.AdditiveChoosable k) : G.AdditiveColorable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨f, hf, hmem⟩ := (additiveChoosable_iff.mp hk) (fun _ ↦ Finset.Icc 1 k)
    (fun _ ↦ by simp) (fun _ c hc ↦ (Finset.mem_Icc.mp hc).1)
  exact additiveColorable_iff.mpr ⟨f, hf, fun v ↦ (Finset.mem_Icc.mp (hmem v)).2⟩

/-- Monotonicity of `SimpleGraph.AdditiveChoosable` in the list size `k`. -/
theorem AdditiveChoosable.mono {G : SimpleGraph V} [Finite V] {k l : ℕ}
    (hk : G.AdditiveChoosable k) (hkl : k ≤ l) : G.AdditiveChoosable l := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [additiveChoosable_iff] at hk ⊢
  intro L hcard hpos
  have hex : ∀ v, ∃ s ⊆ L v, s.card = k := fun v ↦ Finset.exists_subset_card_eq (hcard v ▸ hkl)
  choose L' hsub hcard' using hex
  obtain ⟨f, hf, hmem⟩ := hk L' hcard' (fun v c hc ↦ hpos v c (hsub v hc))
  exact ⟨f, hf, fun v ↦ hsub v (hmem v)⟩

/-- Every simple graph on an empty vertex type is additively `k`-choosable for every `k : ℕ`. -/
theorem additiveChoosable_of_isEmpty (G : SimpleGraph V) [Finite V] [IsEmpty V] (k : ℕ) :
    G.AdditiveChoosable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  exact additiveChoosable_iff.mpr fun _ _ _ ↦
    ⟨isEmptyElim, ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩, fun v ↦ isEmptyElim v⟩

/-- No simple graph on a nonempty finite vertex type is additively `0`-choosable. -/
theorem not_additiveChoosable_zero_of_nonempty (G : SimpleGraph V) [Finite V] [Nonempty V] :
    ¬ G.AdditiveChoosable 0 :=
  fun h ↦ G.not_additiveColorable_zero_of_nonempty h.additiveColorable

/-- Graph isomorphisms preserve and reflect `SimpleGraph.AdditiveChoosable`. -/
theorem Iso.additiveChoosable_iff {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) (k : ℕ) : G.AdditiveChoosable k ↔ H.AdditiveChoosable k := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [G.additiveChoosable_iff, H.additiveChoosable_iff]
  refine ⟨fun hG L hcard hpos ↦ ?_, fun hH L hcard hpos ↦ ?_⟩
  · obtain ⟨f, hf, hmem⟩ := hG (L ∘ e) (fun v ↦ hcard (e v)) (fun v ↦ hpos (e v))
    refine ⟨f ∘ e.symm, (e.isAdditiveColoring_iff (f ∘ e.symm)).mp ?_,
      fun w ↦ by simpa using hmem (e.symm w)⟩
    convert hf using 1; ext v; simp
  · obtain ⟨f, hf, hmem⟩ := hH (L ∘ e.symm) (fun w ↦ hcard (e.symm w))
      (fun w ↦ hpos (e.symm w))
    exact ⟨f ∘ e, (e.isAdditiveColoring_iff f).mpr hf, fun v ↦ by simpa using hmem (e v)⟩

private lemma neighborSum_eq_iff_sdiff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (f : V → ℕ) (u v : V) :
    G.neighborSum f u = G.neighborSum f v ↔
      ∑ w ∈ G.neighborFinset u \ G.neighborFinset v, f w =
        ∑ w ∈ G.neighborFinset v \ G.neighborFinset u, f w := by
  have hu : G.neighborSum f u =
      ∑ w ∈ G.neighborFinset u \ G.neighborFinset v, f w +
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, f w := by
    rw [neighborSum_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hv : G.neighborSum f v =
      ∑ w ∈ G.neighborFinset v \ G.neighborFinset u, f w +
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, f w := by
    rw [neighborSum_def, Finset.inter_comm (G.neighborFinset u),
      ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hu, hv]; exact add_left_inj _

private lemma neighborSum_eq_congr_of_eqOn_symmDiff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {f₁ f₂ : V → ℕ} {u v : V}
    (hagree : ∀ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), f₁ w = f₂ w) :
    G.neighborSum f₁ u = G.neighborSum f₁ v ↔ G.neighborSum f₂ u = G.neighborSum f₂ v := by
  rw [neighborSum_eq_iff_sdiff, neighborSum_eq_iff_sdiff]
  have h1 : ∑ w ∈ G.neighborFinset u \ G.neighborFinset v, f₁ w =
      ∑ w ∈ G.neighborFinset u \ G.neighborFinset v, f₂ w :=
    Finset.sum_congr rfl fun w hw ↦
      hagree w (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hw)))
  have h2 : ∑ w ∈ G.neighborFinset v \ G.neighborFinset u, f₁ w =
      ∑ w ∈ G.neighborFinset v \ G.neighborFinset u, f₂ w :=
    Finset.sum_congr rfl fun w hw ↦
      hagree w (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hw)))
  rw [h1, h2]

private lemma sum_update_unique_of_mem_notMem [DecidableEq V] {A B : Finset V} (f : V → ℕ)
    {x : V} (hxA : x ∈ A) (hxB : x ∉ B) {c₁ c₂ : ℕ}
    (h₁ : ∑ w ∈ A, Function.update f x c₁ w = ∑ w ∈ B, Function.update f x c₁ w)
    (h₂ : ∑ w ∈ A, Function.update f x c₂ w = ∑ w ∈ B, Function.update f x c₂ w) :
    c₁ = c₂ := by
  have hB : ∀ c : ℕ, ∑ w ∈ B, Function.update f x c w = ∑ w ∈ B, f w := fun c ↦
    Finset.sum_congr rfl fun w hw ↦
      Function.update_of_ne (fun (hwx : w = x) ↦ hxB (hwx ▸ hw)) c f
  have hA : ∀ c : ℕ, ∑ w ∈ A, Function.update f x c w = c + ∑ w ∈ A.erase x, f w := fun c ↦ by
    rw [← Finset.add_sum_erase _ _ hxA, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.ne_of_mem_erase hw) c f
  rw [hA, hB] at h₁ h₂
  omega

private lemma update_neighborSum_eq_unique {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (f : V → ℕ) {u v x : V}
    (hx : x ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v)) {c₁ c₂ : ℕ}
    (h₁ : G.neighborSum (Function.update f x c₁) u = G.neighborSum (Function.update f x c₁) v)
    (h₂ : G.neighborSum (Function.update f x c₂) u = G.neighborSum (Function.update f x c₂) v) :
    c₁ = c₂ := by
  rw [neighborSum_eq_iff_sdiff] at h₁ h₂
  rcases Finset.mem_symmDiff.mp hx with ⟨hxu, hxv⟩ | ⟨hxv, hxu⟩
  · exact sum_update_unique_of_mem_notMem f (Finset.mem_sdiff.mpr ⟨hxu, hxv⟩)
      (fun h ↦ hxv (Finset.mem_sdiff.mp h).1) h₁ h₂
  · exact sum_update_unique_of_mem_notMem f (Finset.mem_sdiff.mpr ⟨hxv, hxu⟩)
      (fun h ↦ hxu (Finset.mem_sdiff.mp h).1) h₁.symm h₂.symm

/-- Every finite simple graph `G` is additively `(#G.edgeFinset + 1)`-choosable. Ordering the
vertices `v₀, ..., v_{n-1}` and assigning each edge `{u, v}` to the last vertex in the symmetric
difference `N(u) ∆ N(v)`, every edge forbids at most one color for that vertex. -/
theorem additiveChoosable_card_edgeFinset_add_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    G.AdditiveChoosable (#G.edgeFinset + 1) := by
  classical
  rw [additiveChoosable_iff]
  intro L hcard hpos
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let maxIdx : V → V → ℕ := fun u v ↦
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).sup (fun w ↦ (e w).val)
  let edgeMaxIdx : Sym2 V → ℕ :=
    Sym2.lift ⟨maxIdx, fun u v ↦ by simp only [maxIdx, symmDiff_comm]⟩
  have hsd_ne : ∀ {u v : V}, G.Adj u v →
      (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty := fun {u v} huv ↦
    ⟨v, Finset.mem_symmDiff.mpr (Or.inl ⟨(G.mem_neighborFinset u v).mpr huv,
      fun hvv ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hvv)⟩)⟩
  have hstep : ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ f : V → ℕ, (∀ v, (e v).val < k → f v ∈ L v) ∧
        (∀ u v, G.Adj u v → maxIdx u v < k → G.neighborSum f u ≠ G.neighborSum f v) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ _ _ h ↦ by omega⟩
    | succ k ih =>
      obtain ⟨f, hmem, hsep⟩ := ih (Nat.le_of_succ_le hk)
      let x : V := e.symm ⟨k, hk⟩
      have hex : (e x).val = k := by simp [x]
      let eqOnEdge : (V → ℕ) → Sym2 V → Prop := fun g ↦
        Sym2.lift ⟨fun u v ↦ G.neighborSum g u = G.neighborSum g v, fun _ _ ↦ propext eq_comm⟩
      let E_k : Finset (Sym2 V) := G.edgeFinset.filter (fun ed ↦ edgeMaxIdx ed = k)
      let bad : Finset ℕ := E_k.biUnion fun ed ↦ (L x).filter fun c ↦
        eqOnEdge (Function.update f x c) ed
      have hbad_each : ∀ ed ∈ E_k,
          ((L x).filter fun c ↦ eqOnEdge (Function.update f x c) ed).card ≤ 1 := by
        intro ed hed
        obtain ⟨hedge, hmax⟩ := Finset.mem_filter.mp hed
        induction ed using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp hedge
          have hmax_uv : maxIdx u v = k := hmax
          obtain ⟨w, hw, hwk⟩ := Finset.exists_mem_eq_sup _ (hsd_ne huv) (fun w ↦ (e w).val)
          change maxIdx u v = (e w).val at hwk
          have hwx : w = x := e.injective (Fin.ext (by rw [← hwk, hmax_uv, hex]))
          refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦
            update_neighborSum_eq_unique f (hwx ▸ hw) (Finset.mem_filter.mp hc₁).2
              (Finset.mem_filter.mp hc₂).2
      have hbad_lt : bad.card < (L x).card := by
        calc
          bad.card ≤ ∑ ed ∈ E_k, ((L x).filter fun c ↦ eqOnEdge (Function.update f x c) ed).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _ed ∈ E_k, 1 := Finset.sum_le_sum hbad_each
          _ = E_k.card := by simp
          _ ≤ G.edgeFinset.card := Finset.card_filter_le _ _
          _ < G.edgeFinset.card + 1 := Nat.lt_succ_self _
          _ = (L x).card := (hcard x).symm
      obtain ⟨c, hcL, hcbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      refine ⟨Function.update f x c, fun v hv ↦ ?_, fun u v huv hmax ↦ ?_⟩
      · by_cases hvx : v = x
        · subst hvx; simpa using hcL
        · have hvlt : (e v).val < k := by
            have hne : (e v).val ≠ k := fun h ↦ hvx (e.injective (Fin.ext (h.trans hex.symm)))
            omega
          rw [Function.update_of_ne hvx]; exact hmem v hvlt
      · by_cases hmk : maxIdx u v = k
        · intro heq
          have hed : s(u, v) ∈ E_k := Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, hmk⟩
          exact hcbad (Finset.mem_biUnion.mpr ⟨s(u, v), hed, Finset.mem_filter.mpr ⟨hcL, heq⟩⟩)
        · have hmlt : maxIdx u v < k := by omega
          have hagree : ∀ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
              Function.update f x c w = f w := fun w hw ↦ by
            have hle : (e w).val ≤ maxIdx u v := Finset.le_sup (f := fun w ↦ (e w).val) hw
            exact Function.update_of_ne (fun (hwx : w = x) ↦ by subst hwx; omega) c f
          rw [ne_eq, neighborSum_eq_congr_of_eqOn_symmDiff hagree]
          exact hsep u v huv hmlt
  obtain ⟨f, hmem, hsep⟩ := hstep (Fintype.card V) le_rfl
  refine ⟨f, ⟨fun v ↦ hpos v (f v) (hmem v (e v).isLt), fun u v huv ↦ hsep u v huv ?_⟩,
    fun v ↦ hmem v (e v).isLt⟩
  obtain ⟨w, _, hwm⟩ := Finset.exists_mem_eq_sup _ (hsd_ne huv) (fun w ↦ (e w).val)
  change maxIdx u v = (e w).val at hwm
  rw [hwm]; exact (e w).isLt

/-- The complete graph `⊤` on a finite type `V` is additively `k`-choosable if and only if
`Fintype.card V ≤ k`. -/
theorem additiveChoosable_top_iff [Fintype V] {k : ℕ} :
    (⊤ : SimpleGraph V).AdditiveChoosable k ↔ Fintype.card V ≤ k := by
  classical
  refine ⟨fun h ↦ additiveColorable_top_iff.mp h.additiveColorable, fun hk ↦ ?_⟩
  rw [additiveChoosable_iff]
  intro L hcard hpos
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hstep : ∀ m : ℕ, m ≤ Fintype.card V →
      ∃ f : V → ℕ, (∀ v, (e v).val < m → f v ∈ L v) ∧
        (∀ u v, (e u).val < m → (e v).val < m → f u = f v → u = v) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ _ h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨f, hmem, hinj⟩ := ih (Nat.le_of_succ_le hm)
      let x : V := e.symm ⟨m, hm⟩
      have hex : (e x).val = m := by simp [x]
      let prev : Finset V := Finset.univ.filter fun v ↦ (e v).val < m
      have hprev_card : prev.card = m := by
        have hfin : prev.card = (Finset.range m).card := by
          refine Finset.card_nbij (fun v ↦ (e v).val) (fun v hv ↦ ?_)
            (fun _ _ _ _ h ↦ e.injective (Fin.ext h)) (fun j hj ↦ ?_)
          · exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          · have hjm : j < m := Finset.mem_range.mp hj
            exact ⟨e.symm ⟨j, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjm⟩, by simp⟩
        simpa using hfin
      have hlt : (prev.image f).card < (L x).card := by
        calc
          (prev.image f).card ≤ prev.card := Finset.card_image_le
          _ = m := hprev_card
          _ < Fintype.card V := hm
          _ ≤ k := hk
          _ = (L x).card := (hcard x).symm
      obtain ⟨c, hcL, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlt_of_ne : ∀ {v : V}, (e v).val < m + 1 → v ≠ x → (e v).val < m := fun {v} hv hvx ↦ by
        have hne : (e v).val ≠ m := fun h ↦ hvx (e.injective (Fin.ext (h.trans hex.symm)))
        omega
      refine ⟨Function.update f x c, fun v hv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
      · by_cases hvx : v = x
        · subst hvx; simpa using hcL
        · rw [Function.update_of_ne hvx]; exact hmem v (hlt_of_ne hv hvx)
      · by_cases hux : u = x <;> by_cases hvx : v = x
        · exact hux.trans hvx.symm
        · subst hux; rw [Function.update_self, Function.update_of_ne hvx] at huv
          exact absurd (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt_of_ne hv hvx⟩, huv.symm⟩) hcnot
        · subst hvx; rw [Function.update_self, Function.update_of_ne hux] at huv
          exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt_of_ne hu hux⟩, huv⟩) hcnot
        · rw [Function.update_of_ne hux, Function.update_of_ne hvx] at huv
          exact hinj u v (hlt_of_ne hu hux) (hlt_of_ne hv hvx) huv
  obtain ⟨f, hmem, hinj⟩ := hstep (Fintype.card V) le_rfl
  exact ⟨f, isAdditiveColoring_top_iff.mpr
    ⟨fun v ↦ hpos v (f v) (hmem v (e v).isLt),
      fun u v huv ↦ hinj u v (e u).isLt (e v).isLt huv⟩,
    fun v ↦ hmem v (e v).isLt⟩

/-- The *lucky choice number* (or *list additive chromatic number*) $\eta_\ell(G)$ of a finite
simple graph `G`: the smallest natural number `k` for which `G` is additively `k`-choosable. By
convention, $\eta_\ell(G) = 0$ when `V` is empty and $\eta_\ell(G) \ge 1$ when `V` is nonempty. -/
noncomputable def luckyChoiceNumber (G : SimpleGraph V) [Finite V] : ℕ :=
  sInf {k : ℕ | G.AdditiveChoosable k}

lemma luckyChoiceNumber_def (G : SimpleGraph V) [Finite V] :
    G.luckyChoiceNumber = sInf {k : ℕ | G.AdditiveChoosable k} := rfl

/-- Every finite simple graph `G` is additively `G.luckyChoiceNumber`-choosable. -/
theorem luckyChoiceNumber_spec (G : SimpleGraph V) [Finite V] :
    G.AdditiveChoosable G.luckyChoiceNumber := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  exact Nat.sInf_mem (s := {k : ℕ | G.AdditiveChoosable k})
    ⟨#G.edgeFinset + 1, G.additiveChoosable_card_edgeFinset_add_one⟩

/-- If `G` is additively `k`-choosable, then `G.luckyChoiceNumber ≤ k`. -/
theorem luckyChoiceNumber_le {G : SimpleGraph V} [Finite V] {k : ℕ}
    (hk : G.AdditiveChoosable k) : G.luckyChoiceNumber ≤ k :=
  Nat.sInf_le hk

/-- `G.luckyChoiceNumber ≤ k` if and only if `G` is additively `k`-choosable. -/
theorem luckyChoiceNumber_le_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    G.luckyChoiceNumber ≤ k ↔ G.AdditiveChoosable k :=
  ⟨fun h ↦ G.luckyChoiceNumber_spec.mono h, luckyChoiceNumber_le⟩

/-- `k ≤ G.luckyChoiceNumber` if and only if `G` is not additively `l`-choosable for any
`l < k`. -/
theorem le_luckyChoiceNumber_iff {G : SimpleGraph V} [Finite V] {k : ℕ} :
    k ≤ G.luckyChoiceNumber ↔ ∀ l < k, ¬ G.AdditiveChoosable l :=
  ⟨fun hk _ hlt hl ↦ absurd (luckyChoiceNumber_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt G.luckyChoiceNumber_spec⟩

/-- The additive chromatic number never exceeds the lucky choice number:
$\eta(G) \le \eta_\ell(G)$. -/
theorem additiveChromaticNumber_le_luckyChoiceNumber (G : SimpleGraph V) [Finite V] :
    G.additiveChromaticNumber ≤ G.luckyChoiceNumber :=
  additiveChromaticNumber_le G.luckyChoiceNumber_spec.additiveColorable

/-- Graph isomorphisms preserve `SimpleGraph.luckyChoiceNumber`. -/
theorem Iso.luckyChoiceNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} [Finite V]
    [Finite W] (e : G ≃g H) : G.luckyChoiceNumber = H.luckyChoiceNumber := by
  simp only [luckyChoiceNumber_def]; congr 1; ext k; exact e.additiveChoosable_iff k

/-- The lucky choice number of a finite simple graph vanishes if and only if its vertex type is
empty. -/
theorem luckyChoiceNumber_eq_zero_iff (G : SimpleGraph V) [Finite V] :
    G.luckyChoiceNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero
    (luckyChoiceNumber_le (G.additiveChoosable_of_isEmpty 0))⟩
  by_contra hne
  have _ : Nonempty V := not_isEmpty_iff.mp hne
  exact G.not_additiveChoosable_zero_of_nonempty (h0 ▸ G.luckyChoiceNumber_spec)

/-- Every finite simple graph on a nonempty vertex type has lucky choice number at least `1`. -/
theorem one_le_luckyChoiceNumber (G : SimpleGraph V) [Finite V] [Nonempty V] :
    1 ≤ G.luckyChoiceNumber :=
  Nat.pos_of_ne_zero (mt G.luckyChoiceNumber_eq_zero_iff.mp (not_isEmpty_of_nonempty V))

/-- On a nonempty finite vertex type, `G.luckyChoiceNumber` coincides with the infimum over
positive integers `k > 0` for which `G` is additively `k`-choosable. -/
theorem luckyChoiceNumber_eq_sInf_pos (G : SimpleGraph V) [Finite V] [Nonempty V] :
    G.luckyChoiceNumber = sInf {k : ℕ | 0 < k ∧ G.AdditiveChoosable k} := by
  rw [luckyChoiceNumber_def]; congr 1; ext k
  exact ⟨fun hk ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦
    G.not_additiveChoosable_zero_of_nonempty (h0 ▸ hk), hk⟩, fun hk ↦ hk.2⟩

/-- The edgeless graph `⊥` on any nonempty finite vertex type has lucky choice number `1`. -/
theorem luckyChoiceNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).luckyChoiceNumber = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  refine le_antisymm (luckyChoiceNumber_le ?_) (one_le_luckyChoiceNumber ⊥)
  rw [additiveChoosable_iff]
  intro L hcard hpos
  have hne : ∀ v, (L v).Nonempty := fun v ↦ Finset.card_pos.mp (by rw [hcard v]; omega)
  choose f hf using hne
  exact ⟨f, isAdditiveColoring_bot_iff.mpr fun v ↦ hpos v (f v) (hf v), hf⟩

/-- The complete graph `⊤` on a finite type `V` has lucky choice number `Fintype.card V`. -/
theorem luckyChoiceNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).luckyChoiceNumber = Fintype.card V :=
  le_antisymm
    (luckyChoiceNumber_le (additiveChoosable_top_iff.mpr le_rfl))
    (additiveChoosable_top_iff.mp (⊤ : SimpleGraph V).luckyChoiceNumber_spec)

/-- The complete graph $K_n$ on `Fin n` has lucky choice number `n`. -/
theorem luckyChoiceNumber_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).luckyChoiceNumber = n := by
  simpa using luckyChoiceNumber_top (V := Fin n)

end LuckyChoosability

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: `![1, 2]` is an additive coloring of $K_2$. -/
theorem isAdditiveColoring_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsAdditiveColoring ![1, 2] := by
  rw [isAdditiveColoring_top_iff]
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness on `Fin 2`: the constant labeling `![1, 1]` fails `IsProperNeighborSum`
on $K_2$. -/
theorem not_isProperNeighborSum_top_fin_two_const :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsProperNeighborSum ![1, 1] := by
  rw [isProperNeighborSum_top_iff_injective]
  intro hinj
  exact absurd (hinj (a₁ := (0 : Fin 2)) (a₂ := 1) rfl) (by decide)

/-- Separation witness on `Fin 2`: `![0, 1]` is a proper neighbor-sum labeling of $K_2$ that
fails `IsAdditiveColoring` because vertex `0` receives weight `0`. -/
theorem isProperNeighborSum_and_not_isAdditiveColoring_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsProperNeighborSum ![0, 1] ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsAdditiveColoring ![0, 1] := by
  refine ⟨isProperNeighborSum_top_iff_injective.mpr fun i j hij ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · exact absurd (h.one_le 0) (by decide)

/-- Negative witness on `Fin 2`: $K_2$ is not additively `1`-colorable. -/
theorem not_additiveColorable_top_fin_two_one :
    ¬ (⊤ : SimpleGraph (Fin 2)).AdditiveColorable 1 := by
  rw [additiveColorable_top_iff]; decide

/-- Exact value witness on `Fin 2`: $K_2$ has additive chromatic number `2`. -/
theorem additiveChromaticNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).additiveChromaticNumber = 2 :=
  additiveChromaticNumber_top_fin 2

/-- Positive choosability witness on `Fin 2`: $K_2$ is additively `2`-choosable. -/
theorem additiveChoosable_top_fin_two_two :
    (⊤ : SimpleGraph (Fin 2)).AdditiveChoosable 2 :=
  additiveChoosable_top_iff.mpr (by decide)

/-- Negative choosability witness on `Fin 2`: $K_2$ is not additively `1`-choosable. -/
theorem not_additiveChoosable_top_fin_two_one :
    ¬ (⊤ : SimpleGraph (Fin 2)).AdditiveChoosable 1 := by
  rw [additiveChoosable_top_iff]; decide

/-- Exact value witness on `Fin 2`: $K_2$ has lucky choice number `2`. -/
theorem luckyChoiceNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).luckyChoiceNumber = 2 :=
  luckyChoiceNumber_top_fin 2

/-- Positive witness on `Fin 3`: `![1, 2, 3]` is an additive coloring of $K_3$. -/
theorem isAdditiveColoring_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsAdditiveColoring ![1, 2, 3] := by
  rw [isAdditiveColoring_top_iff]
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness on `Fin 3`: $K_3$ is not additively `2`-colorable. -/
theorem not_additiveColorable_top_fin_three_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).AdditiveColorable 2 := by
  rw [additiveColorable_top_iff]; decide

/-- Exact value witness on `Fin 3`: $K_3$ has additive chromatic number `3`. -/
theorem additiveChromaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).additiveChromaticNumber = 3 :=
  additiveChromaticNumber_top_fin 3

/-- Positive choosability witness on `Fin 3`: $K_3$ is additively `3`-choosable. -/
theorem additiveChoosable_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).AdditiveChoosable 3 :=
  additiveChoosable_top_iff.mpr (by decide)

end Witnesses

end SimpleGraph
