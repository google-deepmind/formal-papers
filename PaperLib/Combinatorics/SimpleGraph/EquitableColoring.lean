module

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Data.Set.Equitable

/-!
# Equitable Graph Colorings and Distance-Two Partitions

This module develops the reusable finite-graph theory of equitable proper vertex colorings on
`SimpleGraph V` and its application to distance-$2$ powers `G.graphPower 2`
(`SimpleGraph.graphPower` from `PaperLib.Probability.Independence.DependencyGraph`):

1. **Equitable colorings and exact fiber bounds**:
   `SimpleGraph.Coloring.IsEquitable` (defined without totalized-cardinality artifacts on general
   `V, α : Type*` via `Set.encard`) and `SimpleGraph.EquitablyColorable`, together with finite
   `Set.ncard` and `Finset.card` characterizations, subgraph monotonicity, bijective recoloring and
   graph-isomorphism invariance, exact fiber bounds
   `⌊|V| / |α|⌋ ≤ #{v | c v = i} ≤ ⌊|V| / |α|⌋ + 1` (and exact equality when `|α| ∣ |V|`), and
   equitable $k$-colorability of edgeless finite graphs for all $k > 0$.
2. **Equitable $k$-coloring for $k > 2 \Delta(G)$**:
   quadratic fiber-energy minimization (`∑ i, #{v | c v = i} ^ 2`) proving
   `SimpleGraph.equitablyColorable_of_forall_two_mul_degree_lt` and its `[Finite V]` `Set.ncard`
   counterpart `SimpleGraph.equitablyColorable_of_forall_two_mul_ncard_neighborSet_lt`.
3. **Distance-$2$ graph power degree bound and Alon–Füredi partition**:
   the sharp bound `(G.graphPower 2).degree v ≤ d ^ 2` when `∀ u, G.degree u ≤ d`, equitable
   $(2 d^2 + 1)$-colorability of `G.graphPower 2`, and the unpacked balanced distance-$2$ partition
   theorem `SimpleGraph.exists_distance_two_equitable_partition`.
4. **Concrete non-vacuity and sharpness witnesses**:
   equitable $2$-colorability of `cycleGraph 4` and $2$-colorability without equitable
   $2$-colorability of the star graph $K_{1, 3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`).

## Main declarations

* **Equitable colorings and colorability**: `SimpleGraph.Coloring.IsEquitable`,
  `SimpleGraph.Coloring.isEquitable_def`, `SimpleGraph.Coloring.isEquitable_iff`,
  `SimpleGraph.Coloring.isEquitable_iff_ncard`, `SimpleGraph.Coloring.isEquitable_iff_card_filter`,
  `SimpleGraph.Coloring.card_div_le_card_filter_of_isEquitable`,
  `SimpleGraph.Coloring.card_filter_le_of_isEquitable`,
  `SimpleGraph.Coloring.card_filter_eq_or_eq_add_one_of_isEquitable`,
  `SimpleGraph.Coloring.card_filter_eq_div_of_isEquitable_of_dvd`,
  `SimpleGraph.EquitablyColorable`, `SimpleGraph.equitablyColorable_def`,
  `SimpleGraph.equitablyColorable_iff`, `SimpleGraph.EquitablyColorable.colorable`,
  `SimpleGraph.EquitablyColorable.mono`, `SimpleGraph.Iso.equitablyColorable_iff`,
  `SimpleGraph.equitablyColorable_bot`.
* **Equitable coloring above $2 \Delta(G)$**:
  `SimpleGraph.equitablyColorable_of_forall_two_mul_degree_lt`,
  `SimpleGraph.equitablyColorable_of_forall_two_mul_ncard_neighborSet_lt`.
* **Distance-$2$ powers and Alon–Füredi partitions**:
  `SimpleGraph.degree_graphPower_two_le_sq`,
  `SimpleGraph.equitablyColorable_graphPower_two_of_degree`,
  `SimpleGraph.equitablyColorable_graphPower_two`,
  `SimpleGraph.exists_distance_two_equitable_partition`.
* **Concrete witnesses and sharpness**:
  `SimpleGraph.equitablyColorable_cycleGraph_four_two`,
  `SimpleGraph.colorable_completeBipartiteGraph_fin_one_three_two`,
  `SimpleGraph.not_equitablyColorable_completeBipartiteGraph_fin_one_three_two`,
  `SimpleGraph.exists_nontrivial_equitablyColorable`,
  `SimpleGraph.exists_nontrivial_colorable_not_equitablyColorable`.

## References

* Yaping Mao, Zhiwei Guo, Hongjian Lai, Haixing Zhao, *On the Equitable Vertex Arboricity of
  Graphs*, arXiv:1506.00132 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Equitable Colorings, Equitable Colorability, and Exact Fiber Bounds -/

section EquitableColoringAPI

variable {V W α β : Type*}

/-- A proper vertex coloring `c : G.Coloring α` is *equitable* if the extended cardinalities of any
two color classes differ by at most `1`. Using `Set.encard` avoids totalized `0` cardinalities on
infinite vertex sets while reducing cleanly to `Set.ncard` and `Finset.card` when `V` is finite. -/
def Coloring.IsEquitable {G : SimpleGraph V} (c : G.Coloring α) : Prop :=
  ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1

/-- Definitional unfolding of `SimpleGraph.Coloring.IsEquitable`. -/
theorem Coloring.isEquitable_def {G : SimpleGraph V} (c : G.Coloring α) :
    c.IsEquitable = ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1 := rfl

@[simp, grind =]
theorem Coloring.isEquitable_iff {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1 := Iff.rfl

/-- Characterization of `SimpleGraph.Coloring.IsEquitable` via `c.colorClass`. -/
theorem Coloring.isEquitable_iff_colorClass {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, (c.colorClass i).encard ≤ (c.colorClass j).encard + 1 := Iff.rfl

/-- On a finite vertex type, a proper coloring is equitable iff its color classes satisfy
`{v | c v = i}.ncard ≤ {v | c v = j}.ncard + 1` in `ℕ`. -/
theorem Coloring.isEquitable_iff_ncard [Finite V] {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, {v : V | c v = i}.ncard ≤ {v : V | c v = j}.ncard + 1 := by
  rw [Coloring.isEquitable_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    ← ENat.natCast_one, ← ENat.natCast_add, Nat.cast_le]

/-- On a `Fintype` vertex type with decidable color equality, a proper coloring is equitable iff
the fiber `Finset` cardinalities `#{v : V | c v = i}` differ by at most `1`. -/
theorem Coloring.isEquitable_iff_card_filter [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, #{v : V | c v = i} ≤ #{v : V | c v = j} + 1 := by
  have hcard : ∀ i : α, ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  simp_rw [Coloring.isEquitable_iff_ncard, hcard]

/-- On a `Fintype` vertex type and color set with decidable equality, `c.IsEquitable` coincides
with `Set.EquitableOn` on `Set.univ` for `i ↦ #{v : V | c v = i}`. -/
theorem Coloring.isEquitable_iff_equitableOn_univ [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {c : G.Coloring α} :
    c.IsEquitable ↔ Set.EquitableOn (Set.univ : Set α) (fun i : α ↦ #{v : V | c v = i}) := by
  rw [Coloring.isEquitable_iff_card_filter]
  exact ⟨fun h i j _ _ ↦ h i j, fun h i j ↦ h (Set.mem_univ i) (Set.mem_univ j)⟩

private lemma sum_card_filter_eq_card [Fintype V] [Fintype α] [DecidableEq α] (c : V → α) :
    (∑ i : α, #{v : V | c v = i}) = Fintype.card V := by
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

/-- Lower fiber bound for an equitable coloring on finite vertex and color sets: every color class
has size at least `Fintype.card V / Fintype.card α` (note `i : α` guarantees `Fintype.card α` is
positive). -/
theorem Coloring.card_div_le_card_filter_of_isEquitable [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable) (i : α) :
    Fintype.card V / Fintype.card α ≤ #{v : V | c v = i} := by
  have heq : Set.EquitableOn ((Finset.univ : Finset α) : Set α) (fun j ↦ #{v : V | c v = j}) := by
    simpa using (Coloring.isEquitable_iff_equitableOn_univ (c := c)).mp hc
  simpa only [sum_card_filter_eq_card, Finset.card_univ] using
    Finset.EquitableOn.le heq (Finset.mem_univ i)

/-- Upper fiber bound for an equitable coloring on finite vertex and color sets: every color class
has size at most `Fintype.card V / Fintype.card α + 1`. -/
theorem Coloring.card_filter_le_of_isEquitable [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable) (i : α) :
    #{v : V | c v = i} ≤ Fintype.card V / Fintype.card α + 1 := by
  have heq : Set.EquitableOn ((Finset.univ : Finset α) : Set α) (fun j ↦ #{v : V | c v = j}) := by
    simpa using (Coloring.isEquitable_iff_equitableOn_univ (c := c)).mp hc
  simpa only [sum_card_filter_eq_card, Finset.card_univ] using
    Finset.EquitableOn.le_add_one heq (Finset.mem_univ i)

/-- Exact two-value fiber characterization for an equitable coloring on finite vertex and color
sets: every color class has size `⌊|V| / |α|⌋` or `⌊|V| / |α|⌋ + 1`. -/
theorem Coloring.card_filter_eq_or_eq_add_one_of_isEquitable [Fintype V] [Fintype α]
    [DecidableEq α] {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable)
    (i : α) :
    #{v : V | c v = i} = Fintype.card V / Fintype.card α ∨
      #{v : V | c v = i} = Fintype.card V / Fintype.card α + 1 :=
  Nat.le_and_le_add_one_iff.mp
    ⟨Coloring.card_div_le_card_filter_of_isEquitable hc i,
      Coloring.card_filter_le_of_isEquitable hc i⟩

/-- When `Fintype.card α` divides `Fintype.card V`, every color class of an equitable coloring has
exact size `Fintype.card V / Fintype.card α`. -/
theorem Coloring.card_filter_eq_div_of_isEquitable_of_dvd [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable)
    (hdvd : Fintype.card α ∣ Fintype.card V) (i : α) :
    #{v : V | c v = i} = Fintype.card V / Fintype.card α := by
  set q := Fintype.card V / Fintype.card α
  have hsum : ∑ j : α, #{v : V | c v = j} = ∑ _j : α, q := by
    rw [sum_card_filter_eq_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hge : ∀ j ∈ (Finset.univ : Finset α), q ≤ #{v : V | c v = j} :=
    fun j _ ↦ Coloring.card_div_le_card_filter_of_isEquitable hc j
  exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum.symm i (Finset.mem_univ i)).symm

/-- Subgraph monotonicity of `SimpleGraph.Coloring.IsEquitable` along `G ≤ H`. -/
theorem Coloring.isEquitable_of_le {G H : SimpleGraph V} (hGH : G ≤ H) {c : H.Coloring α}
    (hc : c.IsEquitable) : Coloring.IsEquitable (c.comap (Hom.ofLE hGH)) := hc

/-- Equivalence of `SimpleGraph.Coloring.IsEquitable` under graph isomorphism and color bijection
(`SimpleGraph.coloringCongr`). -/
theorem Coloring.isEquitable_coloringCongr_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (g : α ≃ β) {c : G.Coloring α} :
    (coloringCongr f g c).IsEquitable ↔ c.IsEquitable := by
  have hfiber : ∀ b : β, {w : W | coloringCongr f g c w = b}.encard =
      {v : V | c v = g.symm b}.encard := fun b ↦ by
    rw [← f.toEquiv.injective.encard_image]
    congr 1; ext w
    constructor
    · intro hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      change c (f.symm w) = g.symm b
      have hw' : g (c (f.symm w)) = b := hw
      exact g.injective (by simpa using hw')
    · rintro ⟨v, hv, rfl⟩
      change g (c (f.symm (f v))) = b
      rw [f.symm_apply_apply, hv, g.apply_symm_apply]
  simp only [Coloring.isEquitable_iff, hfiber]
  exact ⟨fun h i j ↦ by simpa using h (g i) (g j), fun h b₁ b₂ ↦ h (g.symm b₁) (g.symm b₂)⟩

/-- A simple graph `G` is *equitably `n`-colorable* if it admits an equitable proper coloring with
`Fin n`. -/
def EquitablyColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin n), c.IsEquitable

/-- Definitional unfolding of `SimpleGraph.EquitablyColorable`. -/
theorem equitablyColorable_def (G : SimpleGraph V) (n : ℕ) :
    G.EquitablyColorable n = ∃ c : G.Coloring (Fin n), c.IsEquitable := rfl

@[simp, grind =]
theorem equitablyColorable_iff {G : SimpleGraph V} {n : ℕ} :
    G.EquitablyColorable n ↔ ∃ c : G.Coloring (Fin n), c.IsEquitable := Iff.rfl

/-- Every equitably `n`-colorable graph is `n`-colorable. -/
theorem EquitablyColorable.colorable {G : SimpleGraph V} {n : ℕ} (h : G.EquitablyColorable n) :
    G.Colorable n := let ⟨c, _⟩ := h; ⟨c⟩

/-- Subgraph monotonicity of equitable colorability: if `G ≤ H` and `H` is equitably `n`-colorable,
then `G` is equitably `n`-colorable. -/
theorem EquitablyColorable.mono {G H : SimpleGraph V} {n : ℕ} (hGH : G ≤ H)
    (hH : H.EquitablyColorable n) : G.EquitablyColorable n :=
  let ⟨c, hc⟩ := hH; ⟨c.comap (Hom.ofLE hGH), Coloring.isEquitable_of_le hGH hc⟩

/-- Graph isomorphism preserves equitable `n`-colorability. -/
theorem Iso.equitablyColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} :
    G.EquitablyColorable n ↔ H.EquitablyColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨coloringCongr e (.refl _) c, (Coloring.isEquitable_coloringCongr_iff ..).mpr hc⟩,
   fun ⟨c, hc⟩ ↦
     ⟨coloringCongr e.symm (.refl _) c, (Coloring.isEquitable_coloringCongr_iff ..).mpr hc⟩⟩

theorem equitablyColorable_zero_iff {G : SimpleGraph V} :
    G.EquitablyColorable 0 ↔ IsEmpty V :=
  ⟨fun h ↦ h.colorable.isEmpty, fun _ ↦ ⟨Coloring.ofIsEmpty, fun i ↦ i.elim0⟩⟩

end EquitableColoringAPI

/-! ### 2. Equitable Coloring Above Twice the Maximum Degree -/

section EnergyMinimization

variable {V : Type*}

/-- Greedy proper `k`-coloring of a finite simple graph when every vertex has degree `< k`. -/
private lemma colorable_of_forall_degree_lt (n : ℕ) :
    ∀ {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {k : ℕ},
      Fintype.card W = n → (∀ v : W, G.degree v < k) → G.Colorable k := by
  induction n with
  | zero =>
    intro W _ G _ k hcard _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact Colorable.of_isEmpty k
  | succ m ih =>
    intro W _ G _ k hcard hdeg; classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let u₀ : W := Classical.arbitrary W
    let S : Set W := {w : W | w ≠ u₀}
    have hcardS : Fintype.card S = m := by
      rw [Fintype.card_of_subtype (Finset.univ.erase u₀) (by simp [S, Finset.mem_erase]),
        Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hcard]; omega
    have hdegS : ∀ x : S, (G.induce S).degree x < k := fun x ↦
      lt_of_le_of_lt (Finset.card_le_card_of_injOn Subtype.val
        (fun y hy ↦ Finset.mem_coe.mpr ((mem_neighborFinset G x.val y.val).mpr
          ((mem_neighborFinset (G.induce S) x y).mp hy)))
        (fun _ _ _ _ h ↦ Subtype.ext h)) (hdeg x.val)
    obtain ⟨c'⟩ := ih hcardS hdegS
    let used : Finset (Fin k) := (Finset.univ.filter fun x : S ↦ G.Adj x.val u₀).image c'
    have hused_lt : #used < k :=
      Finset.card_image_le.trans_lt <| (Finset.card_le_card_of_injOn Subtype.val
        (fun x hx ↦ Finset.mem_coe.mpr ((mem_neighborFinset G u₀ x.val).mpr
          ((Finset.mem_filter.mp hx).2).symm))
        (fun _ _ _ _ h ↦ Subtype.ext h)).trans_lt
        ((G.card_neighborFinset_eq_degree u₀).trans_lt (hdeg u₀))
    have hcompl_ne : (Finset.univ \ used).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨col₀, hcol₀⟩ := hcompl_ne
    have hnot_used : col₀ ∉ used := (Finset.mem_sdiff.mp hcol₀).2
    refine ⟨Coloring.mk (fun w ↦ if hw : w = u₀ then col₀ else c' ⟨w, hw⟩) fun {v w} hadj ↦ ?_⟩
    by_cases hv : v = u₀
    · subst hv
      simp only [↓reduceDIte, hadj.ne.symm]
      exact fun heq ↦ hnot_used (Finset.mem_image.mpr
        ⟨⟨w, hadj.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, heq.symm⟩)
    · by_cases hw : w = u₀
      · subst hw; simp only [hv, ↓reduceDIte]
        exact fun heq ↦ hnot_used (Finset.mem_image.mpr
          ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, heq⟩)
      · simp only [hv, hw, ↓reduceDIte]; exact c'.valid hadj

private def coloringEnergy [Fintype V] {k : ℕ} (c : V → Fin k) : ℕ :=
  ∑ i : Fin k, #{v : V | c v = i} ^ 2

private lemma sq_decrease_of_ge_add_two {M m : ℕ} (h : m + 2 ≤ M) :
    (M - 1) ^ 2 + (m + 1) ^ 2 < M ^ 2 + m ^ 2 := by
  have h1 : 1 ≤ M := by omega
  zify [h1]; nlinarith

private lemma sum_fin_split_two {k : ℕ} {i₀ b : Fin k} (hne : b ≠ i₀) (f : Fin k → ℕ) :
    (∑ x : Fin k, f x) = f i₀ + f b + ∑ x ∈ (Finset.univ.erase i₀).erase b, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩),
    add_assoc]

private lemma energy_update_single_lt [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k)
    {u₀ : V} {i₀ b : Fin k} (hu₀ : c u₀ = i₀)
    (hgap : #{v : V | c v = b} + 2 ≤ #{v : V | c v = i₀}) :
    coloringEnergy (Function.update c u₀ b) < coloringEnergy c := by
  have hne : b ≠ i₀ := by rintro rfl; omega
  let c' := Function.update c u₀ b
  have hfib_i₀ : ({v : V | c' v = i₀} : Finset V) = ({v : V | c v = i₀} : Finset V).erase u₀ := by
    ext v; by_cases hv : v = u₀ <;> simp [c', hv, hne]
  have hfib_b : ({v : V | c' v = b} : Finset V) = insert u₀ ({v : V | c v = b} : Finset V) := by
    ext v; by_cases hv : v = u₀ <;> simp [c', hv]
  have hfib_other : ∀ x : Fin k, x ≠ i₀ → x ≠ b →
      #{v : V | c' v = x} = #{v : V | c v = x} := fun x hxi hxb ↦ by
    congr 1; ext v; by_cases hv : v = u₀ <;> simp [c', hv, hu₀, hxi.symm, hxb.symm]
  have hcard_i₀ : #{v : V | c' v = i₀} = #{v : V | c v = i₀} - 1 := by
    rw [hfib_i₀, Finset.card_erase_of_mem (by simp [hu₀])]
  have hcard_b : #{v : V | c' v = b} = #{v : V | c v = b} + 1 := by
    rw [hfib_b, Finset.card_insert_of_notMem (by simp [hu₀, hne.symm])]
  unfold coloringEnergy
  rw [sum_fin_split_two hne, sum_fin_split_two hne, hcard_i₀, hcard_b]
  have hsum_eq : (∑ x ∈ (Finset.univ.erase i₀).erase b, #{v : V | c' v = x} ^ 2) =
      ∑ x ∈ (Finset.univ.erase i₀).erase b, #{v : V | c v = x} ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [hfib_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1]
  rw [hsum_eq]
  exact Nat.add_lt_add_right (sq_decrease_of_ge_add_two hgap) _

private lemma energy_update_double_lt [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k)
    {u₀ w : V} {i₀ b j₀ : Fin k} (hu₀ : c u₀ = i₀) (hw : c w = b)
    (hbi : b ≠ i₀) (hbj : b ≠ j₀)
    (hgap : #{v : V | c v = j₀} + 2 ≤ #{v : V | c v = i₀}) :
    coloringEnergy (Function.update (Function.update c u₀ b) w j₀) < coloringEnergy c := by
  have hij : j₀ ≠ i₀ := by rintro rfl; omega
  have huw : u₀ ≠ w := fun heq ↦ hbi (hw.symm.trans (heq ▸ hu₀))
  let c' := Function.update (Function.update c u₀ b) w j₀
  have hfib_i₀ : ({v : V | c' v = i₀} : Finset V) = ({v : V | c v = i₀} : Finset V).erase u₀ := by
    ext v; by_cases hvu : v = u₀
    · subst hvu; simp [c', huw, hbi]
    · by_cases hvw : v = w <;> simp [c', hvu, hvw, hw, hij, hbi]
  have hfib_j₀ : ({v : V | c' v = j₀} : Finset V) = insert w ({v : V | c v = j₀} : Finset V) := by
    ext v; by_cases hvw : v = w
    · subst hvw; simp [c']
    · by_cases hvu : v = u₀
      · subst hvu; simp [c', huw, hu₀, hbj, hij.symm]
      · simp [c', hvw, hvu]
  have hcard_b : #{v : V | c' v = b} = #{v : V | c v = b} := by
    have h1 : ({v : V | c' v = b} : Finset V) =
        insert u₀ (({v : V | c v = b} : Finset V).erase w) := by
      ext v; by_cases hvu : v = u₀
      · subst hvu; simp [c', huw]
      · by_cases hvw : v = w
        · subst hvw; simp [c', huw.symm, hbj.symm]
        · simp [c', hvu, hvw]
    have hw_mem : w ∈ ({v : V | c v = b} : Finset V) := by simp [hw]
    rw [h1, Finset.card_insert_of_notMem (by simp [hu₀, hbi.symm]), Finset.card_erase_of_mem hw_mem]
    have := Finset.card_pos.mpr ⟨w, hw_mem⟩; omega
  have hfib_rest : ∀ x : Fin k, x ≠ i₀ → x ≠ j₀ → x ≠ b →
      #{v : V | c' v = x} = #{v : V | c v = x} := fun x hxi hxj hxb ↦ by
    congr 1; ext v; by_cases hvu : v = u₀
    · subst hvu; simp [c', huw, hu₀, hxb.symm, hxi.symm]
    · by_cases hvw : v = w <;> simp [c', hvu, hvw, hw, hxj.symm, hxb.symm]
  have hcard_i₀ : #{v : V | c' v = i₀} = #{v : V | c v = i₀} - 1 := by
    rw [hfib_i₀, Finset.card_erase_of_mem (by simp [hu₀])]
  have hcard_j₀ : #{v : V | c' v = j₀} = #{v : V | c v = j₀} + 1 := by
    rw [hfib_j₀, Finset.card_insert_of_notMem (by simp [hw, hbj])]
  unfold coloringEnergy
  rw [sum_fin_split_two hij, sum_fin_split_two hij, hcard_i₀, hcard_j₀]
  have hsum_eq : (∑ x ∈ (Finset.univ.erase i₀).erase j₀, #{v : V | c' v = x} ^ 2) =
      ∑ x ∈ (Finset.univ.erase i₀).erase j₀, #{v : V | c v = x} ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      by_cases hxb : x = b
      · subst hxb; rw [hcard_b]
      · rw [hfib_rest x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          (Finset.mem_erase.mp hx).1 hxb]
  rw [hsum_eq]
  exact Nat.add_lt_add_right (sq_decrease_of_ge_add_two hgap) _

private lemma exists_smaller_energy_of_not_isEquitable [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (hdeg : ∀ v : V, 2 * G.degree v < k)
    (c : G.Coloring (Fin k)) (hnot : ¬ c.IsEquitable) :
    ∃ c' : G.Coloring (Fin k), coloringEnergy c' < coloringEnergy c := by
  classical
  let d : ℕ := Finset.univ.sup fun v : V ↦ G.degree v
  have hd_le : ∀ v : V, G.degree v ≤ d :=
    fun v ↦ Finset.le_sup (f := fun u : V ↦ G.degree u) (Finset.mem_univ v)
  have h2d_lt : 2 * d < k := by
    by_cases hV : (Finset.univ : Finset V).Nonempty
    · obtain ⟨vₘ, _, hvₘ⟩ := Finset.exists_mem_eq_sup Finset.univ hV (fun u : V ↦ G.degree u)
      change 2 * (Finset.univ.sup fun u : V ↦ G.degree u) < k; rw [hvₘ]; exact hdeg vₘ
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      have hd0 : d = 0 := by simp [d, hV]
      omega
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  let fibCard : Fin k → ℕ := fun i ↦ #{v : V | c v = i}
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ fibCard huniv_ne
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ fibCard huniv_ne
  have hgap : fibCard j₀ + 2 ≤ fibCard i₀ := by
    rw [Coloring.isEquitable_iff_card_filter] at hnot; push Not at hnot
    obtain ⟨i₁, j₁, hij₁⟩ := hnot
    have h1 := hj₀ j₁ (Finset.mem_univ j₁); have h2 := hi₀ i₁ (Finset.mem_univ i₁)
    dsimp only [fibCard] at h1 h2 ⊢; omega
  have hi₀_pos : 0 < #{v : V | c v = i₀} := by dsimp only [fibCard] at hgap; omega
  obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp hi₀_pos
  have hu₀ : c u₀ = i₀ := (Finset.mem_filter.mp hu₀_mem).2
  by_cases hd0 : d = 0
  · refine ⟨Coloring.mk (Function.update c u₀ j₀) fun {x y} hxy ↦ ?_,
      energy_update_single_lt c hu₀ hgap⟩
    exact False.elim (Nat.ne_of_gt hxy.degree_pos_left
      (Nat.eq_zero_of_le_zero ((hd_le x).trans (by omega))))
  · have hd_pos : 1 ≤ d := by omega
    let Free : Finset (Fin k) :=
      (Finset.univ.erase i₀).filter fun b ↦ ∀ z : V, c z = b → ¬ G.Adj u₀ z
    have hFree_card : d ≤ #Free := by
      let Blocked := (Finset.univ.erase i₀).filter fun b ↦ ¬ ∀ z : V, c z = b → ¬ G.Adj u₀ z
      have hpart : #Free + #Blocked = #(Finset.univ.erase i₀) :=
        Finset.card_filter_add_card_filter_not _
      have hBlocked_sub : Blocked ⊆ (G.neighborFinset u₀).image c := fun b hb ↦ by
        have hb' := (Finset.mem_filter.mp hb).2; push Not at hb'
        obtain ⟨z, hcz, hadj⟩ := hb'
        exact Finset.mem_image.mpr ⟨z, (mem_neighborFinset G u₀ z).mpr hadj, hcz⟩
      have hBlocked_le : #Blocked ≤ d :=
        (Finset.card_le_card hBlocked_sub).trans
          (Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree u₀).trans_le (hd_le u₀)))
      have herase : #(Finset.univ.erase i₀) = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    by_cases hsmall : ∃ b ∈ Free, fibCard b + 2 ≤ fibCard i₀
    · obtain ⟨b, hbFree, hb_gap⟩ := hsmall
      have hb_no_adj := (Finset.mem_filter.mp hbFree).2
      refine ⟨Coloring.mk (Function.update c u₀ b) fun {x y} hxy ↦ ?_,
        energy_update_single_lt c hu₀ hb_gap⟩
      by_cases hx : x = u₀
      · subst hx; simp only [Function.update_apply, ↓reduceIte, hxy.ne.symm]
        exact fun hbc ↦ hb_no_adj y hbc.symm hxy
      · by_cases hy : y = u₀
        · subst hy; simp only [Function.update_apply, hx, ↓reduceIte]
          exact fun hcb ↦ hb_no_adj x hcb hxy.symm
        · simp only [Function.update_apply, hx, hy, ↓reduceIte]; exact c.valid hxy
    · push Not at hsmall
      have hFree_lb : ∀ b ∈ Free, fibCard j₀ + 1 ≤ fibCard b := fun b hb ↦ by
        have := hsmall b hb; omega
      let U : Finset V := Finset.univ.filter fun w ↦ c w ∈ Free
      have hU_card : d * (fibCard j₀ + 1) ≤ #U := by
        have hU_sum : #U = ∑ b ∈ Free, fibCard b := by
          have h1 : U = Free.biUnion (fun b ↦ Finset.univ.filter fun w : V ↦ c w = b) := by
            ext w; simp [U]
          rw [h1, Finset.card_biUnion]
          exact fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
            hne (((Finset.mem_filter.mp hw₁).2).symm.trans (Finset.mem_filter.mp hw₂).2)
        calc d * (fibCard j₀ + 1)
            ≤ #Free * (fibCard j₀ + 1) := Nat.mul_le_mul_right _ hFree_card
          _ = ∑ _b ∈ Free, (fibCard j₀ + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ b ∈ Free, fibCard b := Finset.sum_le_sum hFree_lb
          _ = #U := hU_sum.symm
      let Bad : Finset V :=
        (Finset.univ.filter fun z ↦ c z = j₀).biUnion fun z ↦ G.neighborFinset z
      have hBad_le : #Bad ≤ fibCard j₀ * d :=
        Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun z _ ↦
          (G.card_neighborFinset_eq_degree z).trans_le (hd_le z)).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul])
      have hsdiff_ne : (U \ Bad).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hlt : fibCard j₀ * d < d * (fibCard j₀ + 1) := by nlinarith
          omega
      obtain ⟨w, hw_mem⟩ := hsdiff_ne
      obtain ⟨hwU, hwNotBad⟩ := Finset.mem_sdiff.mp hw_mem
      let b : Fin k := c w
      have hbFree : b ∈ Free := (Finset.mem_filter.mp hwU).2
      have hbi : b ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hbFree).1).1
      have hb_no_adj := (Finset.mem_filter.mp hbFree).2
      have hbj : b ≠ j₀ := fun heq ↦ by have := hFree_lb b hbFree; rw [heq] at this; omega
      have huw : u₀ ≠ w := fun heq ↦ hbi (by rw [← hu₀, heq])
      have hw_no_j₀ : ∀ z : V, c z = j₀ → ¬ G.Adj w z := fun z hcz hadj ↦
        hwNotBad (Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hcz⟩,
          (mem_neighborFinset G z w).mpr hadj.symm⟩)
      let fn : V → Fin k := Function.update (Function.update c u₀ b) w j₀
      refine ⟨Coloring.mk fn fun {x y} hxy ↦ ?_,
        energy_update_double_lt c hu₀ rfl hbi hbj hgap⟩
      by_cases hxu : x = u₀
      · subst hxu; by_cases hyw : y = w
        · subst hyw; simp [fn, huw, hbj]
        · simp only [fn, Function.update_apply, huw, ↓reduceIte, hyw, hxy.ne.symm]
          exact fun hbc ↦ hb_no_adj y hbc.symm hxy
      · by_cases hxw : x = w
        · subst hxw; by_cases hyu : y = u₀
          · subst hyu; simp [fn, huw, hbj.symm]
          · simp only [fn, Function.update_apply, ↓reduceIte, hyu, hxy.ne.symm]
            exact fun hjc ↦ hw_no_j₀ y hjc.symm hxy
        · by_cases hyu : y = u₀
          · subst hyu; simp only [fn, Function.update_apply, hxu, hxw, huw, ↓reduceIte]
            exact fun hcb ↦ hb_no_adj x hcb hxy.symm
          · by_cases hyw : y = w
            · subst hyw; simp only [fn, Function.update_apply, hxu, hxw, ↓reduceIte]
              exact fun hcj ↦ hw_no_j₀ x hcj hxy.symm
            · simp only [fn, Function.update_apply, hxu, hxw, hyu, hyw, ↓reduceIte]
              exact c.valid hxy

/-- Every finite simple graph `G` satisfying `2 * G.degree v < k` for all `v : V` (with `0 < k`)
is equitably `k`-colorable. -/
theorem equitablyColorable_of_forall_two_mul_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (hdeg : ∀ v : V, 2 * G.degree v < k) :
    G.EquitablyColorable k := by
  have hdeg_lt : ∀ v : V, G.degree v < k := fun v ↦ by have := hdeg v; omega
  obtain ⟨c₀⟩ := colorable_of_forall_degree_lt (Fintype.card V) rfl hdeg_lt
  have hdesc :
      ∀ E : ℕ, ∀ c : G.Coloring (Fin k), coloringEnergy c = E → G.EquitablyColorable k := by
    intro E
    induction E using Nat.strong_induction_on with
    | ind E ih =>
      intro c hcE
      by_cases heq : c.IsEquitable
      · exact ⟨c, heq⟩
      · obtain ⟨c', hc'⟩ := exists_smaller_energy_of_not_isEquitable hk hdeg c heq
        exact ih (coloringEnergy c') (hcE ▸ hc') c' rfl
  exact hdesc (coloringEnergy c₀) c₀ rfl

/-- `[Finite V]` version of `SimpleGraph.equitablyColorable_of_forall_two_mul_degree_lt` phrased in
terms of `(G.neighborSet v).ncard` without requiring `[Fintype V]` or `[DecidableRel G.Adj]`. -/
theorem equitablyColorable_of_forall_two_mul_ncard_neighborSet_lt [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 0 < k) (hdeg : ∀ v : V, 2 * (G.neighborSet v).ncard < k) :
    G.EquitablyColorable k := by
  classical
  cases nonempty_fintype V
  refine equitablyColorable_of_forall_two_mul_degree_lt hk fun v ↦ ?_
  simpa only [ncard_neighborSet] using hdeg v

/-- On any finite vertex type, the edgeless graph `⊥` is equitably `k`-colorable for every
`0 < k`. -/
theorem equitablyColorable_bot [Finite V] {k : ℕ} (hk : 0 < k) :
    (⊥ : SimpleGraph V).EquitablyColorable k :=
  equitablyColorable_of_forall_two_mul_ncard_neighborSet_lt hk fun _ ↦ by simpa using hk

end EnergyMinimization

/-! ### 3. Distance-Two Graph Powers and Alon–Füredi Equitable Partitions -/

section DistanceTwoPower

variable {V : Type*}

/-- If every vertex of a finite simple graph `G` has degree at most `d`, then every vertex of its
distance-$2$ power `G.graphPower 2` has degree at most `d ^ 2`. -/
theorem degree_graphPower_two_le_sq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : ∀ u : V, G.degree u ≤ d) (v : V) :
    (G.graphPower 2).degree v ≤ d ^ 2 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hbot : (G.graphPower 2).neighborFinset v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        obtain ⟨hne, hed⟩ := graphPower_adj.mp ((mem_neighborFinset (G.graphPower 2) v w).mp hw)
        obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hed)
        cases p with
        | nil => exact hne rfl
        | @cons _ u _ hadj _ =>
          exact Nat.ne_of_gt hadj.degree_pos_left (Nat.eq_zero_of_le_zero (hd v))
    rw [← (G.graphPower 2).card_neighborFinset_eq_degree v, hbot]; simp
  · classical
    have hd1 : 1 ≤ d := by omega
    have hdeg_pow : (G.graphPower 2).degree v = #((G.graphPower 2).neighborFinset v) := by
      simp [← ncard_neighborSet]
    rw [hdeg_pow]
    have hsub : (G.graphPower 2).neighborFinset v ⊆ G.neighborFinset v ∪
        (G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v) := fun w hw ↦ by
      obtain ⟨hne, hed⟩ := graphPower_adj.mp ((mem_neighborFinset (G.graphPower 2) v w).mp hw)
      by_cases hadj : G.Adj v w
      · exact Finset.mem_union_left _ ((mem_neighborFinset G v w).mpr hadj)
      · have hed2 : G.edist v w = 2 := le_antisymm hed <| by
          by_contra! hlt
          rcases edist_le_one_iff_adj_or_eq.mp
            (Order.le_of_lt_add_one (by rwa [one_add_one_eq_two])) with h | h
          · exact hadj h
          · exact hne h
        obtain ⟨_, _, u, huv, hwu⟩ := edist_eq_two_iff.mp hed2
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, (mem_neighborFinset G v u).mpr huv,
            Finset.mem_erase.mpr ⟨hne.symm, (mem_neighborFinset G u w).mpr hwu.symm⟩⟩)
    have hbi_le : #((G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v)) ≤
        d * (d - 1) := by
      calc #((G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v))
          ≤ ∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v) := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ G.neighborFinset v, (d - 1) := Finset.sum_le_sum fun u hu ↦ by
            have huv := (mem_neighborFinset G u v).mpr (((mem_neighborFinset G v u).mp hu).symm)
            rw [Finset.card_erase_of_mem huv, G.card_neighborFinset_eq_degree u]
            have := hd u; omega
        _ = #(G.neighborFinset v) * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d * (d - 1) :=
            Nat.mul_le_mul_right _ ((G.card_neighborFinset_eq_degree v).trans_le (hd v))
    have hdeg_v : #(G.neighborFinset v) ≤ d := (G.card_neighborFinset_eq_degree v).trans_le (hd v)
    calc #((G.graphPower 2).neighborFinset v)
        ≤ #(G.neighborFinset v ∪
            (G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v)) :=
          Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset v) +
            #((G.neighborFinset v).biUnion (fun u ↦ (G.neighborFinset u).erase v)) :=
          Finset.card_union_le _ _
      _ ≤ d + d * (d - 1) := Nat.add_le_add hdeg_v hbi_le
      _ = d ^ 2 := by zify [hd1]; ring

/-- If every vertex of a finite graph `G` has degree at most `d`, then `G.graphPower 2` is equitably
`(2 * d ^ 2 + 1)`-colorable. -/
theorem equitablyColorable_graphPower_two_of_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    (G.graphPower 2).EquitablyColorable (2 * d ^ 2 + 1) := by
  classical
  refine equitablyColorable_of_forall_two_mul_degree_lt (Nat.succ_pos _) fun v ↦ ?_
  have hle : ((G.graphPower 2).neighborSet v).ncard ≤ d ^ 2 := by
    simpa only [ncard_neighborSet] using degree_graphPower_two_le_sq hd v
  rw [← ncard_neighborSet]; omega

/-- If every vertex of a `[Finite V]` graph `G` has `(G.neighborSet v).ncard ≤ d`, then
`G.graphPower 2` is equitably `(2 * d ^ 2 + 1)`-colorable. -/
theorem equitablyColorable_graphPower_two [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : ∀ v : V, (G.neighborSet v).ncard ≤ d) :
    (G.graphPower 2).EquitablyColorable (2 * d ^ 2 + 1) := by
  classical
  cases nonempty_fintype V
  exact equitablyColorable_graphPower_two_of_degree fun v ↦ by
    simpa only [ncard_neighborSet] using hd v

/-- **Alon–Füredi equitable distance-two partition**: if every vertex of a finite graph `G` has
degree at most `d`, there exists a `(2 * d ^ 2 + 1)`-coloring `c : V → Fin (2 * d ^ 2 + 1)` whose
monochromatic pairs of distinct vertices lie at distance strictly greater than `2` (both
non-adjacent and having disjoint neighborhoods) and whose color classes all have size
`⌊|V| / (2 * d ^ 2 + 1)⌋` or `⌊|V| / (2 * d ^ 2 + 1)⌋ + 1`. -/
theorem exists_distance_two_equitable_partition [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    ∃ c : V → Fin (2 * d ^ 2 + 1),
      (∀ u v : V, u ≠ v → c u = c v →
        2 < G.edist u v ∧ ¬ G.Adj u v ∧ Disjoint (G.neighborSet u) (G.neighborSet v)) ∧
      (∀ i : Fin (2 * d ^ 2 + 1),
        Fintype.card V / (2 * d ^ 2 + 1) ≤ #{v : V | c v = i} ∧
          #{v : V | c v = i} ≤ Fintype.card V / (2 * d ^ 2 + 1) + 1) := by
  obtain ⟨col, hcol⟩ := equitablyColorable_graphPower_two_of_degree hd
  refine ⟨col, fun u v huv hcuv ↦ ?_, fun i ↦ ?_⟩
  · have hnadj : ¬ (G.graphPower 2).Adj u v := fun hadj ↦ col.valid hadj hcuv
    rw [graphPower_adj, not_and, not_le] at hnadj
    have hed : 2 < G.edist u v := hnadj huv
    obtain ⟨_, hnot_adj, hcommon⟩ := two_lt_edist_iff.mp hed
    exact ⟨hed, hnot_adj,
      Set.disjoint_iff_inter_eq_empty.mpr ((commonNeighbors_eq G u v).symm.trans hcommon)⟩
  · simpa only [Fintype.card_fin] using
      And.intro (Coloring.card_div_le_card_filter_of_isEquitable hcol i)
        (Coloring.card_filter_le_of_isEquitable hcol i)

end DistanceTwoPower

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the $4$-cycle `cycleGraph 4` is equitably $2$-colorable. -/
theorem equitablyColorable_cycleGraph_four_two :
    (cycleGraph 4).EquitablyColorable 2 :=
  ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide), by
    rw [Coloring.isEquitable_iff_card_filter]; decide⟩

/-- The star graph $K_{1, 3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) is properly $2$-colorable
(bipartite). -/
theorem colorable_completeBipartiteGraph_fin_one_three_two :
    (completeBipartiteGraph (Fin 1) (Fin 3)).Colorable 2 := by
  simpa using (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin 3)).colorable

/-- Sharpness witness: the star graph $K_{1, 3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) is
$2$-colorable of maximum degree $\Delta = 3$, yet *not* equitably $2$-colorable because its center
vertex is adjacent to all three leaves and forces fiber sizes $1$ and $3$. -/
theorem not_equitablyColorable_completeBipartiteGraph_fin_one_three_two :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).EquitablyColorable 2 := by
  rintro ⟨c, hc⟩
  rw [Coloring.isEquitable_iff_card_filter] at hc
  let center : Fin 1 ⊕ Fin 3 := Sum.inl 0
  have hcol_ne : ∀ x : Fin 2, 1 - x ≠ x := by decide
  have hfin2 : ∀ a b : Fin 2, a ≠ b → a = 1 - b := by decide
  have hleaves : ∀ j : Fin 3, c (Sum.inr j) = 1 - c center := fun j ↦
    hfin2 _ _ (c.valid (by simp [center] : (completeBipartiteGraph _ _).Adj center _)).symm
  have hfib₀ : ({v : Fin 1 ⊕ Fin 3 | c v = c center} : Finset _) = {center} := by
    ext v; rcases v with i | j
    · fin_cases i; simp [center]
    · simp [hleaves j, hcol_ne (c center)]
  have hfib₁ : ({v : Fin 1 ⊕ Fin 3 | c v = 1 - c center} : Finset _) =
      {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
    ext v; rcases v with i | j
    · fin_cases i; simp [center, (hcol_ne (c center)).symm]
    · fin_cases j <;> simp [hleaves]
  have hle := hc (1 - c center) (c center)
  rw [hfib₀, hfib₁] at hle; revert hle; decide

/-- Nontrivial positive witness for `SimpleGraph.EquitablyColorable` on `Fin 4`. -/
theorem exists_nontrivial_equitablyColorable :
    ∃ G : SimpleGraph (Fin 4), G ≠ ⊥ ∧ G.EquitablyColorable 2 :=
  ⟨cycleGraph 4, fun hbot ↦ by
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj, equitablyColorable_cycleGraph_four_two⟩

/-- Nontrivial negative / sharpness witness on `Fin 4`: a bipartite ($2$-colorable) graph on `Fin 4`
that is not equitably $2$-colorable. -/
theorem exists_nontrivial_colorable_not_equitablyColorable :
    ∃ G : SimpleGraph (Fin 4), G.Colorable 2 ∧ ¬ G.EquitablyColorable 2 := by
  let eqv : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  let starFin4 : SimpleGraph (Fin 4) :=
    (completeBipartiteGraph (Fin 1) (Fin 3)).comap eqv.symm
  let iso : completeBipartiteGraph (Fin 1) (Fin 3) ≃g starFin4 :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        change (completeBipartiteGraph (Fin 1) (Fin 3)).Adj
          (eqv.symm (eqv u)) (eqv.symm (eqv v)) ↔ _
        simp }
  exact ⟨starFin4,
    (colorable_congr iso).mp colorable_completeBipartiteGraph_fin_one_three_two,
    fun h ↦ not_equitablyColorable_completeBipartiteGraph_fin_one_three_two
      (iso.equitablyColorable_iff.mpr h)⟩

end Witnesses

end SimpleGraph
