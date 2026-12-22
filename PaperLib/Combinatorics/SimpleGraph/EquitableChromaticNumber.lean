module

public import PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi

/-!
# Equitable Chromatic Number and Maximum Equitable Color Classes

This module develops the **equitable chromatic number** `SimpleGraph.equitableChromaticNumber`
($\chi_=(G) \in \mathbb{N}_\infty$, Meyer 1973), compression of nonempty-equitable colorings, the
**maximum equitable color class cardinality** `SimpleGraph.maxEquitableClassCard`
($\beta_=(G) \in \mathbb{N}$), and concrete benchmarks for structural non-monotonicities:

1. **Equitable chromatic number and bounds**: `SimpleGraph.equitableChromaticNumber`, infimum and
   `[Finite V]` attainment characterizations, comparison with `chromaticNumber`, spanning-subgraph
   monotonicity, isomorphism invariance, characterizations of $\chi_=(G) \in \{0, 1, |V|\}$ and
   $\chi_=(G) \ge 2$, the non-bipartite bound $3 \le \chi_=(G)$, and the Hajnal–Szemerédi bound
   $\chi_=(G) \le \Delta(G) + 1$.
2. **Nonempty-fiber equitability and compression**: `SimpleGraph.Coloring.IsNonemptyEquitable`,
   compression `SimpleGraph.Coloring.exists_equitable_of_isNonemptyEquitable`, and
   `SimpleGraph.iInf_isNonemptyEquitable_eq_equitableChromaticNumber`.
3. **Maximum equitable color class cardinality**: rational floor/ceiling bridges
   `SimpleGraph.nat_div_eq_int_floor_rat` and `SimpleGraph.nat_ceil_div_eq_int_ceil_rat`, exact
   fiber maximum `SimpleGraph.Coloring.sup_card_fiber_eq_ceil_div`,
   `SimpleGraph.maxEquitableClassCard`, the ceiling law $\beta_=(G) = \lceil |V| / \chi_=(G) \rceil$
   attained by every optimal equitable coloring, and sharp reciprocal bounds on $\chi_=(G)$.
4. **Phenomena and concrete benchmarks**: color-count non-monotonicity on $K_{3, 3}$, the gap
   $\chi(K_{1, 3}) = 2 < 3 = \chi_=(K_{1, 3})$, failure of induced-subgraph monotonicity and
   component maximum in both directions on $K_{1, 3} \oplus_g \bot$ and $K_3 \oplus_g K_{3, 3}$,
   and evaluations on $C_5$ and $K_{3, 3, 3}$.

## Main declarations (in `namespace SimpleGraph`)

* **Equitable chromatic number**: `equitableChromaticNumber`, `equitableChromaticNumber_def`,
  `equitableChromaticNumber_eq_biInf`, `EquitablyColorable.equitableChromaticNumber_le`,
  `le_equitableChromaticNumber_iff`, `equitableChromaticNumber_ne_top_iff`,
  `equitableChromaticNumber_eq_natCast_iff`, `equitableChromaticNumber_ne_top`,
  `coe_toNat_equitableChromaticNumber`, `equitablyColorable_toNat_equitableChromaticNumber`,
  `not_equitablyColorable_of_lt_toNat_equitableChromaticNumber`,
  `toNat_equitableChromaticNumber_le_of_equitablyColorable`, `toNat_equitableChromaticNumber_pos`,
  `chromaticNumber_le_equitableChromaticNumber`, `equitableChromaticNumber_mono`,
  `Iso.equitableChromaticNumber_eq`.
* **Special values and bounds**: `equitableChromaticNumber_eq_zero_iff`,
  `equitableChromaticNumber_eq_one_iff`, `two_le_equitableChromaticNumber_iff_ne_bot`,
  `IsClique.card_le_equitableChromaticNumber`, `cliqueNum_le_equitableChromaticNumber`,
  `three_le_equitableChromaticNumber_of_not_isBipartite`, `equitableChromaticNumber_le_card`,
  `equitableChromaticNumber_top`, `equitableChromaticNumber_eq_card_iff`,
  `equitableChromaticNumber_le_maxDegree_add_one`,
  `toNat_equitableChromaticNumber_le_maxDegree_add_one`.
* **Nonempty-fiber equitability**: `Coloring.IsNonemptyEquitable`,
  `Coloring.isNonemptyEquitable_def`, `Coloring.isNonemptyEquitable_iff`,
  `Coloring.isNonemptyEquitable_iff_fiber`, `Coloring.IsEquitable.isNonemptyEquitable`,
  `Coloring.exists_equitable_of_isNonemptyEquitable`,
  `iInf_isNonemptyEquitable_eq_equitableChromaticNumber`.
* **Maximum equitable color class cardinality**: `nat_div_eq_int_floor_rat`,
  `nat_ceil_div_eq_int_ceil_rat`, `Coloring.exists_card_fiber_eq_ceil_div`,
  `Coloring.sup_card_fiber_eq_ceil_div`, `maxEquitableClassCard`, `maxEquitableClassCard_def`,
  `bddAbove_equitableClassCard_set`, `maxEquitableClassCard_le_card`,
  `card_fiber_le_maxEquitableClassCard`, `exists_equitable_card_fiber_eq_maxEquitableClassCard`,
  `maxEquitableClassCard_eq_ceil_div`, `cast_maxEquitableClassCard_eq_ceil_rat`,
  `Coloring.sup_card_fiber_eq_maxEquitableClassCard`, `ceil_div_le_equitableChromaticNumber_of_ub`,
  `toNat_equitableChromaticNumber_le_of_two_le_maxEquitableClassCard`,
  `eq_top_of_maxEquitableClassCard_eq_one`, `maxEquitableClassCard_top`,
  `maxEquitableClassCard_eq_one_iff`.
* **Phenomena and benchmarks**: `equitablyColorable_completeBipartiteGraph_fin_three_three_two`,
  `equitablyColorable_two_and_not_three_completeBipartiteGraph`,
  `equitableChromaticNumber_completeBipartiteGraph_fin_three_three`,
  `chromaticNumber_completeBipartiteGraph_fin_one_three`,
  `equitableChromaticNumber_completeBipartiteGraph_fin_one_three`,
  `equitableChromaticNumber_star_sum_bot`, `equitableChromaticNumber_induce_inl_star_sum_bot`,
  `equitableChromaticNumber_top_sum_completeBipartiteGraph`, `cycleGraph_five_not_isBipartite`,
  `equitableChromaticNumber_cycleGraph_five`, `maxEquitableClassCard_cycleGraph_five`,
  `not_isBipartite_completeMultipartiteGraph_fin_three`,
  `equitableChromaticNumber_completeMultipartiteGraph_fin_three`,
  `maxEquitableClassCard_completeMultipartiteGraph_fin_three`,
  `not_equitablyColorable_completeMultipartiteGraph_fin_three_four`.

## References

* Emanuel Florentin Olariu, Cristian Frasinaru, *Improving Lower Bounds for Equitable Chromatic
  Number*, arXiv:2106.03409 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Equitable Chromatic Number and Degree/Clique/Bipartite Bounds -/

section EquitableChromaticNumber

variable {V W : Type*}

/-- The *equitable chromatic number* $\chi_=(G) \in \mathbb{N}_\infty$ of a simple graph `G` is the
infimum of `n : ℕ` (cast to `ℕ∞`) such that `G` is equitably `n`-colorable. -/
noncomputable def equitableChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.EquitablyColorable, (n : ℕ∞)

/-- Definitional unfolding of `SimpleGraph.equitableChromaticNumber`. -/
theorem equitableChromaticNumber_def (G : SimpleGraph V) :
    G.equitableChromaticNumber = ⨅ n ∈ Set.ofPred G.EquitablyColorable, (n : ℕ∞) := rfl

/-- Bounded-infimum representation of `SimpleGraph.equitableChromaticNumber`. -/
theorem equitableChromaticNumber_eq_biInf (G : SimpleGraph V) :
    G.equitableChromaticNumber = ⨅ n ∈ Set.ofPred G.EquitablyColorable, (n : ℕ∞) := rfl

/-- If `G` is equitably `n`-colorable, then `G.equitableChromaticNumber ≤ n`. -/
theorem EquitablyColorable.equitableChromaticNumber_le {G : SimpleGraph V} {n : ℕ}
    (h : G.EquitablyColorable n) : G.equitableChromaticNumber ≤ n := iInf₂_le n h

/-- Lower bound characterization `(n : ℕ∞) ≤ G.equitableChromaticNumber`. -/
theorem le_equitableChromaticNumber_iff {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ G.equitableChromaticNumber ↔ ∀ m, G.EquitablyColorable m → n ≤ m := by
  rw [equitableChromaticNumber_def, le_iInf₂_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Nat.cast_le

/-- `G.equitableChromaticNumber ≠ ⊤` iff `G` is equitably `n`-colorable for some `n : ℕ`. -/
theorem equitableChromaticNumber_ne_top_iff {G : SimpleGraph V} :
    G.equitableChromaticNumber ≠ ⊤ ↔ ∃ n, G.EquitablyColorable n := by
  simp [equitableChromaticNumber_def]

/-- Exact characterization `G.equitableChromaticNumber = (n : ℕ∞)`: `G` is equitably `n`-colorable
and not equitably `m`-colorable for any `m < n`. -/
theorem equitableChromaticNumber_eq_natCast_iff {G : SimpleGraph V} {n : ℕ} :
    G.equitableChromaticNumber = n ↔
      G.EquitablyColorable n ∧ ∀ m < n, ¬ G.EquitablyColorable m := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn, hmin⟩ ↦ le_antisymm hn.equitableChromaticNumber_le
    (le_equitableChromaticNumber_iff.mpr fun m hm ↦ not_lt.mp fun hmn ↦ hmin m hmn hm)⟩
  have hmin : ∀ m < n, ¬ G.EquitablyColorable m := fun m hmn hm ↦
    hmn.not_ge (Nat.cast_le.mp (heq ▸ hm.equitableChromaticNumber_le))
  refine ⟨?_, hmin⟩
  by_contra hn_not
  have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ G.equitableChromaticNumber :=
    le_equitableChromaticNumber_iff.mpr fun m hm ↦ by
      by_contra! hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
      exacts [hmin m h1 hm, hn_not hm]
  exact absurd (Nat.cast_le.mp (heq ▸ hsucc)) (by omega)

/-- Every graph on a finite vertex type has finite equitable chromatic number. -/
theorem equitableChromaticNumber_ne_top [Finite V] (G : SimpleGraph V) :
    G.equitableChromaticNumber ≠ ⊤ := by
  cases nonempty_fintype V
  exact equitableChromaticNumber_ne_top_iff.mpr
    ⟨Fintype.card V, equitablyColorable_of_card_le le_rfl⟩

/-- Casting `G.equitableChromaticNumber.toNat` to `ℕ∞` recovers `G.equitableChromaticNumber`. -/
@[simp]
theorem coe_toNat_equitableChromaticNumber [Finite V] (G : SimpleGraph V) :
    (G.equitableChromaticNumber.toNat : ℕ∞) = G.equitableChromaticNumber :=
  ENat.natCast_toNat G.equitableChromaticNumber_ne_top

/-- Every finite simple graph `G` is equitably `G.equitableChromaticNumber.toNat`-colorable. -/
theorem equitablyColorable_toNat_equitableChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.EquitablyColorable G.equitableChromaticNumber.toNat :=
  (equitableChromaticNumber_eq_natCast_iff.mp G.coe_toNat_equitableChromaticNumber.symm).1

/-- No finite graph `G` is equitably `m`-colorable for `m < G.equitableChromaticNumber.toNat`. -/
theorem not_equitablyColorable_of_lt_toNat_equitableChromaticNumber [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hm : m < G.equitableChromaticNumber.toNat) : ¬ G.EquitablyColorable m :=
  (equitableChromaticNumber_eq_natCast_iff.mp G.coe_toNat_equitableChromaticNumber.symm).2 m hm

/-- Minimality of `G.equitableChromaticNumber.toNat` among equitable color counts. -/
theorem toNat_equitableChromaticNumber_le_of_equitablyColorable [Finite V] {G : SimpleGraph V}
    {n : ℕ} (h : G.EquitablyColorable n) : G.equitableChromaticNumber.toNat ≤ n := by
  by_contra! hlt; exact not_equitablyColorable_of_lt_toNat_equitableChromaticNumber hlt h

/-- On a nonempty finite vertex type, `G.equitableChromaticNumber.toNat` is strictly positive. -/
theorem toNat_equitableChromaticNumber_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.equitableChromaticNumber.toNat :=
  Nat.pos_of_ne_zero fun h0 ↦ not_isEmpty_of_nonempty V
    (equitablyColorable_zero_iff.mp (h0 ▸ G.equitablyColorable_toNat_equitableChromaticNumber))

/-- The ordinary chromatic number never exceeds the equitable chromatic number. -/
theorem chromaticNumber_le_equitableChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.equitableChromaticNumber := by
  rw [equitableChromaticNumber_def]; exact le_iInf₂ fun _ hn ↦ hn.colorable.chromaticNumber_le

/-- Spanning-subgraph monotonicity along `G₁ ≤ G₂`. -/
theorem equitableChromaticNumber_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.equitableChromaticNumber ≤ G₂.equitableChromaticNumber := by
  rw [equitableChromaticNumber_def, equitableChromaticNumber_def]
  exact iInf₂_mono' fun n hn ↦ ⟨n, hn.mono h, le_rfl⟩

/-- Graph isomorphisms preserve the equitable chromatic number. -/
theorem Iso.equitableChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.equitableChromaticNumber = H.equitableChromaticNumber := by
  simp only [equitableChromaticNumber_def, Set.mem_ofPred_eq, e.equitablyColorable_iff]

/-- `G.equitableChromaticNumber = 0` if and only if the vertex type `V` is empty. -/
@[simp] theorem equitableChromaticNumber_eq_zero_iff {G : SimpleGraph V} :
    G.equitableChromaticNumber = 0 ↔ IsEmpty V := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, equitableChromaticNumber_eq_natCast_iff,
    equitablyColorable_zero_iff]; simp

/-- `G.equitableChromaticNumber = 1` if and only if `G = ⊥` and `V` is nonempty. -/
theorem equitableChromaticNumber_eq_one_iff {G : SimpleGraph V} :
    G.equitableChromaticNumber = 1 ↔ G = ⊥ ∧ Nonempty V := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, equitableChromaticNumber_eq_natCast_iff,
    equitablyColorable_one_iff]
  refine and_congr_right' ⟨fun h ↦ not_isEmpty_iff.mp fun hemp ↦
    h 0 Nat.zero_lt_one (equitablyColorable_zero_iff.mpr hemp), fun _ m hm hmEq ↦ ?_⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  exact not_isEmpty_of_nonempty V (equitablyColorable_zero_iff.mp hmEq)

/-- `2 ≤ G.equitableChromaticNumber` if and only if `G` has at least one edge (`G ≠ ⊥`). -/
theorem two_le_equitableChromaticNumber_iff_ne_bot {G : SimpleGraph V} :
    2 ≤ G.equitableChromaticNumber ↔ G ≠ ⊥ := by
  refine ⟨fun h2 hbot ↦ ?_, fun hne ↦
    (two_le_chromaticNumber_iff_ne_bot.mpr hne).trans G.chromaticNumber_le_equitableChromaticNumber⟩
  have h1 : G.equitableChromaticNumber ≤ 1 := by
    simpa using (equitablyColorable_one_iff.mpr hbot).equitableChromaticNumber_le
  exact absurd (h2.trans h1) (by decide)

/-- Every finite clique in `G` has cardinality at most `G.equitableChromaticNumber`. -/
theorem IsClique.card_le_equitableChromaticNumber {G : SimpleGraph V} {s : Finset V}
    (h : G.IsClique s) : (s.card : ℕ∞) ≤ G.equitableChromaticNumber :=
  h.card_le_chromaticNumber.trans G.chromaticNumber_le_equitableChromaticNumber

/-- The clique number `G.cliqueNum` is at most `G.equitableChromaticNumber`. -/
theorem cliqueNum_le_equitableChromaticNumber (G : SimpleGraph V) :
    (G.cliqueNum : ℕ∞) ≤ G.equitableChromaticNumber :=
  G.cliqueNum_le_chromaticNumber.trans G.chromaticNumber_le_equitableChromaticNumber

/-- Every non-bipartite graph satisfies `3 ≤ G.equitableChromaticNumber`. -/
theorem three_le_equitableChromaticNumber_of_not_isBipartite {G : SimpleGraph V}
    (h : ¬ G.IsBipartite) : 3 ≤ G.equitableChromaticNumber := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, le_equitableChromaticNumber_iff]
  intro m hm; by_contra! hlt; exact h (hm.colorable.mono (by omega))

/-- On a finite vertex type, `G.equitableChromaticNumber ≤ Fintype.card V`. -/
theorem equitableChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.equitableChromaticNumber ≤ Fintype.card V :=
  (equitablyColorable_of_card_le le_rfl).equitableChromaticNumber_le

/-- Complete graphs on finite vertex types satisfy `equitableChromaticNumber = Fintype.card V`. -/
@[simp] theorem equitableChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).equitableChromaticNumber = Fintype.card V :=
  le_antisymm (equitableChromaticNumber_le_card ⊤)
    (by simpa using chromaticNumber_le_equitableChromaticNumber (⊤ : SimpleGraph V))

private lemma equitablyColorable_card_sub_one_of_ne_top [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) : G.EquitablyColorable (Fintype.card V - 1) := by
  classical
  obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hG
  let W := {x : V // x ≠ v}
  have hcardW : Fintype.card W = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp [Finset.mem_erase]),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  let fn : V → W := fun x ↦ if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
  have hfn_val : ∀ x : V, (fn x).val = if x = v then u else x := fun x ↦ by
    dsimp only [fn]; split_ifs <;> rfl
  let cW : G.Coloring W := Coloring.mk fn fun {a b} hadj heq ↦ by
    have hval : (if a = v then u else a) = if b = v then u else b := by
      simpa only [hfn_val] using congrArg Subtype.val heq
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact hadj.ne (ha.trans hb.symm)
    · subst ha; simp only [↓reduceIte, hb] at hval; subst hval; exact hnadj hadj.symm
    · subst hb; simp only [ha, ↓reduceIte] at hval; subst hval; exact hnadj hadj
    · simp only [ha, hb, ↓reduceIte] at hval; exact hadj.ne hval
  have hcW : cW.IsEquitable := by
    rw [Coloring.isEquitable_iff_card_filter]
    have hmem : ∀ (x : V) (w : W), cW x = w ↔ (if x = v then u else x) = w.val := fun x w ↦ by
      change fn x = w ↔ _; rw [Subtype.ext_iff, hfn_val]
    have hbounds : ∀ w : W, 1 ≤ #{x : V | cW x = w} ∧ #{x : V | cW x = w} ≤ 2 := fun w ↦ by
      by_cases hwu : w.val = u
      · have hset : ({x : V | cW x = w} : Finset V) = {u, v} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, hwu,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hxv : x = v <;> simp [hxv]
        rw [hset, Finset.card_pair huv]; omega
      · have hset : ({x : V | cW x = w} : Finset V) = {w.val} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem,
            Finset.mem_singleton]
          by_cases hxv : x = v
          · subst hxv; simp [Ne.symm hwu, Ne.symm w.property]
          · simp [hxv]
        rw [hset, Finset.card_singleton]; omega
    intro i j; have := hbounds i; have := hbounds j; omega
  let eW : W ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq hcardW
  exact ⟨coloringCongr Iso.refl eW cW, (Coloring.isEquitable_coloringCongr_iff ..).mpr hcW⟩

/-- On `[Fintype V]`, `G.equitableChromaticNumber = Fintype.card V` if and only if `G = ⊤`. -/
theorem equitableChromaticNumber_eq_card_iff [Fintype V] {G : SimpleGraph V} :
    G.equitableChromaticNumber = Fintype.card V ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ equitableChromaticNumber_top⟩
  by_contra hne
  obtain ⟨u, v, huv, _⟩ := ne_top_iff_exists_not_adj.mp hne
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have hle := (equitablyColorable_card_sub_one_of_ne_top hne).equitableChromaticNumber_le
  rw [h, Nat.cast_le] at hle; omega

/-- **Hajnal–Szemerédi bound**: `G.equitableChromaticNumber ≤ G.maxDegree + 1`. -/
theorem equitableChromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.equitableChromaticNumber ≤ G.maxDegree + 1 := by
  exact_mod_cast G.hajnal_szemeredi.equitableChromaticNumber_le

/-- Natural-number Hajnal–Szemerédi bound: `G.equitableChromaticNumber.toNat ≤ G.maxDegree + 1`. -/
theorem toNat_equitableChromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.equitableChromaticNumber.toNat ≤ G.maxDegree + 1 :=
  toNat_equitableChromaticNumber_le_of_equitablyColorable G.hajnal_szemeredi

end EquitableChromaticNumber

/-! ### 2. Nonempty-Fiber Equitability and Color Compression -/

section NonemptyEquitable

variable {V α : Type*}

/-- A proper coloring `c : G.Coloring α` is *nonempty-equitable* if any two nonempty color classes
have extended cardinalities differing by at most `1`. -/
def Coloring.IsNonemptyEquitable {G : SimpleGraph V} (c : G.Coloring α) : Prop :=
  ∀ i j : α, (c.colorClass i).Nonempty → (c.colorClass j).Nonempty →
    (c.colorClass i).encard ≤ (c.colorClass j).encard + 1

/-- Definitional unfolding of `SimpleGraph.Coloring.IsNonemptyEquitable`. -/
theorem Coloring.isNonemptyEquitable_def {G : SimpleGraph V} (c : G.Coloring α) :
    c.IsNonemptyEquitable = ∀ i j : α, (c.colorClass i).Nonempty → (c.colorClass j).Nonempty →
      (c.colorClass i).encard ≤ (c.colorClass j).encard + 1 := rfl

@[simp, grind =] theorem Coloring.isNonemptyEquitable_iff {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsNonemptyEquitable ↔ ∀ i j : α, (c.colorClass i).Nonempty → (c.colorClass j).Nonempty →
      (c.colorClass i).encard ≤ (c.colorClass j).encard + 1 := Iff.rfl

/-- Every equitable proper coloring is nonempty-equitable. -/
theorem Coloring.IsEquitable.isNonemptyEquitable {G : SimpleGraph V} {c : G.Coloring α}
    (hc : c.IsEquitable) : c.IsNonemptyEquitable :=
  fun i j _ _ ↦ (Coloring.isEquitable_iff_colorClass.mp hc) i j

/-- Finite-fiber characterization of `SimpleGraph.Coloring.IsNonemptyEquitable` via `c.fiber`. -/
theorem Coloring.isNonemptyEquitable_iff_fiber [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {c : G.Coloring α} :
    c.IsNonemptyEquitable ↔ ∀ i j : α, (c.fiber i).Nonempty → (c.fiber j).Nonempty →
      #(c.fiber i) ≤ #(c.fiber j) + 1 := by
  rw [Coloring.isNonemptyEquitable_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [← c.coe_fiber i, ← c.coe_fiber j, Finset.coe_nonempty, Finset.coe_nonempty,
    Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
  exact imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by norm_cast

/-- **Compression of nonempty-equitable colorings**: restricting a nonempty-equitable coloring
`c : G.Coloring α` on finite vertex and color sets to the finset `used` of inhabited colors yields
`#used ≤ Fintype.card α` (`1 ≤ #used` if `Nonempty V`), an equitable `c' : G.Coloring (Fin #used)`,
and `e : Fin #used ≃ {i : α // i ∈ used}` with `c'.fiber j = c.fiber (e j).1`. -/
theorem Coloring.exists_equitable_of_isNonemptyEquitable [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsNonemptyEquitable) :
    let used : Finset α := Finset.univ.filter (fun i : α ↦ (c.fiber i).Nonempty)
    #used ≤ Fintype.card α ∧
      (Nonempty V → 1 ≤ #used) ∧
      ∃ (c' : G.Coloring (Fin #used)) (e : Fin #used ≃ {i : α // i ∈ used}),
        c'.IsEquitable ∧
        (∀ j : Fin #used, c'.fiber j = c.fiber (e j).val) ∧
        G.EquitablyColorable #used ∧
        Finset.univ.sup (fun i : α ↦ #(c.fiber i)) =
          Finset.univ.sup (fun j : Fin #used ↦ #(c'.fiber j)) := by
  intro used
  have hcard_le : #used ≤ Fintype.card α :=
    (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
  have hv_mem : ∀ v : V, c v ∈ used := fun v ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (c.mem_fiber _ v).mpr rfl⟩
  have hpos : Nonempty V → 1 ≤ #used := fun ⟨v₀⟩ ↦ Finset.card_pos.mpr ⟨c v₀, hv_mem v₀⟩
  let e : Fin #used ≃ {i : α // i ∈ used} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe used)).symm
  let c' : G.Coloring (Fin #used) := Coloring.mk (fun v ↦ e.symm ⟨c v, hv_mem v⟩)
    fun {u w} hadj heq ↦ c.valid hadj (congrArg Subtype.val (e.symm.injective heq))
  have hfib : ∀ j : Fin #used, c'.fiber j = c.fiber (e j).val := fun j ↦ by
    ext v; rw [c'.mem_fiber, c.mem_fiber]
    change e.symm ⟨c v, hv_mem v⟩ = j ↔ c v = (e j).val
    rw [Equiv.symm_apply_eq, Subtype.ext_iff]
  have hc' : c'.IsEquitable := by
    rw [← Coloring.isEquitableColoring_iff_isEquitable, Coloring.isEquitableColoring_iff]
    intro j₁ j₂; rw [hfib j₁, hfib j₂]
    exact (Coloring.isNonemptyEquitable_iff_fiber.mp hc) (e j₁).val (e j₂).val
      (Finset.mem_filter.mp (e j₁).property).2 (Finset.mem_filter.mp (e j₂).property).2
  have hsup : Finset.univ.sup (fun i : α ↦ #(c.fiber i)) =
      Finset.univ.sup (fun j : Fin #used ↦ #(c'.fiber j)) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
    · by_cases hi : (c.fiber i).Nonempty
      · have hi_used : i ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        let j : Fin #used := e.symm ⟨i, hi_used⟩
        have hej : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi_used⟩)
        rw [← hej, ← hfib j]
        exact Finset.le_sup (f := fun k : Fin #used ↦ #(c'.fiber k)) (Finset.mem_univ j)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hi, Finset.card_empty]; exact Nat.zero_le _
    · rw [hfib j]; exact Finset.le_sup (f := fun i : α ↦ #(c.fiber i)) (Finset.mem_univ (e j).val)
  exact ⟨hcard_le, hpos, c', e, hc', hfib, ⟨c', hc'⟩, hsup⟩

/-- On any finite vertex type, taking the infimum of `n` over nonempty-equitable `Fin n`-colorings
yields `G.equitableChromaticNumber`. -/
theorem iInf_isNonemptyEquitable_eq_equitableChromaticNumber [Finite V] (G : SimpleGraph V) :
    (⨅ n ∈ {n : ℕ | ∃ c : G.Coloring (Fin n), c.IsNonemptyEquitable}, (n : ℕ∞)) =
      G.equitableChromaticNumber := by
  cases nonempty_fintype V
  refine le_antisymm ?_ (le_iInf₂ fun n ⟨c, hc⟩ ↦ ?_)
  · rw [equitableChromaticNumber_def]
    exact iInf₂_mono' fun n ⟨c, hc⟩ ↦ ⟨n, ⟨c, hc.isNonemptyEquitable⟩, le_rfl⟩
  · obtain ⟨hle, _, _, _, _, _, hEqCol, _⟩ := c.exists_equitable_of_isNonemptyEquitable hc
    rw [Fintype.card_fin] at hle
    exact hEqCol.equitableChromaticNumber_le.trans (Nat.cast_le.mpr hle)

end NonemptyEquitable

/-! ### 3. Maximum Equitable Color Class Cardinality and Ceiling/Reciprocal Laws -/

section MaxEquitableClassCard

variable {V : Type*}

/-- Rational floor bridge: for `n p : ℕ` with `1 ≤ p`, `⌊(n : ℚ) / (p : ℚ)⌋ = ((n / p : ℕ) : ℤ)`. -/
theorem nat_div_eq_int_floor_rat {n p : ℕ} (hp : 1 ≤ p) :
    ⌊(n : ℚ) / (p : ℚ)⌋ = ((n / p : ℕ) : ℤ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨(le_div_iff₀ hp_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n p),
    (div_lt_iff₀ hp_pos).mpr ?_⟩
  have hmod : n % p < p := Nat.mod_lt n hp
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  exact_mod_cast (show n < (n / p + 1) * p by nlinarith)

/-- Rational ceiling bridge: for `n p : ℕ` with `1 ≤ p`,
`⌈(n : ℚ) / (p : ℚ)⌉ = (((n + p - 1) / p : ℕ) : ℤ)`. -/
theorem nat_ceil_div_eq_int_ceil_rat {n p : ℕ} (hp : 1 ≤ p) :
    ⌈(n : ℚ) / (p : ℚ)⌉ = (((n + p - 1) / p : ℕ) : ℤ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
  set q : ℕ := (n + p - 1) / p
  have hdiv : p * q + (n + p - 1) % p = n + p - 1 := Nat.div_add_mod (n + p - 1) p
  have hmod : (n + p - 1) % p < p := Nat.mod_lt (n + p - 1) hp
  have hqp_le : q * p ≤ n + p - 1 := Nat.div_mul_le_self (n + p - 1) p
  have hn_le : n ≤ q * p := by rw [mul_comm]; omega
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  refine ⟨(lt_div_iff₀ hp_pos).mpr ?_, (div_le_iff₀ hp_pos).mpr (by exact_mod_cast hn_le)⟩
  have hqp_int : (q : ℤ) * (p : ℤ) ≤ (n : ℤ) + (p : ℤ) - 1 := by
    have h1 : (q * p : ℕ) ≤ n + (p - 1) := by rwa [Nat.add_sub_assoc hp] at hqp_le
    have h2 : ((q * p : ℕ) : ℤ) ≤ ((n + (p - 1) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp, Nat.cast_one] at h2; linarith
  have hlt : ((q : ℤ) - 1) * (p : ℤ) < (n : ℤ) := by linarith
  exact_mod_cast hlt

/-- Every equitable `Fin p`-coloring (`1 ≤ p`) of `G` attains a fiber of cardinality
`(Fintype.card V + p - 1) / p`. -/
theorem Coloring.exists_card_fiber_eq_ceil_div [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (hp : 1 ≤ p) {c : G.Coloring (Fin p)} (hc : c.IsEquitable) :
    ∃ i : Fin p, #(c.fiber i) = (Fintype.card V + p - 1) / p := by
  have hc' : c.IsEquitableColoring := Coloring.isEquitableColoring_iff_isEquitable.mpr hc
  have huniv : (Finset.univ : Finset (Fin p)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hp)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin p ↦ #(c.fiber i)) huniv
  refine ⟨i₀, le_antisymm (hc'.card_fiber_le_ceil_div hp i₀) ?_⟩
  have hsum : Fintype.card V ≤ #(c.fiber i₀) * p := by
    calc Fintype.card V = ∑ j : Fin p, #(c.fiber j) := c.sum_card_fiber.symm
      _ ≤ ∑ _j : Fin p, #(c.fiber i₀) := Finset.sum_le_sum fun j hj ↦ hi₀ j hj
      _ = #(c.fiber i₀) * p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  calc (Fintype.card V + p - 1) / p
      ≤ (#(c.fiber i₀) * p + (p - 1)) / p := Nat.div_le_div_right (by omega)
    _ = #(c.fiber i₀) + (p - 1) / p := by
        rw [add_comm, Nat.add_mul_div_right _ _ hp, add_comm]
    _ = #(c.fiber i₀) := by rw [Nat.div_eq_of_lt (by omega), add_zero]

/-- For `1 ≤ p` and an equitable `Fin p`-coloring `c` of `G`, the supremum of fiber cardinalities
equals `(Fintype.card V + p - 1) / p`. -/
theorem Coloring.sup_card_fiber_eq_ceil_div [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (hp : 1 ≤ p) {c : G.Coloring (Fin p)} (hc : c.IsEquitable) :
    (Finset.univ : Finset (Fin p)).sup (fun i ↦ #(c.fiber i)) = (Fintype.card V + p - 1) / p := by
  have hc' : c.IsEquitableColoring := Coloring.isEquitableColoring_iff_isEquitable.mpr hc
  obtain ⟨i₀, hi₀⟩ := c.exists_card_fiber_eq_ceil_div hp hc
  refine le_antisymm (Finset.sup_le fun i _ ↦ hc'.card_fiber_le_ceil_div hp i) ?_
  rw [← hi₀]; exact Finset.le_sup (f := fun i : Fin p ↦ #(c.fiber i)) (Finset.mem_univ i₀)

/-- The *maximum equitable color class cardinality* $\beta_=(G)$ of a finite graph `G` is the
supremum in `ℕ` of `#(c.fiber i)` across all `p`, equitable `c : G.Coloring (Fin p)`, and `i`. -/
noncomputable def maxEquitableClassCard [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {b : ℕ | ∃ p : ℕ, ∃ c : G.Coloring (Fin p), c.IsEquitable ∧ ∃ i : Fin p, #(c.fiber i) = b}

/-- Definitional unfolding of `SimpleGraph.maxEquitableClassCard`. -/
theorem maxEquitableClassCard_def [Fintype V] (G : SimpleGraph V) :
    G.maxEquitableClassCard = sSup {b : ℕ | ∃ p : ℕ, ∃ c : G.Coloring (Fin p), c.IsEquitable ∧
      ∃ i : Fin p, #(c.fiber i) = b} := rfl

/-- The set of equitable fiber cardinalities of `G` is bounded above by `Fintype.card V`. -/
theorem bddAbove_equitableClassCard_set [Fintype V] (G : SimpleGraph V) :
    BddAbove {b : ℕ | ∃ p : ℕ, ∃ c : G.Coloring (Fin p), c.IsEquitable ∧
      ∃ i : Fin p, #(c.fiber i) = b} :=
  ⟨Fintype.card V, fun _ ⟨_, c, _, i, hi⟩ ↦ hi ▸ Finset.card_le_univ (c.fiber i)⟩

/-- `G.maxEquitableClassCard` never exceeds `Fintype.card V`. -/
theorem maxEquitableClassCard_le_card [Fintype V] (G : SimpleGraph V) :
    G.maxEquitableClassCard ≤ Fintype.card V := by
  rw [maxEquitableClassCard_def]
  exact csSup_le' fun _ ⟨_, c, _, i, hi⟩ ↦ hi ▸ Finset.card_le_univ (c.fiber i)

/-- Every fiber of an equitable `Fin p`-coloring has cardinality `≤ G.maxEquitableClassCard`. -/
theorem card_fiber_le_maxEquitableClassCard [Fintype V] {G : SimpleGraph V} {p : ℕ}
    {c : G.Coloring (Fin p)} (hc : c.IsEquitable) (i : Fin p) :
    #(c.fiber i) ≤ G.maxEquitableClassCard :=
  le_csSup G.bddAbove_equitableClassCard_set ⟨p, c, hc, i, rfl⟩

/-- **Exact ceiling formula for `maxEquitableClassCard`** on `[Fintype V] [Nonempty V]`. -/
theorem maxEquitableClassCard_eq_ceil_div [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.maxEquitableClassCard = (Fintype.card V + G.equitableChromaticNumber.toNat - 1) /
      G.equitableChromaticNumber.toNat := by
  set χ := G.equitableChromaticNumber.toNat
  have hχ_pos : 1 ≤ χ := G.toNat_equitableChromaticNumber_pos
  obtain ⟨c₀, hc₀⟩ := G.equitablyColorable_toNat_equitableChromaticNumber
  obtain ⟨i₀, hi₀⟩ := c₀.exists_card_fiber_eq_ceil_div hχ_pos hc₀
  refine le_antisymm ?_ (hi₀ ▸ card_fiber_le_maxEquitableClassCard hc₀ i₀)
  rw [maxEquitableClassCard_def]
  refine csSup_le ⟨#(c₀.fiber i₀), χ, c₀, hc₀, i₀, rfl⟩ ?_
  rintro b ⟨p, c, hc, i, rfl⟩
  have hp_pos : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr fun hp0 ↦ Fin.elim0 (hp0 ▸ i)
  have hχ_le_p : χ ≤ p := toNat_equitableChromaticNumber_le_of_equitablyColorable ⟨c, hc⟩
  have hfib_le : #(c.fiber i) ≤ (Fintype.card V + p - 1) / p :=
    (Coloring.isEquitableColoring_iff_isEquitable.mpr hc).card_fiber_le_ceil_div hp_pos i
  have hceil_anti : (Fintype.card V + p - 1) / p ≤ (Fintype.card V + χ - 1) / χ := by
    have hrat : (Fintype.card V : ℚ) / (p : ℚ) ≤ (Fintype.card V : ℚ) / (χ : ℚ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hχ_le_p)
    have hint := Int.ceil_mono hrat
    rw [nat_ceil_div_eq_int_ceil_rat hp_pos, nat_ceil_div_eq_int_ceil_rat hχ_pos] at hint
    exact Int.ofNat_le.mp hint
  exact hfib_le.trans hceil_anti

/-- Rational ceiling form of `SimpleGraph.maxEquitableClassCard_eq_ceil_div`. -/
theorem cast_maxEquitableClassCard_eq_ceil_rat [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (G.maxEquitableClassCard : ℤ) =
      ⌈(Fintype.card V : ℚ) / (G.equitableChromaticNumber.toNat : ℚ)⌉ := by
  rw [G.maxEquitableClassCard_eq_ceil_div,
    nat_ceil_div_eq_int_ceil_rat G.toNat_equitableChromaticNumber_pos]

/-- Every optimal equitable coloring attains maximum fiber cardinality `G.maxEquitableClassCard`. -/
theorem Coloring.sup_card_fiber_eq_maxEquitableClassCard [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {c : G.Coloring (Fin G.equitableChromaticNumber.toNat)}
    (hc : c.IsEquitable) :
    (Finset.univ : Finset (Fin G.equitableChromaticNumber.toNat)).sup (fun i ↦ #(c.fiber i)) =
      G.maxEquitableClassCard := by
  rw [c.sup_card_fiber_eq_ceil_div G.toNat_equitableChromaticNumber_pos hc,
    G.maxEquitableClassCard_eq_ceil_div]

/-- Attainment of `G.maxEquitableClassCard` by an optimal equitable coloring on `[Nonempty V]`. -/
theorem exists_equitable_card_fiber_eq_maxEquitableClassCard [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ c : G.Coloring (Fin G.equitableChromaticNumber.toNat), c.IsEquitable ∧
      ∃ i : Fin G.equitableChromaticNumber.toNat, #(c.fiber i) = G.maxEquitableClassCard := by
  obtain ⟨c, hc⟩ := G.equitablyColorable_toNat_equitableChromaticNumber
  obtain ⟨i, hi⟩ := c.exists_card_fiber_eq_ceil_div G.toNat_equitableChromaticNumber_pos hc
  exact ⟨c, hc, i, hi.trans G.maxEquitableClassCard_eq_ceil_div.symm⟩

/-- **Reciprocal lower bound on `equitableChromaticNumber`** from an upper bound `β₀ : ℤ` on all
equitable fiber cardinalities on `[Fintype V] [Nonempty V]`. -/
theorem ceil_div_le_equitableChromaticNumber_of_ub [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {β₀ : ℤ} (hub : ∀ p (c : G.Coloring (Fin p)), c.IsEquitable → ∀ i : Fin p,
      (#(c.fiber i) : ℤ) ≤ β₀) :
    1 ≤ β₀ ∧ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) := by
  set χ := G.equitableChromaticNumber.toNat
  have hχ_pos : 1 ≤ χ := G.toNat_equitableChromaticNumber_pos
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨c, hc⟩ := G.equitablyColorable_toNat_equitableChromaticNumber
  obtain ⟨i₀, hi₀⟩ := c.exists_card_fiber_eq_ceil_div hχ_pos hc
  have hi₀_pos : 1 ≤ #(c.fiber i₀) := hi₀ ▸ (Nat.le_div_iff_mul_le hχ_pos).mpr (by omega)
  have hβ_pos : 1 ≤ β₀ := le_trans (by exact_mod_cast hi₀_pos) (hub χ c hc i₀)
  refine ⟨hβ_pos, Int.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr ?_)⟩
  have hsum : (Fintype.card V : ℤ) ≤ (χ : ℤ) * β₀ := by
    calc (Fintype.card V : ℤ) = ∑ i : Fin χ, (#(c.fiber i) : ℤ) := mod_cast c.sum_card_fiber.symm
      _ ≤ ∑ _i : Fin χ, β₀ := Finset.sum_le_sum fun i _ ↦ hub χ c hc i
      _ = (χ : ℤ) * β₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast hsum

/-- **Sharp reciprocal upper bounds on `equitableChromaticNumber`** when
`2 ≤ G.maxEquitableClassCard` on `[Fintype V] [Nonempty V]`. -/
theorem toNat_equitableChromaticNumber_le_of_two_le_maxEquitableClassCard [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (h2 : 2 ≤ G.maxEquitableClassCard) :
    G.equitableChromaticNumber.toNat ≤ (Fintype.card V - 1) / (G.maxEquitableClassCard - 1) ∧
      (G.equitableChromaticNumber.toNat : ℤ) <
        ⌈(Fintype.card V : ℚ) / ((G.maxEquitableClassCard : ℚ) - 1)⌉ := by
  set χ := G.equitableChromaticNumber.toNat; set β := G.maxEquitableClassCard
  have hχ_pos : 1 ≤ χ := G.toNat_equitableChromaticNumber_pos
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hlt_div := (Int.ceil_eq_iff.mp G.cast_maxEquitableClassCard_eq_ceil_rat.symm).1
  have hmul_q : ((β : ℚ) - 1) * (χ : ℚ) < (Fintype.card V : ℚ) := by
    simpa using (lt_div_iff₀ (by positivity : (0 : ℚ) < χ)).mp hlt_div
  have hmul_nat : χ * (β - 1) < Fintype.card V := (Nat.cast_lt (α := ℚ)).mp <| by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ β), Nat.cast_one, mul_comm]; exact hmul_q
  refine ⟨(Nat.le_div_iff_mul_le (by omega : 1 ≤ β - 1)).mpr (by omega), ?_⟩
  have hβ1_qpos : (0 : ℚ) < (β : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (β : ℚ) := mod_cast h2; linarith
  have hχ_lt_q : (((χ : ℤ) : ℚ)) < (Fintype.card V : ℚ) / ((β : ℚ) - 1) := by
    rw [Int.cast_natCast, lt_div_iff₀ hβ1_qpos]; linarith
  exact Int.cast_lt.mp (hχ_lt_q.trans_le (Int.le_ceil _))

/-- If `G.maxEquitableClassCard = 1` on `[Fintype V] [Nonempty V]`, then `G = ⊤`. -/
theorem eq_top_of_maxEquitableClassCard_eq_one [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h1 : G.maxEquitableClassCard = 1) : G = ⊤ := by
  have hχ_pos : (0 : ℚ) < (G.equitableChromaticNumber.toNat : ℚ) := by
    have := G.toNat_equitableChromaticNumber_pos; positivity
  have hceil : ⌈(Fintype.card V : ℚ) / (G.equitableChromaticNumber.toNat : ℚ)⌉ = 1 := by
    simpa [h1] using G.cast_maxEquitableClassCard_eq_ceil_rat.symm
  have hdiv_le : (Fintype.card V : ℚ) / (G.equitableChromaticNumber.toNat : ℚ) ≤ 1 := by
    simpa using Int.ceil_le.mp hceil.le
  have hcard_le : Fintype.card V ≤ G.equitableChromaticNumber.toNat :=
    mod_cast (div_le_iff₀ hχ_pos).mp hdiv_le |>.trans_eq (one_mul _)
  have hχ_le : G.equitableChromaticNumber.toNat ≤ Fintype.card V := Nat.cast_le.mp
    (G.coe_toNat_equitableChromaticNumber.trans_le G.equitableChromaticNumber_le_card)
  exact equitableChromaticNumber_eq_card_iff.mp <|
    G.coe_toNat_equitableChromaticNumber ▸ congrArg Nat.cast (le_antisymm hχ_le hcard_le)

/-- On a nonempty finite vertex type `V`, `(⊤ : SimpleGraph V).maxEquitableClassCard = 1`. -/
@[simp] theorem maxEquitableClassCard_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).maxEquitableClassCard = 1 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [maxEquitableClassCard_eq_ceil_div, equitableChromaticNumber_top, ENat.toNat_natCast]
  calc (Fintype.card V + Fintype.card V - 1) / Fintype.card V
      = (1 * Fintype.card V + (Fintype.card V - 1)) / Fintype.card V := by congr 1; omega
    _ = 1 + (Fintype.card V - 1) / Fintype.card V := by
        rw [add_comm, Nat.add_mul_div_right _ _ hn, add_comm]
    _ = 1 := by rw [Nat.div_eq_of_lt (by omega), add_zero]

/-- On `[Fintype V] [Nonempty V]`, `G.maxEquitableClassCard = 1` iff `G = ⊤`. -/
theorem maxEquitableClassCard_eq_one_iff [Fintype V] [Nonempty V] {G : SimpleGraph V} :
    G.maxEquitableClassCard = 1 ↔ G = ⊤ :=
  ⟨eq_top_of_maxEquitableClassCard_eq_one, fun h ↦ h ▸ maxEquitableClassCard_top⟩

end MaxEquitableClassCard

/-! ### 4. Structural Non-Monotonicity Phenomena and Concrete Benchmarks -/

section PhenomenaAndBenchmarks

/-- The complete bipartite graph $K_{3, 3}$ is equitably $2$-colorable. -/
theorem equitablyColorable_completeBipartiteGraph_fin_three_three_two :
    (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 2 := by
  rw [equitablyColorable_iff_exists_card_fiber_eq
    (by simp : Fintype.card (Fin 3 ⊕ Fin 3) = 2 * 3)]
  let col : Fin 3 ⊕ Fin 3 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let c : (completeBipartiteGraph (Fin 3) (Fin 3)).Coloring (Fin 2) := Coloring.mk col
    fun {u v} hadj ↦ by rcases u with u | u <;> rcases v with v | v <;> simp [col] at hadj ⊢
  have h0 : #(c.fiber 0) = 3 := by
    have hset : c.fiber 0 = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; rw [c.mem_fiber]; change col x = 0 ↔ _; rcases x with u | v <;> simp [col]
    rw [hset]; simp
  have hsum := c.sum_card_fiber
  rw [Fin.sum_univ_two, h0, show Fintype.card (Fin 3 ⊕ Fin 3) = 6 by simp] at hsum
  exact ⟨c, Fin.forall_fin_two.mpr ⟨h0, by omega⟩⟩

/-- **Non-monotonicity in color count**: $K_{3, 3}$ is equitably $2$-colorable yet *not* equitably
$3$-colorable. -/
theorem equitablyColorable_two_and_not_three_completeBipartiteGraph :
    (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 2 ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 3 :=
  ⟨equitablyColorable_completeBipartiteGraph_fin_three_three_two,
    not_equitablyColorable_completeBipartiteGraph_fin_three_three⟩

/-- The equitable chromatic number of $K_{3, 3}$ is `2`. -/
theorem equitableChromaticNumber_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).equitableChromaticNumber = 2 := by
  refine le_antisymm
    equitablyColorable_completeBipartiteGraph_fin_three_three_two.equitableChromaticNumber_le ?_
  exact two_le_equitableChromaticNumber_iff_ne_bot.mpr
    (ne_bot_iff_exists_adj.mpr ⟨.inl 0, .inr 0, by simp⟩)

/-- The ordinary chromatic number of the star $K_{1, 3}$ is `2`. -/
theorem chromaticNumber_completeBipartiteGraph_fin_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).chromaticNumber = 2 :=
  CompleteBipartiteGraph.chromaticNumber

/-- The equitable chromatic number of the star $K_{1, 3}$ is `3`. -/
theorem equitableChromaticNumber_completeBipartiteGraph_fin_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).equitableChromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, equitableChromaticNumber_eq_natCast_iff]
  refine ⟨?_, fun m hm hEq ↦ ?_⟩
  · rw [equitablyColorable_iff_isEquitableColoring]
    let col : Fin 1 ⊕ Fin 3 → Fin 3 := fun
      | .inl _ => 0 | .inr j => if j.val < 2 then 1 else 2
    let c : (completeBipartiteGraph (Fin 1) (Fin 3)).Coloring (Fin 3) :=
      Coloring.mk col fun {u v} hadj ↦ by
        rcases u with u | u <;> rcases v with v | v
        · simp at hadj
        · simp only [col]; split_ifs <;> decide
        · simp only [col]; split_ifs <;> decide
        · simp at hadj
    have h0 : #(c.fiber 0) = 1 := by
      have hset : c.fiber 0 = {Sum.inl 0} := by
        ext x; rw [c.mem_fiber]; change col x = 0 ↔ _
        rcases x with u | v; · fin_cases u; simp [col]
        · fin_cases v <;> simp [col]
      rw [hset]; simp
    have h1 : #(c.fiber 1) = 2 := by
      have hset : c.fiber 1 = {Sum.inr 0, Sum.inr 1} := by
        ext x; rw [c.mem_fiber]; change col x = 1 ↔ _
        rcases x with u | v; · fin_cases u; simp [col]
        · fin_cases v <;> simp [col]
      rw [hset]; decide
    have hsum := c.sum_card_fiber
    rw [Fin.sum_univ_three, h0, h1, show Fintype.card (Fin 1 ⊕ Fin 3) = 4 by simp] at hsum
    have hbounds : ∀ i : Fin 3, 1 ≤ #(c.fiber i) ∧ #(c.fiber i) ≤ 2 :=
      fun | 0 => by omega | 1 => by omega | 2 => by omega
    exact ⟨c, fun i j ↦ by have := hbounds i; have := hbounds j; omega⟩
  · interval_cases m
    · exact not_isEmpty_of_nonempty (Fin 1 ⊕ Fin 3) (equitablyColorable_zero_iff.mp hEq)
    · have hadj : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
      rw [equitablyColorable_one_iff.mp hEq] at hadj; exact hadj
    · exact not_equitablyColorable_completeBipartiteGraph_fin_one_three_two hEq

/-- Adding two isolated vertices to $K_{1, 3}$ drops the equitable chromatic number to `2`. -/
theorem equitableChromaticNumber_star_sum_bot :
    (completeBipartiteGraph (Fin 1) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 2))).equitableChromaticNumber =
      2 := by
  set G₁ := completeBipartiteGraph (Fin 1) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 2))
  have h2_le : 2 ≤ G₁.equitableChromaticNumber := two_le_equitableChromaticNumber_iff_ne_bot.mpr
    (ne_bot_iff_exists_adj.mpr ⟨.inl (.inl 0), .inl (.inr 0), by simp [G₁]⟩)
  have hEq2 : G₁.EquitablyColorable 2 := by
    rw [equitablyColorable_iff_exists_card_fiber_eq
      (by simp : Fintype.card ((Fin 1 ⊕ Fin 3) ⊕ Fin 2) = 2 * 3)]
    let col : (Fin 1 ⊕ Fin 3) ⊕ Fin 2 → Fin 2 :=
      Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
    let c : G₁.Coloring (Fin 2) := Coloring.mk col fun {u v} hadj ↦ by
      rcases u with (u | u) | u <;> rcases v with (v | v) | v <;> simp [G₁, col] at hadj ⊢
    have h1 : #(c.fiber 1) = 3 := by
      have hset : c.fiber 1 = (Finset.univ : Finset (Fin 3)).image (Sum.inl ∘ Sum.inr) := by
        ext x; rw [c.mem_fiber]; change col x = 1 ↔ _; rcases x with (u | u) | u <;> simp [col]
      rw [hset, Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective)]; simp
    have hsum := c.sum_card_fiber
    rw [Fin.sum_univ_two, h1, show Fintype.card ((Fin 1 ⊕ Fin 3) ⊕ Fin 2) = 6 by simp] at hsum
    exact ⟨c, Fin.forall_fin_two.mpr ⟨by omega, h1⟩⟩
  exact le_antisymm hEq2.equitableChromaticNumber_le h2_le

/-- **Failure of induced-subgraph monotonicity and component-maximum below** on
`G₁ := completeBipartiteGraph (Fin 1) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 2))`. -/
theorem equitableChromaticNumber_induce_inl_star_sum_bot :
    let G₁ := completeBipartiteGraph (Fin 1) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 2))
    (G₁.induce (Set.range Sum.inl)).equitableChromaticNumber = 3 ∧
      G₁.equitableChromaticNumber < (G₁.induce (Set.range Sum.inl)).equitableChromaticNumber := by
  intro G₁
  let eInl : Fin 1 ⊕ Fin 3 ≃ Set.range (Sum.inl : Fin 1 ⊕ Fin 3 → (Fin 1 ⊕ Fin 3) ⊕ Fin 2) :=
    { toFun := fun x ↦ ⟨Sum.inl x, x, rfl⟩
      invFun := fun y ↦ match y.val with | .inl x => x | .inr _ => .inl 0
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨_, x, rfl⟩; rfl }
  let iso : completeBipartiteGraph (Fin 1) (Fin 3) ≃g G₁.induce (Set.range Sum.inl) :=
    { toEquiv := eInl, map_rel_iff' := by intro u v; simp [G₁, eInl] }
  have hind : (G₁.induce (Set.range Sum.inl)).equitableChromaticNumber = 3 := by
    rw [← iso.equitableChromaticNumber_eq,
      equitableChromaticNumber_completeBipartiteGraph_fin_one_three]
  exact ⟨hind, by rw [equitableChromaticNumber_star_sum_bot, hind]; decide⟩

/-- **Failure of component-maximum above**: for
`G₂ := (⊤ : SimpleGraph (Fin 3)) ⊕g completeBipartiteGraph (Fin 3) (Fin 3)`, the components have
equitable chromatic numbers `3` and `2`, whereas `G₂.equitableChromaticNumber = 4`. -/
theorem equitableChromaticNumber_top_sum_completeBipartiteGraph :
    let G₂ := (⊤ : SimpleGraph (Fin 3)) ⊕g completeBipartiteGraph (Fin 3) (Fin 3)
    (⊤ : SimpleGraph (Fin 3)).equitableChromaticNumber = 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).equitableChromaticNumber = 2 ∧
      G₂.equitableChromaticNumber = 4 := by
  intro G₂; classical
  refine ⟨by simp, equitableChromaticNumber_completeBipartiteGraph_fin_three_three, ?_⟩
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, equitableChromaticNumber_eq_natCast_iff]
  refine ⟨equitablyColorable_of_forall_degree_lt (r := 4) (by decide) fun x ↦ ?_,
    fun m hm hEq ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    have hlt : #(Finset.univ.filter (G₂.Adj x)) < 4 := by
      rcases x with u | (v | w)
      · have hsub : Finset.univ.filter (G₂.Adj (.inl u)) ⊆
            ((Finset.univ : Finset (Fin 3)).erase u).image Sum.inl := by
          rintro (a | b) h
          · exact Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨((Finset.mem_filter.mp h).2).symm, Finset.mem_univ a⟩)
          · simp [G₂] at h
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt (by simp)
      · have hsub : Finset.univ.filter (G₂.Adj (.inr (.inl v))) ⊆
            (Finset.univ : Finset (Fin 3)).image (fun b ↦ .inr (.inr b)) := by
          rintro (a | (a | b)) h <;> simp [G₂] at h ⊢
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt (by simp)
      · have hsub : Finset.univ.filter (G₂.Adj (.inr (.inr w))) ⊆
            (Finset.univ : Finset (Fin 3)).image (fun a ↦ .inr (.inl a)) := by
          rintro (a | (a | b)) h <;> simp [G₂] at h ⊢
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt (by simp)
    refine lt_of_le_of_lt (Finset.card_le_card fun y hy ↦ ?_) hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simpa only [mem_neighborFinset] using hy⟩
  · have h3_le : (3 : ℕ∞) ≤ m := (by simp : (3 : ℕ∞) = (⊤ : SimpleGraph (Fin 3)).chromaticNumber
      ).trans_le ((chromaticNumber_mono_of_hom Embedding.sumInl.toHom).trans
        hEq.colorable.chromaticNumber_le)
    obtain rfl : m = 3 := by have : 3 ≤ m := Nat.cast_le.mp h3_le; omega
    obtain ⟨c, hc⟩ := equitablyColorable_iff_isEquitableColoring.mp hEq
    have hfib3 : ∀ i : Fin 3, #(c.fiber i) = 3 :=
      (c.isEquitableColoring_fin_iff_forall_card_fiber_eq
        (by simp : Fintype.card (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) = 3 * 3)).mp hc
    let fL : Fin 3 → Fin 3 := fun u ↦ c (.inl u)
    have hfL_inj : Function.Injective fL := fun u v huv ↦ by
      by_contra hne; exact c.valid (sum_adj_inl.mpr hne) huv
    have hfL_surj : Function.Surjective fL := Finite.injective_iff_surjective.mp hfL_inj
    let cR : (completeBipartiteGraph (Fin 3) (Fin 3)).Coloring (Fin 3) :=
      c.comap Embedding.sumInr.toHom
    have hcR_fib : ∀ i : Fin 3, #(cR.fiber i) = 2 := fun i ↦ by
      obtain ⟨u₀, hu₀⟩ := hfL_surj i
      have hsplit : c.fiber i = insert (Sum.inl u₀)
          ((cR.fiber i).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        ext x; rcases x with u | w
        · simp only [Coloring.mem_fiber, Finset.mem_insert, Sum.inl.injEq, Finset.mem_map,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
          exact ⟨fun h ↦ hfL_inj (h.trans hu₀.symm), fun h ↦ h ▸ hu₀⟩
        · simp only [Coloring.mem_fiber, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map,
            Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]; rfl
      have hnotMem : Sum.inl u₀ ∉ (cR.fiber i).map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
      have hcard := congrArg Finset.card hsplit
      rw [hfib3 i, Finset.card_insert_of_notMem hnotMem, Finset.card_map] at hcard; omega
    exact not_equitablyColorable_completeBipartiteGraph_fin_three_three
      ((equitablyColorable_iff_exists_card_fiber_eq
        (by simp : Fintype.card (Fin 3 ⊕ Fin 3) = 3 * 2)).mpr ⟨cR, hcR_fib⟩)

/-- The $5$-cycle `cycleGraph 5` is not bipartite. -/
theorem cycleGraph_five_not_isBipartite : ¬ (cycleGraph 5).IsBipartite := fun h ↦ by
  have hle := h.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at hle
  exact absurd hle (by decide)

/-- The equitable chromatic number of `cycleGraph 5` is `3`. -/
theorem equitableChromaticNumber_cycleGraph_five :
    (cycleGraph 5).equitableChromaticNumber = 3 :=
  le_antisymm (equitablyColorable_of_forall_degree_lt (by decide) fun v ↦ by
    rw [cycleGraph_degree_three_le (n := 2)]; decide).equitableChromaticNumber_le
    (three_le_equitableChromaticNumber_of_not_isBipartite cycleGraph_five_not_isBipartite)

/-- The maximum equitable color class cardinality of `cycleGraph 5` is `2`. -/
theorem maxEquitableClassCard_cycleGraph_five :
    (cycleGraph 5).maxEquitableClassCard = 2 := by
  rw [maxEquitableClassCard_eq_ceil_div, equitableChromaticNumber_cycleGraph_five]; simp

/-- The complete tripartite graph $K_{3, 3, 3}$ is not bipartite. -/
theorem not_isBipartite_completeMultipartiteGraph_fin_three :
    ¬ (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).IsBipartite := fun h ↦ by
  have hle := h.chromaticNumber_le
  rw [completeMultipartiteGraph.chromaticNumber (fun _ : Fin 3 ↦ Fin 3) (fun _ ↦ 0),
    Fintype.card_fin] at hle
  exact absurd hle (by decide)

/-- The equitable chromatic number of $K_{3, 3, 3}$ is `3`. -/
theorem equitableChromaticNumber_completeMultipartiteGraph_fin_three :
    (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).equitableChromaticNumber = 3 := by
  refine le_antisymm ?_ (three_le_equitableChromaticNumber_of_not_isBipartite
    not_isBipartite_completeMultipartiteGraph_fin_three)
  refine (?_ : (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).EquitablyColorable 3
    ).equitableChromaticNumber_le
  rw [equitablyColorable_iff_exists_card_fiber_eq
    (by simp : Fintype.card (Σ _ : Fin 3, Fin 3) = 3 * 3)]
  refine ⟨completeMultipartiteGraph.coloring (fun _ : Fin 3 ↦ Fin 3), fun i ↦ ?_⟩
  let emb : Fin 3 ↪ Σ _ : Fin 3, Fin 3 :=
    ⟨fun j ↦ ⟨i, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  have hfib : (completeMultipartiteGraph.coloring (fun _ : Fin 3 ↦ Fin 3)).fiber i =
      (Finset.univ : Finset (Fin 3)).map emb := by
    ext ⟨a, b⟩
    simp only [Coloring.mem_fiber, Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun (h : a = i) ↦ ⟨b, Sigma.ext h.symm (heq_of_eq rfl)⟩,
      fun ⟨_, h⟩ ↦ (Sigma.mk.inj h).1.symm⟩
  rw [hfib, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The maximum equitable color class cardinality of $K_{3, 3, 3}$ is `3`. -/
theorem maxEquitableClassCard_completeMultipartiteGraph_fin_three :
    (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).maxEquitableClassCard = 3 := by
  rw [maxEquitableClassCard_eq_ceil_div,
    equitableChromaticNumber_completeMultipartiteGraph_fin_three]; simp

/-- Despite having $\chi_=(K_{3, 3, 3}) = 3$, the complete tripartite graph $K_{3, 3, 3}$ is *not*
equitably $4$-colorable. -/
theorem not_equitablyColorable_completeMultipartiteGraph_fin_three_four :
    ¬ (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).EquitablyColorable 4 := by
  rintro ⟨c, hc⟩
  have hge2 : ∀ k : Fin 4, 2 ≤ #(c.fiber k) := fun k ↦ by
    have h := Coloring.card_div_le_card_filter_of_isEquitable hc k
    rw [show Fintype.card (Σ _ : Fin 3, Fin 3) = 9 by simp, Fintype.card_fin] at h
    simpa [c.fiber_def] using h
  have hne : ∀ k : Fin 4, (c.fiber k).Nonempty := fun k ↦
    Finset.card_pos.mp (by have := hge2 k; omega)
  let rep : Fin 4 → Σ _ : Fin 3, Fin 3 := fun k ↦ (hne k).choose
  have hrep : ∀ k : Fin 4, rep k ∈ c.fiber k := fun k ↦ (hne k).choose_spec
  obtain ⟨k₁, k₂, hne_k, hpart⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 4 ↦ (rep k).1) (by decide)
  set p₀ : Fin 3 := (rep k₁).1
  let emb : Fin 3 ↪ Σ _ : Fin 3, Fin 3 :=
    ⟨fun j ↦ ⟨p₀, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  have hsub : ∀ k : Fin 4, (rep k).1 = p₀ →
      c.fiber k ⊆ (Finset.univ : Finset (Fin 3)).map emb := fun k hk w hw ↦ by
    have hw_eq : w.1 = (rep k).1 := by
      by_contra hdiff
      have hadj : (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).Adj w (rep k) := hdiff
      exact c.valid hadj
        (((c.mem_fiber k w).mp hw).trans ((c.mem_fiber k (rep k)).mp (hrep k)).symm)
    rw [hk] at hw_eq
    rcases w with ⟨a, b⟩; dsimp only at hw_eq; subst hw_eq
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hunion_sub : c.fiber k₁ ∪ c.fiber k₂ ⊆ (Finset.univ : Finset (Fin 3)).map emb :=
    Finset.union_subset (hsub k₁ rfl) (hsub k₂ hpart.symm)
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint (c.disjoint_fiber hne_k), Finset.card_map, Finset.card_univ,
    Fintype.card_fin] at hcard_le
  have h1 := hge2 k₁; have h2 := hge2 k₂; omega

end PhenomenaAndBenchmarks

end SimpleGraph
