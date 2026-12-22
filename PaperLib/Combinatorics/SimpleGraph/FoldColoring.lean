module

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multi-Fold Graph Colorings, `m`-Fold Chromatic Number, and Fractional Evaluations

Paper-independent textbook foundations for `m`-fold graph colorings, the `m`-fold chromatic
number $\chi_m(G)$, the linear-programming bridge to the fractional chromatic number $\chi_f(G)$,
and exact evaluations on complete, bipartite, cycle, and Petersen graphs under standard Lean
axioms.

## Main declarations

- **Fold colorings & colorability**: `SimpleGraph.IsFoldColoring` (`isFoldColoring_def`,
  `isFoldColoring_iff`, `card_eq`, `disjoint`, `comap`, `mono_right`, `of_isEmpty`,
  `isFoldColoring_zero_left`) and `SimpleGraph.IsFoldColorable` (`isFoldColorable_def`,
  `of_hom`, `mono_right`, `mono_left`, `le_of_nonempty`, `add`, `Coloring.isFoldColorable_mul`,
  `isFoldColorable_iff_nonempty_hom_kneserGraph`, `foldColorable_mul_card`,
  `isFoldColorable_one_iff_colorable`).
- **`m`-fold chromatic number**: `SimpleGraph.foldChromaticNumber` (`foldChromaticNumber_def`,
  `isFoldColorable_foldChromaticNumber`, `foldChromaticNumber_le_iff`,
  `foldChromaticNumber_le_mul_card`, `foldChromaticNumber_mono_of_hom`,
  `foldChromaticNumber_mono`, `Iso.foldChromaticNumber_eq`, `foldChromaticNumber_zero_left`,
  `foldChromaticNumber_of_isEmpty`, `foldChromaticNumber_bot_of_nonempty`,
  `coe_foldChromaticNumber_one`, `foldChromaticNumber_one_eq_chromaticNumber_toNat`,
  `foldChromaticNumber_mono_left`, `foldChromaticNumber_add_le`, `foldChromaticNumber_top`).
- **Fractional bridge & evaluations**:
  `SimpleGraph.IsFoldColorable.fractionalChromaticNumber_le_div`,
  `SimpleGraph.mul_fractionalChromaticNumber_le_foldChromaticNumber`,
  `SimpleGraph.foldChromaticNumber_le_mul_chromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_eq_two_of_isBipartite`,
  `SimpleGraph.fractionalChromaticNumber_cycleGraph`, `SimpleGraph.isFoldColorable_kneserGraph`,
  `SimpleGraph.fractionalChromaticNumber_kneserGraph_fin_five_two`,
  `SimpleGraph.foldChromaticNumber_kneserGraph_fin_five_two_two`.
- **Nontrivial witnesses**: `SimpleGraph.foldChromaticNumber_top_fin_three_two`,
  `SimpleGraph.foldChromaticNumber_cycleGraph_five_two`,
  `SimpleGraph.not_isFoldColorable_cycleGraph_five_two_four`,
  `SimpleGraph.exists_isFoldColoring_and_not_cycleGraph_five`,
  `SimpleGraph.isFoldColorable_zero_and_isEmpty_hom_kneserGraph_zero`.

## References

* Olivier Togni, *On Multi-label radio Labelings of Graphs*, arXiv:2610.25863 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. `m`-Fold Graph Colorings and Colorability -/

section FoldColoring

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An `m`-fold `c`-coloring of a simple graph `G` assigns to every vertex an `m`-element
subset of `Fin c` so that adjacent vertices receive disjoint color sets. -/
def IsFoldColoring (G : SimpleGraph V) (m c : ℕ) (φ : V → Finset (Fin c)) : Prop :=
  (∀ v : V, (φ v).card = m) ∧ ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v)

/-- Definitional unfolding of `SimpleGraph.IsFoldColoring`. -/
theorem isFoldColoring_def (G : SimpleGraph V) (m c : ℕ) (φ : V → Finset (Fin c)) :
    G.IsFoldColoring m c φ ↔
      (∀ v : V, (φ v).card = m) ∧ ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v) :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsFoldColoring` with explicit adjacency arguments. -/
theorem isFoldColoring_iff {m c : ℕ} {φ : V → Finset (Fin c)} :
    G.IsFoldColoring m c φ ↔
      (∀ v : V, (φ v).card = m) ∧ ∀ u v : V, G.Adj u v → Disjoint (φ u) (φ v) :=
  Iff.rfl

/-- Every vertex receives exactly `m` colors under an `m`-fold coloring. -/
theorem IsFoldColoring.card_eq {m c : ℕ} {φ : V → Finset (Fin c)}
    (h : G.IsFoldColoring m c φ) (v : V) : (φ v).card = m :=
  h.1 v

/-- Adjacent vertices receive disjoint color sets under an `m`-fold coloring. -/
theorem IsFoldColoring.disjoint {m c : ℕ} {φ : V → Finset (Fin c)}
    (h : G.IsFoldColoring m c φ) {u v : V} (hadj : G.Adj u v) : Disjoint (φ u) (φ v) :=
  h.2 hadj

/-- Pulling back an `m`-fold coloring along a graph homomorphism `G →g H` yields an `m`-fold
coloring of `G`. -/
theorem IsFoldColoring.comap {m c : ℕ} {φ : W → Finset (Fin c)}
    (h : H.IsFoldColoring m c φ) (f : G →g H) : G.IsFoldColoring m c (φ ∘ f) :=
  ⟨fun v ↦ h.card_eq (f v), fun _ _ hadj ↦ h.disjoint (f.map_rel hadj)⟩

private lemma disjoint_map_of_disjoint {α β : Type*} (f : α ↪ β) {s t : Finset α}
    (h : Disjoint s t) : Disjoint (s.map f) (t.map f) :=
  Finset.disjoint_left.mpr fun _ hxs hxt ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxs
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hxt
    exact Finset.disjoint_left.mp h ha (f.injective hba ▸ hb)

/-- Enlarging the color palette via `Fin.castLE` preserves `m`-fold colorings. -/
theorem IsFoldColoring.mono_right {m c₁ c₂ : ℕ} {φ : V → Finset (Fin c₁)}
    (h : G.IsFoldColoring m c₁ φ) (hc : c₁ ≤ c₂) :
    G.IsFoldColoring m c₂ fun v ↦ (φ v).map ⟨Fin.castLE hc, Fin.castLE_injective hc⟩ :=
  ⟨fun v ↦ by rw [Finset.card_map, h.card_eq v],
    fun _ _ hadj ↦ disjoint_map_of_disjoint _ (h.disjoint hadj)⟩

/-- Every assignment on an empty vertex type is vacuously an `m`-fold `c`-coloring. -/
theorem IsFoldColoring.of_isEmpty [IsEmpty V] (G : SimpleGraph V) (m c : ℕ)
    (φ : V → Finset (Fin c)) : G.IsFoldColoring m c φ :=
  ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩

/-- A `0`-fold coloring is precisely the constant empty-set assignment. -/
@[simp]
theorem isFoldColoring_zero_left (G : SimpleGraph V) (c : ℕ) (φ : V → Finset (Fin c)) :
    G.IsFoldColoring 0 c φ ↔ ∀ v : V, φ v = ∅ := by
  refine ⟨fun h v ↦ Finset.card_eq_zero.mp (h.card_eq v), fun h ↦ ?_⟩
  exact ⟨fun v ↦ by simp [h v], fun u v _ ↦ by simp [h u, h v]⟩

/-- A simple graph `G` is `(m, c)`-fold colorable if it admits an `m`-fold `c`-coloring. -/
def IsFoldColorable (G : SimpleGraph V) (m c : ℕ) : Prop :=
  ∃ φ : V → Finset (Fin c), G.IsFoldColoring m c φ

/-- Definitional unfolding of `SimpleGraph.IsFoldColorable`. -/
theorem isFoldColorable_def (G : SimpleGraph V) (m c : ℕ) :
    G.IsFoldColorable m c ↔ ∃ φ : V → Finset (Fin c), G.IsFoldColoring m c φ :=
  Iff.rfl

/-- Every graph is `(0, c)`-fold colorable for all `c`. -/
@[simp]
theorem isFoldColorable_zero_left (G : SimpleGraph V) (c : ℕ) : G.IsFoldColorable 0 c :=
  ⟨fun _ ↦ ∅, (isFoldColoring_zero_left G c _).mpr fun _ ↦ rfl⟩

/-- Any graph on an empty vertex type is `(m, c)`-fold colorable for all `m` and `c`. -/
theorem IsFoldColorable.of_isEmpty [IsEmpty V] (G : SimpleGraph V) (m c : ℕ) :
    G.IsFoldColorable m c :=
  ⟨fun v ↦ isEmptyElim v, IsFoldColoring.of_isEmpty G m c _⟩

/-- Fold colorability pulls back contravariantly along graph homomorphisms. -/
theorem IsFoldColorable.of_hom {m c : ℕ} (f : G →g H) (h : H.IsFoldColorable m c) :
    G.IsFoldColorable m c := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ ∘ f, hφ.comap f⟩

/-- Fold colorability is monotone in the palette size `c`. -/
theorem IsFoldColorable.mono_right {m c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (h : G.IsFoldColorable m c₁) : G.IsFoldColorable m c₂ := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨_, hφ.mono_right hc⟩

/-- Fold colorability is antitone in the fold multiplicity `m`. -/
theorem IsFoldColorable.mono_left {m₁ m₂ c : ℕ} (hm : m₁ ≤ m₂)
    (h : G.IsFoldColorable m₂ c) : G.IsFoldColorable m₁ c := by
  obtain ⟨φ, hφ⟩ := h
  have hex : ∀ v : V, ∃ s : Finset (Fin c), s ⊆ φ v ∧ s.card = m₁ := fun v ↦
    Finset.exists_subset_card_eq (hm.trans_eq (hφ.card_eq v).symm)
  choose ψ hψ_sub hψ_card using hex
  exact ⟨ψ, hψ_card, fun _ _ hadj ↦ (hφ.disjoint hadj).mono (hψ_sub _) (hψ_sub _)⟩

/-- On a nonempty graph, any `(m, c)`-fold coloring requires at least `m` colors. -/
theorem IsFoldColorable.le_of_nonempty [Nonempty V] {m c : ℕ}
    (h : G.IsFoldColorable m c) : m ≤ c := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨φ, hφ⟩ := h
  exact (hφ.card_eq v).symm.trans_le (by simpa using (φ v).card_le_univ)

/-- Disjoint union of palettes makes fold colorability additive in `(m, c)`. -/
theorem IsFoldColorable.add {m₁ m₂ c₁ c₂ : ℕ} (h₁ : G.IsFoldColorable m₁ c₁)
    (h₂ : G.IsFoldColorable m₂ c₂) : G.IsFoldColorable (m₁ + m₂) (c₁ + c₂) := by
  classical
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  let e₁ : Fin c₁ ↪ Fin (c₁ + c₂) := ⟨Fin.castAdd c₂, Fin.castAdd_injective c₁ c₂⟩
  let e₂ : Fin c₂ ↪ Fin (c₁ + c₂) := ⟨Fin.natAdd c₁, Fin.natAdd_injective _ _⟩
  have hcast_ne_nat (a : Fin c₁) (b : Fin c₂) : e₁ a ≠ e₂ b := fun heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp [e₁, e₂] at hval
    omega
  let φ : V → Finset (Fin (c₁ + c₂)) := fun v ↦ (φ₁ v).map e₁ ∪ (φ₂ v).map e₂
  have hdisj_parts (u v : V) : Disjoint ((φ₁ u).map e₁) ((φ₂ v).map e₂) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx₂
      exact hcast_ne_nat a b hb.symm
  refine ⟨φ, fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint (hdisj_parts v v), Finset.card_map, Finset.card_map,
      hφ₁.card_eq v, hφ₂.card_eq v]
  · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨disjoint_map_of_disjoint e₁ (hφ₁.disjoint hadj), hdisj_parts u v⟩,
      Finset.disjoint_union_right.mpr
        ⟨(hdisj_parts v u).symm, disjoint_map_of_disjoint e₂ (hφ₂.disjoint hadj)⟩⟩

/-- For `1 ≤ m`, `(m, c)`-fold colorability of `G` is equivalent to the existence of a graph
homomorphism from `G` to the Kneser graph `kneserGraph (Fin c) m`. -/
theorem isFoldColorable_iff_nonempty_hom_kneserGraph (G : SimpleGraph V) {m : ℕ}
    (hm : 1 ≤ m) (c : ℕ) : G.IsFoldColorable m c ↔ Nonempty (G →g kneserGraph (Fin c) m) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨⟨fun v ↦ ⟨φ v, hφ.card_eq v⟩, fun hadj ↦ ?_⟩⟩, fun ⟨f⟩ ↦ ?_⟩
  · exact (kneserGraph_adj_iff_disjoint hm _ _).mpr (hφ.disjoint hadj)
  · exact ⟨fun v ↦ (f v).val, fun v ↦ (f v).property, fun _ _ hadj ↦
      ((kneserGraph_adj_iff_disjoint hm _ _).mp (f.map_rel hadj))⟩

/-- Repeating each color of a proper `q`-coloring across `m` disjoint blocks produces an
`(m, m * q)`-fold coloring of `G`. -/
theorem Coloring.isFoldColorable_mul {q : ℕ} (C : G.Coloring (Fin q)) (m : ℕ) :
    G.IsFoldColorable m (m * q) := by
  have hblk {j n k : ℕ} (hj : j < n) (hk : k < q) : j * q + k < n * q := by
    calc
      j * q + k < j * q + q := Nat.add_lt_add_left hk _
      _ = (j + 1) * q := by rw [Nat.add_mul, one_mul]
      _ ≤ n * q := Nat.mul_le_mul_right q hj
  have hinj (k : Fin q) : Function.Injective fun j : Fin m ↦
      (⟨j.val * q + k.val, hblk j.isLt k.isLt⟩ : Fin (m * q)) := fun j₁ j₂ heq ↦ by
    have hval : j₁.val * q + k.val = j₂.val * q + k.val := congrArg Fin.val heq
    exact Fin.ext (Nat.mul_right_cancel k.pos (by omega))
  let emb (k : Fin q) : Fin m ↪ Fin (m * q) := ⟨_, hinj k⟩
  refine ⟨fun v ↦ Finset.univ.map (emb (C v)), fun v ↦ by simp, fun u v hadj ↦ ?_⟩
  refine Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hxu
  obtain ⟨j₂, _, hx⟩ := Finset.mem_map.mp hxv
  have hval : j₂.val * q + (C v).val = j₁.val * q + (C u).val := congrArg Fin.val hx
  have hne : (C u).val ≠ (C v).val := fun h ↦ C.valid hadj (Fin.ext h)
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · have := hblk hlt (C u).isLt; omega
  · rw [heq] at hval; exact hne (by omega)
  · have := hblk hgt (C v).isLt; omega

/-- Every finite simple graph is `(m, m * |V|)`-fold colorable. -/
theorem foldColorable_mul_card [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    G.IsFoldColorable m (m * Fintype.card V) := by
  let C : G.Coloring (Fin (Fintype.card V)) :=
    Coloring.mk (Fintype.equivFin V) fun {u v} hadj heq ↦
      hadj.ne ((Fintype.equivFin V).injective heq)
  exact C.isFoldColorable_mul m

/-- `1`-fold `c`-colorability coincides with ordinary `c`-colorability. -/
@[simp]
theorem isFoldColorable_one_iff_colorable (G : SimpleGraph V) (c : ℕ) :
    G.IsFoldColorable 1 c ↔ G.Colorable c := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · choose f hf using fun v : V ↦ Finset.card_eq_one.mp (hφ.card_eq v)
    refine ⟨Coloring.mk f fun {u v} hadj heq ↦ ?_⟩
    have hdisj := hφ.disjoint hadj
    rw [hf u, hf v, heq] at hdisj
    exact Finset.disjoint_singleton.mp hdisj rfl
  · exact ⟨fun v ↦ {C v}, fun v ↦ Finset.card_singleton (C v),
      fun _ _ hadj ↦ Finset.disjoint_singleton.mpr (C.valid hadj)⟩

end FoldColoring

/-! ### 2. The `m`-Fold Chromatic Number $\chi_m(G)$ -/

section FoldChromaticNumber

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The `m`-fold chromatic number $\chi_m(G)$ of a finite simple graph `G`: the minimum palette
size `c` admitting an `m`-fold `c`-coloring of `G`. -/
noncomputable def foldChromaticNumber (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf {c : ℕ | G.IsFoldColorable m c ∧ c ≤ m * Fintype.card V}

/-- Definitional unfolding of `SimpleGraph.foldChromaticNumber`. -/
theorem foldChromaticNumber_def (G : SimpleGraph V) (m : ℕ) :
    G.foldChromaticNumber m = sInf {c : ℕ | G.IsFoldColorable m c} := by
  have hne₁ : {c : ℕ | G.IsFoldColorable m c ∧ c ≤ m * Fintype.card V}.Nonempty :=
    ⟨m * Fintype.card V, G.foldColorable_mul_card m, le_rfl⟩
  have hne₂ : {c : ℕ | G.IsFoldColorable m c}.Nonempty :=
    ⟨m * Fintype.card V, G.foldColorable_mul_card m⟩
  exact le_antisymm
    (Nat.sInf_le ⟨Nat.sInf_mem hne₂, Nat.sInf_le (G.foldColorable_mul_card m)⟩)
    (Nat.sInf_le (Nat.sInf_mem hne₁).1)

/-- Every finite simple graph admits an `m`-fold coloring using `G.foldChromaticNumber m`
colors. -/
theorem isFoldColorable_foldChromaticNumber (G : SimpleGraph V) (m : ℕ) :
    G.IsFoldColorable m (G.foldChromaticNumber m) :=
  (Nat.sInf_mem (⟨m * Fintype.card V, G.foldColorable_mul_card m, le_rfl⟩ :
    {c : ℕ | G.IsFoldColorable m c ∧ c ≤ m * Fintype.card V}.Nonempty)).1

/-- Characterization of upper bounds on `G.foldChromaticNumber m` by `(m, c)`-fold
colorability. -/
theorem foldChromaticNumber_le_iff {m c : ℕ} :
    G.foldChromaticNumber m ≤ c ↔ G.IsFoldColorable m c := by
  refine ⟨fun h ↦ (G.isFoldColorable_foldChromaticNumber m).mono_right h, fun h ↦ ?_⟩
  rw [foldChromaticNumber_def]
  exact Nat.sInf_le h

/-- Universal upper bound `χ_m(G) ≤ m * |V|`. -/
theorem foldChromaticNumber_le_mul_card (G : SimpleGraph V) (m : ℕ) :
    G.foldChromaticNumber m ≤ m * Fintype.card V :=
  foldChromaticNumber_le_iff.mpr (G.foldColorable_mul_card m)

/-- Homomorphisms cannot increase the `m`-fold chromatic number: `f : G →g H` implies
`χ_m(G) ≤ χ_m(H)`. -/
theorem foldChromaticNumber_mono_of_hom {W : Type*} [Fintype W] {H : SimpleGraph W}
    (f : G →g H) (m : ℕ) : G.foldChromaticNumber m ≤ H.foldChromaticNumber m :=
  foldChromaticNumber_le_iff.mpr ((H.isFoldColorable_foldChromaticNumber m).of_hom f)

/-- Adding edges cannot decrease the `m`-fold chromatic number. -/
theorem foldChromaticNumber_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (m : ℕ) :
    G₁.foldChromaticNumber m ≤ G₂.foldChromaticNumber m :=
  foldChromaticNumber_mono_of_hom (Hom.ofLE h) m

/-- Isomorphic finite simple graphs have equal `m`-fold chromatic numbers. -/
theorem Iso.foldChromaticNumber_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) : G.foldChromaticNumber m = H.foldChromaticNumber m :=
  le_antisymm (foldChromaticNumber_mono_of_hom e.toHom m)
    (foldChromaticNumber_mono_of_hom e.symm.toHom m)

/-- The `0`-fold chromatic number of every finite graph is `0`. -/
@[simp]
theorem foldChromaticNumber_zero_left (G : SimpleGraph V) : G.foldChromaticNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (foldChromaticNumber_le_iff.mpr (G.isFoldColorable_zero_left 0))

/-- Any graph on an empty vertex type has `m`-fold chromatic number `0`. -/
@[simp]
theorem foldChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (m : ℕ) :
    G.foldChromaticNumber m = 0 :=
  Nat.eq_zero_of_le_zero (foldChromaticNumber_le_iff.mpr (IsFoldColorable.of_isEmpty G m 0))

/-- The `m`-fold chromatic number of an edgeless graph on a nonempty finite vertex type is
`m`. -/
@[simp]
theorem foldChromaticNumber_bot_of_nonempty [Nonempty V] (m : ℕ) :
    (⊥ : SimpleGraph V).foldChromaticNumber m = m :=
  le_antisymm
    (foldChromaticNumber_le_iff.mpr ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.card_fin m,
      fun _ _ hadj ↦ False.elim hadj⟩)
    ((isFoldColorable_foldChromaticNumber (⊥ : SimpleGraph V) m).le_of_nonempty)

/-- Cast identity `(G.foldChromaticNumber 1 : ℕ∞) = G.chromaticNumber` for finite simple
graphs. -/
theorem coe_foldChromaticNumber_one (G : SimpleGraph V) :
    (G.foldChromaticNumber 1 : ℕ∞) = G.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · have hne : G.chromaticNumber ≠ ⊤ :=
      chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
    have hcol : G.IsFoldColorable 1 G.chromaticNumber.toNat :=
      (isFoldColorable_one_iff_colorable G _).mpr G.colorable_chromaticNumber_of_fintype
    have hle : G.foldChromaticNumber 1 ≤ G.chromaticNumber.toNat :=
      foldChromaticNumber_le_iff.mpr hcol
    simpa [ENat.natCast_toNat hne] using Nat.cast_le (α := ℕ∞).mpr hle
  · exact chromaticNumber_le_iff_colorable.mpr
      ((isFoldColorable_one_iff_colorable G _).mp (G.isFoldColorable_foldChromaticNumber 1))

/-- The `1`-fold chromatic number of a finite simple graph equals `G.chromaticNumber.toNat`. -/
theorem foldChromaticNumber_one_eq_chromaticNumber_toNat (G : SimpleGraph V) :
    G.foldChromaticNumber 1 = G.chromaticNumber.toNat :=
  congrArg ENat.toNat (coe_foldChromaticNumber_one G)

/-- Monotonicity of `foldChromaticNumber` in the fold multiplicity `m`. -/
theorem foldChromaticNumber_mono_left (G : SimpleGraph V) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    G.foldChromaticNumber m₁ ≤ G.foldChromaticNumber m₂ :=
  foldChromaticNumber_le_iff.mpr ((G.isFoldColorable_foldChromaticNumber m₂).mono_left hm)

/-- Subadditivity of the `m`-fold chromatic number: `χ_{m₁ + m₂}(G) ≤ χ_{m₁}(G) + χ_{m₂}(G)`. -/
theorem foldChromaticNumber_add_le (G : SimpleGraph V) (m₁ m₂ : ℕ) :
    G.foldChromaticNumber (m₁ + m₂) ≤ G.foldChromaticNumber m₁ + G.foldChromaticNumber m₂ :=
  foldChromaticNumber_le_iff.mpr
    ((G.isFoldColorable_foldChromaticNumber m₁).add (G.isFoldColorable_foldChromaticNumber m₂))

/-- Exact `m`-fold chromatic number of the complete graph: `χ_m(K_V) = m * |V|`. -/
theorem foldChromaticNumber_top (m : ℕ) :
    (⊤ : SimpleGraph V).foldChromaticNumber m = m * Fintype.card V := by
  classical
  refine le_antisymm (foldChromaticNumber_le_mul_card ⊤ m) ?_
  obtain ⟨φ, hφ⟩ := (⊤ : SimpleGraph V).isFoldColorable_foldChromaticNumber m
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) φ :=
    fun _ _ _ _ huv ↦ hφ.disjoint huv
  have hsum : (Finset.univ.biUnion φ).card = m * Fintype.card V := by
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ v : V, (φ v).card = ∑ _v : V, m := Finset.sum_congr rfl fun v _ ↦ hφ.card_eq v
      _ = m * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact hsum ▸ by simpa using (Finset.univ.biUnion φ).card_le_univ

end FoldChromaticNumber

/-! ### 3. Fractional Chromatic Bridge and Exact Evaluations -/

section FractionalBridge

variable {V : Type*} [Fintype V]

/-- For `1 ≤ m`, any `(m, c)`-fold coloring of `G` yields a fractional coloring of total weight
`c / m`, so `χ_f(G) ≤ c / m`. -/
theorem IsFoldColorable.fractionalChromaticNumber_le_div {G : SimpleGraph V} {m c : ℕ}
    (hm : 1 ≤ m) (h : G.IsFoldColorable m c) :
    G.fractionalChromaticNumber ≤ (c : ℝ) / (m : ℝ) := by
  classical
  obtain ⟨φ, hφ⟩ := h
  let I : Fin c → Finset V := fun r ↦ Finset.univ.filter fun v : V ↦ r ∈ φ v
  have hI_indep : ∀ r : Fin c, G.IsIndepSet (I r : Set V) := fun r u hu v hv _ hadj ↦ by
    exact Finset.disjoint_left.mp (hφ.disjoint hadj)
      (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
  let γ : Finset V → ℝ :=
    fun S ↦ ((Finset.univ.filter fun r : Fin c ↦ I r = S).card : ℝ) / (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hγ_vw : ∀ v : V, G.vertexWeight γ v = 1 := fun v ↦ by
    let Tv : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    have hmap : ∀ r ∈ φ v, I r ∈ Tv := fun r hr ↦
      (Set.Finite.mem_toFinset _).mpr ⟨hI_indep r, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩⟩
    have hfib : ∀ S ∈ Tv,
        (Finset.univ.filter fun r : Fin c ↦ I r = S) = (φ v).filter fun r : Fin c ↦ I r = S :=
      fun S hS ↦ by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hEq ↦ ?_, fun ⟨_, hEq⟩ ↦ hEq⟩
        have hvS : v ∈ S := ((Set.Finite.mem_toFinset _).mp hS).2
        rw [← hEq] at hvS
        exact ⟨(Finset.mem_filter.mp hvS).2, hEq⟩
    have hsum_card : ∑ S ∈ Tv, (Finset.univ.filter fun r : Fin c ↦ I r = S).card = m := by
      rw [Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card (hfib S hS),
        ← Finset.card_eq_sum_card_fiberwise hmap, hφ.card_eq v]
    rw [vertexWeight_def]
    simp_rw [γ, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, show (∑ S ∈ Tv,
      ((Finset.univ.filter fun r : Fin c ↦ I r = S).card : ℝ)) = (m : ℝ) from by
        exact_mod_cast hsum_card, div_self hm_ne]
  have hγ_fc : G.IsFractionalColoring γ :=
    ⟨fun S _ ↦ by positivity, fun v ↦ (hγ_vw v).ge⟩
  have hγ_tot : G.totalWeight γ = (c : ℝ) / (m : ℝ) := by
    have hsum_card :
        ∑ S ∈ G.indepSets, (Finset.univ.filter fun r : Fin c ↦ I r = S).card = c := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin c)))
        (t := G.indepSets) (f := I) fun r _ ↦ mem_indepSets_iff.mpr (hI_indep r)).symm
    rw [totalWeight_def]
    simp_rw [γ, div_eq_mul_inv, ← Finset.sum_mul]
    rw [show (∑ S ∈ G.indepSets,
      ((Finset.univ.filter fun r : Fin c ↦ I r = S).card : ℝ)) = (c : ℝ) from by
        exact_mod_cast hsum_card, ← div_eq_mul_inv]
  exact (fractionalChromaticNumber_le_totalWeight hγ_fc).trans_eq hγ_tot

/-- Linear-programming lower bound: for every `1 ≤ m`, `m * χ_f(G) ≤ χ_m(G)`. -/
theorem mul_fractionalChromaticNumber_le_foldChromaticNumber (G : SimpleGraph V)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * G.fractionalChromaticNumber ≤ (G.foldChromaticNumber m : ℝ) :=
  (le_div_iff₀' (Nat.cast_pos.mpr hm)).mp
    ((G.isFoldColorable_foldChromaticNumber m).fractionalChromaticNumber_le_div hm)

/-- Chromatic upper bound: `χ_m(G) ≤ m * χ(G)` for every finite simple graph `G`. -/
theorem foldChromaticNumber_le_mul_chromaticNumber (G : SimpleGraph V) (m : ℕ) :
    G.foldChromaticNumber m ≤ m * G.chromaticNumber.toNat := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  exact foldChromaticNumber_le_iff.mpr (C.isFoldColorable_mul m)

/-- Every nonempty bipartite finite simple graph with at least one edge has fractional chromatic
number `2`. -/
theorem fractionalChromaticNumber_eq_two_of_isBipartite {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hne : G ≠ ⊥) : G.fractionalChromaticNumber = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C⟩ := hbip; simpa using C.fractionalChromaticNumber_le
  · obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hne
    have huv : u ≠ v := hadj.ne
    let s : Set V := {u, v}
    let _ : Fintype s := Fintype.ofFinite s
    let e : (⊤ : SimpleGraph (Fin 2)) ≃g G.induce s :=
      { toFun := fun i ↦ if i = 0 then ⟨u, by simp [s]⟩ else ⟨v, by simp [s]⟩
        invFun := fun x ↦ if x.val = u then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [huv.symm]
        map_rel_iff' := fun {a b} ↦ by
          fin_cases a <;> fin_cases b <;> simp [hadj, hadj.symm] }
    have h2 : (2 : ℝ) = (G.induce s).fractionalChromaticNumber := by
      simpa [fractionalChromaticNumber_top] using e.fractionalChromaticNumber_eq
    exact h2.trans_le (G.fractionalChromaticNumber_induce_le s)

private lemma isFoldColorable_cycleGraph_odd (p : ℕ) :
    (cycleGraph (2 * p + 1)).IsFoldColorable p (2 * p + 1) := by
  let off (j : Fin p) : Fin (2 * p + 1) := ⟨2 * j.val, by omega⟩
  have hoff_inj : Function.Injective off := fun j₁ j₂ heq ↦
    Fin.ext (by have := congrArg Fin.val heq; dsimp [off] at this; omega)
  have hoff_diff_ne_one (j₁ j₂ : Fin p) : off j₁ - off j₂ ≠ (1 : Fin (2 * p + 1)) := by
    intro heq
    have hp : 1 ≤ p := j₁.pos
    have h1 : (1 : Fin (2 * p + 1)).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
    have hval := (congrArg Fin.val heq).trans h1
    rcases le_or_gt j₂.val j₁.val with hle | hlt
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [off]; omega))] at hval
      dsimp [off] at hval; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [off]; omega))] at hval
      dsimp [off] at hval; omega
  let emb (v : Fin (2 * p + 1)) : Fin p ↪ Fin (2 * p + 1) :=
    ⟨fun j ↦ v - off j, fun j₁ j₂ heq ↦ hoff_inj (sub_right_inj.mp heq)⟩
  let φ : Fin (2 * p + 1) → Finset (Fin (2 * p + 1)) := fun v ↦ Finset.univ.map (emb v)
  refine ⟨φ, fun v ↦ by simp [φ], fun u v hadj ↦ ?_⟩
  rw [Finset.disjoint_left]
  intro r hru hrv
  simp only [φ, Finset.mem_map, Finset.mem_univ, true_and] at hru hrv
  obtain ⟨j₁, hju⟩ := hru
  obtain ⟨j₂, hjv⟩ := hrv
  have hp : 1 ≤ p := j₁.pos
  have h1_val : (1 : Fin (2 * p + 1)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
  have hr1 : u = r + off j₁ := by have h : u - off j₁ = r := hju; rw [← h]; abel
  have hr2 : v = r + off j₂ := by have h : v - off j₂ = r := hjv; rw [← h]; abel
  have huv_sub : u - v = off j₁ - off j₂ := by rw [hr1, hr2]; abel
  rw [cycleGraph_adj'] at hadj
  rcases hadj with h1 | h2
  · exact hoff_diff_ne_one j₁ j₂ (Fin.ext (by rw [← huv_sub, h1, h1_val]))
  · have hvu_sub : v - u = off j₂ - off j₁ := by rw [hr1, hr2]; abel
    exact hoff_diff_ne_one j₂ j₁ (Fin.ext (by rw [← hvu_sub, h2, h1_val]))

private lemma indepSet_card_le_of_cycleGraph_odd {p : ℕ} (hp : 1 ≤ p)
    {S : Finset (Fin (2 * p + 1))} (hS : S ∈ (cycleGraph (2 * p + 1)).indepSets) :
    S.card ≤ p := by
  let T : Finset (Fin (2 * p + 1)) := S.image (· + 1)
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hxT
    have hsub : (x - y).val = 1 := by
      rw [← hyx, add_sub_cancel_left]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
    have hadj : (cycleGraph (2 * p + 1)).Adj y x := cycleGraph_adj'.mpr (Or.inr hsub)
    exact (mem_indepSets_iff.mp hS) hyS hxS hadj.ne hadj
  have hle : (S ∪ T).card ≤ 2 * p + 1 := by simpa using (S ∪ T).card_le_univ
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective S (add_left_injective 1)] at hle
  omega

/-- Exact fractional chromatic number of every cycle graph `cycleGraph n` for `n ≥ 2`:
`2` when `n` is even, and `2 * n / (n - 1)` when `n` is odd. -/
theorem fractionalChromaticNumber_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).fractionalChromaticNumber =
      if Even n then (2 : ℝ) else (2 * (n : ℝ)) / ((n : ℝ) - 1) := by
  split_ifs with heven
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hbip : (cycleGraph (k + 2)).IsBipartite := by
      refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
      have hdvd : 2 ∣ k + 2 := even_iff_two_dvd.mp heven
      have hstep : ∀ a b : Fin (k + 2), b - a = 1 → a.val % 2 ≠ b.val % 2 := fun a b hab ↦ by
        have hb : b = a + 1 := by rw [← hab]; abel
        have h1 : (1 : Fin (k + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
        have hmod : (a.val + 1) % (k + 2) % 2 = (a.val + 1) % 2 :=
          Nat.mod_mod_of_dvd (a.val + 1) hdvd
        rw [hb, Fin.val_add, h1, hmod]; omega
      intro u v hadj heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      rcases cycleGraph_adj.mp hadj with huv | hvu
      · exact (hstep v u huv).symm hval
      · exact hstep u v hvu hval
    exact fractionalChromaticNumber_eq_two_of_isBipartite hbip
      (ne_bot_iff_exists_adj.mpr ⟨0, 1, cycleGraph_adj.mpr (Or.inr (sub_zero 1))⟩)
  · obtain ⟨p, rfl⟩ := Nat.not_even_iff_odd.mp heven
    have hp : 1 ≤ p := by omega
    have h_ub : (cycleGraph (2 * p + 1)).fractionalChromaticNumber ≤
        ((2 * p + 1 : ℕ) : ℝ) / (p : ℝ) :=
      (isFoldColorable_cycleGraph_odd p).fractionalChromaticNumber_le_div hp
    have h_lb : ((2 * p + 1 : ℕ) : ℝ) / (p : ℝ) ≤
        (cycleGraph (2 * p + 1)).fractionalChromaticNumber := by
      rw [← (cycleGraph (2 * p + 1)).fractionalCliqueNumber_eq_fractionalChromaticNumber]
      let μ : Fin (2 * p + 1) → ℝ := fun _ ↦ 1 / (p : ℝ)
      have hμ : (cycleGraph (2 * p + 1)).IsFractionalClique μ := by
        refine ⟨fun _ ↦ by positivity, fun S hS ↦ ?_⟩
        have hcard : (S.card : ℝ) ≤ (p : ℝ) :=
          Nat.cast_le.mpr (indepSet_card_le_of_cycleGraph_odd hp hS)
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        calc
          ∑ _v ∈ S, (1 / (p : ℝ)) = (S.card : ℝ) / (p : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ (p : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hcard hp_pos.le
          _ = 1 := div_self hp_pos.ne'
      have htot : ∑ v : Fin (2 * p + 1), μ v = ((2 * p + 1 : ℕ) : ℝ) / (p : ℝ) := by
        simp [μ, div_eq_mul_inv]
      exact htot ▸ le_fractionalCliqueNumber_of_isFractionalClique hμ
    have h_eq : (2 * ((2 * p + 1 : ℕ) : ℝ)) / (((2 * p + 1 : ℕ) : ℝ) - 1) =
        ((2 * p + 1 : ℕ) : ℝ) / (p : ℝ) := by
      have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
      push_cast; field_simp; ring
    exact (le_antisymm h_ub h_lb).trans h_eq.symm

/-- Every Kneser graph `kneserGraph (Fin c) m` admits the canonical tautological `(m, c)`-fold
coloring `s ↦ s.1`. -/
theorem isFoldColorable_kneserGraph (m c : ℕ) : (kneserGraph (Fin c) m).IsFoldColorable m c :=
  ⟨fun s ↦ s.val, fun s ↦ s.property, fun _ _ hadj ↦ hadj.2⟩

/-- Exact fractional chromatic number of the Petersen graph `KG(5, 2)`:
`χ_f(KG(5, 2)) = 5 / 2`. -/
theorem fractionalChromaticNumber_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).fractionalChromaticNumber = 5 / 2 := by
  refine le_antisymm ?_ ?_
  · have hle := (isFoldColorable_kneserGraph 2 5).fractionalChromaticNumber_le_div (by omega)
    norm_num at hle
    exact hle
  · rw [← (kneserGraph (Fin 5) 2).fractionalCliqueNumber_eq_fractionalChromaticNumber]
    let μ : {s : Finset (Fin 5) // s.card = 2} → ℝ := fun _ ↦ 1 / 4
    have hμ : (kneserGraph (Fin 5) 2).IsFractionalClique μ := by
      refine ⟨fun _ ↦ by norm_num, fun S hS ↦ ?_⟩
      have hcard : S.card ≤ 4 :=
        (mem_indepSets_iff.mp hS).card_le_indepNum.trans_eq indepNum_kneserGraph_fin_five_two
      have hcardR : (S.card : ℝ) ≤ 4 := Nat.cast_le.mpr hcard
      simp only [μ, Finset.sum_const, nsmul_eq_mul]; linarith
    have hcardV : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
      rw [card_finset_card_eq, Fintype.card_fin]; decide
    have htot : ∑ s : {s : Finset (Fin 5) // s.card = 2}, μ s = 5 / 2 := by
      simp [μ, hcardV]; norm_num
    exact htot ▸ le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- Exact `2`-fold chromatic number of the Petersen graph `KG(5, 2)`: `χ_2(KG(5, 2)) = 5`. -/
theorem foldChromaticNumber_kneserGraph_fin_five_two_two :
    (kneserGraph (Fin 5) 2).foldChromaticNumber 2 = 5 := by
  have hle : (kneserGraph (Fin 5) 2).foldChromaticNumber 2 ≤ 5 :=
    foldChromaticNumber_le_iff.mpr (isFoldColorable_kneserGraph 2 5)
  have hgeR : (5 : ℝ) ≤ ((kneserGraph (Fin 5) 2).foldChromaticNumber 2 : ℝ) := by
    have h := (kneserGraph (Fin 5) 2).mul_fractionalChromaticNumber_le_foldChromaticNumber
      (m := 2) (by omega)
    rw [fractionalChromaticNumber_kneserGraph_fin_five_two] at h; linarith
  have hge : 5 ≤ (kneserGraph (Fin 5) 2).foldChromaticNumber 2 := by exact_mod_cast hgeR
  omega

end FractionalBridge

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial complete-graph witness: `χ_2(K_3) = 6`. -/
theorem foldChromaticNumber_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).foldChromaticNumber 2 = 6 := by
  simpa using (foldChromaticNumber_top (V := Fin 3) 2)

/-- Nontrivial separation witness: `χ_2(C_5) = 5` (strictly below `2 * χ(C_5) = 6`). -/
theorem foldChromaticNumber_cycleGraph_five_two :
    (cycleGraph 5).foldChromaticNumber 2 = 5 := by
  have hle : (cycleGraph 5).foldChromaticNumber 2 ≤ 5 :=
    foldChromaticNumber_le_iff.mpr (isFoldColorable_cycleGraph_odd 2)
  have hgeR : (5 : ℝ) ≤ ((cycleGraph 5).foldChromaticNumber 2 : ℝ) := by
    have h := (cycleGraph 5).mul_fractionalChromaticNumber_le_foldChromaticNumber
      (m := 2) (by omega)
    rw [fractionalChromaticNumber_cycleGraph_five] at h; linarith
  have hge : 5 ≤ (cycleGraph 5).foldChromaticNumber 2 := by exact_mod_cast hgeR
  omega

/-- Negative colorability witness on the `5`-cycle: `C_5` is not `(2, 4)`-fold colorable. -/
theorem not_isFoldColorable_cycleGraph_five_two_four :
    ¬ (cycleGraph 5).IsFoldColorable 2 4 := by
  intro h
  have hle : (cycleGraph 5).foldChromaticNumber 2 ≤ 4 := foldChromaticNumber_le_iff.mpr h
  rw [foldChromaticNumber_cycleGraph_five_two] at hle; omega

/-- Positive and negative `IsFoldColoring` witnesses on `cycleGraph 5`: a valid `2`-fold
`5`-coloring exists, while the constant empty assignment fails to be a `2`-fold `5`-coloring. -/
theorem exists_isFoldColoring_and_not_cycleGraph_five :
    (∃ φ : Fin 5 → Finset (Fin 5), (cycleGraph 5).IsFoldColoring 2 5 φ) ∧
      (∃ φ : Fin 5 → Finset (Fin 5), ¬ (cycleGraph 5).IsFoldColoring 2 5 φ) := by
  refine ⟨isFoldColorable_cycleGraph_odd 2, fun _ ↦ ∅, fun h ↦ ?_⟩
  have hc := h.card_eq 0; simp at hc

/-- Sharpness witness for `1 ≤ m` in `isFoldColorable_iff_nonempty_hom_kneserGraph`: `K_2` is
`(0, 1)`-fold colorable, yet admits no graph homomorphism into `kneserGraph (Fin 1) 0`. -/
theorem isFoldColorable_zero_and_isEmpty_hom_kneserGraph_zero :
    (⊤ : SimpleGraph (Fin 2)).IsFoldColorable 0 1 ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 2)) →g kneserGraph (Fin 1) 0) := by
  refine ⟨(⊤ : SimpleGraph (Fin 2)).isFoldColorable_zero_left 1, ⟨fun f ↦ ?_⟩⟩
  have hadj : (kneserGraph (Fin 1) 0).Adj (f 0) (f 1) :=
    f.map_rel (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  exact hadj.ne <| Subtype.ext
    ((Finset.card_eq_zero.mp (f 0).property).trans (Finset.card_eq_zero.mp (f 1).property).symm)

end Witnesses

end SimpleGraph
