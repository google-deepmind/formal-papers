module

public import PaperLib.Combinatorics.StructuralDecomposition.GrotzschCycle
public import PaperLib.Combinatorics.StructuralDecomposition.TutteContraction

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Combinatorial Wagner Planarity Implies Planar Rotation

Proves the combinatorial version of Wagner's theorem needed for Grötzsch's theorem: every finite
`2`-vertex-connected Wagner-planar simple graph admits a genus-zero combinatorial rotation system
(`SimpleGraph.PlanarRotation`).

## Main declarations

* `SimpleGraph.IsWagnerPlanar.hasPlanarRotation_of_isVertexConnected_two`: every finite
  `2`-vertex-connected Wagner-planar simple graph admits a `PlanarRotation`.
-/

public section

open Equiv Equiv.Perm

namespace SimpleGraph

/-! ### 1. Cyclic Arcs and Forbidden $K_5$ / $K_{3,3}$ Minors -/

section ForbiddenMinors

private def cycArc {V : Type*} {m : ℕ} (hm : 0 < m) (cyc : Fin m → V)
    (start len : ℕ) : Set V :=
  {v | ∃ r : ℕ, r < len ∧ cyc ⟨(start + r) % m, Nat.mod_lt _ hm⟩ = v}

private lemma cycArc_mem_start {V : Type*} {m : ℕ} (hm : 0 < m) (cyc : Fin m → V)
    {start len : ℕ} (hlen : 0 < len) :
    cyc ⟨start % m, Nat.mod_lt _ hm⟩ ∈ cycArc hm cyc start len :=
  ⟨0, hlen, by simp⟩

private lemma cycArc_nonempty {V : Type*} {m : ℕ} (hm : 0 < m) (cyc : Fin m → V)
    {start len : ℕ} (hlen : 0 < len) :
    (cycArc hm cyc start len).Nonempty :=
  ⟨cyc ⟨start % m, Nat.mod_lt _ hm⟩, cycArc_mem_start hm cyc hlen⟩

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected :=
  { preconnected := fun a b ↦ by
      have h : a = b := Subtype.ext (a.property.trans b.property.symm)
      rw [h]
    nonempty := ⟨⟨v, rfl⟩⟩ }

private lemma cycArc_connected {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 0 < m)
    {cyc : Fin m → V}
    (hadj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    {start len : ℕ} (hlen : 0 < len) :
    (G.induce (cycArc hm cyc start len)).Connected := by
  set S := cycArc hm cyc start len
  let s₀ : S := ⟨cyc ⟨start % m, Nat.mod_lt _ hm⟩, cycArc_mem_start hm cyc hlen⟩
  have hreach : ∀ r : ℕ, (hr : r < len) →
      (G.induce S).Reachable s₀ ⟨cyc ⟨(start + r) % m, Nat.mod_lt _ hm⟩, ⟨r, hr, rfl⟩⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h : (⟨cyc ⟨(start + 0) % m, Nat.mod_lt _ hm⟩, ⟨0, hr, rfl⟩⟩ : S) = s₀ := by
        apply Subtype.ext; simp [s₀]
      rw [h]
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep : G.Adj (cyc ⟨(start + r) % m, Nat.mod_lt _ hm⟩)
          (cyc ⟨(start + (r + 1)) % m, Nat.mod_lt _ hm⟩) := by
        have hmod : ((start + r) % m + 1) % m = (start + (r + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hidx : (⟨((start + r) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
            ⟨(start + (r + 1)) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
        rw [← hidx]
        exact hadj ⟨(start + r) % m, Nat.mod_lt _ hm⟩
      exact hprev.trans (Adj.reachable hstep)
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨s₀⟩ }
  obtain ⟨r₁, hr₁, h₁⟩ := a.property
  obtain ⟨r₂, hr₂, h₂⟩ := b.property
  have ha : a = ⟨cyc ⟨(start + r₁) % m, Nat.mod_lt _ hm⟩, ⟨r₁, hr₁, rfl⟩⟩ := Subtype.ext h₁.symm
  have hb : b = ⟨cyc ⟨(start + r₂) % m, Nat.mod_lt _ hm⟩, ⟨r₂, hr₂, rfl⟩⟩ := Subtype.ext h₂.symm
  rw [ha, hb]
  exact (hreach r₁ hr₁).symm.trans (hreach r₂ hr₂)

private lemma cycArc_adj_of_mod_eq {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 0 < m)
    {cyc : Fin m → V}
    (hadj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    {s₁ l₁ s₂ l₂ : ℕ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hmod : (s₁ + l₁) % m = s₂ % m) :
    ∃ u ∈ cycArc hm cyc s₁ l₁, ∃ v ∈ cycArc hm cyc s₂ l₂, G.Adj u v := by
  refine ⟨cyc ⟨(s₁ + (l₁ - 1)) % m, Nat.mod_lt _ hm⟩, ⟨l₁ - 1, by omega, rfl⟩,
    cyc ⟨s₂ % m, Nat.mod_lt _ hm⟩, cycArc_mem_start hm cyc hl₂, ?_⟩
  have heq : ((s₁ + (l₁ - 1)) % m + 1) % m = s₂ % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.sub_add_cancel hl₁, hmod]
  have hidx : (⟨((s₁ + (l₁ - 1)) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨s₂ % m, Nat.mod_lt _ hm⟩ := Fin.ext heq
  rw [← hidx]
  exact hadj ⟨(s₁ + (l₁ - 1)) % m, Nat.mod_lt _ hm⟩

private lemma cycArc_disjoint {V : Type*} {m : ℕ} (hm : 0 < m) {cyc : Fin m → V}
    (hinj : Function.Injective cyc) {s₁ l₁ s₂ l₂ : ℕ}
    (h₁ : s₁ + l₁ ≤ s₂) (h₂ : s₂ + l₂ ≤ s₁ + m) :
    Disjoint (cycArc hm cyc s₁ l₁) (cycArc hm cyc s₂ l₂) := by
  rw [Set.disjoint_left]
  rintro v ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, heq⟩
  have hmod : (s₁ + r₁) % m = (s₂ + r₂) % m := congrArg Fin.val (hinj heq.symm)
  set a := s₁ + r₁
  set b := s₂ + r₂
  have hab : a < b := by omega
  have hba : b < a + m := by omega
  have hda := Nat.div_add_mod a m
  have hdb := Nat.div_add_mod b m
  have hq : a / m < b / m := by
    by_contra hge; push Not at hge
    have hmul : m * (b / m) ≤ m * (a / m) := Nat.mul_le_mul_left m hge
    omega
  have hmul : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m (by omega)
  rw [Nat.mul_add, mul_one] at hmul
  omega

private lemma disjoint_singleton_cycArc {V : Type*} {m : ℕ} (hm : 0 < m) {cyc : Fin m → V}
    {v : V} (hv : ∀ t : Fin m, cyc t ≠ v) (start len : ℕ) :
    Disjoint ({v} : Set V) (cycArc hm cyc start len) := by
  rw [Set.disjoint_left]
  rintro w hw ⟨r, _, rfl⟩
  exact hv _ hw

private lemma isMinor_completeGraph_fin5_of_three_common {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) {m : ℕ} (hm : 0 < m) {cyc : Fin m → V}
    (hinj : Function.Injective cyc) (hnx : ∀ t, cyc t ≠ x) (hny : ∀ t, cyc t ≠ y)
    (hadj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    {t₀ t₁ t₂ : Fin m} (h01 : t₀.val < t₁.val) (h12 : t₁.val < t₂.val)
    (hx0 : G.Adj x (cyc t₀)) (hx1 : G.Adj x (cyc t₁)) (hx2 : G.Adj x (cyc t₂))
    (hy0 : G.Adj y (cyc t₀)) (hy1 : G.Adj y (cyc t₁)) (hy2 : G.Adj y (cyc t₂)) :
    IsMinor (completeGraph (Fin 5)) G := by
  let B : Fin 5 → Set V := fun
    | 0 => {x}
    | 1 => {y}
    | 2 => cycArc hm cyc t₀.val (t₁.val - t₀.val)
    | 3 => cycArc hm cyc t₁.val (t₂.val - t₁.val)
    | 4 => cycArc hm cyc t₂.val (t₀.val + m - t₂.val)
  have ht0_mem : cyc t₀ ∈ B 2 := by
    have hmod : (⟨t₀.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₀ := Fin.ext (Nat.mod_eq_of_lt t₀.isLt)
    simpa [B, hmod] using cycArc_mem_start hm cyc (start := t₀.val) (len :=
        t₁.val - t₀.val) (by omega)
  have ht1_mem : cyc t₁ ∈ B 3 := by
    have hmod : (⟨t₁.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₁ := Fin.ext (Nat.mod_eq_of_lt t₁.isLt)
    simpa [B, hmod] using cycArc_mem_start hm cyc (start := t₁.val) (len :=
        t₂.val - t₁.val) (by omega)
  have ht2_mem : cyc t₂ ∈ B 4 := by
    have hmod : (⟨t₂.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₂ := Fin.ext (Nat.mod_eq_of_lt t₂.isLt)
    simpa [B, hmod] using cycArc_mem_start hm cyc (start := t₂.val)
      (len := t₀.val + m - t₂.val) (by omega)
  have h23 : ∃ u ∈ B 2, ∃ v ∈ B 3, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega) (by rw [Nat.add_sub_of_le h01.le])
  have h34 : ∃ u ∈ B 3, ∃ v ∈ B 4, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega) (by rw [Nat.add_sub_of_le h12.le])
  have h42 : ∃ u ∈ B 4, ∃ v ∈ B 2, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega)
      (by rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right])
  have hd23 : Disjoint (B 2) (B 3) := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd24 : Disjoint (B 2) (B 4) := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd34 : Disjoint (B 3) (B 4) := cycArc_disjoint hm hinj (by omega) (by omega)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Set.singleton_nonempty x
    · exact Set.singleton_nonempty y
    · exact cycArc_nonempty hm cyc (by omega)
    · exact cycArc_nonempty hm cyc (by omega)
    · exact cycArc_nonempty hm cyc (by omega)
  · intro i; fin_cases i
    · exact connected_induce_singleton G x
    · exact connected_induce_singleton G y
    · exact cycArc_connected hm hadj (by omega)
    · exact cycArc_connected hm hadj (by omega)
    · exact cycArc_connected hm hadj (by omega)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact (hij rfl).elim
        | exact Set.disjoint_singleton.mpr hxy.ne
        | exact Set.disjoint_singleton.mpr hxy.ne.symm
        | exact disjoint_singleton_cycArc hm hnx _ _
        | exact (disjoint_singleton_cycArc hm hnx _ _).symm
        | exact disjoint_singleton_cycArc hm hny _ _
        | exact (disjoint_singleton_cycArc hm hny _ _).symm
        | exact hd23 | exact hd23.symm
        | exact hd24 | exact hd24.symm
        | exact hd34 | exact hd34.symm
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨x, rfl, y, rfl, hxy⟩
    · exact ⟨x, rfl, cyc t₀, ht0_mem, hx0⟩
    · exact ⟨x, rfl, cyc t₁, ht1_mem, hx1⟩
    · exact ⟨x, rfl, cyc t₂, ht2_mem, hx2⟩
    · exact ⟨y, rfl, x, rfl, hxy.symm⟩
    · exact (hij rfl).elim
    · exact ⟨y, rfl, cyc t₀, ht0_mem, hy0⟩
    · exact ⟨y, rfl, cyc t₁, ht1_mem, hy1⟩
    · exact ⟨y, rfl, cyc t₂, ht2_mem, hy2⟩
    · exact ⟨cyc t₀, ht0_mem, x, rfl, hx0.symm⟩
    · exact ⟨cyc t₀, ht0_mem, y, rfl, hy0.symm⟩
    · exact (hij rfl).elim
    · exact h23
    · obtain ⟨u, hu, v, hv, h⟩ := h42; exact ⟨v, hv, u, hu, h.symm⟩
    · exact ⟨cyc t₁, ht1_mem, x, rfl, hx1.symm⟩
    · exact ⟨cyc t₁, ht1_mem, y, rfl, hy1.symm⟩
    · obtain ⟨u, hu, v, hv, h⟩ := h23; exact ⟨v, hv, u, hu, h.symm⟩
    · exact (hij rfl).elim
    · exact h34
    · exact ⟨cyc t₂, ht2_mem, x, rfl, hx2.symm⟩
    · exact ⟨cyc t₂, ht2_mem, y, rfl, hy2.symm⟩
    · exact h42
    · obtain ⟨u, hu, v, hv, h⟩ := h34; exact ⟨v, hv, u, hu, h.symm⟩
    · exact (hij rfl).elim

private lemma isMinor_completeBipartiteGraph_fin3_of_altQuad {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) {m : ℕ} (hm : 0 < m) {cyc : Fin m → V}
    (hinj : Function.Injective cyc) (hnx : ∀ t, cyc t ≠ x) (hny : ∀ t, cyc t ≠ y)
    (hadj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩))
    {t₀ t₁ t₂ t₃ : Fin m} (h01 : t₀.val < t₁.val) (h12 : t₁.val < t₂.val) (h23 : t₂.val < t₃.val)
    (hx0 : G.Adj x (cyc t₀)) (hy1 : G.Adj y (cyc t₁))
    (hx2 : G.Adj x (cyc t₂)) (hy3 : G.Adj y (cyc t₃)) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  let A0 := cycArc hm cyc t₀.val (t₁.val - t₀.val)
  let A1 := cycArc hm cyc t₁.val (t₂.val - t₁.val)
  let A2 := cycArc hm cyc t₂.val (t₃.val - t₂.val)
  let A3 := cycArc hm cyc t₃.val (t₀.val + m - t₃.val)
  let B : Fin 3 ⊕ Fin 3 → Set V := fun
    | Sum.inl 0 => {x}
    | Sum.inl 1 => A1
    | Sum.inl 2 => A3
    | Sum.inr 0 => {y}
    | Sum.inr 1 => A0
    | Sum.inr 2 => A2
  have ht0_mem : cyc t₀ ∈ A0 := by
    have hmod : (⟨t₀.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₀ := Fin.ext (Nat.mod_eq_of_lt t₀.isLt)
    simpa [A0, hmod] using cycArc_mem_start hm cyc (start := t₀.val) (len :=
        t₁.val - t₀.val) (by omega)
  have ht1_mem : cyc t₁ ∈ A1 := by
    have hmod : (⟨t₁.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₁ := Fin.ext (Nat.mod_eq_of_lt t₁.isLt)
    simpa [A1, hmod] using cycArc_mem_start hm cyc (start := t₁.val) (len :=
        t₂.val - t₁.val) (by omega)
  have ht2_mem : cyc t₂ ∈ A2 := by
    have hmod : (⟨t₂.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₂ := Fin.ext (Nat.mod_eq_of_lt t₂.isLt)
    simpa [A2, hmod] using cycArc_mem_start hm cyc (start := t₂.val) (len :=
        t₃.val - t₂.val) (by omega)
  have ht3_mem : cyc t₃ ∈ A3 := by
    have hmod : (⟨t₃.val % m, Nat.mod_lt _ hm⟩ : Fin m) = t₃ := Fin.ext (Nat.mod_eq_of_lt t₃.isLt)
    simpa [A3, hmod] using cycArc_mem_start hm cyc (start := t₃.val)
      (len := t₀.val + m - t₃.val) (by omega)
  have ha01 : ∃ u ∈ A0, ∃ v ∈ A1, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega) (by rw [Nat.add_sub_of_le h01.le])
  have ha12 : ∃ u ∈ A1, ∃ v ∈ A2, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega) (by rw [Nat.add_sub_of_le h12.le])
  have ha23 : ∃ u ∈ A2, ∃ v ∈ A3, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega) (by rw [Nat.add_sub_of_le h23.le])
  have ha30 : ∃ u ∈ A3, ∃ v ∈ A0, G.Adj u v :=
    cycArc_adj_of_mod_eq hm hadj (by omega) (by omega)
      (by rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right])
  have hd01 : Disjoint A0 A1 := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd02 : Disjoint A0 A2 := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd03 : Disjoint A0 A3 := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd12 : Disjoint A1 A2 := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd13 : Disjoint A1 A3 := cycArc_disjoint hm hinj (by omega) (by omega)
  have hd23 : Disjoint A2 A3 := cycArc_disjoint hm hinj (by omega) (by omega)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) <;> fin_cases i
    · exact Set.singleton_nonempty x
    · exact cycArc_nonempty hm cyc (by omega)
    · exact cycArc_nonempty hm cyc (by omega)
    · exact Set.singleton_nonempty y
    · exact cycArc_nonempty hm cyc (by omega)
    · exact cycArc_nonempty hm cyc (by omega)
  · rintro (i | i) <;> fin_cases i
    · exact connected_induce_singleton G x
    · exact cycArc_connected hm hadj (by omega)
    · exact cycArc_connected hm hadj (by omega)
    · exact connected_induce_singleton G y
    · exact cycArc_connected hm hadj (by omega)
    · exact cycArc_connected hm hadj (by omega)
  · rintro (i | i) (j | j) hij <;> fin_cases i <;> fin_cases j <;>
      first
        | exact (hij rfl).elim
        | exact Set.disjoint_singleton.mpr hxy.ne
        | exact Set.disjoint_singleton.mpr hxy.ne.symm
        | exact disjoint_singleton_cycArc hm hnx _ _
        | exact (disjoint_singleton_cycArc hm hnx _ _).symm
        | exact disjoint_singleton_cycArc hm hny _ _
        | exact (disjoint_singleton_cycArc hm hny _ _).symm
        | exact hd01 | exact hd01.symm
        | exact hd02 | exact hd02.symm
        | exact hd03 | exact hd03.symm
        | exact hd12 | exact hd12.symm
        | exact hd13 | exact hd13.symm
        | exact hd23 | exact hd23.symm
  · have hpair : ∀ i j : Fin 3, ∃ u ∈ B (Sum.inl i), ∃ v ∈ B (Sum.inr j), G.Adj u v := by
      intro i j; fin_cases i <;> fin_cases j
      · exact ⟨x, rfl, y, rfl, hxy⟩
      · exact ⟨x, rfl, cyc t₀, ht0_mem, hx0⟩
      · exact ⟨x, rfl, cyc t₂, ht2_mem, hx2⟩
      · exact ⟨cyc t₁, ht1_mem, y, rfl, hy1.symm⟩
      · obtain ⟨u, hu, v, hv, h⟩ := ha01; exact ⟨v, hv, u, hu, h.symm⟩
      · exact ha12
      · exact ⟨cyc t₃, ht3_mem, y, rfl, hy3.symm⟩
      · exact ha30
      · obtain ⟨u, hu, v, hv, h⟩ := ha23; exact ⟨v, hv, u, hu, h.symm⟩
    rintro (i | i) (j | j) hadj_bip
    · exact (by simp [completeBipartiteGraph] at hadj_bip : False).elim
    · exact hpair i j
    · obtain ⟨u, hu, v, hv, h⟩ := hpair j i; exact ⟨v, hv, u, hu, h.symm⟩
    · exact (by simp [completeBipartiteGraph] at hadj_bip : False).elim

end ForbiddenMinors

/-! ### 2. Two-Cut Decomposition into Smaller `2`-Connected Minors -/

section TwoCutDecomposition

private lemma exists_adj_boundary_of_walk_mem {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) {P : V → Prop} (ha : P a) (hb : ¬ P b) :
    ∃ u v : V, u ∈ p.support ∧ v ∈ p.support ∧ G.Adj u v ∧ P u ∧ ¬ P v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u w v hadj q ih =>
    by_cases hw : P w
    · obtain ⟨u', v', hu', hv', hadj', hPu', hPv'⟩ := ih hw hb
      exact ⟨u', v', by simp [hu'], by simp [hv'], hadj', hPu', hPv'⟩
    · exact ⟨u, w, by simp, by simp, hadj, ha, hw⟩

private lemma exists_exit_to_cut_of_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} {A T : Set V}
    (hA_closed : ∀ a ∈ A, ∀ b : V, G.Adj a b → b ≠ u → b ≠ v → b ∈ A)
    {a b : V} (q : G.Walk a b) (haB : a ∉ ({u, v} : Set V) ∪ A)
    (hbU : b ∈ ({u, v} : Set V) ∪ A) (hqT : ∀ t ∈ q.support, t ∉ T) :
    ∃ w : V, (w = u ∨ w = v) ∧ w ∉ T ∧
      ∃ q' : G.Walk w b, q'.length ≤ q.length ∧ (∀ t ∈ q'.support, t ∉ T) := by
  induction q with
  | nil => exact (haB hbU).elim
  | @cons a₁ c b₁ hadj q₁ ih =>
    have hcT : c ∉ T := hqT c (by simp)
    have hq₁T : ∀ t ∈ q₁.support, t ∉ T := fun t ht ↦ hqT t (by simp [ht])
    by_cases hcU : c ∈ ({u, v} : Set V) ∪ A
    · have hcuv : c = u ∨ c = v := by
        rcases hcU with hcuv | hcA
        · simpa using hcuv
        · exfalso
          have ha_ne_u : a₁ ≠ u := fun h ↦ haB (Or.inl (Or.inl h))
          have ha_ne_v : a₁ ≠ v := fun h ↦ haB (Or.inl (Or.inr h))
          exact haB (Or.inr (hA_closed c hcA a₁ hadj.symm ha_ne_u ha_ne_v))
      exact ⟨c, hcuv, hcT, q₁, by simp, hq₁T⟩
    · obtain ⟨w, hwuv, hwT, q', hlen, hq'T⟩ := ih hcU hbU hq₁T
      exact ⟨w, hwuv, hwT, q', by simp; omega, hq'T⟩

private lemma side_props_of_twoCut {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {u v : V} (huv : u ≠ v)
    {A : Set V} (hA_ne : A.Nonempty) (hA_sub : A ⊆ ({u, v} : Set V)ᶜ)
    (hA_closed : ∀ a ∈ A, ∀ b : V, G.Adj a b → b ≠ u → b ≠ v → b ∈ A)
    {b₀ : V} (hb₀_not : b₀ ∉ ({u, v} : Set V) ∪ A) :
    let U : Set V := {u, v} ∪ A
    let u' : U := ⟨u, Or.inl (Or.inl rfl)⟩
    let v' : U := ⟨v, Or.inl (Or.inr rfl)⟩
    let GA : SimpleGraph U := G.induce U ⊔ SimpleGraph.fromEdgeSet {s(u', v')}
    Nat.card U < Nat.card V ∧ GA.Adj u' v' ∧ IsMinor GA G ∧ GA.IsVertexConnected 2 := by
  classical
  cases nonempty_fintype V
  intro U u' v' GA
  have hb₀_uv : b₀ ∉ ({u, v} : Set V) := fun h ↦ hb₀_not (Or.inl h)
  have hb₀_A : b₀ ∉ A := fun h ↦ hb₀_not (Or.inr h)
  -- 1. Strictly fewer vertices.
  have hcard_lt : Nat.card U < Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
        have : b₀ ∈ Finset.univ.filter (· ∈ U) := by rw [h]; exact Finset.mem_univ b₀
        exact hb₀_not (Finset.mem_filter.mp this).2⟩)
  -- 2. Virtual edge present.
  have hadj_uv : GA.Adj u' v' :=
    Or.inr ⟨rfl, fun h ↦ huv (congrArg Subtype.val h)⟩
  -- 3. `GA` is a minor of `G` via contracting `{u} ∪ K` (the `b₀`-component of `G - {u, v}`).
  have hminor : IsMinor GA G := by
    let K : Set V := {w | ∃ hw : w ∉ ({u, v} : Set V),
      (G.induce ({u, v} : Set V)ᶜ).Reachable ⟨b₀, hb₀_uv⟩ ⟨w, hw⟩}
    have hb₀_K : b₀ ∈ K := ⟨hb₀_uv, .refl _⟩
    have hK_disj_U : Disjoint K U := by
      rw [Set.disjoint_left]
      rintro w ⟨hw_uv, hreach⟩ hwU
      have hwA : w ∈ A := hwU.resolve_left hw_uv
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp hreach
      have hwalk_notA : ∀ {x y : V} (q : G.Walk x y), x ∉ ({u, v} : Set V) ∪ A →
          (∀ t ∈ q.support, t ∉ ({u, v} : Set V)) → y ∉ A := by
        intro x y q hx hq
        induction q with
        | nil => exact fun h ↦ hx (Or.inr h)
        | @cons x₁ x₂ y₁ hadj q' ih =>
          have hx₂_uv : x₂ ∉ ({u, v} : Set V) := hq x₂ (by simp)
          have hx₂_notA : x₂ ∉ A := fun hx₂A ↦ by
            have h1 : x₁ ≠ u := fun h ↦ hx (Or.inl (Or.inl h))
            have h2 : x₁ ≠ v := fun h ↦ hx (Or.inl (Or.inr h))
            exact hx (Or.inr (hA_closed x₂ hx₂A x₁ hadj.symm h1 h2))
          exact ih (fun h ↦ h.elim hx₂_uv hx₂_notA) (fun t ht ↦ hq t (by simp [ht]))
      exact hwalk_notA p hb₀_not hp hwA
    have hK_closed : ∀ w ∈ K, ∀ z : V, G.Adj w z → z ≠ u → z ≠ v → z ∈ K := by
      rintro w ⟨hw_uv, hreach⟩ z hadj hzu hzv
      have hz_uv : z ∉ ({u, v} : Set V) := by simp [hzu, hzv]
      exact ⟨hz_uv, hreach.trans (Adj.reachable (show (G.induce ({u, v} : Set V)ᶜ).Adj
        ⟨w, hw_uv⟩ ⟨z, hz_uv⟩ from hadj))⟩
    obtain ⟨a₀, ha₀A⟩ := hA_ne
    have ha₀_uv : a₀ ∉ ({u, v} : Set V) := hA_sub ha₀A
    have ha₀_notK : a₀ ∉ K := fun h ↦ Set.disjoint_left.mp hK_disj_U h (Or.inr ha₀A)
    have hK_adj_u : ∃ k₁ ∈ K, G.Adj k₁ u := by
      have hpc : (G.induce ({v} : Set V)ᶜ).Preconnected :=
        (isVertexConnected_iff.mp h2).2 (by simp)
      have hb₀v : b₀ ≠ v := fun h ↦ hb₀_uv (Or.inr h)
      have ha₀v : a₀ ≠ v := fun h ↦ ha₀_uv (Or.inr h)
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hpc ⟨b₀, hb₀v⟩ ⟨a₀, ha₀v⟩)
      obtain ⟨k₁, z, _, hz_supp, hadj, hk₁K, hzK⟩ :=
        exists_adj_boundary_of_walk_mem p hb₀_K ha₀_notK
      have hzv : z ≠ v := hp z hz_supp
      have hzu : z = u := by
        by_contra hne
        exact hzK (hK_closed k₁ hk₁K z hadj hne hzv)
      exact ⟨k₁, hk₁K, hzu ▸ hadj⟩
    have hK_adj_v : ∃ k₂ ∈ K, G.Adj k₂ v := by
      have hpc : (G.induce ({u} : Set V)ᶜ).Preconnected :=
        (isVertexConnected_iff.mp h2).2 (by simp)
      have hb₀u : b₀ ≠ u := fun h ↦ hb₀_uv (Or.inl h)
      have ha₀u : a₀ ≠ u := fun h ↦ ha₀_uv (Or.inl h)
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hpc ⟨b₀, hb₀u⟩ ⟨a₀, ha₀u⟩)
      obtain ⟨k₂, z, _, hz_supp, hadj, hk₂K, hzK⟩ :=
        exists_adj_boundary_of_walk_mem p hb₀_K ha₀_notK
      have hzu : z ≠ u := hp z hz_supp
      have hzv : z = v := by
        by_contra hne
        exact hzK (hK_closed k₂ hk₂K z hadj hzu hne)
      exact ⟨k₂, hk₂K, hzv ▸ hadj⟩
    obtain ⟨k₁, hk₁K, hk₁u⟩ := hK_adj_u
    obtain ⟨k₂, hk₂K, hk₂v⟩ := hK_adj_v
    let M : U → Set V := fun z ↦ if z = u' then insert u K else {z.val}
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro z
      by_cases hz : z = u'
      · simp [M, hz]
      · simp [M, hz]
    · intro z
      by_cases hz : z = u'
      · have hM : M z = insert u K := by simp [M, hz]
        rw [hM]
        have hu_mem : u ∈ insert u K := Or.inl rfl
        have hreach_b0 : ∀ w : (insert u K : Set V),
            (G.induce (insert u K)).Reachable ⟨b₀, Or.inr hb₀_K⟩ w := by
          rintro ⟨w, hw | ⟨hw_uv, hreach⟩⟩
          · subst w
            obtain ⟨p, hp⟩ := reachable_induce_iff.mp hk₁K.2
            have hp_in : ∀ t ∈ p.support, t ∈ insert u K := fun t ht ↦
              Or.inr ⟨hp t ht, reachable_induce_iff.mpr
                ⟨p.takeUntil t ht, fun s hs ↦ hp s (p.support_takeUntil_subset_support ht hs)⟩⟩
            have h1 : (G.induce (insert u K)).Reachable ⟨b₀, Or.inr hb₀_K⟩
                ⟨k₁, Or.inr hk₁K⟩ := reachable_induce_iff.mpr ⟨p, hp_in⟩
            exact h1.trans (Adj.reachable hk₁u)
          · obtain ⟨p, hp⟩ := reachable_induce_iff.mp hreach
            exact reachable_induce_iff.mpr ⟨p, fun t ht ↦ Or.inr ⟨hp t ht, reachable_induce_iff.mpr
              ⟨p.takeUntil t ht, fun s hs ↦ hp s (p.support_takeUntil_subset_support ht hs)⟩⟩⟩
        exact { preconnected := fun x y ↦ (hreach_b0 x).symm.trans (hreach_b0 y)
                nonempty := ⟨⟨u, hu_mem⟩⟩ }
      · have hM : M z = {z.val} := by simp [M, hz]
        rw [hM]
        exact connected_induce_singleton G z.val
    · intro z₁ z₂ hne
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      by_cases h1 : z₁ = u'
      · have h2' : z₂ ≠ u' := fun h ↦ hne (h1.trans h.symm)
        simp only [M, h1, h2', ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
        subst hw₂
        rcases hw₁ with hu | hK
        · exact h2' (Subtype.ext hu)
        · exact Set.disjoint_left.mp hK_disj_U hK z₂.property
      · by_cases h2' : z₂ = u'
        · simp only [M, h1, h2', ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
          subst hw₁
          rcases hw₂ with hu | hK
          · exact h1 (Subtype.ext hu)
          · exact Set.disjoint_left.mp hK_disj_U hK z₁.property
        · simp only [M, h1, h2', ↓reduceIte, Set.mem_singleton_iff] at hw₁ hw₂
          exact hne (Subtype.ext (hw₁.symm.trans hw₂))
    · intro z₁ z₂ hadj
      rcases hadj with hGadj | ⟨hpair, _⟩
      · have hmem : ∀ z : U, z.val ∈ M z := fun z ↦ by
          by_cases hz : z = u'
          · subst hz; simp [M, u']
          · simp [M, hz]
        exact ⟨z₁.val, hmem z₁, z₂.val, hmem z₂, hGadj⟩
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨k₂, by simp [M, hk₂K], v, by simp [M, v', show v' ≠ u' from
            fun h ↦ huv (congrArg Subtype.val h).symm], hk₂v⟩
        · exact ⟨v, by simp [M, v', show v' ≠ u' from
            fun h ↦ huv (congrArg Subtype.val h).symm], k₂, by simp [M, hk₂K], hk₂v.symm⟩
  -- 4. `GA` is `2`-vertex-connected.
  have h2A : GA.IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨?_, ?_⟩
    · obtain ⟨a₀, ha₀A⟩ := hA_ne
      have ha₀u : a₀ ≠ u := fun h ↦ hA_sub ha₀A (Or.inl h)
      have ha₀v : a₀ ≠ v := fun h ↦ hA_sub ha₀A (Or.inr h)
      let a₀' : U := ⟨a₀, Or.inr ha₀A⟩
      have hcard3 : 3 ≤ Fintype.card U := by
        have hsub : ({u', v', a₀'} : Finset U).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun h ↦ ha₀v (congrArg Subtype.val h).symm
          · simp [u', v', a₀', Subtype.ext_iff, huv, ha₀u.symm]
        calc
          3 = ({u', v', a₀'} : Finset U).card := hsub.symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card U := rfl
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
      exact_mod_cast hcard3
    · intro S hS
      let T : Set V := Subtype.val '' S
      have hT_lt : T.encard < 2 := (Set.encard_image_le Subtype.val S).trans_lt hS
      have hpcG : (G.induce Tᶜ).Preconnected := (isVertexConnected_iff.mp h2).2 hT_lt
      have hwalk_ind : ∀ (n : ℕ) (a b : V) (x y : (Sᶜ : Set U)),
          x.val.val = a → y.val.val = b → ∀ (p : G.Walk a b),
          p.length ≤ n → (∀ t ∈ p.support, t ∉ T) → (GA.induce Sᶜ).Reachable x y := by
        intro n
        induction n with
        | zero =>
          intro a b x y hx hy p hlen _
          cases p with
          | nil =>
            have hxy : x = y := Subtype.ext (Subtype.ext (hx.trans hy.symm))
            rw [hxy]
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro a b x y hx hy p hlen hpT
          cases p with
          | nil =>
            have hxy : x = y := Subtype.ext (Subtype.ext (hx.trans hy.symm))
            rw [hxy]
          | @cons _ z _ hadj q =>
            have hqlen : q.length ≤ n := by simp at hlen; omega
            have hqT : ∀ t ∈ q.support, t ∉ T := fun t ht ↦ hpT t (by simp [ht])
            by_cases hzU : z ∈ U
            · have hzS : (⟨z, hzU⟩ : U) ∉ S := fun h ↦ hpT z (by simp) ⟨⟨z, hzU⟩, h, rfl⟩
              have hstep : (GA.induce Sᶜ).Adj x ⟨⟨z, hzU⟩, hzS⟩ :=
                Or.inl (show G.Adj x.val.val z from hx.symm ▸ hadj)
              exact hstep.reachable.trans (ih z b ⟨⟨z, hzU⟩, hzS⟩ y rfl hy q hqlen hqT)
            · have hxuv : x.val.val = u ∨ x.val.val = v := by
                rcases x.val.property with hxuv | hxA
                · simpa using hxuv
                · exfalso
                  have hzu : z ≠ u := fun h ↦ hzU (Or.inl (Or.inl h))
                  have hzv : z ≠ v := fun h ↦ hzU (Or.inl (Or.inr h))
                  exact hzU (Or.inr (hA_closed x.val.val hxA z (hx.symm ▸ hadj) hzu hzv))
              obtain ⟨w, hwuv, hwT, q', hq'len, hq'T⟩ :=
                exists_exit_to_cut_of_walk hA_closed q hzU (hy ▸ y.val.property) hqT
              have hwU : w ∈ U := Or.inl hwuv
              have hwS : (⟨w, hwU⟩ : U) ∉ S := fun h ↦ hwT ⟨⟨w, hwU⟩, h, rfl⟩
              have hreach_wy := ih w b ⟨⟨w, hwU⟩, hwS⟩ y rfl hy q' (hq'len.trans hqlen) hq'T
              by_cases hxw : x.val.val = w
              · have heq : x = ⟨⟨w, hwU⟩, hwS⟩ := Subtype.ext (Subtype.ext hxw)
                rw [heq]; exact hreach_wy
              · have hstep : (GA.induce Sᶜ).Adj x ⟨⟨w, hwU⟩, hwS⟩ := by
                  rcases hxuv with hxu | hxv <;> rcases hwuv with hwu | hwv
                  · exact (hxw (hxu.trans hwu.symm)).elim
                  · have hx' : x.val = u' := Subtype.ext hxu
                    have hw' : (⟨w, hwU⟩ : U) = v' := Subtype.ext hwv
                    change GA.Adj x.val ⟨w, hwU⟩; rw [hx', hw']; exact hadj_uv
                  · have hx' : x.val = v' := Subtype.ext hxv
                    have hw' : (⟨w, hwU⟩ : U) = u' := Subtype.ext hwu
                    change GA.Adj x.val ⟨w, hwU⟩; rw [hx', hw']; exact hadj_uv.symm
                  · exact (hxw (hxv.trans hwv.symm)).elim
                exact hstep.reachable.trans hreach_wy
      intro x y
      have hxT : x.val.val ∉ T := by
        rintro ⟨z, hzS, hzx⟩
        exact x.property ((Subtype.ext hzx : z = x.val) ▸ hzS)
      have hyT : y.val.val ∉ T := by
        rintro ⟨z, hzS, hzy⟩
        exact y.property ((Subtype.ext hzy : z = y.val) ▸ hzS)
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hpcG ⟨x.val.val, hxT⟩ ⟨y.val.val, hyT⟩)
      exact hwalk_ind p.length x.val.val y.val.val x y rfl rfl p (le_refl _) hp
  exact ⟨hcard_lt, hadj_uv, hminor, h2A⟩

private lemma twoCut_decomp {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard : 4 ≤ Nat.card V)
    (hnot3 : ¬ G.IsVertexConnected 3) :
    ∃ (U₁ U₂ : Set V) (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂)
      (u₁ v₁ : U₁) (u₂ v₂ : U₂) (keepEdge : Bool),
      Nat.card U₁ < Nat.card V ∧ Nat.card U₂ < Nat.card V ∧
      G₁.IsVertexConnected 2 ∧ G₂.IsVertexConnected 2 ∧
      IsMinor G₁ G ∧ IsMinor G₂ G ∧
      G₁.Adj u₁ v₁ ∧ G₂.Adj u₂ v₂ ∧
      Nonempty (twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ keepEdge ≃g G) := by
  classical
  cases nonempty_fintype V
  have hcard3 : 3 + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  rw [isVertexConnected_iff] at hnot3
  push Not at hnot3
  obtain ⟨S, hS_lt3, hdisc⟩ := hnot3 hcard3
  have hS_not_lt2 : ¬ S.encard < 2 := fun hlt ↦ hdisc ((isVertexConnected_iff.mp h2).2 hlt)
  have hS_card2 : S.toFinset.card = 2 := by
    have hcoe : S.encard = (S.toFinset.card : ℕ∞) := by
      rw [Set.encard_eq_coe_toFinset_card]
    rw [hcoe] at hS_lt3 hS_not_lt2
    have h1 : S.toFinset.card < 3 := by exact_mod_cast hS_lt3
    have h2' : ¬ S.toFinset.card < 2 := fun h ↦ hS_not_lt2 (by exact_mod_cast h)
    omega
  obtain ⟨u, v, huv, hSfin⟩ := Finset.card_eq_two.mp hS_card2
  have hSeq : S = {u, v} := by
    ext w
    rw [← Set.mem_toFinset, hSfin]
    simp
  rw [hSeq] at hdisc
  unfold SimpleGraph.Preconnected at hdisc
  push Not at hdisc
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hnr⟩ := hdisc
  let C : Set V := {w | ∃ hw : w ∉ ({u, v} : Set V),
    (G.induce ({u, v} : Set V)ᶜ).Reachable ⟨a₀, ha₀⟩ ⟨w, hw⟩}
  let D : Set V := ({u, v} : Set V)ᶜ \ C
  have ha₀C : a₀ ∈ C := ⟨ha₀, .refl _⟩
  have hb₀D : b₀ ∈ D := ⟨hb₀, fun ⟨_, hr⟩ ↦ hnr hr⟩
  have hC_sub : C ⊆ ({u, v} : Set V)ᶜ := fun _ ⟨hw, _⟩ ↦ hw
  have hD_sub : D ⊆ ({u, v} : Set V)ᶜ := fun _ ⟨hw, _⟩ ↦ hw
  have hC_closed : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ u → b ≠ v → b ∈ C := by
    rintro a ⟨ha, hreach⟩ b hadj hbu hbv
    have hb : b ∉ ({u, v} : Set V) := by simp [hbu, hbv]
    exact ⟨hb, hreach.trans (Adj.reachable (show (G.induce ({u, v} : Set V)ᶜ).Adj
      ⟨a, ha⟩ ⟨b, hb⟩ from hadj))⟩
  have hD_closed : ∀ a ∈ D, ∀ b : V, G.Adj a b → b ≠ u → b ≠ v → b ∈ D := by
    rintro a ⟨ha, haC⟩ b hadj hbu hbv
    have hb : b ∉ ({u, v} : Set V) := by simp [hbu, hbv]
    refine ⟨hb, fun hbC ↦ haC (hC_closed b hbC a hadj.symm ?_ ?_)⟩
    · exact fun h ↦ ha (Or.inl h)
    · exact fun h ↦ ha (Or.inr h)
  have hb₀_notUC : b₀ ∉ ({u, v} : Set V) ∪ C := fun h ↦ h.elim hb₀ hb₀D.2
  have ha₀_notUD : a₀ ∉ ({u, v} : Set V) ∪ D := fun h ↦ h.elim ha₀ (fun hd ↦ hd.2 ha₀C)
  let U₁ : Set V := {u, v} ∪ C
  let U₂ : Set V := {u, v} ∪ D
  let u₁ : U₁ := ⟨u, Or.inl (Or.inl rfl)⟩
  let v₁ : U₁ := ⟨v, Or.inl (Or.inr rfl)⟩
  let u₂ : U₂ := ⟨u, Or.inl (Or.inl rfl)⟩
  let v₂ : U₂ := ⟨v, Or.inl (Or.inr rfl)⟩
  let G₁ : SimpleGraph U₁ := G.induce U₁ ⊔ SimpleGraph.fromEdgeSet {s(u₁, v₁)}
  let G₂ : SimpleGraph U₂ := G.induce U₂ ⊔ SimpleGraph.fromEdgeSet {s(u₂, v₂)}
  obtain ⟨hcard₁, hadj₁, hmin₁, h2₁⟩ :=
    side_props_of_twoCut h2 huv ⟨a₀, ha₀C⟩ hC_sub hC_closed hb₀_notUC
  obtain ⟨hcard₂, hadj₂, hmin₂, h2₂⟩ :=
    side_props_of_twoCut h2 huv ⟨b₀, hb₀D⟩ hD_sub hD_closed ha₀_notUD
  refine ⟨U₁, U₂, G₁, G₂, u₁, v₁, u₂, v₂, decide (G.Adj u v),
    hcard₁, hcard₂, h2₁, h2₂, hmin₁, hmin₂, hadj₁, hadj₂, ⟨?_⟩⟩
  have hpart : ∀ w : V, w ∉ U₁ → w ∈ D := fun w hw ↦
    ⟨fun h ↦ hw (Or.inl h), fun h ↦ hw (Or.inr h)⟩
  have hD_notU₁ : ∀ w ∈ D, w ∉ U₁ := fun w hw hU ↦ hU.elim hw.1 hw.2
  have hCD_no_adj : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b := fun a ha b hb hadj ↦
    hb.2 (hC_closed a ha b hadj (fun h ↦ hb.1 (Or.inl h)) (fun h ↦ hb.1 (Or.inr h)))
  have hw_in_D : ∀ w : {z : U₂ // z ≠ u₂ ∧ z ≠ v₂}, w.val.val ∈ D := fun w ↦ by
    rcases w.val.property with huv' | hD'
    · rcases huv' with hu' | hv'
      · exact (w.property.1 (Subtype.ext hu')).elim
      · exact (w.property.2 (Subtype.ext hv')).elim
    · exact hD'
  refine
    { toFun := fun
        | Sum.inl x => x.val
        | Sum.inr w => w.val.val
      invFun := fun w ↦
        if hw : w ∈ U₁ then Sum.inl ⟨w, hw⟩
        else
          have hD := hpart w hw
          Sum.inr ⟨⟨w, Or.inr hD⟩,
            fun h ↦ hD.1 (Or.inl (congrArg Subtype.val h)),
            fun h ↦ hD.1 (Or.inr (congrArg Subtype.val h))⟩
      left_inv := fun z ↦ by
        rcases z with x | w
        · simp [x.property]
        · have hnot : w.val.val ∉ U₁ := hD_notU₁ w.val.val (hw_in_D w)
          simp [hnot]
      right_inv := fun w ↦ by
        by_cases hw : w ∈ U₁ <;> simp [hw]
      map_rel_iff' := by
        intro a b
        rcases a with x | w₁ <;> rcases b with y | w₂
        · change G.Adj x.val y.val ↔
            G₁.Adj x y ∧ (decide (G.Adj u v) = true ∨ s(x, y) ≠ s(u₁, v₁))
          constructor
          · intro hadj
            refine ⟨Or.inl hadj, ?_⟩
            by_cases hpair : s(x, y) = s(u₁, v₁)
            · left
              rw [decide_eq_true_iff]
              rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj
              · exact hadj.symm
            · exact Or.inr hpair
          · rintro ⟨hG₁, hkeep⟩
            rcases hG₁ with hadj | ⟨hpair, _⟩
            · exact hadj
            · have huv_adj : G.Adj u v :=
                decide_eq_true_iff.mp (hkeep.resolve_right (not_not.mpr hpair))
              rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv_adj
              · exact huv_adj.symm
        · change G.Adj x.val w₂.val.val ↔
            (x = u₁ ∧ G₂.Adj u₂ w₂.val) ∨ (x = v₁ ∧ G₂.Adj v₂ w₂.val)
          have hw₂D : w₂.val.val ∈ D := hw_in_D w₂
          have hG₂_u : G₂.Adj u₂ w₂.val ↔ G.Adj u w₂.val.val := by
            constructor
            · rintro (h | ⟨hpair, _⟩)
              · exact h
              · rcases Sym2.eq_iff.mp hpair with ⟨_, h⟩ | ⟨h, _⟩
                · exact (w₂.property.2 h).elim
                · exact (huv (congrArg Subtype.val h)).elim
            · exact Or.inl
          have hG₂_v : G₂.Adj v₂ w₂.val ↔ G.Adj v w₂.val.val := by
            constructor
            · rintro (h | ⟨hpair, _⟩)
              · exact h
              · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨_, h⟩
                · exact (huv (congrArg Subtype.val h).symm).elim
                · exact (w₂.property.1 h).elim
            · exact Or.inl
          rw [hG₂_u, hG₂_v]
          constructor
          · intro hadj
            rcases x.property with hxuv | hxC
            · rcases hxuv with hxu | hxv
              · exact Or.inl ⟨Subtype.ext hxu, hxu ▸ hadj⟩
              · exact Or.inr ⟨Subtype.ext hxv, hxv ▸ hadj⟩
            · exact (hCD_no_adj x.val hxC w₂.val.val hw₂D hadj).elim
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
        · change G.Adj w₁.val.val y.val ↔
            (y = u₁ ∧ G₂.Adj w₁.val u₂) ∨ (y = v₁ ∧ G₂.Adj w₁.val v₂)
          have hw₁D : w₁.val.val ∈ D := hw_in_D w₁
          have hG₂_u : G₂.Adj w₁.val u₂ ↔ G.Adj w₁.val.val u := by
            constructor
            · rintro (h | ⟨hpair, _⟩)
              · exact h
              · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h, _⟩
                · exact (w₁.property.1 h).elim
                · exact (w₁.property.2 h).elim
            · exact Or.inl
          have hG₂_v : G₂.Adj w₁.val v₂ ↔ G.Adj w₁.val.val v := by
            constructor
            · rintro (h | ⟨hpair, _⟩)
              · exact h
              · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h, _⟩
                · exact (w₁.property.1 h).elim
                · exact (w₁.property.2 h).elim
            · exact Or.inl
          rw [hG₂_u, hG₂_v]
          constructor
          · intro hadj
            rcases y.property with hyuv | hyC
            · rcases hyuv with hyu | hyv
              · exact Or.inl ⟨Subtype.ext hyu, hyu ▸ hadj⟩
              · exact Or.inr ⟨Subtype.ext hyv, hyv ▸ hadj⟩
            · exact (hCD_no_adj y.val hyC w₁.val.val hw₁D hadj.symm).elim
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
        · change G.Adj w₁.val.val w₂.val.val ↔ G₂.Adj w₁.val w₂.val
          constructor
          · exact Or.inl
          · rintro (h | ⟨hpair, _⟩)
            · exact h
            · rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h, _⟩
              · exact (w₁.property.1 h).elim
              · exact (w₁.property.2 h).elim }

end TwoCutDecomposition

/-! ### 3. Combinatorial Wagner Theorem for `2`-Connected Graphs -/

section CombinatorialWagner

private lemma eq_top_of_isVertexConnected_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card V = k + 1)
    (hconn : G.IsVertexConnected k) : G = ⊤ := by
  classical
  ext a b
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
  let S : Set V := ({a, b} : Set V)ᶜ
  have hS_card : S.encard < k := by
    have hfin : S.toFinset = (Finset.univ : Finset V) \ {a, b} := by
      ext x; simp [S]
    have hcard_fin : S.toFinset.card = k - 1 := by
      rw [hfin, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair hab]
      omega
    rw [Set.encard_eq_coe_toFinset_card, hcard_fin]
    exact_mod_cast (by omega : k - 1 < k)
  have hpc : (G.induce Sᶜ).Preconnected := (isVertexConnected_iff.mp hconn).2 hS_card
  have haS : a ∈ Sᶜ := by simp [S]
  have hbS : b ∈ Sᶜ := by simp [S]
  obtain ⟨p⟩ := hpc ⟨a, haS⟩ ⟨b, hbS⟩
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ w _ hadj _ =>
    have hw : w.val = a ∨ w.val = b := by
      have := w.property
      simp only [S, compl_compl, Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact this
    rcases hw with hwa | hwb
    · exact (hadj.ne (Subtype.ext hwa.symm)).elim
    · exact hwb ▸ hadj

private lemma three_le_card_neighborFinset_of_isVertexConnected_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3) (v : V) :
    3 ≤ (G.neighborFinset v).card := by
  classical
  by_contra hlt; push Not at hlt
  let S : Set V := (G.neighborFinset v : Set V)
  have hS_lt : S.encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  have hcard4 : 4 ≤ Fintype.card V := by
    have h := (isVertexConnected_iff.mp h3).1
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hex : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
    have hlt_univ : (insert v (G.neighborFinset v)).card < (Finset.univ : Finset V).card := by
      have h1 : (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
        Finset.card_insert_le _ _
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    exact ⟨w, fun h ↦ hw (Finset.mem_insert.mpr (Or.inl h)),
      fun h ↦ hw (Finset.mem_insert.mpr (Or.inr h))⟩
  obtain ⟨w, hwv, hwn⟩ := hex
  have hvS : v ∉ S := by simp [S]
  have hwS : w ∉ S := by simpa [S] using hwn
  obtain ⟨p⟩ := (isVertexConnected_iff.mp h3).2 hS_lt ⟨v, hvS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ z _ hadj _ =>
    exact z.property (by simpa [S] using hadj)

private lemma enumerateOutDarts {V' : Type*} [Finite V'] {G' : SimpleGraph V'}
    (P' : PlanarRotation G') (h3 : G'.IsVertexConnected 3) (v₀ : V') :
    ∃ (k : ℕ) (_ : 3 ≤ k) (d : Fin k → G'.Dart),
      (∀ i, (d i).fst = v₀) ∧ Function.Injective d ∧
      (∀ e : G'.Dart, e.fst = v₀ → ∃ i, d i = e) ∧
      (∀ i : Fin k, P'.rot (d i) = d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  classical
  cases nonempty_fintype V'
  have hdeg : 3 ≤ (G'.neighborFinset v₀).card :=
    three_le_card_neighborFinset_of_isVertexConnected_three h3 v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G'.neighborFinset v₀).card)
  let d₀ : G'.Dart := ⟨(v₀, w₀), (G'.mem_neighborFinset v₀ w₀).mp hw₀⟩
  set k : ℕ := Function.minimalPeriod P'.rot d₀
  have hk0 : 0 < k :=
    Function.minimalPeriod_pos_of_mem_periodicPts (P'.rot.injective.mem_periodicPts d₀)
  let d : Fin k → G'.Dart := fun i ↦ (P'.rot ^ i.val) d₀
  have hd_fst : ∀ i : Fin k, (d i).fst = v₀ := fun i ↦ by
    have h := P'.fst_rot_zpow (i.val : ℤ) d₀
    rw [zpow_natCast] at h
    exact h
  have hd_inj : Function.Injective d := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      omega
    have haux : ∀ a b : Fin k, a.val < b.val → d a = d b → False := by
      intro a b hab heq
      have hfix : (P'.rot ^ (b.val - a.val)) d₀ = d₀ := by
        apply (P'.rot ^ a.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
        exact heq.symm
      have hper : Function.IsPeriodicPt P'.rot (b.val - a.val) d₀ := by
        simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using hfix
      have hle := Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hper)
      omega
    rcases hlt_or with h | h
    · exact haux i j h hij
    · exact haux j i h hij.symm
  have hd_surj : ∀ e : G'.Dart, e.fst = v₀ → ∃ i : Fin k, d i = e := by
    intro e he
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (P'.sameCycle_of_fst_eq d₀ e he.symm)
    refine ⟨⟨n % k, Nat.mod_lt n hk0⟩, ?_⟩
    dsimp only [d]
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P'.rot) (x := d₀) (n := n)
    simpa only [k, Perm.coe_pow] using hmod.trans hn
  have hd_step : ∀ i : Fin k, P'.rot (d i) = d ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩ := fun i ↦ by
    dsimp only [d]
    rw [← Perm.mul_apply, ← pow_succ']
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P'.rot) (x := d₀) (n := i.val + 1)
    simpa only [k, Perm.coe_pow] using hmod.symm
  have hk3 : 3 ≤ k := by
    have hsub : G'.neighborFinset v₀ ⊆ Finset.univ.image (fun i : Fin k ↦ (d i).snd) := by
      intro u hu
      obtain ⟨i, hi⟩ := hd_surj ⟨(v₀, u), (G'.mem_neighborFinset v₀ u).mp hu⟩ rfl
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
        congrArg (fun z : G'.Dart ↦ z.snd) hi⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  exact ⟨k, hk3, d, hd_fst, hd_inj, hd_surj, hd_step⟩

private lemma hasPlanarRotation_aux.{u} (n : ℕ) :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsWagnerPlanar → G.IsVertexConnected 2 →
      Nonempty (PlanarRotation G) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hW h2
    classical
    cases nonempty_fintype V
    have hcard_fin : Fintype.card V = n := by rw [← Nat.card_eq_fintype_card]; exact hcard
    have hn3 : 3 ≤ n := by
      have h := (isVertexConnected_iff.mp h2).1
      rw [ENat.card_eq_coe_natCard, hcard] at h
      exact_mod_cast h
    -- Base case `n = 3`: `G ≃g K_3`.
    by_cases hn_eq3 : n = 3
    · have htop : G = ⊤ := eq_top_of_isVertexConnected_card_sub_one (by omega)
        (by omega : Fintype.card V = 2 + 1) h2
      let eV : Fin 3 ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = 3)).symm
      let eG : (⊤ : SimpleGraph (Fin 3)) ≃g G :=
        { toEquiv := eV
          map_rel_iff' := by intro a b; rw [htop]; simp }
      exact ⟨PlanarRotation.ofCompleteGraphFin3.ofIso eG⟩
    -- Non-`3`-connected case (`n ≥ 4`): decompose along a `2`-cut and splice.
    by_cases h3 : G.IsVertexConnected 3
    · -- Base case `n = 4` and `3`-connected: `G ≃g K_4`.
      by_cases hn_eq4 : n = 4
      · have htop : G = ⊤ := eq_top_of_isVertexConnected_card_sub_one (by omega)
          (by omega : Fintype.card V = 3 + 1) h3
        let eV : Fin 4 ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = 4)).symm
        let eG : (⊤ : SimpleGraph (Fin 4)) ≃g G :=
          { toEquiv := eV
            map_rel_iff' := by intro a b; rw [htop]; simp }
        exact ⟨PlanarRotation.ofCompleteGraphFin4.ofIso eG⟩
      -- Inductive `3`-connected case (`n ≥ 5`): Tutte contraction + neighbor cycle + trichotomy.
      obtain ⟨x, y, hxy, hG'3⟩ :=
        exists_adj_isVertexConnected_three_contractEdge h3 (by omega)
      set π : V → Quotient (edgeSetoid s(x, y)) := contractProj s(x, y)
      set G' : SimpleGraph (Quotient (edgeSetoid s(x, y))) := G.contractEdge s(x, y)
      set v₀ : Quotient (edgeSetoid s(x, y)) := π x
      have hcardG' : Nat.card (Quotient (edgeSetoid s(x, y))) < n := by
        have h := hxy.natCard_quotient_edgeSetoid_add_one; omega
      have hG'2 : G'.IsVertexConnected 2 := hG'3.anti (by norm_num)
      have hWG' : G'.IsWagnerPlanar := hW.of_isMinor hxy.isMinor_contractEdge
      obtain ⟨P'⟩ := ih _ hcardG' rfl hWG' hG'2
      -- Lifting vertices of `G' - v₀` uniquely back to `V \ {x, y}`.
      have hπ_xy : ∀ z : V, π z = v₀ ↔ z = x ∨ z = y := fun z ↦ by
        simp only [π, v₀, contractProj_eq_iff, Sym2.eq_iff]
        constructor
        · rintro (rfl | ⟨rfl, _⟩ | ⟨rfl,
          _⟩) <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl) <;> simp
      have hπ_inj_out : ∀ {a b : V}, a ≠ x → a ≠ y → π b = π a → b = a := by
        intro a b hax hay heq
        rw [contractProj_eq_iff, Sym2.eq_iff] at heq
        rcases heq with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · exact (hay rfl).elim
        · exact (hax rfl).elim
      let liftV : Quotient (edgeSetoid s(x, y)) → V := fun q ↦ (Quotient.exists_rep q).choose
      have hπ_lift : ∀ q, π (liftV q) = q := fun q ↦ (Quotient.exists_rep q).choose_spec
      have hlift_ne : ∀ {q}, q ≠ v₀ → liftV q ≠ x ∧ liftV q ≠ y := fun hq ↦
        ⟨fun h ↦ hq ((hπ_lift _).symm.trans (congrArg π h)),
         fun h ↦ hq ((hπ_lift _).symm.trans ((congrArg π h).trans ((hπ_xy y).mpr (Or.inr rfl))))⟩
      have hlift_inj : Function.Injective liftV := fun q₁ q₂ h ↦
        (hπ_lift q₁).symm.trans ((congrArg π h).trans (hπ_lift q₂))
      have hlift_π : ∀ {z : V}, z ≠ x → z ≠ y → liftV (π z) = z := fun {z} hzx hzy ↦
        hπ_inj_out hzx hzy (hπ_lift (π z))
      have hlift_adj_iff : ∀ {q₁ q₂}, q₁ ≠ v₀ → q₂ ≠ v₀ →
          (G'.Adj q₁ q₂ ↔ G.Adj (liftV q₁) (liftV q₂)) := by
        intro q₁ q₂ h1 h2'
        obtain ⟨h1x, h1y⟩ := hlift_ne h1
        obtain ⟨h2x, h2y⟩ := hlift_ne h2'
        constructor
        · intro hadj
          obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
          have ha' : a = liftV q₁ := hπ_inj_out h1x h1y (ha.trans (hπ_lift q₁).symm)
          have hb' : b = liftV q₂ := hπ_inj_out h2x h2y (hb.trans (hπ_lift q₂).symm)
          exact ha' ▸ hb' ▸ hab
        · intro hadj
          refine contractEdge_adj_iff.mpr ⟨fun h ↦ hadj.ne (congrArg liftV h),
            liftV q₁, liftV q₂, hadj, hπ_lift q₁, hπ_lift q₂⟩
      have hlift_adj_v₀_iff : ∀ {q}, q ≠ v₀ →
          (G'.Adj v₀ q ↔ G.Adj x (liftV q) ∨ G.Adj y (liftV q)) := by
        intro q hq
        obtain ⟨hqx, hqy⟩ := hlift_ne hq
        constructor
        · intro hadj
          obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
          have hb' : b = liftV q := hπ_inj_out hqx hqy (hb.trans (hπ_lift q).symm)
          rcases (hπ_xy a).mp ha with rfl | rfl
          · exact Or.inl (hb' ▸ hab)
          · exact Or.inr (hb' ▸ hab)
        · rintro (h | h)
          · exact contractEdge_adj_iff.mpr ⟨hq.symm, x, liftV q, h, rfl, hπ_lift q⟩
          · exact contractEdge_adj_iff.mpr
              ⟨hq.symm, y, liftV q, h, (hπ_xy y).mpr (Or.inr rfl), hπ_lift q⟩
      -- Enumerate outgoing darts of `v₀` in `P'.rot` order.
      obtain ⟨k, hk3, d, hd_fst, hd_inj, hd_surj, hd_step⟩ := enumerateOutDarts P' hG'3 v₀
      have hk0 : 0 < k := by omega
      have hsnd_ne : ∀ i : Fin k, (d i).snd ≠ v₀ := fun i h ↦
        (d i).adj.ne ((hd_fst i).trans h.symm)
      let w : Fin k → V := fun i ↦ liftV (d i).snd
      have hw_adj_v₀ : ∀ i : Fin k, G.Adj x (w i) ∨ G.Adj y (w i) := fun i ↦
        (hlift_adj_v₀_iff (hsnd_ne i)).mp ((hd_fst i) ▸ (d i).adj)
      have hw_surj : ∀ z : V, z ≠ x → z ≠ y → (G.Adj x z ∨ G.Adj y z) → ∃ i : Fin k, w i = z := by
        intro z hzx hzy hadj
        have hπne : π z ≠ v₀ := fun h ↦ ((hπ_xy z).mp h).elim hzx hzy
        have hG'adj : G'.Adj v₀ (π z) :=
          (hlift_adj_v₀_iff hπne).mpr (by rw [hlift_π hzx hzy]; exact hadj)
        obtain ⟨i, hi⟩ := hd_surj ⟨(v₀, π z), hG'adj⟩ rfl
        refine ⟨i, ?_⟩
        dsimp only [w]
        rw [congrArg (fun e : G'.Dart ↦ e.snd) hi]
        exact hlift_π hzx hzy
      -- Partition `Fin k` into `A` (neighbors of `x`) and `B` (neighbors of `y`).
      let A : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ G.Adj x (w i)
      let B : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ G.Adj y (w i)
      have hcov : ∀ i : Fin k, i ∈ A ∨ i ∈ B := fun i ↦ by
        simpa [A, B] using hw_adj_v₀ i
      have hA_card : 2 ≤ A.card := by
        have hdegx := three_le_card_neighborFinset_of_isVertexConnected_three h3 x
        have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
        have herase : 2 ≤ ((G.neighborFinset x).erase y).card := by
          rw [Finset.card_erase_of_mem hy_mem]; omega
        have hsub : (G.neighborFinset x).erase y ⊆ A.image w := by
          intro z hz
          have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
          have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (Finset.mem_erase.mp hz).2
          obtain ⟨i, hi⟩ := hw_surj z hxz.ne.symm hzy (Or.inl hxz)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hxz⟩, hi⟩
        exact herase.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
      have hB_card : 2 ≤ B.card := by
        have hdegy := three_le_card_neighborFinset_of_isVertexConnected_three h3 y
        have hx_mem : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
        have herase : 2 ≤ ((G.neighborFinset y).erase x).card := by
          rw [Finset.card_erase_of_mem hx_mem]; omega
        have hsub : (G.neighborFinset y).erase x ⊆ B.image w := by
          intro z hz
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_erase.mp hz).2
          obtain ⟨i, hi⟩ := hw_surj z hzx hyz.ne.symm (Or.inr hyz)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hyz⟩, hi⟩
        exact herase.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
      -- Obtain the neighbor cycle around `v₀` in `G' - v₀`, lifted to `G - {x, y}`.
      obtain ⟨m, hm, cyc', idx, hcyc'_inj, hcyc'_ne, hcyc'_adj, hidx_mono, hidx_eq⟩ :=
        P'.deleteVertexCycle hG'3 (by omega : 2 ≤ k) d hd_fst hd_inj hd_surj hd_step
      let cyc : Fin m → V := fun t ↦ liftV (cyc' t)
      have hcyc_inj : Function.Injective cyc := hlift_inj.comp hcyc'_inj
      have hcyc_nx : ∀ t : Fin m, cyc t ≠ x := fun t ↦ (hlift_ne (hcyc'_ne t)).1
      have hcyc_ny : ∀ t : Fin m, cyc t ≠ y := fun t ↦ (hlift_ne (hcyc'_ne t)).2
      have hcyc_adj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) :=
        fun t ↦ (hlift_adj_iff (hcyc'_ne t) (hcyc'_ne _)).mp (hcyc'_adj t)
      have hcyc_idx : ∀ i : Fin k, cyc (idx i) = w i := fun i ↦ congrArg liftV (hidx_eq i)
      -- Apply the cyclic-order trichotomy to `(A, B)` on `Fin k`.
      rcases cyclicOrder_trichotomy hk3 A B hcov hA_card hB_card with
        h3common | halt | hsplit
      · -- Case A: `|A ∩ B| ≥ 3` yields a `K_5` minor in `G`.
        have hne0 : (A ∩ B).Nonempty := Finset.card_pos.mp (by omega)
        let i₀ := (A ∩ B).min' hne0
        have hi₀ : i₀ ∈ A ∩ B := Finset.min'_mem _ hne0
        have hne1 : ((A ∩ B).erase i₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi₀]; omega
        let i₁ := ((A ∩ B).erase i₀).min' hne1
        have hi₁_er : i₁ ∈ (A ∩ B).erase i₀ := Finset.min'_mem _ hne1
        have hi₁ : i₁ ∈ A ∩ B := (Finset.mem_erase.mp hi₁_er).2
        have h01 : i₀.val < i₁.val := lt_of_le_of_ne (Finset.min'_le _ i₁ hi₁)
          (fun h ↦ (Finset.mem_erase.mp hi₁_er).1 (Fin.ext h.symm))
        have hne2 : (((A ∩ B).erase i₀).erase i₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi₁_er, Finset.card_erase_of_mem hi₀]
          omega
        obtain ⟨i₂, hi₂_er⟩ := hne2
        have hi₂_er1 : i₂ ∈ (A ∩ B).erase i₀ := (Finset.mem_erase.mp hi₂_er).2
        have hi₂ : i₂ ∈ A ∩ B := (Finset.mem_erase.mp hi₂_er1).2
        have h12 : i₁.val < i₂.val := lt_of_le_of_ne (Finset.min'_le _ i₂ hi₂_er1)
          (fun h ↦ (Finset.mem_erase.mp hi₂_er).1 (Fin.ext h.symm))
        have hAB_adj : ∀ i ∈ A ∩ B, G.Adj x (cyc (idx i)) ∧ G.Adj y (cyc (idx i)) := fun i hi ↦ by
          rw [hcyc_idx i]
          exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2,
            (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2⟩
        exact (hW.not_isMinor_completeGraph_fin5
          (isMinor_completeGraph_fin5_of_three_common hxy hm hcyc_inj hcyc_nx hcyc_ny hcyc_adj
            (hidx_mono h01) (hidx_mono h12)
            (hAB_adj i₀ hi₀).1 (hAB_adj i₁ hi₁).1 (hAB_adj i₂ hi₂).1
            (hAB_adj i₀ hi₀).2 (hAB_adj i₁ hi₁).2 (hAB_adj i₂ hi₂).2)).elim
      · -- Case B: alternating quadruple yields a `K_{3,3}` minor in `G`.
        obtain ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hAB⟩ := halt
        have hA_adj : ∀ i ∈ A, G.Adj x (cyc (idx i)) := fun i hi ↦ by
          rw [hcyc_idx i]; exact (Finset.mem_filter.mp hi).2
        have hB_adj : ∀ i ∈ B, G.Adj y (cyc (idx i)) := fun i hi ↦ by
          rw [hcyc_idx i]; exact (Finset.mem_filter.mp hi).2
        rcases hAB with ⟨h0, h1, h2', h3'⟩ | ⟨h0, h1, h2', h3'⟩
        · exact (hW.not_isMinor_completeBipartiteGraph_fin3
            (isMinor_completeBipartiteGraph_fin3_of_altQuad hxy hm hcyc_inj hcyc_nx hcyc_ny
              hcyc_adj (hidx_mono h01) (hidx_mono h12) (hidx_mono h23)
              (hA_adj i₀ h0) (hB_adj i₁ h1) (hA_adj i₂ h2') (hB_adj i₃ h3'))).elim
        · exact (hW.not_isMinor_completeBipartiteGraph_fin3
            (isMinor_completeBipartiteGraph_fin3_of_altQuad hxy.symm hm hcyc_inj hcyc_ny hcyc_nx
              hcyc_adj (hidx_mono h01) (hidx_mono h12) (hidx_mono h23)
              (hB_adj i₀ h0) (hA_adj i₁ h1) (hB_adj i₂ h2') (hA_adj i₃ h3'))).elim
      · -- Case C: cyclic interval split yields a `PlanarRotation` on `G` via `exists_splitVertex`.
        obtain ⟨s, p, hp1, hpk, swapAB, addY0, addXp, hA₁_iff, hB₁_iff⟩ := hsplit
        let rot : Fin k → Fin k := fun i ↦ ⟨(i.val + s) % k, Nat.mod_lt _ hk0⟩
        have hrot_inj : Function.Injective rot := by
          intro i j hij
          have hmod : (i.val + s) % k = (j.val + s) % k := congrArg Fin.val hij
          have h1 : (i.val + s + (k - s % k)) % k = i.val := by
            rw [Nat.add_mod (i.val +
                s), Nat.add_mod i.val s, Nat.mod_eq_of_lt i.isLt, ← Nat.add_mod,
              add_assoc, Nat.add_sub_of_le (Nat.mod_lt s hk0).le, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.isLt]
          have h2' : (j.val + s + (k - s % k)) % k = j.val := by
            rw [Nat.add_mod (j.val +
                s), Nat.add_mod j.val s, Nat.mod_eq_of_lt j.isLt, ← Nat.add_mod,
              add_assoc, Nat.add_sub_of_le (Nat.mod_lt s hk0).le, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.isLt]
          have heq : (i.val + s + (k - s % k)) % k = (j.val + s + (k - s % k)) % k := by
            rw [Nat.add_mod (i.val + s), hmod, ← Nat.add_mod]
          exact Fin.ext (h1.symm.trans (heq.trans h2'))
        have hrot_surj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrot_inj
        let d' : Fin k → G'.Dart := fun i ↦ d (rot i)
        have hd'_fst : ∀ i : Fin k, (d' i).fst = v₀ := fun i ↦ hd_fst (rot i)
        have hd'_inj : Function.Injective d' := hd_inj.comp hrot_inj
        have hd'_surj : ∀ e : G'.Dart, e.fst = v₀ → ∃ i : Fin k, d' i = e := fun e he ↦ by
          obtain ⟨j, rfl⟩ := hd_surj e he
          obtain ⟨i, rfl⟩ := hrot_surj j
          exact ⟨i, rfl⟩
        have hd'_step : ∀ i : Fin k,
            P'.rot (d' i) = d' ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩ := fun i ↦ by
          dsimp only [d']
          rw [hd_step (rot i)]
          congr 1
          apply Fin.ext
          dsimp only [rot]
          rw [Nat.add_mod ((i.val + s) % k), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((i.val + 1) % k), Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        obtain ⟨P_split⟩ := P'.exists_splitVertex hG'2 (by omega : 2 ≤ k) d'
          hd'_fst hd'_inj hd'_surj hd'_step hp1 hpk addY0 addXp
        set S₀' : Set (Quotient (edgeSetoid s(x, y))) :=
          {q | ∃ i : Fin k, i.val < p ∧ (d' i).snd = q} ∪
            if addXp then {(d' ⟨p, hpk⟩).snd} else ∅
        set S₁' : Set (Quotient (edgeSetoid s(x, y))) :=
          {q | ∃ i : Fin k, p ≤ i.val ∧ (d' i).snd = q} ∪
            if addY0 then {(d' ⟨0, hk0⟩).snd} else ∅
        let x₁ : V := if swapAB then y else x
        let y₁ : V := if swapAB then x else y
        have hx₁y₁_adj : G.Adj x₁ y₁ := by cases swapAB <;> [exact hxy; exact hxy.symm]
        have hS₀'_iff : ∀ {q : Quotient (edgeSetoid s(x, y))}, q ≠ v₀ →
            (q ∈ S₀' ↔ G.Adj (liftV q) x₁) := by
          intro q hq
          have hs0 : q ∈ S₀' ↔ ∃ i : Fin k, (i.val < p ∨ (addXp = true ∧ i.val = p)) ∧
              (d' i).snd = q := by
            cases addXp
            · simp [S₀']
            · simp only [S₀', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff, true_and]
              constructor
              · rintro (⟨i, hip, rfl⟩ | rfl)
                · exact ⟨i, Or.inl hip, rfl⟩
                · exact ⟨⟨p, hpk⟩, Or.inr rfl, rfl⟩
              · rintro ⟨i, hip | hip, rfl⟩
                · exact Or.inl ⟨i, hip, rfl⟩
                · exact Or.inr (congrArg (fun j : Fin k ↦ (d' j).snd) (Fin.ext hip))
          rw [hs0]
          have hmemA₁ : ∀ i : Fin k, rot i ∈ (if swapAB then B else A) ↔ G.Adj x₁ (w (rot i)) := by
            intro i; cases swapAB <;> simp [A, B, x₁]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have h := (hmemA₁ i).mp ((hA₁_iff i).mpr hi)
            exact h.symm
          · intro hadj
            obtain ⟨hqx, hqy⟩ := hlift_ne hq
            have hor : G.Adj x (liftV q) ∨ G.Adj y (liftV q) := by
              cases swapAB
              · exact Or.inl hadj.symm
              · exact Or.inr hadj.symm
            obtain ⟨j, hj⟩ := hw_surj (liftV q) hqx hqy hor
            obtain ⟨i, rfl⟩ := hrot_surj j
            have hA1 : rot i ∈ (if swapAB then B else A) :=
              (hmemA₁ i).mpr (hj ▸ hadj.symm)
            refine ⟨i, (hA₁_iff i).mp hA1, hlift_inj ?_⟩
            exact hj
        have hS₁'_iff : ∀ {q : Quotient (edgeSetoid s(x, y))}, q ≠ v₀ →
            (q ∈ S₁' ↔ G.Adj (liftV q) y₁) := by
          intro q hq
          have hs1 : q ∈ S₁' ↔ ∃ i : Fin k, (p ≤ i.val ∨ (addY0 = true ∧ i.val = 0)) ∧
              (d' i).snd = q := by
            cases addY0
            · simp [S₁']
            · simp only [S₁', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff, true_and]
              constructor
              · rintro (⟨i, hip, rfl⟩ | rfl)
                · exact ⟨i, Or.inl hip, rfl⟩
                · exact ⟨⟨0, hk0⟩, Or.inr rfl, rfl⟩
              · rintro ⟨i, hip | hip, rfl⟩
                · exact Or.inl ⟨i, hip, rfl⟩
                · exact Or.inr (congrArg (fun j : Fin k ↦ (d' j).snd) (Fin.ext hip))
          rw [hs1]
          have hmemB₁ : ∀ i : Fin k, rot i ∈ (if swapAB then A else B) ↔ G.Adj y₁ (w (rot i)) := by
            intro i; cases swapAB <;> simp [A, B, y₁]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have h := (hmemB₁ i).mp ((hB₁_iff i).mpr hi)
            exact h.symm
          · intro hadj
            obtain ⟨hqx, hqy⟩ := hlift_ne hq
            have hor : G.Adj x (liftV q) ∨ G.Adj y (liftV q) := by
              cases swapAB
              · exact Or.inr hadj.symm
              · exact Or.inl hadj.symm
            obtain ⟨j, hj⟩ := hw_surj (liftV q) hqx hqy hor
            obtain ⟨i, rfl⟩ := hrot_surj j
            have hB1 : rot i ∈ (if swapAB then A else B) :=
              (hmemB₁ i).mpr (hj ▸ hadj.symm)
            refine ⟨i, (hB₁_iff i).mp hB1, hlift_inj ?_⟩
            exact hj
        let eSplit : splitVertexGraph G' v₀ S₀' S₁' ≃g G :=
          { toFun := fun
              | Sum.inl z => liftV z.val
              | Sum.inr false => x₁
              | Sum.inr true => y₁
            invFun := fun v ↦
              if hv1 : v = x₁ then Sum.inr false
              else if hv2 : v = y₁ then Sum.inr true
              else Sum.inl ⟨π v, fun h ↦ by
                cases swapAB <;>
                  (rcases (hπ_xy v).mp h with rfl | rfl <;> simp [x₁, y₁] at hv1 hv2)⟩
            left_inv := fun a ↦ by
              rcases a with z | (_ | _)
              · obtain ⟨hzx, hzy⟩ := hlift_ne z.property
                have h1 : liftV z.val ≠ x₁ := by cases swapAB <;> simpa [x₁]
                have h2' : liftV z.val ≠ y₁ := by cases swapAB <;> simpa [y₁]
                simp [h1, h2', hπ_lift]
              · simp
              · simp [hx₁y₁_adj.ne.symm]
            right_inv := fun v ↦ by
              by_cases h1 : v = x₁
              · simp [h1]
              · by_cases h2' : v = y₁
                · simp [h2', hx₁y₁_adj.ne.symm]
                · have hvx : v ≠ x := by cases swapAB <;> simpa [x₁, y₁] using (by assumption)
                  have hvy : v ≠ y := by cases swapAB <;> simpa [x₁, y₁] using (by assumption)
                  simp [h1, h2', hlift_π hvx hvy]
            map_rel_iff' := by
              intro a b
              rcases a with z₁ | (_ | _) <;> rcases b with z₂ | (_ | _)
              · exact (hlift_adj_iff z₁.property z₂.property).symm
              · exact (hS₀'_iff z₁.property).symm
              · exact (hS₁'_iff z₁.property).symm
              · exact (Iff.trans (hS₀'_iff z₂.property) (G.adj_comm _ _)).symm
              · exact ⟨fun h ↦ (G.loopless.irrefl x₁ h).elim, fun h ↦ (h rfl).elim⟩
              · exact ⟨fun _ ↦ Bool.false_ne_true, fun _ ↦ hx₁y₁_adj⟩
              · exact (Iff.trans (hS₁'_iff z₂.property) (G.adj_comm _ _)).symm
              · exact ⟨fun _ ↦ Bool.false_ne_true.symm, fun _ ↦ hx₁y₁_adj.symm⟩
              · exact ⟨fun h ↦ (G.loopless.irrefl y₁ h).elim, fun h ↦ (h rfl).elim⟩ }
        exact ⟨P_split.ofIso eSplit⟩
    · obtain ⟨U₁, U₂, G₁, G₂, u₁, v₁, u₂, v₂, keepEdge,
          hcard₁, hcard₂, h2₁, h2₂, hmin₁, hmin₂, hu₁v₁, hu₂v₂, ⟨e⟩⟩ :=
        twoCut_decomp h2 (by omega) h3
      obtain ⟨P₁⟩ := ih _ (hcard ▸ hcard₁) rfl (hW.of_isMinor hmin₁) h2₁
      obtain ⟨P₂⟩ := ih _ (hcard ▸ hcard₂) rfl (hW.of_isMinor hmin₂) h2₂
      obtain ⟨Ps⟩ := PlanarRotation.exists_splice P₁ P₂ h2₁ h2₂ hu₁v₁ hu₂v₂ keepEdge
      exact ⟨Ps.ofIso e⟩

/-- **Combinatorial Wagner Planarity Theorem**: every finite `2`-vertex-connected Wagner-planar
simple graph admits a genus-zero combinatorial rotation system (`SimpleGraph.PlanarRotation`). -/
theorem IsWagnerPlanar.hasPlanarRotation_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) (h2 : G.IsVertexConnected 2) :
    Nonempty (PlanarRotation G) :=
  hasPlanarRotation_aux (Nat.card V) rfl hW h2

end CombinatorialWagner

end SimpleGraph
