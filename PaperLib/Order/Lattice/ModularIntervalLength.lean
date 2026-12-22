module

public import Mathlib.RingTheory.Length

/-!
# Modular Lattice Interval Length, Jordan–Hölder Additivity, and Grassmann Modularity

This module develops the Jordan–Hölder interval length `Order.intervalLength` on modular lattices,
proves its diamond isomorphism invariance, composition series Krull dimension identity, interval
additivity, and the Grassmann height and module-length identities.

## Main declarations

- `ModularLattice.sup_eq_or_covBy_of_covBy`, `Set.Icc.instIsModularLattice`: upper-modular
  covering dichotomy and modularity of closed intervals.
- `ModularLattice.wellFoundedGT_of_compositionSeries`,
  `ModularLattice.wellFoundedLT_of_compositionSeries`,
  `ModularLattice.krullDim_compositionSeries`,
  `ModularLattice.exists_compositionSeries_of_krullDim_ne_top`: Jordan–Hölder chain conditions and
  Krull dimension of modular lattices with composition series.
- `Order.intervalLength`, `Order.intervalLength_inf_eq_intervalLength_sup`,
  `Order.intervalLength_eq_add`, `Order.height_sup_add_height_inf`,
  `Module.length_sup_add_length_inf`: interval length diamond invariance, interval additivity, and
  Grassmann modularity for lattice height and module length.
- `Order.intervalLength_fin_three`, `Order.intervalLength_submodule_fin_two_rat`,
  `Order.exists_nontrivial_modular_intervalLength`, `Module.length_sup_add_length_inf_fin_two_rat`:
  nontrivial concrete and non-vacuity witnesses on `Fin 3` and `Submodule ℚ (Fin 2 → ℚ)`.

## References

* Eimear Byrne, Andrew Fulcher, *The cyclic flats of $\mathcal{L}$-polymatroids*,
  arXiv:2312.05522 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ModularIntervalLength

namespace ModularLattice

/-- In an upper modular lattice, if $x \lessdot y$, then for every $z$, either
$x \sqcup z = y \sqcup z$ or $x \sqcup z \lessdot y \sqcup z$. -/
lemma sup_eq_or_covBy_of_covBy {α : Type*} [Lattice α] [IsUpperModularLattice α] {x y : α}
    (hxy : x ⋖ y) (z : α) : x ⊔ z = y ⊔ z ∨ x ⊔ z ⋖ y ⊔ z := by
  rcases hxy.eq_or_eq (le_inf hxy.le le_sup_left) (inf_le_left : y ⊓ (x ⊔ z) ≤ y) with h | h
  · have hcov : x ⊔ z ⋖ y ⊔ (x ⊔ z) := covBy_sup_of_inf_covBy_left (by rwa [h])
    exact Or.inr (by rwa [← sup_assoc, sup_eq_left.mpr hxy.le] at hcov)
  · exact Or.inl (le_antisymm (sup_le_sup_right hxy.le z) (sup_le (inf_eq_left.mp h) le_sup_right))

/-- Any bounded modular lattice admitting a composition series from $\bot$ to $\top$ satisfies the
ascending chain condition `WellFoundedGT`. -/
lemma wellFoundedGT_of_compositionSeries {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] (s : CompositionSeries α) (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    WellFoundedGT α := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  suffices ∀ (i : Fin (s.length + 1)) (c : ℕ →o α), (∀ k, c k ≤ s i) →
      ∃ n, ∀ m, n ≤ m → c n = c m by
    intro c
    exact this (Fin.last s.length) c (fun k ↦ by rw [← RelSeries.last, htop]; exact le_top)
  intro i
  induction i using Fin.induction with
  | zero =>
    intro c hc
    refine ⟨0, fun m _ ↦ ?_⟩
    have h0 : s 0 = ⊥ := hbot
    exact (le_bot_iff.mp (h0 ▸ hc 0)).trans (le_bot_iff.mp (h0 ▸ hc m)).symm
  | succ i ih =>
    intro c hc
    have hcov : s i.castSucc ⋖ s i.succ := s.step i
    obtain ⟨n₁, hn₁⟩ :=
      ih ⟨fun k ↦ c k ⊓ s i.castSucc, fun _ _ h ↦ inf_le_inf_right _ (c.monotone' h)⟩
        (fun k ↦ inf_le_right)
    have hn₂ : ∃ n₂, ∀ m, n₂ ≤ m → c n₂ ⊔ s i.castSucc = c m ⊔ s i.castSucc := by
      by_cases h : ∃ n₂, c n₂ ⊔ s i.castSucc = s i.succ
      · obtain ⟨n₂, hn₂⟩ := h
        refine ⟨n₂, fun m hm ↦ hn₂.trans ?_⟩
        exact (le_antisymm (sup_le (hc m) hcov.le)
          (hn₂ ▸ sup_le_sup_right (c.monotone hm) _)).symm
      · push Not at h
        refine ⟨0, fun m _ ↦ ?_⟩
        have h0 := (hcov.eq_or_eq le_sup_right (sup_le (hc 0) hcov.le)).resolve_right (h 0)
        have hm := (hcov.eq_or_eq le_sup_right (sup_le (hc m) hcov.le)).resolve_right (h m)
        exact h0.trans hm.symm
    obtain ⟨n₂, hn₂⟩ := hn₂
    refine ⟨max n₁ n₂,
      fun m hm ↦ eq_of_le_of_inf_le_of_sup_le (z := s i.castSucc) (c.monotone hm) ?_ ?_⟩
    · exact ((hn₁ _ (le_max_left _ _)).symm.trans (hn₁ m ((le_max_left _ _).trans hm))).ge
    · exact ((hn₂ _ (le_max_right _ _)).symm.trans
        (hn₂ m ((le_max_right _ _).trans hm))).symm.le

/-- Any bounded modular lattice admitting a composition series from $\bot$ to $\top$ satisfies the
descending chain condition `WellFoundedLT`. -/
lemma wellFoundedLT_of_compositionSeries {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] (s : CompositionSeries α) (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    WellFoundedLT α :=
  wellFoundedGT_of_compositionSeries (α := αᵒᵈ)
    (s.reverse.map ⟨OrderDual.toDual, fun h ↦ toDual_covBy_toDual_iff.mpr h⟩)
    (by simp [htop]) (by simp [hbot])

/-- For any composition series $s$ from $\bot$ to $\top$ in a bounded modular lattice $\alpha$, the
coerced length in `WithBot` $\mathbb{N}_\infty$ equals `Order.krullDim` of $\alpha$. -/
lemma krullDim_compositionSeries {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α]
    (s : CompositionSeries α) (h₁ : s.head = ⊥) (h₂ : s.last = ⊤) :
    (s.length : WithBot ℕ∞) = Order.krullDim α := by
  have : WellFoundedLT α := wellFoundedLT_of_compositionSeries s h₁ h₂
  have : WellFoundedGT α := wellFoundedGT_of_compositionSeries s h₁ h₂
  apply le_antisymm
  · exact Order.LTSeries.length_le_krullDim (s.map ⟨id, fun h ↦ h.lt⟩)
  · rw [Order.krullDim, iSup_le_iff]
    intro t
    refine WithBot.coe_le_coe.mpr ?_
    obtain ⟨t', i, _, ht₁, ht₂⟩ := t.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
    have he := (s.jordan_holder t' (h₁.trans ht₁.symm) (h₂.trans ht₂.symm)).choose
    have hle : t.length ≤ t'.length := by simpa using Fintype.card_le_of_embedding i
    have heq : t'.length = s.length := by simpa using Fintype.card_congr he.symm
    simpa using hle.trans heq.le

/-- Any bounded modular lattice of finite order Krull dimension (`Order.krullDim`) admits a
composition series (`CompositionSeries`) from $\bot$ to $\top$. -/
lemma exists_compositionSeries_of_krullDim_ne_top {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] (h : Order.krullDim α ≠ ⊤) :
    ∃ s : CompositionSeries α, s.head = ⊥ ∧ s.last = ⊤ := by
  have : FiniteDimensionalOrder α := by
    rwa [Ne, Order.krullDim_eq_top_iff, ← not_finiteDimensionalOrder_iff, not_not] at h
  let R : SetRel α α := {(x, y) : α × α | x < y}
  have : WellFoundedLT α := SetRel.IsWellFounded.of_finiteDimensional R
  have : WellFoundedGT α := SetRel.IsWellFounded.of_finiteDimensional R.inv
  obtain ⟨f, f0, n, hn⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT α
  exact ⟨⟨n, fun i ↦ f i, fun i ↦ hn.2 i i.isLt⟩, f0.eq_bot, hn.1.eq_top⟩

end ModularLattice

namespace Set.Icc

/- Global instance: `IsModularLattice` on `Set.Icc` is a `Prop`-valued mixin class on closed
intervals of a modular lattice and cannot create instance diamonds. -/
/-- Every closed interval $[a, b]$ (`Set.Icc`) in a modular lattice $\alpha$ is a modular
lattice. -/
instance instIsModularLattice {α : Type*} [Lattice α] [IsModularLattice α] {a b : α} :
    IsModularLattice (Set.Icc a b) where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    rw [← Subtype.coe_le_coe] at hxz ⊢
    exact sup_inf_le_assoc_of_le (y : α) hxz

end Set.Icc

namespace Order

/-- The Jordan–Hölder length (`Order.intervalLength`, valued in $\mathbb{N} \cup \{\infty\}$) of a
closed interval $[a, b]$ (`Set.Icc`) in a preordered type $\alpha$, defined via `Order.krullDim` and
`WithBot.unbotD` with value $0$ when $a \not\le b$. -/
noncomputable def intervalLength {α : Type*} [Preorder α] (a b : α) : ℕ∞ :=
  (Order.krullDim (Set.Icc a b)).unbotD 0

/-- Definitional formula for `Order.intervalLength` via `Order.krullDim` and `WithBot.unbotD`. -/
lemma intervalLength_def {α : Type*} [Preorder α] (a b : α) :
    Order.intervalLength a b = (Order.krullDim (Set.Icc a b)).unbotD 0 :=
  rfl

/-- For $a \le b$ in a preordered type $\alpha$, the coercion of `Order.intervalLength` at $(a, b)$
to `WithBot` $\mathbb{N}_\infty$ equals `Order.krullDim` of $[a, b]$. -/
lemma coe_intervalLength {α : Type*} [Preorder α] {a b : α} (h : a ≤ b) :
    (Order.intervalLength a b : WithBot ℕ∞) = Order.krullDim (Set.Icc a b) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr h⟩⟩
  have hne : Order.krullDim (Set.Icc a b) ≠ ⊥ := by simp [Order.krullDim_eq_bot_iff]
  cases hk : Order.krullDim (Set.Icc a b) with
  | bot => exact (hne hk).elim
  | coe n => simp [Order.intervalLength, hk]

/-- When $a \not\le b$ in a preordered type $\alpha$, the closed interval $[a, b]$ (`Set.Icc`) is
empty and its `Order.intervalLength` equals $0$. -/
lemma intervalLength_of_not_le {α : Type*} [Preorder α] {a b : α} (h : ¬ a ≤ b) :
    Order.intervalLength a b = 0 := by
  have h_empty : IsEmpty (Set.Icc a b) := ⟨fun x ↦ h (x.property.1.trans x.property.2)⟩
  rw [Order.intervalLength, Order.krullDim_eq_bot_iff.mpr h_empty]
  rfl

/-- Any degenerate interval $[a, a]$ in a partial order has `Order.intervalLength` equal to $0$. -/
@[simp, grind =]
lemma intervalLength_self {α : Type*} [PartialOrder α] (a : α) :
    Order.intervalLength a a = 0 := by
  have : Fact (a ≤ a) := ⟨le_rfl⟩
  apply WithBot.coe_injective
  rw [Order.coe_intervalLength le_rfl, WithBot.coe_zero, Order.krullDim_eq_zero_iff_of_orderTop]
  exact ⟨fun x y ↦
    Subtype.ext (le_antisymm (x.property.2.trans y.property.1) (y.property.2.trans x.property.1))⟩

/-- In a partial order with bottom $\bot$, `Order.intervalLength` from $\bot$ to $a$ equals
`Order.height` of $a$. -/
lemma intervalLength_bot_eq_height {α : Type*} [PartialOrder α] [OrderBot α] (a : α) :
    Order.intervalLength ⊥ a = Order.height a := by
  apply WithBot.coe_injective
  rw [Order.coe_intervalLength bot_le, Order.height_eq_krullDim_Iic]
  exact Order.krullDim_eq_of_orderIso
    { toFun x := ⟨x.val, x.property.2⟩
      invFun x := ⟨x.val, bot_le, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

/-- Diamond invariance of modular interval length: in any modular lattice $\alpha$, the intervals
$[a \sqcap b, a]$ and $[b, a \sqcup b]$ have the same Jordan–Hölder length
(`Order.intervalLength`). -/
theorem intervalLength_inf_eq_intervalLength_sup {α : Type*} [Lattice α] [IsModularLattice α]
    (a b : α) :
    Order.intervalLength (a ⊓ b) a = Order.intervalLength b (a ⊔ b) := by
  simp only [Order.intervalLength, Order.krullDim_eq_of_orderIso (infIccOrderIsoIccSup a b)]

/-- Canonical order embedding of $[a, b]$ into $[c, d]$ when $c \le a$ and $b \le d$. -/
def iccInclusionOrderEmbedding {α : Type*} [PartialOrder α] {a b c d : α} (hca : c ≤ a)
    (hbd : b ≤ d) : Set.Icc a b ↪o Set.Icc c d where
  toFun x := ⟨x.val, hca.trans x.property.1, x.property.2.trans hbd⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := Iff.rfl

/-- Coercion to the ambient partial order commutes with `Order.iccInclusionOrderEmbedding`. -/
@[simp, grind =]
lemma coe_iccInclusionOrderEmbedding {α : Type*} [PartialOrder α] {a b c d : α} (hca : c ≤ a)
    (hbd : b ≤ d) (x : Set.Icc a b) :
    (iccInclusionOrderEmbedding hca hbd x : α) = x :=
  rfl

/-- The canonical interval inclusion order embedding `Order.iccInclusionOrderEmbedding` preserves
covering relations (`CovBy`). -/
lemma iccInclusionOrderEmbedding_covBy {α : Type*} [PartialOrder α] {a b c d : α} (hca : c ≤ a)
    (hbd : b ≤ d) {x y : Set.Icc a b} (h : x ⋖ y) :
    iccInclusionOrderEmbedding hca hbd x ⋖ iccInclusionOrderEmbedding hca hbd y := by
  refine ⟨h.1, fun z hxz hzy ↦ ?_⟩
  have hxz' : (x : α) < z.val := hxz
  have hzy' : (z : α) < y.val := hzy
  exact h.2 (c := ⟨z.val, x.property.1.trans hxz'.le, hzy'.le.trans y.property.2⟩) hxz' hzy'

/-- Interval length (`Order.intervalLength`) is monotonic with respect to inclusion of closed
intervals: if $c \le a$ and $b \le d$, then $\ell([a, b]) \le \ell([c, d])$. -/
lemma intervalLength_mono {α : Type*} [PartialOrder α] {a b c d : α}
    (hca : c ≤ a) (hbd : b ≤ d) :
    Order.intervalLength a b ≤ Order.intervalLength c d := by
  by_cases hab : a ≤ b
  · rw [← WithBot.coe_le_coe, Order.coe_intervalLength hab,
      Order.coe_intervalLength (hca.trans (hab.trans hbd))]
    exact Order.krullDim_le_of_orderEmbedding (iccInclusionOrderEmbedding hca hbd)
  · simp [Order.intervalLength_of_not_le hab]

/-- Jordan–Hölder interval length additivity: for $a \le b \le c$ in a modular lattice $\alpha$,
$\ell([a, c]) = \ell([a, b]) + \ell([b, c])$ for $\ell =$ `Order.intervalLength`. -/
theorem intervalLength_eq_add {α : Type*} [Lattice α] [IsModularLattice α] {a b c : α}
    (hab : a ≤ b) (hbc : b ≤ c) :
    Order.intervalLength a c = Order.intervalLength a b + Order.intervalLength b c := by
  have hac : a ≤ c := hab.trans hbc
  have : Fact (a ≤ b) := ⟨hab⟩
  have : Fact (b ≤ c) := ⟨hbc⟩
  have : Fact (a ≤ c) := ⟨hac⟩
  by_cases hab_top : Order.intervalLength a b = ⊤
  · have hac_top : Order.intervalLength a c = ⊤ :=
      top_unique (hab_top ▸ intervalLength_mono le_rfl hbc)
    rw [hab_top, hac_top, top_add]
  · by_cases hbc_top : Order.intervalLength b c = ⊤
    · have hac_top : Order.intervalLength a c = ⊤ :=
        top_unique (hbc_top ▸ intervalLength_mono hab le_rfl)
      rw [hbc_top, hac_top, add_top]
    · have hk_ab : Order.krullDim (Set.Icc a b) ≠ ⊤ := by
        rw [← Order.coe_intervalLength hab, ne_eq, WithBot.coe_eq_top]
        exact hab_top
      have hk_bc : Order.krullDim (Set.Icc b c) ≠ ⊤ := by
        rw [← Order.coe_intervalLength hbc, ne_eq, WithBot.coe_eq_top]
        exact hbc_top
      obtain ⟨s, hs₁, hs₂⟩ :=
        ModularLattice.exists_compositionSeries_of_krullDim_ne_top hk_ab
      obtain ⟨t, ht₁, ht₂⟩ :=
        ModularLattice.exists_compositionSeries_of_krullDim_ne_top hk_bc
      let s' : CompositionSeries (Set.Icc a c) :=
        s.map ⟨iccInclusionOrderEmbedding le_rfl hbc,
          fun h ↦ iccInclusionOrderEmbedding_covBy le_rfl hbc h⟩
      let t' : CompositionSeries (Set.Icc a c) :=
        t.map ⟨iccInclusionOrderEmbedding hab le_rfl,
          fun h ↦ iccInclusionOrderEmbedding_covBy hab le_rfl h⟩
      have hst : s'.last = t'.head := by
        apply Subtype.ext
        have hs_last : (s.last : α) = b := congrArg Subtype.val hs₂
        have ht_head : (t.head : α) = b := congrArg Subtype.val ht₁
        exact hs_last.trans ht_head.symm
      let r := s'.smash t' hst
      have hr₁ : r.head = ⊥ := by
        apply Subtype.ext
        simpa [r, s'] using congrArg Subtype.val hs₁
      have hr₂ : r.last = ⊤ := by
        apply Subtype.ext
        simpa [r, t'] using congrArg Subtype.val ht₂
      apply WithBot.coe_injective
      rw [Order.coe_intervalLength hac, ← ModularLattice.krullDim_compositionSeries r hr₁ hr₂,
        WithBot.coe_add, Order.coe_intervalLength hab,
        ← ModularLattice.krullDim_compositionSeries s hs₁ hs₂, Order.coe_intervalLength hbc,
        ← ModularLattice.krullDim_compositionSeries t ht₁ ht₂]
      simp [r, s', t', RelSeries.smash_length]

/-- Grassmann modularity identity for `Order.height` in a modular lattice $\alpha$ with bottom
$\bot$: $h(a \sqcup b) + h(a \sqcap b) = h(a) + h(b)$. -/
theorem height_sup_add_height_inf {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α]
    (a b : α) :
    Order.height (a ⊔ b) + Order.height (a ⊓ b) = Order.height a + Order.height b := by
  simp only [← intervalLength_bot_eq_height]
  rw [intervalLength_eq_add (bot_le : ⊥ ≤ b) le_sup_right,
    ← intervalLength_inf_eq_intervalLength_sup a b,
    add_right_comm, add_assoc,
    ← intervalLength_eq_add (bot_le : ⊥ ≤ a ⊓ b) inf_le_left, add_comm]

end Order

/-- Grassmann modularity identity for `Module.length` on submodules $N_1, N_2$ of an $R$-module
$M$: $\mathrm{length}_R(N_1 \sqcup N_2) + \mathrm{length}_R(N_1 \sqcap N_2) =
\mathrm{length}_R(N_1) + \mathrm{length}_R(N_2)$. -/
theorem Module.length_sup_add_length_inf {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N₁ N₂ : Submodule R M) :
    Module.length R ↥(N₁ ⊔ N₂) + Module.length R ↥(N₁ ⊓ N₂) =
      Module.length R ↥N₁ + Module.length R ↥N₂ := by
  simp only [Module.length_submodule]
  exact Order.height_sup_add_height_inf N₁ N₂

namespace Order

/-- Concrete nontrivial witness: the three-element chain `Fin 3` has `Order.intervalLength 0 2 = 2`.
-/
theorem intervalLength_fin_three : Order.intervalLength (0 : Fin 3) 2 = 2 := by
  have : Fact ((0 : Fin 3) ≤ 2) := ⟨by decide⟩
  let s : CompositionSeries (Set.Icc (0 : Fin 3) 2) :=
    { length := 2
      toFun := fun k ↦ ⟨k, Fin.zero_le k, Fin.le_last k⟩
      step := fun i ↦ ⟨i.castSucc_lt_succ, fun z h₁ h₂ ↦ by
        have h₁' : i.val < z.val.val := h₁
        have h₂' : z.val.val < i.val + 1 := h₂
        omega⟩ }
  apply WithBot.coe_injective
  rw [Order.coe_intervalLength (by decide),
    ← ModularLattice.krullDim_compositionSeries s rfl rfl]
  rfl

/-- Concrete nontrivial witness: the modular submodule lattice `Submodule ℚ (Fin 2 → ℚ)` has
`Order.intervalLength ⊥ ⊤ = 2`. -/
theorem intervalLength_submodule_fin_two_rat :
    Order.intervalLength (⊥ : Submodule ℚ (Fin 2 → ℚ)) ⊤ = 2 := by
  rw [Order.intervalLength_bot_eq_height, ← Module.length_eq_height, Module.length_pi,
    Module.length_eq_one_iff.mpr inferInstance]
  simp

/-- Non-vacuity witness on a nontrivial bounded modular lattice (`Fin 3`): there exists a
nontrivial bounded modular lattice with elements $a < b$ of `Order.intervalLength` $2$. -/
theorem exists_nontrivial_modular_intervalLength :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : IsModularLattice α)
      (_ : Nontrivial α) (a b : α), a < b ∧ Order.intervalLength a b = 2 :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, inferInstance, 0, 2, by decide,
    intervalLength_fin_three⟩

end Order

/-- Concrete nontrivial Grassmann witness on `Submodule ℚ (Fin 2 → ℚ)` for the coordinate lines
spanned by the standard basis vectors. -/
theorem Module.length_sup_add_length_inf_fin_two_rat :
    Module.length ℚ ↥(Submodule.span ℚ {Pi.single (M := fun _ : Fin 2 ↦ ℚ) 0 1} ⊔
        Submodule.span ℚ {Pi.single 1 1}) +
      Module.length ℚ ↥(Submodule.span ℚ {Pi.single (M := fun _ : Fin 2 ↦ ℚ) 0 1} ⊓
        Submodule.span ℚ {Pi.single 1 1}) =
    Module.length ℚ ↥(Submodule.span ℚ {Pi.single (M := fun _ : Fin 2 ↦ ℚ) 0 1}) +
      Module.length ℚ ↥(Submodule.span ℚ {Pi.single (M := fun _ : Fin 2 ↦ ℚ) 1 1}) :=
  Module.length_sup_add_length_inf _ _

end ModularIntervalLength
