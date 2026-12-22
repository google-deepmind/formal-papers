module

public import PaperLib.Order.Lattice.SemimodularLattice.Basic

/-!
# Semimodular Interval Permanence, Dedekind–Birkhoff Bound, and Birkhoff's Modular Equivalence

This module extends the theory of semimodular lattices
(`PaperLib.Order.Lattice.SemimodularLattice.Basic`) with three classical structural results of
Dedekind and Birkhoff:

1. **Closed Interval Permanence (`Set.Icc`)**: scoped instances
   `Set.Icc.instIsUpperModularLattice` and `Set.Icc.instIsLowerModularLattice` showing that closed
   intervals `Set.Icc a b` inherit upper and lower semimodularity.
2. **Dedekind–Birkhoff Bounded-Length Theorem**: in a bounded upper-semimodular (resp.
   lower-semimodular) lattice, the existence of a single saturated covering chain `s` from `⊥` to
   `⊤` bounds every strict chain `p` by `p.length ≤ s.length`, hence bounds `Order.krullDim L ≤
   s.length` and yields `FiniteDimensionalOrder L` (without assuming finite-dimensionality a
   priori).
3. **Dual Rank Inequality, Rank Equality, and Birkhoff's Equivalence**: in a bounded
   finite-dimensional lower-semimodular lattice, `PaperLib.Order.rank` satisfies the supermodular
   inequality `PaperLib.Order.rank a + PaperLib.Order.rank b ≤ PaperLib.Order.rank (a ⊔ b) +
   PaperLib.Order.rank (a ⊓ b)`, yielding equality when both upper and lower semimodularity hold.
   Consequently, a finite-dimensional lattice `L` (with or without global bounds) is modular if
   and only if it is both upper and lower semimodular (`Order.isModularLattice_iff_semimodular`,
   `Order.isModularLattice_of_covBy_sup_and_inf`).
4. **Sharpness and Positive Witnesses**: `PaperLib.Order.SevenSemimodular` fails lower
   semimodularity, its dual `PaperLib.Order.SevenSemimodularᵒᵈ` is lower-semimodular but neither
   upper-semimodular nor modular, and `Fin 3 × Fin 3` provides a concrete finite-length
   semimodular and modular rank witness.

## Main declarations

- **Interval permanence**: `Set.Icc.instIsUpperModularLattice`,
  `Set.Icc.instIsLowerModularLattice`.
- **Dedekind–Birkhoff theorem**: `IsUpperModularLattice.ltSeries_length_le_of_covBySeries`,
  `IsUpperModularLattice.krullDim_le_of_covBySeries`,
  `IsUpperModularLattice.finiteDimensionalOrder_of_covBySeries`,
  `IsLowerModularLattice.ltSeries_length_le_of_covBySeries`,
  `IsLowerModularLattice.krullDim_le_of_covBySeries`,
  `IsLowerModularLattice.finiteDimensionalOrder_of_covBySeries`.
- **Rank equality & Birkhoff's equivalence**:
  `Order.rank_add_rank_le_sup_add_inf_of_isLowerModularLattice`,
  `Order.rank_sup_add_rank_inf_eq_of_semimodular`,
  `Order.isModularLattice_iff_semimodular`, `Order.isModularLattice_of_covBy_sup_and_inf`.
- **Witnesses**: `Order.SevenSemimodular.not_isLowerModularLattice`,
  `Order.SevenSemimodular.dual_isLowerModularLattice_and_not_isModular`,
  `Order.finThreeProd_semimodular_and_isModularLattice`, `Order.finThreeProd_rank_sup_add_inf`.

## References

* Christian Herrmann, Dale R. Worley, *S-Glued sums of lattices*, arXiv:2409.10738 (2024)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Closed Interval Permanence (`Set.Icc`) -/

namespace Set.Icc

/-- Every closed interval `Set.Icc a b` in an upper-semimodular lattice is upper-semimodular. -/
scoped instance instIsUpperModularLattice {L : Type*} [Lattice L] [IsUpperModularLattice L]
    (a b : L) : IsUpperModularLattice (Set.Icc a b) where
  covBy_sup_of_inf_covBy {x y} hxy := by
    have hord : (Set.range (OrderEmbedding.subtype (· ∈ Set.Icc a b))).OrdConnected := by
      rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]
      exact Set.ordConnected_Icc
    have hcoe : (x : L) ⊓ (y : L) ⋖ (x : L) :=
      (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc a b))).mpr hxy
    exact (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc a b))).mp
      (covBy_sup_of_inf_covBy_left hcoe)

/-- Every closed interval `Set.Icc a b` in a lower-semimodular lattice is lower-semimodular. -/
scoped instance instIsLowerModularLattice {L : Type*} [Lattice L] [IsLowerModularLattice L]
    (a b : L) : IsLowerModularLattice (Set.Icc a b) where
  inf_covBy_of_covBy_sup {x y} hxy := by
    have hord : (Set.range (OrderEmbedding.subtype (· ∈ Set.Icc a b))).OrdConnected := by
      rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]
      exact Set.ordConnected_Icc
    have hcoe : (x : L) ⋖ (x : L) ⊔ (y : L) :=
      (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc a b))).mpr hxy
    exact (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc a b))).mp
      (inf_covBy_of_covBy_sup_left hcoe)

end Set.Icc

/-! ### 2. Dedekind–Birkhoff Bounded-Length Theorem -/

namespace IsUpperModularLattice

private lemma covBySeries_head_le_last {L : Type*} [PartialOrder L]
    (s : RelSeries {(x, y) : L × L | x ⋖ y}) : s.head ≤ s.last :=
  LTSeries.head_le_last (s.map ⟨id, fun h ↦ h.lt⟩)

private lemma sup_lt_sup_of_covBy_of_not_le {L : Type*} [Lattice L] [IsUpperModularLattice L]
    {a b y z : L} (hab : a ⋖ b) (hay : a ≤ y) (hyz : y < z) (hbz : ¬ b ≤ z) :
    y ⊔ b < z ⊔ b := by
  refine (sup_le_sup_right hyz.le b).lt_of_ne fun heq ↦ hbz ?_
  have hby : ¬ b ≤ y := fun h ↦ hbz (h.trans hyz.le)
  have hinf : b ⊓ y = a := by
    rcases hab.eq_or_eq (le_inf hab.le hay) inf_le_left with h | h
    · exact h
    · exact absurd (inf_eq_left.mp h) hby
  have hcov : y ⋖ y ⊔ b := by
    rw [sup_comm]
    exact covBy_sup_of_inf_covBy_left (hinf.symm ▸ hab)
  have hzle : z ≤ y ⊔ b := le_sup_left.trans heq.symm.le
  rcases hcov.eq_or_eq hyz.le hzle with hzy | hzb
  · exact absurd hzy hyz.ne'
  · exact hzb ▸ le_sup_right

private lemma ltSeries_length_le_of_covBySeries_aux {L : Type*} [Lattice L]
    [IsUpperModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y}) :
    ∀ p : LTSeries L, s.head ≤ p.head → p.last ≤ s.last → p.length ≤ s.length := by
  induction s using RelSeries.inductionOn with
  | singleton x =>
    intro p hhead hlast
    simp only [RelSeries.head_singleton, RelSeries.last_singleton] at hhead hlast
    have hhl : p.head = p.last := le_antisymm p.head_le_last (hlast.trans hhead)
    have hzero : (0 : Fin (p.length + 1)) = Fin.last p.length := p.strictMono.injective hhl
    have hlen : p.length = 0 := by simpa [Fin.ext_iff, eq_comm] using hzero
    simp [hlen]
  | cons q a ha ih =>
    intro p hhead hlast
    simp only [RelSeries.head_cons, RelSeries.last_cons, RelSeries.cons_length]
      at hhead hlast ⊢
    by_cases hstrict : ∀ i : Fin p.length, p i.castSucc ⊔ q.head < p i.succ ⊔ q.head
    · let p' : LTSeries L :=
        { length := p.length
          toFun := fun k ↦ p k ⊔ q.head
          step := hstrict }
      have hp'head : q.head ≤ p'.head := le_sup_right
      have hp'last : p'.last ≤ q.last := sup_le hlast (covBySeries_head_le_last q)
      exact (ih p' hp'head hp'last).trans (Nat.le_succ _)
    · push Not at hstrict
      obtain ⟨i, hi_not⟩ := hstrict
      have hi_eq : p i.castSucc ⊔ q.head = p i.succ ⊔ q.head :=
        (sup_le_sup_right (p.step i).le q.head).eq_or_lt.resolve_right hi_not
      have hq_not_i : ¬ q.head ≤ p i.castSucc := by
        intro h
        have hlt : p i.castSucc ⊔ q.head < p i.succ ⊔ q.head := by
          rw [sup_eq_left.mpr h]
          exact (p.step i).trans_le le_sup_left
        exact hi_not hlt
      have hq_succ : q.head ≤ p i.succ := by
        by_contra hnb
        exact hi_not (sup_lt_sup_of_covBy_of_not_le ha (hhead.trans (p.head_le i.castSucc))
          (p.step i) hnb)
      let m := p.length - 1
      have hm : m + 1 = p.length :=
        Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      let p' : LTSeries L :=
        { length := m
          toFun := fun k ↦
            if k.val ≤ i.val then p ⟨k.val, by omega⟩ ⊔ q.head
            else p ⟨k.val + 1, by omega⟩ ⊔ q.head
          step := fun k ↦ by
            have hk : k.val < m := k.isLt
            by_cases hk1 : k.val + 1 ≤ i.val
            · have hk0 : k.val ≤ i.val := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hk0, ↓reduceIte, hk1]
              have hay : a ≤ p ⟨k.val, by omega⟩ := hhead.trans (p.head_le _)
              have hyz : p ⟨k.val, by omega⟩ < p ⟨k.val + 1, by omega⟩ :=
                p.strictMono (by simp [Fin.lt_def])
              have hle_i : p ⟨k.val + 1, by omega⟩ ≤ p i.castSucc :=
                p.monotone (by simp [Fin.le_def, hk1])
              have hbz : ¬ q.head ≤ p ⟨k.val + 1, by omega⟩ := fun h ↦ hq_not_i (h.trans hle_i)
              exact sup_lt_sup_of_covBy_of_not_le ha hay hyz hbz
            · by_cases hk2 : k.val = i.val
              · have hk0 : k.val ≤ i.val := hk2.le
                simp only [Fin.val_castSucc, Fin.val_succ, hk0, ↓reduceIte, hk1]
                have hcast : (⟨k.val, by omega⟩ : Fin (p.length + 1)) = i.castSucc :=
                  Fin.ext hk2
                rw [hcast, hi_eq]
                have hlt : p i.succ < p ⟨k.val + 1 + 1, by omega⟩ :=
                  p.strictMono (by simp [Fin.lt_def]; omega)
                rw [sup_eq_left.mpr hq_succ, sup_eq_left.mpr (hq_succ.trans hlt.le)]
                exact hlt
              · have hk0 : ¬ k.val ≤ i.val := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, hk0, ↓reduceIte, hk1]
                have hle_succ : p i.succ ≤ p ⟨k.val + 1, by omega⟩ :=
                  p.monotone (by simp [Fin.le_def]; omega)
                have hlt : p ⟨k.val + 1, by omega⟩ < p ⟨k.val + 1 + 1, by omega⟩ :=
                  p.strictMono (by simp [Fin.lt_def])
                rw [sup_eq_left.mpr (hq_succ.trans hle_succ),
                  sup_eq_left.mpr (hq_succ.trans (hle_succ.trans hlt.le))]
                exact hlt }
      have hp'head : q.head ≤ p'.head := by
        dsimp only [p', RelSeries.head]
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
        exact le_sup_right
      have hp'last : p'.last ≤ q.last := by
        dsimp only [p', RelSeries.last]
        split_ifs with hmi
        · have him : (⟨(Fin.last m).val, by omega⟩ : Fin (p.length + 1)) = i.castSucc :=
            Fin.ext (by simp only [Fin.val_last, Fin.val_castSucc] at hmi ⊢; omega)
          have his : i.succ = Fin.last p.length :=
            Fin.ext (by simp only [Fin.val_succ, Fin.val_last] at hmi ⊢; omega)
          rw [him, hi_eq, his, p.apply_last]
          exact sup_le hlast (covBySeries_head_le_last q)
        · have hlast_idx :
              (⟨(Fin.last m).val + 1, by omega⟩ : Fin (p.length + 1)) = Fin.last p.length :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hlast_idx, p.apply_last]
          exact sup_le hlast (covBySeries_head_le_last q)
      have hlen := ih p' hp'head hp'last
      change m ≤ q.length at hlen
      omega

/-- **Dedekind–Birkhoff bounded-length theorem** (upper-semimodular form): if a bounded
upper-semimodular lattice `L` admits a saturated covering chain `s` from `⊥` to `⊤`, then every
strict chain `p : LTSeries L` satisfies `p.length ≤ s.length`. -/
theorem ltSeries_length_le_of_covBySeries {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) (p : LTSeries L) :
    p.length ≤ s.length :=
  ltSeries_length_le_of_covBySeries_aux s p (hbot ▸ bot_le) (htop ▸ le_top)

/-- In a bounded upper-semimodular lattice admitting a saturated covering chain `s` from `⊥` to
`⊤`, `Order.krullDim L ≤ s.length`. -/
theorem krullDim_le_of_covBySeries {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    Order.krullDim L ≤ s.length :=
  iSup_le fun p ↦ by exact_mod_cast ltSeries_length_le_of_covBySeries s hbot htop p

/-- A bounded upper-semimodular lattice admitting a saturated covering chain from `⊥` to `⊤` is
finite-dimensional (`FiniteDimensionalOrder L`). -/
theorem finiteDimensionalOrder_of_covBySeries {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    FiniteDimensionalOrder L := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩
  · have hle := krullDim_le_of_covBySeries s hbot htop
    intro htop_eq
    rw [htop_eq, ← WithBot.coe_top, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hle
    exact ENat.natCast_ne_top _ (top_unique hle)

end IsUpperModularLattice

namespace IsLowerModularLattice

/-- **Dedekind–Birkhoff bounded-length theorem** (lower-semimodular form): if a bounded
lower-semimodular lattice `L` admits a saturated covering chain `s` from `⊥` to `⊤`, then every
strict chain `p : LTSeries L` satisfies `p.length ≤ s.length`. -/
theorem ltSeries_length_le_of_covBySeries {L : Type*} [Lattice L] [BoundedOrder L]
    [IsLowerModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) (p : LTSeries L) :
    p.length ≤ s.length := by
  let s' : RelSeries {(x, y) : Lᵒᵈ × Lᵒᵈ | x ⋖ y} :=
    s.reverse.map ⟨OrderDual.toDual, fun h ↦ toDual_covBy_toDual_iff.mpr h⟩
  let p' : LTSeries Lᵒᵈ :=
    p.reverse.map ⟨OrderDual.toDual, fun h ↦ OrderDual.toDual_lt_toDual.mpr h⟩
  have hs'bot : s'.head = ⊥ := by
    simp [s', RelSeries.head_reverse, htop]
  have hs'top : s'.last = ⊤ := by
    simp [s', RelSeries.last_reverse, hbot]
  simpa [s', p'] using
    IsUpperModularLattice.ltSeries_length_le_of_covBySeries s' hs'bot hs'top p'

/-- In a bounded lower-semimodular lattice admitting a saturated covering chain `s` from `⊥` to
`⊤`, `Order.krullDim L ≤ s.length`. -/
theorem krullDim_le_of_covBySeries {L : Type*} [Lattice L] [BoundedOrder L]
    [IsLowerModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    Order.krullDim L ≤ s.length :=
  iSup_le fun p ↦ by exact_mod_cast ltSeries_length_le_of_covBySeries s hbot htop p

/-- A bounded lower-semimodular lattice admitting a saturated covering chain from `⊥` to `⊤` is
finite-dimensional (`FiniteDimensionalOrder L`). -/
theorem finiteDimensionalOrder_of_covBySeries {L : Type*} [Lattice L] [BoundedOrder L]
    [IsLowerModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y})
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    FiniteDimensionalOrder L := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩
  · have hle := krullDim_le_of_covBySeries s hbot htop
    intro htop_eq
    rw [htop_eq, ← WithBot.coe_top, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hle
    exact ENat.natCast_ne_top _ (top_unique hle)

end IsLowerModularLattice

/-! ### 3. Dual Rank Inequality, Rank Equality, and Birkhoff's Modular Equivalence -/

namespace Order

private lemma finiteDimensionalOrder_orderDual {L : Type*} [Preorder L]
    [FiniteDimensionalOrder L] : FiniteDimensionalOrder Lᵒᵈ := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · have : Nonempty L := LTSeries.nonempty_of_finiteDimensionalOrder L
    exact Order.krullDim_ne_bot_iff.mpr ⟨OrderDual.toDual (Classical.arbitrary L)⟩
  · rw [Order.krullDim_orderDual]
    exact Order.krullDim_ne_top_of_finiteDimensionalOrder

private lemma rank_add_rank_toDual_of_isLowerModularLattice {L : Type*} [Lattice L]
    [BoundedOrder L] [IsLowerModularLattice L] [FiniteDimensionalOrder L] (x : L) :
    PaperLib.Order.rank x + PaperLib.Order.rank (OrderDual.toDual x) =
      PaperLib.Order.rank (⊤ : L) := by
  have : FiniteDimensionalOrder Lᵒᵈ := finiteDimensionalOrder_orderDual
  have h1 : Order.height (⊤ : Lᵒᵈ) =
      Order.height (OrderDual.toDual x) +
        Order.intervalLength (OrderDual.toDual x) (⊤ : Lᵒᵈ) :=
    PaperLib.Order.height_eq_height_add_intervalLength (L := Lᵒᵈ) le_top
  have h2 : Order.intervalLength (OrderDual.toDual x) (⊤ : Lᵒᵈ) = Order.height x := by
    apply WithBot.coe_injective
    rw [Order.coe_intervalLength (le_top : OrderDual.toDual x ≤ ⊤),
      ← Order.intervalLength_bot_eq_height, Order.coe_intervalLength (bot_le : ⊥ ≤ x),
      ← Order.krullDim_orderDual (α := Set.Icc (⊥ : L) x)]
    refine Order.krullDim_eq_of_orderIso
      { toFun := fun y ↦ OrderDual.toDual ⟨OrderDual.ofDual y.val, y.property.2, y.property.1⟩
        invFun := fun z ↦ ⟨OrderDual.toDual (OrderDual.ofDual z).val,
          (OrderDual.ofDual z).property.2, (OrderDual.ofDual z).property.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  have h3 : Order.height (⊤ : Lᵒᵈ) = Order.height (⊤ : L) := by
    apply WithBot.coe_injective
    rw [Order.height_top_eq_krullDim, Order.height_top_eq_krullDim, Order.krullDim_orderDual]
  rw [h2, h3, ← PaperLib.Order.coe_rank (⊤ : L),
    ← PaperLib.Order.coe_rank (OrderDual.toDual x), ← PaperLib.Order.coe_rank x] at h1
  norm_cast at h1
  omega

/-- Supermodular rank inequality in a finite-dimensional bounded lower-semimodular lattice:
`PaperLib.Order.rank a + PaperLib.Order.rank b ≤ PaperLib.Order.rank (a ⊔ b) +
PaperLib.Order.rank (a ⊓ b)`. -/
theorem rank_add_rank_le_sup_add_inf_of_isLowerModularLattice {L : Type*} [Lattice L]
    [BoundedOrder L] [IsLowerModularLattice L] [FiniteDimensionalOrder L] (a b : L) :
    PaperLib.Order.rank a + PaperLib.Order.rank b ≤
      PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) := by
  have : FiniteDimensionalOrder Lᵒᵈ := finiteDimensionalOrder_orderDual
  have hdual :=
    PaperLib.Order.rank_sup_add_rank_inf_le (OrderDual.toDual a) (OrderDual.toDual b)
  change PaperLib.Order.rank (OrderDual.toDual (a ⊓ b)) +
      PaperLib.Order.rank (OrderDual.toDual (a ⊔ b)) ≤
      PaperLib.Order.rank (OrderDual.toDual a) + PaperLib.Order.rank (OrderDual.toDual b)
    at hdual
  have ha := rank_add_rank_toDual_of_isLowerModularLattice a
  have hb := rank_add_rank_toDual_of_isLowerModularLattice b
  have hsup := rank_add_rank_toDual_of_isLowerModularLattice (a ⊔ b)
  have hinf := rank_add_rank_toDual_of_isLowerModularLattice (a ⊓ b)
  omega

/-- Modular rank equality in a finite-dimensional bounded upper- and lower-semimodular lattice:
`PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) = PaperLib.Order.rank a +
PaperLib.Order.rank b`. -/
theorem rank_sup_add_rank_inf_eq_of_semimodular {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] [IsLowerModularLattice L] [FiniteDimensionalOrder L] (a b : L) :
    PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
      PaperLib.Order.rank a + PaperLib.Order.rank b :=
  le_antisymm (PaperLib.Order.rank_sup_add_rank_inf_le a b)
    (Order.rank_add_rank_le_sup_add_inf_of_isLowerModularLattice a b)

private lemma finiteDimensionalOrder_Icc {L : Type*} [Preorder L] [FiniteDimensionalOrder L]
    {a b : L} (hab : a ≤ b) : FiniteDimensionalOrder (Set.Icc a b) := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact Order.krullDim_ne_bot_iff.mpr ⟨⟨a, le_rfl, hab⟩⟩
  · have hle : Order.krullDim (Set.Icc a b) ≤ Order.krullDim L :=
      Order.krullDim_le_of_strictMono Subtype.val (Subtype.val_strictMono _)
    intro htop
    rw [htop] at hle
    exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)

/-- **Birkhoff's Modularity Equivalence**: a finite-dimensional lattice `L` (without requiring
global bounds) is modular if and only if it is both upper-semimodular and lower-semimodular. -/
theorem isModularLattice_iff_semimodular {L : Type*} [Lattice L] [FiniteDimensionalOrder L] :
    IsModularLattice L ↔ IsUpperModularLattice L ∧ IsLowerModularLattice L := by
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    open scoped Set.Icc in
    refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    let a : L := (x ⊓ y) ⊓ z
    let b : L := (x ⊔ y) ⊔ z
    have hab : a ≤ b := (inf_le_right : a ≤ z).trans le_sup_right
    have : Fact (a ≤ b) := ⟨hab⟩
    have : FiniteDimensionalOrder (Set.Icc a b) := finiteDimensionalOrder_Icc hab
    let x' : Set.Icc a b := ⟨x, inf_le_left.trans inf_le_left, le_sup_left.trans le_sup_left⟩
    let y' : Set.Icc a b := ⟨y, inf_le_left.trans inf_le_right, le_sup_right.trans le_sup_left⟩
    let z' : Set.Icc a b := ⟨z, inf_le_right, le_sup_right⟩
    have hx'z' : x' ≤ z' := hxz
    have hle' : x' ⊔ y' ⊓ z' ≤ (x' ⊔ y') ⊓ z' :=
      le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hx'z' inf_le_right)
    have h1 := Order.rank_sup_add_rank_inf_eq_of_semimodular (x' ⊔ y') z'
    have h2 := Order.rank_sup_add_rank_inf_eq_of_semimodular y' z'
    have h3 := Order.rank_sup_add_rank_inf_eq_of_semimodular x' y'
    have h4 := Order.rank_sup_add_rank_inf_eq_of_semimodular x' (y' ⊓ z')
    have hsup : (x' ⊔ y') ⊔ z' = y' ⊔ z' := by
      rw [sup_assoc, sup_comm y' z', ← sup_assoc, sup_eq_right.mpr hx'z', sup_comm]
    have hinf : x' ⊓ (y' ⊓ z') = x' ⊓ y' := by
      rw [← inf_assoc, inf_comm x' y', inf_assoc, inf_eq_left.mpr hx'z', inf_comm]
    rw [hsup] at h1
    rw [hinf] at h4
    have hrank :
        PaperLib.Order.rank ((x' ⊔ y') ⊓ z') = PaperLib.Order.rank (x' ⊔ y' ⊓ z') := by omega
    have heq' : (x' ⊔ y') ⊓ z' = x' ⊔ y' ⊓ z' := by
      by_contra hne
      have hlt : x' ⊔ y' ⊓ z' < (x' ⊔ y') ⊓ z' := hle'.lt_of_ne (Ne.symm hne)
      exact (PaperLib.Order.rank_strictMono hlt).ne hrank.symm
    have hval := congrArg Subtype.val heq'
    simpa [x', y', z'] using hval.le

/-- Equivalence between `IsModularLattice L` and the explicit upper and lower covering conditions
in a finite-dimensional lattice `L`. -/
theorem isModularLattice_of_covBy_sup_and_inf {L : Type*} [Lattice L]
    [FiniteDimensionalOrder L] :
    IsModularLattice L ↔
      (∀ a b : L, a ⊓ b ⋖ a → b ⋖ a ⊔ b) ∧ (∀ a b : L, a ⋖ a ⊔ b → a ⊓ b ⋖ b) := by
  constructor
  · intro _
    exact ⟨fun _ _ h ↦ covBy_sup_of_inf_covBy_left h, fun _ _ h ↦ inf_covBy_of_covBy_sup_left h⟩
  · rintro ⟨hupper, hlower⟩
    have : IsUpperModularLattice L := ⟨fun {a b} ↦ hupper a b⟩
    have : IsLowerModularLattice L := ⟨fun {a b} ↦ hlower a b⟩
    exact Order.isModularLattice_iff_semimodular.mpr ⟨‹_›, ‹_›⟩

end Order

/-! ### 4. Sharpness and Concrete Positive Witnesses -/

namespace Order.SevenSemimodular

/-- `PaperLib.Order.SevenSemimodular` is upper-semimodular but not lower-semimodular (witnessed
by `u ⋖ u ⊔ w = ⊤` while `u ⊓ w = ⊥` does not cover `w`). -/
theorem not_isLowerModularLattice :
    ¬ IsLowerModularLattice PaperLib.Order.SevenSemimodular := by
  intro hL
  have hcov : PaperLib.Order.SevenSemimodular.u ⋖
      PaperLib.Order.SevenSemimodular.u ⊔ PaperLib.Order.SevenSemimodular.w := by
    have hsup : PaperLib.Order.SevenSemimodular.u ⊔ PaperLib.Order.SevenSemimodular.w = .top :=
      rfl
    rw [hsup]
    refine ⟨by decide, fun z huz hztop ↦ ?_⟩
    cases z <;> revert huz hztop <;> decide
  have hbot : PaperLib.Order.SevenSemimodular.u ⊓ PaperLib.Order.SevenSemimodular.w = .bot := rfl
  have hcov_w := inf_covBy_of_covBy_sup_left hcov
  rw [hbot] at hcov_w
  exact not_covBy_of_lt_of_lt (b := PaperLib.Order.SevenSemimodular.b)
    (by decide) (by decide) hcov_w

/-- The order dual `PaperLib.Order.SevenSemimodularᵒᵈ` is lower-semimodular, yet neither
upper-semimodular nor modular. -/
theorem dual_isLowerModularLattice_and_not_isModular :
    IsLowerModularLattice PaperLib.Order.SevenSemimodularᵒᵈ ∧
      ¬ IsUpperModularLattice PaperLib.Order.SevenSemimodularᵒᵈ ∧
      ¬ IsModularLattice PaperLib.Order.SevenSemimodularᵒᵈ := by
  have hnotU : ¬ IsUpperModularLattice PaperLib.Order.SevenSemimodularᵒᵈ := by
    intro hU
    apply not_isLowerModularLattice
    refine ⟨fun {x y} hxy ↦ ?_⟩
    have hdual : OrderDual.toDual x ⊓ OrderDual.toDual y ⋖ OrderDual.toDual x := by
      change OrderDual.toDual (x ⊔ y) ⋖ OrderDual.toDual x
      exact toDual_covBy_toDual_iff.mpr hxy
    have hsup := covBy_sup_of_inf_covBy_left hdual
    change OrderDual.toDual y ⋖ OrderDual.toDual (x ⊓ y) at hsup
    exact toDual_covBy_toDual_iff.mp hsup
  exact ⟨inferInstance, hnotU, fun _ ↦ hnotU inferInstance⟩

end Order.SevenSemimodular

namespace Order

private lemma finiteDimensionalOrder_finThreeProd :
    FiniteDimensionalOrder (Fin 3 × Fin 3) := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact Order.krullDim_ne_bot_iff.mpr ⟨(0, 0)⟩
  · have hle : Order.krullDim (Fin 3 × Fin 3) ≤ (Fintype.card (Fin 3 × Fin 3) : WithBot ℕ∞) :=
      iSup_le fun p ↦ by exact_mod_cast (LTSeries.length_lt_card p).le
    intro htop
    rw [htop, ← WithBot.coe_top, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hle
    exact ENat.natCast_ne_top _ (top_unique hle)

/-- Concrete positive finite-length witness via `Order.isModularLattice_iff_semimodular`:
`Fin 3 × Fin 3` is directly both upper- and lower-semimodular, hence modular. -/
theorem finThreeProd_semimodular_and_isModularLattice :
    IsUpperModularLattice (Fin 3 × Fin 3) ∧
      IsLowerModularLattice (Fin 3 × Fin 3) ∧
      IsModularLattice (Fin 3 × Fin 3) := by
  have : FiniteDimensionalOrder (Fin 3 × Fin 3) := finiteDimensionalOrder_finThreeProd
  have hU : IsUpperModularLattice (Fin 3 × Fin 3) := ⟨fun {x y} h ↦ by
    rw [Prod.covBy_iff] at h ⊢
    rcases h with ⟨hcov, h2⟩ | ⟨hcov, h1⟩
    · have h2le : x.2 ≤ y.2 := inf_eq_left.mp h2
      have h1lt : y.1 < x.1 := lt_of_not_ge fun hle ↦ hcov.ne (inf_eq_left.mpr hle)
      rw [Prod.fst_inf, inf_eq_right.mpr h1lt.le] at hcov
      exact Or.inl ⟨by simpa [sup_eq_left.mpr h1lt.le] using hcov,
        by simp [sup_eq_right.mpr h2le]⟩
    · have h1le : x.1 ≤ y.1 := inf_eq_left.mp h1
      have h2lt : y.2 < x.2 := lt_of_not_ge fun hle ↦ hcov.ne (inf_eq_left.mpr hle)
      rw [Prod.snd_inf, inf_eq_right.mpr h2lt.le] at hcov
      exact Or.inr ⟨by simpa [sup_eq_left.mpr h2lt.le] using hcov,
        by simp [sup_eq_right.mpr h1le]⟩⟩
  have hL : IsLowerModularLattice (Fin 3 × Fin 3) := ⟨fun {x y} h ↦ by
    rw [Prod.covBy_iff] at h ⊢
    rcases h with ⟨hcov, h2⟩ | ⟨hcov, h1⟩
    · have h2le : y.2 ≤ x.2 := sup_eq_left.mp h2.symm
      have h1lt : x.1 < y.1 := lt_of_not_ge fun hle ↦ hcov.ne (sup_eq_left.mpr hle).symm
      rw [Prod.fst_sup, sup_eq_right.mpr h1lt.le] at hcov
      exact Or.inl ⟨by simpa [inf_eq_left.mpr h1lt.le] using hcov,
        by simp [inf_eq_right.mpr h2le]⟩
    · have h1le : y.1 ≤ x.1 := sup_eq_left.mp h1.symm
      have h2lt : x.2 < y.2 := lt_of_not_ge fun hle ↦ hcov.ne (sup_eq_left.mpr hle).symm
      rw [Prod.snd_sup, sup_eq_right.mpr h2lt.le] at hcov
      exact Or.inr ⟨by simpa [inf_eq_left.mpr h2lt.le] using hcov,
        by simp [inf_eq_right.mpr h1le]⟩⟩
  exact ⟨hU, hL, Order.isModularLattice_iff_semimodular.mpr ⟨hU, hL⟩⟩

/-- Concrete modular rank equality witness on `Fin 3 × Fin 3`:
`PaperLib.Order.rank ((1, 2) ⊔ (2, 1)) + PaperLib.Order.rank ((1, 2) ⊓ (2, 1)) =
PaperLib.Order.rank (1, 2) + PaperLib.Order.rank (2, 1)`. -/
theorem finThreeProd_rank_sup_add_inf :
    PaperLib.Order.rank (((1 : Fin 3), (2 : Fin 3)) ⊔ (2, 1)) +
        PaperLib.Order.rank (((1 : Fin 3), (2 : Fin 3)) ⊓ (2, 1)) =
      PaperLib.Order.rank ((1 : Fin 3), (2 : Fin 3)) +
        PaperLib.Order.rank ((2 : Fin 3), (1 : Fin 3)) := by
  have : FiniteDimensionalOrder (Fin 3 × Fin 3) := finiteDimensionalOrder_finThreeProd
  obtain ⟨hU, hL, _⟩ := finThreeProd_semimodular_and_isModularLattice
  exact Order.rank_sup_add_rank_inf_eq_of_semimodular (1, 2) (2, 1)

end Order
