module

public import PaperLib.Order.Lattice.ModularIntervalLength
public import TauCeti.Order.Catenary

/-!
# Semimodular Lattices, Jordan–Dedekind Catenarity, Rank, and Modular Pairs

This module develops the foundational theory of finite-dimensional upper-semimodular lattices
(`[Lattice L] [IsUpperModularLattice L] [FiniteDimensionalOrder L]`):

1. **Catenarity & Interval Length Additivity**: Jordan–Dedekind catenarity
   (`PaperLib.IsUpperModularLattice.isCatenary`), existence of saturated covering chains,
   finiteness and additivity of `Order.intervalLength`, characterization of covering via unit
   interval length, and permanence of `IsUpperModularLattice` and `FiniteDimensionalOrder` on
   upper rays `Set.Ici d`.
2. **Height, Rank, and the Semimodularity Inequality**: finiteness of `Order.height`, the
   `ℕ`-valued rank function `PaperLib.Order.rank`, its monotonicity and height/interval-length
   formulas, covering via rank difference one, the semimodularity inequality
   `rank (a ⊔ b) + rank (a ⊓ b) ≤ rank a + rank b` (and `height` counterpart), and rank
   relativization to `Set.Ici d`.
3. **Modular Pairs (`PaperLib.Order.IsModularPair`)**: basic API, characterization by rank
   additivity, M-symmetry (`PaperLib.Order.isModularPair_comm` /
   `PaperLib.Order.IsModularPair.symm`), atom modularity, invariance under passage to `Set.Ici d`,
   and interval embeddings / atom perspectivity for disjoint modular pairs.
4. **Non-Modular Semimodular Witness (`PaperLib.Order.SevenSemimodular`)**: the canonical 7-element
   non-modular upper-semimodular lattice with verified `Lattice`, `BoundedOrder`,
   `FiniteDimensionalOrder`, `IsUpperModularLattice`, `¬ IsModularLattice`, rank `3`, and explicit
   modular and non-modular pair witnesses.

## Main definitions

- **Principal filters & catenarity**: `PaperLib.Set.Ici.instIsUpperModularLattice`,
  `PaperLib.Set.Ici.instFiniteDimensionalOrder`, `PaperLib.IsUpperModularLattice.isCatenary`,
  `PaperLib.IsUpperModularLattice.exists_covBy_series`,
  `PaperLib.IsUpperModularLattice.intervalLength_lt_top`,
  `PaperLib.IsUpperModularLattice.intervalLength_eq_add`,
  `PaperLib.IsUpperModularLattice.covBy_iff_intervalLength_eq_one`.
- **Height & rank**: `PaperLib.Order.height_lt_top`, `PaperLib.Order.height_ne_top`,
  `PaperLib.Order.rank`, `PaperLib.Order.rank_def`, `PaperLib.Order.coe_rank`,
  `PaperLib.Order.rank_bot`, `PaperLib.Order.rank_strictMono`, `PaperLib.Order.rank_mono`,
  `PaperLib.Order.rank_le_rank_top`, `PaperLib.Order.height_eq_height_add_intervalLength`,
  `PaperLib.Order.rank_eq_rank_add_intervalLength`,
  `PaperLib.Order.covBy_iff_le_and_rank_eq_add_one`, `PaperLib.Order.height_sup_add_height_inf_le`,
  `PaperLib.Order.rank_sup_add_rank_inf_le`, `PaperLib.Order.rank_coe_ici`.
- **Modular pairs**: `PaperLib.Order.IsModularPair`, `PaperLib.Order.isModularPair_def`,
  `PaperLib.Order.isModularPair_iff`, `PaperLib.Order.IsModularPair.apply`,
  `PaperLib.Order.isModularPair_self`, `PaperLib.Order.isModularPair_of_le`,
  `PaperLib.Order.isModularPair_of_ge`, `PaperLib.Order.isModularPair_bot_left`,
  `PaperLib.Order.isModularPair_bot_right`, `PaperLib.Order.isModularPair_top_left`,
  `PaperLib.Order.isModularPair_top_right`, `PaperLib.Order.isModularPair_of_isModularLattice`,
  `PaperLib.Order.isModularPair_iff_rank_add`, `PaperLib.Order.isModularPair_comm`,
  `PaperLib.Order.IsModularPair.symm`, `PaperLib.Order.isModularPair_of_isAtom_right`,
  `PaperLib.Order.isModularPair_of_isAtom_left`, `PaperLib.Set.Ici.isModularPair_coe_iff`,
  `PaperLib.Order.IsModularPair.inf_sup_eq_self`,
  `PaperLib.Order.IsModularPair.sup_strictMonoOn_Iic`,
  `PaperLib.Order.IsModularPair.iccOrderEmbeddingIcc`,
  `PaperLib.Order.IsModularPair.iicOrderEmbeddingIcc`, `PaperLib.Order.covBy_sup_of_isAtom`,
  `PaperLib.Order.IsModularPair.sup_covBy_sup`.
- **Seven-element witness**: `PaperLib.Order.SevenSemimodular`,
  `PaperLib.Order.SevenSemimodular.instIsUpperModularLattice`,
  `PaperLib.Order.SevenSemimodular.not_isModularLattice`,
  `PaperLib.Order.SevenSemimodular.rank_top`, `PaperLib.Order.SevenSemimodular.isModularPair_a_w`,
  `PaperLib.Order.SevenSemimodular.not_isModularPair_u_w`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940.
- Manfred Stern, *Semimodular Lattices: Theory and Applications*, Encyclopedia of Mathematics and
  its Applications, vol. 73, Cambridge University Press, 1999, doi:10.1017/cbo9780511665578.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1.
* Koyo Hayashi, Hiroshi Hirai, *Two flags in a semimodular lattice generate an antimatroid*,
  arXiv:2204.03188 (2022) (source licensed under CC BY 4.0).

## Tags

semimodular lattice, catenary, Jordan-Dedekind, lattice rank, modular pair, M-symmetry
-/

public section

namespace PaperLib

/-! ### 1. Principal Filters, Catenarity, and Interval Length Additivity -/

namespace Set.Ici

/-- Every principal filter `Set.Ici d` of an upper-semimodular lattice is upper-semimodular. -/
scoped instance instIsUpperModularLattice {L : Type*} [Lattice L] [IsUpperModularLattice L]
    (d : L) : IsUpperModularLattice (_root_.Set.Ici d) where
  covBy_sup_of_inf_covBy {a b} hab := by
    have hord :
        (_root_.Set.range (OrderEmbedding.subtype (· ∈ _root_.Set.Ici d))).OrdConnected := by
      rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]
      exact _root_.Set.ordConnected_Ici
    have hcoe : (a : L) ⊓ (b : L) ⋖ (a : L) :=
      (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ _root_.Set.Ici d))).mpr hab
    exact (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ _root_.Set.Ici d))).mp
      (covBy_sup_of_inf_covBy_left hcoe)

/-- Every principal filter `Set.Ici d` of a finite-dimensional preorder is finite-dimensional. -/
scoped instance instFiniteDimensionalOrder {L : Type*} [Preorder L] [FiniteDimensionalOrder L]
    (d : L) : FiniteDimensionalOrder (_root_.Set.Ici d) := by
  refine _root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact _root_.Order.krullDim_ne_bot_iff.mpr ⟨⟨d, le_rfl⟩⟩
  · have hle : _root_.Order.krullDim (_root_.Set.Ici d) ≤ _root_.Order.krullDim L :=
      _root_.Order.krullDim_le_of_strictMono Subtype.val (Subtype.val_strictMono _)
    intro htop
    rw [htop] at hle
    exact _root_.Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)

end Set.Ici

open scoped PaperLib.Set.Ici

namespace IsUpperModularLattice

section

private lemma intervalLength_lt_top_aux {L : Type*} [Preorder L] [FiniteDimensionalOrder L]
    (a b : L) : _root_.Order.intervalLength a b < ⊤ := by
  by_cases hab : a ≤ b
  · rw [← WithBot.coe_lt_coe, _root_.Order.coe_intervalLength hab, WithBot.coe_top]
    have hle : _root_.Order.krullDim (Set.Icc a b) ≤ _root_.Order.krullDim L :=
      _root_.Order.krullDim_le_of_strictMono Subtype.val (Subtype.val_strictMono _)
    have hne : _root_.Order.krullDim (Set.Icc a b) ≠ ⊤ := fun htop ↦
      _root_.Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique (htop ▸ hle))
    exact lt_top_iff_ne_top.mpr hne
  · simp [_root_.Order.intervalLength_of_not_le hab]

private lemma intervalLength_add_one_le_of_lt {L : Type*} [Preorder L]
    {a x b : L} (hax : a < x) (hxb : x ≤ b) :
    _root_.Order.intervalLength x b + 1 ≤ _root_.Order.intervalLength a b := by
  have hab : a ≤ b := hax.le.trans hxb
  have hne : Nonempty (Set.Icc x b) := ⟨⟨x, le_rfl, hxb⟩⟩
  have hx_eq : _root_.Order.intervalLength x b =
      ⨆ p : LTSeries (Set.Icc x b), (p.length : ℕ∞) := by
    apply WithBot.coe_injective
    rw [_root_.Order.coe_intervalLength hxb, _root_.Order.krullDim_eq_iSup_length,
      WithBot.coe_iSup (OrderTop.bddAbove _)]
  rw [hx_eq, ENat.iSup_add]
  refine iSup_le fun p ↦ ?_
  let f : Set.Icc x b → Set.Icc a b := fun y ↦ ⟨y.val, hax.le.trans y.property.1, y.property.2⟩
  have hf : StrictMono f := fun _ _ h ↦ h
  let q : LTSeries (Set.Icc a b) :=
    (LTSeries.map p f hf).cons ⟨a, le_rfl, hab⟩
      (by rw [LTSeries.head_map]; exact hax.trans_le p.head.property.1)
  have hq : (q.length : ℕ∞) ≤ _root_.Order.intervalLength a b := by
    rw [← WithBot.coe_le_coe, _root_.Order.coe_intervalLength hab]
    exact _root_.Order.LTSeries.length_le_krullDim q
  simpa [q] using hq

private lemma intervalLength_toNat_lt {L : Type*} [Preorder L] [FiniteDimensionalOrder L]
    {a x b : L} (hax : a < x) (hxb : x ≤ b) :
    (_root_.Order.intervalLength x b).toNat < (_root_.Order.intervalLength a b).toNat := by
  have h1 := intervalLength_add_one_le_of_lt hax hxb
  have hxb_ne : _root_.Order.intervalLength x b ≠ ⊤ := (intervalLength_lt_top_aux x b).ne
  have hab_ne : _root_.Order.intervalLength a b ≠ ⊤ := (intervalLength_lt_top_aux a b).ne
  rw [← ENat.natCast_toNat hxb_ne, ← ENat.natCast_toNat hab_ne] at h1
  norm_cast at h1

private lemma exists_covBy_series_aux {L : Type*} [PartialOrder L] [FiniteDimensionalOrder L]
    {a b : L} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : L × L | x ⋖ y}, s.head = a ∧ s.last = b := by
  let R : SetRel L L := {(x, y) : L × L | x < y}
  have hwflt : WellFoundedLT L := SetRel.IsWellFounded.of_finiteDimensional R
  have hwfgt : WellFoundedGT L := SetRel.IsWellFounded.of_finiteDimensional R.inv
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨RelSeries.singleton _ a, rfl, rfl⟩
  · let s0 : LTSeries L := ⟨1, ![a, b], fun i ↦ by fin_cases i; exact hlt⟩
    obtain ⟨t, i, hti, hi0, hilast⟩ := s0.exists_relSeries_covBy
    exact ⟨t, (congr_arg t hi0.symm).trans (congr_fun hti 0),
      (congr_arg t hilast.symm).trans (congr_fun hti (Fin.last 1))⟩

private lemma covBy_series_length_eq_zero_iff {L : Type*} [PartialOrder L]
    (u : RelSeries {(x, y) : L × L | x ⋖ y}) :
    u.length = 0 ↔ u.head = u.last := by
  let toLT : LTSeries L := u.map ⟨id, fun h ↦ h.lt⟩
  refine ⟨fun h ↦ congrArg u (Fin.ext (by simp [h])), fun h ↦ ?_⟩
  simpa [Fin.ext_iff, eq_comm] using congrArg Fin.val (toLT.strictMono.injective h)

private lemma covBy_series_head_le_last {L : Type*} [PartialOrder L]
    (u : RelSeries {(x, y) : L × L | x ⋖ y}) : u.head ≤ u.last :=
  LTSeries.head_le_last (u.map ⟨id, fun h ↦ h.lt⟩)

end

/-- Every finite-dimensional upper-semimodular lattice is catenary (Jordan–Dedekind chain
condition). Proven as a `theorem` rather than a global instance. -/
theorem isCatenary (L : Type*) [Lattice L] [IsUpperModularLattice L] [FiniteDimensionalOrder L] :
    TauCeti.Order.IsCatenary L := by
  refine ⟨fun a b ↦ ⟨(LTSeries.longestOf L).length, fun s _ _ ↦ s.longestOf_is_longest⟩, ?_⟩
  suffices hmain : ∀ n : ℕ, ∀ (s t : RelSeries {(x, y) : L × L | x ⋖ y}),
      s.head = t.head → s.last = t.last →
      (_root_.Order.intervalLength s.head s.last).toNat = n → s.length = t.length by
    intro s t hhead hlast
    exact hmain _ s t hhead hlast rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro s t hhead hlast hlen
  by_cases hs0 : s.length = 0
  · have htl : t.head = t.last := hhead.symm.trans
      (((covBy_series_length_eq_zero_iff s).mp hs0).trans hlast)
    exact hs0.trans ((covBy_series_length_eq_zero_iff t).mpr htl).symm
  · by_cases ht0 : t.length = 0
    · have hsl : s.head = s.last := hhead.trans
        (((covBy_series_length_eq_zero_iff t).mp ht0).trans hlast.symm)
      exact ((covBy_series_length_eq_zero_iff s).mpr hsl).trans ht0.symm
    · let a := s.head
      let b := s.last
      let s' := s.tail hs0
      let t' := t.tail ht0
      let x₁ := s'.head
      let y₁ := t'.head
      have hax : a ⋖ x₁ := by
        have hstep := s.step ⟨0, Nat.pos_of_ne_zero hs0⟩
        have hidx : (Fin.succ ⟨0, Nat.pos_of_ne_zero hs0⟩ : Fin (s.length + 1)) = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < s.length + 1 by omega)])
        rw [hidx] at hstep
        simpa [a, x₁, s', RelSeries.head_tail, RelSeries.apply_zero] using hstep
      have hay : a ⋖ y₁ := by
        have hstep := t.step ⟨0, Nat.pos_of_ne_zero ht0⟩
        have hidx : (Fin.succ ⟨0, Nat.pos_of_ne_zero ht0⟩ : Fin (t.length + 1)) = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < t.length + 1 by omega)])
        rw [hidx] at hstep
        simpa [a, y₁, t', RelSeries.head_tail, RelSeries.apply_zero, hhead] using hstep
      have hxb : x₁ ≤ b := by
        simpa [x₁, b, s', RelSeries.last_tail] using covBy_series_head_le_last s'
      have hyb : y₁ ≤ b := by
        simpa [y₁, b, t', RelSeries.last_tail, hlast] using covBy_series_head_le_last t'
      have hxlt : (_root_.Order.intervalLength x₁ b).toNat < n := by
        simpa [a, b, hlen] using intervalLength_toNat_lt hax.lt hxb
      have hylt : (_root_.Order.intervalLength y₁ b).toNat < n := by
        simpa [a, b, hlen] using intervalLength_toNat_lt hay.lt hyb
      have hlen_s : s.length = s'.length + 1 := by simp [s']; omega
      have hlen_t : t.length = t'.length + 1 := by simp [t']; omega
      by_cases hxy : x₁ = y₁
      · have hst' := ih _ hxlt s' t' hxy (by simp [s', t', hlast])
          (by simp [x₁, b, s', RelSeries.last_tail])
        omega
      · have hinf_eq : x₁ ⊓ y₁ = a := by
          rcases hax.eq_or_eq (le_inf hax.le hay.le) inf_le_left with h | h
          · exact h
          · exfalso
            have hle : x₁ ≤ y₁ := inf_eq_left.mp h
            rcases hay.eq_or_eq hax.le hle with h' | h'
            · exact hax.ne h'.symm
            · exact hxy h'
        have hx_cov : x₁ ⋖ x₁ ⊔ y₁ :=
          covBy_sup_of_inf_covBy_right (hinf_eq.symm ▸ hay)
        have hy_cov : y₁ ⋖ x₁ ⊔ y₁ :=
          covBy_sup_of_inf_covBy_left (hinf_eq.symm ▸ hax)
        obtain ⟨u, hu_head, hu_last⟩ := exists_covBy_series_aux (sup_le hxb hyb)
        let u₁ : RelSeries {(x, y) : L × L | x ⋖ y} :=
          u.cons x₁ (by rw [hu_head]; exact hx_cov)
        let u₂ : RelSeries {(x, y) : L × L | x ⋖ y} :=
          u.cons y₁ (by rw [hu_head]; exact hy_cov)
        have hs'u₁ := ih _ hxlt s' u₁ (by simp [u₁, x₁])
          (by simp [u₁, b, s', hu_last]) (by simp [x₁, b, s', RelSeries.last_tail])
        have ht'u₂ := ih _ hylt t' u₂ (by simp [u₂, y₁])
          (by simp [u₂, b, t', hu_last, hlast])
          (by simp [y₁, b, t', RelSeries.last_tail, hlast])
        have hu12 : u₁.length = u₂.length := by simp [u₁, u₂]
        omega

section

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] [FiniteDimensionalOrder L]

/-- In a finite-dimensional upper-semimodular lattice, any two comparable elements are joined by
a saturated covering chain. -/
theorem exists_covBy_series {a b : L} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : L × L | x ⋖ y}, s.head = a ∧ s.last = b := by
  have := isCatenary L
  exact TauCeti.Order.IsCatenary.exists_covBy_series hab

/-- Every closed interval in a finite-dimensional upper-semimodular lattice has finite
`Order.intervalLength`. -/
theorem intervalLength_lt_top (a b : L) : _root_.Order.intervalLength a b < ⊤ := by
  by_cases hab : a ≤ b
  · have hcat := (TauCeti.Order.isCatenary_iff_krullDim_Icc_add.mp (isCatenary L)).1 a b hab
    rw [← WithBot.coe_lt_coe, _root_.Order.coe_intervalLength hab, WithBot.coe_top]
    exact lt_top_iff_ne_top.mpr hcat
  · simp [_root_.Order.intervalLength_of_not_le hab]

/-- Jordan–Dedekind additivity of `Order.intervalLength` on a finite-dimensional upper-semimodular
lattice: for `a ≤ b ≤ c`, `Order.intervalLength a c = Order.intervalLength a b +
Order.intervalLength b c`. -/
theorem intervalLength_eq_add {a b c : L} (hab : a ≤ b) (hbc : b ≤ c) :
    _root_.Order.intervalLength a c =
      _root_.Order.intervalLength a b + _root_.Order.intervalLength b c := by
  have hadd := (TauCeti.Order.isCatenary_iff_krullDim_Icc_add.mp (isCatenary L)).2 a b c hab hbc
  apply WithBot.coe_injective
  rw [_root_.Order.coe_intervalLength (hab.trans hbc), WithBot.coe_add,
    _root_.Order.coe_intervalLength hab, _root_.Order.coe_intervalLength hbc, hadd]

/-- Characterization of the covering relation in a finite-dimensional upper-semimodular lattice
via `Order.intervalLength`: `a ⋖ b ↔ a ≤ b ∧ Order.intervalLength a b = 1`. -/
theorem covBy_iff_intervalLength_eq_one {a b : L} :
    a ⋖ b ↔ a ≤ b ∧ _root_.Order.intervalLength a b = 1 := by
  refine ⟨fun hab ↦ ⟨hab.le, ?_⟩, fun ⟨hab, hlen⟩ ↦ ?_⟩
  · apply WithBot.coe_injective
    rw [_root_.Order.coe_intervalLength hab.le, hab.krullDim_Icc, WithBot.coe_one]
  · refine ⟨hab.lt_of_ne ?_, fun c hac hcb ↦ ?_⟩
    · rintro rfl
      simp at hlen
    · have hadd := intervalLength_eq_add hac.le hcb.le
      rw [hlen] at hadd
      have hc₁ : 1 ≤ _root_.Order.intervalLength a c := by
        rw [← WithBot.coe_le_coe, _root_.Order.coe_intervalLength hac.le, WithBot.coe_one,
          _root_.Order.one_le_krullDim_iff]
        exact ⟨⟨a, le_rfl, hac.le⟩, ⟨c, hac.le, le_rfl⟩, hac⟩
      have hc₂ : 1 ≤ _root_.Order.intervalLength c b := by
        rw [← WithBot.coe_le_coe, _root_.Order.coe_intervalLength hcb.le, WithBot.coe_one,
          _root_.Order.one_le_krullDim_iff]
        exact ⟨⟨c, le_rfl, hcb.le⟩, ⟨b, hcb.le, le_rfl⟩, hcb⟩
      have htwo : (2 : ℕ∞) ≤ 1 := by
        calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
          _ ≤ _root_.Order.intervalLength a c +
              _root_.Order.intervalLength c b := add_le_add hc₁ hc₂
          _ = 1 := hadd.symm
      exact absurd htwo (by decide)

end

end IsUpperModularLattice

/-! ### 2. Height, Rank, and the Semimodularity Inequality -/

namespace Order

section

/-- Every element of a finite-dimensional preorder has finite `Order.height`. -/
theorem height_lt_top {L : Type*} [Preorder L] [FiniteDimensionalOrder L] (a : L) :
    _root_.Order.height a < ⊤ := by
  rw [← WithBot.coe_lt_coe]
  exact lt_of_le_of_lt (_root_.Order.height_le_krullDim a)
    (by simpa using _root_.Order.krullDim_ne_top_of_finiteDimensionalOrder.lt_top)

/-- Every element of a finite-dimensional preorder has `Order.height ≠ ⊤`. -/
theorem height_ne_top {L : Type*} [Preorder L] [FiniteDimensionalOrder L] (a : L) :
    _root_.Order.height a ≠ ⊤ :=
  (height_lt_top a).ne

/-- The `ℕ`-valued rank function of a preorder, defined as `(Order.height a).toNat`. -/
@[expose]
noncomputable def rank {L : Type*} [Preorder L] (a : L) : ℕ :=
  (_root_.Order.height a).toNat

/-- Definitional formula for `PaperLib.Order.rank`. -/
lemma rank_def {L : Type*} [Preorder L] (a : L) :
    rank a = (_root_.Order.height a).toNat :=
  rfl

/-- In a finite-dimensional preorder, coercing `PaperLib.Order.rank a` to `ℕ∞` recovers
`Order.height a`. -/
@[simp, grind =]
theorem coe_rank {L : Type*} [Preorder L] [FiniteDimensionalOrder L] (a : L) :
    (rank a : ℕ∞) = _root_.Order.height a :=
  ENat.natCast_toNat (height_ne_top a)

/-- The bottom element of a preorder with bottom has `PaperLib.Order.rank` equal to `0`. -/
@[simp]
theorem rank_bot {L : Type*} [Preorder L] [OrderBot L] :
    rank (⊥ : L) = 0 := by
  simp [rank_def]

/-- In a finite-dimensional preorder, `PaperLib.Order.rank` is strictly monotone. -/
@[gcongr]
theorem rank_strictMono {L : Type*} [Preorder L] [FiniteDimensionalOrder L] :
    StrictMono (rank : L → ℕ) := by
  intro a b hab
  rw [← ENat.natCast_lt_natCast, coe_rank, coe_rank]
  exact _root_.Order.height_strictMono hab (height_lt_top a)

/-- In a finite-dimensional preorder, `PaperLib.Order.rank` is monotone. -/
@[gcongr]
theorem rank_mono {L : Type*} [Preorder L] [FiniteDimensionalOrder L] :
    Monotone (rank : L → ℕ) := by
  intro a b hab
  rw [← ENat.natCast_le_natCast, coe_rank, coe_rank]
  exact _root_.Order.height_mono hab

/-- In a finite-dimensional preorder with top, `PaperLib.Order.rank a ≤ PaperLib.Order.rank ⊤` for
all `a`. -/
theorem rank_le_rank_top {L : Type*} [Preorder L] [OrderTop L] [FiniteDimensionalOrder L]
    (a : L) : rank a ≤ rank (⊤ : L) :=
  rank_mono le_top

end

section

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] [FiniteDimensionalOrder L]

private lemma intervalLength_sup_le_of_covBy_series
    (s : RelSeries {(x, y) : L × L | x ⋖ y}) (b : L) :
    _root_.Order.intervalLength (s.head ⊔ b) (s.last ⊔ b) ≤ s.length := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons p x hx ih =>
    simp only [RelSeries.head_cons, RelSeries.last_cons, RelSeries.cons_length, Nat.cast_add,
      Nat.cast_one]
    have hle : p.head ⊔ b ≤ p.last ⊔ b :=
      sup_le_sup_right (LTSeries.head_le_last (p.map ⟨id, fun h ↦ h.lt⟩)) b
    rcases ModularLattice.sup_eq_or_covBy_of_covBy hx b with hsup | hcov
    · rw [hsup]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
    · rw [IsUpperModularLattice.intervalLength_eq_add hcov.le hle,
        (IsUpperModularLattice.covBy_iff_intervalLength_eq_one.mp hcov).2, add_comm 1]
      exact add_le_add_left ih 1

private lemma intervalLength_sup_le_intervalLength_inf (a b : L) :
    _root_.Order.intervalLength b (a ⊔ b) ≤ _root_.Order.intervalLength (a ⊓ b) a := by
  obtain ⟨s, hsa, hsb⟩ := IsUpperModularLattice.exists_covBy_series (inf_le_left : a ⊓ b ≤ a)
  have hcat := IsUpperModularLattice.isCatenary L
  have hdim : _root_.Order.krullDim (_root_.Set.Icc (a ⊓ b) a) = (s.length : WithBot ℕ∞) := by
    rw [← hsa, ← hsb]
    exact hcat.krullDim_Icc_eq_length s
  have hlen : _root_.Order.intervalLength (a ⊓ b) a = s.length := by
    apply WithBot.coe_injective
    rw [_root_.Order.coe_intervalLength inf_le_left, hdim, WithBot.coe_natCast]
  have hstep := intervalLength_sup_le_of_covBy_series s b
  rw [hsa, hsb, sup_eq_right.mpr inf_le_right, ← hlen] at hstep
  exact hstep

end

section

variable {L : Type*} [Lattice L] [OrderBot L] [IsUpperModularLattice L] [FiniteDimensionalOrder L]

/-- In a finite-dimensional upper-semimodular lattice with bottom, `Order.height b` decomposes as
`Order.height a + Order.intervalLength a b` whenever `a ≤ b`. -/
theorem height_eq_height_add_intervalLength {a b : L} (hab : a ≤ b) :
    _root_.Order.height b = _root_.Order.height a + _root_.Order.intervalLength a b := by
  simp only [← _root_.Order.intervalLength_bot_eq_height]
  exact IsUpperModularLattice.intervalLength_eq_add bot_le hab

/-- In a finite-dimensional upper-semimodular lattice with bottom, `PaperLib.Order.rank b`
decomposes as `PaperLib.Order.rank a + (Order.intervalLength a b).toNat` whenever `a ≤ b`. -/
theorem rank_eq_rank_add_intervalLength {a b : L} (hab : a ≤ b) :
    rank b = rank a + (_root_.Order.intervalLength a b).toNat := by
  have h := height_eq_height_add_intervalLength hab
  have hne : _root_.Order.intervalLength a b ≠ ⊤ :=
    (IsUpperModularLattice.intervalLength_lt_top a b).ne
  rw [← coe_rank b, ← coe_rank a, ← ENat.natCast_toNat hne] at h
  exact_mod_cast h

/-- Covering characterization via `PaperLib.Order.rank`: `a ⋖ b ↔ a ≤ b ∧ rank b = rank a + 1`. -/
theorem covBy_iff_le_and_rank_eq_add_one {a b : L} :
    a ⋖ b ↔ a ≤ b ∧ rank b = rank a + 1 := by
  rw [IsUpperModularLattice.covBy_iff_intervalLength_eq_one]
  refine ⟨fun ⟨hab, hlen⟩ ↦ ⟨hab, by rw [rank_eq_rank_add_intervalLength hab, hlen]; simp⟩,
    fun ⟨hab, _hrank⟩ ↦ ⟨hab, ?_⟩⟩
  have hadd := rank_eq_rank_add_intervalLength hab
  have htoNat : (_root_.Order.intervalLength a b).toNat = 1 := by omega
  have hne : _root_.Order.intervalLength a b ≠ ⊤ :=
    (IsUpperModularLattice.intervalLength_lt_top a b).ne
  rw [← ENat.natCast_toNat hne, htoNat, Nat.cast_one]

/-- Semimodularity inequality for `Order.height` in a finite-dimensional upper-semimodular
lattice with bottom: `Order.height (a ⊔ b) + Order.height (a ⊓ b) ≤ Order.height a +
Order.height b`. -/
theorem height_sup_add_height_inf_le (a b : L) :
    _root_.Order.height (a ⊔ b) + _root_.Order.height (a ⊓ b) ≤
      _root_.Order.height a + _root_.Order.height b := by
  calc _root_.Order.height (a ⊔ b) + _root_.Order.height (a ⊓ b)
      = (_root_.Order.height b + _root_.Order.intervalLength b (a ⊔ b)) +
          _root_.Order.height (a ⊓ b) := by
          rw [height_eq_height_add_intervalLength le_sup_right]
    _ ≤ (_root_.Order.height b + _root_.Order.intervalLength (a ⊓ b) a) +
          _root_.Order.height (a ⊓ b) := by
          gcongr
          exact intervalLength_sup_le_intervalLength_inf a b
    _ = (_root_.Order.height (a ⊓ b) + _root_.Order.intervalLength (a ⊓ b) a) +
          _root_.Order.height b := by
          ac_rfl
    _ = _root_.Order.height a + _root_.Order.height b := by
          rw [← height_eq_height_add_intervalLength (a := a ⊓ b) (b := a) inf_le_left]

/-- Semimodularity inequality for `PaperLib.Order.rank` in a finite-dimensional upper-semimodular
lattice with bottom: `rank (a ⊔ b) + rank (a ⊓ b) ≤ rank a + rank b`. -/
theorem rank_sup_add_rank_inf_le (a b : L) :
    rank (a ⊔ b) + rank (a ⊓ b) ≤ rank a + rank b := by
  have h := height_sup_add_height_inf_le a b
  rw [← coe_rank (a ⊔ b), ← coe_rank (a ⊓ b), ← coe_rank a, ← coe_rank b] at h
  exact_mod_cast h

/-- Rank in a principal filter `Set.Ici d` satisfies `rank (x : L) = rank d + rank x`. -/
theorem rank_coe_ici (d : L) (x : _root_.Set.Ici d) :
    rank (x : L) = rank d + rank x := by
  rw [rank_eq_rank_add_intervalLength x.property]
  congr 1
  have hlen : _root_.Order.intervalLength d (x : L) = _root_.Order.height x := by
    apply WithBot.coe_injective
    rw [_root_.Order.coe_intervalLength x.property, _root_.Order.height_eq_krullDim_Iic]
    refine (_root_.Order.krullDim_eq_of_orderIso ?_).symm
    exact
      { toFun := fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
        invFun := fun z ↦ ⟨⟨z.val, z.property.1⟩, z.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  rw [hlen, rank_def]

end

/-! ### 3. Modular Pairs (`PaperLib.Order.IsModularPair`) and M-Symmetry -/

section

/-- A pair `(p, q)` in a lattice `L` is a *modular pair* if `(x ⊔ p) ⊓ q = x ⊔ (p ⊓ q)` holds
for all `x ≤ q`. -/
def IsModularPair {L : Type*} [Lattice L] (p q : L) : Prop :=
  ∀ x : L, x ≤ q → (x ⊔ p) ⊓ q = x ⊔ (p ⊓ q)

/-- Definitional characterization of `PaperLib.Order.IsModularPair`. -/
lemma isModularPair_def {L : Type*} [Lattice L] (p q : L) :
    IsModularPair p q ↔ ∀ x : L, x ≤ q → (x ⊔ p) ⊓ q = x ⊔ (p ⊓ q) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Order.IsModularPair`. -/
@[grind =]
lemma isModularPair_iff {L : Type*} [Lattice L] (p q : L) :
    IsModularPair p q ↔ ∀ x : L, x ≤ q → (x ⊔ p) ⊓ q = x ⊔ (p ⊓ q) :=
  Iff.rfl

section

variable {L : Type*} [Lattice L]

/-- Evaluation of `PaperLib.Order.IsModularPair p q` at `x ≤ q`. -/
theorem IsModularPair.apply {p q x : L} (h : IsModularPair p q) (hx : x ≤ q) :
    (x ⊔ p) ⊓ q = x ⊔ (p ⊓ q) :=
  h x hx

/-- Every element forms a modular pair with itself. -/
theorem isModularPair_self (p : L) : IsModularPair p p := by
  intro x hx
  rw [inf_idem, sup_eq_right.mpr hx, inf_idem]

/-- Any pair `(p, q)` with `p ≤ q` is a modular pair. -/
theorem isModularPair_of_le {p q : L} (hpq : p ≤ q) : IsModularPair p q := by
  intro x hx
  rw [inf_eq_left.mpr (sup_le hx hpq), inf_eq_left.mpr hpq]

/-- Any pair `(p, q)` with `q ≤ p` is a modular pair. -/
theorem isModularPair_of_ge {p q : L} (hqp : q ≤ p) : IsModularPair p q := by
  intro x hx
  rw [sup_eq_right.mpr (hx.trans hqp), inf_eq_right.mpr hqp, sup_eq_right.mpr hx]

/-- The bottom element forms a modular pair on the left with every element. -/
theorem isModularPair_bot_left [OrderBot L] (q : L) : IsModularPair (⊥ : L) q :=
  isModularPair_of_le bot_le

/-- The bottom element forms a modular pair on the right with every element. -/
theorem isModularPair_bot_right [OrderBot L] (p : L) : IsModularPair p (⊥ : L) :=
  isModularPair_of_ge bot_le

/-- The top element forms a modular pair on the left with every element. -/
theorem isModularPair_top_left [OrderTop L] (q : L) : IsModularPair (⊤ : L) q :=
  isModularPair_of_ge le_top

/-- The top element forms a modular pair on the right with every element. -/
theorem isModularPair_top_right [OrderTop L] (p : L) : IsModularPair p (⊤ : L) :=
  isModularPair_of_le le_top

/-- In a modular lattice, every pair of elements is modular. -/
theorem isModularPair_of_isModularLattice [IsModularLattice L] (p q : L) :
    IsModularPair p q :=
  fun _ hx ↦ sup_inf_assoc_of_le p hx

/-- Every element forms a modular pair on the left with an atom on the right (in any lattice with
bottom). -/
theorem isModularPair_of_isAtom_right [OrderBot L] {p q : L} (hq : IsAtom q) :
    IsModularPair p q := by
  intro x hx
  rcases hq.le_iff.mp hx with rfl | hxq
  · simp
  · rw [hxq, inf_eq_right.mpr (le_sup_left : q ≤ q ⊔ p), sup_eq_left.mpr inf_le_right]

/-- Canonical order embedding `[p ⊓ q, q] ↪o [p, p ⊔ q]` induced by `x ↦ x ⊔ p` for a modular
pair `(p, q)`. -/
@[expose]
def IsModularPair.iccOrderEmbeddingIcc {p q : L} (h : IsModularPair p q) :
    _root_.Set.Icc (p ⊓ q) q ↪o _root_.Set.Icc p (p ⊔ q) where
  toFun x := ⟨x.val ⊔ p, le_sup_right, sup_le (x.property.2.trans le_sup_right) le_sup_left⟩
  inj' x y heq := by
    have h1 : (x.val ⊔ p) ⊓ q = (y.val ⊔ p) ⊓ q := congrArg (· ⊓ q) (Subtype.ext_iff.mp heq)
    rw [h.apply x.property.2, h.apply y.property.2, sup_eq_left.mpr x.property.1, sup_eq_left.mpr
        y.property.1] at h1
    exact Subtype.ext h1
  map_rel_iff' {x y} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ sup_le_sup_right (Subtype.coe_le_coe.mpr hle) p⟩
    have h1 : (x.val ⊔ p) ⊓ q ≤ (y.val ⊔ p) ⊓ q := inf_le_inf_right q hle
    rw [h.apply x.property.2, h.apply y.property.2, sup_eq_left.mpr x.property.1, sup_eq_left.mpr
        y.property.1] at h1
    exact h1

/-- Coercion to `L` commutes with `PaperLib.Order.IsModularPair.iccOrderEmbeddingIcc`. -/
@[simp, grind =]
lemma IsModularPair.coe_iccOrderEmbeddingIcc {p q : L} (h : IsModularPair p q)
    (x : _root_.Set.Icc (p ⊓ q) q) :
    (h.iccOrderEmbeddingIcc x : L) = (x : L) ⊔ p :=
  rfl

/-- For a disjoint modular pair `(p, q)` (`p ⊓ q = ⊥`) and `x ≤ q`, `(p ⊔ x) ⊓ q = x`. -/
theorem IsModularPair.inf_sup_eq_self [OrderBot L] {p q x : L} (h : IsModularPair p q)
    (hinf : p ⊓ q = ⊥) (hx : x ≤ q) : (p ⊔ x) ⊓ q = x := by
  rw [sup_comm, h.apply hx, hinf, sup_bot_eq]

/-- For a disjoint modular pair `(p, q)` (`p ⊓ q = ⊥`), `x ↦ p ⊔ x` is strictly monotone on
`Set.Iic q`. -/
theorem IsModularPair.sup_strictMonoOn_Iic [OrderBot L] {p q : L} (h : IsModularPair p q)
    (hinf : p ⊓ q = ⊥) : StrictMonoOn (fun x ↦ p ⊔ x) (_root_.Set.Iic q) := by
  intro x hx y hy hxy
  refine (sup_le_sup_left hxy.le p).lt_of_ne fun heq ↦ hxy.ne ?_
  have h1 := congrArg (· ⊓ q) heq
  rwa [h.inf_sup_eq_self hinf hx, h.inf_sup_eq_self hinf hy] at h1

/-- Canonical order embedding `Set.Iic q ↪o Set.Icc p (p ⊔ q)` induced by `x ↦ p ⊔ x` for a
disjoint modular pair `(p, q)`. -/
@[expose]
def IsModularPair.iicOrderEmbeddingIcc [OrderBot L] {p q : L} (h : IsModularPair p q)
    (hinf : p ⊓ q = ⊥) : _root_.Set.Iic q ↪o _root_.Set.Icc p (p ⊔ q) where
  toFun x := ⟨p ⊔ x.val, le_sup_left, sup_le le_sup_left (x.property.trans le_sup_right)⟩
  inj' x y heq := by
    have h1 := congrArg (· ⊓ q) (Subtype.ext_iff.mp heq)
    rw [h.inf_sup_eq_self hinf x.property, h.inf_sup_eq_self hinf y.property] at h1
    exact Subtype.ext h1
  map_rel_iff' {x y} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ sup_le_sup_left (Subtype.coe_le_coe.mpr hle) p⟩
    have h1 : (p ⊔ x.val) ⊓ q ≤ (p ⊔ y.val) ⊓ q := inf_le_inf_right q hle
    rwa [h.inf_sup_eq_self hinf x.property, h.inf_sup_eq_self hinf y.property] at h1

/-- Coercion to `L` commutes with `PaperLib.Order.IsModularPair.iicOrderEmbeddingIcc`. -/
@[simp, grind =]
lemma IsModularPair.coe_iicOrderEmbeddingIcc [OrderBot L] {p q : L} (h : IsModularPair p q)
    (hinf : p ⊓ q = ⊥) (x : _root_.Set.Iic q) :
    (h.iicOrderEmbeddingIcc hinf x : L) = p ⊔ (x : L) :=
  rfl

/-- In an upper-semimodular lattice with bottom, if `p` is an atom not below `q`, then `x ⋖ p ⊔ x`
for every `x ≤ q`. -/
theorem covBy_sup_of_isAtom [OrderBot L] [IsUpperModularLattice L] {p q x : L}
    (hp : IsAtom p) (hpq : ¬ p ≤ q) (hx : x ≤ q) : x ⋖ p ⊔ x := by
  have hpx : p ⊓ x = ⊥ := by
    rcases hp.le_iff.mp (inf_le_left : p ⊓ x ≤ p) with h | h
    · exact h
    · exfalso
      exact hpq ((inf_eq_left.mp h).trans hx)
  exact covBy_sup_of_inf_covBy_left (hpx.symm ▸ hp.bot_covBy)

/-- In an upper-semimodular lattice with bottom, for a disjoint modular pair `(p, q)`, `x ↦ p ⊔ x`
preserves covering within `Set.Iic q`. -/
theorem IsModularPair.sup_covBy_sup [OrderBot L] [IsUpperModularLattice L] {p q x y : L}
    (h : IsModularPair p q) (hinf : p ⊓ q = ⊥) (hx : x ≤ q) (hy : y ≤ q) (hxy : x ⋖ y) :
    p ⊔ x ⋖ p ⊔ y := by
  rcases ModularLattice.sup_eq_or_covBy_of_covBy hxy p with heq | hcov
  · exfalso
    have h1 : p ⊔ x = p ⊔ y := by rw [sup_comm p x, sup_comm p y, heq]
    exact (h.sup_strictMonoOn_Iic hinf hx hy hxy.lt).ne h1
  · rwa [sup_comm x p, sup_comm y p] at hcov

end

section

variable {L : Type*} [Lattice L] [OrderBot L] [IsUpperModularLattice L] [FiniteDimensionalOrder L]

/-- Characterization of modular pairs in a finite-dimensional upper-semimodular lattice:
`IsModularPair p q ↔ rank (p ⊔ q) + rank (p ⊓ q) = rank p + rank q`. -/
theorem isModularPair_iff_rank_add {p q : L} :
    IsModularPair p q ↔ rank (p ⊔ q) + rank (p ⊓ q) = rank p + rank q := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · apply le_antisymm (rank_sup_add_rank_inf_le p q)
    have hk := _root_.Order.krullDim_le_of_orderEmbedding h.iccOrderEmbeddingIcc
    rw [← _root_.Order.coe_intervalLength inf_le_right,
      ← _root_.Order.coe_intervalLength le_sup_left, WithBot.coe_le_coe] at hk
    have hne1 : _root_.Order.intervalLength (p ⊓ q) q ≠ ⊤ :=
      (IsUpperModularLattice.intervalLength_lt_top _ _).ne
    have hne2 : _root_.Order.intervalLength p (p ⊔ q) ≠ ⊤ :=
      (IsUpperModularLattice.intervalLength_lt_top _ _).ne
    have hle : (_root_.Order.intervalLength (p ⊓ q) q).toNat ≤
        (_root_.Order.intervalLength p (p ⊔ q)).toNat := by
      rw [← ENat.natCast_toNat hne1, ← ENat.natCast_toNat hne2] at hk
      exact_mod_cast hk
    have hq := rank_eq_rank_add_intervalLength (inf_le_right : p ⊓ q ≤ q)
    have hpq := rank_eq_rank_add_intervalLength (le_sup_left : p ≤ p ⊔ q)
    omega
  · have hle : x ⊔ (p ⊓ q) ≤ (x ⊔ p) ⊓ q :=
      le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hx inf_le_right)
    by_contra hne
    have hlt : x ⊔ (p ⊓ q) < (x ⊔ p) ⊓ q := hle.lt_of_ne (Ne.symm hne)
    have hrank_lt := rank_strictMono hlt
    have h1 := rank_sup_add_rank_inf_le (x ⊔ p) q
    have hsup1 : (x ⊔ p) ⊔ q = p ⊔ q := by
      rw [sup_assoc, sup_comm p q, ← sup_assoc, sup_eq_right.mpr hx, sup_comm]
    rw [hsup1] at h1
    have h2 := rank_sup_add_rank_inf_le (x ⊔ (p ⊓ q)) p
    have hsup2 : (x ⊔ (p ⊓ q)) ⊔ p = x ⊔ p := by
      rw [sup_assoc, sup_eq_right.mpr (inf_le_left : p ⊓ q ≤ p)]
    have hinf2 : (x ⊔ (p ⊓ q)) ⊓ p = p ⊓ q := by
      refine le_antisymm ?_ (le_inf le_sup_right inf_le_left)
      exact (inf_le_inf_right p (sup_le hx inf_le_right)).trans (by rw [inf_comm])
    rw [hsup2, hinf2] at h2
    omega

/-- M-symmetry in finite-dimensional upper-semimodular lattices:
`IsModularPair p q ↔ IsModularPair q p`. -/
theorem isModularPair_comm {p q : L} : IsModularPair p q ↔ IsModularPair q p := by
  simp only [isModularPair_iff_rank_add, sup_comm, inf_comm, add_comm]

/-- M-symmetry in finite-dimensional upper-semimodular lattices:
`IsModularPair p q → IsModularPair q p`. -/
theorem IsModularPair.symm {p q : L} (h : IsModularPair p q) : IsModularPair q p :=
  isModularPair_comm.mp h

/-- Every atom forms a modular pair on the left with every element in a finite-dimensional
upper-semimodular lattice. -/
theorem isModularPair_of_isAtom_left {p q : L} (hp : IsAtom p) : IsModularPair p q :=
  (isModularPair_of_isAtom_right hp).symm

end

end

end Order

namespace Set.Ici

/-- Modular pairs in a principal filter `Set.Ici d` of a finite-dimensional upper-semimodular
lattice coincide with modular pairs in the ambient lattice. -/
theorem isModularPair_coe_iff {L : Type*} [Lattice L] [OrderBot L] [IsUpperModularLattice L]
    [FiniteDimensionalOrder L] {d : L} {p q : _root_.Set.Ici d} :
    Order.IsModularPair p q ↔ Order.IsModularPair (p : L) (q : L) := by
  rw [Order.isModularPair_iff_rank_add, Order.isModularPair_iff_rank_add]
  have h1 := Order.rank_coe_ici d (p ⊔ q)
  have h2 := Order.rank_coe_ici d (p ⊓ q)
  have h3 := Order.rank_coe_ici d p
  have h4 := Order.rank_coe_ici d q
  rw [_root_.Set.Ici.coe_sup] at h1
  rw [_root_.Set.Ici.coe_inf] at h2
  omega

end Set.Ici

/-! ### 4. Concrete Non-Modular Upper-Semimodular Witness (`PaperLib.Order.SevenSemimodular`) -/

namespace Order

/-- The standard 7-element non-modular upper-semimodular lattice $S_7$, with bottom `bot`, two
atoms `a, b`, three coatoms `u, v, w` (`a < u, v` and `b < v, w`), and top `top`. -/
inductive SevenSemimodular : Type
  /-- Bottom element $0$. -/
  | bot : SevenSemimodular
  /-- Left atom $a$ (`bot ⋖ a`, `a ⋖ u`, `a ⋖ v`). -/
  | a : SevenSemimodular
  /-- Right atom $b$ (`bot ⋖ b`, `b ⋖ v`, `b ⋖ w`). -/
  | b : SevenSemimodular
  /-- Left coatom $u$ (`a ⋖ u`, `u ⋖ top`). -/
  | u : SevenSemimodular
  /-- Middle coatom $v = a \sqcup b$ (`a ⋖ v`, `b ⋖ v`, `v ⋖ top`). -/
  | v : SevenSemimodular
  /-- Right coatom $w$ (`b ⋖ w`, `w ⋖ top`). -/
  | w : SevenSemimodular
  /-- Top element $1$. -/
  | top : SevenSemimodular

namespace SevenSemimodular

/-- Computable decidable equality on `PaperLib.Order.SevenSemimodular`. -/
instance instDecidableEq : DecidableEq SevenSemimodular
  | .bot, .bot => isTrue rfl
  | .a, .a => isTrue rfl
  | .b, .b => isTrue rfl
  | .u, .u => isTrue rfl
  | .v, .v => isTrue rfl
  | .w, .w => isTrue rfl
  | .top, .top => isTrue rfl
  | .bot, .a | .bot, .b | .bot, .u | .bot, .v | .bot, .w | .bot, .top
  | .a, .bot | .a, .b | .a, .u | .a, .v | .a, .w | .a, .top
  | .b, .bot | .b, .a | .b, .u | .b, .v | .b, .w | .b, .top
  | .u, .bot | .u, .a | .u, .b | .u, .v | .u, .w | .u, .top
  | .v, .bot | .v, .a | .v, .b | .v, .u | .v, .w | .v, .top
  | .w, .bot | .w, .a | .w, .b | .w, .u | .w, .v | .w, .top
  | .top, .bot | .top, .a | .top, .b | .top, .u | .top, .v | .top, .w =>
    isFalse (fun h ↦ nomatch h)

/-- Boolean decision procedure for `≤` on `PaperLib.Order.SevenSemimodular`. -/
@[expose]
def leBool : SevenSemimodular → SevenSemimodular → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .u | .a, .v => true
  | .b, .b | .b, .v | .b, .w => true
  | .u, .u | .v, .v | .w, .w => true
  | _, _ => false

/-- Join operation on `PaperLib.Order.SevenSemimodular`. -/
@[expose]
def supOp : SevenSemimodular → SevenSemimodular → SevenSemimodular
  | .bot, x | x, .bot => x
  | .top, _ | _, .top => .top
  | .a, .a => .a
  | .a, .b | .b, .a => .v
  | .a, .u | .u, .a => .u
  | .a, .v | .v, .a => .v
  | .b, .b => .b
  | .b, .v | .v, .b => .v
  | .b, .w | .w, .b => .w
  | .u, .u => .u
  | .v, .v => .v
  | .w, .w => .w
  | _, _ => .top

/-- Meet operation on `PaperLib.Order.SevenSemimodular`. -/
@[expose]
def infOp : SevenSemimodular → SevenSemimodular → SevenSemimodular
  | .top, x | x, .top => x
  | .bot, _ | _, .bot => .bot
  | .u, .u => .u
  | .u, .v | .v, .u => .a
  | .u, .a | .a, .u => .a
  | .v, .v => .v
  | .v, .w | .w, .v => .b
  | .v, .a | .a, .v => .a
  | .v, .b | .b, .v => .b
  | .w, .w => .w
  | .w, .b | .b, .w => .b
  | .a, .a => .a
  | .b, .b => .b
  | _, _ => .bot

/-- Canonical partial order on `PaperLib.Order.SevenSemimodular`. -/
instance instPartialOrder : PartialOrder SevenSemimodular where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Computable decidability of `≤` on `PaperLib.Order.SevenSemimodular`. -/
instance instDecidableLE : DecidableRel (· ≤ · : SevenSemimodular → SevenSemimodular → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Computable decidability of `<` on `PaperLib.Order.SevenSemimodular`. -/
instance instDecidableLT : DecidableRel (· < · : SevenSemimodular → SevenSemimodular → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true ∧ ¬ leBool y x = true))

/-- Definitional characterization of `≤` on `PaperLib.Order.SevenSemimodular`. -/
@[grind =]
lemma le_iff (x y : SevenSemimodular) : x ≤ y ↔ leBool x y = true :=
  Iff.rfl

/-- Canonical bounded order on `PaperLib.Order.SevenSemimodular`. -/
instance instBoundedOrder : BoundedOrder SevenSemimodular where
  bot := .bot
  bot_le x := by cases x <;> rfl
  top := .top
  le_top x := by cases x <;> rfl

/-- `(⊥ : PaperLib.Order.SevenSemimodular)` equals `PaperLib.Order.SevenSemimodular.bot`. -/
@[simp, grind =]
lemma bot_eq : (⊥ : SevenSemimodular) = .bot := rfl

/-- `(⊤ : PaperLib.Order.SevenSemimodular)` equals `PaperLib.Order.SevenSemimodular.top`. -/
@[simp, grind =]
lemma top_eq : (⊤ : SevenSemimodular) = .top := rfl

/-- Canonical lattice structure on `PaperLib.Order.SevenSemimodular`. -/
instance instLattice : Lattice SevenSemimodular where
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Definitional formula for `⊔` on `PaperLib.Order.SevenSemimodular`. -/
lemma sup_def (x y : SevenSemimodular) : x ⊔ y = supOp x y := rfl

/-- Definitional formula for `⊓` on `PaperLib.Order.SevenSemimodular`. -/
lemma inf_def (x y : SevenSemimodular) : x ⊓ y = infOp x y := rfl

private def depth : SevenSemimodular → ℕ
  | .bot => 0
  | .a | .b => 1
  | .u | .v | .w => 2
  | .top => 3

private lemma depth_strictMono : StrictMono depth := by
  intro x y hxy
  have h : x < y := hxy
  cases x <;> cases y <;> revert h <;> decide

private lemma length_le_three (p : LTSeries SevenSemimodular) : p.length ≤ 3 := by
  let q : LTSeries ℕ := p.map depth depth_strictMono
  have h1 := LTSeries.head_add_length_le_nat q
  have h2 : q.last ≤ 3 := by
    cases h : p.last <;> simp [q, depth, h]
  have hlen : q.length = p.length := rfl
  omega

private def chainBotAUTop : LTSeries SevenSemimodular where
  length := 3
  toFun
    | 0 => .bot
    | 1 => .a
    | 2 => .u
    | 3 => .top
  step i := by fin_cases i <;> decide

/-- `PaperLib.Order.SevenSemimodular` is a finite-dimensional order (maximal chain length `3`). -/
instance instFiniteDimensionalOrder : FiniteDimensionalOrder SevenSemimodular where
  exists_longest_relSeries := ⟨chainBotAUTop, fun p ↦ length_le_three p⟩

private def covByBool : SevenSemimodular → SevenSemimodular → Bool
  | .bot, .a | .bot, .b
  | .a, .u | .a, .v
  | .b, .v | .b, .w
  | .u, .top | .v, .top | .w, .top => true
  | _, _ => false

private lemma covBy_iff_covByBool (x y : SevenSemimodular) : x ⋖ y ↔ covByBool x y = true := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : x < y := h.lt
    cases x <;> cases y
    all_goals first
      | rfl
      | exact absurd hlt (by decide)
      | exact absurd (h.2 (c := .a) (by decide) (by decide)) False.elim
      | exact absurd (h.2 (c := .b) (by decide) (by decide)) False.elim
      | exact absurd (h.2 (c := .u) (by decide) (by decide)) False.elim
      | exact absurd (h.2 (c := .v) (by decide) (by decide)) False.elim
  · refine ⟨by cases x <;> cases y <;> revert h <;> decide, fun z hxz hzy ↦ ?_⟩
    cases x <;> cases y <;> cases z <;> revert h hxz hzy <;> decide

/-- `PaperLib.Order.SevenSemimodular` is an upper-semimodular lattice. -/
instance instIsUpperModularLattice : IsUpperModularLattice SevenSemimodular where
  covBy_sup_of_inf_covBy {x y} h := by
    rw [covBy_iff_covByBool] at h ⊢
    cases x <;> cases y <;> revert h <;> decide

/-- `PaperLib.Order.SevenSemimodular` is not a modular lattice (witnessed by `a ≤ u` with
`(a ⊔ w) ⊓ u = u ≠ a = a ⊔ (w ⊓ u)`). -/
theorem not_isModularLattice : ¬ IsModularLattice SevenSemimodular := by
  intro hM
  have h := sup_inf_assoc_of_le (x := SevenSemimodular.a) (z := SevenSemimodular.u)
    SevenSemimodular.w (by decide)
  simp [sup_def, inf_def, supOp, infOp] at h

/-- The top element of `PaperLib.Order.SevenSemimodular` has `PaperLib.Order.rank` equal to `3`. -/
theorem rank_top : Order.rank (⊤ : SevenSemimodular) = 3 := by
  have hle : _root_.Order.height (⊤ : SevenSemimodular) ≤ 3 :=
    _root_.Order.height_le fun p _ ↦ by exact_mod_cast length_le_three p
  have hlast : chainBotAUTop.last = ⊤ := rfl
  have hge : (3 : ℕ∞) ≤ _root_.Order.height (⊤ : SevenSemimodular) := by
    have h := _root_.Order.length_le_height_last (p := chainBotAUTop)
    rw [hlast] at h
    exact h
  have hcoe : (Order.rank (⊤ : SevenSemimodular) : ℕ∞) = 3 := by
    rw [Order.coe_rank]
    exact le_antisymm hle hge
  exact_mod_cast hcoe

/-- `(a, w)` is a modular pair in `PaperLib.Order.SevenSemimodular`. -/
theorem isModularPair_a_w : IsModularPair SevenSemimodular.a SevenSemimodular.w := by
  intro x hx
  cases x <;> revert hx <;> decide

/-- `(u, w)` is not a modular pair in `PaperLib.Order.SevenSemimodular` (witnessed by `b ≤ w` with
`(b ⊔ u) ⊓ w = w ≠ b = b ⊔ (u ⊓ w)`). -/
theorem not_isModularPair_u_w : ¬ IsModularPair SevenSemimodular.u SevenSemimodular.w := by
  intro h
  have h1 := h.apply (x := SevenSemimodular.b) (by decide)
  simp [sup_def, inf_def, supOp, infOp] at h1

end SevenSemimodular

end Order

end PaperLib
