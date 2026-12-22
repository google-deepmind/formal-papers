module

public import PaperLib.AlgebraicGeometry.Stability.SlopeLattice
public import Mathlib.Order.JordanHolder
public import Mathlib.Order.KrullDimension

import PaperLib.Order.Lattice.ModularIntervalLength
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Int.LeastGreatest

/-!
# Modular Harder–Narasimhan Filtrations, Shatz Polygons, and Jordan–Hölder S-Equivalence

This module establishes the existence and uniqueness of maximal destabilizing elements
(`Order.IsMaximalDestabilizing`) and Harder–Narasimhan filtrations
(`Order.IsHarderNarasimhanFiltration`) on bounded modular lattices equipped with a modular rank and
a concave degree, proves Shatz's concave polygon supporting-line inequality and vertex uniqueness,
and constructs Jordan–Hölder filtrations and S-equivalence (`CompositionSeries.Equivalent`) on the
equal-slope modular sublattice `Order.sameSlopeSublattice`.

## Main declarations

- `Order.IsMaximalDestabilizing`, `Order.IsHarderNarasimhanFiltration`: maximal destabilizing
  elements and Harder–Narasimhan filtrations, with uniqueness and existence (`Finite L`, `G = ℤ`).
- `Order.IsHarderNarasimhanFiltration.relSlopeDet_le_zero`,
  `Order.IsHarderNarasimhanFiltration.deg_eq_iff_eq_of_rk_eq`: Shatz polygon and vertex uniqueness.
- `Order.sameSlopeSet`, `Order.sameSlopeSublattice`, `Order.covBy_sameSlopeSublattice_iff`,
  `Order.compositionSeries_sameSlopeSublattice_equivalent`: Jordan–Hölder S-equivalence.
- `Order.exists_submodule_rat_fin_two_harderNarasimhan_witnesses`: `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Order

/-! ### Section 1: Maximal Destabilizing Element and Harder–Narasimhan Filtration -/

section MaximalDestabilizingDefs
variable {L G : Type*} [Preorder L] [OrderBot L] [CommRing G] [Preorder G]

/-- An element `u : L` is *maximal destabilizing* if `⊥ < u`, `slopeDet rk deg x u ≤ 0` for all
`⊥ < x`, and `slopeDet rk deg x u = 0 → x ≤ u` for all `⊥ < x`. -/
def IsMaximalDestabilizing (rk : L → ℕ) (deg : L → G) (u : L) : Prop :=
  ⊥ < u ∧ (∀ x : L, ⊥ < x → slopeDet rk deg x u ≤ 0) ∧
    ∀ x : L, ⊥ < x → slopeDet rk deg x u = 0 → x ≤ u

/-- Definitional unfolding of `Order.IsMaximalDestabilizing`. -/
lemma isMaximalDestabilizing_def (rk : L → ℕ) (deg : L → G) (u : L) :
    IsMaximalDestabilizing rk deg u =
      (⊥ < u ∧ (∀ x : L, ⊥ < x → slopeDet rk deg x u ≤ 0) ∧
        ∀ x : L, ⊥ < x → slopeDet rk deg x u = 0 → x ≤ u) := rfl

/-- Characterization of `Order.IsMaximalDestabilizing` via `Order.slopeDet`. -/
@[grind =]
lemma isMaximalDestabilizing_iff {rk : L → ℕ} {deg : L → G} {u : L} :
    IsMaximalDestabilizing rk deg u ↔
      ⊥ < u ∧ (∀ x : L, ⊥ < x → slopeDet rk deg x u ≤ 0) ∧
        ∀ x : L, ⊥ < x → slopeDet rk deg x u = 0 → x ≤ u := Iff.rfl

end MaximalDestabilizingDefs
section HarderNarasimhanDefs
variable {L G : Type*} [Preorder L] [BoundedOrder L] [CommRing G] [Preorder G]

/-- A strictly increasing chain `f : LTSeries L` is a *Harder–Narasimhan filtration* of
`(L, rk, deg)` if `f.head = ⊥`, `f.last = ⊤`, every successive interval `[f_i, f_{i+1}]` is
slope-semistable, and `0 < relSlopeDet rk deg (f i.castSucc) (f i.succ) (f j.castSucc) (f j.succ)`
for all `i < j`. -/
def IsHarderNarasimhanFiltration (rk : L → ℕ) (deg : L → G) (f : LTSeries L) : Prop :=
  f.head = ⊥ ∧ f.last = ⊤ ∧
    (∀ i : Fin f.length, IsIntervalSemistable rk deg (f i.castSucc) (f i.succ)) ∧
    ∀ i j : Fin f.length, i < j →
      0 < relSlopeDet rk deg (f i.castSucc) (f i.succ) (f j.castSucc) (f j.succ)

/-- Definitional unfolding of `Order.IsHarderNarasimhanFiltration`. -/
lemma isHarderNarasimhanFiltration_def (rk : L → ℕ) (deg : L → G) (f : LTSeries L) :
    IsHarderNarasimhanFiltration rk deg f =
      (f.head = ⊥ ∧ f.last = ⊤ ∧
        (∀ i : Fin f.length, IsIntervalSemistable rk deg (f i.castSucc) (f i.succ)) ∧
        ∀ i j : Fin f.length, i < j →
          0 < relSlopeDet rk deg (f i.castSucc) (f i.succ) (f j.castSucc) (f j.succ)) := rfl

/-- Characterization of `Order.IsHarderNarasimhanFiltration` via semistable steps and slopes. -/
@[grind =]
lemma isHarderNarasimhanFiltration_iff {rk : L → ℕ} {deg : L → G} {f : LTSeries L} :
    IsHarderNarasimhanFiltration rk deg f ↔
      f.head = ⊥ ∧ f.last = ⊤ ∧
        (∀ i : Fin f.length, IsIntervalSemistable rk deg (f i.castSucc) (f i.succ)) ∧
        ∀ i j : Fin f.length, i < j →
          0 < relSlopeDet rk deg (f i.castSucc) (f i.succ) (f j.castSucc) (f j.succ) := Iff.rfl

end HarderNarasimhanDefs
/-- Uniqueness of the maximal destabilizing element whenever it exists. -/
theorem IsMaximalDestabilizing.unique {L G : Type*} [PartialOrder L] [OrderBot L] [CommRing G]
    [PartialOrder G] [IsOrderedAddMonoid G] {rk : L → ℕ} {deg : L → G} {u v : L}
    (hu : IsMaximalDestabilizing rk deg u) (hv : IsMaximalDestabilizing rk deg v) : u = v := by
  have huv : slopeDet rk deg u v = 0 :=
    le_antisymm (hv.2.1 u hu.1) (by rw [slopeDet_swap]; exact neg_nonneg.mpr (hu.2.1 v hv.1))
  have hvu : slopeDet rk deg v u = 0 := by rw [slopeDet_swap, huv, neg_zero]
  exact le_antisymm (hv.2.2 u hu.1 huv) (hu.2.2 v hv.1 hvu)

/-- For any maximal destabilizing element `u`, the initial interval `[⊥, u]` is slope-semistable. -/
theorem IsMaximalDestabilizing.isIntervalSemistable {L G : Type*} [Lattice L] [BoundedOrder L]
    [CommRing G] [Preorder G] {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsConcaveDegree deg]
    {u : L} (hu : IsMaximalDestabilizing rk deg u) : IsIntervalSemistable rk deg ⊥ u := by
  refine ⟨hu.1, fun x hx_bot hxu ↦ ?_⟩
  rw [relSlopeDet_bot]
  exact (eq_or_lt_of_le hx_bot).elim (fun h ↦ by simp [← h]) (hu.2.1 x)

section FinsetSlopeMax
variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] [LinearOrder G]
  [IsStrictOrderedRing G] {rk : L → ℕ} (deg : L → G) [IsModularRank rk]

private lemma exists_slopeDet_nonpos_of_finset (S : Finset L) (hS : S.Nonempty)
    (hpos : ∀ x ∈ S, ⊥ < x) : ∃ u₀ ∈ S, ∀ x ∈ S, slopeDet rk deg x u₀ ≤ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a s ha_mem ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := ih hs fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx)
      rcases le_total (slopeDet rk deg a u₀) 0 with hau | hau
      · refine ⟨u₀, Finset.mem_insert_of_mem hu₀, fun x hx ↦ ?_⟩
        exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hau) (hmax x)
      · have hua : slopeDet rk deg u₀ a ≤ 0 := by rw [slopeDet_swap]; exact neg_nonpos.mpr hau
        have hrk_u₀ : (0 : G) < rk u₀ :=
          Nat.cast_pos.mpr (IsModularRank.rk_pos_iff.mpr (hpos u₀ (Finset.mem_insert_of_mem hu₀)))
        refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · simp
        · refine nonpos_of_mul_nonpos_left ?_ hrk_u₀
          rw [slopeDet_mul_rk rk deg x u₀ a]
          exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hmax x hxs) (Nat.cast_nonneg _))
            (mul_nonpos_of_nonpos_of_nonneg hua (Nat.cast_nonneg _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; simp⟩

end FinsetSlopeMax
section HarderNarasimhanGeneral
variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] [LinearOrder G]
  [IsStrictOrderedRing G] {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsConcaveDegree deg]

private lemma exists_isMaximalDestabilizing_of_slopeMax {u₀ : L} (hu₀ : ⊥ < u₀)
    (hmax : ∀ x : L, ⊥ < x → slopeDet rk deg x u₀ ≤ 0) :
    ∃ u : L, IsMaximalDestabilizing rk deg u := by
  classical
  let R : Finset ℕ := (Finset.Icc 1 (rk (⊤ : L))).filter
    fun r ↦ ∃ x : L, (⊥ < x ∧ slopeDet rk deg x u₀ = 0) ∧ rk x = r
  have hu₀_mem : rk u₀ ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨IsModularRank.rk_pos_iff.mpr hu₀, IsModularRank.monotone le_top⟩,
      u₀, ⟨hu₀, slopeDet_self rk deg u₀⟩, rfl⟩
  obtain ⟨hr_icc, u, ⟨hu_pos, hu_eq⟩, hu_rk⟩ := Finset.mem_filter.mp (R.max'_mem ⟨rk u₀, hu₀_mem⟩)
  have hrk_u₀ : (0 : G) < rk u₀ := Nat.cast_pos.mpr (IsModularRank.rk_pos_iff.mpr hu₀)
  have hrk_u : (0 : G) < rk u := Nat.cast_pos.mpr (IsModularRank.rk_pos_iff.mpr hu_pos)
  have hrel (x : L) : slopeDet rk deg x u * (rk u₀ : G) = slopeDet rk deg x u₀ * (rk u : G) := by
    have := slopeDet_mul_rk rk deg x u u₀; rw [hu_eq, zero_mul, add_zero] at this; exact this.symm
  have hle_u (x : L) (hx : ⊥ < x) : slopeDet rk deg x u ≤ 0 :=
    nonpos_of_mul_nonpos_left ((hrel x).trans_le
      (mul_nonpos_of_nonpos_of_nonneg (hmax x hx) hrk_u.le)) hrk_u₀
  refine ⟨u, hu_pos, hle_u, fun x hx_pos hxu ↦ ?_⟩
  have hsup_le : slopeDet rk deg (x ⊔ u) u ≤ 0 := hle_u (x ⊔ u) (hu_pos.trans_le le_sup_right)
  have hinf_le : slopeDet rk deg (x ⊓ u) u ≤ 0 := by
    by_cases hinf : x ⊓ u = ⊥
    · simp [hinf]
    · exact hle_u (x ⊓ u) (bot_lt_iff_ne_bot.mpr hinf)
  have hsum_nonneg : 0 ≤ slopeDet rk deg (x ⊔ u) u + slopeDet rk deg (x ⊓ u) u := by
    have hrk : (rk (x ⊔ u) : G) + (rk (x ⊓ u) : G) = (rk x : G) + (rk u : G) := by
      simpa only [Nat.cast_add] using
        congrArg (Nat.cast (R := G)) (IsModularRank.rk_sup_add_rk_inf (rk := rk) x u)
    have hc := mul_le_mul_of_nonneg_right
      (IsConcaveDegree.deg_add_le_sup_inf (deg := deg) x u) hrk_u.le
    calc (0 : G) = slopeDet rk deg x u + slopeDet rk deg u u := by rw [hxu, slopeDet_self, add_zero]
      _ = (deg x + deg u) * (rk u : G) - deg u * ((rk x : G) + (rk u : G)) := by
          simp only [slopeDet_def]; ring
      _ ≤ (deg (x ⊔ u) + deg (x ⊓ u)) * (rk u : G) -
            deg u * ((rk (x ⊔ u) : G) + (rk (x ⊓ u) : G)) := by
          rw [← hrk]; exact sub_le_sub_right hc _
      _ = slopeDet rk deg (x ⊔ u) u + slopeDet rk deg (x ⊓ u) u := by simp only [slopeDet_def]; ring
  have hsup_eq : slopeDet rk deg (x ⊔ u) u = 0 :=
    le_antisymm hsup_le <| calc (0 : G)
      _ ≤ slopeDet rk deg (x ⊔ u) u + slopeDet rk deg (x ⊓ u) u := hsum_nonneg
      _ ≤ slopeDet rk deg (x ⊔ u) u + 0 := add_le_add le_rfl hinf_le
      _ = slopeDet rk deg (x ⊔ u) u := add_zero _
  have hsup_u₀ : slopeDet rk deg (x ⊔ u) u₀ = 0 := by
    have hmul : slopeDet rk deg (x ⊔ u) u₀ * (rk u : G) = 0 := by rw [← hrel, hsup_eq, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_right hrk_u.ne'
  have hmem : rk (x ⊔ u) ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨IsModularRank.rk_pos_iff.mpr (hu_pos.trans_le le_sup_right),
      IsModularRank.monotone le_top⟩, x ⊔ u, ⟨hu_pos.trans_le le_sup_right, hsup_u₀⟩, rfl⟩
  have hrk_eq : rk u = rk (x ⊔ u) :=
    le_antisymm (IsModularRank.monotone le_sup_right) (hu_rk ▸ R.le_max' _ hmem)
  exact sup_eq_right.mp ((IsModularRank.rk_eq_rk_iff_of_le le_sup_right).mp hrk_eq).symm

/-- On any finite bounded lattice with `⊥ < ⊤`, a maximal destabilizing element exists. -/
theorem exists_isMaximalDestabilizing_of_finite [Finite L] (hbt : (⊥ : L) < ⊤) :
    ∃ u : L, IsMaximalDestabilizing rk deg u := by
  classical
  cases nonempty_fintype L
  let S : Finset L := Finset.univ.filter (⊥ < ·)
  obtain ⟨u₀, hu₀S, hmax⟩ := exists_slopeDet_nonpos_of_finset (rk := rk) deg S
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, hbt⟩⟩ fun x hx ↦ (Finset.mem_filter.mp hx).2
  exact exists_isMaximalDestabilizing_of_slopeMax (Finset.mem_filter.mp hu₀S).2
    fun x hx ↦ hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Unique existence of the maximal destabilizing element on a finite bounded lattice (`⊥ < ⊤`). -/
theorem existsUnique_isMaximalDestabilizing_of_finite [Finite L] (hbt : (⊥ : L) < ⊤) :
    ∃! u : L, IsMaximalDestabilizing rk deg u := by
  obtain ⟨u, hu⟩ := exists_isMaximalDestabilizing_of_finite (rk := rk) (deg := deg) hbt
  exact ⟨u, hu, fun v hv ↦ hv.unique hu⟩

private lemma exists_step_crossing {g : LTSeries L} (hg_head : g.head = ⊥) (hg_last : g.last = ⊤)
    {x : L} (hx : ⊥ < x) : ∃ j : Fin g.length, ¬ x ≤ g j.castSucc ∧ x ≤ g j.succ := by
  have hlast : x ≤ g (Fin.last g.length) := by change x ≤ g.last; rw [hg_last]; exact le_top
  suffices ∀ k : Fin (g.length + 1), x ≤ g k →
      ∃ j : Fin g.length, ¬ x ≤ g j.castSucc ∧ x ≤ g j.succ from this (Fin.last g.length) hlast
  intro k; induction k using Fin.induction with
  | zero => intro hx₀; exact (hx.not_ge (hg_head ▸ hx₀)).elim
  | succ j ih =>
    intro hxj; classical
    exact if hprev : x ≤ g j.castSucc then ih hprev else ⟨j, hprev, hxj⟩

private lemma hn_first_step_cmp {m n : ℕ} {fn : Fin (m + 2) → L} {gn : Fin (n + 2) → L}
    {fs : ∀ i : Fin (m + 1), fn i.castSucc < fn i.succ}
    {gs : ∀ i : Fin (n + 1), gn i.castSucc < gn i.succ}
    (hf : IsHarderNarasimhanFiltration rk deg ⟨m + 1, fn, fs⟩)
    (hg : IsHarderNarasimhanFiltration rk deg ⟨n + 1, gn, gs⟩) :
    slopeDet rk deg (fn 1) (gn 1) ≤ 0 ∧ (slopeDet rk deg (fn 1) (gn 1) = 0 → fn 1 ≤ gn 1) := by
  let f : LTSeries L := ⟨m + 1, fn, fs⟩; let g : LTSeries L := ⟨n + 1, gn, gs⟩
  have hf₀ : fn 0 = ⊥ := hf.1; have hg₀ : gn 0 = ⊥ := hg.1
  have hf₁_ss : IsIntervalSemistable rk deg ⊥ (fn 1) := by
    have h0 := hf.2.2.1 0; dsimp only [f, Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    rwa [hf₀] at h0
  obtain ⟨j, hj_not_le, hj_le⟩ := exists_step_crossing hg.1 hg.2.1 hf₁_ss.1
  set u := fn 1 ⊓ g j.castSucc; set v := fn 1 ⊔ g j.castSucc
  have hu_lt : u < fn 1 := inf_lt_left.mpr hj_not_le
  have hv_gt : g j.castSucc < v := right_lt_sup.mpr hj_not_le
  have h₁ : relSlopeDet rk deg ⊥ (fn 1) u (fn 1) ≤ 0 := by
    rw [← relSlopeDet_eq_right]; exact hf₁_ss.2 u bot_le hu_lt.le
  have h₁₂ : relSlopeDet rk deg ⊥ (fn 1) (g j.castSucc) v ≤ 0 :=
    relSlopeDet_nonpos_trans (IsModularRank.monotone bot_le) (IsModularRank.strictMono hu_lt)
      (IsModularRank.monotone hv_gt.le) h₁ (relSlopeDet_inf_sup_nonpos (fn 1) (g j.castSucc))
  have h₁₃ : relSlopeDet rk deg ⊥ (fn 1) (g j.castSucc) (g j.succ) ≤ 0 :=
    relSlopeDet_nonpos_trans (IsModularRank.monotone bot_le) (IsModularRank.strictMono hv_gt)
      (IsModularRank.monotone (g.step j).le) h₁₂
      ((hg.2.2.1 j).2 v hv_gt.le (sup_le hj_le (g.step j).le))
  by_cases hj0 : j = 0
  · subst hj0
    have hdet : slopeDet rk deg (fn 1) (gn 1) ≤ 0 := by
      dsimp only [g, Fin.castSucc_zero, Fin.succ_zero_eq_one] at h₁₃
      rwa [hg₀, relSlopeDet_bot] at h₁₃
    exact ⟨hdet, fun hdet_zero ↦ hj_le⟩
  · have hj_pos : (0 : Fin (n + 1)) < j := Fin.pos_iff_ne_zero.mpr hj0
    have hg_dec : relSlopeDet rk deg (g j.castSucc) (g j.succ) ⊥ (gn 1) < 0 := by
      rw [relSlopeDet_swap, Left.neg_neg_iff]
      have h0j := hg.2.2.2 0 j hj_pos
      dsimp only [g, Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0j; rwa [hg₀] at h0j
    have hg01 : ⊥ < gn 1 := by
      have hs0 := gs 0
      dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hs0; rwa [hg₀] at hs0
    have hstrict : slopeDet rk deg (fn 1) (gn 1) < 0 := by
      rw [← relSlopeDet_bot]
      exact relSlopeDet_neg_of_nonpos_of_neg (IsModularRank.strictMono hf₁_ss.1)
        (IsModularRank.strictMono (g.step j)) (IsModularRank.strictMono hg01) h₁₃ hg_dec
    exact ⟨hstrict.le, fun heq ↦ (hstrict.ne heq).elim⟩

private lemma hn_cons_of_maximalDestabilizing {u : L} (hu : IsMaximalDestabilizing rk deg u)
    [Fact (u ≤ (⊤ : L))] {f' : LTSeries (Set.Icc u (⊤ : L))}
    (hf' : IsHarderNarasimhanFiltration (fun z ↦ rk z.val - rk u) (fun z ↦ deg z.val - deg u) f') :
    ∃ f : LTSeries L, IsHarderNarasimhanFiltration rk deg f := by
  let fn : Fin (f'.length + 1 + 1) → L := Fin.cons ⊥ fun i ↦ (f' i).val
  have hf'0 : (f' 0).val = u := congrArg Subtype.val hf'.1
  have hstep : ∀ i : Fin (f'.length + 1), fn i.castSucc < fn i.succ :=
    Fin.cases (by simpa [fn, hf'0] using hu.1)
      (fun i ↦ by simpa [fn, Fin.castSucc_succ] using f'.step i)
  refine ⟨⟨f'.length + 1, fn, hstep⟩, rfl,
    by simpa [RelSeries.last, fn] using congrArg Subtype.val hf'.2.1, ?_, ?_⟩
  · refine Fin.cases (by simpa [fn, hf'0] using hu.isIntervalSemistable) (fun i ↦ ?_)
    have hss := hf'.2.2.1 i
    refine ⟨by simpa [fn, Fin.castSucc_succ] using hss.1, fun x h₁ h₂ ↦ ?_⟩
    simpa [relSlopeDet_icc, fn, Fin.castSucc_succ] using
      hss.2 ⟨x, (f' i.castSucc).property.1.trans h₁, le_top⟩ h₁ h₂
  · intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> intro j hij
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hij.ne'
      rcases f' with ⟨m, g', gs'⟩
      cases m with
      | zero => exact Fin.elim0 j'
      | succ m =>
        have hu_lt_g1 : u < (g' 1).val := by
          have hs0 : (g' 0).val < (g' 1).val := gs' 0; rwa [hf'0] at hs0
        have hbot_lt_g1 : ⊥ < (g' 1).val := hu.1.trans hu_lt_g1
        have hdet_ne : slopeDet rk deg (g' 1).val u ≠ 0 :=
          fun heq ↦ hu_lt_g1.not_ge (hu.2.2 (g' 1).val hbot_lt_g1 heq)
        have hpos_01 : 0 < relSlopeDet rk deg ⊥ u u (g' 1).val := by
          rw [← relSlopeDet_eq_left, relSlopeDet_bot, slopeDet_swap, Left.neg_pos_iff]
          exact lt_of_le_of_ne (hu.2.1 (g' 1).val hbot_lt_g1) hdet_ne
        have hg'0 : (g' 0).val = u := hf'0
        have hfn0 : fn 0 = ⊥ := rfl
        have hfn1 : fn 1 = u := by simpa [fn] using hg'0
        by_cases hj'0 : j' = 0
        · subst hj'0
          have hfn2 : fn (Fin.succ 1) = (g' 1).val := rfl
          simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
            hfn0, hfn1, hfn2] using hpos_01
        · have hj'_pos : (0 : Fin (m + 1)) < j' := Fin.pos_iff_ne_zero.mpr hj'0
          have hpos_tail : 0 < relSlopeDet rk deg u (g' 1).val (g' j'.castSucc).val
              (g' j'.succ).val := by
            have ht := hf'.2.2.2 0 j' hj'_pos
            dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at ht
            rwa [relSlopeDet_icc, hg'0] at ht
          have htr := relSlopeDet_pos_trans (IsModularRank.strictMono hu.1)
            (IsModularRank.strictMono hu_lt_g1) (IsModularRank.strictMono (gs' j'))
            hpos_01 hpos_tail
          simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ, hfn0, hfn1,
            show fn j'.castSucc.succ = (g' j'.castSucc).val from rfl,
            show fn j'.succ.succ = (g' j'.succ).val from rfl] using htr
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
      simpa [relSlopeDet_icc, fn, Fin.castSucc_succ] using
        hf'.2.2.2 i' j' (Fin.succ_lt_succ_iff.mp hij)

end HarderNarasimhanGeneral
section HarderNarasimhanInduction
private lemma isHarderNarasimhan_tail {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G]
    [Preorder G] {rk : L → ℕ} {deg : L → G} [IsModularRank rk] {m : ℕ} {fn : Fin (m + 2) → L}
    {fs : ∀ i : Fin (m + 1), fn i.castSucc < fn i.succ}
    (hf : IsHarderNarasimhanFiltration rk deg ⟨m + 1, fn, fs⟩) {a : L} [Fact (a ≤ (⊤ : L))]
    (ha : a = fn 1) :
    IsHarderNarasimhanFiltration (L := Set.Icc a (⊤ : L))
      (fun z ↦ rk z.val - rk a) (fun z ↦ deg z.val - deg a)
      ⟨m, fun i ↦ ⟨fn i.succ, ha.le.trans
          ((Fin.strictMono_iff_lt_succ.mpr fs).monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))),
          le_top⟩,
        fun i ↦ Subtype.coe_lt_coe.mp
          (by dsimp only; rw [Fin.succ_castSucc]; exact fs i.succ)⟩ := by
  refine ⟨Subtype.ext ha.symm, Subtype.ext hf.2.1, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hss := hf.2.2.1 i.succ
    refine ⟨Subtype.coe_lt_coe.mp (by dsimp only; rw [Fin.succ_castSucc]; exact hss.1),
      fun x h₁ h₂ ↦ ?_⟩
    simpa [relSlopeDet_icc, ← Fin.succ_castSucc] using hss.2 x.val h₁ h₂
  · simpa [relSlopeDet_icc, ← Fin.succ_castSucc] using
      hf.2.2.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private lemma hn_unique_of_rk_top_le : ∀ (N : ℕ) {L G : Type*} [Lattice L] [BoundedOrder L]
    [CommRing G] [LinearOrder G] [IsStrictOrderedRing G] {rk : L → ℕ} {deg : L → G}
    [IsModularRank rk] [IsConcaveDegree deg] {f g : LTSeries L},
    rk ⊤ ≤ N → IsHarderNarasimhanFiltration rk deg f →
    IsHarderNarasimhanFiltration rk deg g → f = g
  | 0, L, G, _, _, _, _, _, rk, deg, _, _, f, g, hrk0, hf, hg => by
    have : Subsingleton L := subsingleton_of_bot_eq_top
      ((IsModularRank.rk_eq_zero_iff (rk := rk)).mp (Nat.eq_zero_of_le_zero hrk0)).symm
    have hfl : f.length = 0 := by
      by_contra hne; exact (f.step ⟨0, Nat.pos_of_ne_zero hne⟩).ne (Subsingleton.elim _ _)
    have hgl : g.length = 0 := by
      by_contra hne; exact (g.step ⟨0, Nat.pos_of_ne_zero hne⟩).ne (Subsingleton.elim _ _)
    exact RelSeries.ext (hfl.trans hgl.symm) (funext fun _ ↦ Subsingleton.elim _ _)
  | N + 1, L, G, _, _, _, _, _, rk, deg, _, _, ⟨mf, fn, fs⟩, ⟨mg, gn, gs⟩, hrkN, hf, hg => by
    cases mf with
    | zero =>
      have : Subsingleton L := subsingleton_of_bot_eq_top (hf.1.symm.trans hf.2.1)
      cases mg with
      | zero => exact RelSeries.ext rfl (funext fun _ ↦ Subsingleton.elim _ _)
      | succ mg => exact ((gs 0).ne (Subsingleton.elim _ _)).elim
    | succ mf =>
      cases mg with
      | zero =>
        have : Subsingleton L := subsingleton_of_bot_eq_top (hg.1.symm.trans hg.2.1)
        exact ((fs 0).ne (Subsingleton.elim _ _)).elim
      | succ mg =>
        have hfg := hn_first_step_cmp hf hg; have hgf := hn_first_step_cmp hg hf
        have hdet0 : slopeDet rk deg (fn 1) (gn 1) = 0 :=
          le_antisymm hfg.1 (by rw [slopeDet_swap]; exact neg_nonneg.mpr hgf.1)
        have hdet0' : slopeDet rk deg (gn 1) (fn 1) = 0 := by rw [slopeDet_swap, hdet0, neg_zero]
        have heq1 : fn 1 = gn 1 := le_antisymm (hfg.2 hdet0) (hgf.2 hdet0')
        set a := fn 1
        have : Fact (a ≤ (⊤ : L)) := ⟨le_top⟩
        have hrk_a_pos : 0 < rk a := by
          have hs0 : fn 0 < fn 1 := fs 0; have hf0 : fn 0 = ⊥ := hf.1; rw [hf0] at hs0
          exact IsModularRank.rk_pos_iff.mpr hs0
        let rk_icc : Set.Icc a (⊤ : L) → ℕ := fun z ↦ rk z.val - rk a
        let deg_icc : Set.Icc a (⊤ : L) → G := fun z ↦ deg z.val - deg a
        have : IsModularRank rk_icc := IsModularRank.icc
        have : IsConcaveDegree deg_icc := IsConcaveDegree.icc
        have htail_eq := hn_unique_of_rk_top_le N (rk := rk_icc) (deg := deg_icc)
          (by change rk ⊤ - rk a ≤ N; omega)
          (isHarderNarasimhan_tail hf (rfl : a = fn 1)) (isHarderNarasimhan_tail hg heq1)
        have hlen : mf = mg := congrArg RelSeries.length htail_eq
        subst hlen
        refine RelSeries.ext rfl (funext fun k ↦ Fin.cases (hf.1.trans hg.1.symm) (fun i ↦ ?_) k)
        have hi := congrArg
          (fun t : LTSeries (Set.Icc a (⊤ : L)) ↦
            if h : i.val < t.length + 1 then (t.toFun ⟨i.val, h⟩).val else a) htail_eq
        simpa only [i.isLt, ↓reduceDIte, Fin.eta, Function.comp_apply, Fin.cast_refl, id_eq] using
            hi

/-- Uniqueness of Harder–Narasimhan filtrations on any bounded lattice equipped with a modular rank
and concave degree. -/
theorem IsHarderNarasimhanFiltration.unique {L G : Type*} [Lattice L] [BoundedOrder L]
    [CommRing G] [LinearOrder G] [IsStrictOrderedRing G] {rk : L → ℕ} {deg : L → G}
    [IsModularRank rk] [IsConcaveDegree deg] {f g : LTSeries L}
    (hf : IsHarderNarasimhanFiltration rk deg f)
    (hg : IsHarderNarasimhanFiltration rk deg g) : f = g :=
  hn_unique_of_rk_top_le (rk (⊤ : L)) le_rfl hf hg

private lemma exists_hn_of_finite_of_rk_top_le : ∀ (N : ℕ) {L G : Type*} [Lattice L]
    [BoundedOrder L] [Finite L] [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
    {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsConcaveDegree deg],
    rk ⊤ ≤ N → ∃ f : LTSeries L, IsHarderNarasimhanFiltration rk deg f
  | 0, L, _, _, _, _, _, _, _, rk, _, _, _, hrk0 =>
    ⟨RelSeries.singleton _ ⊥, rfl,
      ((IsModularRank.rk_eq_zero_iff (rk := rk)).mp (Nat.eq_zero_of_le_zero hrk0)).symm,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | N + 1, L, _, _, _, _, _, _, _, rk, deg, _, _, hrkN => by
    by_cases hbt : (⊥ : L) = ⊤
    · exact ⟨RelSeries.singleton _ ⊥, rfl, hbt, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · obtain ⟨u, hu⟩ := exists_isMaximalDestabilizing_of_finite (rk := rk) (deg := deg)
        (bot_lt_iff_ne_bot.mpr fun h ↦ hbt h.symm)
      have : Fact (u ≤ (⊤ : L)) := ⟨le_top⟩
      have : IsModularRank (fun z : Set.Icc u (⊤ : L) ↦ rk z.val - rk u) := IsModularRank.icc
      have : IsConcaveDegree (fun z : Set.Icc u (⊤ : L) ↦ deg z.val - deg u) := IsConcaveDegree.icc
      have hrk_u : 0 < rk u := IsModularRank.rk_pos_iff.mpr hu.1
      obtain ⟨f', hf'⟩ := exists_hn_of_finite_of_rk_top_le N (L := Set.Icc u (⊤ : L))
        (rk := fun z ↦ rk z.val - rk u) (deg := fun z ↦ deg z.val - deg u)
        (by change rk ⊤ - rk u ≤ N; omega)
      exact hn_cons_of_maximalDestabilizing hu hf'

/-- Every finite bounded lattice equipped with a modular rank and concave degree admits a unique
Harder–Narasimhan filtration. -/
theorem existsUnique_isHarderNarasimhanFiltration_of_finite {L G : Type*} [Lattice L]
    [BoundedOrder L] [Finite L] [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
    {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsConcaveDegree deg] :
    ∃! f : LTSeries L, IsHarderNarasimhanFiltration rk deg f := by
  obtain ⟨f, hf⟩ := exists_hn_of_finite_of_rk_top_le (rk (⊤ : L)) (rk := rk) (deg := deg) le_rfl
  exact ⟨f, hf, fun g hg ↦ hg.unique hf⟩

end HarderNarasimhanInduction
section IntBddAbove
variable {L : Type*} [Lattice L] [BoundedOrder L] {rk : L → ℕ} {deg : L → ℤ}
  [IsModularRank rk] [IsConcaveDegree deg]

/-- For integer-valued concave degrees (`G = ℤ`) whose fixed-rank fibers are bounded above, a
maximal destabilizing element exists whenever `⊥ < ⊤`. -/
theorem exists_isMaximalDestabilizing_int_of_bddAbove (hbt : (⊥ : L) < ⊤)
    (hbdd : ∀ r, 1 ≤ r → r ≤ rk ⊤ → BddAbove (deg '' { x : L | rk x = r })) :
    ∃ u : L, IsMaximalDestabilizing rk deg u := by
  classical
  let R : Finset ℕ := (Finset.Icc 1 (rk (⊤ : L))).filter fun r ↦ ∃ x : L, rk x = r
  have hmax_fiber : ∀ r ∈ R, ∃ x : L, rk x = r ∧ ∀ y : L, rk y = r → deg y ≤ deg x := by
    intro r hr
    obtain ⟨hr_icc, x₀, hx₀⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr_icc
    obtain ⟨B, hB⟩ := hbdd r hr₁ hr₂
    obtain ⟨d, ⟨x, hx_rk, rfl⟩, hd_max⟩ := Int.exists_greatest_of_bdd
      ⟨B, fun z hz ↦ hB hz⟩ ⟨deg x₀, x₀, hx₀, rfl⟩
    exact ⟨x, hx_rk, fun y hy ↦ hd_max (deg y) ⟨y, hy, rfl⟩⟩
  let S : Finset L := R.attach.image fun p ↦ (hmax_fiber p.val p.property).choose
  have htop_mem : rk (⊤ : L) ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨IsModularRank.rk_pos_iff.mpr hbt, le_rfl⟩, ⊤, rfl⟩
  have hS_ne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach R ⟨rk ⊤, htop_mem⟩)⟩
  have hS_pos : ∀ x ∈ S, ⊥ < x := by
    intro x hx; obtain ⟨⟨r, hr⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hx
    exact IsModularRank.rk_pos_iff.mp
      ((hmax_fiber r hr).choose_spec.1.symm ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
  obtain ⟨u₀, hu₀S, hmaxS⟩ := exists_slopeDet_nonpos_of_finset (rk := rk) deg S hS_ne hS_pos
  refine exists_isMaximalDestabilizing_of_slopeMax (hS_pos u₀ hu₀S) fun x hx ↦ ?_
  have hrx_mem : rk x ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨IsModularRank.rk_pos_iff.mpr hx, IsModularRank.monotone le_top⟩, x, rfl⟩
  let xr := (hmax_fiber (rk x) hrx_mem).choose
  have hxr_spec := (hmax_fiber (rk x) hrx_mem).choose_spec
  have hle_deg : deg x * (rk u₀ : ℤ) ≤ deg xr * (rk u₀ : ℤ) :=
    mul_le_mul_of_nonneg_right (hxr_spec.2 x rfl) (Nat.cast_nonneg _)
  calc slopeDet rk deg x u₀
      = deg x * (rk u₀ : ℤ) - deg u₀ * (rk xr : ℤ) := by rw [slopeDet_def, hxr_spec.1]
    _ ≤ deg xr * (rk u₀ : ℤ) - deg u₀ * (rk xr : ℤ) := sub_le_sub_right hle_deg _
    _ = slopeDet rk deg xr u₀ := rfl
    _ ≤ 0 := hmaxS xr (Finset.mem_image_of_mem _ (Finset.mem_attach R ⟨rk x, hrx_mem⟩))

/-- Unique existence of the maximal destabilizing element for integer-valued concave degrees whose
fixed-rank fibers are bounded above (`⊥ < ⊤`). -/
theorem existsUnique_isMaximalDestabilizing_int_of_bddAbove (hbt : (⊥ : L) < ⊤)
    (hbdd : ∀ r, 1 ≤ r → r ≤ rk ⊤ → BddAbove (deg '' { x : L | rk x = r })) :
    ∃! u : L, IsMaximalDestabilizing rk deg u := by
  obtain ⟨u, hu⟩ := exists_isMaximalDestabilizing_int_of_bddAbove (rk := rk) (deg := deg) hbt hbdd
  exact ⟨u, hu, fun v hv ↦ hv.unique hu⟩

end IntBddAbove
private lemma exists_hn_int_of_bddAbove_of_rk_top_le : ∀ (N : ℕ) {L : Type*} [Lattice L]
    [BoundedOrder L] {rk : L → ℕ} {deg : L → ℤ} [IsModularRank rk] [IsConcaveDegree deg],
    rk ⊤ ≤ N → (∀ r, 1 ≤ r → r ≤ rk ⊤ → BddAbove (deg '' { x : L | rk x = r })) →
    ∃ f : LTSeries L, IsHarderNarasimhanFiltration rk deg f
  | 0, L, _, _, rk, _, _, _, hrk0, hbdd =>
    ⟨RelSeries.singleton _ ⊥, rfl,
      ((IsModularRank.rk_eq_zero_iff (rk := rk)).mp (Nat.eq_zero_of_le_zero hrk0)).symm,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | N + 1, L, _, _, rk, deg, _, _, hrkN, hbdd => by
    by_cases hbt : (⊥ : L) = ⊤
    · exact ⟨RelSeries.singleton _ ⊥, rfl, hbt, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · obtain ⟨u, hu⟩ := exists_isMaximalDestabilizing_int_of_bddAbove (rk := rk) (deg := deg)
        (bot_lt_iff_ne_bot.mpr fun h ↦ hbt h.symm) hbdd
      have : Fact (u ≤ (⊤ : L)) := ⟨le_top⟩
      let rk_icc : Set.Icc u (⊤ : L) → ℕ := fun z ↦ rk z.val - rk u
      let deg_icc : Set.Icc u (⊤ : L) → ℤ := fun z ↦ deg z.val - deg u
      have : IsModularRank rk_icc := IsModularRank.icc
      have : IsConcaveDegree deg_icc := IsConcaveDegree.icc
      have hrk_u : 0 < rk u := IsModularRank.rk_pos_iff.mpr hu.1
      have hbdd_icc : ∀ r, 1 ≤ r → r ≤ rk_icc ⊤ →
          BddAbove (deg_icc '' { z : Set.Icc u (⊤ : L) | rk_icc z = r }) := by
        intro r hr₁ hr₂
        have hr_le : r + rk u ≤ rk ⊤ := by
          have := IsModularRank.monotone (rk := rk) (le_top : u ≤ ⊤)
          change r ≤ rk ⊤ - rk u at hr₂; omega
        obtain ⟨B, hB⟩ := hbdd (r + rk u) (by omega) hr_le
        refine ⟨B - deg u, fun d ⟨z, hz_rk, hd_eq⟩ ↦ hd_eq ▸ ?_⟩
        have hz_ge : rk u ≤ rk z.val := IsModularRank.monotone z.property.1
        have hz_eq : rk z.val = r + rk u := by change rk z.val - rk u = r at hz_rk; omega
        exact sub_le_sub_right (hB ⟨z.val, hz_eq, rfl⟩) (deg u)
      obtain ⟨f', hf'⟩ := exists_hn_int_of_bddAbove_of_rk_top_le N (L := Set.Icc u (⊤ : L))
        (rk := rk_icc) (deg := deg_icc) (by change rk ⊤ - rk u ≤ N; omega) hbdd_icc
      exact hn_cons_of_maximalDestabilizing hu hf'

/-- Every bounded lattice equipped with a modular rank and an integer-valued concave degree whose
fixed-rank fibers are bounded above admits a unique Harder–Narasimhan filtration. -/
theorem existsUnique_isHarderNarasimhanFiltration_int_of_bddAbove {L : Type*} [Lattice L]
    [BoundedOrder L] {rk : L → ℕ} {deg : L → ℤ} [IsModularRank rk] [IsConcaveDegree deg]
    (hbdd : ∀ r, 1 ≤ r → r ≤ rk ⊤ → BddAbove (deg '' { x : L | rk x = r })) :
    ∃! f : LTSeries L, IsHarderNarasimhanFiltration rk deg f := by
  obtain ⟨f, hf⟩ := exists_hn_int_of_bddAbove_of_rk_top_le (rk (⊤ : L)) (rk := rk) (deg := deg)
    le_rfl hbdd
  exact ⟨f, hf, fun g hg ↦ hg.unique hf⟩

/-! ### Section 2: Shatz's Concave Polygon and Jordan–Hölder S-Equivalence -/

section ShatzPolygon
variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] [LinearOrder G]
  [IsStrictOrderedRing G] {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsConcaveDegree deg]

private lemma shatz_step_bound {f : LTSeries L}
    (hf : IsHarderNarasimhanFiltration rk deg f) (j : Fin f.length) (x : L) :
    (deg (x ⊓ f j.succ) - deg (x ⊓ f j.castSucc)) *
        ((rk (f j.succ) : G) - (rk (f j.castSucc) : G)) ≤
      (deg (f j.succ) - deg (f j.castSucc)) *
        ((rk (x ⊓ f j.succ) : G) - (rk (x ⊓ f j.castSucc) : G)) ∧
      (0 : G) ≤ (rk (x ⊓ f j.succ) : G) - (rk (x ⊓ f j.castSucc) : G) ∧
      (rk (x ⊓ f j.succ) : G) - (rk (x ⊓ f j.castSucc) : G) ≤
        (rk (f j.succ) : G) - (rk (f j.castSucc) : G) := by
  set x₀ := x ⊓ f j.castSucc; set x₁ := x ⊓ f j.succ; set w := x₁ ⊔ f j.castSucc
  have hx_inf : x₁ ⊓ f j.castSucc = x₀ := by rw [inf_assoc, inf_eq_right.mpr (f.step j).le]
  have hw_hi : w ≤ f j.succ := sup_le inf_le_right (f.step j).le
  have hrk_w : (rk w : G) - (rk (f j.castSucc) : G) = (rk x₁ : G) - (rk x₀ : G) := by
    have := rk_sub_rk_inf_eq_rk_sup_sub_rk (G := G) (rk := rk) x₁ (f j.castSucc)
    rwa [hx_inf, eq_comm] at this
  have hr_lo : (0 : G) ≤ (rk x₁ : G) - (rk x₀ : G) := by
    rw [← hrk_w]; exact sub_nonneg.mpr (Nat.cast_le.mpr (IsModularRank.monotone le_sup_right))
  have hr_hi : (rk x₁ : G) - (rk x₀ : G) ≤ (rk (f j.succ) : G) - (rk (f j.castSucc) : G) := by
    rw [← hrk_w]; exact sub_le_sub_right (Nat.cast_le.mpr (IsModularRank.monotone hw_hi)) _
  have hdeg_w : deg x₁ - deg x₀ ≤ deg w - deg (f j.castSucc) := by
    have hc := IsConcaveDegree.deg_add_le_sup_inf (deg := deg) x₁ (f j.castSucc); rw [hx_inf] at hc
    calc deg x₁ - deg x₀
        = (deg x₁ + deg (f j.castSucc)) - (deg x₀ + deg (f j.castSucc)) := by abel
      _ ≤ (deg w + deg x₀) - (deg x₀ + deg (f j.castSucc)) := sub_le_sub_right hc _
      _ = deg w - deg (f j.castSucc) := by abel
  have hΔr : (0 : G) ≤ (rk (f j.succ) : G) - (rk (f j.castSucc) : G) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (IsModularRank.monotone (f.step j).le))
  refine ⟨?_, hr_lo, hr_hi⟩
  calc (deg x₁ - deg x₀) * ((rk (f j.succ) : G) - (rk (f j.castSucc) : G))
      ≤ (deg w - deg (f j.castSucc)) * ((rk (f j.succ) : G) - (rk (f j.castSucc) : G)) :=
        mul_le_mul_of_nonneg_right hdeg_w hΔr
    _ ≤ (deg (f j.succ) - deg (f j.castSucc)) * ((rk w : G) - (rk (f j.castSucc) : G)) :=
        sub_nonpos.mp ((hf.2.2.1 j).2 w le_sup_right hw_hi)
    _ = (deg (f j.succ) - deg (f j.castSucc)) * ((rk x₁ : G) - (rk x₀ : G)) := by rw [hrk_w]

private lemma shatz_aux {f : LTSeries L} (hf : IsHarderNarasimhanFiltration rk deg f)
    (i : Fin f.length) (x : L) :
    relSlopeDet rk deg (f i.castSucc) x (f i.castSucc) (f i.succ) ≤ 0 ∧
      (relSlopeDet rk deg (f i.castSucc) x (f i.castSucc) (f i.succ) = 0 →
        rk (x ⊓ f i.castSucc) = rk (f i.castSucc)) := by
  let S (a b : L) : G := relSlopeDet rk deg b a (f i.castSucc) (f i.succ)
  let Δr (j : Fin f.length) : G := (rk (f j.succ) : G) - (rk (f j.castSucc) : G)
  let Δd (j : Fin f.length) : G := deg (f j.succ) - deg (f j.castSucc)
  have hΔr_pos (j : Fin f.length) : 0 < Δr j :=
    sub_pos.mpr (Nat.cast_lt.mpr (IsModularRank.strictMono (f.step j)))
  have hpre : ∀ k : Fin (f.length + 1), k ≤ i.castSucc →
      S (x ⊓ f k) (f k) ≤ 0 ∧ (S (x ⊓ f k) (f k) = 0 → rk (x ⊓ f k) = rk (f k)) := by
    intro k; induction k using Fin.induction with
    | zero => intro h0i; have hf0 : f 0 = ⊥ := hf.1; simp [S, hf0]
    | succ j ih =>
      intro hjk
      have hji : j < i := Fin.succ_le_castSucc_iff.mp hjk
      obtain ⟨ih_le, ih_eq⟩ := ih (j.castSucc_le_succ.trans hjk)
      obtain ⟨hst, hr_lo_j, hr_hi⟩ := shatz_step_bound hf j x
      set δr : G := (rk (x ⊓ f j.succ) : G) - (rk (x ⊓ f j.castSucc) : G)
      set δd : G := deg (x ⊓ f j.succ) - deg (x ⊓ f j.castSucc)
      have hgap_nonneg : 0 ≤ Δr j - δr := sub_nonneg.mpr hr_hi
      have hdec_pos : 0 < Δd j * Δr i - Δd i * Δr j := hf.2.2.2 j i hji
      have hmul1 : δd * Δr i * Δr j ≤ Δd j * Δr i * δr := by
        calc δd * Δr i * Δr j = δd * Δr j * Δr i := by ring
          _ ≤ Δd j * δr * Δr i := mul_le_mul_of_nonneg_right hst (hΔr_pos i).le
          _ = Δd j * Δr i * δr := by ring
      have hmul2 : Δd j * Δr i * δr ≤ (Δd j * Δr i - Δd i * (Δr j - δr)) * Δr j := by
        calc Δd j * Δr i * δr
            = (Δd j * Δr i - Δd i * (Δr j - δr)) * Δr j -
                (Δd j * Δr i - Δd i * Δr j) * (Δr j - δr) := by ring
          _ ≤ (Δd j * Δr i - Δd i * (Δr j - δr)) * Δr j - 0 :=
              sub_le_sub_left (mul_nonneg hdec_pos.le hgap_nonneg) _
          _ = (Δd j * Δr i - Δd i * (Δr j - δr)) * Δr j := sub_zero _
      have hstep_i : δd * Δr i - Δd j * Δr i + Δd i * (Δr j - δr) ≤ 0 := by
        have := le_of_mul_le_mul_right (hmul1.trans hmul2) (hΔr_pos j)
        calc δd * Δr i - Δd j * Δr i + Δd i * (Δr j - δr)
            = δd * Δr i - (Δd j * Δr i - Δd i * (Δr j - δr)) := by ring
          _ ≤ 0 := sub_nonpos.mpr this
      have hdecomp : S (x ⊓ f j.succ) (f j.succ) =
          S (x ⊓ f j.castSucc) (f j.castSucc) +
            (δd * Δr i - Δd j * Δr i + Δd i * (Δr j - δr)) := by
        simp only [S, relSlopeDet_def, δd, δr, Δd, Δr]; ring
      refine ⟨hdecomp ▸ add_nonpos ih_le hstep_i, fun heq ↦ ?_⟩
      have heq_sum := hdecomp.symm.trans heq
      have heq1 : S (x ⊓ f j.castSucc) (f j.castSucc) = 0 :=
        le_antisymm ih_le <| calc (0 : G) = _ := heq_sum.symm
          _ ≤ S (x ⊓ f j.castSucc) (f j.castSucc) + 0 := add_le_add le_rfl hstep_i
          _ = S (x ⊓ f j.castSucc) (f j.castSucc) := add_zero _
      have heq2 : δd * Δr i = Δd j * Δr i - Δd i * (Δr j - δr) := by
        rw [heq1, zero_add] at heq_sum
        calc δd * Δr i = (δd * Δr i - Δd j * Δr i + Δd i * (Δr j - δr)) +
              (Δd j * Δr i - Δd i * (Δr j - δr)) := by ring
          _ = Δd j * Δr i - Δd i * (Δr j - δr) := by rw [heq_sum, zero_add]
      have hprod0 : (Δd j * Δr i - Δd i * Δr j) * (Δr j - δr) ≤ 0 := by
        have hle : (Δd j * Δr i - Δd i * (Δr j - δr)) * Δr j ≤ Δd j * Δr i * δr := heq2 ▸ hmul1
        calc (Δd j * Δr i - Δd i * Δr j) * (Δr j - δr)
            = (Δd j * Δr i - Δd i * (Δr j - δr)) * Δr j - Δd j * Δr i * δr := by ring
          _ ≤ 0 := sub_nonpos.mpr hle
      have hgap0 : Δr j - δr = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hprod0 hdec_pos) hgap_nonneg
      have hδ : δr = Δr j := (sub_eq_zero.mp hgap0).symm
      simp only [δr, Δr, ih_eq heq1] at hδ
      exact Nat.cast_injective (sub_left_inj.mp hδ)
  have hsuf : ∀ k : Fin (f.length + 1), i.castSucc ≤ k →
      S (x ⊓ f k) (f i.castSucc) ≤ 0 ∧
        (S (x ⊓ f k) (f i.castSucc) = 0 → rk (x ⊓ f i.castSucc) = rk (f i.castSucc)) := by
    intro k; induction k using Fin.induction with
    | zero => intro hk0; rw [Fin.le_zero_iff.mp hk0]; exact hpre 0 (Fin.zero_le _)
    | succ j ih =>
      intro hkj
      rcases eq_or_lt_of_le hkj with heq | hlt
      · rw [← heq]; exact hpre i.castSucc le_rfl
      · have hij_le : i ≤ j := Fin.castSucc_lt_succ_iff.mp hlt
        obtain ⟨ih_le, ih_eq⟩ := ih (Fin.castSucc_le_castSucc_iff.mpr hij_le)
        obtain ⟨hst, hr_lo, hr_hi_j⟩ := shatz_step_bound hf j x
        set δr : G := (rk (x ⊓ f j.succ) : G) - (rk (x ⊓ f j.castSucc) : G)
        set δd : G := deg (x ⊓ f j.succ) - deg (x ⊓ f j.castSucc)
        have hstep_hi : δd * Δr i - Δd i * δr ≤ 0 := sub_nonpos.mpr <| by
          rcases eq_or_lt_of_le hij_le with rfl | hij_lt
          · exact hst
          · have hdec : Δd j * Δr i ≤ Δd i * Δr j := sub_nonneg.mp (hf.2.2.2 i j hij_lt).le
            refine le_of_mul_le_mul_right ?_ (hΔr_pos j)
            calc δd * Δr i * Δr j = δd * Δr j * Δr i := by ring
              _ ≤ Δd j * δr * Δr i := mul_le_mul_of_nonneg_right hst (hΔr_pos i).le
              _ = (Δd j * Δr i) * δr := by ring
              _ ≤ (Δd i * Δr j) * δr := mul_le_mul_of_nonneg_right hdec hr_lo
              _ = Δd i * δr * Δr j := by ring
        have hdecomp : S (x ⊓ f j.succ) (f i.castSucc) =
            S (x ⊓ f j.castSucc) (f i.castSucc) + (δd * Δr i - Δd i * δr) := by
          simp only [S, relSlopeDet_def, δd, δr, Δd, Δr]; ring
        refine ⟨hdecomp ▸ add_nonpos ih_le hstep_hi, fun heq_tot ↦ ih_eq (le_antisymm ih_le ?_)⟩
        calc (0 : G) = _ := (hdecomp.symm.trans heq_tot).symm
          _ ≤ S (x ⊓ f j.castSucc) (f i.castSucc) + 0 := add_le_add le_rfl hstep_hi
          _ = S (x ⊓ f j.castSucc) (f i.castSucc) := add_zero _
  obtain ⟨hlast_le, hlast_eq⟩ := hsuf (Fin.last f.length) (Fin.le_last _)
  have hfl : f (Fin.last f.length) = ⊤ := hf.2.1
  dsimp only [S] at hlast_le hlast_eq; rw [hfl, inf_top_eq] at hlast_le hlast_eq
  exact ⟨hlast_le, hlast_eq⟩

/-- Shatz's supporting-line inequality in slope-determinant form for a Harder–Narasimhan
filtration `f`. -/
theorem IsHarderNarasimhanFiltration.relSlopeDet_le_zero {f : LTSeries L}
    (hf : IsHarderNarasimhanFiltration rk deg f) (i : Fin f.length) (x : L) :
    relSlopeDet rk deg (f i.castSucc) x (f i.castSucc) (f i.succ) ≤ 0 :=
  (shatz_aux hf i x).1

/-- Shatz's supporting-line inequality for any Harder–Narasimhan filtration `f` and element
`x : L`. -/
theorem IsHarderNarasimhanFiltration.deg_sub_mul_rk_sub_le {f : LTSeries L}
    (hf : IsHarderNarasimhanFiltration rk deg f) (i : Fin f.length) (x : L) :
    (deg x - deg (f i.castSucc)) * ((rk (f i.succ) : G) - (rk (f i.castSucc) : G)) ≤
      (deg (f i.succ) - deg (f i.castSucc)) * ((rk x : G) - (rk (f i.castSucc) : G)) :=
  sub_nonpos.mp (hf.relSlopeDet_le_zero i x)

/-- Shatz's concave polygon vertex bound: for any Harder–Narasimhan filtration `f`, every vertex
index `k`, and every `x : L` with `rk x = rk (f k)`, `deg x ≤ deg (f k)`. -/
theorem IsHarderNarasimhanFiltration.deg_le_of_rk_eq {f : LTSeries L}
    (hf : IsHarderNarasimhanFiltration rk deg f) (k : Fin (f.length + 1)) {x : L}
    (hrk : rk x = rk (f k)) : deg x ≤ deg (f k) := by
  by_cases hlast : k = Fin.last f.length
  · subst hlast
    have htop : f (Fin.last f.length) = ⊤ := hf.2.1
    rw [htop] at hrk ⊢; rw [(IsModularRank.rk_eq_rk_iff_of_le le_top).mp hrk]
  · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
    have hshatz := hf.relSlopeDet_le_zero i x
    rw [relSlopeDet_def, hrk, sub_self, mul_zero, sub_zero] at hshatz
    have hΔr : (0 : G) < (rk (f i.succ) : G) - (rk (f i.castSucc) : G) :=
      sub_pos.mpr (Nat.cast_lt.mpr (IsModularRank.strictMono (f.step i)))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hshatz hΔr)

/-- Shatz's vertex uniqueness: when `rk x = rk (f k)`, equality `deg x = deg (f k)` holds if and
only if `x = f k`. -/
theorem IsHarderNarasimhanFiltration.deg_eq_iff_eq_of_rk_eq {f : LTSeries L}
    (hf : IsHarderNarasimhanFiltration rk deg f) (k : Fin (f.length + 1)) {x : L}
    (hrk : rk x = rk (f k)) : deg x = deg (f k) ↔ x = f k := by
  refine ⟨fun hdeg ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  by_cases hlast : k = Fin.last f.length
  · subst hlast
    have htop : f (Fin.last f.length) = ⊤ := hf.2.1
    rw [htop] at hrk ⊢; exact (IsModularRank.rk_eq_rk_iff_of_le le_top).mp hrk
  · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
    have h0 : relSlopeDet rk deg (f i.castSucc) x (f i.castSucc) (f i.succ) = 0 := by
      simp [relSlopeDet_def, hrk, hdeg]
    have hle : f i.castSucc ≤ x :=
      inf_eq_right.mp ((IsModularRank.rk_eq_rk_iff_of_le inf_le_right).mp ((shatz_aux hf i x).2 h0))
    exact ((IsModularRank.rk_eq_rk_iff_of_le hle).mp hrk.symm).symm

end ShatzPolygon
section JordanHolder
/-- The equal-slope subset `{ x : L | slopeDet rk deg x ⊤ = 0 }` of a bounded lattice. -/
def sameSlopeSet {L G : Type*} [LE L] [BoundedOrder L] [CommRing G]
    (rk : L → ℕ) (deg : L → G) : Set L :=
  { x : L | slopeDet rk deg x ⊤ = 0 }

/-- Definitional unfolding of `Order.sameSlopeSet`. -/
lemma sameSlopeSet_def {L G : Type*} [LE L] [BoundedOrder L] [CommRing G]
    (rk : L → ℕ) (deg : L → G) : sameSlopeSet rk deg = { x : L | slopeDet rk deg x ⊤ = 0 } := rfl

/-- Membership in `Order.sameSlopeSet` via vanishing of `Order.slopeDet` against `⊤`. -/
@[simp, grind =]
lemma mem_sameSlopeSet {L G : Type*} [LE L] [BoundedOrder L] [CommRing G]
    {rk : L → ℕ} {deg : L → G} {x : L} :
    x ∈ sameSlopeSet rk deg ↔ slopeDet rk deg x ⊤ = 0 := Iff.rfl

/-- The equal-slope locus `{ x : L // x ∈ sameSlopeSet rk deg }` of `(L, rk, deg)`. -/
abbrev sameSlopeSublattice {L G : Type*} [LE L] [BoundedOrder L] [CommRing G]
    (rk : L → ℕ) (deg : L → G) : Type _ :=
  { x : L // x ∈ sameSlopeSet rk deg }

section BoundedInstances
variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G]

/-- Bounded order structure on `Order.sameSlopeSublattice` with `⊥` and `⊤` inherited from `L`. -/
instance instBoundedOrderSameSlopeSublattice {rk : L → ℕ} {deg : L → G} [IsModularRank rk]
    [Preorder G] [IsConcaveDegree deg] : BoundedOrder (sameSlopeSublattice rk deg) :=
  { top := ⟨⊤, slopeDet_self rk deg ⊤⟩, le_top := fun _ ↦ le_top,
    bot := ⟨⊥, slopeDet_bot_left ⊤⟩, bot_le := fun _ ↦ bot_le }

/-- Coercion of `⊥` in `Order.sameSlopeSublattice` to the ambient lattice `L`. -/
lemma coe_bot_sameSlopeSublattice (rk : L → ℕ) (deg : L → G) [IsModularRank rk] [Preorder G]
    [IsConcaveDegree deg] : ((⊥ : sameSlopeSublattice rk deg) : L) = ⊥ := rfl

/-- Coercion of `⊤` in `Order.sameSlopeSublattice` to the ambient lattice `L`. -/
lemma coe_top_sameSlopeSublattice (rk : L → ℕ) (deg : L → G) [IsModularRank rk] [Preorder G]
    [IsConcaveDegree deg] : ((⊤ : sameSlopeSublattice rk deg) : L) = ⊤ := rfl

/-- Descending chain condition on `Order.sameSlopeSublattice` via strict monotonicity of `rk`. -/
instance instWellFoundedLTSameSlopeSublattice {rk : L → ℕ} {deg : L → G} [IsModularRank rk] :
    WellFoundedLT (sameSlopeSublattice rk deg) :=
  StrictMono.wellFoundedLT (f := fun x : sameSlopeSublattice rk deg ↦ rk x.val)
    fun _ _ h ↦ IsModularRank.strictMono h

/-- Ascending chain condition on `Order.sameSlopeSublattice` via boundedness of `rk` by `rk ⊤`. -/
instance instWellFoundedGTSameSlopeSublattice {rk : L → ℕ} {deg : L → G} [IsModularRank rk] :
    WellFoundedGT (sameSlopeSublattice rk deg) :=
  StrictMono.wellFoundedLT (α := (sameSlopeSublattice rk deg)ᵒᵈ)
    (f := fun x : (sameSlopeSublattice rk deg)ᵒᵈ ↦ rk (⊤ : L) - rk (OrderDual.ofDual x).val)
    fun x y h ↦ by
      dsimp only
      have hlt : rk (OrderDual.ofDual y).val < rk (OrderDual.ofDual x).val :=
        IsModularRank.strictMono h
      have hle : rk (OrderDual.ofDual x).val ≤ rk (⊤ : L) := IsModularRank.monotone le_top
      omega

end BoundedInstances
section SemistableModularSublattice
variable {L G : Type*} [Lattice L] [BoundedOrder L] [CommRing G] [LinearOrder G]
  [IsStrictOrderedRing G] {rk : L → ℕ} {deg : L → G} [IsModularRank rk] [IsModularDegree deg]

/-- Join closure of `Order.sameSlopeSet` under slope-semistability and modular degree. -/
lemma sup_mem_sameSlopeSet (hss : IsLatticeSemistable rk deg)
    {x y : L} (hx : x ∈ sameSlopeSet rk deg) (hy : y ∈ sameSlopeSet rk deg) :
    x ⊔ y ∈ sameSlopeSet rk deg := by
  have hle := (isLatticeSemistable_iff_slopeDet.mp hss).2
  have hsum : slopeDet rk deg (x ⊔ y) ⊤ + slopeDet rk deg (x ⊓ y) ⊤ = 0 := by
    rw [slopeDet_sup_add_slopeDet_inf, hx, hy, add_zero]
  refine le_antisymm (hle (x ⊔ y)) ?_
  calc (0 : G) = slopeDet rk deg (x ⊔ y) ⊤ + slopeDet rk deg (x ⊓ y) ⊤ := hsum.symm
    _ ≤ slopeDet rk deg (x ⊔ y) ⊤ + 0 := add_le_add le_rfl (hle (x ⊓ y))
    _ = slopeDet rk deg (x ⊔ y) ⊤ := add_zero _

/-- Meet closure of `Order.sameSlopeSet` under slope-semistability and modular degree. -/
lemma inf_mem_sameSlopeSet (hss : IsLatticeSemistable rk deg)
    {x y : L} (hx : x ∈ sameSlopeSet rk deg) (hy : y ∈ sameSlopeSet rk deg) :
    x ⊓ y ∈ sameSlopeSet rk deg := by
  have hle := (isLatticeSemistable_iff_slopeDet.mp hss).2
  have hsum : slopeDet rk deg (x ⊔ y) ⊤ + slopeDet rk deg (x ⊓ y) ⊤ = 0 := by
    rw [slopeDet_sup_add_slopeDet_inf, hx, hy, add_zero]
  refine le_antisymm (hle (x ⊓ y)) ?_
  calc (0 : G) = slopeDet rk deg (x ⊔ y) ⊤ + slopeDet rk deg (x ⊓ y) ⊤ := hsum.symm
    _ ≤ 0 + slopeDet rk deg (x ⊓ y) ⊤ := add_le_add (hle (x ⊔ y)) le_rfl
    _ = slopeDet rk deg (x ⊓ y) ⊤ := zero_add _

/-- Sublattice structure on `Order.sameSlopeSublattice` when `(L, rk, deg)` is slope-semistable. -/
instance instLatticeSameSlopeSublattice [Fact (IsLatticeSemistable rk deg)] :
    Lattice (sameSlopeSublattice rk deg) where
  sup x y := ⟨x.val ⊔ y.val, sup_mem_sameSlopeSet Fact.out x.property y.property⟩
  inf x y := ⟨x.val ⊓ y.val, inf_mem_sameSlopeSet Fact.out x.property y.property⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf

/-- Coercion of `⊔` in `Order.sameSlopeSublattice` to the ambient lattice `L`. -/
@[simp, grind =]
lemma coe_sup_sameSlopeSublattice [Fact (IsLatticeSemistable rk deg)]
    (x y : sameSlopeSublattice rk deg) : ((x ⊔ y : sameSlopeSublattice rk deg) : L) =
        x.val ⊔ y.val :=
  rfl

/-- Coercion of `⊓` in `Order.sameSlopeSublattice` to the ambient lattice `L`. -/
@[simp, grind =]
lemma coe_inf_sameSlopeSublattice [Fact (IsLatticeSemistable rk deg)]
    (x y : sameSlopeSublattice rk deg) : ((x ⊓ y : sameSlopeSublattice rk deg) : L) =
        x.val ⊓ y.val :=
  rfl

/-- Modularity of `Order.sameSlopeSublattice` inherited from `(L, rk)`. -/
instance instIsModularLatticeSameSlopeSublattice [Fact (IsLatticeSemistable rk deg)] :
    IsModularLattice (sameSlopeSublattice rk deg) where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    have : IsModularLattice L := IsModularRank.isModularLattice rk
    exact sup_inf_le_assoc_of_le y.val hxz

/-- On a slope-semistable lattice with modular rank and modular degree, covering steps in
`Order.sameSlopeSublattice` coincide with slope-stable intervals in `L`. -/
theorem covBy_sameSlopeSublattice_iff (hss : IsLatticeSemistable rk deg)
    {x y : sameSlopeSublattice rk deg} :
    x ⋖ y ↔ IsIntervalStable rk deg x.val y.val := by
  obtain ⟨hbt, hle_top⟩ := isLatticeSemistable_iff_slopeDet.mp hss
  have hrk_top : (0 : G) < rk (⊤ : L) := Nat.cast_pos.mpr (IsModularRank.rk_pos_iff.mpr hbt)
  have key (z : L) : relSlopeDet rk deg x.val z x.val y.val * (rk (⊤ : L) : G) =
      slopeDet rk deg z ⊤ * ((rk y.val : G) - (rk x.val : G)) := by
    have hid : relSlopeDet rk deg x.val z x.val y.val * (rk (⊤ : L) : G) =
        slopeDet rk deg z ⊤ * ((rk y.val : G) - (rk x.val : G)) -
          slopeDet rk deg x.val ⊤ * ((rk y.val : G) - (rk z : G)) -
          slopeDet rk deg y.val ⊤ * ((rk z : G) - (rk x.val : G)) := by
      simp only [relSlopeDet_def, slopeDet_def]; ring
    rw [hid, x.property, y.property]; ring
  refine ⟨fun hcov ↦ ⟨hcov.lt, fun z hxz hzy ↦ ?_⟩, fun hst ↦ ⟨hst.1, fun z hxz hzy ↦ ?_⟩⟩
  · have hrk_xy : (0 : G) < (rk y.val : G) - (rk x.val : G) :=
      sub_pos.mpr (Nat.cast_lt.mpr (IsModularRank.strictMono hcov.lt))
    have hz_ne : slopeDet rk deg z ⊤ ≠ 0 := fun hz0 ↦ hcov.2 (c := ⟨z, hz0⟩) hxz hzy
    refine neg_of_mul_neg_left ?_ hrk_top.le
    rw [key z]; exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (hle_top z) hz_ne) hrk_xy
  · have hmul : relSlopeDet rk deg x.val z.val x.val y.val * (rk (⊤ : L) : G) = 0 := by
      rw [key z.val, z.property, zero_mul]
    exact (mul_neg_of_neg_of_pos (hst.2 z.val hxz hzy) hrk_top).ne hmul

/-- Existence of a Jordan–Hölder filtration of `Order.sameSlopeSublattice` with slope-stable
steps. -/
theorem exists_compositionSeries_sameSlopeSublattice [Fact (IsLatticeSemistable rk deg)] :
    ∃ s : CompositionSeries (sameSlopeSublattice rk deg),
      s.head = ⊥ ∧ s.last = ⊤ ∧
        ∀ i : Fin s.length, IsIntervalStable rk deg (s i.castSucc).val (s i.succ).val := by
  obtain ⟨f, hf0, n, hfn, hcov⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (sameSlopeSublattice rk deg)
  let s : CompositionSeries (sameSlopeSublattice rk deg) := ⟨n, fun i ↦ f i, fun i ↦ hcov i i.isLt⟩
  exact ⟨s, hf0.eq_bot, hfn.eq_top,
    fun i ↦ (covBy_sameSlopeSublattice_iff Fact.out).mp (s.step i)⟩

/-- Finite Jordan–Hölder length (`Order.krullDim ≠ ⊤`) of `Order.sameSlopeSublattice`. -/
theorem krullDim_sameSlopeSublattice_ne_top [Fact (IsLatticeSemistable rk deg)] :
    Order.krullDim (sameSlopeSublattice rk deg) ≠ ⊤ := by
  obtain ⟨s, hs_bot, hs_top, hs_st⟩ :=
    exists_compositionSeries_sameSlopeSublattice (rk := rk) (deg := deg)
  rw [← ModularLattice.krullDim_compositionSeries s hs_bot hs_top]
  exact fun h ↦ ENat.natCast_ne_top s.length (WithBot.coe_injective h)

/-- Jordan–Hölder S-equivalence: any two composition series from `⊥` to `⊤` in
`Order.sameSlopeSublattice` are Jordan–Hölder equivalent (`CompositionSeries.Equivalent`). -/
theorem compositionSeries_sameSlopeSublattice_equivalent [Fact (IsLatticeSemistable rk deg)]
    (s₁ s₂ : CompositionSeries (sameSlopeSublattice rk deg))
    (h₁_bot : s₁.head = ⊥) (h₁_top : s₁.last = ⊤)
    (h₂_bot : s₂.head = ⊥) (h₂_top : s₂.last = ⊤) :
    s₁.Equivalent s₂ :=
  CompositionSeries.jordan_holder s₁ s₂ (h₁_bot.trans h₂_bot.symm) (h₁_top.trans h₂_top.symm)

end SemistableModularSublattice
end JordanHolder

/-! ### Section 3: Authentic Nontrivial Witnesses on `Submodule ℚ (Fin 2 → ℚ)` -/

section Witnesses

private def hnLine : Submodule ℚ (Fin 2 → ℚ) :=
  LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1)

private lemma hnLine_bot_lt : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < hnLine := by
  rw [bot_lt_iff_ne_bot]; intro h
  have hm : (Pi.single 0 (1 : ℚ) : Fin 2 → ℚ) ∈ hnLine := by simp [hnLine]
  rw [h, Submodule.mem_bot] at hm; have := congrFun hm 0; simp at this

private lemma hnLine_lt_top : hnLine < (⊤ : Submodule ℚ (Fin 2 → ℚ)) := by
  rw [lt_top_iff_ne_top]; intro h
  have hm : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)) := Submodule.mem_top
  rw [← h] at hm; change Pi.single (M := fun _ : Fin 2 ↦ ℚ) 1 (1 : ℚ) 1 = 0 at hm; simp at hm

private lemma finrank_hnLine : Module.finrank ℚ hnLine = 1 := by
  have h₁ : 0 < Module.finrank ℚ hnLine := by
    simpa using Submodule.finrank_lt_finrank_of_lt hnLine_bot_lt
  have h₂ : Module.finrank ℚ hnLine < 2 := by
    simpa using Submodule.finrank_lt_finrank_of_lt hnLine_lt_top
  omega

private noncomputable def hnDestabDeg (W : Submodule ℚ (Fin 2 → ℚ)) : ℤ :=
  (Module.finrank ℚ (W ⊓ hnLine : Submodule ℚ (Fin 2 → ℚ)) : ℤ)

private lemma isConcaveDegree_hnDestabDeg : IsConcaveDegree hnDestabDeg :=
  IsConcaveDegree.of_rk_inf (G := ℤ) (fun W : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ W) hnLine

/-- Authentic `[Nontrivial]` positive and negative witnesses on `Submodule ℚ (Fin 2 → ℚ)` for
`Order.IsMaximalDestabilizing`, `Order.IsHarderNarasimhanFiltration`, and `Order.sameSlopeSet`. -/
theorem exists_submodule_rat_fin_two_harderNarasimhan_witnesses :
    Nontrivial (Submodule ℚ (Fin 2 → ℚ)) ∧
      (∃ (rk : Submodule ℚ (Fin 2 → ℚ) → ℕ) (deg : Submodule ℚ (Fin 2 → ℚ) → ℤ)
          (u v : Submodule ℚ (Fin 2 → ℚ)),
        IsModularRank rk ∧ IsConcaveDegree deg ∧
          IsMaximalDestabilizing rk deg u ∧ ¬ IsMaximalDestabilizing rk deg v) ∧
      (∃ (rk : Submodule ℚ (Fin 2 → ℚ) → ℕ) (deg : Submodule ℚ (Fin 2 → ℚ) → ℤ)
          (f g : LTSeries (Submodule ℚ (Fin 2 → ℚ))),
        IsModularRank rk ∧ IsConcaveDegree deg ∧ ¬ IsLatticeSemistable rk deg ∧
          f.length = 2 ∧ IsHarderNarasimhanFiltration rk deg f ∧
          ¬ IsHarderNarasimhanFiltration rk deg g) ∧
      (∃ (rk : Submodule ℚ (Fin 2 → ℚ) → ℕ) (deg : Submodule ℚ (Fin 2 → ℚ) → ℤ)
          (x y : Submodule ℚ (Fin 2 → ℚ)),
        IsModularRank rk ∧ IsConcaveDegree deg ∧
          x ∈ sameSlopeSet rk deg ∧ y ∉ sameSlopeSet rk deg) := by
  let rkQ : Submodule ℚ (Fin 2 → ℚ) → ℕ := fun W ↦ Module.finrank ℚ W
  have hrkQ : IsModularRank rkQ := Submodule.instIsModularRankFinrank
  have hdegD : IsConcaveDegree hnDestabDeg := isConcaveDegree_hnDestabDeg
  have hbt_top : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < ⊤ := hnLine_bot_lt.trans hnLine_lt_top
  have hrk_top : rkQ ⊤ = 2 := by simp [rkQ]
  have hrk_line : rkQ hnLine = 1 := finrank_hnLine
  have hd_bot : hnDestabDeg ⊥ = 0 := hdegD.deg_bot
  have hd_line : hnDestabDeg hnLine = 1 := by rw [hnDestabDeg, inf_idem, finrank_hnLine]; rfl
  have hd_top : hnDestabDeg ⊤ = 1 := by rw [hnDestabDeg, top_inf_eq, finrank_hnLine]; rfl
  have hcov₁ : (⊥ : Submodule ℚ (Fin 2 → ℚ)) ⋖ hnLine := ⟨hnLine_bot_lt, fun z hz₁ hz₂ ↦ by
    have := IsModularRank.strictMono (rk := rkQ) hz₁
    have := IsModularRank.strictMono (rk := rkQ) hz₂
    rw [IsModularRank.rk_bot (rk := rkQ), hrk_line] at *; omega⟩
  have hcov₂ : hnLine ⋖ (⊤ : Submodule ℚ (Fin 2 → ℚ)) := ⟨hnLine_lt_top, fun z hz₁ hz₂ ↦ by
    have := IsModularRank.strictMono (rk := rkQ) hz₁
    have := IsModularRank.strictMono (rk := rkQ) hz₂
    rw [hrk_line, hrk_top] at *; omega⟩
  have hu_max : IsMaximalDestabilizing rkQ hnDestabDeg hnLine := by
    refine ⟨hnLine_bot_lt, fun W hW ↦ ?_, fun W hW h0 ↦ ?_⟩
    · have hle : rkQ (W ⊓ hnLine) ≤ rkQ W := IsModularRank.monotone inf_le_left
      rw [slopeDet_def, hd_line, hrk_line]
      change (rkQ (W ⊓ hnLine) : ℤ) * 1 - 1 * (rkQ W : ℤ) ≤ 0; omega
    · rw [slopeDet_def, hd_line, hrk_line] at h0
      change (rkQ (W ⊓ hnLine) : ℤ) * 1 - 1 * (rkQ W : ℤ) = 0 at h0
      have heq : rkQ (W ⊓ hnLine) = rkQ W := by omega
      exact inf_eq_left.mp ((IsModularRank.rk_eq_rk_iff_of_le inf_le_left).mp heq)
  have hv_not_max : ¬ IsMaximalDestabilizing rkQ hnDestabDeg ⊤ := fun htop_max ↦ by
    have hle := htop_max.2.1 hnLine hnLine_bot_lt
    rw [slopeDet_def, hd_line, hd_top, hrk_top, hrk_line] at hle; omega
  refine ⟨⟨⟨⊥, ⊤, hbt_top.ne⟩⟩,
    ⟨rkQ, hnDestabDeg, hnLine, ⊤, hrkQ, hdegD, hu_max, hv_not_max⟩,
    ⟨rkQ, hnDestabDeg,
      ⟨2, ![⊥, hnLine, ⊤], fun i ↦ by fin_cases i; exacts [hnLine_bot_lt, hnLine_lt_top]⟩,
      ⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact hbt_top⟩,
      hrkQ, hdegD, ?_, rfl, ?_, ?_⟩,
    ⟨rkQ, hnDestabDeg, ⊥, hnLine, hrkQ, hdegD, ?_, ?_⟩⟩
  · intro hss
    have hle := (isLatticeSemistable_iff_slopeDet.mp hss).2 hnLine
    rw [slopeDet_def, hd_line, hd_top, hrk_top, hrk_line] at hle; omega
  · refine ⟨rfl, rfl, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact (CovBy.isIntervalStable rkQ hnDestabDeg hcov₁).isIntervalSemistable
      · exact (CovBy.isIntervalStable rkQ hnDestabDeg hcov₂).isIntervalSemistable
    · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      change 0 < relSlopeDet rkQ hnDestabDeg ⊥ hnLine hnLine ⊤
      rw [relSlopeDet_def, hd_bot, hd_line, hd_top, IsModularRank.rk_bot (rk := rkQ),
        hrk_line, hrk_top]; norm_num
  · intro hg_hn
    have hle := (hg_hn.2.2.1 0).2 hnLine bot_le le_top
    dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    rw [relSlopeDet_bot, slopeDet_def, hd_line, hd_top, hrk_top, hrk_line] at hle; omega
  · simp [sameSlopeSet]
  · rw [mem_sameSlopeSet, slopeDet_def, hd_line, hd_top, hrk_top, hrk_line]; omega

end Witnesses
end Order
